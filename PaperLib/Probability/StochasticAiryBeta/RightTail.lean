module

public import PaperLib.Probability.StochasticAiryBeta.RightTailLower

import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
import PaperLib.Probability.Distributions.ChiSquaredLimit
import PaperLib.Probability.StochasticAiryBeta.KellerBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Right-Tail Upper Bound and Exact Stretched-Exponential Limit for Tracy--Widom `β`

Establishes the matching asymptotic right-tail upper bound
`a ^ (-3 / 2) * Real.log ((twBetaLaw β).real (Ioi a)) ≤ -(2 / 3 : ℝ) * β + ε`
as `a → +∞` for every `β > 0`, and deduces the exact stretched-exponential logarithmic limit
`\lim_{a \to \infty} a^{-3/2} \log \mathrm{TW}_\beta((a, \infty)) = -2 \beta / 3`
(together with the closed-tail `Ici a` variant), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

The proof combines a smooth cosine IMS localization partition of unity on `[0, ∞)`, blockwise
piecewise-linear interpolation of canonical Brownian paths with sub-Gaussian reflection bounds for
the sup-norm discretization error, integration by parts reducing the piecewise-linear Wiener term
to a signed potential, Keller's ground-state potential bound from `KellerBound`, and the
chi-squared Cramér--Chernoff tail bound from `ChiSquaredLimit`.

## Main declarations

* `ProbabilityTheory.eventually_rpow_neg_three_halves_mul_log_twBetaLaw_Ioi_le`: asymptotic
  right-tail upper bound `a ^ (-3 / 2) * log ((twBetaLaw β).real (Ioi a)) ≤ -(2 / 3) * β + ε`.
* `ProbabilityTheory.tendsto_rpow_neg_three_halves_mul_log_twBetaLaw_Ioi`,
  `ProbabilityTheory.tendsto_rpow_neg_three_halves_mul_log_twBetaLaw_Ici`: exact
  `-(2 / 3 : ℝ) * β` right-tail convergence theorems.

## References

* Virginia Pedreira, *Stochastic comparisons of Tracy-Widom β distributions*, arXiv:2209.09386
  (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### Auxiliary integral and partition helpers -/

private lemma integrableOn_airyEval_mul_airyDeriv (u : AiryFormSpace) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x ↦ airyEval u x * (airyDeriv u : ℝ → ℝ) x) (Ioc a b) volume := by
  have hev : ContinuousOn (airyEval u) (Icc a b) :=
    (continuousOn_airyEval u).mono fun _ (hx : _ ∈ Icc a b) ↦ ha.trans hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hev
  exact (integrableOn_Ioc_of_airyL2 (airyDeriv u) ha).bdd_mul
    ((hev.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hM x (Ioc_subset_Icc_self hx))

private lemma integrableOn_airyDeriv_sq (u : AiryFormSpace) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x ↦ (airyDeriv u : ℝ → ℝ) x ^ 2) (Ioc a b) volume :=
  (Lp.memLp (airyDeriv u)).integrable_sq.mono_measure
    (restrict_le_airyMeasure fun _ (hx : _ ∈ Ioc a b) ↦ ha.trans_lt hx.1)

private lemma integrableOn_x_mul_airyEval_sq (u : AiryFormSpace) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x ↦ x * airyEval u x ^ 2) (Ioc a b) volume :=
  (continuous_id.continuousOn.mul (((continuousOn_airyEval u).mono
    fun _ (hx : _ ∈ Icc a b) ↦ ha.trans hx.1).pow 2)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

private lemma integrableOn_continuous_mul_airyEval_deriv {f : ℝ → ℝ} (u : AiryFormSpace)
    {a b : ℝ} (ha : 0 ≤ a) (hf : ContinuousOn f (Icc a b)) :
    IntegrableOn (fun x ↦ f x * (airyEval u x * (airyDeriv u : ℝ → ℝ) x)) (Ioc a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact (integrableOn_airyEval_mul_airyDeriv u ha).bdd_mul
    ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hM x (Ioc_subset_Icc_self hx))

private lemma integrableOn_betaAiryForm_Ioc (β : ℝ) (b : ℝ → ℝ) {C : ℝ}
    (hb : IsAdmissibleNoise b C) (u : AiryFormSpace) {a b₀ : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x ↦ (airyDeriv u : ℝ → ℝ) x ^ 2 + x * airyEval u x ^ 2 -
      4 * (Real.sqrt β)⁻¹ * b x * (airyEval u x * (airyDeriv u : ℝ → ℝ) x))
      (Ioc a b₀) volume := by
  have hb_int := integrableOn_continuous_mul_airyEval_deriv u ha
    (hb.continuousOn.mono fun _ (hx : _ ∈ Icc a b₀) ↦ ha.trans hx.1)
  have hsub := ((integrableOn_airyDeriv_sq u ha).add (integrableOn_x_mul_airyEval_sq u ha)).sub
    (hb_int.const_mul (4 * (Real.sqrt β)⁻¹))
  exact hsub.congr (Eventually.of_forall fun _ ↦ by change (_ : ℝ) + _ - _ = _; ring)

private lemma setIntegral_Ioc_partition {n : ℕ} {h : ℕ → ℝ} (hm : Monotone h)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc (h 0) (h n)) volume) :
    ∫ x in Ioc (h 0) (h n), f x = ∑ j : Fin n, ∫ x in Ioc (h j.val) (h (j.val + 1)), f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdisj : Disjoint (Ioc (h 0) (h n)) (Ioc (h n) (h (n + 1))) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
    have hf1 := hf.mono_set (Ioc_subset_Ioc_right (hm (Nat.le_succ n)))
    rw [← Ioc_union_Ioc_eq_Ioc (hm (Nat.zero_le n)) (hm (Nat.le_succ n)),
      setIntegral_union hdisj measurableSet_Ioc hf1
        (hf.mono_set (Ioc_subset_Ioc_left (hm (Nat.zero_le n)))), ih hf1, Fin.sum_univ_castSucc]
    rfl

private lemma setIntegral_Ioc_partition_nat (n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc (0 : ℝ) (n : ℝ)) volume) :
    ∫ x in Ioc (0 : ℝ) (n : ℝ), f x =
      ∑ j : Fin n, ∫ x in Ioc (j.val : ℝ) ((j.val + 1 : ℕ) : ℝ), f x := by
  simpa only [Nat.cast_zero] using setIntegral_Ioc_partition (n := n) (h := fun k : ℕ ↦ (k : ℝ))
    Nat.mono_cast (by simpa only [Nat.cast_zero] using hf)

private lemma betaAiryForm_interval_eq_of_eqOn (β : ℝ) (b : ℝ → ℝ) {C : ℝ}
    (hb : IsAdmissibleNoise b C) {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (u : AiryFormSpace)
    (huA : ∀ x ∈ Icc 0 A, airyEval u x = 0) (huB : ∀ x ≥ B, airyEval u x = 0) :
    betaAiryForm β b hb u u = ∫ x in Ioc A B,
      (airyDeriv u x ^ 2 + x * airyEval u x ^ 2 -
        4 * (Real.sqrt β)⁻¹ * b x * (airyEval u x * airyDeriv u x)) := by
  rw [betaAiryForm_compactSupport_eq β b hb (hA.trans hAB) u u huB huB]
  have hdisj : Disjoint (Ioc (0 : ℝ) A) (Ioc A B) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have hint_all (a₀ b₀ : ℝ) (ha₀ : 0 ≤ a₀) :
      IntegrableOn (fun x ↦ airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
        2 * (Real.sqrt β)⁻¹ * b x * (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x))
        (Ioc a₀ b₀) volume :=
    (integrableOn_betaAiryForm_Ioc β b hb u ha₀).congr (Eventually.of_forall fun _ ↦ by ring)
  rw [← Ioc_union_Ioc_eq_Ioc hA hAB,
    setIntegral_union hdisj measurableSet_Ioc (hint_all 0 A le_rfl) (hint_all A B hA)]
  have hleft_zero : ∫ x in Ioc (0 : ℝ) A,
      (airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
        2 * (Real.sqrt β)⁻¹ * b x *
          (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [airyDeriv_ae_zero_Ioc_of_airyEval_eq_zero u le_rfl huA,
      ae_restrict_mem measurableSet_Ioc] with x hdx hx
    rw [hdx, Pi.zero_apply, huA x ⟨hx.1.le, hx.2⟩]; ring
  rw [hleft_zero, zero_add]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring

/-! ### Smooth cosine IMS localization partition of unity -/

private def imsWindow (t : ℝ) : ℝ := Real.cos (Real.pi / 2 * max (-1) (min t 1))

private def imsChi (j : ℕ) (x : ℝ) : ℝ := imsWindow (x - (j : ℝ))

private def imsChiDeriv (j : ℕ) (x : ℝ) : ℝ :=
  if (j : ℝ) - 1 < x ∧ x < (j : ℝ) + 1 then
    -(Real.pi / 2) * Real.sin (Real.pi / 2 * (x - (j : ℝ))) else 0

private lemma measurable_imsChiDeriv (j : ℕ) : Measurable (imsChiDeriv j) :=
  Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const))
    (measurable_const.mul ((Real.continuous_sin.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).measurable)) measurable_const

private lemma abs_imsChi_le_one (j : ℕ) (x : ℝ) : |imsChi j x| ≤ 1 := Real.abs_cos_le_one _

private lemma abs_imsChiDeriv_le (j : ℕ) (x : ℝ) : |imsChiDeriv j x| ≤ Real.pi / 2 := by
  dsimp only [imsChiDeriv]; split_ifs
  · rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · rw [abs_zero]; positivity

private lemma imsChi_eq_zero_of_le (j : ℕ) {x : ℝ} (hx : x ≤ (j : ℝ) - 1) : imsChi j x = 0 := by
  have h1 : x - (j : ℝ) ≤ -1 := by linarith
  have h2 : max (-1 : ℝ) (min (x - (j : ℝ)) 1) = -1 := by
    rw [min_eq_left (h1.trans (by norm_num)), max_eq_left h1]
  simp [imsChi, imsWindow, h2, Real.cos_neg]

private lemma imsChi_eq_zero_of_ge (j : ℕ) {x : ℝ} (hx : (j : ℝ) + 1 ≤ x) : imsChi j x = 0 := by
  have h1 : (1 : ℝ) ≤ x - (j : ℝ) := by linarith
  have h2 : max (-1 : ℝ) (min (x - (j : ℝ)) 1) = 1 := by
    rw [min_eq_right h1, max_eq_right (by norm_num)]
  simp [imsChi, imsWindow, h2]

private lemma imsChiDeriv_eq_zero_of_le (j : ℕ) {x : ℝ} (hx : x ≤ (j : ℝ) - 1) :
    imsChiDeriv j x = 0 := by dsimp only [imsChiDeriv]; split_ifs with h <;> [linarith [h.1]; rfl]

private lemma imsChiDeriv_eq_zero_of_ge (j : ℕ) {x : ℝ} (hx : (j : ℝ) + 1 ≤ x) :
    imsChiDeriv j x = 0 := by dsimp only [imsChiDeriv]; split_ifs with h <;> [linarith [h.2]; rfl]

private lemma imsChi_eq_cos_of_mem {j : ℕ} {x : ℝ} (hx1 : (j : ℝ) - 1 ≤ x)
    (hx2 : x ≤ (j : ℝ) + 1) : imsChi j x = Real.cos (Real.pi / 2 * (x - (j : ℝ))) := by
  simp [imsChi, imsWindow, min_eq_left (by linarith : x - (j : ℝ) ≤ 1),
    max_eq_right (by linarith : (-1 : ℝ) ≤ x - (j : ℝ))]

private lemma lipschitzWith_imsChi (j : ℕ) :
    LipschitzWith ⟨Real.pi / 2, by positivity⟩ (imsChi j) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let c : ℝ → ℝ := fun u ↦ max (-1 : ℝ) (min u 1)
  have hc_lip (u v : ℝ) : |c u - c v| ≤ |u - v| := by
    have hmin : |min u 1 - min v 1| ≤ |u - v| := by
      rcases le_total u 1 with hu | hu <;> rcases le_total v 1 with hv | hv
      · simp [hu, hv]
      · simp only [min_eq_left hu, min_eq_right hv]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · simp only [min_eq_right hu, min_eq_left hv]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · simp [hu, hv]
    have hmax (a b : ℝ) : |max (-1 : ℝ) a - max (-1 : ℝ) b| ≤ |a - b| := by
      rcases le_total a (-1) with ha | ha <;> rcases le_total b (-1) with hb | hb
      · simp [ha, hb]
      · simp only [max_eq_left ha, max_eq_right hb]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · simp only [max_eq_right ha, max_eq_left hb]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · simp [ha, hb]
    exact (hmax _ _).trans hmin
  have hcos := Real.lipschitzWith_cos.dist_le_mul (Real.pi / 2 * c (x - j))
    (Real.pi / 2 * c (y - j))
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hcos
  change dist (imsWindow (x - j)) (imsWindow (y - j)) ≤ _
  rw [Real.dist_eq, Real.dist_eq]
  exact (hcos.trans (mul_le_mul_of_nonneg_left (hc_lip _ _) (by positivity))).trans_eq
    (by rw [sub_sub_sub_cancel_right]; rfl)

private lemma hasDerivAt_imsChi_of_ne (j : ℕ) {t : ℝ}
    (ht1 : t ≠ (j : ℝ) - 1) (ht2 : t ≠ (j : ℝ) + 1) :
    HasDerivAt (imsChi j) (imsChiDeriv j t) t := by
  rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
  · rw [imsChiDeriv_eq_zero_of_le j hlt1.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt1) fun _ hx ↦
        imsChi_eq_zero_of_le j (le_of_lt hx))
  · rcases lt_or_gt_of_ne ht2 with hlt2 | hgt2
    · rw [show imsChiDeriv j t = -(Real.pi / 2) * Real.sin (Real.pi / 2 * (t - (j : ℝ))) by
        simp [imsChiDeriv, hgt1, hlt2]]
      exact ((((hasDerivAt_id' t).sub_const (j : ℝ)).const_mul (Real.pi / 2)).cos.congr_deriv
        (by ring)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt1 hlt2) fun _ hx ↦
          imsChi_eq_cos_of_mem hx.1.le hx.2.le)
    · rw [imsChiDeriv_eq_zero_of_ge j hgt2.le]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt2) fun _ hx ↦
          imsChi_eq_zero_of_ge j (le_of_lt hx))

private def imsDerivFun (j : ℕ) (u : AiryFormSpace) (x : ℝ) : ℝ :=
  imsChiDeriv j x * airyEval u x + imsChi j x * (airyDeriv u : ℝ → ℝ) x

private lemma memLp_imsDerivFun (j : ℕ) (u : AiryFormSpace) :
    MemLp (imsDerivFun j u) 2 airyMeasure := by
  have hm1 : AEStronglyMeasurable (fun x ↦ imsChiDeriv j x * airyEval u x) airyMeasure :=
    (measurable_imsChiDeriv j).aestronglyMeasurable.mul
      (aestronglyMeasurable_airyMeasure_of_continuousOn
        ((continuousOn_airyEval u).mono Ioi_subset_Ici_self))
  have hm2 : AEStronglyMeasurable (fun x ↦ imsChi j x * (airyDeriv u : ℝ → ℝ) x) airyMeasure :=
    (lipschitzWith_imsChi j).continuous.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (airyDeriv u))
  refine (((Lp.memLp (airyFormInclusion u)).const_mul (Real.pi / 2)).mono hm1 ?_).add
    ((Lp.memLp (airyDeriv u)).mono hm2 ?_)
  · filter_upwards [airyFormInclusion_ae_eq u] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, hx,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    exact mul_le_mul_of_nonneg_right (abs_imsChiDeriv_le j x) (abs_nonneg _)
  · filter_upwards with x; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_imsChi_le_one j x)

private def imsDerivL2 (j : ℕ) (u : AiryFormSpace) : AiryL2 :=
  (memLp_imsDerivFun j u).toLp (imsDerivFun j u)

private lemma imsDerivL2_ae_eq (j : ℕ) (u : AiryFormSpace) :
    (imsDerivL2 j u : ℝ → ℝ) =ᵐ[airyMeasure] imsDerivFun j u :=
  MemLp.coeFn_toLp (memLp_imsDerivFun j u)

private lemma intervalIntegral_imsDerivL2 (j : ℕ) (u : AiryFormSpace) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, (imsDerivL2 j u : ℝ → ℝ) t = imsChi j x * airyEval u x := by
  have hae : (imsDerivL2 j u : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] imsDerivFun j u :=
    ae_restrict_of_airyMeasure (fun _ (ht : _ ∈ Ioc 0 x) ↦ ht.1) (imsDerivL2_ae_eq j u)
  rw [intervalIntegral.integral_of_le hx, integral_congr_ae hae,
    ← intervalIntegral.integral_of_le hx]
  have hχ_ac : AbsolutelyContinuousOnInterval (imsChi j) 0 x :=
    ((lipschitzWith_imsChi j).lipschitzOnWith (s := uIcc 0 x)).absolutelyContinuousOnInterval
  have hU_int := intervalIntegrable_of_airyL2 (airyDeriv u) le_rfl hx
  have hU_ac : AbsolutelyContinuousOnInterval (airyEval u) 0 x :=
    (hU_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).congr
      fun t _ ↦ (airyEval_def u t).symm
  have hχ_deriv : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt (imsChi j) (imsChiDeriv j t) t := by
    have hne1 : ∀ᵐ t : ℝ, t ≠ (j : ℝ) - 1 := ae_iff.mpr (by simp)
    have hne2 : ∀ᵐ t : ℝ, t ≠ (j : ℝ) + 1 := ae_iff.mpr (by simp)
    filter_upwards [hne1, hne2] with t ht1 ht2 _; exact hasDerivAt_imsChi_of_ne j ht1 ht2
  have hU_deriv : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt (airyEval u) ((airyDeriv u : ℝ → ℝ) t) t := by
    filter_upwards [hU_int.ae_hasDerivAt_integral] with t ht ht_mem
    exact (ht (uIoc_subset_uIcc ht_mem) 0 left_mem_uIcc).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ airyEval_def u s)
  have hibp := hχ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hU_ac hχ_deriv hU_deriv
  have hint_tot : ∫ t in (0 : ℝ)..x, imsDerivFun j u t =
      (∫ t in (0 : ℝ)..x, imsChiDeriv j t * airyEval u t) +
        ∫ t in (0 : ℝ)..x, imsChi j t * (airyDeriv u : ℝ → ℝ) t := by
    have hi1 : IntervalIntegrable (fun t ↦ imsChiDeriv j t * airyEval u t) volume 0 x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
      have hcont : ContinuousOn (airyEval u) (Icc 0 x) :=
        (continuousOn_airyEval u).mono fun _ (hm : _ ∈ Icc 0 x) ↦ hm.1
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      refine (integrableOn_const (C := (Real.pi / 2) * M)
        (hs := by simp [Real.volume_Ioc])).mono'
        (((measurable_imsChiDeriv j).aestronglyMeasurable.mul
          (hcont.aestronglyMeasurable measurableSet_Icc)).mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_imsChiDeriv_le j t) (hM t (Ioc_subset_Icc_self ht))
        (abs_nonneg _) (by positivity)
    have hi2 : IntervalIntegrable (fun t ↦ imsChi j t * (airyDeriv u : ℝ → ℝ) t) volume 0 x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
      exact (integrableOn_Ioc_of_airyL2 (airyDeriv u) le_rfl).bdd_mul
        (lipschitzWith_imsChi j).continuous.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ (Real.norm_eq_abs _).trans_le (abs_imsChi_le_one j t))
    exact intervalIntegral.integral_add hi1 hi2
  rw [hint_tot, hibp, airyEval_zero_arg, mul_zero, sub_zero]; ring

private lemma memLp_imsCutoff_airyWeight (j : ℕ) (u : AiryFormSpace) :
    MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) *
      ∫ t in (0 : ℝ)..x, (imsDerivL2 j u : ℝ → ℝ) t) 2 airyMeasure := by
  have hcont : ContinuousOn (fun x : ℝ ↦
      ∫ t in (0 : ℝ)..x, (imsDerivL2 j u : ℝ → ℝ) t) (Ici (0 : ℝ)) :=
    (((lipschitzWith_imsChi j).continuous.continuousOn.mul
      (continuousOn_airyEval u))).congr fun x hx ↦ intervalIntegral_imsDerivL2 j u hx
  refine (Lp.memLp (airyWeight u)).mono
    (aestronglyMeasurable_airyMeasure_of_continuousOn
      ((Continuous.continuousOn (by fun_prop)).mul (hcont.mono Ioi_subset_Ici_self))) ?_
  filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq u] with x (hx : 0 < x) hwu
  rw [intervalIntegral_imsDerivL2 j u hx.le, Real.norm_eq_abs, Real.norm_eq_abs, hwu,
    ← mul_assoc, mul_comm (Real.sqrt (1 + x)) (imsChi j x), mul_assoc, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_imsChi_le_one j x)

private def imsCutoff (j : ℕ) (u : AiryFormSpace) : AiryFormSpace :=
  mkAiryFormSpace (imsDerivL2 j u) (memLp_imsCutoff_airyWeight j u)

private lemma airyEval_imsCutoff (j : ℕ) (u : AiryFormSpace) {x : ℝ} (hx : 0 ≤ x) :
    airyEval (imsCutoff j u) x = imsChi j x * airyEval u x := by
  rw [airyEval_def, imsCutoff, airyDeriv_mkAiryFormSpace, intervalIntegral_imsDerivL2 j u hx]

private lemma airyEval_imsCutoff_eq_zero_left (j : ℕ) (u : AiryFormSpace) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ ((j - 1 : ℕ) : ℝ)) : airyEval (imsCutoff j u) x = 0 := by
  rw [airyEval_imsCutoff j u hx0]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [show x = 0 by simp at hx; linarith, airyEval_zero_arg, mul_zero]
  · rw [Nat.cast_sub (Nat.pos_of_ne_zero hj), Nat.cast_one] at hx
    rw [imsChi_eq_zero_of_le j hx, zero_mul]

private lemma airyEval_imsCutoff_eq_zero_right (j : ℕ) (u : AiryFormSpace) {x : ℝ}
    (hx : ((j + 1 : ℕ) : ℝ) ≤ x) : airyEval (imsCutoff j u) x = 0 := by
  rw [airyEval_imsCutoff j u ((Nat.cast_nonneg _).trans hx),
    imsChi_eq_zero_of_ge j (by exact_mod_cast hx), zero_mul]

private lemma integrableOn_finset_sum_fn {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {t : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t volume := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma ims_localization_exists_block (β : ℝ) (b : ℝ → ℝ) {C : ℝ}
    (hb : IsAdmissibleNoise b C) (u : AiryFormSpace) (hu_c : u ∈ airyCompactSubspace)
    (a : ℝ) (hlt : betaAiryForm β b hb u u < -a * ‖airyFormInclusion u‖ ^ 2) :
    ∃ j : ℕ,
      let A : ℝ := ((j - 1 : ℕ) : ℝ)
      let B : ℝ := ((j + 1 : ℕ) : ℝ)
      let v : AiryFormSpace := imsCutoff j u
      v ≠ 0 ∧ (∀ x ∈ Icc 0 A, airyEval v x = 0) ∧ (∀ x ≥ B, airyEval v x = 0) ∧
      betaAiryForm β b hb v v ≤ (-a + Real.pi ^ 2 / 4) * ‖airyFormInclusion v‖ ^ 2 := by
  obtain ⟨L, _, hu_zero⟩ := hasAiryCompactSupport_iff.mp (mem_airyCompactSubspace_iff.mp hu_c)
  obtain ⟨J, hJ_ge⟩ := exists_nat_ge (max L 1)
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have huJ : ∀ x ≥ (J : ℝ), airyEval u x = 0 :=
    fun x hx ↦ hu_zero x (((le_max_left L 1).trans hJ_ge).trans hx)
  have hvJ (j : ℕ) : ∀ x ≥ (J : ℝ), airyEval (imsCutoff j u) x = 0 := fun x hx ↦ by
    rw [airyEval_imsCutoff j u (hJ0.trans hx), huJ x hx, mul_zero]
  let idxSet : Finset ℕ := Finset.range (J + 1)
  have hint_u_norm : IntegrableOn (fun x ↦ airyEval u x ^ 2) (Ioc 0 (J : ℝ)) volume :=
    (integrable_airyEval_sq u).mono_measure (restrict_le_airyMeasure Ioc_subset_Ioi_self)
  have hint_v_norm (j : ℕ) :
      IntegrableOn (fun x ↦ airyEval (imsCutoff j u) x ^ 2) (Ioc 0 (J : ℝ)) volume :=
    (integrable_airyEval_sq (imsCutoff j u)).mono_measure
      (restrict_le_airyMeasure Ioc_subset_Ioi_self)
  have norm_eq_Ioc (w : AiryFormSpace) (hw : ∀ x ≥ (J : ℝ), airyEval w x = 0) :
      ‖airyFormInclusion w‖ ^ 2 = ∫ x in Ioc (0 : ℝ) (J : ℝ), airyEval w x ^ 2 := by
    rw [← integral_airyEval_sq w]
    have hae : (fun x ↦ airyEval w x ^ 2) =ᵐ[airyMeasure]
        Set.indicator (Ioc 0 (J : ℝ)) (fun x ↦ airyEval w x ^ 2) := by
      filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
      by_cases hxJ : x ≤ (J : ℝ)
      · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) (J : ℝ) from ⟨hx, hxJ⟩)]
      · rw [Set.indicator_of_notMem (fun (hm : x ∈ Ioc (0 : ℝ) (J : ℝ)) ↦ hxJ hm.2),
          hw x (not_le.mp hxJ).le, zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, airyMeasure_def,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
  have hsum_norm : ∑ j ∈ idxSet, ‖airyFormInclusion (imsCutoff j u)‖ ^ 2 =
      ‖airyFormInclusion u‖ ^ 2 := by
    simp_rw [norm_eq_Ioc _ (hvJ _)]
    rw [norm_eq_Ioc u huJ, ← integral_finsetSum idxSet fun j _ ↦ hint_v_norm j,
      setIntegral_Ioc_partition_nat J hint_u_norm,
      setIntegral_Ioc_partition_nat J (integrableOn_finset_sum_fn idxSet _ fun j _ ↦ hint_v_norm j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hk1 : k.val ∈ idxSet := Finset.mem_range.mpr (by omega)
    have hk2 : k.val + 1 ∈ idxSet := Finset.mem_range.mpr (by omega)
    have hx0 : 0 ≤ x := (Nat.cast_nonneg k.val).trans hx.1.le
    have hsum_two : ∑ j ∈ idxSet, airyEval (imsCutoff j u) x ^ 2 =
        airyEval (imsCutoff k.val u) x ^ 2 + airyEval (imsCutoff (k.val + 1) u) x ^ 2 := by
      rw [Finset.sum_eq_add_of_mem k.val (k.val + 1) hk1 hk2 (by omega)]
      intro j _ ⟨hj1, hj2⟩
      rw [airyEval_imsCutoff j u hx0]
      rcases Nat.lt_or_gt_of_ne hj1 with hj_lt | hj_gt
      · have hjle : (j : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hj_lt
        rw [imsChi_eq_zero_of_ge j (hjle.trans hx.1.le), zero_mul, zero_pow two_ne_zero]
      · have hjge : x ≤ (j : ℝ) - 1 := by
          have : ((k.val + 1 : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : k.val + 2 ≤ j)
          linarith [hx.2]
        rw [imsChi_eq_zero_of_le j hjge, zero_mul, zero_pow two_ne_zero]
    rw [hsum_two, airyEval_imsCutoff k.val u hx0, airyEval_imsCutoff (k.val + 1) u hx0]
    have hck : imsChi k.val x = Real.cos (Real.pi / 2 * (x - (k.val : ℝ))) :=
      imsChi_eq_cos_of_mem (by linarith [hx.1]) (by push_cast at hx; linarith [hx.2])
    have hck1 : imsChi (k.val + 1) x = Real.sin (Real.pi / 2 * (x - (k.val : ℝ))) := by
      have hcos := imsChi_eq_cos_of_mem (j := k.val + 1) (x := x) (by push_cast; linarith [hx.1])
        (by push_cast at hx ⊢; linarith [hx.2])
      rw [hcos, show Real.pi / 2 * (x - ((k.val + 1 : ℕ) : ℝ)) =
          Real.pi / 2 * (x - (k.val : ℝ)) - Real.pi / 2 by push_cast; ring,
        Real.cos_sub_pi_div_two]
    rw [hck, hck1]
    linear_combination airyEval u x ^ 2 * Real.sin_sq_add_cos_sq (Real.pi / 2 * (x - (k.val : ℝ)))
  have hsum_form : ∑ j ∈ idxSet, betaAiryForm β b hb (imsCutoff j u) (imsCutoff j u) =
      betaAiryForm β b hb u u + (Real.pi ^ 2 / 4) * ‖airyFormInclusion u‖ ^ 2 := by
    have hint_form (w : AiryFormSpace) := integrableOn_betaAiryForm_Ioc β b hb w (a := 0)
      (b₀ := (J : ℝ)) le_rfl
    have hform_eq (w : AiryFormSpace) (hw : ∀ x ≥ (J : ℝ), airyEval w x = 0) :
        betaAiryForm β b hb w w = ∫ x in Ioc (0 : ℝ) (J : ℝ),
          (airyDeriv w x ^ 2 + x * airyEval w x ^ 2 -
            4 * (Real.sqrt β)⁻¹ * b x * (airyEval w x * airyDeriv w x)) := by
      rw [betaAiryForm_compactSupport_eq β b hb hJ0 w w hw hw]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    rw [hform_eq u huJ, norm_eq_Ioc u huJ, ← integral_const_mul]
    simp_rw [hform_eq _ (hvJ _)]
    have hint_rhs : IntegrableOn (fun x ↦
        (airyDeriv u x ^ 2 + x * airyEval u x ^ 2 -
          4 * (Real.sqrt β)⁻¹ * b x * (airyEval u x * airyDeriv u x)) +
          (Real.pi ^ 2 / 4) * airyEval u x ^ 2) (Ioc 0 (J : ℝ)) volume :=
      (hint_form u).add (hint_u_norm.const_mul _)
    rw [← integral_add (hint_form u) (hint_u_norm.const_mul (Real.pi ^ 2 / 4)),
      ← integral_finsetSum idxSet fun j _ ↦ hint_form (imsCutoff j u),
      setIntegral_Ioc_partition_nat J (integrableOn_finset_sum_fn idxSet _ fun j _ ↦ hint_form _),
      setIntegral_Ioc_partition_nat J hint_rhs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hae_all : ∀ᵐ x ∂volume.restrict (Ioo (k.val : ℝ) ((k.val + 1 : ℕ) : ℝ)),
        ∀ j ∈ idxSet, (airyDeriv (imsCutoff j u) : ℝ → ℝ) x = imsDerivFun j u x := by
      refine (ae_ball_iff idxSet.countable_toSet).mpr fun j _ ↦ ?_
      exact ae_restrict_of_airyMeasure (s := Ioo (k.val : ℝ) ((k.val + 1 : ℕ) : ℝ))
        (fun _ hx ↦ lt_of_le_of_lt (Nat.cast_nonneg _) hx.1)
        (by rw [imsCutoff, airyDeriv_mkAiryFormSpace]; exact imsDerivL2_ae_eq j u)
    refine integral_congr_ae ?_
    filter_upwards [hae_all, ae_restrict_mem measurableSet_Ioo] with x hdx hx
    have hx0 : 0 ≤ x := (Nat.cast_nonneg k.val).trans hx.1.le
    have hk1 : k.val ∈ idxSet := Finset.mem_range.mpr (by omega)
    have hk2 : k.val + 1 ∈ idxSet := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_add_of_mem k.val (k.val + 1) hk1 hk2 (by omega)]
    · rw [hdx k.val hk1, hdx (k.val + 1) hk2,
        airyEval_imsCutoff k.val u hx0, airyEval_imsCutoff (k.val + 1) u hx0]
      dsimp only [imsDerivFun]
      have hck : imsChi k.val x = Real.cos (Real.pi / 2 * (x - (k.val : ℝ))) :=
        imsChi_eq_cos_of_mem (by linarith [hx.1]) (by push_cast at hx; linarith [hx.2])
      have hdk : imsChiDeriv k.val x =
          -(Real.pi / 2) * Real.sin (Real.pi / 2 * (x - (k.val : ℝ))) := by
        have hm : (k.val : ℝ) - 1 < x ∧ x < (k.val : ℝ) + 1 :=
          ⟨by linarith [hx.1], by push_cast at hx; linarith [hx.2]⟩
        simp [imsChiDeriv, hm]
      have hck1 : imsChi (k.val + 1) x = Real.sin (Real.pi / 2 * (x - (k.val : ℝ))) := by
        have hcos := imsChi_eq_cos_of_mem (j := k.val + 1) (x := x) (by push_cast; linarith [hx.1])
          (by push_cast at hx ⊢; linarith [hx.2])
        rw [hcos, show Real.pi / 2 * (x - ((k.val + 1 : ℕ) : ℝ)) =
            Real.pi / 2 * (x - (k.val : ℝ)) - Real.pi / 2 by push_cast; ring,
          Real.cos_sub_pi_div_two]
      have hdk1 : imsChiDeriv (k.val + 1) x =
          (Real.pi / 2) * Real.cos (Real.pi / 2 * (x - (k.val : ℝ))) := by
        have hm : ((k.val + 1 : ℕ) : ℝ) - 1 < x ∧ x < ((k.val + 1 : ℕ) : ℝ) + 1 :=
          ⟨by push_cast; linarith [hx.1], by push_cast at hx ⊢; linarith [hx.2]⟩
        simp only [imsChiDeriv, hm, and_self, ↓reduceIte]
        rw [show Real.pi / 2 * (x - ((k.val + 1 : ℕ) : ℝ)) =
            Real.pi / 2 * (x - (k.val : ℝ)) - Real.pi / 2 by push_cast; ring,
          Real.sin_sub_pi_div_two]; ring
      rw [hck, hdk, hck1, hdk1]
      linear_combination
        ((airyDeriv u : ℝ → ℝ) x ^ 2 + (Real.pi / 2) ^ 2 * airyEval u x ^ 2 +
          x * airyEval u x ^ 2 -
          4 * (Real.sqrt β)⁻¹ * b x * (airyEval u x * (airyDeriv u : ℝ → ℝ) x)) *
          Real.sin_sq_add_cos_sq (Real.pi / 2 * (x - (k.val : ℝ)))
    · intro j hj_mem ⟨hj1, hj2⟩
      rw [hdx j hj_mem, airyEval_imsCutoff j u hx0]; dsimp only [imsDerivFun]
      rcases Nat.lt_or_gt_of_ne hj1 with hlt_j | _
      · have hjle : (j : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hlt_j
        rw [imsChi_eq_zero_of_ge j (hjle.trans hx.1.le),
          imsChiDeriv_eq_zero_of_ge j (hjle.trans hx.1.le)]; ring
      · have hjge : x ≤ (j : ℝ) - 1 := by
          have : ((k.val + 1 : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : k.val + 2 ≤ j)
          linarith [hx.2]
        rw [imsChi_eq_zero_of_le j hjge, imsChiDeriv_eq_zero_of_le j hjge]; ring
  have hsum_neg : ∑ j ∈ idxSet, (betaAiryForm β b hb (imsCutoff j u) (imsCutoff j u) -
      (-a + Real.pi ^ 2 / 4) * ‖airyFormInclusion (imsCutoff j u)‖ ^ 2) < 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_form, hsum_norm]; linarith
  obtain ⟨j, _, hj_lt⟩ : ∃ j ∈ idxSet,
      betaAiryForm β b hb (imsCutoff j u) (imsCutoff j u) -
        (-a + Real.pi ^ 2 / 4) * ‖airyFormInclusion (imsCutoff j u)‖ ^ 2 < 0 := by
    by_contra! hall; exact not_lt_of_ge (Finset.sum_nonneg hall) hsum_neg
  have hv_ne : imsCutoff j u ≠ 0 := fun h0 ↦ by rw [h0] at hj_lt; simp at hj_lt
  exact ⟨j, hv_ne, fun _ hx ↦ airyEval_imsCutoff_eq_zero_left j u hx.1 hx.2,
    fun _ hx ↦ airyEval_imsCutoff_eq_zero_right j u hx, by linarith⟩

/-! ### Piecewise-linear Brownian interpolant, IBP, and Keller block reduction -/

private def pwlNode (A B : ℝ) (m k : ℕ) : ℝ := A + (k : ℝ) / (m : ℝ) * (B - A)

private def pwlStep (A B : ℝ) (m : ℕ) : ℝ := (B - A) / (m : ℝ)

private lemma pwlStep_pos {A B : ℝ} (hAB : A < B) {m : ℕ} (hm : 0 < m) : 0 < pwlStep A B m :=
  div_pos (sub_pos.mpr hAB) (Nat.cast_pos.mpr hm)

private lemma pwlNode_mono {A B : ℝ} (hAB : A ≤ B) (m : ℕ) : Monotone (pwlNode A B m) :=
  fun _ _ hij ↦ by
    have := sub_nonneg.mpr hAB; have : (_ : ℝ) ≤ _ := Nat.cast_le.mpr hij
    dsimp only [pwlNode]; gcongr

private lemma pwlNode_zero (A B : ℝ) (m : ℕ) : pwlNode A B m 0 = A := by simp [pwlNode]

private lemma pwlNode_last (A B : ℝ) {m : ℕ} (hm : 0 < m) : pwlNode A B m m = B := by
  dsimp only [pwlNode]; rw [div_self (by positivity), one_mul]; ring

private lemma pwlNode_sub (A B : ℝ) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    pwlNode A B m (k + 1) - pwlNode A B m k = pwlStep A B m := by
  dsimp only [pwlNode, pwlStep]; push_cast; field_simp [(Nat.cast_pos.mpr hm).ne']; ring

private lemma pwlNode_nonneg {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (m k : ℕ) :
    0 ≤ pwlNode A B m k :=
  hA.trans ((pwlNode_zero A B m).symm.trans_le (pwlNode_mono hAB m (Nat.zero_le k)))

private def pwlDeriv (A B : ℝ) (m : ℕ) (γ : C(ℝ≥0, ℝ)) (x : ℝ) : ℝ :=
  ∑ k : Fin m, Set.indicator (Ioc (pwlNode A B m k.val) (pwlNode A B m (k.val + 1)))
    (fun _ ↦ (γ (pwlNode A B m (k.val + 1)).toNNReal -
      γ (pwlNode A B m k.val).toNNReal) / pwlStep A B m) x

private def pwlMaxDeriv (A B : ℝ) (m : ℕ) (γ : C(ℝ≥0, ℝ)) : ℝ :=
  ∑ k : Fin m, |(γ (pwlNode A B m (k.val + 1)).toNNReal -
    γ (pwlNode A B m k.val).toNNReal) / pwlStep A B m|

private def pwlNoise (A B : ℝ) (m : ℕ) (γ : C(ℝ≥0, ℝ)) (x : ℝ) : ℝ :=
  γ A.toNNReal + ∫ y in A..x, pwlDeriv A B m γ y

private lemma abs_pwlDeriv_le (A B : ℝ) (m : ℕ) (γ : C(ℝ≥0, ℝ)) (x : ℝ) :
    |pwlDeriv A B m γ x| ≤ pwlMaxDeriv A B m γ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases hx : x ∈ Ioc (pwlNode A B m k.val) (pwlNode A B m (k.val + 1)) <;> simp [hx]

private lemma measurable_pwlDeriv (A B : ℝ) (m : ℕ) (γ : C(ℝ≥0, ℝ)) :
    Measurable (pwlDeriv A B m γ) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc

private lemma integrableOn_pwlDeriv (A B : ℝ) (m : ℕ) (γ : C(ℝ≥0, ℝ)) (a b : ℝ) :
    IntegrableOn (pwlDeriv A B m γ) (Ioc a b) volume :=
  (integrableOn_const (C := pwlMaxDeriv A B m γ) (hs := by simp [Real.volume_Ioc])).mono'
    (measurable_pwlDeriv A B m γ).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (abs_pwlDeriv_le A B m γ x))

private lemma intervalIntegrable_pwlDeriv (A B : ℝ) (m : ℕ) (γ : C(ℝ≥0, ℝ)) (a b : ℝ) :
    IntervalIntegrable (pwlDeriv A B m γ) volume a b :=
  ⟨integrableOn_pwlDeriv A B m γ a b, integrableOn_pwlDeriv A B m γ b a⟩

private lemma pwlDeriv_eqOn_Ioo {A B : ℝ} (hAB : A < B) (m : ℕ) (γ : C(ℝ≥0, ℝ)) (k : Fin m) :
    EqOn (pwlDeriv A B m γ) (fun _ ↦ (γ (pwlNode A B m (k.val + 1)).toNNReal -
      γ (pwlNode A B m k.val).toNNReal) / pwlStep A B m)
      (Ioo (pwlNode A B m k.val) (pwlNode A B m (k.val + 1))) := by
  intro x hx; dsimp only [pwlDeriv]; rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem (Ioo_subset_Ioc_self hx) _
  · intro j _ hjk; refine Set.indicator_of_notMem (fun hj ↦ ?_) _
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · have := pwlNode_mono hAB.le m hlt; linarith [hj.2, hx.1]
    · have := pwlNode_mono hAB.le m hgt; linarith [hj.1, hx.2]
  · intro h; exact (h (Finset.mem_univ k)).elim

private lemma pwlDeriv_ae_eq_Ioc {A B : ℝ} (hAB : A < B) (m : ℕ) (γ : C(ℝ≥0, ℝ)) (k : Fin m) :
    pwlDeriv A B m γ =ᵐ[volume.restrict (Ioc (pwlNode A B m k.val) (pwlNode A B m (k.val + 1)))]
      fun _ ↦ (γ (pwlNode A B m (k.val + 1)).toNNReal -
        γ (pwlNode A B m k.val).toNNReal) / pwlStep A B m := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_of_forall_mem measurableSet_Ioo (pwlDeriv_eqOn_Ioo hAB m γ k)

private lemma pwlNoise_eq_at_node {A B : ℝ} (hAB : A < B) {m : ℕ} (hm : 0 < m)
    (γ : C(ℝ≥0, ℝ)) :
    ∀ k : ℕ, k ≤ m → pwlNoise A B m γ (pwlNode A B m k) = γ (pwlNode A B m k).toNNReal := by
  intro k hk; induction k with
  | zero => simp [pwlNoise, pwlNode_zero]
  | succ k ih =>
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_pwlDeriv A B m γ A (pwlNode A B m k))
      (intervalIntegrable_pwlDeriv A B m γ (pwlNode A B m k) (pwlNode A B m (k + 1)))
    have hstep_le := pwlNode_mono hAB.le m (Nat.le_succ k)
    have hpiece : ∫ y in (pwlNode A B m k)..(pwlNode A B m (k + 1)), pwlDeriv A B m γ y =
        γ (pwlNode A B m (k + 1)).toNNReal - γ (pwlNode A B m k).toNNReal := by
      rw [intervalIntegral.integral_of_le hstep_le,
        integral_congr_ae (pwlDeriv_ae_eq_Ioc hAB m γ ⟨k, hk⟩), setIntegral_const,
        smul_eq_mul, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hstep_le), pwlNode_sub A B hm k]
      exact mul_div_cancel₀ _ (pwlStep_pos hAB hm).ne'
    dsimp only [pwlNoise] at ih ⊢; rw [← hsplit, hpiece]; linarith [ih (Nat.le_of_lt hk)]

private lemma exists_pwl_subinterval {A B : ℝ} (hAB : A < B) {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hx : x ∈ Icc A B) :
    ∃ k : Fin m, x ∈ Icc (pwlNode A B m k.val) (pwlNode A B m (k.val + 1)) := by
  have hrec : ∀ n : ℕ, n ≤ m → x ≤ pwlNode A B m n →
      ∃ k : Fin m, x ∈ Icc (pwlNode A B m k.val) (pwlNode A B m (k.val + 1)) := by
    intro n hn hxn; induction n with
    | zero =>
      refine ⟨⟨0, hm⟩, ?_⟩
      rw [le_antisymm hxn ((pwlNode_zero A B m).symm ▸ hx.1)]
      exact ⟨le_rfl, pwlNode_mono hAB.le m (Nat.le_succ 0)⟩
    | succ n ih =>
      by_cases hprev : x ≤ pwlNode A B m n
      · exact ih (Nat.le_of_lt hn) hprev
      · exact ⟨⟨n, hn⟩, ⟨(not_le.mp hprev).le, hxn⟩⟩
  exact hrec m le_rfl ((pwlNode_last A B hm).symm ▸ hx.2)

private lemma abs_sub_pwlNoise_le_of_incrementRunningMaxAbs {A B : ℝ} (hAB : A < B)
    {m : ℕ} (hm : 0 < m) (γ : C(ℝ≥0, ℝ)) {r : ℝ}
    (hmax : ∀ k : Fin m,
      incrementRunningMaxAbs (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t)
        (pwlNode A B m k.val).toNNReal (pwlNode A B m (k.val + 1)).toNNReal γ ≤ r / 2) :
    ∀ x ∈ Icc A B, |γ x.toNNReal - pwlNoise A B m γ x| ≤ r := by
  intro x hx
  obtain ⟨k, hxk⟩ := exists_pwl_subinterval hAB hm hx
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_pwlDeriv A B m γ A (pwlNode A B m k.val))
    (intervalIntegrable_pwlDeriv A B m γ (pwlNode A B m k.val) x)
  have hk_eq := pwlNoise_eq_at_node hAB hm γ k.val k.isLt.le
  have hpiece : ∫ y in (pwlNode A B m k.val)..x, pwlDeriv A B m γ y =
      ((x - pwlNode A B m k.val) / pwlStep A B m) *
        (γ (pwlNode A B m (k.val + 1)).toNNReal - γ (pwlNode A B m k.val).toNNReal) := by
    have hae : pwlDeriv A B m γ =ᵐ[volume.restrict (Ioc (pwlNode A B m k.val) x)]
        fun _ ↦ (γ (pwlNode A B m (k.val + 1)).toNNReal -
          γ (pwlNode A B m k.val).toNNReal) / pwlStep A B m :=
      (pwlDeriv_ae_eq_Ioc hAB m γ k).filter_mono
        (MeasureTheory.ae_mono
          (Measure.restrict_mono (Ioc_subset_Ioc_right hxk.2) (le_refl volume)))
    rw [intervalIntegral.integral_of_le hxk.1, integral_congr_ae hae, setIntegral_const,
      smul_eq_mul, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxk.1)]
    ring
  have hpwl_x : pwlNoise A B m γ x = γ (pwlNode A B m k.val).toNNReal +
      ((x - pwlNode A B m k.val) / pwlStep A B m) *
        (γ (pwlNode A B m (k.val + 1)).toNNReal - γ (pwlNode A B m k.val).toNNReal) := by
    dsimp only [pwlNoise] at hk_eq ⊢; rw [← hsplit, hpiece, ← add_assoc, hk_eq]
  let t0 : ℝ≥0 := (pwlNode A B m k.val).toNNReal
  let t1 : ℝ≥0 := (pwlNode A B m (k.val + 1)).toNNReal
  have hb1 : |γ x.toNNReal - γ t0| ≤ r / 2 :=
    (le_incrementRunningMaxAbs_of_mem_Icc γ.continuous
      ⟨Real.toNNReal_mono hxk.1, Real.toNNReal_mono hxk.2⟩).trans (hmax k)
  have hb2 : |γ t1 - γ t0| ≤ r / 2 :=
    (le_incrementRunningMaxAbs_of_mem_Icc γ.continuous
      ⟨Real.toNNReal_mono (pwlNode_mono hAB.le m (Nat.le_succ _)), le_rfl⟩).trans (hmax k)
  have hθ_nn : 0 ≤ (x - pwlNode A B m k.val) / pwlStep A B m :=
    div_nonneg (sub_nonneg.mpr hxk.1) (pwlStep_pos hAB hm).le
  have hθ_le : (x - pwlNode A B m k.val) / pwlStep A B m ≤ 1 := by
    rw [div_le_one (pwlStep_pos hAB hm), ← pwlNode_sub A B hm k.val]; linarith [hxk.2]
  rw [show γ x.toNNReal - pwlNoise A B m γ x = (γ x.toNNReal - γ t0) -
      ((x - pwlNode A B m k.val) / pwlStep A B m) * (γ t1 - γ t0) by rw [hpwl_x]; ring]
  calc |(γ x.toNNReal - γ t0) -
          ((x - pwlNode A B m k.val) / pwlStep A B m) * (γ t1 - γ t0)|
      ≤ |γ x.toNNReal - γ t0| +
          |((x - pwlNode A B m k.val) / pwlStep A B m) * (γ t1 - γ t0)| := abs_sub _ _
    _ = |γ x.toNNReal - γ t0| +
          ((x - pwlNode A B m k.val) / pwlStep A B m) * |γ t1 - γ t0| := by
        rw [abs_mul, abs_of_nonneg hθ_nn]
    _ ≤ r / 2 + 1 * (r / 2) := add_le_add hb1 (mul_le_mul hθ_le hb2 (abs_nonneg _) zero_le_one)
    _ = r := by ring

private lemma integral_pwlDeriv_sq {A B : ℝ} (hAB : A < B) {m : ℕ} (hm : 0 < m)
    (γ : C(ℝ≥0, ℝ)) :
    ∫ x in Ioc A B, pwlDeriv A B m γ x ^ 2 =
      ∑ k : Fin m, ((γ (pwlNode A B m (k.val + 1)).toNNReal -
        γ (pwlNode A B m k.val).toNNReal) / Real.sqrt (pwlStep A B m)) ^ 2 := by
  have hint_sq : IntegrableOn (fun x ↦ pwlDeriv A B m γ x ^ 2)
      (Ioc (pwlNode A B m 0) (pwlNode A B m m)) volume := by
    rw [pwlNode_zero, pwlNode_last A B hm]
    exact ((integrableOn_pwlDeriv A B m γ A B).bdd_mul
      (measurable_pwlDeriv A B m γ).aestronglyMeasurable
      (Eventually.of_forall fun x ↦
        (Real.norm_eq_abs _).trans_le (abs_pwlDeriv_le A B m γ x))).congr
      (Eventually.of_forall fun x ↦ by simp [sq])
  have hpart := setIntegral_Ioc_partition (pwlNode_mono hAB.le m) hint_sq
  rw [pwlNode_zero, pwlNode_last A B hm] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hstep_le := pwlNode_mono hAB.le m (Nat.le_succ k.val)
  have hae : (fun x ↦ pwlDeriv A B m γ x ^ 2) =ᵐ[
      volume.restrict (Ioc (pwlNode A B m k.val) (pwlNode A B m (k.val + 1)))]
      fun _ ↦ ((γ (pwlNode A B m (k.val + 1)).toNNReal -
        γ (pwlNode A B m k.val).toNNReal) / pwlStep A B m) ^ 2 :=
    (pwlDeriv_ae_eq_Ioc hAB m γ k).mono fun _ hx ↦ by dsimp only; rw [hx]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hstep_le), pwlNode_sub A B hm k.val]
  have hstep_pos := pwlStep_pos hAB hm
  rw [div_pow, div_pow, Real.sq_sqrt hstep_pos.le]; field_simp [hstep_pos.ne']

private lemma ibp_pwlNoise_airyEval {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) {m : ℕ} (hm : 0 < m)
    (γ : C(ℝ≥0, ℝ)) (v : AiryFormSpace) (hvA : airyEval v A = 0) (hvB : airyEval v B = 0) :
    2 * ∫ x in Ioc A B, pwlNoise A B m γ x * (airyEval v x * (airyDeriv v : ℝ → ℝ) x) =
      -∫ x in Ioc A B, pwlDeriv A B m γ x * airyEval v x ^ 2 := by
  have hV_int0 := intervalIntegrable_of_airyL2 (airyDeriv v) le_rfl (hA.trans hAB.le)
  have hV_ac : AbsolutelyContinuousOnInterval (airyEval v) A B := by
    have h0B : (0 : ℝ) ∈ uIcc 0 B := by
      rw [uIcc_of_le (hA.trans hAB.le)]; exact ⟨le_rfl, hA.trans hAB.le⟩
    have hsub : uIcc A B ⊆ uIcc 0 B := by
      rw [uIcc_of_le (hA.trans hAB.le), uIcc_of_le hAB.le]; exact Icc_subset_Icc_left hA
    exact ((hV_int0.absolutelyContinuousOnInterval_intervalIntegral h0B).mono hsub).congr
      fun x _ ↦ (airyEval_def v x).symm
  have hV2_ac : AbsolutelyContinuousOnInterval (fun x ↦ airyEval v x ^ 2) A B :=
    (hV_ac.mul hV_ac).congr fun x _ ↦ (sq _).symm
  have hL_ac : AbsolutelyContinuousOnInterval (pwlNoise A B m γ) A B :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.add
      ((intervalIntegrable_pwlDeriv A B m γ A B).absolutelyContinuousOnInterval_intervalIntegral'
        left_mem_uIcc)
  have hV2_deriv : ∀ᵐ x, x ∈ uIoc A B →
      HasDerivAt (fun t ↦ airyEval v t ^ 2) (2 * airyEval v x * (airyDeriv v : ℝ → ℝ) x) x := by
    filter_upwards [hV_int0.ae_hasDerivAt_integral] with x hx hx_mem
    rw [uIoc_of_le hAB.le] at hx_mem
    have hx_u : x ∈ uIcc (0 : ℝ) B := by
      rw [uIcc_of_le (hA.trans hAB.le)]; exact ⟨hA.trans hx_mem.1.le, hx_mem.2⟩
    have h0_u : (0 : ℝ) ∈ uIcc (0 : ℝ) B := by
      rw [uIcc_of_le (hA.trans hAB.le)]; exact ⟨le_rfl, hA.trans hAB.le⟩
    have hd : HasDerivAt (airyEval v) ((airyDeriv v : ℝ → ℝ) x) x :=
      (hx hx_u 0 h0_u).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ airyEval_def v t)
    exact (hd.pow 2).congr_deriv (by simp only [Nat.add_one_sub_one, pow_one]; ring)
  have hL_deriv : ∀ᵐ x, x ∈ uIoc A B →
      HasDerivAt (pwlNoise A B m γ) (pwlDeriv A B m γ x) x := by
    let S : Set ℝ := ⋃ k : ℕ, {pwlNode A B m k}
    have hae_notMem : ∀ᵐ x : ℝ, x ∉ S := ae_iff.mpr (by
      simpa only [not_not, Set.ofPred_mem_eq] using
        (Set.countable_iUnion fun _ ↦ Set.countable_singleton _).measure_zero volume)
    filter_upwards [hae_notMem] with x hxS hx_mem
    rw [uIoc_of_le hAB.le] at hx_mem
    obtain ⟨k, hxk⟩ := exists_pwl_subinterval hAB hm (Ioc_subset_Icc_self hx_mem)
    have hne0 : x ≠ pwlNode A B m k.val := fun h ↦ hxS (Set.mem_iUnion.mpr ⟨k.val, h⟩)
    have hne1 : x ≠ pwlNode A B m (k.val + 1) :=
      fun h ↦ hxS (Set.mem_iUnion.mpr ⟨k.val + 1, h⟩)
    have hx_oo : x ∈ Ioo (pwlNode A B m k.val) (pwlNode A B m (k.val + 1)) :=
      ⟨lt_of_le_of_ne hxk.1 hne0.symm, lt_of_le_of_ne hxk.2 hne1⟩
    have hsm : StronglyMeasurableAtFilter (pwlDeriv A B m γ) (𝓝 x) volume :=
      (measurable_pwlDeriv A B m γ).aestronglyMeasurable.stronglyMeasurableAtFilter
    have hca : ContinuousAt (pwlDeriv A B m γ) x := continuousAt_const.congr (by
      filter_upwards [Ioo_mem_nhds hx_oo.1 hx_oo.2] with y hy
      exact (pwlDeriv_eqOn_Ioo hAB m γ k hy).symm)
    exact ((intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_pwlDeriv A B m γ A x)
      hsm hca).const_add (γ A.toNNReal)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hibp := hV2_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hL_ac hV2_deriv hL_deriv
  rw [hvA, hvB, zero_pow two_ne_zero, zero_mul, zero_mul, sub_self, zero_sub,
    intervalIntegral.integral_of_le hAB.le, intervalIntegral.integral_of_le hAB.le] at hibp
  rw [← integral_const_mul]
  have h1 : ∫ x in Ioc A B, 2 * (pwlNoise A B m γ x * (airyEval v x * (airyDeriv v : ℝ → ℝ) x)) =
      ∫ x in Ioc A B, 2 * airyEval v x * (airyDeriv v : ℝ → ℝ) x * pwlNoise A B m γ x :=
    setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have h2 : ∫ x in Ioc A B, airyEval v x ^ 2 * pwlDeriv A B m γ x =
      ∫ x in Ioc A B, pwlDeriv A B m γ x * airyEval v x ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  linarith

private lemma keller_block_chiSq_ge {β : ℝ} (hβ : 0 < β) (γ : C(ℝ≥0, ℝ)) {C : ℝ}
    (hb : IsAdmissibleNoise (fun x ↦ γ x.toNNReal) C) {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B)
    {m : ℕ} (hm : 0 < m) (v : AiryFormSpace) (hv_ne : v ≠ 0)
    (hvA : ∀ x ∈ Icc 0 A, airyEval v x = 0) (hvB : ∀ x ≥ B, airyEval v x = 0)
    {a η r : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1 / 4)
    (hform : betaAiryForm β (fun x ↦ γ x.toNNReal) hb v v ≤
      (-a + Real.pi ^ 2 / 4) * ‖airyFormInclusion v‖ ^ 2)
    (hsup : ∀ x ∈ Icc A B, |γ x.toNNReal - pwlNoise A B m γ x| ≤ r)
    (hr_bd : 4 * r ^ 2 / (β * η) ≤ η * (a + A))
    (hpi_bd : Real.pi ^ 2 / 4 ≤ η * (a + A)) (haA : 0 < a + A) :
    (4 / 3 : ℝ) * β * Real.sqrt (1 - η) * ((1 - 2 * η) * (a + A)) ^ ((3 : ℝ) / 2) ≤
      ∫ x in Ioc A B, pwlDeriv A B m γ x ^ 2 := by
  let b : ℝ → ℝ := fun x ↦ γ x.toNNReal
  have hsubIoc : Ioc A B ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hA.trans_lt hx.1
  have hv_norm_eq : ‖airyFormInclusion v‖ ^ 2 = ∫ x in Ioc A B, airyEval v x ^ 2 := by
    rw [← integral_airyEval_sq v]
    have hae : (fun x ↦ airyEval v x ^ 2) =ᵐ[airyMeasure]
        Set.indicator (Ioc A B) (fun x ↦ airyEval v x ^ 2) := by
      filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
      by_cases hmem : x ∈ Ioc A B
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        rcases le_or_gt x A with hle | hgt
        · rw [hvA x ⟨hx.le, hle⟩, zero_pow two_ne_zero]
        · rw [hvB x (by by_contra! hlt; exact hmem ⟨hgt, hlt.le⟩), zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, airyMeasure_def,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsubIoc]
  have hv_deriv_eq : ‖airyDeriv v‖ ^ 2 = ∫ x in Ioc A B, (airyDeriv v : ℝ → ℝ) x ^ 2 := by
    have hm_eq : (∫ x, (airyDeriv v : ℝ → ℝ) x ^ 2 ∂airyMeasure) =
        ∫ x in Ioi (0 : ℝ), (airyDeriv v : ℝ → ℝ) x ^ 2 :=
      congrArg (fun μ ↦ ∫ x, (airyDeriv v : ℝ → ℝ) x ^ 2 ∂μ) airyMeasure_def
    have hint_all : IntegrableOn (fun x ↦ (airyDeriv v : ℝ → ℝ) x ^ 2) (Ioi (0 : ℝ)) volume :=
      (Lp.memLp (airyDeriv v)).integrable_sq.mono_measure (restrict_le_airyMeasure Subset.rfl)
    have hsplit1 : Ioi (0 : ℝ) = Ioc (0 : ℝ) A ∪ (Ioc A B ∪ Ioi B) := by
      ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun hx ↦ (le_or_gt x A).imp (fun h ↦ ⟨hx, h⟩)
          fun h ↦ (le_or_gt x B).imp (fun hb ↦ ⟨h, hb⟩) id,
        fun h ↦ h.elim And.left fun h ↦ h.elim (fun h ↦ hA.trans_lt h.1)
          (fun h ↦ (hA.trans hAB.le).trans_lt h)⟩
    have hdisj1 : Disjoint (Ioc (0 : ℝ) A) (Ioc A B ∪ Ioi B) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.elim (fun h ↦ not_lt.mpr h1.2 h.1)
        (fun h ↦ not_lt.mpr (h1.2.trans hAB.le) h)
    have hdisj2 : Disjoint (Ioc A B) (Ioi B) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
    have hzeroA : ∫ x in Ioc (0 : ℝ) A, (airyDeriv v : ℝ → ℝ) x ^ 2 = 0 :=
      integral_eq_zero_of_ae ((airyDeriv_ae_zero_Ioc_of_airyEval_eq_zero v le_rfl hvA).mono
        fun _ hx ↦ by dsimp only; rw [hx]; norm_num)
    have hzeroB : ∫ x in Ioi B, (airyDeriv v : ℝ → ℝ) x ^ 2 = 0 :=
      integral_eq_zero_of_ae ((airyDeriv_ae_zero_Ioi_of_airyEval_eq_zero v (hA.trans hAB.le)
        hvB).mono fun _ hx ↦ by dsimp only; rw [hx]; norm_num)
    have hint2 := hint_all.mono_set (fun _ h ↦ hsplit1 ▸ Or.inr h)
    rw [← integral_airyDeriv_sq v, hm_eq, hsplit1, setIntegral_union hdisj1
        (measurableSet_Ioc.union measurableSet_Ioi) (hint_all.mono_set Ioc_subset_Ioi_self) hint2,
      setIntegral_union hdisj2 measurableSet_Ioi
        (hint2.mono_set subset_union_left) (hint2.mono_set subset_union_right),
      hzeroA, hzeroB, zero_add, add_zero]
  let M_pwl := pwlMaxDeriv A B m γ
  have hMpwl : 0 ≤ M_pwl := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let W : ℝ → ℝ := -Set.indicator (Ioc A B) (fun x ↦ (2 / Real.sqrt β) * |pwlDeriv A B m γ x|)
  have hW_meas : AEStronglyMeasurable W airyMeasure :=
    (((continuous_abs.measurable.comp (measurable_pwlDeriv A B m γ)).const_mul
      (2 / Real.sqrt β)).indicator measurableSet_Ioc).neg.aestronglyMeasurable
  have hW_neg_eq : ∀ x, max (-W x) 0 =
      Set.indicator (Ioc A B) (fun x ↦ (2 / Real.sqrt β) * |pwlDeriv A B m γ x|) x := fun x ↦ by
    dsimp only [W]; rw [Pi.neg_apply, neg_neg]
    exact max_eq_left (Set.indicator_nonneg (fun _ _ ↦ by positivity) x)
  have hW_neg : MemLp (fun x ↦ max (-W x) 0) 2 airyMeasure := by
    rw [show (fun x ↦ max (-W x) 0) = Set.indicator (Ioc A B) (fun x ↦
        (2 / Real.sqrt β) * |pwlDeriv A B m γ x|) from funext hW_neg_eq]
    have hdom : MemLp (Set.indicator (Ioc A B) (fun _ : ℝ ↦ (2 / Real.sqrt β) * M_pwl))
        2 airyMeasure := by
      refine memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _ (Or.inr ?_)
      rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
      exact ne_of_lt ((measure_mono inter_subset_left).trans_lt
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
    refine hdom.mono (((continuous_abs.measurable.comp (measurable_pwlDeriv A B m γ)).const_mul
        (2 / Real.sqrt β)).indicator measurableSet_Ioc).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx : x ∈ Ioc A B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)),
        abs_of_nonneg (mul_nonneg (by positivity) hMpwl)]
      exact mul_le_mul_of_nonneg_left (abs_pwlDeriv_le A B m γ x) (by positivity)
    · simp [hx]
  have hWv : Integrable (fun x ↦ W x * airyEval v x ^ 2) airyMeasure := by
    refine (integrable_airyEval_sq v).bdd_mul (c := 2 / Real.sqrt β * M_pwl) hW_meas
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [W]; rw [Pi.neg_apply, abs_neg]
    by_cases hx : x ∈ Ioc A B
    · rw [Set.indicator_of_mem hx, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_pwlDeriv_le A B m γ x) (by positivity)
    · rw [Set.indicator_of_notMem hx, abs_zero]; positivity
  have hW_int_eq : ∫ x, W x * airyEval v x ^ 2 ∂airyMeasure =
      -(2 / Real.sqrt β) * ∫ x in Ioc A B, |pwlDeriv A B m γ x| * airyEval v x ^ 2 := by
    have h1 : (fun x ↦ W x * airyEval v x ^ 2) =
        Set.indicator (Ioc A B) (fun x ↦ -(2 / Real.sqrt β) *
          (|pwlDeriv A B m γ x| * airyEval v x ^ 2)) := by
      ext x; dsimp only [W]
      by_cases hx : x ∈ Ioc A B
      · simp only [Set.indicator_of_mem hx, Pi.neg_apply]; ring
      · simp [hx]
    rw [h1, integral_indicator measurableSet_Ioc, airyMeasure_def,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsubIoc, integral_const_mul]
  have hint_deriv := integrableOn_airyDeriv_sq v (b := B) hA
  have hint_eval2 : IntegrableOn (fun x ↦ airyEval v x ^ 2) (Ioc A B) volume :=
    (integrable_airyEval_sq v).mono_measure (restrict_le_airyMeasure hsubIoc)
  have hint_x := integrableOn_x_mul_airyEval_sq v (b := B) hA
  have hint_b := integrableOn_continuous_mul_airyEval_deriv v (b := B) hA
    (hb.continuousOn.mono fun _ (hx : _ ∈ Icc A B) ↦ hA.trans hx.1)
  have hint_pwl : IntegrableOn (fun x ↦ pwlNoise A B m γ x *
      (airyEval v x * (airyDeriv v : ℝ → ℝ) x)) (Ioc A B) volume := by
    have h_ac : AbsolutelyContinuousOnInterval (pwlNoise A B m γ) A B :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.add
        ((intervalIntegrable_pwlDeriv A B m γ A B).absolutelyContinuousOnInterval_intervalIntegral'
          left_mem_uIcc)
    exact integrableOn_continuous_mul_airyEval_deriv v (b := B) hA
      (by simpa only [uIcc_of_le hAB.le] using h_ac.continuousOn)
  have hint_err : IntegrableOn (fun x ↦ (b x - pwlNoise A B m γ x) *
      (airyEval v x * (airyDeriv v : ℝ → ℝ) x)) (Ioc A B) volume :=
    (hint_b.sub hint_pwl).congr (Eventually.of_forall fun _ ↦ by change (_ : ℝ) - _ = _; ring)
  have hint_pwl_v2 : IntegrableOn (fun x ↦ |pwlDeriv A B m γ x| * airyEval v x ^ 2)
      (Ioc A B) volume :=
    hint_eval2.bdd_mul
      (continuous_abs.measurable.comp (measurable_pwlDeriv A B m γ)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact abs_pwlDeriv_le A B m γ x)
  have hint_pwl_v2' : IntegrableOn (fun x ↦ pwlDeriv A B m γ x * airyEval v x ^ 2)
      (Ioc A B) volume :=
    hint_eval2.bdd_mul (measurable_pwlDeriv A B m γ).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_pwlDeriv_le A B m γ x)
  have hbeta_eq : betaAiryForm β b hb v v =
      ‖airyDeriv v‖ ^ 2 + (∫ x in Ioc A B, x * airyEval v x ^ 2) +
        (2 / Real.sqrt β) * (∫ x in Ioc A B, pwlDeriv A B m γ x * airyEval v x ^ 2) -
        4 * (Real.sqrt β)⁻¹ *
          ∫ x in Ioc A B, (b x - pwlNoise A B m γ x) *
            (airyEval v x * (airyDeriv v : ℝ → ℝ) x) := by
    rw [betaAiryForm_interval_eq_of_eqOn β b hb hA hAB.le v hvA hvB]
    have hsplit1 : ∫ x in Ioc A B, (airyDeriv v x ^ 2 + x * airyEval v x ^ 2 -
        4 * (Real.sqrt β)⁻¹ * b x * (airyEval v x * airyDeriv v x)) =
        (∫ x in Ioc A B, airyDeriv v x ^ 2) + (∫ x in Ioc A B, x * airyEval v x ^ 2) -
          4 * (Real.sqrt β)⁻¹ * ∫ x in Ioc A B, b x * (airyEval v x * airyDeriv v x) := by
      have hint_sum : IntegrableOn
          (fun x ↦ (airyDeriv v : ℝ → ℝ) x ^ 2 + x * airyEval v x ^ 2) (Ioc A B) volume :=
        (hint_deriv.add hint_x).congr (Eventually.of_forall fun _ ↦ rfl)
      have hint_bmul : IntegrableOn (fun x ↦ 4 * (Real.sqrt β)⁻¹ *
          (b x * (airyEval v x * (airyDeriv v : ℝ → ℝ) x))) (Ioc A B) volume :=
        (hint_b.const_mul _).congr (Eventually.of_forall fun _ ↦ rfl)
      calc ∫ x in Ioc A B, (airyDeriv v x ^ 2 + x * airyEval v x ^ 2 -
            4 * (Real.sqrt β)⁻¹ * b x * (airyEval v x * airyDeriv v x))
          = ∫ x in Ioc A B, ((airyDeriv v x ^ 2 + x * airyEval v x ^ 2) -
              4 * (Real.sqrt β)⁻¹ * (b x * (airyEval v x * airyDeriv v x))) :=
            setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
        _ = (∫ x in Ioc A B, airyDeriv v x ^ 2 + x * airyEval v x ^ 2) -
              ∫ x in Ioc A B, 4 * (Real.sqrt β)⁻¹ * (b x * (airyEval v x * airyDeriv v x)) :=
            integral_sub hint_sum hint_bmul
        _ = _ := by rw [integral_add hint_deriv hint_x, integral_const_mul]
    have hsplit2 : ∫ x in Ioc A B, b x * (airyEval v x * airyDeriv v x) =
        (∫ x in Ioc A B, pwlNoise A B m γ x * (airyEval v x * airyDeriv v x)) +
          ∫ x in Ioc A B, (b x - pwlNoise A B m γ x) * (airyEval v x * airyDeriv v x) := by
      rw [← integral_add hint_pwl hint_err]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by change _ = (_ : ℝ) + _; ring
    have hibp := ibp_pwlNoise_airyEval hA hAB hm γ v (hvA A ⟨hA, le_rfl⟩) (hvB B le_rfl)
    have hibp' : 4 * (Real.sqrt β)⁻¹ *
        ∫ x in Ioc A B, pwlNoise A B m γ x * (airyEval v x * airyDeriv v x) =
        -(2 / Real.sqrt β) * ∫ x in Ioc A B, pwlDeriv A B m γ x * airyEval v x ^ 2 := by
      rw [show 4 * (Real.sqrt β)⁻¹ = (2 / Real.sqrt β) * 2 by ring, mul_assoc, hibp]; ring
    rw [hsplit1, hv_deriv_eq, hsplit2, mul_add, hibp']; ring
  have hx_ge : A * ‖airyFormInclusion v‖ ^ 2 ≤ ∫ x in Ioc A B, x * airyEval v x ^ 2 := by
    rw [hv_norm_eq, ← integral_const_mul]
    exact setIntegral_mono_on (hint_eval2.const_mul A) hint_x measurableSet_Ioc
      fun x hx ↦ mul_le_mul_of_nonneg_right hx.1.le (sq_nonneg _)
  have hW_le : ∫ x, W x * airyEval v x ^ 2 ∂airyMeasure ≤
      (2 / Real.sqrt β) * ∫ x in Ioc A B, pwlDeriv A B m γ x * airyEval v x ^ 2 := by
    rw [hW_int_eq, neg_mul, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_neg]
    refine setIntegral_mono_on hint_pwl_v2.neg hint_pwl_v2' measurableSet_Ioc fun x _ ↦ ?_
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le _) (sq_nonneg _)
  have herr_le : |4 * (Real.sqrt β)⁻¹ *
      ∫ x in Ioc A B, (b x - pwlNoise A B m γ x) * (airyEval v x * airyDeriv v x)| ≤
      η * ‖airyDeriv v‖ ^ 2 + η * (a + A) * ‖airyFormInclusion v‖ ^ 2 := by
    have hsqrt_pos := Real.sqrt_pos.mpr hβ
    have hsqrt_η := Real.sqrt_pos.mpr hη₀
    have hint_norm_ad : IntegrableOn (fun x ↦ (4 * (Real.sqrt β)⁻¹ * r) *
        (|airyEval v x| * |(airyDeriv v : ℝ → ℝ) x|)) (Ioc A B) volume :=
      ((integrableOn_airyEval_mul_airyDeriv v (b := B) hA).norm.const_mul
        (4 * (Real.sqrt β)⁻¹ * r)).congr (Eventually.of_forall fun _ ↦ by
          simp only [Real.norm_eq_abs, abs_mul, mul_assoc])
    have habs : |4 * (Real.sqrt β)⁻¹ *
        ∫ x in Ioc A B, (b x - pwlNoise A B m γ x) * (airyEval v x * airyDeriv v x)| ≤
        ∫ x in Ioc A B, (4 * (Real.sqrt β)⁻¹ * r) *
          (|airyEval v x| * |(airyDeriv v : ℝ → ℝ) x|) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (Real.sqrt β)⁻¹)]
      refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)).trans ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_err.norm.const_mul _) hint_norm_ad
        measurableSet_Ioc fun x hx ↦ ?_
      have hx_ab := hsup x (Ioc_subset_Icc_self hx)
      dsimp only [b]; rw [abs_mul, abs_mul, mul_assoc (4 * (Real.sqrt β)⁻¹) r]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hx_ab (by positivity)) (by positivity)
    have hyoung : ∫ x in Ioc A B, (4 * (Real.sqrt β)⁻¹ * r) *
          (|airyEval v x| * |(airyDeriv v : ℝ → ℝ) x|) ≤
        η * ‖airyDeriv v‖ ^ 2 + η * (a + A) * ‖airyFormInclusion v‖ ^ 2 := by
      have h_int := setIntegral_mono_on hint_norm_ad ((hint_deriv.const_mul η).add
        (hint_eval2.const_mul (η * (a + A)))) measurableSet_Ioc fun x _ ↦ by
        have hsq := sq_nonneg (Real.sqrt η * |(airyDeriv v : ℝ → ℝ) x| -
          (2 * r / (Real.sqrt β * Real.sqrt η)) * |airyEval v x|)
        have ht1 : (Real.sqrt η * |(airyDeriv v : ℝ → ℝ) x|) ^ 2 =
            η * (airyDeriv v : ℝ → ℝ) x ^ 2 := by rw [mul_pow, Real.sq_sqrt hη₀.le, sq_abs]
        have ht2 : ((2 * r / (Real.sqrt β * Real.sqrt η)) * |airyEval v x|) ^ 2 =
            (4 * r ^ 2 / (β * η)) * airyEval v x ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hβ.le, Real.sq_sqrt hη₀.le, sq_abs]
          ring
        have ht3 : 2 * (Real.sqrt η * |(airyDeriv v : ℝ → ℝ) x|) *
            ((2 * r / (Real.sqrt β * Real.sqrt η)) * |airyEval v x|) =
            (4 * (Real.sqrt β)⁻¹ * r) * (|airyEval v x| * |(airyDeriv v : ℝ → ℝ) x|) := by
          field_simp [hsqrt_pos.ne', hsqrt_η.ne']; ring
        exact (by linarith : (4 * (Real.sqrt β)⁻¹ * r) *
          (|airyEval v x| * |(airyDeriv v : ℝ → ℝ) x|) ≤ η * (airyDeriv v : ℝ → ℝ) x ^ 2 +
            (4 * r ^ 2 / (β * η)) * airyEval v x ^ 2).trans
          (add_le_add_right (mul_le_mul_of_nonneg_right hr_bd (sq_nonneg _)) _)
      dsimp only [Pi.add_apply] at h_int
      rw [integral_add (hint_deriv.const_mul η) (hint_eval2.const_mul (η * (a + A))),
        integral_const_mul, integral_const_mul, integral_const_mul, ← hv_deriv_eq, ← hv_norm_eq]
        at h_int
      rw [integral_const_mul]; exact h_int
    exact habs.trans hyoung
  have herr_neg : -(η * ‖airyDeriv v‖ ^ 2 + η * (a + A) * ‖airyFormInclusion v‖ ^ 2) ≤
      -(4 * (Real.sqrt β)⁻¹ *
        ∫ x in Ioc A B, (b x - pwlNoise A B m γ x) *
          (airyEval v x * (airyDeriv v : ℝ → ℝ) x)) := by linarith [(abs_le.mp herr_le).2]
  have hsub_keller : (1 - η) * ‖airyDeriv v‖ ^ 2 + ∫ x, W x * airyEval v x ^ 2 ∂airyMeasure ≤
      -((1 - 2 * η) * (a + A)) * ‖airyFormInclusion v‖ ^ 2 := by
    have hpi_mul := mul_le_mul_of_nonneg_right hpi_bd (sq_nonneg ‖airyFormInclusion v‖)
    nlinarith
  have h_keller := keller_ground_state_potential_bound hW_neg
    (by linarith : 0 < 1 - η) (mul_pos (by linarith : 0 < 1 - 2 * η) haA) hv_ne hWv hsub_keller
  have hW_sq_eq : ∫ x, max (-W x) 0 ^ 2 ∂airyMeasure =
      (4 / β) * ∫ x in Ioc A B, pwlDeriv A B m γ x ^ 2 := by
    have h1 : (fun x ↦ max (-W x) 0 ^ 2) =
        Set.indicator (Ioc A B) (fun x ↦ (4 / β) * pwlDeriv A B m γ x ^ 2) := by
      ext x; rw [hW_neg_eq x]
      by_cases hx : x ∈ Ioc A B
      · simp only [Set.indicator_of_mem hx, mul_pow, div_pow, Real.sq_sqrt hβ.le, sq_abs]; ring
      · simp [hx]
    rw [h1, integral_indicator measurableSet_Ioc, airyMeasure_def,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsubIoc, integral_const_mul]
  rw [hW_sq_eq] at h_keller
  have hmul := mul_le_mul_of_nonneg_left h_keller (div_nonneg hβ.le (by norm_num : (0 : ℝ) ≤ 4))
  rwa [show (β / 4) * ((16 / 3 : ℝ) * Real.sqrt (1 - η) *
        ((1 - 2 * η) * (a + A)) ^ ((3 : ℝ) / 2)) =
      (4 / 3 : ℝ) * β * Real.sqrt (1 - η) * ((1 - 2 * η) * (a + A)) ^ ((3 : ℝ) / 2) by ring,
    show (β / 4) * ((4 / β) * ∫ x in Ioc A B, pwlDeriv A B m γ x ^ 2) =
      ∫ x in Ioc A B, pwlDeriv A B m γ x ^ 2 by field_simp [hβ.ne']] at hmul

/-! ### Block tail probability bounds and asymptotic right-tail theorems -/

private lemma measureReal_bad_reflection_le {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B)
    {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) :
    canonicalWienerMeasure.real {γ : C(ℝ≥0, ℝ) | ∃ k : Fin m,
        r / 2 < incrementRunningMaxAbs (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t)
          (pwlNode A B m k.val).toNNReal (pwlNode A B m (k.val + 1)).toNNReal γ} ≤
      4 * (m : ℝ) * Real.exp (-(r / 2) ^ 2 / (2 * pwlStep A B m)) := by
  let W : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ ω t
  let E : Fin m → Set C(ℝ≥0, ℝ) := fun k ↦ {γ | r / 2 < incrementRunningMaxAbs W
    (pwlNode A B m k.val).toNNReal (pwlNode A B m (k.val + 1)).toNNReal γ}
  have hW := isPreBrownianReal_eval_canonicalWienerMeasure
  have hW_meas : ∀ u, StronglyMeasurable (W u) := fun u ↦
    (ContinuousMap.measurable_eval u).stronglyMeasurable
  have hW_cont : ∀ ω : C(ℝ≥0, ℝ), Continuous (W · ω) := fun ω ↦ ω.continuous
  have hsub : {γ : C(ℝ≥0, ℝ) | ∃ k : Fin m, r / 2 < incrementRunningMaxAbs W
      (pwlNode A B m k.val).toNNReal (pwlNode A B m (k.val + 1)).toNNReal γ} =
      ⋃ k : Fin m, E k := by ext γ; simp [E]
  have hterm (k : Fin m) : canonicalWienerMeasure.real (E k) ≤
      4 * Real.exp (-(r / 2) ^ 2 / (2 * pwlStep A B m)) := by
    have hk_nn0 := pwlNode_nonneg hA hAB.le m k.val
    have hk_nn1 := pwlNode_nonneg hA hAB.le m (k.val + 1)
    have hlt_real : pwlNode A B m k.val < pwlNode A B m (k.val + 1) := by
      have hstep := pwlStep_pos hAB hm; linarith [pwlNode_sub A B hm k.val]
    have hlt_nn : (pwlNode A B m k.val).toNNReal < (pwlNode A B m (k.val + 1)).toNNReal :=
      (Real.toNNReal_lt_toNNReal_iff (hk_nn0.trans_lt hlt_real)).mpr hlt_real
    have hcoe_diff : ((pwlNode A B m (k.val + 1)).toNNReal : ℝ) -
        ((pwlNode A B m k.val).toNNReal : ℝ) = pwlStep A B m := by
      rw [Real.coe_toNNReal _ hk_nn1, Real.coe_toNNReal _ hk_nn0, pwlNode_sub A B hm k.val]
    simpa only [hcoe_diff] using
      hW.measureReal_lt_incrementRunningMaxAbs_le hW_meas hW_cont hlt_nn (div_nonneg hr zero_le_two)
  rw [hsub]
  calc canonicalWienerMeasure.real (⋃ k : Fin m, E k)
      ≤ ∑ k : Fin m, canonicalWienerMeasure.real (E k) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _k : Fin m, 4 * Real.exp (-(r / 2) ^ 2 / (2 * pwlStep A B m)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 4 * (m : ℝ) * Real.exp (-(r / 2) ^ 2 / (2 * pwlStep A B m)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma measureReal_bad_chiSq_le {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B)
    {m : ℕ} (hm : 0 < m) {X : ℝ} (hX : (m : ℝ) < X) :
    canonicalWienerMeasure.real {γ : C(ℝ≥0, ℝ) |
        X ≤ ∫ x in Ioc A B, pwlDeriv A B m γ x ^ 2} ≤
      Real.exp (-(m : ℝ) * ((X / (m : ℝ) - 1) - Real.log (1 + (X / (m : ℝ) - 1))) / 2) := by
  let h : ℝ := pwlStep A B m
  have hh_pos : 0 < h := pwlStep_pos hAB hm
  let τ : ℕ → ℝ≥0 := fun k ↦ (pwlNode A B m k).toNNReal
  let grid : ℕ → ℝ≥0 := fun k ↦ τ (min k m)
  have hgrid_mono : Monotone grid := fun _ _ hij ↦
    Real.toNNReal_mono (pwlNode_mono hAB.le m (min_le_min_right m hij))
  have hind_fin : iIndepFun (fun (k : Fin m) (γ : C(ℝ≥0, ℝ)) ↦
      (γ (τ (k.val + 1)) - γ (τ k.val)) / Real.sqrt h) canonicalWienerMeasure := by
    have hcomp := (isPreBrownianReal_eval_canonicalWienerMeasure.hasIndepIncrements.nat
      hgrid_mono).precomp (ι' := Fin m) Fin.val_injective |>.comp
      (fun (_ : Fin m) (y : ℝ) ↦ y / Real.sqrt h) (fun _ ↦ measurable_id.div_const _)
    refine hcomp.congr fun k ↦ .of_forall fun γ ↦ ?_
    dsimp only [Function.comp_apply, grid]
    rw [min_eq_left (by omega : k.val ≤ m), min_eq_left (by omega : k.val + 1 ≤ m)]
  have hlaw_Z (k : Fin m) : HasLaw (fun γ : C(ℝ≥0, ℝ) ↦
      (γ (τ (k.val + 1)) - γ (τ k.val)) / Real.sqrt h)
      (gaussianReal 0 1) canonicalWienerMeasure := by
    have hsub := isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_sub (τ (k.val + 1)) (τ k.val)
    have hcoe_diff : (τ (k.val + 1) : ℝ) - (τ k.val : ℝ) = h := by
      dsimp only [τ, h]
      rw [Real.coe_toNNReal _ (pwlNode_nonneg hA hAB.le m (k.val + 1)),
        Real.coe_toNNReal _ (pwlNode_nonneg hA hAB.le m k.val), pwlNode_sub A B hm k.val]
    have hm_inv : Measurable (fun y : ℝ ↦ (Real.sqrt h)⁻¹ * y) := measurable_const_mul _
    refine ⟨(hm_inv.aemeasurable.comp_aemeasurable hsub.aemeasurable).congr
        (Eventually.of_forall fun γ ↦ by simp [div_eq_inv_mul]), ?_⟩
    have hmap_eq : canonicalWienerMeasure.map (fun γ : C(ℝ≥0, ℝ) ↦
        (γ (τ (k.val + 1)) - γ (τ k.val)) / Real.sqrt h) =
        (canonicalWienerMeasure.map
          ((fun γ : C(ℝ≥0, ℝ) ↦ γ (τ (k.val + 1))) -
            (fun γ : C(ℝ≥0, ℝ) ↦ γ (τ k.val)))).map
          (fun y ↦ (Real.sqrt h)⁻¹ * y) := by
      have hcomp : (fun γ : C(ℝ≥0, ℝ) ↦ (γ (τ (k.val + 1)) - γ (τ k.val)) / Real.sqrt h) =
          (fun y ↦ (Real.sqrt h)⁻¹ * y) ∘
            ((fun γ : C(ℝ≥0, ℝ) ↦ γ (τ (k.val + 1))) -
              (fun γ : C(ℝ≥0, ℝ) ↦ γ (τ k.val))) :=
        funext fun γ ↦ by simp [div_eq_inv_mul]
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hm_inv.aemeasurable hsub.aemeasurable]
    rw [hmap_eq, hsub.map_eq, gaussianReal_map_const_mul, mul_zero]
    congr 1; ext
    simp [NNReal.coe_mul, Real.dist_eq, hcoe_diff, abs_of_pos hh_pos, inv_pow,
      Real.sq_sqrt hh_pos.le, inv_mul_cancel₀ hh_pos.ne']
  have hlaw_chi := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hind_fin hlaw_Z
  rw [Fintype.card_fin] at hlaw_chi
  have heq_set : {γ : C(ℝ≥0, ℝ) | X ≤ ∫ x in Ioc A B, pwlDeriv A B m γ x ^ 2} =
      (fun γ ↦ ∑ k : Fin m, ((γ (τ (k.val + 1)) - γ (τ k.val)) / Real.sqrt h) ^ 2) ⁻¹'
        Ici X := by
    ext γ; simp only [mem_ofPred_eq, mem_preimage, mem_Ici, integral_pwlDeriv_sq hAB hm γ]; rfl
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 := measureReal_chiSquaredMeasure_Ici_le_exp hm_pos
    (sub_pos.mpr ((one_lt_div hm_pos).mpr hX))
  rw [show (1 + (X / (m : ℝ) - 1)) * (m : ℝ) = X by field_simp [hm_pos.ne']; ring] at h1
  rw [heq_set]
  exact (hlaw_chi.measureReal_eq (measurableSet_Ici : MeasurableSet (Ici X))).trans_le h1

private lemma rpow_three_halves_add_nat_le {a : ℝ} (ha : 1 ≤ a) (j : ℕ) :
    a ^ (3 / 2 : ℝ) + ((j - 1 : ℕ) : ℝ) ≤ (a + ((j - 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
  rcases eq_or_ne j 0 with rfl | _
  · simp
  · let y : ℝ := ((j - 1 : ℕ) : ℝ)
    have hy_nn : 0 ≤ y := Nat.cast_nonneg _
    have ha_pos : 0 < a := zero_lt_one.trans_le ha
    have hay_pos : 0 < a + y := by linarith
    have ha_sq : (a ^ (3 / 2 : ℝ)) ^ 2 = a ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha_pos.le]; norm_num
    have hy_sq : ((a + y) ^ (3 / 2 : ℝ)) ^ 2 = (a + y) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hay_pos.le]; norm_num
    have h1 : a ^ (3 / 2 : ℝ) ≤ a ^ 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have hsqa : Real.sqrt a ≤ a := by rw [Real.sqrt_le_iff]; exact ⟨ha_pos.le, by nlinarith⟩
      nlinarith
    have hLHS_sq : (a ^ (3 / 2 : ℝ) + y) ^ 2 ≤ ((a + y) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [hy_sq, add_sq, ha_sq]
      nlinarith [sq_nonneg y, mul_nonneg ha_pos.le (sq_nonneg y), pow_nonneg hy_nn 3]
    have hle := Real.sqrt_le_sqrt hLHS_sq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.rpow_nonneg hay_pos.le _)] at hle

private lemma block_bad_events_measureReal_le {β η cη R_rate C_ref a : ℝ} {M₀ : ℕ}
    (hβ : 0 < β) (hη₀ : 0 < η) (hη_le : η ≤ 1 / 16) (hcη_pos : 0 < cη)
    (hR_eq : R_rate = (2 / 3 : ℝ) * β * cη * (1 - 2 * η)) (hR_ub : R_rate ≤ (5 / 6 : ℝ) * β)
    (hM₀_ge : 64 / η ^ 2 ≤ (M₀ : ℝ)) (hM₀_pos : 0 < M₀)
    (hC_ref_eq : C_ref = 24 * ((M₀ : ℝ) + 1) / β)
    (ha1 : 1 ≤ a) (ha_m : 2 * ((M₀ : ℝ) + 1) / ((4 / 3 : ℝ) * β * cη) ≤ a)
    (ha_l : ((M₀ : ℝ) + 1) * (-Real.log η) / (η * ((4 / 3 : ℝ) * β * cη)) ≤ a) (j : ℕ) :
    let A : ℝ := ((j - 1 : ℕ) : ℝ)
    let B : ℝ := ((j + 1 : ℕ) : ℝ)
    let m : ℕ := Nat.ceil ((M₀ : ℝ) * Real.sqrt (a + A))
    let r : ℝ := (1 / 2 : ℝ) * η * Real.sqrt (β * (a + A))
    let X : ℝ := (4 / 3 : ℝ) * β * cη * (a + A) ^ (3 / 2 : ℝ)
    canonicalWienerMeasure.real {γ : C(ℝ≥0, ℝ) | ∃ k : Fin m,
        r / 2 < incrementRunningMaxAbs (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t)
          (pwlNode A B m k.val).toNNReal (pwlNode A B m (k.val + 1)).toNNReal γ} ≤
      C_ref * Real.exp (-R_rate * (a + A) ^ (3 / 2 : ℝ)) ∧
    canonicalWienerMeasure.real {γ : C(ℝ≥0, ℝ) | X ≤ ∫ x in Ioc A B, pwlDeriv A B m γ x ^ 2} ≤
      Real.exp (-R_rate * (a + A) ^ (3 / 2 : ℝ)) := by
  intro A B m r X
  have hC_ref_pos : 0 < C_ref := by rw [hC_ref_eq]; positivity
  have hA_nn : 0 ≤ A := Nat.cast_nonneg _
  have hAB : A < B := by dsimp only [A, B]; exact_mod_cast (by omega : j - 1 < j + 1)
  have hAB_sub : B - A ≤ 2 := by
    dsimp only [A, B]; rcases j with _ | j <;> [norm_num; (push_cast; linarith)]
  have haA_ge : 1 ≤ a + A := by linarith
  have haA_pos : 0 < a + A := by linarith
  have hm_ge : (M₀ : ℝ) * Real.sqrt (a + A) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 0 < m := by
    rw [← Nat.cast_pos (α := ℝ)]
    exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hM₀_pos) (Real.sqrt_pos.mpr haA_pos)) hm_ge
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_ub : (m : ℝ) ≤ ((M₀ : ℝ) + 1) * Real.sqrt (a + A) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (M₀ : ℝ) * Real.sqrt (a + A))
    have hsq1 : 1 ≤ Real.sqrt (a + A) := Real.one_le_sqrt.mpr haA_ge
    change (m : ℝ) < _ at hlt; linarith
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have h_rpow32 : (a + A) ^ (3 / 2 : ℝ) = (a + A) * Real.sqrt (a + A) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add haA_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hm_lt_X : (m : ℝ) < X := by
    dsimp only [X]; rw [h_rpow32]
    have h1 : ((M₀ : ℝ) + 1) < (4 / 3 : ℝ) * β * cη * (a + A) := by
      have h2 := (div_le_iff₀ (by positivity : 0 < (4 / 3 : ℝ) * β * cη)).mp ha_m
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : a ≤ a + A)
        (by positivity : 0 ≤ (4 / 3 : ℝ) * β * cη)]
    exact hm_ub.trans_lt ((mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr haA_pos)).trans_eq
      (by ring))
  constructor
  · have hexp_ge : β * (a + A) ^ (3 / 2 : ℝ) ≤ (r / 2) ^ 2 / (2 * pwlStep A B m) := by
      have h8h : 8 * pwlStep A B m ≤ 16 / (m : ℝ) :=
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hAB_sub hm_pos_r.le)
          (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring)
      have hdiv_ge : r ^ 2 / (16 / (m : ℝ)) ≤ (r / 2) ^ 2 / (2 * pwlStep A B m) := by
        have hstep_pos := pwlStep_pos hAB hm_pos
        rw [show (r / 2) ^ 2 / (2 * pwlStep A B m) = r ^ 2 / (8 * pwlStep A B m) by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h8h
      have hr2 : r ^ 2 / (16 / (m : ℝ)) = (η ^ 2 * (m : ℝ) / 64) * (β * (a + A)) := by
        dsimp only [r]; rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hβ haA_pos).le]
        field_simp [hm_pos_r.ne']; ring
      have hm_eta : Real.sqrt (a + A) ≤ η ^ 2 * (m : ℝ) / 64 := by
        have h64 := mul_le_mul_of_nonneg_right hM₀_ge (Real.sqrt_nonneg (a + A))
        have hge' := mul_le_mul_of_nonneg_left (h64.trans hm_ge) (by positivity : 0 ≤ η ^ 2 / 64)
        have hcancel : (η ^ 2 / 64) * (64 / η ^ 2 * Real.sqrt (a + A)) = Real.sqrt (a + A) := by
          field_simp [hη₀.ne']
        linarith [hcancel, show (η ^ 2 / 64) * (m : ℝ) = η ^ 2 * (m : ℝ) / 64 by ring]
      have hfin : β * (a + A) ^ (3 / 2 : ℝ) ≤ r ^ 2 / (16 / (m : ℝ)) := by
        rw [hr2, h_rpow32]
        nlinarith [mul_le_mul_of_nonneg_right hm_eta (mul_pos hβ haA_pos).le]
      exact hfin.trans hdiv_ge
    have hm_exp : 4 * (m : ℝ) ≤ C_ref * Real.exp ((1 / 6 : ℝ) * β * (a + A) ^ (3 / 2 : ℝ)) := by
      have hsq_le : Real.sqrt (a + A) ≤ (a + A) ^ (3 / 2 : ℝ) := by
        rw [h_rpow32]; exact le_mul_of_one_le_left (Real.sqrt_nonneg _) haA_ge
      have ht_le : (1 / 6 : ℝ) * β * (a + A) ^ (3 / 2 : ℝ) ≤
          Real.exp ((1 / 6 : ℝ) * β * (a + A) ^ (3 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp ((1 / 6 : ℝ) * β * (a + A) ^ (3 / 2 : ℝ))]
      calc 4 * (m : ℝ) ≤ 4 * (((M₀ : ℝ) + 1) * Real.sqrt (a + A)) :=
            mul_le_mul_of_nonneg_left hm_ub zero_le_four
        _ ≤ 4 * (((M₀ : ℝ) + 1) * (a + A) ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq_le (by positivity)) zero_le_four
        _ = C_ref * ((1 / 6 : ℝ) * β * (a + A) ^ (3 / 2 : ℝ)) := by
            rw [hC_ref_eq]; field_simp [hβ.ne']; ring
        _ ≤ C_ref * Real.exp ((1 / 6 : ℝ) * β * (a + A) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left ht_le hC_ref_pos.le
    calc canonicalWienerMeasure.real _
        ≤ 4 * (m : ℝ) * Real.exp (-(r / 2) ^ 2 / (2 * pwlStep A B m)) :=
          measureReal_bad_reflection_le hA_nn hAB hm_pos hr_pos.le
      _ ≤ (C_ref * Real.exp ((1 / 6 : ℝ) * β * (a + A) ^ (3 / 2 : ℝ))) *
            Real.exp (-(β * (a + A) ^ (3 / 2 : ℝ))) := by
          refine mul_le_mul hm_exp (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
          rw [neg_div]; exact neg_le_neg hexp_ge
      _ = C_ref * Real.exp (-((5 / 6 : ℝ) * β) * (a + A) ^ (3 / 2 : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ C_ref * Real.exp (-R_rate * (a + A) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (neg_le_neg hR_ub) (Real.rpow_nonneg haA_pos.le _))) hC_ref_pos.le
  · refine (measureReal_bad_chiSq_le hA_nn hAB hm_pos hm_lt_X).trans (Real.exp_le_exp.mpr ?_)
    have hX_pos : 0 < X := hm_pos_r.trans hm_lt_X
    have hlog_sub := Real.log_le_sub_one_of_pos (mul_pos hη₀ (div_pos hX_pos hm_pos_r))
    rw [Real.log_mul hη₀.ne' (div_pos hX_pos hm_pos_r).ne'] at hlog_sub
    have hmul_log : (m : ℝ) * Real.log (X / (m : ℝ)) ≤
        η * X - (m : ℝ) + (m : ℝ) * (-Real.log η) := by
      have hm_mul := mul_le_mul_of_nonneg_left hlog_sub hm_pos_r.le
      rw [show (m : ℝ) * (η * (X / (m : ℝ)) - 1) = η * X - (m : ℝ) by
        field_simp [hm_pos_r.ne']] at hm_mul
      linarith
    have hmlog_le : (m : ℝ) * (-Real.log η) ≤ η * X := by
      dsimp only [X]; rw [h_rpow32]
      have h1 : ((M₀ : ℝ) + 1) * (-Real.log η) ≤ η * ((4 / 3 : ℝ) * β * cη) * (a + A) := by
        have h2 := (div_le_iff₀ (by positivity : 0 < η * ((4 / 3 : ℝ) * β * cη))).mp ha_l
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : a ≤ a + A)
          (by positivity : 0 ≤ η * ((4 / 3 : ℝ) * β * cη))]
      have hneg_log : 0 ≤ -Real.log η := by
        have : Real.log η ≤ 0 := Real.log_nonpos hη₀.le (by linarith); linarith
      calc (m : ℝ) * (-Real.log η) ≤ ((M₀ : ℝ) + 1) * Real.sqrt (a + A) * (-Real.log η) :=
            mul_le_mul_of_nonneg_right hm_ub hneg_log
        _ ≤ (η * ((4 / 3 : ℝ) * β * cη) * (a + A)) * Real.sqrt (a + A) := by
            rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = η * ((4 / 3 : ℝ) * β * cη * ((a + A) * Real.sqrt (a + A))) := by ring
    have hexp_lb : 2 * R_rate * (a + A) ^ (3 / 2 : ℝ) ≤
        (m : ℝ) * ((X / (m : ℝ) - 1) - Real.log (1 + (X / (m : ℝ) - 1))) := by
      rw [show 1 + (X / (m : ℝ) - 1) = X / (m : ℝ) by ring, mul_sub,
        show (m : ℝ) * (X / (m : ℝ) - 1) = X - (m : ℝ) by field_simp [hm_pos_r.ne'],
        show (1 - 2 * η) * X = 2 * R_rate * (a + A) ^ (3 / 2 : ℝ) by
          rw [hR_eq]; dsimp only [X]; ring |>.symm]
      linarith
    linarith

/-- **Asymptotic Tracy--Widom `β` right-tail upper bound**: for every `β > 0` and `ε > 0`,
eventually as `a → +∞`, `a ^ (-3 / 2) * Real.log ((twBetaLaw β).real (Ioi a)) ≤ -(2 / 3) * β + ε`.
-/
theorem eventually_rpow_neg_three_halves_mul_log_twBetaLaw_Ioi_le {β : ℝ} (hβ : 0 < β)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop,
      a ^ (-(3 : ℝ) / 2) * Real.log ((twBetaLaw β).real (Ioi a)) ≤ -((2 / 3 : ℝ) * β) + ε := by
  let η : ℝ := min (1 / 16 : ℝ) (ε / (32 * β + 1))
  have hη₀ : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη_le16 : η ≤ 1 / 16 := min_le_left _ _
  have hη_leε : η ≤ ε / (32 * β + 1) := min_le_right _ _
  have hη₁ : η < 1 / 4 := hη_le16.trans_lt (by norm_num)
  have h1η : 0 < 1 - η := by linarith
  have h12η : 0 < 1 - 2 * η := by linarith
  let cη : ℝ := Real.sqrt (1 - η) * (1 - 2 * η) ^ (3 / 2 : ℝ)
  have hcη_lb : 1 - 6 * η ≤ cη := by
    have hsq1 : 1 - η ≤ Real.sqrt (1 - η) := by rw [Real.le_sqrt' h1η]; nlinarith
    have hsq2 : (1 - 2 * η) ^ 2 ≤ (1 - 2 * η) ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h12η, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have h2 : 1 - 2 * η ≤ Real.sqrt (1 - 2 * η) := by rw [Real.le_sqrt' h12η]; nlinarith
      nlinarith
    have hmul := mul_le_mul hsq1 hsq2 (sq_nonneg _) (Real.sqrt_nonneg _)
    change _ ≤ cη at hmul; nlinarith [sq_nonneg η, mul_nonneg (sq_nonneg η) h1η.le]
  have hcη_pos : 1 / 2 < cη := by linarith
  have hcη_ub : cη ≤ 1 := (mul_le_mul (Real.sqrt_le_one.mpr (by linarith))
    (Real.rpow_le_one h12η.le (by linarith) (by norm_num)) (by positivity) zero_le_one).trans_eq
    (one_mul 1)
  let R_rate : ℝ := (2 / 3 : ℝ) * β * cη * (1 - 2 * η)
  have hR_lb : (2 / 3 : ℝ) * β * (1 - 8 * η) ≤ R_rate := by
    have h2 := mul_le_mul_of_nonneg_right hcη_lb h12η.le
    dsimp only [R_rate]; nlinarith [sq_nonneg η, mul_nonneg hβ.le h12η.le]
  have hR_eps : (2 / 3 : ℝ) * β - ε / 2 < R_rate := by
    have hmul := mul_le_mul_of_nonneg_left hη_leε (by positivity : 0 ≤ (16 / 3 : ℝ) * β)
    have hlt : (16 / 3 : ℝ) * β * (ε / (32 * β + 1)) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
    linarith
  have hR_pos : 0 < R_rate := by dsimp only [R_rate]; positivity
  have hR_ub : R_rate ≤ (2 / 3 : ℝ) * β := by
    have h1 : cη * (1 - 2 * η) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hcη_ub h12η.le).trans (by linarith)
    dsimp only [R_rate]; nlinarith
  let M₀ : ℕ := Nat.ceil (64 / η ^ 2)
  have hM₀_ge : 64 / η ^ 2 ≤ (M₀ : ℝ) := Nat.le_ceil _
  have hM₀_pos : 0 < M₀ := by
    rw [← Nat.cast_pos (α := ℝ)]; exact lt_of_lt_of_le (by positivity) hM₀_ge
  let C_ref : ℝ := 24 * ((M₀ : ℝ) + 1) / β
  let C_tot : ℝ := (C_ref + 1) * (1 + (1 - Real.exp (-R_rate))⁻¹)
  have hC_tot_pos : 0 < C_tot := by
    have : 0 < (1 - Real.exp (-R_rate))⁻¹ :=
      inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hR_pos)))
    positivity
  let a₁ : ℝ := max 1 (max (Real.pi ^ 2 / (4 * η))
    (max (2 * ((M₀ : ℝ) + 1) / ((4 / 3 : ℝ) * β * cη))
      (((M₀ : ℝ) + 1) * (-Real.log η) / (η * ((4 / 3 : ℝ) * β * cη)))))
  have hev_log : ∀ᶠ a : ℝ in atTop, Real.log C_tot * a ^ (-(3 / 2 : ℝ)) ≤ ε / 2 :=
    (by simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (Real.log C_tot) :
        Tendsto (fun a : ℝ ↦ Real.log C_tot * a ^ (-(3 / 2 : ℝ))) atTop (𝓝 0)).eventually
      (Iic_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop a₁, hev_log] with a ha_ge ha_log
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha_ge
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have ha_pi : Real.pi ^ 2 / (4 * η) ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha_ge
  have ha_m : 2 * ((M₀ : ℝ) + 1) / ((4 / 3 : ℝ) * β * cη) ≤ a :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha_ge
  have ha_l : ((M₀ : ℝ) + 1) * (-Real.log η) / (η * ((4 / 3 : ℝ) * β * cη)) ≤ a :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha_ge
  let A_blk : ℕ → ℝ := fun j ↦ ((j - 1 : ℕ) : ℝ)
  let B_blk : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ)
  let m_blk : ℕ → ℕ := fun j ↦ Nat.ceil ((M₀ : ℝ) * Real.sqrt (a + A_blk j))
  let r_blk : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) * η * Real.sqrt (β * (a + A_blk j))
  let X_blk : ℕ → ℝ := fun j ↦ (4 / 3 : ℝ) * β * cη * (a + A_blk j) ^ (3 / 2 : ℝ)
  have hA_nn (j : ℕ) : 0 ≤ A_blk j := Nat.cast_nonneg _
  have hAB (j : ℕ) : A_blk j < B_blk j := by
    dsimp only [A_blk, B_blk]; exact_mod_cast (by omega : j - 1 < j + 1)
  have haA_pos (j : ℕ) : 0 < a + A_blk j := by linarith [hA_nn j]
  have hm_pos (j : ℕ) : 0 < m_blk j := Nat.cast_pos.mp
    (lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hM₀_pos) (Real.sqrt_pos.mpr (haA_pos j)))
      (Nat.le_ceil _))
  have hr_bd (j : ℕ) : 4 * r_blk j ^ 2 / (β * η) ≤ η * (a + A_blk j) := by
    dsimp only [r_blk]; rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hβ (haA_pos j)).le]
    field_simp [hβ.ne', hη₀.ne']; linarith [mul_nonneg hη₀.le (haA_pos j).le]
  have hpi_bd (j : ℕ) : Real.pi ^ 2 / 4 ≤ η * (a + A_blk j) := by
    nlinarith [(div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hη₀)).mp ha_pi,
      mul_nonneg hη₀.le (hA_nn j)]
  let E_ref (j : ℕ) : Set C(ℝ≥0, ℝ) := {γ | ∃ k : Fin (m_blk j),
    r_blk j / 2 < incrementRunningMaxAbs (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t)
      (pwlNode (A_blk j) (B_blk j) (m_blk j) k.val).toNNReal
      (pwlNode (A_blk j) (B_blk j) (m_blk j) (k.val + 1)).toNNReal γ}
  let E_chi (j : ℕ) : Set C(ℝ≥0, ℝ) := {γ | X_blk j ≤
    ∫ x in Ioc (A_blk j) (B_blk j), pwlDeriv (A_blk j) (B_blk j) (m_blk j) γ x ^ 2}
  have hblk (j : ℕ) := block_bad_events_measureReal_le hβ hη₀ hη_le16 (by linarith) rfl
    (hR_ub.trans (by linarith)) hM₀_ge hM₀_pos rfl ha1 ha_m ha_l j
  have htw_le : (twBetaLaw β).real (Ioi a) ≤
      canonicalWienerMeasure.real (⋃ j : ℕ, (E_ref j ∪ E_chi j)) := by
    have h1 := ((isBrownianReal_eval_canonicalWienerMeasure.hasLaw_neg_betaAiryPathEigenvalue_zero
      β).measureReal_eq (measurableSet_Ioi (a := a))).symm
    have hpre : {ω : C(ℝ≥0, ℝ) | a < -betaAiryPathEigenvalue β (fun x ↦ ω x.toNNReal) 0} =
        {γ : C(ℝ≥0, ℝ) | betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) 0 < -a} := by
      ext γ; simp [lt_neg]
    change (twBetaLaw β).real {x | a < x} ≤ _; rw [h1, hpre]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_admissible_canonicalWienerMeasure] with γ ⟨C, hγ⟩ h_lt
    rw [betaAiryPathEigenvalue_of_admissible β hγ 0,
      betaAiryEigenvalue_zero_eq_csInf_compactSupport] at h_lt
    obtain ⟨w₀, hw₀_c, hw₀_ne⟩ := nonempty_airyCompactSubspace_ne_zero
    have hs_ne : ((fun u : AiryFormSpace ↦ betaAiryForm β (fun x ↦ γ x.toNNReal) hγ u u /
        ‖airyFormInclusion u‖ ^ 2) ''
        ((airyCompactSubspace : Set AiryFormSpace) \ {0})).Nonempty :=
      ⟨_, ⟨w₀, ⟨hw₀_c, hw₀_ne⟩, rfl⟩⟩
    obtain ⟨y, ⟨u, ⟨hu_c, hu_ne⟩, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hs_ne h_lt
    have hform_lt : betaAiryForm β (fun x ↦ γ x.toNNReal) hγ u u <
        -a * ‖airyFormInclusion u‖ ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos (norm_airyFormInclusion_pos_iff.mpr hu_ne))).mp hy_lt
    obtain ⟨j, hv_ne, hvA, hvB, hform_j⟩ :=
      ims_localization_exists_block β (fun x ↦ γ x.toNNReal) hγ u hu_c a hform_lt
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    by_cases href : γ ∈ E_ref j
    · exact Or.inl href
    · refine Or.inr ?_
      have hmax : ∀ k : Fin (m_blk j),
          incrementRunningMaxAbs (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t)
            (pwlNode (A_blk j) (B_blk j) (m_blk j) k.val).toNNReal
            (pwlNode (A_blk j) (B_blk j) (m_blk j) (k.val + 1)).toNNReal γ ≤ r_blk j / 2 :=
        fun k ↦ by by_contra! hgt; exact href ⟨k, hgt⟩
      have hkeller := keller_block_chiSq_ge hβ γ hγ (hA_nn j) (hAB j) (hm_pos j)
        (imsCutoff j u) hv_ne hvA hvB hη₀ hη₁ hform_j
        (abs_sub_pwlNoise_le_of_incrementRunningMaxAbs (hAB j) (hm_pos j) γ hmax)
        (hr_bd j) (hpi_bd j) (haA_pos j)
      have hX_eq : X_blk j = (4 / 3 : ℝ) * β * Real.sqrt (1 - η) *
          ((1 - 2 * η) * (a + A_blk j)) ^ (3 / 2 : ℝ) := by
        dsimp only [X_blk, cη]; rw [Real.mul_rpow h12η.le (haA_pos j).le]; ring
      rwa [mem_ofPred_eq, hX_eq]
  have hsum_terms (j : ℕ) : canonicalWienerMeasure.real (E_ref j ∪ E_chi j) ≤
      (C_ref + 1) * Real.exp (-R_rate * a ^ (3 / 2 : ℝ)) *
        (if j = 0 then 1 else (Real.exp (-R_rate)) ^ (j - 1)) := by
    have hu : canonicalWienerMeasure.real (E_ref j ∪ E_chi j) ≤
        (C_ref + 1) * Real.exp (-R_rate * (a + A_blk j) ^ (3 / 2 : ℝ)) :=
      (measureReal_union_le (E_ref j) (E_chi j)).trans ((add_le_add (hblk j).1 (hblk j).2).trans_eq
        (by dsimp only [C_ref, R_rate]; ring))
    refine hu.trans ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp [A_blk]
    · have hexp_le : Real.exp (-R_rate * (a + A_blk j) ^ (3 / 2 : ℝ)) ≤
          Real.exp (-R_rate * a ^ (3 / 2 : ℝ)) * (Real.exp (-R_rate)) ^ (j - 1) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          linarith [mul_le_mul_of_nonneg_left (rpow_three_halves_add_nat_le ha1 j) hR_pos.le])
      simp only [hj, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by ring)
  have hq_lt : Real.exp (-R_rate) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hR_pos)
  let maj : ℕ → ℝ := fun j ↦ (C_ref + 1) * Real.exp (-R_rate * a ^ (3 / 2 : ℝ)) *
    (if j = 0 then 1 else (Real.exp (-R_rate)) ^ (j - 1))
  have hmaj_nn (j : ℕ) : 0 ≤ maj j := by dsimp only [maj]; split_ifs <;> positivity
  have hsplit_sum : Summable (fun j : ℕ ↦
      (if j = 0 then (1 : ℝ) else (Real.exp (-R_rate)) ^ (j - 1))) :=
    (summable_nat_add_iff 1).mp (by
      simpa [Nat.add_sub_cancel] using summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt)
  have hmaj_tsum : ∑' j : ℕ, maj j = C_tot * Real.exp (-R_rate * a ^ (3 / 2 : ℝ)) := by
    have hts : ∑' j : ℕ, (if j = 0 then (1 : ℝ) else (Real.exp (-R_rate)) ^ (j - 1)) =
        1 + (1 - Real.exp (-R_rate))⁻¹ := by
      rw [hsplit_sum.tsum_eq_zero_add]; simp [tsum_geometric_of_lt_one (Real.exp_pos _).le hq_lt]
    dsimp only [maj, C_tot]; rw [tsum_mul_left, hts]; ring
  have hunion_le : canonicalWienerMeasure.real (⋃ j : ℕ, (E_ref j ∪ E_chi j)) ≤
      C_tot * Real.exp (-R_rate * a ^ (3 / 2 : ℝ)) := by
    calc canonicalWienerMeasure.real (⋃ j : ℕ, (E_ref j ∪ E_chi j))
        ≤ (ENNReal.ofReal (∑' j : ℕ, maj j)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
            ((measure_iUnion_le _).trans ((tsum_le_tsum fun j ↦ by
              rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
              exact ENNReal.ofReal_le_ofReal (hsum_terms j)).trans_eq
              (ENNReal.ofReal_tsum_of_nonneg hmaj_nn (hsplit_sum.mul_left _)).symm))
      _ = C_tot * Real.exp (-R_rate * a ^ (3 / 2 : ℝ)) := by
            rw [ENNReal.toReal_ofReal (tsum_nonneg hmaj_nn), hmaj_tsum]
  have hlog := Real.log_le_log (twBetaLaw_Ioi_pos hβ a) (htw_le.trans hunion_le)
  rw [Real.log_mul hC_tot_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hprod : a ^ (-(3 : ℝ) / 2) * a ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add ha_pos]; norm_num
  have hmul : a ^ (-(3 : ℝ) / 2) * Real.log ((twBetaLaw β).real (Ioi a)) ≤
      -R_rate + Real.log C_tot * a ^ (-(3 / 2 : ℝ)) :=
    (mul_le_mul_of_nonneg_left hlog (Real.rpow_pos_of_pos ha_pos _).le).trans_eq (by
      rw [mul_add, mul_left_comm, hprod, mul_one,
        show -(3 : ℝ) / 2 = -(3 / 2 : ℝ) by norm_num]; ring)
  linarith [hmul, ha_log, hR_eps]

/-- **Exact stretched-exponential right-tail asymptotic**:
`\lim_{a → +∞} a^{-3/2} log TW_β((a, ∞)) = -(2 / 3) β`. -/
theorem tendsto_rpow_neg_three_halves_mul_log_twBetaLaw_Ioi {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun a : ℝ ↦ a ^ (-(3 : ℝ) / 2) * Real.log ((twBetaLaw β).real (Ioi a)))
      atTop (𝓝 (-((2 / 3 : ℝ) * β))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_le_rpow_neg_three_halves_mul_log_twBetaLaw_Ioi hβ (half_pos hε),
    eventually_rpow_neg_three_halves_mul_log_twBetaLaw_Ioi_le hβ (half_pos hε)] with a hlo hhi
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Closed-interval (`Ici a`) formulation of the stretched-exponential right-tail asymptotic. -/
theorem tendsto_rpow_neg_three_halves_mul_log_twBetaLaw_Ici {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun a : ℝ ↦ a ^ (-(3 : ℝ) / 2) * Real.log ((twBetaLaw β).real (Ici a)))
      atTop (𝓝 (-((2 / 3 : ℝ) * β))) := by
  refine (tendsto_rpow_neg_three_halves_mul_log_twBetaLaw_Ioi hβ).congr fun a ↦ ?_
  have _ : NullSingletonClass (twBetaLaw β) := nullSingletonClass_twBetaLaw hβ
  rw [measureReal_def, measureReal_def, ← Set.Ioi_union_left,
    measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton _),
    measure_singleton, add_zero]

end ProbabilityTheory
