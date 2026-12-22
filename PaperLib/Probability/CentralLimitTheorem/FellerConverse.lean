module

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Feller's Converse to the Lindeberg–Feller Central Limit Theorem

Whereas the Lindeberg–Feller central limit theorem shows that row-wise mutual independence, zero
means, row variance convergence to `v : ℝ≥0`, and the Lindeberg condition imply weak convergence of
row sums to `gaussianReal 0 v`, **Feller's converse** establishes the reverse implication under the
Feller–Lévy uniform variance negligibility condition
`Tendsto (fun n ↦ (Finset.range (k n)).fold max 0 (fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)) atTop (𝓝 0)`.

The proof expands `log (charFun ((P n).map (X n j)) t)` near `1` via
`Complex.norm_log_one_add_sub_self_le` to extract `∑ j < k n, ∫ (1 - cos (t * X n j)) ∂P n →
v * t ^ 2 / 2`, then compares `1 - cos (t * X n j)` against `X n j ^ 2` on `{|X n j| ≤ ε}` and
`{ε < |X n j|}` at `t = 4 / ε` to squeeze the truncated second-moment sums to `0`.

## Main declarations

* `ProbabilityTheory.isLindebergArray_of_tendsto_charFun_of_tendsto_fold_max`: Feller's converse
  from pointwise convergence of row-sum characteristic functions and maximum row-variance decay.
* `ProbabilityTheory.isLindebergArray_of_tendstoInDistribution_of_tendsto_fold_max`: Feller's
  converse from convergence in distribution (`TendstoInDistribution`) to `gaussianReal 0 v`.
* `ProbabilityTheory.tendstoInDistribution_and_feller_iff_isLindebergArray`: full equivalence
  between `ProbabilityTheory.IsLindebergArray` and Gaussian convergence in distribution plus
  Feller–Lévy variance negligibility.
* `ProbabilityTheory.isLindebergArray_div_iff`,
  `ProbabilityTheory.isLindebergArray_div_of_tendstoInDistribution_of_feller`,
  `ProbabilityTheory.tendstoInDistribution_and_feller_div_iff`: specialization to a single
  independent sequence normalized by `b n = √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P)`.
* `ProbabilityTheory.exists_tendstoInDistribution_and_feller_rademacher`,
  `ProbabilityTheory.exists_tendstoInDistribution_div_and_feller_rademacher`,
  `ProbabilityTheory.geometricGaussian_pi_tendstoInDistribution_not_feller`,
  `ProbabilityTheory.exists_tendstoInDistribution_not_feller_not_isLindebergArray`,
  `ProbabilityTheory.exists_tendstoInDistribution_div_not_feller_not_isLindebergArray`:
  Rademacher non-vacuity witnesses and geometric-variance Gaussian sharpness witnesses showing that
  the Feller–Lévy maximum-variance condition cannot be omitted.

## References

* N. T. Dung, H. T. P. Thao, *Total variation bounds in the Lindeberg central limit theorem*,
  arXiv:2511.02391 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Helpers

private lemma nullMeasurableSet_abs_gt {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀}
    {Z : Ω₀ → ℝ} (hZ : AEMeasurable Z μ) (ε : ℝ) : NullMeasurableSet {ω | ε < |Z ω|} μ :=
  (continuous_abs.measurable.comp_aemeasurable hZ).nullMeasurable measurableSet_Ioi

private lemma le_fold_max_zero {ι : Type*} {s : Finset ι} {f : ι → ℝ} {j : ι} (hj : j ∈ s) :
    f j ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hj
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hjt ↦ (ih hjt).trans (le_max_right _ _)

private lemma fold_max_zero_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private lemma fold_max_zero_const_mul {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (f : ι → ℝ) :
    s.fold max (0 : ℝ) (fun i ↦ c * f i) = c * s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem, Finset.fold_insert_idem, ih, mul_max_of_nonneg _ _ hc]

private lemma hasDerivAt_exp_mul_I (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (y * Complex.I))
      (Complex.exp (x * Complex.I) * (1 * Complex.I)) x :=
  (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).cexp

private lemma norm_exp_mul_I_sub_one_le (u : ℝ) : ‖Complex.exp (u * Complex.I) - 1‖ ≤ |u| := by
  simpa [mul_comm, Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := u)

private lemma norm_exp_mul_I_sub_linear_le (u : ℝ) :
    ‖Complex.exp (u * Complex.I) - (1 + u * Complex.I)‖ ≤ u ^ 2 / 2 := by
  wlog hu : 0 ≤ u generalizing u
  · have hconj : starRingEnd ℂ (Complex.exp ((-u : ℝ) * Complex.I) - (1 + (-u : ℝ) * Complex.I)) =
        Complex.exp (u * Complex.I) - (1 + u * Complex.I) := by simp [← Complex.exp_conj]
    rw [← hconj, RCLike.norm_conj, ← neg_sq u]; exact this (-u) (by linarith)
  let f : ℝ → ℂ := fun x ↦ Complex.exp (x * Complex.I) - (1 + x * Complex.I)
  let f' : ℝ → ℂ := fun x ↦ (Complex.exp (x * Complex.I) - 1) * Complex.I
  have hf : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ (1 : ℂ) + y * Complex.I) (0 + 1 * Complex.I) x :=
      (hasDerivAt_const x (1 : ℂ)).add (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I)
    exact ((hasDerivAt_exp_mul_I x).sub hlin).congr_deriv (by dsimp only [f']; ring)
  have hB (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt)
    (by simp [f]) hB
    (fun x hx ↦ by
      simp only [f', norm_mul, Complex.norm_I, mul_one]
      exact (norm_exp_mul_I_sub_one_le x).trans_eq (abs_of_nonneg hx.1)) ⟨hu, le_rfl⟩

private lemma one_sub_cos_le_sq_div_two (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have h2 : Real.cos u = Real.cos (2 * (u / 2)) := by ring_nf
  have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    linarith [Real.cos_two_mul' (u / 2), Real.cos_sq_add_sin_sq (u / 2)]
  have hsin : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private lemma one_sub_cos_le_two_div_sq_mul_sq {ε : ℝ} (hε : 0 < ε) (t x : ℝ)
    (hx : ε < |x|) : 1 - Real.cos (t * x) ≤ (2 / ε ^ 2) * x ^ 2 := by
  have hcos : 1 - Real.cos (t * x) ≤ 2 := by linarith [Real.neg_one_le_cos (t * x)]
  have hsq : ε ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ hε.le hx.le 2
  have hdiv : 1 ≤ x ^ 2 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε)).mpr hsq
  calc 1 - Real.cos (t * x) ≤ 2 * 1 := by linarith
    _ ≤ 2 * (x ^ 2 / ε ^ 2) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = (2 / ε ^ 2) * x ^ 2 := by ring

private lemma integrable_exp_mul_I {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {Y : Ω₀ → ℝ} (hY : AEMeasurable Y P₀) (t : ℝ) :
    Integrable (fun ω ↦ Complex.exp ((t * Y ω : ℝ) * Complex.I)) P₀ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).comp_aestronglyMeasurable hY.aestronglyMeasurable)
    (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)

private lemma norm_charFun_map_sub_one_le {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y : Ω₀ → ℝ} (hY : MemLp Y 2 P₀)
    (hmean : ∫ ω, Y ω ∂P₀ = 0) (t : ℝ) :
    ‖charFun (P₀.map Y) t - 1‖ ≤ t ^ 2 / 2 * ∫ ω, Y ω ^ 2 ∂P₀ := by
  have hchar : charFun (P₀.map Y) t = ∫ ω, Complex.exp ((t * Y ω : ℝ) * Complex.I) ∂P₀ := by
    rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have hint_exp := integrable_exp_mul_I hY.aemeasurable t
  have hlin : Integrable (fun ω ↦ ((t * Y ω : ℝ) : ℂ) * Complex.I) P₀ :=
    (Complex.ofRealCLM.integrable_comp ((hY.integrable one_le_two).const_mul t)).mul_const Complex.I
  have h1lin : Integrable (fun ω ↦ (1 : ℂ) + (t * Y ω : ℝ) * Complex.I) P₀ :=
    (integrable_const (1 : ℂ)).add hlin
  have hint_1lin : ∫ ω, ((1 : ℂ) + (t * Y ω : ℝ) * Complex.I) ∂P₀ = 1 := by
    rw [integral_add (integrable_const (1 : ℂ)) hlin, integral_const, probReal_univ, one_smul]
    have hzero : ∫ ω, ((t * Y ω : ℝ) : ℂ) * Complex.I ∂P₀ = 0 := by
      have hpull : (fun ω ↦ ((t * Y ω : ℝ) : ℂ) * Complex.I) =
          fun ω ↦ (Y ω : ℂ) * (t * Complex.I) := by ext ω; push_cast; ring
      rw [hpull, integral_mul_const, integral_complex_ofReal, hmean, Complex.ofReal_zero, zero_mul]
    rw [hzero, add_zero]
  rw [hchar, ← hint_1lin, ← integral_sub hint_exp h1lin]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hquad : Integrable (fun ω ↦ t ^ 2 / 2 * Y ω ^ 2) P₀ := hY.integrable_sq.const_mul (t ^ 2 / 2)
  refine (integral_mono (hint_exp.sub h1lin).norm hquad fun ω ↦ ?_).trans_eq
    (integral_const_mul _ _)
  exact (norm_exp_mul_I_sub_linear_le (t * Y ω)).trans_eq (by ring)

private lemma one_sub_re_charFun_eq_integral {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y : Ω₀ → ℝ} (hY : AEMeasurable Y P₀) (t : ℝ) :
    1 - (charFun (P₀.map Y) t).re = ∫ ω, (1 - Real.cos (t * Y ω)) ∂P₀ := by
  have hchar : charFun (P₀.map Y) t = ∫ ω, Complex.exp ((t * Y ω : ℝ) * Complex.I) ∂P₀ := by
    rw [charFun_apply_real, integral_map hY (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have hre : (charFun (P₀.map Y) t).re = ∫ ω, Real.cos (t * Y ω) ∂P₀ := by
    rw [hchar]
    change Complex.reCLM (∫ ω, Complex.exp ((t * Y ω : ℝ) * Complex.I) ∂P₀) = _
    rw [← Complex.reCLM.integral_comp_comm (integrable_exp_mul_I hY t)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact Complex.exp_ofReal_mul_I_re (t * Y ω)
  have hcos_int : Integrable (fun ω ↦ Real.cos (t * Y ω)) P₀ :=
    Integrable.of_bound
      (Real.continuous_cos.comp_aestronglyMeasurable (hY.aestronglyMeasurable.const_mul t))
      1 (.of_forall fun _ ↦ Real.abs_cos_le_one _)
  rw [hre]
  calc 1 - ∫ ω, Real.cos (t * Y ω) ∂P₀
      = ∫ _, (1 : ℝ) ∂P₀ - ∫ ω, Real.cos (t * Y ω) ∂P₀ := by
        rw [integral_const, probReal_univ, one_smul]
    _ = ∫ ω, (1 - Real.cos (t * Y ω)) ∂P₀ :=
        (integral_sub (integrable_const (1 : ℝ)) hcos_int).symm

private lemma mul_setIntegral_abs_gt_le {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {Y : Ω₀ → ℝ} (hY : MemLp Y 2 P₀)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (t ^ 2 / 2 - 2 / ε ^ 2) * ∫ ω in {ω | ε < |Y ω|}, Y ω ^ 2 ∂P₀ ≤
      (t ^ 2 / 2) * ∫ ω, Y ω ^ 2 ∂P₀ - ∫ ω, (1 - Real.cos (t * Y ω)) ∂P₀ := by
  let s : Set Ω₀ := {ω | ε < |Y ω|}
  have hs : NullMeasurableSet s P₀ := nullMeasurableSet_abs_gt hY.aemeasurable ε
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P₀ := hY.integrable_sq
  have hcos_int : Integrable (fun ω ↦ 1 - Real.cos (t * Y ω)) P₀ :=
    (integrable_const (1 : ℝ)).sub (Integrable.of_bound
      (Real.continuous_cos.comp_aestronglyMeasurable
        (hY.aestronglyMeasurable.const_mul t))
      1 (.of_forall fun _ ↦ Real.abs_cos_le_one _))
  have hs_le : ∫ ω in s, (1 - Real.cos (t * Y ω)) ∂P₀ ≤
      (2 / ε ^ 2) * ∫ ω in s, Y ω ^ 2 ∂P₀ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict hcos_int.integrableOn
      (hY2.const_mul (2 / ε ^ 2)).integrableOn ?_
    filter_upwards [ae_restrict_mem₀ hs] with ω (hω : ε < |Y ω|)
    exact one_sub_cos_le_two_div_sq_mul_sq hε t (Y ω) hω
  have hsc_le : ∫ ω in sᶜ, (1 - Real.cos (t * Y ω)) ∂P₀ ≤
      (t ^ 2 / 2) * ∫ ω in sᶜ, Y ω ^ 2 ∂P₀ := by
    rw [← integral_const_mul]
    refine setIntegral_mono hcos_int.integrableOn (hY2.const_mul (t ^ 2 / 2)).integrableOn
      fun ω ↦ ?_
    exact (one_sub_cos_le_sq_div_two (t * Y ω)).trans_eq (by ring)
  have hsplit_Y2 : ∫ ω, Y ω ^ 2 ∂P₀ =
      (∫ ω in s, Y ω ^ 2 ∂P₀) + ∫ ω in sᶜ, Y ω ^ 2 ∂P₀ :=
    (integral_add_compl₀ hs hY2).symm
  have hsplit_cos : ∫ ω, (1 - Real.cos (t * Y ω)) ∂P₀ =
      (∫ ω in s, (1 - Real.cos (t * Y ω)) ∂P₀) + ∫ ω in sᶜ, (1 - Real.cos (t * Y ω)) ∂P₀ :=
    (integral_add_compl₀ hs hcos_int).symm
  rw [hsplit_Y2, hsplit_cos, mul_add, sub_mul]
  linarith

private lemma tendsto_sum_sq_of_tendsto_fold_max {f : ℕ → ℕ → ℝ} {k : ℕ → ℕ} {v : ℝ}
    (hf_nonneg : ∀ n j, 0 ≤ f n j)
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), f n j) atTop (𝓝 v))
    (hfeller : Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) (f n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), f n j ^ 2) atTop (𝓝 0) := by
  have hprod : Tendsto (fun n ↦
      (Finset.range (k n)).fold max (0 : ℝ) (f n) *
        ∑ j ∈ Finset.range (k n), f n j) atTop (𝓝 0) := by
    simpa using hfeller.mul hvar
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun n ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_; rw [sq]
  exact mul_le_mul_of_nonneg_right (le_fold_max_zero hj) (hf_nonneg n j)

private lemma tendsto_sum_integral_one_sub_cos {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0}
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (hfeller : Tendsto
      (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n))
      atTop (𝓝 0))
    (hchar : ∀ t : ℝ, Tendsto
      (fun n ↦ charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)) t)
      atTop (𝓝 (charFun (gaussianReal 0 v) t)))
    (t : ℝ) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, (1 - Real.cos (t * X n j ω)) ∂P n)
      atTop (𝓝 ((v : ℝ) * t ^ 2 / 2)) := by
  let σSq : ℕ → ℕ → ℝ := fun n j ↦ ∫ ω, X n j ω ^ 2 ∂P n
  let M : ℕ → ℝ := fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) (σSq n)
  let z : ℕ → ℕ → ℂ := fun n j ↦ charFun ((P n).map (X n j)) t - 1
  have hz_bound : ∀ n, ∀ j ∈ Finset.range (k n), ‖z n j‖ ≤ t ^ 2 / 2 * σSq n j := fun n j hj ↦
    norm_charFun_map_sub_one_le (hmem n j (Finset.mem_range.mp hj))
      (hmean n j (Finset.mem_range.mp hj)) t
  have hM_small : ∀ᶠ n in atTop, t ^ 2 / 2 * M n ≤ 1 / 2 := by
    have hM_tend : Tendsto (fun n ↦ t ^ 2 / 2 * M n) atTop (𝓝 0) := by
      simpa using hfeller.const_mul (t ^ 2 / 2)
    exact ((tendsto_order.mp hM_tend).2 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
  have hz_half : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (k n), ‖z n j‖ ≤ 1 / 2 :=
    hM_small.mono fun n hn j hj ↦ (hz_bound n j hj).trans <|
      (mul_le_mul_of_nonneg_left (le_fold_max_zero hj) (by positivity)).trans hn
  have hlog_eq : ∀ᶠ n in atTop,
      ∑ j ∈ Finset.range (k n), (Complex.log (1 + z n j)).re =
        Real.log ‖charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)) t‖ := by
    filter_upwards [hz_half] with n hn
    have hprod_char : charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)) t =
        ∏ j ∈ Finset.range (k n), (1 + z n j) := by
      have h1 : ∀ j, 1 + z n j = charFun ((P n).map (X n j)) t := fun j ↦ by
        dsimp only [z]; ring
      simp_rw [h1]
      simpa [Finset.prod_apply] using congr_fun ((hindep n).charFun_map_fun_finsetSum_eq_prod
        fun j hj ↦ (hmem n j (Finset.mem_range.mp hj)).aemeasurable) t
    have hprod_exp : ∏ j ∈ Finset.range (k n), (1 + z n j) =
        Complex.exp (∑ j ∈ Finset.range (k n), Complex.log (1 + z n j)) := by
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun j hj ↦ (Complex.exp_log ?_).symm
      exact Complex.slitPlane_ne_zero
        (Complex.mem_slitPlane_of_norm_lt_one ((hn j hj).trans_lt (by norm_num)))
    rw [hprod_char, hprod_exp, Complex.norm_exp, Complex.re_sum, Real.log_exp]
  have htend_log : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), (Complex.log (1 + z n j)).re)
      atTop (𝓝 (-((v : ℝ) * t ^ 2 / 2))) := by
    have hgauss : ‖charFun (gaussianReal 0 v) t‖ = Real.exp (-((v : ℝ) * t ^ 2 / 2)) := by
      rw [charFun_gaussianReal]
      have hcast : (t * (0 : ℝ) * Complex.I - (v : ℂ) * (t : ℂ) ^ 2 / 2) =
          (((-((v : ℝ) * t ^ 2 / 2) : ℝ) : ℂ)) := by push_cast; ring
      rw [hcast, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hlog_lim : Tendsto
        (fun n ↦ Real.log ‖charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)) t‖)
        atTop (𝓝 (-((v : ℝ) * t ^ 2 / 2))) := by
      have hcont := (Real.continuousAt_log (Real.exp_ne_zero (-((v : ℝ) * t ^ 2 / 2)))).tendsto
      have hnorm := (hchar t).norm
      rw [hgauss] at hnorm
      simpa [Real.log_exp, Function.comp_def] using hcont.comp hnorm
    exact hlog_lim.congr' (hlog_eq.mono fun _ h ↦ h.symm)
  have hsq_zero : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), σSq n j ^ 2) atTop (𝓝 0) :=
    tendsto_sum_sq_of_tendsto_fold_max (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      hvar hfeller
  have hdiff_zero : Tendsto (fun n ↦
      ∑ j ∈ Finset.range (k n), (Complex.log (1 + z n j)).re -
        ∑ j ∈ Finset.range (k n), (z n j).re) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun n ↦ (t ^ 4 / 4) * ∑ j ∈ Finset.range (k n), σSq n j ^ 2)
        atTop (𝓝 0) := by
      simpa using hsq_zero.const_mul (t ^ 4 / 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hz_half] with n hn
    rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hzj : ‖z n j‖ ≤ 1 / 2 := hn j hj
    have hlog_err : |(Complex.log (1 + z n j) - z n j).re| ≤ ‖z n j‖ ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      have hlt : ‖z n j‖ < 1 := hzj.trans_lt (by norm_num)
      have hsub_pos : 0 < 1 - ‖z n j‖ := sub_pos.mpr hlt
      have hinv : (1 - ‖z n j‖)⁻¹ ≤ 2 := (inv_le_comm₀ hsub_pos (by norm_num)).mpr (by linarith)
      refine (Complex.norm_log_one_add_sub_self_le hlt).trans ?_
      have hsq_nn : 0 ≤ ‖z n j‖ ^ 2 := sq_nonneg _
      nlinarith
    have hsq_le : ‖z n j‖ ^ 2 ≤ (t ^ 4 / 4) * σSq n j ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hz_bound n j hj) 2).trans_eq (by ring)
    simpa [Complex.sub_re] using hlog_err.trans hsq_le
  have hneg_re : Tendsto (fun n ↦ -∑ j ∈ Finset.range (k n), (z n j).re)
      atTop (𝓝 ((v : ℝ) * t ^ 2 / 2)) := by
    have hre : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), (z n j).re)
        atTop (𝓝 (-((v : ℝ) * t ^ 2 / 2))) := by
      simpa [sub_sub_cancel] using htend_log.sub hdiff_zero
    simpa using hre.neg
  refine hneg_re.congr fun n ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hre_sub : -(z n j).re = 1 - (charFun ((P n).map (X n j)) t).re := by
    dsimp only [z]; simp [Complex.sub_re]
  rw [hre_sub]
  exact one_sub_re_charFun_eq_integral (hmem n j (Finset.mem_range.mp hj)).aemeasurable t

end Helpers

/-! ### Feller's Converse to the Lindeberg–Feller CLT -/

section FellerConverse

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

/-- **Feller's converse to the Lindeberg–Feller CLT (characteristic-function form)**: if a
row-wise mutually independent centered `L²` triangular array `X` has row second-moment sums
converging to `v : ℝ≥0`, uniform decay of individual row variances to `0`, and row-sum
characteristic functions converging pointwise to `charFun (gaussianReal 0 v)`, then `X` satisfies
`ProbabilityTheory.IsLindebergArray`. -/
theorem isLindebergArray_of_tendsto_charFun_of_tendsto_fold_max
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0}
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (hfeller : Tendsto
      (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n))
      atTop (𝓝 0))
    (hchar : ∀ t : ℝ, Tendsto
      (fun n ↦ charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)) t)
      atTop (𝓝 (charFun (gaussianReal 0 v) t))) :
    IsLindebergArray X k P := by
  rw [isLindebergArray_iff]
  refine ⟨hmem, fun ε hε ↦ ?_⟩
  let t : ℝ := 4 / ε
  have hcos_lim := tendsto_sum_integral_one_sub_cos hmem hindep hmean hvar hfeller hchar t
  have hrhs_lim : Tendsto (fun n ↦ (ε ^ 2 / 6) *
      ((t ^ 2 / 2) * ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n -
        ∑ j ∈ Finset.range (k n), ∫ ω, (1 - Real.cos (t * X n j ω)) ∂P n))
      atTop (𝓝 0) := by
    have hdiff := (hvar.const_mul (t ^ 2 / 2)).sub hcos_lim
    have hzero : (t ^ 2 / 2) * (v : ℝ) - (v : ℝ) * t ^ 2 / 2 = 0 := by ring
    rw [hzero] at hdiff
    simpa using hdiff.const_mul (ε ^ 2 / 6)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun n ↦ ?_
  have hsum_le : (6 / ε ^ 2) *
      ∑ j ∈ Finset.range (k n), ∫ ω in {ω | ε < |X n j ω|}, X n j ω ^ 2 ∂P n ≤
      (t ^ 2 / 2) * ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n -
        ∑ j ∈ Finset.range (k n), ∫ ω, (1 - Real.cos (t * X n j ω)) ∂P n := by
    have hcoeff : t ^ 2 / 2 - 2 / ε ^ 2 = 6 / ε ^ 2 := by dsimp only [t]; field_simp; ring
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← hcoeff]
    exact mul_setIntegral_abs_gt_le (hmem n j (Finset.mem_range.mp hj)) hε t
  have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ ε ^ 2 / 6 by positivity)
  have hcancel : (ε ^ 2 / 6) * ((6 / ε ^ 2) *
      ∑ j ∈ Finset.range (k n), ∫ ω in {ω | ε < |X n j ω|}, X n j ω ^ 2 ∂P n) =
      ∑ j ∈ Finset.range (k n), ∫ ω in {ω | ε < |X n j ω|}, X n j ω ^ 2 ∂P n := by
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
    field_simp
  exact hcancel ▸ hmul

/-- **Feller's converse to the Lindeberg–Feller CLT (`TendstoInDistribution` form)**: if a
row-wise mutually independent centered `L²` triangular array `X` has row second-moment sums
converging to `v : ℝ≥0`, uniform decay of individual row variances to `0`, and row sums converging
in distribution to `gaussianReal 0 v`, then `X` satisfies `ProbabilityTheory.IsLindebergArray`. -/
theorem isLindebergArray_of_tendstoInDistribution_of_tendsto_fold_max
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {v : ℝ≥0}
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (hfeller : Tendsto
      (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n))
      atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 v) P')
    (htend : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) atTop Z P P') :
    IsLindebergArray X k P := by
  refine isLindebergArray_of_tendsto_charFun_of_tendsto_fold_max hmem hindep hmean hvar hfeller
    fun t ↦ ?_
  simpa [hZ.map_eq] using htend.tendsto_charFun t

/-- **Lindeberg–Feller equivalence**: for a row-wise mutually independent centered `L²` triangular
array `X` whose row second-moment sums converge to `v : ℝ≥0`, convergence in distribution of row
sums to `gaussianReal 0 v` together with uniform negligibility of row variances is equivalent to
`ProbabilityTheory.IsLindebergArray`. -/
theorem tendstoInDistribution_and_feller_iff_isLindebergArray
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {v : ℝ≥0}
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    (TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) atTop Z P P' ∧
      Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n))
        atTop (𝓝 0)) ↔ IsLindebergArray X k P :=
  ⟨fun ⟨htend, hfeller⟩ ↦
    isLindebergArray_of_tendstoInDistribution_of_tendsto_fold_max
      hmem hindep hmean hvar hfeller hZ htend,
   fun hX ↦ ⟨hX.tendstoInDistribution_sum hindep hmean hvar hZ, hX.tendsto_fold_max_integral_sq⟩⟩

end FellerConverse

/-! ### Variance-Normalized Sequence Specialization -/

section SequenceSpecialization

private lemma sum_integral_sq_pos_of_pos {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hpos : ∀ k, 0 < ∫ ω, X k ω ^ 2 ∂P) {n : ℕ} (hn : 0 < n) :
    0 < ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P :=
  lt_of_lt_of_le (hpos 0)
    (Finset.single_le_sum (f := fun k ↦ ∫ ω, X k ω ^ 2 ∂P)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_range.mpr hn))

private lemma divArray_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hmem : ∀ k, MemLp (X k) 2 P) (b : ℕ → ℝ) (n k : ℕ) :
    MemLp (fun ω ↦ if 0 < n then X k ω / b n else 0) 2 P := by
  by_cases hn : 0 < n
  · have hrew : (fun ω ↦ if 0 < n then X k ω / b n else 0) = fun ω ↦ (b n)⁻¹ * X k ω := by
      ext ω; rw [ite_eq_left hn, div_eq_inv_mul]
    rw [hrew]
    exact (hmem k).const_mul (b n)⁻¹
  · have hrew : (fun ω ↦ if 0 < n then X k ω / b n else 0) = 0 := by
      ext ω; exact ite_eq_right hn
    rw [hrew]; exact MemLp.zero

private lemma divArray_sum_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hpos : ∀ k, 0 < ∫ ω, X k ω ^ 2 ∂P) :
    let b : ℕ → ℝ := fun n ↦ √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P)
    let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ if 0 < n then X k ω / b n else 0
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ∫ ω, Y n k ω ^ 2 ∂P)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
  intro b Y
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := hn
  have hsum_pos : 0 < ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P :=
    sum_integral_sq_pos_of_pos hpos hn_pos
  have hb_sq : b n ^ 2 = ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P := Real.sq_sqrt hsum_pos.le
  have hterm : ∀ k ∈ Finset.range n, ∫ ω, Y n k ω ^ 2 ∂P = (b n ^ 2)⁻¹ * ∫ ω, X k ω ^ 2 ∂P :=
    fun k _ ↦ by
      have hrew : (fun ω ↦ Y n k ω ^ 2) = fun ω ↦ (b n ^ 2)⁻¹ * X k ω ^ 2 := by
        ext ω; dsimp only [Y]; rw [ite_eq_left hn_pos, div_pow, inv_mul_eq_div]
      rw [hrew, integral_const_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hb_sq,
    inv_mul_cancel₀ (hb_sq ▸ hsum_pos.ne'), NNReal.coe_one]

private lemma divArray_fold_max_eventuallyEq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : ℕ → Ω → ℝ) :
    let b : ℕ → ℝ := fun n ↦ √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P)
    let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ if 0 < n then X k ω / b n else 0
    (fun n ↦ (Finset.range n).fold max (0 : ℝ) (fun k ↦ ∫ ω, Y n k ω ^ 2 ∂P)) =ᶠ[atTop]
      fun n ↦ (b n ^ 2)⁻¹ * (Finset.range n).fold max (0 : ℝ) (fun k ↦ ∫ ω, X k ω ^ 2 ∂P) := by
  intro b Y
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := hn
  have hterm : ∀ k ∈ Finset.range n, ∫ ω, Y n k ω ^ 2 ∂P = (b n ^ 2)⁻¹ * ∫ ω, X k ω ^ 2 ∂P :=
    fun k _ ↦ by
      have hrew : (fun ω ↦ Y n k ω ^ 2) = fun ω ↦ (b n ^ 2)⁻¹ * X k ω ^ 2 := by
        ext ω; dsimp only [Y]; rw [ite_eq_left hn_pos, div_pow, inv_mul_eq_div]
      rw [hrew, integral_const_mul]
  rw [Finset.fold_congr hterm]
  exact fold_max_zero_const_mul (Finset.range n) (inv_nonneg.mpr (sq_nonneg _)) _

private lemma divArray_sum_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (X : ℕ → Ω → ℝ) :
    let b : ℕ → ℝ := fun n ↦ √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P)
    let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ if 0 < n then X k ω / b n else 0
    (fun n ω ↦ ∑ k ∈ Finset.range n, Y n k ω) =
      fun n ω ↦ (∑ k ∈ Finset.range n, X k ω) / b n := by
  intro b Y
  ext n ω
  by_cases hn : 0 < n
  · simp only [Y, ite_eq_left hn, ← Finset.sum_div]
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    simp

/-- Equivalence between `ProbabilityTheory.IsLindebergArray` for the variance-normalized array
`Y n k ω = if 0 < n then X k ω / b n else 0` (with `b n = √(∑ k < n, ∫ X k ^ 2 ∂P)`) and the
classical sequential Lindeberg condition
`(b n ^ 2)⁻¹ * ∑ k < n, ∫_{|X k| > ε * b n} X k ^ 2 → 0`. -/
theorem isLindebergArray_div_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hmem : ∀ k, MemLp (X k) 2 P)
    (hpos : ∀ k, 0 < ∫ ω, X k ω ^ 2 ∂P) :
    let b : ℕ → ℝ := fun n ↦ √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P)
    let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ if 0 < n then X k ω / b n else 0
    IsLindebergArray Y (fun n ↦ n) (fun _ ↦ P) ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (b n ^ 2)⁻¹ *
          ∑ k ∈ Finset.range n, ∫ ω in {ω | ε * b n < |X k ω|}, X k ω ^ 2 ∂P)
          atTop (𝓝 0) := by
  intro b Y
  rw [isLindebergArray_iff]
  refine and_iff_right (fun n k _ ↦ divArray_memLp hmem b n k) |>.trans
    (forall₂_congr fun ε hε ↦ tendsto_congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := hn
  have hb_pos : 0 < b n := Real.sqrt_pos.mpr (sum_integral_sq_pos_of_pos hpos hn_pos)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hset : {ω | ε < |Y n k ω|} = {ω | ε * b n < |X k ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Y, ite_eq_left hn_pos, abs_div, abs_of_pos hb_pos,
      lt_div_iff₀ hb_pos]
  have hsq : (fun ω ↦ Y n k ω ^ 2) = fun ω ↦ (b n ^ 2)⁻¹ * X k ω ^ 2 := by
    ext ω; dsimp only [Y]; rw [ite_eq_left hn_pos, div_pow, inv_mul_eq_div]
  rw [hset, hsq, integral_const_mul]

/-- **Feller's converse for variance-normalized independent sequences**: if `(X k)` are mutually
independent centered `L²` random variables with positive variances `∫ X k ^ 2 ∂P > 0`,
`b n = √(∑ k < n, ∫ X k ^ 2 ∂P)`,
`(b n ^ 2)⁻¹ * (Finset.range n).fold max 0 (fun k ↦ ∫ X k ^ 2) → 0`,
and `(∑ k < n, X k) / b n` converges in distribution to `gaussianReal 0 1`, then the
normalized array `Y n k ω = if 0 < n then X k ω / b n else 0` satisfies
`ProbabilityTheory.IsLindebergArray`. -/
theorem isLindebergArray_div_of_tendstoInDistribution_of_feller
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hmem : ∀ k, MemLp (X k) 2 P)
    (hindep : iIndepFun X P)
    (hmean : ∀ k, ∫ ω, X k ω ∂P = 0)
    (hpos : ∀ k, 0 < ∫ ω, X k ω ^ 2 ∂P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let b : ℕ → ℝ := fun n ↦ √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P)
    let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ if 0 < n then X k ω / b n else 0
    Tendsto (fun n ↦ (b n ^ 2)⁻¹ *
      (Finset.range n).fold max (0 : ℝ) (fun k ↦ ∫ ω, X k ω ^ 2 ∂P)) atTop (𝓝 0) →
    TendstoInDistribution (fun n ω ↦ (∑ k ∈ Finset.range n, X k ω) / b n) atTop Z (fun _ ↦ P) P' →
    IsLindebergArray Y (fun n ↦ n) (fun _ ↦ P) := by
  intro b Y hfeller htend
  have hY_indep : ∀ n, iIndepFun ((Finset.range n).restrict (Y n)) P := fun n ↦
    (hindep.restrict (Finset.range n)).comp
      (fun _ x ↦ if 0 < n then x / b n else 0) (fun _ ↦ by fun_prop)
  have hY_mean : ∀ n, ∀ k < n, ∫ ω, Y n k ω ∂P = 0 := fun n k hk ↦ by
    have hn : 0 < n := Nat.zero_lt_of_lt hk
    have hrew : Y n k = fun ω ↦ (b n)⁻¹ * X k ω := by
      ext ω; dsimp only [Y]; rw [ite_eq_left hn, div_eq_inv_mul]
    rw [hrew, integral_const_mul, hmean k, mul_zero]
  rw [← divArray_sum_eq P X] at htend
  exact isLindebergArray_of_tendstoInDistribution_of_tendsto_fold_max
    (fun n k _ ↦ divArray_memLp hmem b n k) hY_indep hY_mean
    (divArray_sum_integral_sq hpos)
    (hfeller.congr' (divArray_fold_max_eventuallyEq (P := P) X).symm) hZ htend

/-- **Lindeberg–Feller equivalence for variance-normalized independent sequences**: under the
hypotheses of `ProbabilityTheory.isLindebergArray_div_of_tendstoInDistribution_of_feller`, weak
convergence `(∑ k < n, X k) / b n → gaussianReal 0 1` together with Feller's variance-ratio decay
is equivalent to `ProbabilityTheory.IsLindebergArray` for the normalized array. -/
theorem tendstoInDistribution_and_feller_div_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hmem : ∀ k, MemLp (X k) 2 P)
    (hindep : iIndepFun X P)
    (hmean : ∀ k, ∫ ω, X k ω ∂P = 0)
    (hpos : ∀ k, 0 < ∫ ω, X k ω ^ 2 ∂P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let b : ℕ → ℝ := fun n ↦ √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P)
    let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ if 0 < n then X k ω / b n else 0
    (TendstoInDistribution (fun n ω ↦ (∑ k ∈ Finset.range n, X k ω) / b n) atTop Z (fun _ ↦ P) P' ∧
      Tendsto (fun n ↦ (b n ^ 2)⁻¹ *
        (Finset.range n).fold max (0 : ℝ) (fun k ↦ ∫ ω, X k ω ^ 2 ∂P)) atTop (𝓝 0)) ↔
      IsLindebergArray Y (fun n ↦ n) (fun _ ↦ P) := by
  intro b Y
  refine ⟨fun ⟨htend, hfeller⟩ ↦
    isLindebergArray_div_of_tendstoInDistribution_of_feller
      hmem hindep hmean hpos hZ hfeller htend, fun hY ↦ ?_⟩
  have hY_indep : ∀ n, iIndepFun ((Finset.range n).restrict (Y n)) P := fun n ↦
    (hindep.restrict (Finset.range n)).comp
      (fun _ x ↦ if 0 < n then x / b n else 0) (fun _ ↦ by fun_prop)
  have hY_mean : ∀ n, ∀ k < n, ∫ ω, Y n k ω ∂P = 0 := fun n k hk ↦ by
    have hn : 0 < n := Nat.zero_lt_of_lt hk
    have hrew : Y n k = fun ω ↦ (b n)⁻¹ * X k ω := by
      ext ω; dsimp only [Y]; rw [ite_eq_left hn, div_eq_inv_mul]
    rw [hrew, integral_const_mul, hmean k, mul_zero]
  refine ⟨?_, hY.tendsto_fold_max_integral_sq.congr' (divArray_fold_max_eventuallyEq (P := P) X)⟩
  have ht := hY.tendstoInDistribution_sum hY_indep hY_mean (divArray_sum_integral_sq hpos) hZ
  rwa [divArray_sum_eq P X] at ht

end SequenceSpecialization

/-! ### Non-Vacuity (Rademacher) and Sharpness (Geometric-Variance Gaussian) Witnesses -/

section Witnesses

private lemma integral_comp_pi (μ : ℕ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] {n j : ℕ} (hj : j < n + 1)
    (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ ω : Fin (n + 1) → ℝ, f (ω ⟨j, hj⟩) ∂Measure.pi (fun k : Fin (n + 1) ↦ μ k.val) =
      ∫ x, f x ∂μ j := by
  let idx : Fin (n + 1) := ⟨j, hj⟩
  have hmap : μ j = Measure.map (fun ω : Fin (n + 1) → ℝ ↦ ω idx)
      (Measure.pi (fun k : Fin (n + 1) ↦ μ k.val)) :=
    (measurePreserving_eval (fun k : Fin (n + 1) ↦ μ k.val) idx).map_eq.symm
  rw [hmap, integral_map (φ := fun ω : Fin (n + 1) → ℝ ↦ ω idx)
    (measurable_pi_apply idx).aemeasurable (hmap ▸ hf.aestronglyMeasurable)]

private lemma integral_comp_infinitePi (μ : ℕ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] (k : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ ω : ℕ → ℝ, f (ω k) ∂Measure.infinitePi μ = ∫ x, f x ∂μ k := by
  have hmap : μ k = Measure.map (fun ω : ℕ → ℝ ↦ ω k) (Measure.infinitePi μ) :=
    (Measure.infinitePi_map_eval μ k).symm
  rw [hmap, integral_map (φ := fun ω : ℕ → ℝ ↦ ω k) (measurable_pi_apply k).aemeasurable
    (hmap ▸ hf.aestronglyMeasurable)]

private lemma hasLaw_sum_range_gaussianReal {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y : ℕ → Ω₀ → ℝ} {w : ℕ → ℝ≥0} {n : ℕ}
    (hind : iIndepFun ((Finset.range n).restrict Y) P₀)
    (hY : ∀ j < n, HasLaw (Y j) (gaussianReal 0 (w j)) P₀) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range n, Y j ω)
      (gaussianReal 0 (∑ j ∈ Finset.range n, w j)) P₀ := by
  refine ⟨Finset.aemeasurable_fun_sum _ fun j hj ↦
    (hY j (Finset.mem_range.mp hj)).aemeasurable, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  have hprod : charFun (P₀.map (fun ω ↦ ∑ j ∈ Finset.range n, Y j ω)) t =
      ∏ j ∈ Finset.range n, charFun (P₀.map (Y j)) t := by
    simpa [Finset.prod_apply] using congr_fun (hind.charFun_map_fun_finsetSum_eq_prod
      fun j hj ↦ (hY j (Finset.mem_range.mp hj)).aemeasurable) t
  rw [hprod]
  have hterm : ∀ j ∈ Finset.range n, charFun (P₀.map (Y j)) t =
      Complex.exp (-((w j : ℝ) * t ^ 2 / 2)) := fun j hj ↦ by
    rw [(hY j (Finset.mem_range.mp hj)).map_eq, charFun_gaussianReal]
    congr 1; push_cast; ring
  rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum, charFun_gaussianReal]
  congr 1; push_cast
  simp only [mul_zero, zero_mul, zero_sub, Finset.sum_mul, Finset.sum_div,
    ← Finset.sum_neg_distrib]

private lemma sum_half_pow_add_two_mul_half_pow (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k + 2 * (1 / 2 : ℝ) ^ n = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [show (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n by ring]

private lemma one_le_sum_half_pow_succ (n : ℕ) :
    (1 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k :=
  (Finset.single_le_sum (f := fun k ↦ (1 / 2 : ℝ) ^ k) (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.zero_lt_succ n))).trans_eq' (by norm_num)

private lemma sum_half_pow_lt_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k < 2 := by
  linarith [sum_half_pow_add_two_mul_half_pow n, show (0 : ℝ) < 2 * (1 / 2 : ℝ) ^ n by positivity]

private lemma integrable_abs_rpow_three_rademacherMeasure :
    Integrable (fun x : ℝ ↦ |x| ^ (2 + (1 : ℝ))) TauCeti.Probability.rademacherMeasure :=
  TauCeti.Probability.integrable_rademacherMeasure _

private lemma integral_abs_rpow_three_rademacherMeasure :
    ∫ x : ℝ, |x| ^ (2 + (1 : ℝ)) ∂TauCeti.Probability.rademacherMeasure = 1 := by
  rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num

private lemma fold_max_const_le_one (n : ℕ) :
    (Finset.range n).fold max (0 : ℝ) (fun _ ↦ (1 : ℝ)) ≤ 1 := by
  induction Finset.range n using Finset.induction with
  | empty => norm_num
  | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact max_le le_rfl ih

/-- **Non-vacuity witness (normalized sequence on `rademacherMeasure`)**: there exists a
probability space `(Ω, P)` and an i.i.d. Rademacher sequence `X : ℕ → Ω → ℝ` satisfying all
hypotheses of `ProbabilityTheory.isLindebergArray_div_of_tendstoInDistribution_of_feller` (and
hence `ProbabilityTheory.IsLindebergArray`). -/
theorem exists_tendstoInDistribution_div_and_feller_rademacher :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (hP : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      (∀ k, MemLp (X k) 2 P) ∧
      iIndepFun X P ∧
      (∀ k, ∫ ω, X k ω ∂P = 0) ∧
      (∀ k, 0 < ∫ ω, X k ω ^ 2 ∂P) ∧
      (let b : ℕ → ℝ := fun n ↦ √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P)
       let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ if 0 < n then X k ω / b n else 0
       Tendsto (fun n ↦ (b n ^ 2)⁻¹ *
         (Finset.range n).fold max (0 : ℝ) (fun k ↦ ∫ ω, X k ω ^ 2 ∂P)) atTop (𝓝 0) ∧
       (have : IsProbabilityMeasure P := hP
        TendstoInDistribution (fun n ω ↦ (∑ k ∈ Finset.range n, X k ω) / b n)
          atTop id (fun _ ↦ P) (gaussianReal 0 1)) ∧
       IsLindebergArray Y (fun n ↦ n) (fun _ ↦ P)) := by
  let μ : ℕ → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi μ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hlaw : ∀ k, HasLaw (X k) TauCeti.Probability.rademacherMeasure P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval μ k⟩
  have hmem : ∀ k, MemLp (X k) 2 P := fun k ↦
    (hlaw k).memLp <| (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  have hindep : iIndepFun X P := TauCeti.Probability.iIndepFun_eval_infinitePi μ
  have hmean : ∀ k, ∫ ω, X k ω ∂P = 0 := fun k ↦ by
    rw [(hlaw k).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  have hsq : ∀ k, ∫ ω, X k ω ^ 2 ∂P = 1 := fun k ↦ by
    dsimp only [P, X]
    rw [integral_comp_infinitePi μ k (fun x : ℝ ↦ x ^ 2) (by fun_prop),
      TauCeti.Probability.integral_pow_rademacherMeasure 2, ite_eq_left even_two]
  have hpos : ∀ k, 0 < ∫ ω, X k ω ^ 2 ∂P := fun k ↦ by rw [hsq k]; exact one_pos
  let b : ℕ → ℝ := fun n ↦ √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P)
  let Y : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n k ω ↦ if 0 < n then X k ω / b n else 0
  have hb_eq : ∀ n, b n = √(n : ℝ) := fun n ↦ by
    dsimp only [b]; simp_rw [hsq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hfeller : Tendsto (fun n ↦ (b n ^ 2)⁻¹ *
      (Finset.range n).fold max (0 : ℝ) (fun k ↦ ∫ ω, X k ω ^ 2 ∂P)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      (fun n ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (fold_max_zero_nonneg _ _))
      (fun n ↦ ?_)
    by_cases hn : n = 0
    · subst hn; simp
    · have hb_sq : b n ^ 2 = (n : ℝ) := by rw [hb_eq n, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hfold : (Finset.range n).fold max (0 : ℝ) (fun k ↦ ∫ ω, X k ω ^ 2 ∂P) ≤ 1 := by
        simp_rw [hsq]; exact fold_max_const_le_one n
      rw [hb_sq]
      exact (mul_le_mul_of_nonneg_left hfold (by positivity)).trans_eq (mul_one _)
  have htend : TendstoInDistribution (fun n ω ↦ (∑ k ∈ Finset.range n, X k ω) / b n)
      atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
    have hmeas : ∀ n, ∀ k < n, AEStronglyMeasurable (Y n k) P := fun n k hk ↦
      (divArray_memLp hmem b n k).aestronglyMeasurable
    have hint3 : ∀ n, ∀ k < n, Integrable (fun ω ↦ |Y n k ω| ^ (2 + (1 : ℝ))) P :=
      fun n k hk ↦ by
        have hn : 0 < n := Nat.zero_lt_of_lt hk
        have hrew : (fun ω ↦ |Y n k ω| ^ (2 + (1 : ℝ))) =
            fun ω ↦ |(b n)⁻¹| ^ (2 + (1 : ℝ)) * |X k ω| ^ (2 + (1 : ℝ)) := by
          ext ω; dsimp only [Y]
          rw [ite_eq_left hn, div_eq_inv_mul, abs_mul,
            Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        rw [hrew]
        exact ((hlaw k).integrable_fun_comp
          integrable_abs_rpow_three_rademacherMeasure).const_mul _
    have hlyap : Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
        ∫ ω, |Y n k ω| ^ (2 + (1 : ℝ)) ∂P) atTop (𝓝 0) := by
      have hsqrt_tend : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      refine hsqrt_tend.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < n := hn
      have hterm : ∀ k ∈ Finset.range n,
          ∫ ω, |Y n k ω| ^ (2 + (1 : ℝ)) ∂P = (n : ℝ)⁻¹ * (√(n : ℝ))⁻¹ := fun k _ ↦ by
        have hrew : (fun ω ↦ |Y n k ω| ^ (2 + (1 : ℝ))) =
            fun ω ↦ |(b n)⁻¹| ^ (2 + (1 : ℝ)) * |X k ω| ^ (2 + (1 : ℝ)) := by
          ext ω; dsimp only [Y]
          rw [ite_eq_left hn_pos, div_eq_inv_mul, abs_mul,
            Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        rw [hrew, integral_const_mul]
        dsimp only [P, X]
        rw [integral_comp_infinitePi μ k (fun x : ℝ ↦ |x| ^ (2 + (1 : ℝ))) (by fun_prop),
          integral_abs_rpow_three_rademacherMeasure, mul_one, hb_eq n,
          abs_of_nonneg (by positivity), show (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, pow_three, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt (Nat.cast_nonneg n)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), one_mul]
    have ht := tendstoInDistribution_sum_of_lyapunov one_pos hmeas hint3 hlyap
      (fun n ↦ (hindep.restrict (Finset.range n)).comp
        (fun _ x ↦ if 0 < n then x / b n else 0) (fun _ ↦ by fun_prop))
      (fun n k hk ↦ by
        have hn : 0 < n := Nat.zero_lt_of_lt hk
        have hrew : Y n k = fun ω ↦ (b n)⁻¹ * X k ω := by
          ext ω; dsimp only [Y]; rw [ite_eq_left hn, div_eq_inv_mul]
        rw [hrew, integral_const_mul, hmean k, mul_zero])
      (divArray_sum_integral_sq hpos)
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    rwa [divArray_sum_eq P X] at ht
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hmem, hindep, hmean, hpos,
    hfeller, htend,
    isLindebergArray_div_of_tendstoInDistribution_of_feller
      hmem hindep hmean hpos ⟨measurable_id.aemeasurable, Measure.map_id⟩ hfeller htend⟩

/-- **Non-vacuity witness (triangular array on `rademacherMeasure`)**: there exists a
probability space `(Ω, P)` and a row-wise independent centered `L²` Rademacher triangular array
satisfying all hypotheses of
`ProbabilityTheory.isLindebergArray_of_tendstoInDistribution_of_tendsto_fold_max` (and hence
`ProbabilityTheory.IsLindebergArray`). -/
theorem exists_tendstoInDistribution_and_feller_rademacher :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω)
      (P : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (P n))
      (k : ℕ → ℕ) (X : ℕ → ℕ → Ω → ℝ),
      (∀ n, ∀ j < k n, MemLp (X n j) 2 (P n)) ∧
      (∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n)) ∧
      (∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0) ∧
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n)
        atTop (𝓝 ((1 : ℝ≥0) : ℝ)) ∧
      Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)) atTop (𝓝 0) ∧
      (have : ∀ n, IsProbabilityMeasure (P n) := hP
       TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)
         atTop id P (gaussianReal 0 1)) ∧
      IsLindebergArray X k P := by
  obtain ⟨Ω, mΩ, P₀, hP₀, X₀, hmem₀, hindep₀, hmean₀, hpos₀, hfeller₀, htend₀, hL₀⟩ :=
    exists_tendstoInDistribution_div_and_feller_rademacher
  let b : ℕ → ℝ := fun n ↦ √(∑ k ∈ Finset.range n, ∫ ω, X₀ k ω ^ 2 ∂P₀)
  let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ if 0 < n then X₀ k ω / b n else 0
  have hY_indep : ∀ n, iIndepFun ((Finset.range n).restrict (Y n)) P₀ := fun n ↦
    (hindep₀.restrict (Finset.range n)).comp
      (fun _ x ↦ if 0 < n then x / b n else 0) (fun _ ↦ by fun_prop)
  have hY_mean : ∀ n, ∀ k < n, ∫ ω, Y n k ω ∂P₀ = 0 := fun n k hk ↦ by
    have hn : 0 < n := Nat.zero_lt_of_lt hk
    have hrew : Y n k = fun ω ↦ (b n)⁻¹ * X₀ k ω := by
      ext ω; dsimp only [Y]; rw [ite_eq_left hn, div_eq_inv_mul]
    rw [hrew, integral_const_mul, hmean₀ k, mul_zero]
  have hY_feller : Tendsto (fun n ↦ (Finset.range n).fold max (0 : ℝ)
      (fun k ↦ ∫ ω, Y n k ω ^ 2 ∂P₀)) atTop (𝓝 0) :=
    hfeller₀.congr' (divArray_fold_max_eventuallyEq (P := P₀) X₀).symm
  have hY_tend : (have : ∀ n, IsProbabilityMeasure ((fun _ : ℕ ↦ P₀) n) := fun _ ↦ hP₀
      TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range n, Y n j ω)
        atTop id (fun _ ↦ P₀) (gaussianReal 0 1)) := by
    have ht : TendstoInDistribution (fun n ω ↦ (∑ k ∈ Finset.range n, X₀ k ω) / b n)
        atTop id (fun _ ↦ P₀) (gaussianReal 0 1) := htend₀
    rwa [← divArray_sum_eq P₀ X₀] at ht
  exact ⟨Ω, mΩ, fun _ ↦ P₀, fun _ ↦ hP₀, fun n ↦ n, Y,
    fun n k _ ↦ divArray_memLp hmem₀ b n k, hY_indep, hY_mean,
    divArray_sum_integral_sq hpos₀, hY_feller, hY_tend, hL₀⟩

/-- **Sharpness witness (concrete `Measure.pi` triangular array)**: Feller's maximum-variance
condition cannot be dropped from
`ProbabilityTheory.isLindebergArray_of_tendstoInDistribution_of_tendsto_fold_max`. Taking
independent `X n j ~ gaussianReal 0 ((1 / 2) ^ j / ∑ i ≤ n, (1 / 2) ^ i)` for `j ≤ n` on
`Measure.pi` gives row sums with law `gaussianReal 0 1` for every `n`, yet both the Feller
condition and `ProbabilityTheory.IsLindebergArray` fail. -/
theorem geometricGaussian_pi_tendstoInDistribution_not_feller :
    let vGeom : ℕ → ℝ≥0 := fun k ↦ ⟨(1 / 2 : ℝ) ^ k, by positivity⟩
    let μ : ℕ → Measure ℝ := fun k ↦ gaussianReal 0 (vGeom k)
    let P : ∀ n, Measure (Fin (n + 1) → ℝ) := fun n ↦ Measure.pi (fun k : Fin (n + 1) ↦ μ k.val)
    let s : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k
    let k : ℕ → ℕ := fun n ↦ n + 1
    let X : ∀ n, ℕ → (Fin (n + 1) → ℝ) → ℝ :=
      fun n j ω ↦ if hj : j < n + 1 then (√(s n))⁻¹ * ω ⟨j, hj⟩ else 0
    (∀ n, ∀ j < k n, MemLp (X n j) 2 (P n)) ∧
      (∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n)) ∧
      (∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0) ∧
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n)
        atTop (𝓝 ((1 : ℝ≥0) : ℝ)) ∧
      TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)
        atTop id P (gaussianReal 0 1) ∧
      ¬ Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)) atTop (𝓝 0) ∧
      ¬ IsLindebergArray X k P := by
  intro vGeom μ P s k X
  let c : ℕ → ℝ := fun n ↦ (√(s n))⁻¹
  have hs_ge : ∀ n, 1 ≤ s n := one_le_sum_half_pow_succ
  have hs_lt : ∀ n, s n < 2 := fun n ↦ sum_half_pow_lt_two (n + 1)
  have hlaw_eval : ∀ n {j : ℕ} (hj : j < n + 1),
      HasLaw (fun ω : Fin (n + 1) → ℝ ↦ ω ⟨j, hj⟩) (μ j) (P n) := fun n j hj ↦
    (measurePreserving_eval (fun k : Fin (n + 1) ↦ μ k.val) ⟨j, hj⟩).hasLaw
  have hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n) := fun n j hj ↦ by
    have hrew : X n j = fun ω ↦ c n * ω ⟨j, hj⟩ := by
      ext ω; dsimp only [X, c]; rw [dite_eq_left hj]
    rw [hrew]
    exact ((hlaw_eval n hj).memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)).const_mul (c n)
  have hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n) := fun n ↦ by
    let e : ↥(Finset.range (k n)) → Fin (n + 1) := fun j ↦ ⟨j.val, Finset.mem_range.mp j.property⟩
    have he : Function.Injective e := fun j₁ j₂ h ↦ Subtype.ext (Fin.mk.inj h)
    have hind : iIndepFun (fun (j : ↥(Finset.range (k n))) (ω : Fin (n + 1) → ℝ) ↦
        c n * ω (e j)) (P n) :=
      ((iIndepFun_pi (X := fun (_ : Fin (n + 1)) (x : ℝ) ↦ x)
        (fun _ ↦ measurable_id.aemeasurable)).precomp he).comp
        (fun _ x ↦ c n * x) (fun _ ↦ by fun_prop)
    refine hind.congr fun j ↦ .of_forall fun ω ↦ ?_
    dsimp only [Finset.restrict, X, c, e]
    rw [dite_eq_left (Finset.mem_range.mp j.property)]
  have hmean : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0 := fun n j hj ↦ by
    have hrew : X n j = fun ω ↦ c n * ω ⟨j, hj⟩ := by
      ext ω; dsimp only [X, c]; rw [dite_eq_left hj]
    rw [hrew, integral_const_mul, (hlaw_eval n hj).integral_eq,
      integral_id_gaussianReal, mul_zero]
  have hsq : ∀ n, ∀ j < k n, ∫ ω, X n j ω ^ 2 ∂P n = (s n)⁻¹ * (1 / 2 : ℝ) ^ j := fun n j hj ↦ by
    have hrew : (fun ω ↦ X n j ω ^ 2) = fun ω ↦ c n ^ 2 * ω ⟨j, hj⟩ ^ 2 := by
      ext ω; dsimp only [X, c]; rw [dite_eq_left hj, mul_pow]
    dsimp only [P]
    rw [hrew, integral_const_mul, integral_comp_pi μ hj (fun x : ℝ ↦ x ^ 2)
      (by fun_prop), TauCeti.Probability.integral_sq_gaussianReal]
    dsimp only [c, vGeom]; rw [zero_pow two_ne_zero, add_zero, inv_pow,
      Real.sq_sqrt (by linarith [hs_ge n])]; rfl
  have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_; symm
    rw [Finset.sum_congr rfl fun j hj ↦ hsq n j (Finset.mem_range.mp hj), ← Finset.mul_sum]
    change (s n)⁻¹ * s n = 1
    exact inv_mul_cancel₀ (by linarith [hs_ge n])
  have htend : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)
      atTop id P (gaussianReal 0 1) := by
    refine TendstoInDistribution.of_tendsto_charFun
      (fun n ↦ Finset.aemeasurable_fun_sum _ fun j hj ↦
        (hmem n j (Finset.mem_range.mp hj)).aemeasurable)
      measurable_id.aemeasurable fun t ↦ ?_
    rw [Measure.map_id]
    refine tendsto_const_nhds.congr fun n ↦ ?_; symm
    have hlaw_sum : HasLaw (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)
        (gaussianReal 0 1) (P n) := by
      let w : ℕ → ℝ≥0 := fun j ↦ .mk (c n ^ 2) (sq_nonneg _) * vGeom j
      have hX_law : ∀ j < k n, HasLaw (X n j) (gaussianReal 0 (w j)) (P n) := fun j hj ↦ by
        have hrew : X n j = fun ω ↦ c n * ω ⟨j, hj⟩ := by
          ext ω; dsimp only [X, c]; rw [dite_eq_left hj]
        rw [hrew]
        have hmul := gaussianReal_const_mul (hlaw_eval n hj) (c n)
        rw [mul_zero] at hmul
        exact hmul
      have hw_sum : ∑ j ∈ Finset.range (k n), w j = 1 := by
        rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]
        have hterm_coe : ∀ j ∈ Finset.range (k n), (w j : ℝ) = (s n)⁻¹ * (1 / 2 : ℝ) ^ j :=
          fun j _ ↦ by
            change c n ^ 2 * (vGeom j : ℝ) = (s n)⁻¹ * (1 / 2 : ℝ) ^ j
            dsimp only [c, vGeom]
            rw [inv_pow, Real.sq_sqrt (by linarith [hs_ge n])]; rfl
        rw [Finset.sum_congr rfl hterm_coe, ← Finset.mul_sum]
        exact inv_mul_cancel₀ (by linarith [hs_ge n])
      simpa [hw_sum] using hasLaw_sum_range_gaussianReal (hindep n) hX_law
    rw [hlaw_sum.map_eq]
  have hfeller_not : ¬ Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
      (fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)) atTop (𝓝 0) := by
    intro hfeller
    have hbound : ∀ n, (1 / 2 : ℝ) ≤ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n) := fun n ↦ by
      have h0 : (1 / 2 : ℝ) ≤ ∫ ω, X n 0 ω ^ 2 ∂P n := by
        rw [hsq n 0 (Nat.zero_lt_succ n), pow_zero, mul_one, one_div]
        exact inv_anti₀ (by linarith [hs_ge n]) (by linarith [hs_lt n])
      exact h0.trans (le_fold_max_zero (f := fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
    have hle : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto' hfeller hbound
    linarith
  exact ⟨hmem, hindep, hmean, hvar, htend, hfeller_not,
    fun hX ↦ hfeller_not hX.tendsto_fold_max_integral_sq⟩

/-- **Sharpness witness (normalized sequence with geometric variances)**: independent centered
Gaussians `X 0 ~ gaussianReal 0 1` and `X (k + 1) ~ gaussianReal 0 ⟨(1 / 2) ^ (k + 1), _⟩`
satisfy `(∑ k < n, X k) / b n ~ gaussianReal 0 1` for every `n ≥ 1` (and hence
`TendstoInDistribution` to `gaussianReal 0 1`), yet both Feller's variance-ratio condition and
`ProbabilityTheory.IsLindebergArray` fail. -/
theorem exists_tendstoInDistribution_div_not_feller_not_isLindebergArray :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (hP : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      HasLaw (X 0) (gaussianReal 0 1) P ∧
      (∀ k, HasLaw (X (k + 1)) (gaussianReal 0 ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity⟩) P) ∧
      (∀ k, MemLp (X k) 2 P) ∧
      iIndepFun X P ∧
      (∀ k, ∫ ω, X k ω ∂P = 0) ∧
      (∀ k, 0 < ∫ ω, X k ω ^ 2 ∂P) ∧
      (let b : ℕ → ℝ := fun n ↦ √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P)
       let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ if 0 < n then X k ω / b n else 0
       (∀ n, 1 ≤ n →
         HasLaw (fun ω ↦ (∑ k ∈ Finset.range n, X k ω) / b n) (gaussianReal 0 1) P) ∧
       (have : IsProbabilityMeasure P := hP
        TendstoInDistribution (fun n ω ↦ (∑ k ∈ Finset.range n, X k ω) / b n)
          atTop id (fun _ ↦ P) (gaussianReal 0 1)) ∧
       ¬ Tendsto (fun n ↦ (b n ^ 2)⁻¹ *
         (Finset.range n).fold max (0 : ℝ) (fun k ↦ ∫ ω, X k ω ^ 2 ∂P)) atTop (𝓝 0) ∧
       ¬ IsLindebergArray Y (fun n ↦ n) (fun _ ↦ P)) := by
  let vGeom : ℕ → ℝ≥0 := fun k ↦ ⟨(1 / 2 : ℝ) ^ k, by positivity⟩
  let μ : ℕ → Measure ℝ := fun k ↦ gaussianReal 0 (vGeom k)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi μ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hlaw : ∀ k, HasLaw (X k) (gaussianReal 0 (vGeom k)) P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval μ k⟩
  have hlaw0 : HasLaw (X 0) (gaussianReal 0 1) P := by
    have hv0 : vGeom 0 = 1 := by ext; exact pow_zero _
    simpa [hv0] using hlaw 0
  have hlaw_succ : ∀ k,
      HasLaw (X (k + 1)) (gaussianReal 0 ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity⟩) P :=
    fun k ↦ hlaw (k + 1)
  have hmem : ∀ k, MemLp (X k) 2 P := fun k ↦
    (hlaw k).memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  have hindep : iIndepFun X P := TauCeti.Probability.iIndepFun_eval_infinitePi μ
  have hmean : ∀ k, ∫ ω, X k ω ∂P = 0 := fun k ↦ by
    rw [(hlaw k).integral_eq, integral_id_gaussianReal]
  have hsq : ∀ k, ∫ ω, X k ω ^ 2 ∂P = (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp only [P, X]
    rw [integral_comp_infinitePi μ k (fun x : ℝ ↦ x ^ 2) (by fun_prop),
      TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]
    rfl
  have hpos : ∀ k, 0 < ∫ ω, X k ω ^ 2 ∂P := fun k ↦ by rw [hsq k]; positivity
  let b : ℕ → ℝ := fun n ↦ √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P)
  let Y : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n k ω ↦ if 0 < n then X k ω / b n else 0
  have hb_ge : ∀ n, 1 ≤ n → 1 ≤ b n ^ 2 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    have hsum_ge : (1 : ℝ) ≤ ∑ k ∈ Finset.range (m + 1), ∫ ω, X k ω ^ 2 ∂P := by
      simp_rw [hsq]; exact one_le_sum_half_pow_succ m
    dsimp only [b]; rw [Real.sq_sqrt (by linarith)]; exact hsum_ge
  have hb_lt : ∀ n, b n ^ 2 < 2 := fun n ↦ by
    have hsum_lt : ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P < 2 := by
      simp_rw [hsq]; exact sum_half_pow_lt_two n
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [b]; rw [Real.sq_sqrt hsum_nn]; exact hsum_lt
  have hlaw_norm : ∀ n, 1 ≤ n →
      HasLaw (fun ω ↦ (∑ k ∈ Finset.range n, X k ω) / b n) (gaussianReal 0 1) P := fun n hn ↦ by
    have hsum_eq : (fun ω ↦ (∑ k ∈ Finset.range n, X k ω) / b n) =
        fun ω ↦ ∑ k ∈ Finset.range n, (b n)⁻¹ * X k ω := by
      ext ω; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ ↦ div_eq_inv_mul _ _
    rw [hsum_eq]
    let w : ℕ → ℝ≥0 := fun k ↦ .mk ((b n)⁻¹ ^ 2) (sq_nonneg _) * vGeom k
    have hterm_law : ∀ k < n, HasLaw (fun ω ↦ (b n)⁻¹ * X k ω) (gaussianReal 0 (w k)) P :=
      fun k _ ↦ by
        have hmul := gaussianReal_const_mul (hlaw k) (b n)⁻¹
        rw [mul_zero] at hmul
        exact hmul
    have hw_sum : ∑ k ∈ Finset.range n, w k = 1 := by
      rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]
      have hsum_pos : 0 < ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P :=
        sum_integral_sq_pos_of_pos hpos hn
      have hb_sq : b n ^ 2 = ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P :=
        Real.sq_sqrt hsum_pos.le
      have hterm_coe : ∀ k ∈ Finset.range n, (w k : ℝ) = (b n ^ 2)⁻¹ * ∫ ω, X k ω ^ 2 ∂P :=
        fun k _ ↦ by
          change (b n)⁻¹ ^ 2 * (vGeom k : ℝ) = (b n ^ 2)⁻¹ * ∫ ω, X k ω ^ 2 ∂P
          rw [hsq k, inv_pow]; rfl
      rw [Finset.sum_congr rfl hterm_coe, ← Finset.mul_sum, ← hb_sq]
      exact inv_mul_cancel₀ (hb_sq ▸ hsum_pos.ne')
    have hind_scaled : iIndepFun ((Finset.range n).restrict (fun k ω ↦ (b n)⁻¹ * X k ω)) P :=
      (hindep.restrict (Finset.range n)).comp (fun _ x ↦ (b n)⁻¹ * x) (fun _ ↦ by fun_prop)
    simpa [hw_sum] using hasLaw_sum_range_gaussianReal hind_scaled hterm_law
  have htend : TendstoInDistribution (fun n ω ↦ (∑ k ∈ Finset.range n, X k ω) / b n)
      atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
    refine TendstoInDistribution.of_tendsto_charFun
      (fun n ↦ (Finset.aemeasurable_fun_sum _ fun k _ ↦
        (hmem k).aemeasurable).div_const _)
      measurable_id.aemeasurable fun t ↦ ?_
    rw [Measure.map_id]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [(hlaw_norm n hn).map_eq]
  have hfeller_not : ¬ Tendsto (fun n ↦ (b n ^ 2)⁻¹ *
      (Finset.range n).fold max (0 : ℝ) (fun k ↦ ∫ ω, X k ω ^ 2 ∂P)) atTop (𝓝 0) := by
    intro hfeller
    have hbound : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ (b n ^ 2)⁻¹ *
        (Finset.range n).fold max (0 : ℝ) (fun k ↦ ∫ ω, X k ω ^ 2 ∂P) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h0 : (1 : ℝ) ≤ (Finset.range n).fold max (0 : ℝ) (fun k ↦ ∫ ω, X k ω ^ 2 ∂P) :=
        (le_fold_max_zero (Finset.mem_range.mpr hn)).trans_eq' (by rw [hsq 0, pow_zero])
      have hinv : (1 / 2 : ℝ) ≤ (b n ^ 2)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by linarith [hb_ge n hn]) (by linarith [hb_lt n])
      nlinarith [fold_max_zero_nonneg (Finset.range n) (fun k ↦ ∫ ω, X k ω ^ 2 ∂P)]
    have hle : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto hfeller hbound
    linarith
  have hnot_lind : ¬ IsLindebergArray Y (fun n ↦ n) (fun _ ↦ P) := fun hY ↦
    hfeller_not (hY.tendsto_fold_max_integral_sq.congr' (divArray_fold_max_eventuallyEq (P := P) X))
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hlaw0, hlaw_succ, hmem, hindep, hmean, hpos,
    hlaw_norm, htend, hfeller_not, hnot_lind⟩

/-- **Sharpness witness (triangular array)**: Feller's maximum-variance condition cannot be
dropped from `ProbabilityTheory.isLindebergArray_of_tendstoInDistribution_of_tendsto_fold_max`.
Taking independent `X n j ~ gaussianReal 0 ((1 / 2) ^ j / ∑ i ≤ n, (1 / 2) ^ i)` for `j ≤ n`
gives row sums distributed as `gaussianReal 0 1` for every `n`, yet both the Feller condition and
`ProbabilityTheory.IsLindebergArray` fail. -/
theorem exists_tendstoInDistribution_not_feller_not_isLindebergArray :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω)
      (P : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (P n))
      (k : ℕ → ℕ) (X : ℕ → ℕ → Ω → ℝ),
      (∀ n, ∀ j < k n, MemLp (X n j) 2 (P n)) ∧
      (∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n)) ∧
      (∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0) ∧
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n)
        atTop (𝓝 ((1 : ℝ≥0) : ℝ)) ∧
      (have : ∀ n, IsProbabilityMeasure (P n) := hP
       TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)
         atTop id P (gaussianReal 0 1)) ∧
      ¬ Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n)) atTop (𝓝 0) ∧
      ¬ IsLindebergArray X k P := by
  obtain ⟨Ω, mΩ, P₀, hP₀, X₀, _, _, hmem₀, hindep₀, hmean₀, hpos₀, _, htend₀, hfeller₀, hnotL₀⟩ :=
    exists_tendstoInDistribution_div_not_feller_not_isLindebergArray
  let b : ℕ → ℝ := fun n ↦ √(∑ k ∈ Finset.range n, ∫ ω, X₀ k ω ^ 2 ∂P₀)
  let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ if 0 < n then X₀ k ω / b n else 0
  have hY_indep : ∀ n, iIndepFun ((Finset.range n).restrict (Y n)) P₀ := fun n ↦
    (hindep₀.restrict (Finset.range n)).comp
      (fun _ x ↦ if 0 < n then x / b n else 0) (fun _ ↦ by fun_prop)
  have hY_mean : ∀ n, ∀ k < n, ∫ ω, Y n k ω ∂P₀ = 0 := fun n k hk ↦ by
    have hn : 0 < n := Nat.zero_lt_of_lt hk
    have hrew : Y n k = fun ω ↦ (b n)⁻¹ * X₀ k ω := by
      ext ω; dsimp only [Y]; rw [ite_eq_left hn, div_eq_inv_mul]
    rw [hrew, integral_const_mul, hmean₀ k, mul_zero]
  have hY_feller : ¬ Tendsto (fun n ↦ (Finset.range n).fold max (0 : ℝ)
      (fun k ↦ ∫ ω, Y n k ω ^ 2 ∂P₀)) atTop (𝓝 0) :=
    fun h ↦ hfeller₀ (h.congr' (divArray_fold_max_eventuallyEq (P := P₀) X₀))
  have hY_tend : (have : ∀ n, IsProbabilityMeasure ((fun _ : ℕ ↦ P₀) n) := fun _ ↦ hP₀
      TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range n, Y n j ω)
        atTop id (fun _ ↦ P₀) (gaussianReal 0 1)) := by
    have ht : TendstoInDistribution (fun n ω ↦ (∑ k ∈ Finset.range n, X₀ k ω) / b n)
        atTop id (fun _ ↦ P₀) (gaussianReal 0 1) := htend₀
    rwa [← divArray_sum_eq P₀ X₀] at ht
  exact ⟨Ω, mΩ, fun _ ↦ P₀, fun _ ↦ hP₀, fun n ↦ n, Y,
    fun n k _ ↦ divArray_memLp hmem₀ b n k, hY_indep, hY_mean,
    divArray_sum_integral_sq hpos₀, hY_tend, hY_feller, hnotL₀⟩

end Witnesses

end ProbabilityTheory
