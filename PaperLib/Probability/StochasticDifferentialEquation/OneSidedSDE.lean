module

public import PaperLib.Probability.StochasticDifferentialEquation.LipschitzSDE

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Multi-Brownian Itô SDEs: Localization, Pathwise Uniqueness, $L^p$ Growth, and Perturbation Bounds

This module establishes four foundational a priori and stability estimates for finite-dimensional
multi-Brownian Itô stochastic differential equation solutions
(`ProbabilityTheory.IsMultiBrownianSDESolution`) on an arbitrary raw filtered probability space
`(Ω, mΩ, ℱ, P)` driven by mutually independent filtered Brownian motions
`hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P`:

1. **Stopped coincidence / localization (`eq_ae_of_isMultiBrownianSDESolution_of_eq_on_stopped`)**:
   if two solutions with a.s. equal initial data remain in a domain `U` with matching coefficients
   strictly before an `ℱ`-stopping time `τ` on `[0, T]`, and `(b₂, σ₂)` is one-sided Lipschitz in
   drift and Frobenius-Lipschitz in diffusion on `U`, then the solutions agree a.s. for all
   `t ≤ T` with `t ≤ τ`.
2. **Global / domain pathwise uniqueness
   (`eq_ae_of_isMultiBrownianSDESolution_of_oneSidedLipschitz`)**: specialization to `τ = ⊤`.
3. **Uniform $L^p$ (`p > 0`) running-supremum moment bound under one-sided linear growth
   (`exists_const_integral_sSup_norm_rpow_le_of_oneSidedGrowth`)**: a constant `C ≥ 0` depending
   only on `T, p, K₁, K₂, Mσ, Mξ` uniformly bounds `E[sup_{t ∈ [0, T]} ‖X_t‖^p]` whenever
   `⟪x, b(s, x)⟫ ≤ K₁ + K₂ ‖x‖^2`, `frobNorm (σ(s, x)) ≤ Mσ`, and `‖ξ‖ ≤ Mξ` a.s.
4. **One-sided-Lipschitz $L^p$ (`p ≥ 2`) drift-perturbation bound
   (`integral_sSup_norm_sub_rpow_le_of_oneSidedLipschitz`)**: a constant `C ≥ 0` depending only on
   `T, p, L` bounds `E[sup_{t ∈ [0, T]} ‖X_t - Y_t‖^p]` in terms of
   `E[∫_0^T ‖b₁(s, X_s) - b₂(s, X_s)‖^p ds]` for two solutions with common diffusion `σ` and initial
   datum `ξ`.

## Main declarations

* `ProbabilityTheory.eq_ae_of_isMultiBrownianSDESolution_of_eq_on_stopped`
* `ProbabilityTheory.eq_ae_of_isMultiBrownianSDESolution_of_oneSidedLipschitz`
* `ProbabilityTheory.exists_const_integral_sSup_norm_rpow_le_of_oneSidedGrowth`
* `ProbabilityTheory.integral_sSup_norm_sub_rpow_le_of_oneSidedLipschitz`

## References

* Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi, *Strong solution and approximation of
  time-dependent radial Dunkl processes with multiplicative noise*, arXiv:2410.10457 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Private Algebraic, Measure-Theoretic, and Localization Helpers -/

section PrivateHelpers

private lemma rpow_add3_le {a b c q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : 0 ≤ q) :
    (a + b + c) ^ q ≤ 3 ^ q * (a ^ q + b ^ q + c ^ q) := by
  let m := max a (max b c)
  have hm : 0 ≤ m := ha.trans (le_max_left _ _)
  have hsum : a + b + c ≤ 3 * m := by
    linarith [le_max_left a (max b c), (le_max_left b c).trans (le_max_right a (max b c)),
      (le_max_right b c).trans (le_max_right a (max b c))]
  have hm_le : m ^ q ≤ a ^ q + b ^ q + c ^ q := by
    have haq := Real.rpow_nonneg ha q; have hbq := Real.rpow_nonneg hb q
    have hcq := Real.rpow_nonneg hc q
    rcases le_total a (max b c) with h1 | h1
    · rcases le_total b c with h2 | h2 <;>
        simp only [m, max_eq_right h1, max_eq_right h2, max_eq_left h2] <;> linarith
    · simp only [m, max_eq_left h1]; linarith
  exact ((Real.rpow_le_rpow (by linarith) hsum hq).trans_eq (Real.mul_rpow (by norm_num) hm)).trans
    (mul_le_mul_of_nonneg_left hm_le (Real.rpow_nonneg (by norm_num) q))

private lemma rpow_sq_half {x p : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (p / 2) = x ^ p := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; congr 1; push_cast; ring

private lemma rpow_half_sq {x q : ℝ} (hx : 0 ≤ x) : (x ^ (q / 2)) ^ 2 = x ^ q := by
  rw [← Real.rpow_natCast (x ^ (q / 2)) 2, ← Real.rpow_mul hx]
  push_cast; rw [div_mul_cancel₀ _ two_ne_zero]

private lemma rpow_le_three_add {x a b c p : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hp : 0 ≤ p) (h : x ^ 2 ≤ a + b + c) :
    x ^ p ≤ 3 ^ (p / 2) * a ^ (p / 2) + 3 ^ (p / 2) * b ^ (p / 2) + 3 ^ (p / 2) * c ^ (p / 2) := by
  rw [← rpow_sq_half hx]
  exact ((Real.rpow_le_rpow (sq_nonneg x) h (by linarith)).trans
    (rpow_add3_le ha hb hc (by linarith))).trans_eq (by ring)

private lemma rpow_le_one_add_rpow {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hab : a ≤ b) :
    u ^ a ≤ 1 + u ^ b := by
  rcases le_total u 1 with h1 | h1
  · exact (Real.rpow_le_rpow hu h1 ha).trans
      (by rw [Real.one_rpow]; exact le_add_of_nonneg_right (Real.rpow_nonneg hu b))
  · exact (Real.rpow_le_rpow_of_exponent_le h1 hab).trans (le_add_of_nonneg_left zero_le_one)

private lemma mul_le_young_sq {δ a b : ℝ} (hδ : 0 < δ) :
    a * b ≤ δ * a ^ 2 + (1 / (4 * δ)) * b ^ 2 := by
  have h4 : 0 < 4 * δ := by positivity
  have hdiv := (div_le_div_iff_of_pos_right h4).mpr
    (show 4 * δ * (a * b) ≤ 4 * δ * (δ * a ^ 2) + b ^ 2 by nlinarith [sq_nonneg (2 * δ * a - b)])
  rwa [mul_div_cancel_left₀ _ h4.ne', add_div, mul_div_cancel_left₀ _ h4.ne', div_eq_inv_mul,
    ← one_div] at hdiv

private lemma sum_inner_col_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : EuclideanSpace ℝ ι) (A : Matrix ι κ ℝ) :
    ∑ j : κ, (2 * ∑ i : ι, v.ofLp i * A i j) ^ 2 ≤ 4 * ‖v‖ ^ 2 * frobNorm A ^ 2 := by
  have hv : ∑ i : ι, (v.ofLp i) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  calc ∑ j : κ, (2 * ∑ i : ι, v.ofLp i * A i j) ^ 2
      = 4 * ∑ j : κ, (∑ i : ι, v.ofLp i * A i j) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 4 * ∑ j : κ, ((∑ i : ι, (v.ofLp i) ^ 2) * ∑ i : ι, (A i j) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v.ofLp (A · j))
          (by norm_num)
    _ = 4 * ‖v‖ ^ 2 * frobNorm A ^ 2 := by
        rw [← Finset.mul_sum, hv, frobNorm_sq, Finset.sum_comm]; ring

private lemma abs_two_inner_col_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : EuclideanSpace ℝ ι) (A : Matrix ι κ ℝ) (j : κ) :
    |2 * ∑ i : ι, v.ofLp i * A i j| ≤ 2 * ‖v‖ * frobNorm A := by
  have hsq : (2 * ∑ i : ι, v.ofLp i * A i j) ^ 2 ≤ (2 * ‖v‖ * frobNorm A) ^ 2 :=
    (Finset.single_le_sum (f := fun k : κ ↦ (2 * ∑ i : ι, v.ofLp i * A i k) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      ((sum_inner_col_sq_le v A).trans_eq (by ring))
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg v)) (frobNorm_nonneg A))] at h

private lemma sum_sq_sub_le_of_frobNorm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : Matrix ι κ ℝ} {C : ℝ} (h : frobNorm (A - B) ≤ C) :
    ∑ i : ι, ∑ j : κ, (A i j - B i j) ^ 2 ≤ C ^ 2 := by
  have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) h 2
  rw [frobNorm_sq] at hsq
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl).trans_le hsq

private lemma coe_untopA_min_coe (t : ℝ≥0) (x : WithTop ℝ≥0) :
    ((min (t : WithTop ℝ≥0) x).untopA : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) x := by
  cases x with
  | top => simp; rfl
  | coe a => rw [← WithTop.coe_min]; rfl

private lemma nnvolume_restrict_Iic_eq_Ioo (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioo 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Ioc]; rfl

private lemma setIntegral_const_Ioc_nnvolume (t : ℝ≥0) (C : ℝ) :
    ∫ _ in Set.Ioc 0 t, C ∂nnvolume = C * (t : ℝ) := by
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
    ENNReal.coe_toReal, mul_comm]

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} (t : ℝ≥0)
    (hf : AEStronglyMeasurable (fun r : ℝ ↦ f r.toNNReal) (volume.restrict (Set.Ioc 0 (t : ℝ)))) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  have hmap : (nnvolume.restrict (Set.Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)) := by
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hmap,
    integral_map NNReal.continuous_coe.aemeasurable (hmap.symm ▸ hf)]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp

private lemma integrableOn_rpow_of_rpow_le {f : ℝ≥0 → ℝ} {t : ℝ≥0} {r q : ℝ}
    (hr : 0 ≤ r) (hrq : r ≤ q) (hq : 0 < q) (hf_nn : ∀ s, 0 ≤ f s)
    (hf_int : IntegrableOn (fun s ↦ f s ^ q) (Set.Ioc 0 t) nnvolume) :
    AEStronglyMeasurable f (nnvolume.restrict (Set.Ioc 0 t)) ∧
      IntegrableOn (fun s ↦ f s ^ r) (Set.Ioc 0 t) nnvolume := by
  have hf_asm : AEStronglyMeasurable f (nnvolume.restrict (Set.Ioc 0 t)) :=
    ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / q)).comp_aestronglyMeasurable
      hf_int.aestronglyMeasurable).congr (.of_forall fun s ↦ by
        dsimp only [Function.comp_apply]
        rw [← Real.rpow_mul (hf_nn s), mul_one_div_cancel hq.ne', Real.rpow_one])
  refine ⟨hf_asm, ((integrableOn_const (s := Set.Ioc 0 t) (C := (1 : ℝ))
      (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).add hf_int).mono'
    ((Real.continuous_rpow_const hr).comp_aestronglyMeasurable hf_asm) (.of_forall fun s ↦ ?_)⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn s) r)]
  exact rpow_le_one_add_rpow (hf_nn s) hr hrq

private lemma rpow_setIntegral_Ioc_le {f : ℝ≥0 → ℝ} {t : ℝ≥0} {q : ℝ} (hq : 1 ≤ q)
    (hf_nn : ∀ s, 0 ≤ f s) (hf_int : IntegrableOn (fun s ↦ f s ^ q) (Set.Ioc 0 t) nnvolume) :
    (∫ s in Set.Ioc 0 t, f s ∂nnvolume) ^ q ≤
      (t : ℝ) ^ (q - 1) * ∫ s in Set.Ioc 0 t, f s ^ q ∂nnvolume := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · simp [Real.zero_rpow hq_pos.ne']
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨hf_asm, hf_int1'⟩ := integrableOn_rpow_of_rpow_le zero_le_one hq hq_pos hf_nn hf_int
  have hIq_nn : 0 ≤ ∫ s in Set.Ioc 0 t, f s ^ q ∂nnvolume :=
    setIntegral_nonneg measurableSet_Ioc fun s _ ↦ Real.rpow_nonneg (hf_nn s) q
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := nnvolume.restrict (Set.Ioc 0 t)) (f := f) (p := 1) (q := ENNReal.ofReal q)
    (by simpa [ENNReal.one_le_ofReal] using hq) hf_asm
  have hl1 : eLpNorm f 1 (nnvolume.restrict (Set.Ioc 0 t)) =
      ENNReal.ofReal (∫ s in Set.Ioc 0 t, f s ∂nnvolume) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf_asm,
      ofReal_integral_eq_lintegral_ofReal
        (show IntegrableOn f (Set.Ioc 0 t) nnvolume by simpa only [Real.rpow_one] using hf_int1')
        (.of_forall hf_nn)]
    exact lintegral_congr fun s ↦ Real.eNorm_eq_ofReal (hf_nn s)
  have hlq : eLpNorm f (ENNReal.ofReal q) (nnvolume.restrict (Set.Ioc 0 t)) =
      ENNReal.ofReal ((∫ s in Set.Ioc 0 t, f s ^ q ∂nnvolume) ^ (1 / q)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top hf_asm, ENNReal.toReal_ofReal hq_pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg hIq_nn (by positivity),
      ofReal_integral_eq_lintegral_ofReal hf_int
        (.of_forall fun s ↦ Real.rpow_nonneg (hf_nn s) q)]
    congr 1; exact lintegral_congr fun s ↦ by
      rw [Real.eNorm_eq_ofReal (hf_nn s), ENNReal.ofReal_rpow_of_nonneg (hf_nn s) hq_pos.le]
  rw [hl1, hlq, Measure.restrict_apply_univ, nnvolume_Ioc, tsub_zero, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hq_pos.le, div_one,
    ENNReal.ofReal_rpow_of_nonneg t.coe_nonneg
      (by rw [sub_nonneg, one_div]; exact inv_le_one_of_one_le₀ hq),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hIq_nn _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hIq_nn _)
      (Real.rpow_nonneg t.coe_nonneg _))] at hholder
  have hrpow := Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hf_nn s)
    hholder hq_pos.le
  rwa [Real.mul_rpow (Real.rpow_nonneg hIq_nn _) (Real.rpow_nonneg t.coe_nonneg _),
    ← Real.rpow_mul hIq_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one,
    ← Real.rpow_mul t.coe_nonneg, show (1 - 1 / q) * q = q - 1 by field_simp [hq_pos.ne'],
    mul_comm] at hrpow

private lemma rpow_setIntegral_Ioc_sq_le {g : ℝ≥0 → ℝ} {t T : ℝ≥0} {p : ℝ} (hp : 2 ≤ p)
    (htT : t ≤ T) (hg_nn : ∀ s, 0 ≤ g s) (hg_cont : Continuous g) :
    (∫ s in Set.Ioc 0 t, g s ^ 2 ∂nnvolume) ^ (p / 2) ≤
      (T : ℝ) ^ (p / 2 - 1) * ∫ s in Set.Ioc 0 t, g s ^ p ∂nnvolume := by
  have heq : (fun s ↦ (g s ^ 2) ^ (p / 2)) = fun s ↦ g s ^ p :=
    funext fun s ↦ rpow_sq_half (hg_nn s)
  have h1 := rpow_setIntegral_Ioc_le (f := fun s ↦ g s ^ 2) (t := t) (by linarith)
    (fun _ ↦ sq_nonneg _) (heq ▸ (hg_cont.rpow_const fun _ ↦
      Or.inr (by linarith)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  rw [heq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr htT) (by linarith))
    (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ Real.rpow_nonneg (hg_nn s) p))

private lemma integrableOn_sq_of_rpow {f : ℝ≥0 → ℝ} {T : ℝ≥0} {p : ℝ} (hp : 2 ≤ p)
    (hf_nn : ∀ s, 0 ≤ f s) (hf_int : IntegrableOn (fun s ↦ f s ^ p) (Set.Ioc 0 T) nnvolume) :
    IntegrableOn (fun s ↦ f s ^ 2) (Set.Ioc 0 T) nnvolume := by
  simpa only [Real.rpow_two] using
    (integrableOn_rpow_of_rpow_le (by norm_num : (0 : ℝ) ≤ 2) hp (by linarith) hf_nn hf_int).2

private lemma setIntegral_Ioc_sq_le_mul {g : ℝ≥0 → ℝ} {t T : ℝ≥0} {M : ℝ} (htT : t ≤ T)
    (hg_cont : Continuous g) (hg_nn : ∀ s, 0 ≤ g s) (hg_le : ∀ s, g s ≤ M) :
    ∫ s in Set.Ioc 0 t, g s ^ 2 ∂nnvolume ≤ M ^ 2 * (T : ℝ) := by
  have h1 := setIntegral_mono_on
    ((hg_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (integrableOn_const (s := Set.Ioc 0 t) (C := M ^ 2)
      (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
    measurableSet_Ioc fun s _ ↦ pow_le_pow_left₀ (hg_nn s) (hg_le s) 2
  rw [setIntegral_const_Ioc_nnvolume] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT) (sq_nonneg M))

private lemma ae_ne_const_nnvolume_Ioc (t : ℝ≥0) (x : WithTop ℝ≥0) :
    ∀ᵐ (s : ℝ≥0) ∂(nnvolume.restrict (Set.Ioc 0 t)), (s : WithTop ℝ≥0) ≠ x := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · exact .of_forall fun _ ↦ WithTop.coe_ne_top
  · lift x to ℝ≥0 using hx
    rw [ae_iff]; simp only [not_not, WithTop.coe_eq_coe, Set.ofPred_eq_eq_singleton]
    rw [Measure.restrict_apply (MeasurableSet.singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)

private lemma ae_ne_stoppingTime_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (S : ℝ≥0) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure S).prod P), (p.1 : WithTop ℝ≥0) ≠ σ p.2 := by
  have hmeas : MeasurableSet {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) = σ p.2} :=
    measurableSet_eq_fun (WithTop.continuous_coe.measurable.comp measurable_fst)
      ((hσ.measurable.mono hσ.measurableSpace_le le_rfl).comp measurable_snd)
  rw [ae_iff]; simp only [not_not]; rw [Measure.prod_apply_symm hmeas]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun ω ↦ ?_)
  change timeMeasure S {s : ℝ≥0 | (s : WithTop ℝ≥0) = σ ω} = 0
  rw [timeMeasure_eq_nnvolume_restrict]
  simpa only [ae_iff, not_not] using ae_ne_const_nnvolume_Ioc S (σ ω)

private lemma exists_everywhere_continuous_aug {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E]
    {Z : ℝ≥0 → Ω → E} (hZ_pred : IsStronglyPredictable ℱ Z)
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω)) :
    ∃ Zc : ℝ≥0 → Ω → E, StronglyAdapted (ℱ.ambientNullAugmentation P) Zc ∧
      (∀ ω, Continuous (fun t ↦ Zc t ω)) ∧ Zc ≡ᵐ[P] Z := by
  classical
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hZ_cont
  refine ⟨fun t ↦ Nᶜ.indicator (Z t), fun t ↦
      ((hZ_pred.stronglyAdapted t).mono
        ((Filtration.ambientNullAugmentation P).le_closure ℱ t)).indicator
        (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null).compl,
    fun ω ↦ by
      by_cases hω : ω ∈ Nᶜ
      · have hcont : Continuous (fun t ↦ Z t ω) := not_not.mp fun hc' ↦ hω (hN_sub hc')
        simpa only [indicator_of_mem hω] using hcont
      · simpa only [indicator_of_notMem hω] using continuous_const,
    (show ∀ᵐ ω ∂P, ω ∈ Nᶜ from compl_mem_ae_iff.mpr hN_null).mono fun ω hω t ↦
      indicator_of_mem hω (Z t)⟩

private lemma hitting_norm_ge_props {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E] {Zc : ℝ≥0 → Ω → E}
    (hZc_sa : StronglyAdapted 𝒢 Zc) (hZc_cont : ∀ ω, Continuous (fun t ↦ Zc t ω)) (R : ℝ) :
    let ρ := fun ω ↦ Function.hittingAfter (fun t ↦ ‖Zc t ω‖) (Set.Ici R) 0
    IsStoppingTime 𝒢 ρ ∧
    (∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < ρ ω → ‖Zc s ω‖ < R) ∧
    (∀ ω (u : ℝ≥0), 0 < ρ ω → (u : WithTop ℝ≥0) ≤ ρ ω → ‖Zc u ω‖ ≤ R) := by
  intro ρ
  have hlt : ∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < ρ ω → ‖Zc s ω‖ < R := fun ω s hs ↦ by
    by_contra hge
    exact hs.not_ge ((isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
      (X := fun t ω' ↦ ‖Zc t ω'‖) (hZc_cont ω).norm.isRightContinuous).mpr
      ⟨s, ⟨zero_le, le_rfl⟩, not_lt.mp hge⟩)
  refine ⟨(show Adapted 𝒢 (fun t ω ↦ ‖Zc t ω‖) from
      fun t ↦ (hZc_sa t).norm.measurable).isStoppingTime_hittingAfter_of_isClosed
      (fun ω ↦ (hZc_cont ω).norm) isClosed_Ici 0, hlt, fun ω u hpos hu ↦ ?_⟩
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu_pos
  · exact (hlt ω 0 hpos).le
  · let seq (n : ℕ) : ℝ≥0 := u * (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)
    have hseq_lt (n : ℕ) : seq n < u := by
      dsimp only [seq]; rw [div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hu_pos
    have hseq_tend : Tendsto seq atTop (𝓝 u) := NNReal.tendsto_coe.mp <| by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [sub_zero] at h1
      simpa only [seq, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add,
        Nat.cast_one, NNReal.coe_add, NNReal.coe_one, mul_div_assoc, mul_one] using
        (h1.congr fun n ↦ by field_simp; ring).const_mul (u : ℝ)
    exact le_of_tendsto ((hZc_cont ω).norm.continuousAt.tendsto.comp hseq_tend)
      (.of_forall fun n ↦ (hlt ω (seq n) ((WithTop.coe_lt_coe.mpr (hseq_lt n)).trans_le hu)).le)

private lemma exists_nat_lt_hitting_norm {Ω E : Type*} [NormedAddCommGroup E]
    {Zc : ℝ≥0 → Ω → E} (hZc_cont : ∀ ω, Continuous (fun t ↦ Zc t ω)) (T : ℝ≥0) (ω : Ω) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (T : WithTop ℝ≥0) < Function.hittingAfter (fun t ↦ ‖Zc t ω‖) (Set.Ici (R : ℝ)) 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hZc_cont ω).continuousOn
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt M
  refine ⟨R₀, fun R hR ↦ by_contra fun hle ↦ ?_⟩
  obtain ⟨u, hu, hRu⟩ := (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
    (X := fun t ω' ↦ ‖Zc t ω'‖) (hZc_cont ω).norm.isRightContinuous).mp (not_lt.mp hle)
  linarith [hM u hu, Set.mem_Ici.mp hRu, (Nat.cast_le (α := ℝ)).mpr hR]

private lemma stoppedProcess_norm_le_of_hitting {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] {Zc : ℝ≥0 → Ω → E} {T : ℝ≥0} {R : ℕ} {M₀ : ℝ}
    {ρ : Ω → WithTop ℝ≥0}
    (hρ_le : ∀ ω (u : ℝ≥0), 0 < ρ ω → (u : WithTop ℝ≥0) ≤ ρ ω → ‖Zc u ω‖ ≤ (R : ℝ))
    (h0 : ∀ᵐ ω ∂P, ‖Zc 0 ω‖ ≤ M₀) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ‖stoppedProcess Zc (fun ω' ↦ min (T : WithTop ℝ≥0) (ρ ω')) t ω‖ ≤ max (R : ℝ) M₀ := by
  filter_upwards [h0] with ω hω0 t
  let u := (min (t : WithTop ℝ≥0) (min (T : WithTop ℝ≥0) (ρ ω))).untopA
  have hu_eq : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (min (T : WithTop ℝ≥0) (ρ ω)) :=
    coe_untopA_min_coe t _
  change ‖Zc u ω‖ ≤ max (R : ℝ) M₀
  rcases eq_or_lt_of_le (zero_le : (0 : WithTop ℝ≥0) ≤ ρ ω) with hρ0 | hρpos
  · have hu0 : u = 0 := WithTop.coe_eq_zero.mp <| le_antisymm
      (hu_eq ▸ (min_le_right _ _).trans ((min_le_right _ _).trans hρ0.symm.le)) zero_le
    exact hu0 ▸ hω0.trans (le_max_right _ _)
  · exact (hρ_le ω u hρpos (hu_eq ▸ (min_le_right _ _).trans (min_le_right _ _))).trans
      (le_max_left _ _)

private lemma norm_le_sSup_norm_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0 → E}
    (hf : Continuous f) {u t : ℝ≥0} (hut : u ≤ t) :
    ‖f u‖ ≤ sSup ((fun s ↦ ‖f s‖) '' Set.Icc 0 t) :=
  le_csSup (isCompact_Icc.image hf.norm).bddAbove ⟨u, ⟨zero_le, hut⟩, rfl⟩

private lemma continuous_sSup_norm_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ≥0 → E} (hf : Continuous f) :
    Continuous (fun t : ℝ≥0 ↦ sSup ((fun u ↦ ‖f u‖) '' Set.Icc 0 t)) := by
  let g (t : ℝ≥0) : ℝ := sSup ((fun u ↦ ‖f u‖) '' Set.Icc 0 t)
  have hmono : Monotone g := fun _ _ hle ↦ csSup_le_csSup (isCompact_Icc.image hf.norm).bddAbove
    ((Set.nonempty_Icc.mpr zero_le).image _) (Set.image_mono (Set.Icc_subset_Icc_right hle))
  have hstep {ε' : ℝ} (hε' : 0 ≤ ε') {ta tb : ℝ≥0}
      (hbd : ∀ u ∈ Set.Icc ta tb, ‖f u‖ ≤ ‖f ta‖ + ε') : g tb ≤ g ta + ε' := by
    refine csSup_le ((Set.nonempty_Icc.mpr zero_le).image _) ?_; rintro _ ⟨u, hu, rfl⟩
    rcases le_total u ta with hle | hge
    · exact (norm_le_sSup_norm_Icc hf hle).trans (by linarith)
    · linarith [hbd u ⟨hge, hu.2⟩, norm_le_sSup_norm_Icc hf (le_refl ta)]
  refine continuous_iff_continuousAt.mpr fun t ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hf.norm.continuousAt (x := t)) (ε / 4)
    (by positivity)
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hcl : ∀ {u : ℝ≥0}, dist u t < δ → |‖f u‖ - ‖f t‖| < ε / 4 := fun h ↦ by
    simpa [Real.dist_eq] using hclose h
  rw [Real.dist_eq]
  rcases le_total t s with hts | hst
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hts))]
    have hle := hstep (by positivity : 0 ≤ ε / 4) (ta := t) (tb := s) fun u hu ↦ by
      have hd : dist u t < δ := by
        rw [NNReal.dist_eq, abs_lt] at hs ⊢
        constructor <;> linarith [NNReal.coe_le_coe.mpr hu.1, NNReal.coe_le_coe.mpr hu.2]
      linarith [(abs_lt.mp (hcl hd)).2]
    linarith
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono hst))]
    have hle := hstep (by positivity : 0 ≤ ε / 2) (ta := s) (tb := t) fun u hu ↦ by
      have hd : dist u t < δ := by
        rw [NNReal.dist_eq, abs_lt] at hs ⊢
        constructor <;> linarith [NNReal.coe_le_coe.mpr hu.1, NNReal.coe_le_coe.mpr hu.2]
      linarith [(abs_lt.mp (hcl hd)).2, (abs_lt.mp (hcl hs)).1]
    linarith

private lemma integrableOn_const_mul_sSup_sq {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0 → E}
    (hf : Continuous f) (c : ℝ) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ c * sSup ((fun u ↦ ‖f u‖) '' Set.Icc 0 s) ^ 2) (Set.Ioc 0 t) nnvolume :=
  (((continuous_sSup_norm_Icc hf).pow 2).const_mul c).continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self

private lemma measurable_sSup_norm_Icc {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E] {Zc : ℝ≥0 → Ω → E}
    (hZc_sa : StronglyAdapted 𝒢 Zc) (hZc_cont : ∀ ω, Continuous (fun t ↦ Zc t ω)) (t : ℝ≥0) :
    Measurable (fun ω ↦ sSup ((fun u ↦ ‖Zc u ω‖) '' Set.Icc 0 t)) := by
  refine (measurable_of_Ici fun c ↦ ?_).mono (𝒢.le t) le_rfl
  have heq : (fun ω ↦ sSup ((fun u ↦ ‖Zc u ω‖) '' Set.Icc 0 t)) ⁻¹' Set.Ici c =
      {ω | Function.hittingAfter (fun u ↦ ‖Zc u ω‖) (Set.Ici c) 0 ≤ (t : WithTop ℝ≥0)} := by
    ext ω; rw [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq,
      isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
        (X := fun u ω' ↦ ‖Zc u ω'‖) (hZc_cont ω).norm.isRightContinuous]
    obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
      (Set.nonempty_Icc.mpr zero_le) (hZc_cont ω).norm.continuousOn
    rw [le_antisymm (csSup_le ((Set.nonempty_Icc.mpr zero_le).image _)
        fun _ ⟨_, hu, hr⟩ ↦ hr ▸ hmax hu) (norm_le_sSup_norm_Icc (hZc_cont ω) ht₀.2)]
    exact ⟨fun h ↦ ⟨t₀, ht₀, h⟩, fun ⟨_, hu, hcu⟩ ↦ hcu.trans (hmax hu)⟩
  rw [heq]
  exact (show Adapted 𝒢 (fun u ω ↦ ‖Zc u ω‖) from
    fun u ↦ (hZc_sa u).norm.measurable).isStoppingTime_hittingAfter_of_isClosed
    (fun ω ↦ (hZc_cont ω).norm) isClosed_Ici 0 t

private lemma sSup_norm_rpow_regularity {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E]
    {W : ℝ≥0 → Ω → E} (hW_sa : StronglyAdapted 𝒢 W)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) {M p : ℝ} (hp : 0 ≤ p)
    (hW_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖W t ω‖ ≤ M) (T : ℝ≥0)
    (S : ℝ≥0 → Ω → ℝ) (hS : S = fun t ω ↦ sSup ((fun u ↦ ‖W u ω‖) '' Set.Icc 0 t)) :
    (∀ t ω, 0 ≤ S t ω) ∧ (∀ ω, Monotone (fun t ↦ S t ω)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, S t ω ≤ M) ∧ (∀ t : ℝ≥0, Integrable (fun ω ↦ S t ω ^ p) P) ∧
    (∀ t : ℝ≥0, Integrable (Function.uncurry fun s ω ↦ S s ω ^ p) ((timeMeasure t).prod P)) ∧
    IntervalIntegrable (fun r : ℝ ↦ ∫ ω, S r.toNNReal ω ^ p ∂P) volume 0 (T : ℝ) := by
  subst hS
  have hS_nn (t : ℝ≥0) (ω : Ω) : 0 ≤ sSup ((fun u ↦ ‖W u ω‖) '' Set.Icc 0 t) :=
    (norm_nonneg (W 0 ω)).trans (norm_le_sSup_norm_Icc (hW_cont ω) zero_le)
  have hS_mono (ω : Ω) : Monotone (fun t ↦ sSup ((fun u ↦ ‖W u ω‖) '' Set.Icc 0 t)) :=
    fun _ _ hle ↦ csSup_le_csSup (isCompact_Icc.image (hW_cont ω).norm).bddAbove
      ((Set.nonempty_Icc.mpr zero_le).image _) (Set.image_mono (Set.Icc_subset_Icc_right hle))
  have hS_meas (t : ℝ≥0) := measurable_sSup_norm_Icc hW_sa hW_cont t
  have hS_joint := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (fun ω ↦ (continuous_sSup_norm_Icc (hW_cont ω)).rpow_const fun _ ↦ Or.inr hp)
    (fun t ↦ ((hS_meas t).pow_const p).stronglyMeasurable)
  have hS_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sSup ((fun u ↦ ‖W u ω‖) '' Set.Icc 0 t) ≤ M :=
    hW_bdd.mono fun ω hω t ↦ csSup_le ((Set.nonempty_Icc.mpr zero_le).image _)
      fun _ ⟨u, _, hr⟩ ↦ hr ▸ hω u
  have hS_int (t : ℝ≥0) : Integrable (fun ω ↦ sSup ((fun u ↦ ‖W u ω‖) '' Set.Icc 0 t) ^ p) P :=
    (integrable_const (M ^ p)).mono' (((hS_meas t).pow_const p).aestronglyMeasurable)
      (hS_bdd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hS_nn t ω) p)]
        exact Real.rpow_le_rpow (hS_nn t ω) (hω t) hp)
  have hS_prod (t : ℝ≥0) : Integrable
      (Function.uncurry fun s ω ↦ sSup ((fun u ↦ ‖W u ω‖) '' Set.Icc 0 s) ^ p)
      ((timeMeasure t).prod P) :=
    (integrable_const (M ^ p)).mono' hS_joint.aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hS_bdd).mono fun z hz ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (Real.rpow_nonneg (hS_nn z.1 z.2) p)]
        exact Real.rpow_le_rpow (hS_nn z.1 z.2) (hz z.1) hp)
  have hφ_mono : MonotoneOn (fun r : ℝ ↦ ∫ ω, sSup ((fun u ↦ ‖W u ω‖) '' Set.Icc 0 r.toNNReal) ^ p
      ∂P) (Set.Icc 0 (T : ℝ)) :=
    fun _ _ _ _ hle ↦ integral_mono (hS_int _) (hS_int _) fun ω ↦
      Real.rpow_le_rpow (hS_nn _ ω) (hS_mono ω (Real.toNNReal_le_toNNReal hle)) hp
  exact ⟨hS_nn, hS_mono, hS_bdd, hS_int, hS_prod,
    (Set.uIcc_of_le T.coe_nonneg ▸ hφ_mono).intervalIntegrable⟩

private lemma norm_sq_regularity {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E] {W : ℝ≥0 → Ω → E}
    (hW_sa : StronglyAdapted 𝒢 W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) {M : ℝ}
    (hW_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖W t ω‖ ≤ M) (T : ℝ≥0) :
    (∀ t : ℝ≥0, Integrable (fun ω ↦ ‖W t ω‖ ^ 2) P) ∧
    (∀ t : ℝ≥0, Integrable (Function.uncurry fun s ω ↦ ‖W s ω‖ ^ 2) ((timeMeasure t).prod P)) ∧
    ContinuousOn (fun r : ℝ ↦ ∫ ω, ‖W r.toNNReal ω‖ ^ 2 ∂P) (Set.Icc 0 (T : ℝ)) := by
  have hsm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ ‖W z.1 z.2‖ ^ 2) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun ω ↦ (hW_cont ω).norm.pow 2) (fun t ↦ ((hW_sa t).mono (𝒢.le t)).norm.pow 2)
  have hasm (t : ℝ≥0) : AEStronglyMeasurable (fun ω ↦ ‖W t ω‖ ^ 2) P :=
    (hsm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hdom (t : ℝ≥0) : ∀ᵐ ω ∂P, ‖‖W t ω‖ ^ 2‖ ≤ M ^ 2 := hW_bdd.mono fun ω hω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hω t) 2
  have hcont : Continuous (fun r : ℝ ↦ ∫ ω, ‖W r.toNNReal ω‖ ^ 2 ∂P) :=
    MeasureTheory.continuous_of_dominated (F := fun (r : ℝ) ω ↦ ‖W r.toNNReal ω‖ ^ 2)
      (bound := fun _ ↦ M ^ 2) (fun r ↦ hasm r.toNNReal) (fun r ↦ hdom r.toNNReal)
      (integrable_const (M ^ 2))
      (.of_forall fun ω ↦ ((hW_cont ω).norm.pow 2).comp continuous_real_toNNReal)
  refine ⟨fun t ↦ (integrable_const (M ^ 2)).mono' (hasm t) (hdom t), fun t ↦
    (integrable_const (M ^ 2)).mono' hsm.aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hW_bdd).mono fun z hz ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hz z.1) 2),
    hcont.continuousOn⟩

private lemma sSup_norm_Icc_sq_le {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0 → E} {t : ℝ≥0}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ u ∈ Set.Icc (0 : ℝ≥0) t, ‖f u‖ ^ 2 ≤ B) :
    sSup ((fun u ↦ ‖f u‖) '' Set.Icc 0 t) ^ 2 ≤ B := by
  have hnn : 0 ≤ sSup ((fun u ↦ ‖f u‖) '' Set.Icc 0 t) :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  refine (pow_le_pow_left₀ hnn (csSup_le ((Set.nonempty_Icc.mpr zero_le).image _) ?_) 2).trans_eq
    (Real.sq_sqrt hB)
  rintro _ ⟨u, hu, rfl⟩; dsimp only
  rw [← Real.sqrt_sq (norm_nonneg (f u))]; exact Real.sqrt_le_sqrt (h u hu)

private lemma locallyBrownianIntegrable_two_sum_mul {ι κ Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {dσ : ι → κ → ℝ≥0 → Ω → ℝ}
    (hZ_pred : IsStronglyPredictable ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω))
    (hdσ : ∀ i j, LocallyBrownianIntegrable ℱ P (dσ i j)) (j : κ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ 2 * ∑ i : ι, (Z s ω).ofLp i * dσ i j s ω) := by
  classical
  have hterm (i : ι) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Z s ω).ofLp i * dσ i j s ω) := by
    refine (hdσ i j).mul_continuous_predictable ?_
      (hZ_cont.mono fun _ hcZ ↦ (EuclideanSpace.proj i).continuous.comp hcZ)
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (EuclideanSpace.proj i).continuous.comp_stronglyMeasurable hZ_pred
  have hsum : ∀ s : Finset ι,
      LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, (Z t ω).ofLp i * dσ i j t ω) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha, Pi.add_apply] using (hterm a).add ih
  exact (hsum Finset.univ).const_mul 2

private lemma stopped_multiLocalItoIntegral_eq_indepMultiIto {κ Ω : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {H : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ j, LocallyBrownianIntegrable ℱ P (H j))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (ℱ.ambientNullAugmentation P) σ)
    (hHσ : ∀ j, BrownianIntegrable (ℱ.ambientNullAugmentation P) P
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then H j s ω else 0)) :
    stoppedProcess (multiLocalItoIntegral hB H) σ ≡ᵐ[P]
      indepMultiIto hB.ambientNullAugmentation
        (fun j (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then H j s ω else 0) := by
  have := hB.isProbabilityMeasure
  let hB' := hB.ambientNullAugmentation
  have hH' (j : κ) :=
    locallyBrownianIntegrable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ) (hH j)
  filter_upwards [ae_all_iff.mpr fun j ↦ (hB.coord_isFilteredPreBrownianReal j)
      |>.localItoIntegral_ambientNullAugmentation_indist (hc j) (hH j),
    ae_all_iff.mpr fun j ↦ (hB'.coord_isFilteredPreBrownianReal j)
      |>.stoppedProcess_localItoIntegral_eq_itoIntegral_indist (hc j) (hH' j) hσ (hHσ j)]
    with ω haug hstop t
  simp only [stoppedProcess, multiLocalItoIntegral_apply, indepMultiIto_apply]
  exact Finset.sum_congr rfl fun j _ ↦
    (haug j (min (t : WithTop ℝ≥0) (σ ω)).untopA).symm.trans (hstop j t)

private lemma brownianIntegrable_ite_le_of_ae_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ}
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable 𝒢 H)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝒢 σ) {C : ℝ}
    (hbd : ∀ S : ℝ≥0, ∀ᵐ z : ℝ≥0 × Ω ∂((timeMeasure S).prod P),
      (z.1 : WithTop ℝ≥0) < σ z.2 → |H z.1 z.2| ≤ C) :
    BrownianIntegrable 𝒢 P (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then H s ω else 0) := by
  have hpred := hH.ite_le hσ
  refine ⟨hpred, fun S ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  refine MemLp.of_bound ((hpred.mono 𝒢.predictable_le_prod).aestronglyMeasurable) (max C 0) ?_
  filter_upwards [hbd S, ae_ne_stoppingTime_prod hσ S] with z hz hne
  change |if (z.1 : WithTop ℝ≥0) ≤ σ z.2 then H z.1 z.2 else 0| ≤ max C 0
  by_cases hle : (z.1 : WithTop ℝ≥0) ≤ σ z.2
  · rw [ite_eq_left hle]; exact (hz (lt_of_le_of_ne hle hne)).trans (le_max_left _ _)
  · rw [ite_eq_right hle, abs_zero]; exact le_max_right _ _

private lemma multiItoQuadVar_ite_le {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {H : κ → ℝ≥0 → Ω → ℝ}
    {σ : Ω → WithTop ℝ≥0} {g : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {C : Ω → ℝ}
    (hHR : ∀ j, BrownianIntegrable 𝒢 P
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then H j s ω else 0))
    (hg_int : ∀ ω, IntegrableOn (fun s ↦ C ω * g s ω) (Set.Ioc 0 t) nnvolume)
    (hg_nn : ∀ ω s, 0 ≤ C ω * g s ω)
    (hpt : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 t, (s : WithTop ℝ≥0) < σ ω →
      ∑ j : κ, (H j s ω) ^ 2 ≤ C ω * g s ω) :
    ∀ᵐ ω ∂P, multiItoQuadVar (fun j (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then H j s ω else 0)
        t ω ≤ C ω * ∫ s in Set.Ioc 0 t, g s ω ∂nnvolume := by
  have hsq_ae : ∀ᵐ ω ∂P, ∀ j : κ,
      IntegrableOn (fun (s : ℝ≥0) ↦ (if (s : WithTop ℝ≥0) ≤ σ ω then H j s ω else 0) ^ 2)
        (Set.Ioc 0 t) nnvolume :=
    ae_all_iff.mpr fun j ↦ ((hHR j).locallyBrownianIntegrable.ae_integrableOn_sq).mono fun _ h ↦ h t
  filter_upwards [hsq_ae, hpt] with ω hsq hω
  rw [multiItoQuadVar_apply, ← integral_const_mul]; simp_rw [itoQuadVar_apply]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hsq j]
  refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun j _ ↦ hsq j)
    (hg_int ω) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_const_nnvolume_Ioc t (σ ω)] with s hs hne
  by_cases hle : (s : WithTop ℝ≥0) ≤ σ ω
  · simpa only [ite_eq_left hle] using hω s hs (lt_of_le_of_ne hle hne)
  · simpa only [ite_eq_right hle, zero_pow two_ne_zero, Finset.sum_const_zero] using hg_nn ω s

private lemma integrable_multiItoQuadVar_rpow {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {HR : κ → ℝ≥0 → Ω → ℝ}
    (hHR : ∀ j, BrownianIntegrable 𝒢 P (HR j)) {t : ℝ≥0} {r B : ℝ} (hr : 0 ≤ r)
    (hbd : ∀ᵐ ω ∂P, multiItoQuadVar HR t ω ≤ B) :
    Integrable (fun ω ↦ multiItoQuadVar HR t ω ^ r) P := by
  have hasm : AEStronglyMeasurable (fun ω ↦ multiItoQuadVar HR t ω ^ r) P :=
    ((((isStronglyPredictable_multiItoQuadVar fun j ↦ (hHR j).isStronglyPredictable).stronglyAdapted
      t).mono (𝒢.le t)).measurable.pow_const r).aestronglyMeasurable
  refine (integrable_const (B ^ r)).mono' hasm (hbd.mono fun ω hω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (multiItoQuadVar_nonneg _ _ _) _)]
  exact Real.rpow_le_rpow (multiItoQuadVar_nonneg _ _ _) hω hr

private lemma integrableOn_ito_norm_sq_drift {ι κ : Type*} [Fintype ι] [Fintype κ] {v : ℝ≥0}
    {z db : ℝ≥0 → EuclideanSpace ℝ ι} {dσ : ι → κ → ℝ≥0 → ℝ}
    (hz : Continuous z) (hdb : ∀ i, IntegrableOn (fun s ↦ (db s).ofLp i) (Set.Iic v) nnvolume)
    (hdσ : ∀ i j, IntegrableOn (fun s ↦ (dσ i j s) ^ 2) (Set.Ioc 0 v) nnvolume) :
    IntegrableOn (fun s ↦ 2 * ⟪z s, db s⟫_ℝ + ∑ i : ι, ∑ j : κ, (dσ i j s) ^ 2)
      (Set.Ioo 0 v) nnvolume := by
  have h1 : IntegrableOn (fun s ↦ 2 * ⟪z s, db s⟫_ℝ) (Set.Ioo 0 v) nnvolume := by
    have heq : (fun s ↦ 2 * ⟪z s, db s⟫_ℝ) =
        fun s ↦ ∑ i : ι, 2 * (z s).ofLp i * (db s).ofLp i := by
      ext s; rw [PiLp.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm, mul_assoc]
    rw [heq]; refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hc : Continuous (fun s ↦ 2 * (z s).ofLp i) :=
      continuous_const.mul ((EuclideanSpace.proj i).continuous.comp hz)
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := v)).exists_bound_of_continuousOn
      hc.continuousOn
    have hbi := (hdb i).mono_set (fun (_ : ℝ≥0) (hs : _ ∈ Set.Ioo 0 v) ↦ hs.2.le)
    exact (hbi.norm.const_mul C₁).mono' (hc.aestronglyMeasurable.mul hbi.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC₁ s ⟨hs.1.le, hs.2.le⟩) (abs_nonneg _))
  exact h1.add (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hdσ i j).mono_set Set.Ioo_subset_Ioc_self)

private lemma integrable_setIntegral_Ioc_of_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hF : Integrable (Function.uncurry F) ((timeMeasure t).prod P)) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, F s ω ∂nnvolume) P := by
  simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using
    hF.integral_prod_right

private lemma fubini_Ioc_eq_intervalIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → Ω → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hF : Integrable (Function.uncurry F) ((timeMeasure r.toNNReal).prod P))
    (hφ_asm : AEStronglyMeasurable (fun x : ℝ ↦ ∫ ω, F x.toNNReal ω ∂P)
      (volume.restrict (Set.Ioc 0 r))) :
    ∫ ω, (∫ s in Set.Ioc 0 r.toNNReal, F s ω ∂nnvolume) ∂P =
      ∫ x in (0 : ℝ)..r, ∫ ω, F x.toNNReal ω ∂P := by
  have h1 : ∫ ω, (∫ s in Set.Ioc 0 r.toNNReal, F s ω ∂nnvolume) ∂P =
      ∫ s in Set.Ioc 0 r.toNNReal, (∫ ω, F s ω ∂P) ∂nnvolume := by
    simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using
      (integral_prod_symm (Function.uncurry F) hF).symm.trans (integral_prod _ hF)
  rw [h1, setIntegral_Ioc_nnvolume_eq_intervalIntegral r.toNNReal
    (by simpa only [Real.coe_toNNReal _ hr] using hφ_asm), Real.coe_toNNReal _ hr]

private lemma fatou_stopped_sSup_norm_rpow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E]
    {Z Zc : ℝ≥0 → Ω → E} (hZc_sa : StronglyAdapted 𝒢 Zc)
    (hZc_cont : ∀ ω, Continuous (fun t ↦ Zc t ω)) (hZc_ind : Zc ≡ᵐ[P] Z)
    {T : ℝ≥0} {p B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ R : ℕ,
      let σR (ω : Ω) := min (T : WithTop ℝ≥0)
        (Function.hittingAfter (fun t ↦ ‖Zc t ω‖) (Set.Ici (R : ℝ)) 0)
      Integrable (fun ω ↦ sSup ((fun u ↦ ‖stoppedProcess Zc σR u ω‖) '' Set.Icc 0 T) ^ p) P ∧
      ∫ ω, sSup ((fun u ↦ ‖stoppedProcess Zc σR u ω‖) '' Set.Icc 0 T) ^ p ∂P ≤ B) :
    Integrable (fun ω ↦ sSup ((fun t ↦ ‖Z t ω‖) '' Set.Icc 0 T) ^ p) P ∧
      ∫ ω, sSup ((fun t ↦ ‖Z t ω‖) '' Set.Icc 0 T) ^ p ∂P ≤ B := by
  let S (ω : Ω) : ℝ := sSup ((fun t ↦ ‖Z t ω‖) '' Set.Icc 0 T)
  let σR (R : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
    min (T : WithTop ℝ≥0) (Function.hittingAfter (fun t ↦ ‖Zc t ω‖) (Set.Ici (R : ℝ)) 0)
  let SR (R : ℕ) (ω : Ω) : ℝ := sSup ((fun u ↦ ‖stoppedProcess Zc (σR R) u ω‖) '' Set.Icc 0 T)
  have hS_asm : AEStronglyMeasurable (fun ω ↦ S ω ^ p) P :=
    ((measurable_sSup_norm_Icc hZc_sa hZc_cont T).pow_const p).aestronglyMeasurable.congr
      (hZc_ind.mono fun ω hω ↦ by
        simp only [S]; congr 2; exact Set.image_congr fun t _ ↦ by rw [hω t])
  have hnn_sSup (g : ℝ≥0 → E) : 0 ≤ sSup ((fun t ↦ ‖g t‖) '' Set.Icc 0 T) ^ p :=
    Real.rpow_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)) p
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun R ↦ SR R ω ^ p) atTop (𝓝 (S ω ^ p)) := by
    filter_upwards [hZc_ind] with ω hω
    obtain ⟨R₀, hR₀⟩ := exists_nat_lt_hitting_norm hZc_cont T ω
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop R₀).mono fun R hR ↦ ?_)
    have hσ_eq : σR R ω = (T : WithTop ℝ≥0) := min_eq_left (hR₀ R hR).le
    dsimp only [SR, S]; congr 2
    exact Set.image_congr fun u hu ↦ by
      rw [stoppedProcess_eq_of_le (hσ_eq ▸ WithTop.coe_le_coe.mpr hu.2), hω u]
  have hlint : ∫⁻ ω, ENNReal.ofReal (S ω ^ p) ∂P ≤ ENNReal.ofReal B :=
    calc ∫⁻ ω, ENNReal.ofReal (S ω ^ p) ∂P
        = ∫⁻ ω, liminf (fun R ↦ ENNReal.ofReal (SR R ω ^ p)) atTop ∂P := lintegral_congr_ae
            (hlim.mono fun ω hω ↦ ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm)
      _ ≤ liminf (fun R ↦ ∫⁻ ω, ENNReal.ofReal (SR R ω ^ p) ∂P) atTop :=
          lintegral_liminf_le' fun R ↦ (hbd R).1.aemeasurable.ennreal_ofReal
      _ = liminf (fun R ↦ ENNReal.ofReal (∫ ω, SR R ω ^ p ∂P)) atTop := by
          congr 1; ext R; exact (ofReal_integral_eq_lintegral_ofReal (hbd R).1
            (.of_forall fun ω ↦ hnn_sSup (stoppedProcess Zc (σR R) · ω))).symm
      _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Eventually.frequently
          (.of_forall fun R ↦ ENNReal.ofReal_le_ofReal (hbd R).2))
  have hf_int : Integrable (fun ω ↦ S ω ^ p) P := ⟨hS_asm, hasFiniteIntegral_iff_eNorm.mpr <| by
    rw [lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hnn_sSup (Z · ω))]
    exact hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hf_int, (ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun ω ↦ hnn_sSup (Z · ω))]

end PrivateHelpers

/-! ### Section 2: Stopped Coincidence and One-Sided Lipschitz Pathwise Uniqueness -/

section StoppedCoincidence

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Stopped coincidence / localization under one-sided Lipschitz coefficients on `U`**: if two
multi-Brownian SDE solutions `X, Y` start at `ξ₁ =ᵐ[P] ξ₂`, stay in `U` with matching coefficients
strictly before an `ℱ`-stopping time `τ` on `[0, T]`, and `(b₂, σ₂)` is one-sided Lipschitz in `b₂`
and Frobenius-Lipschitz in `σ₂` on `U`, then `X` and `Y` agree `P`-a.s. for all `t ≤ T` with
`t ≤ τ`. -/
theorem eq_ae_of_isMultiBrownianSDESolution_of_eq_on_stopped
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {b₁ b₂ : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ₁ σ₂ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ ι} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsMultiBrownianSDESolution hB T b₁ σ₁ ξ₁ X)
    (hY : IsMultiBrownianSDESolution hB T b₂ σ₂ ξ₂ Y)
    (hξ : ξ₁ =ᵐ[P] ξ₂) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {U : Set (EuclideanSpace ℝ ι)}
    (hloc : ∀ᵐ ω ∂P, ∀ s ≤ T, (s : WithTop ℝ≥0) < τ ω →
      X s ω ∈ U ∧ Y s ω ∈ U ∧ b₁ s (X s ω) = b₂ s (X s ω) ∧ σ₁ s (X s ω) = σ₂ s (X s ω))
    (hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ s ≤ T, ∀ x ∈ U, ∀ y ∈ U,
      ⟪x - y, b₂ s x - b₂ s y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 ∧
        frobNorm (σ₂ s x - σ₂ s y) ≤ L * ‖x - y‖) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ ω → X t ω = Y t ω := by
  classical
  have := hB.isProbabilityMeasure
  obtain ⟨L, hL, hLip⟩ := hlip
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' := hB.ambientNullAugmentation
  have hτ' : IsStoppingTime 𝒢 τ :=
    fun t ↦ (Filtration.ambientNullAugmentation P).le_closure ℱ t _ (hτ t)
  let XY (t : ℝ≥0) (ω : Ω) := (X t ω, Y t ω)
  obtain ⟨XYc, hXYc_sa, hXYc_cont, hXYc_ind⟩ := exists_everywhere_continuous_aug (Z := XY)
    (hX.isStronglyPredictable.prodMk hY.isStronglyPredictable)
    ((hX.ae_continuous.and hY.ae_continuous).mono fun _ ⟨h1, h2⟩ ↦ h1.prodMk h2)
  let Z (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι := X t ω - Y t ω
  let H (j : κ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    2 * ∑ i : ι, (Z s ω).ofLp i * (σ₁ s (X s ω) i j - σ₂ s (Y s ω) i j)
  have hH_loc (j : κ) : LocallyBrownianIntegrable ℱ P (H j) :=
    locallyBrownianIntegrable_two_sum_mul (Z := Z)
      (hX.isStronglyPredictable.sub hY.isStronglyPredictable)
      ((hX.ae_continuous.and hY.ae_continuous).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
      (fun i k ↦ (hX.locallyBrownianIntegrable_diff i k).sub
        (hY.locallyBrownianIntegrable_diff i k)) j
  let ρ (R : ℕ) : Ω → WithTop ℝ≥0 :=
    fun ω ↦ Function.hittingAfter (fun t ↦ ‖XYc t ω‖) (Set.Ici (R : ℝ)) 0
  let σR (R : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (min (T : WithTop ℝ≥0) (τ ω)) (ρ R ω)
  have hzero_R (R : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedProcess Z (σR R) t ω = 0 := by
    obtain ⟨hρ_stop, hρ_lt, hρ_le⟩ := hitting_norm_ge_props hXYc_sa hXYc_cont (R : ℝ)
    have hσR_stop : IsStoppingTime 𝒢 (σR R) := ((isStoppingTime_const 𝒢 T).min hτ').min hρ_stop
    let HR (j : κ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ σR R ω then H j s ω else 0
    have hHR_bi (j : κ) : BrownianIntegrable 𝒢 P (HR j) := by
      refine brownianIntegrable_ite_le_of_ae_bdd
        (locallyBrownianIntegrable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ)
          (hH_loc j)).isStronglyPredictable hσR_stop (C := 8 * L * (R : ℝ) ^ 2) fun S ↦ ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
        (hXYc_ind.and hloc)] with z ⟨hXYz, hlocz⟩ hlt
      have hsT : z.1 ≤ T :=
        WithTop.coe_le_coe.mp ((hlt.le.trans (min_le_left _ _)).trans (min_le_left _ _))
      obtain ⟨hXU, hYU, -, hσeq⟩ := hlocz z.1 hsT
        (hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hnp : ‖XYc z.1 z.2‖ < (R : ℝ) := hρ_lt z.2 z.1 (hlt.trans_le (min_le_right _ _))
      rw [hXYz z.1] at hnp
      have hZle : ‖Z z.1 z.2‖ ≤ 2 * (R : ℝ) := (norm_sub_le _ _).trans
        (by linarith [(le_max_left ‖X z.1 z.2‖ ‖Y z.1 z.2‖).trans hnp.le,
          (le_max_right ‖X z.1 z.2‖ ‖Y z.1 z.2‖).trans hnp.le])
      have hσ_le : frobNorm (σ₁ z.1 (X z.1 z.2) - σ₂ z.1 (Y z.1 z.2)) ≤ 2 * L * (R : ℝ) := by
        rw [hσeq]; exact (hLip z.1 hsT _ hXU _ hYU).2.trans
          (by linarith [mul_le_mul_of_nonneg_left hZle hL])
      exact (abs_two_inner_col_le (Z z.1 z.2) (σ₁ z.1 (X z.1 z.2) - σ₂ z.1 (Y z.1 z.2)) j).trans
        (by nlinarith [norm_nonneg (Z z.1 z.2),
          frobNorm_nonneg (σ₁ z.1 (X z.1 z.2) - σ₂ z.1 (Y z.1 z.2))])
    let Zc (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι := (XYc t ω).1 - (XYc t ω).2
    let ZR (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι := stoppedProcess Zc (σR R) t ω
    have hZR_eq : stoppedProcess Z (σR R) ≡ᵐ[P] ZR := hXYc_ind.mono fun ω hω t ↦ by
      simp only [ZR, Zc, Z, stoppedProcess, hω, XY]
    have hZR_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖ZR t ω‖ ≤ 2 * (R : ℝ) := by
      filter_upwards [hXYc_ind, hX.zero_ae_eq hc, hY.zero_ae_eq hc, hξ] with ω hω hX0 hY0 hξ0 t
      let u := (min (t : WithTop ℝ≥0) (σR R ω)).untopA
      have hu_eq : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σR R ω) := coe_untopA_min_coe t _
      change ‖(XYc u ω).1 - (XYc u ω).2‖ ≤ 2 * (R : ℝ)
      rcases eq_or_lt_of_le (zero_le : (0 : WithTop ℝ≥0) ≤ ρ R ω) with hρ0 | hρpos
      · have hu0 : u = 0 := WithTop.coe_eq_zero.mp <| le_antisymm
          (hu_eq ▸ (min_le_right _ _).trans ((min_le_right _ _).trans hρ0.symm.le)) zero_le
        rw [hu0, hω 0]; dsimp only [XY]; rw [hX0, hY0, hξ0, sub_self, norm_zero]; positivity
      · have hle := hρ_le ω u hρpos (hu_eq ▸ (min_le_right _ _).trans (min_le_right _ _))
        exact (norm_sub_le _ _).trans (by
          linarith [(le_max_left ‖(XYc u ω).1‖ ‖(XYc u ω).2‖).trans hle,
            (le_max_right ‖(XYc u ω).1‖ ‖(XYc u ω).2‖).trans hle])
    have hZc_cont (ω : Ω) : Continuous (fun t ↦ Zc t ω) := (hXYc_cont ω).fst.sub (hXYc_cont ω).snd
    have hZR_sa : StronglyAdapted 𝒢 ZR := StronglyAdapted.stoppedProcess
      (fun s ↦ (continuous_fst.comp_stronglyMeasurable (hXYc_sa s)).sub
        (continuous_snd.comp_stronglyMeasurable (hXYc_sa s))) hZc_cont hσR_stop
    obtain ⟨hZR_t_int, hZR_prod_int, hφ_cont⟩ := norm_sq_regularity hZR_sa
      (fun ω ↦ continuous_stoppedProcess (hZc_cont ω) (σR R)) hZR_bdd T
    let φ (r : ℝ) : ℝ := ∫ ω, ‖ZR r.toNNReal ω‖ ^ 2 ∂P
    have hgron : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ),
        φ r ≤ 0 + (2 * L + L ^ 2) * ∫ s in (0 : ℝ)..r, φ s := by
      intro r hr; let t : ℝ≥0 := r.toNNReal
      have htT : t ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hpw : ∀ᵐ ω ∂P, ‖ZR t ω‖ ^ 2 ≤ indepMultiIto hB' HR t ω +
          (2 * L + L ^ 2) * ∫ s in Set.Ioc 0 t, ‖ZR s ω‖ ^ 2 ∂nnvolume := by
        filter_upwards [hX.ito_norm_sq_sub hY hc, hξ, hloc, hXYc_ind,
          ae_all_iff.mpr fun i ↦ hX.ae_integrableOn_drift i,
          ae_all_iff.mpr fun i ↦ hY.ae_integrableOn_drift i,
          ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
            ((hX.locallyBrownianIntegrable_diff i j).sub
              (hY.locallyBrownianIntegrable_diff i j)).ae_integrableOn_sq,
          (stopped_multiLocalItoIntegral_eq_indepMultiIto hB hc hH_loc hσR_stop hHR_bi).ae_eq_eval
            t] with ω hito hξ0 hlocω hXYω hb1ω hb2ω hσsq hMstop
        let u := (min (t : WithTop ℝ≥0) (σR R ω)).untopA
        have hu_eq : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σR R ω) := coe_untopA_min_coe t _
        have hut : u ≤ t := WithTop.coe_le_coe.mp (hu_eq ▸ min_le_left _ _)
        have hu_le_σ : (u : WithTop ℝ≥0) ≤ σR R ω := hu_eq ▸ min_le_right _ _
        have hito_u := hito u (hut.trans htT)
        rw [hξ0, sub_self, norm_zero, zero_pow two_ne_zero, sub_zero] at hito_u
        have hZR_u : ‖ZR t ω‖ ^ 2 = ‖X u ω - Y u ω‖ ^ 2 := by
          change ‖(XYc u ω).1 - (XYc u ω).2‖ ^ 2 = _; rw [hXYω u]
        rw [hZR_u, hito_u, ← show stoppedProcess (multiLocalItoIntegral hB H) (σR R) t ω =
          multiLocalItoIntegral hB H u ω from rfl, hMstop]
        gcongr; rw [nnvolume_restrict_Iic_eq_Ioo, ← integral_const_mul]
        have hint_lhs := integrableOn_ito_norm_sq_drift (z := fun s ↦ Z s ω)
          (db := fun s ↦ b₁ s (X s ω) - b₂ s (Y s ω))
          (dσ := fun i j s ↦ σ₁ s (X s ω) i j - σ₂ s (Y s ω) i j)
          ((hZc_cont ω).congr fun s ↦ by dsimp only [Zc, Z]; rw [hXYω s])
          (fun i ↦ ((hb1ω i).sub (hb2ω i)).mono_set (Set.Iic_subset_Iic.mpr (hut.trans htT)))
          (fun i j ↦ hσsq i j u)
        have hZR_int_t : IntegrableOn (fun s ↦ (2 * L + L ^ 2) * ‖ZR s ω‖ ^ 2)
            (Set.Ioc 0 t) nnvolume :=
          (((continuous_stoppedProcess (hZc_cont ω) (σR R)).norm.pow 2).const_mul _).continuousOn
            |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hsub : Set.Ioo 0 u ⊆ Set.Ioc 0 t :=
          Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hut)
        refine (setIntegral_mono_on hint_lhs (hZR_int_t.mono_set hsub) measurableSet_Ioo
          fun s hs ↦ ?_).trans (setIntegral_mono_set hZR_int_t (.of_forall fun _ ↦ by positivity)
            hsub.eventuallySubset)
        have hs_lt_σ : (s : WithTop ℝ≥0) < σR R ω := (WithTop.coe_lt_coe.mpr hs.2).trans_le hu_le_σ
        have hsT : s ≤ T := (hs.2.le.trans hut).trans htT
        obtain ⟨hXU, hYU, hbeq, hσeq⟩ := hlocω s hsT
          (hs_lt_σ.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        have hZRs : ZR s ω = Z s ω := by
          dsimp only [ZR]; rw [stoppedProcess_eq_of_le hs_lt_σ.le]; dsimp only [Zc, Z]; rw [hXYω s]
        rw [hZRs, hbeq, hσeq]
        have h2 := sum_sq_sub_le_of_frobNorm_le (hLip s hsT _ hXU _ hYU).2
        rw [mul_pow] at h2; nlinarith [(hLip s hsT _ hXU _ hYU).1]
      have hI_int := integrable_setIntegral_Ioc_of_prod (hZR_prod_int t)
      have hle_int := integral_mono_ae (hZR_t_int t)
        (show Integrable (fun ω ↦ indepMultiIto hB' HR t ω +
            (2 * L + L ^ 2) * ∫ s in Set.Ioc 0 t, ‖ZR s ω‖ ^ 2 ∂nnvolume) P from
          ((hB'.martingale_indepMultiIto hc hHR_bi).integrable t).add (hI_int.const_mul _)) hpw
      rw [integral_add ((hB'.martingale_indepMultiIto hc hHR_bi).integrable t) (hI_int.const_mul _),
        hB'.integral_indepMultiIto_eq_zero hc hHR_bi t, zero_add, integral_const_mul] at hle_int
      have hfub := fubini_Ioc_eq_intervalIntegral hr.1 (hZR_prod_int t)
        (hφ_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hr.2)))
      simpa only [φ, t, hfub, zero_add] using hle_int
    have hφ_zero (t : ℝ≥0) (ht : t ≤ T) : (fun ω ↦ ‖ZR t ω‖) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      have hle := PaperLib.ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall
        hφ_cont (by positivity) hgron (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
      rw [zero_mul] at hle
      exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hZR_t_int t)).mp
        (le_antisymm (by simpa [φ] using hle) (integral_nonneg fun _ ↦ sq_nonneg _))).mono
        fun ω hω ↦ by simpa using hω
    have hall := ae_forall_Iic_of_rat_and_T
      (.of_forall fun ω ↦ (continuous_stoppedProcess (hZc_cont ω) (σR R)).norm.continuousOn)
      (.of_forall fun _ ↦ continuousOn_const) (hφ_zero T le_rfl) (hφ_zero 0 zero_le)
      fun q hq ↦ hφ_zero ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)
    filter_upwards [hall, hZR_eq] with ω hω hzeq t ht
    rw [hzeq t]; exact norm_eq_zero.mp (hω t ht)
  filter_upwards [ae_all_iff.mpr hzero_R, hXYc_ind] with ω hzero _ t ht htτ
  obtain ⟨R₀, hR₀⟩ := exists_nat_lt_hitting_norm hXYc_cont T ω
  have hle_σ : (t : WithTop ℝ≥0) ≤ σR R₀ ω :=
    le_min (le_min (WithTop.coe_le_coe.mpr ht) htτ)
      ((WithTop.coe_le_coe.mpr ht).trans_lt (hR₀ R₀ le_rfl)).le
  have h0 := hzero R₀ t ht
  rw [stoppedProcess_eq_of_le hle_σ] at h0; exact sub_eq_zero.mp h0

/-- **Global / domain pathwise uniqueness under one-sided Lipschitz coefficients**: if two
multi-Brownian SDE solutions `X, Y` with the same coefficients `(b, σ)` and initial datum `ξ`
remain in `U` on `[0, T]` and `(b, σ)` is one-sided Lipschitz in `b` and Frobenius-Lipschitz in `σ`
on `U`, then `X` and `Y` are `P`-indistinguishable on `[0, T]`. -/
theorem eq_ae_of_isMultiBrownianSDESolution_of_oneSidedLipschitz
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
    {ξ : Ω → EuclideanSpace ℝ ι} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsMultiBrownianSDESolution hB T b σ ξ X)
    (hY : IsMultiBrownianSDESolution hB T b σ ξ Y)
    {U : Set (EuclideanSpace ℝ ι)}
    (hmem : ∀ᵐ ω ∂P, ∀ s ≤ T, X s ω ∈ U ∧ Y s ω ∈ U)
    (hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ s ≤ T, ∀ x ∈ U, ∀ y ∈ U,
      ⟪x - y, b s x - b s y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 ∧
        frobNorm (σ s x - σ s y) ≤ L * ‖x - y‖) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = Y t ω := by
  have hτ : IsStoppingTime ℱ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := fun t ↦ by simp
  have hres := eq_ae_of_isMultiBrownianSDESolution_of_eq_on_stopped hB hc hX hY
    EventuallyEq.rfl hτ (hmem.mono fun _ hω s hs _ ↦ ⟨(hω s hs).1, (hω s hs).2, rfl, rfl⟩) hlip
  exact hres.mono fun _ hω t ht ↦ hω t ht le_top

end StoppedCoincidence

/-! ### Section 3: Uniform $L^p$ Running-Supremum Moment Bound under One-Sided Linear Growth -/

section OneSidedGrowthMoments

/-- **Uniform $L^p$ (`p > 0`) running-supremum moment bound under one-sided linear growth**: there
exists a constant `C ≥ 0` depending only on `T, p, K₁, K₂, Mσ, Mξ` such that every multi-Brownian
SDE solution `X` satisfying `⟪x, b(s, x)⟫ ≤ K₁ + K₂ ‖x‖^2`, `frobNorm (σ(s, x)) ≤ Mσ`, and
`‖ξ‖ ≤ Mξ` a.s. has `sup_{t ∈ [0, T]} ‖X_t‖ ^ p ∈ L¹(P)` with expectation at most `C`. -/
theorem exists_const_integral_sSup_norm_rpow_le_of_oneSidedGrowth
    (T : ℝ≥0) {p K₁ K₂ Mσ Mξ : ℝ} (hp : 0 < p)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hMσ : 0 ≤ Mσ) (hMξ : 0 ≤ Mξ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
        (hB : IsFilteredIndepPreBrownian ℱ B P)
        (_hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
        {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
        {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
        {ξ : Ω → EuclideanSpace ℝ ι} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι},
        IsMultiBrownianSDESolution hB T b σ ξ X →
        (∀ s ≤ T, ∀ x, ⟪x, b s x⟫_ℝ ≤ K₁ + K₂ * ‖x‖ ^ 2) →
        (∀ s ≤ T, ∀ x, frobNorm (σ s x) ≤ Mσ) →
        (∀ᵐ ω ∂P, ‖ξ ω‖ ≤ Mξ) →
        Integrable (fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T) ^ p) P ∧
          ∫ ω, sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T) ^ p ∂P ≤ C := by
  let p' : ℝ := max p 2; let q : ℝ := p' / 2
  have hp'2 : 2 ≤ p' := le_max_right p 2
  have hpp' : p ≤ p' := le_max_left p 2
  have hp'_pos : 0 < p' := by linarith
  have hq : 1 ≤ q := by dsimp only [q]; linarith
  have hq_pos : 0 < q := by linarith
  let A₀ : ℝ := Mξ ^ 2 + (2 * K₁ + Mσ ^ 2) * (T : ℝ)
  have hA₀ : 0 ≤ A₀ := add_nonneg (pow_nonneg hMξ 2)
    (mul_nonneg (add_nonneg (by positivity) (pow_nonneg hMσ 2)) T.coe_nonneg)
  let C_bdg : ℝ := bdgConst q * (4 * Mσ ^ 2) ^ (q / 2)
  have hC_bdg : 0 ≤ C_bdg := mul_nonneg (bdgConst_nonneg q) (by positivity)
  let A_c : ℝ := 3 ^ q * A₀ ^ q + 3 ^ q * C_bdg
  let B_c : ℝ := 3 ^ q * ((2 * K₂) ^ q + C_bdg) * (T : ℝ) ^ (q - 1)
  have h3q : 0 ≤ (3 : ℝ) ^ q := by positivity
  have hA_c : 0 ≤ A_c := by positivity
  have hB_c : 0 ≤ B_c := by positivity
  let C' : ℝ := A_c * Real.exp (B_c * (T : ℝ))
  refine ⟨1 + C', by positivity, ?_⟩
  intro ι κ Ω _ _ mΩ ℱ B P hB hc b σ ξ X hX hb_grow hσ_bdd hξ_bdd
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P; let hB' := hB.ambientNullAugmentation
  obtain ⟨Xc, hXc_sa, hXc_cont, hXc_ind⟩ :=
    exists_everywhere_continuous_aug hX.isStronglyPredictable hX.ae_continuous
  let H (j : κ) (s : ℝ≥0) (ω : Ω) : ℝ := 2 * ∑ i : ι, (X s ω).ofLp i * σ s (X s ω) i j
  have hH_loc (j : κ) : LocallyBrownianIntegrable ℱ P (H j) :=
    locallyBrownianIntegrable_two_sum_mul hX.isStronglyPredictable hX.ae_continuous
      (fun i k ↦ hX.locallyBrownianIntegrable_diff i k) j
  have hbd' : Integrable (fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T) ^ p') P ∧
      ∫ ω, sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T) ^ p' ∂P ≤ C' := by
    refine fatou_stopped_sSup_norm_rpow hXc_sa hXc_cont hXc_ind (by positivity) fun R ↦ ?_
    let ρ : Ω → WithTop ℝ≥0 :=
      fun ω ↦ Function.hittingAfter (fun t ↦ ‖Xc t ω‖) (Set.Ici (R : ℝ)) 0
    let σR (ω : Ω) : WithTop ℝ≥0 := min (T : WithTop ℝ≥0) (ρ ω)
    let XR (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι := stoppedProcess Xc σR t ω
    let SR (t : ℝ≥0) (ω : Ω) : ℝ := sSup ((fun u ↦ ‖XR u ω‖) '' Set.Icc 0 t)
    obtain ⟨hρ_stop, hρ_lt, hρ_le⟩ := hitting_norm_ge_props hXc_sa hXc_cont (R : ℝ)
    have hσR_stop : IsStoppingTime 𝒢 σR := (isStoppingTime_const 𝒢 T).min hρ_stop
    let HR (j : κ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ σR ω then H j s ω else 0
    have hHR_bi (j : κ) : BrownianIntegrable 𝒢 P (HR j) := by
      refine brownianIntegrable_ite_le_of_ae_bdd
        (locallyBrownianIntegrable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ)
          (hH_loc j)).isStronglyPredictable hσR_stop (C := 2 * (R : ℝ) * Mσ) fun S ↦ ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hXc_ind]
        with z hz hlt
      have hsT : z.1 ≤ T := WithTop.coe_le_coe.mp (hlt.le.trans (min_le_left _ _))
      have hXlt : ‖X z.1 z.2‖ < (R : ℝ) := by
        rw [← hz z.1]; exact hρ_lt z.2 z.1 (hlt.trans_le (min_le_right _ _))
      exact (abs_two_inner_col_le (X z.1 z.2) (σ z.1 (X z.1 z.2)) j).trans
        (by nlinarith [hσ_bdd z.1 hsT (X z.1 z.2), norm_nonneg (X z.1 z.2),
          frobNorm_nonneg (σ z.1 (X z.1 z.2))])
    have hXR_sa : StronglyAdapted 𝒢 XR := hXc_sa.stoppedProcess hXc_cont hσR_stop
    have hXR_cont (ω : Ω) : Continuous (fun t ↦ XR t ω) := continuous_stoppedProcess (hXc_cont ω) σR
    have hXR_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖XR t ω‖ ≤ max (R : ℝ) Mξ :=
      stoppedProcess_norm_le_of_hitting hρ_le (by
        filter_upwards [hXc_ind, hX.zero_ae_eq hc, hξ_bdd] with ω hω hX0 hξ0; rwa [hω 0, hX0])
    obtain ⟨hSR_nn, _, hSR_bdd, hSR_int, hSR_prod_int, hφ_int⟩ :=
      sSup_norm_rpow_regularity hXR_sa hXR_cont hp'_pos.le hXR_bdd T SR rfl
    let φ (r : ℝ) : ℝ := ∫ ω, SR r.toNNReal ω ^ p' ∂P
    have hgron : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), φ r ≤ A_c + B_c * ∫ s in (0 : ℝ)..r, φ s := by
      intro r hr; let t : ℝ≥0 := r.toNNReal
      have htT : t ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
      let Msup (ω : Ω) : ℝ := sSup ((fun u ↦ |indepMultiIto hB' HR u ω|) '' Set.Icc 0 t)
      have hMsup_nn (ω : Ω) : 0 ≤ Msup ω :=
        Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
      have hQ_le : ∀ᵐ ω ∂P, multiItoQuadVar HR t ω ≤
          4 * Mσ ^ 2 * ∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume :=
        multiItoQuadVar_ite_le hHR_bi (fun ω ↦ integrableOn_const_mul_sSup_sq (hXR_cont ω) _ t)
          (fun _ _ ↦ by positivity) (hXc_ind.mono fun ω hXω s hs hlt ↦ by
            have hXeq : XR s ω = X s ω := by
              dsimp only [XR]; rw [stoppedProcess_eq_of_le hlt.le, hXω s]
            have h2 := pow_le_pow_left₀ (norm_nonneg _)
              (hXeq ▸ norm_le_sSup_norm_Icc (hXR_cont ω) le_rfl) 2
            have h3 := pow_le_pow_left₀ (frobNorm_nonneg _) (hσ_bdd s (hs.2.trans htT) (X s ω)) 2
            exact (sum_inner_col_sq_le (X s ω) (σ s (X s ω))).trans
              (by nlinarith [sq_nonneg Mσ, sq_nonneg (SR s ω)]))
      have hQ_int : Integrable (fun ω ↦ multiItoQuadVar HR t ω ^ (q / 2)) P :=
        integrable_multiItoQuadVar_rpow hHR_bi (B := 4 * Mσ ^ 2 * (max (R : ℝ) Mξ) ^ 2 * (T : ℝ))
          (by positivity) (by
            filter_upwards [hQ_le, hSR_bdd] with ω hQω hSω
            have hle1 := setIntegral_Ioc_sq_le_mul htT (continuous_sSup_norm_Icc (hXR_cont ω))
              (fun s ↦ hSR_nn s ω) hSω
            nlinarith [sq_nonneg Mσ])
      have hpw_S : ∀ᵐ ω ∂P, SR t ω ^ p' ≤ 3 ^ q * A₀ ^ q + 3 ^ q * Msup ω ^ q +
          3 ^ q * (2 * K₂) ^ q * (T : ℝ) ^ (q - 1) * ∫ s in Set.Ioc 0 t, SR s ω ^ p' ∂nnvolume := by
        filter_upwards [hX.ito_norm_sq hc, hξ_bdd, hXc_ind,
          ae_all_iff.mpr fun i ↦ hX.ae_integrableOn_drift i,
          ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
            (hX.locallyBrownianIntegrable_diff i j).ae_integrableOn_sq,
          stopped_multiLocalItoIntegral_eq_indepMultiIto hB hc hH_loc hσR_stop hHR_bi,
          hB'.ae_continuous_indepMultiIto hc hHR_bi] with ω hito hξ0 hXω hbω hσsq hMstop hcM
        have hI_nn : 0 ≤ ∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume :=
          setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
        have hS2_le : SR t ω ^ 2 ≤ A₀ + Msup ω +
            2 * K₂ * ∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume := by
          refine sSup_norm_Icc_sq_le (by have := hMsup_nn ω; positivity) fun u hu ↦ ?_
          let v := (min (u : WithTop ℝ≥0) (σR ω)).untopA
          have hv_eq : (v : WithTop ℝ≥0) = min (u : WithTop ℝ≥0) (σR ω) := coe_untopA_min_coe u _
          have hvu : v ≤ u := WithTop.coe_le_coe.mp (hv_eq ▸ min_le_left _ _)
          have hv_le_σ : (v : WithTop ℝ≥0) ≤ σR ω := hv_eq ▸ min_le_right _ _
          have hvT : v ≤ T := (hvu.trans hu.2).trans htT
          have hito_v := hito v hvT
          have hXRu : ‖XR u ω‖ ^ 2 = ‖X v ω‖ ^ 2 := by change ‖Xc v ω‖ ^ 2 = _; rw [hXω v]
          have hM_le : indepMultiIto hB' HR u ω ≤ Msup ω := (le_abs_self _).trans
            (le_csSup (isCompact_Icc.image hcM.abs).bddAbove ⟨u, hu, rfl⟩)
          have hM_eq : multiLocalItoIntegral hB H v ω = indepMultiIto hB' HR u ω := by
            simpa only [stoppedProcess, v] using hMstop u
          have hint_le : ∫ s in Set.Iic v, (2 * ⟪X s ω, b s (X s ω)⟫_ℝ +
                ∑ i : ι, ∑ j : κ, (σ s (X s ω) i j) ^ 2) ∂nnvolume ≤
              (2 * K₁ + Mσ ^ 2) * (T : ℝ) + 2 * K₂ * ∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume := by
            rw [nnvolume_restrict_Iic_eq_Ioo]
            have hlhs := integrableOn_ito_norm_sq_drift (z := fun s ↦ X s ω)
              (db := fun s ↦ b s (X s ω)) (dσ := fun i j s ↦ σ s (X s ω) i j)
              (by simpa only [fun s ↦ hXω s] using hXc_cont ω)
              (fun i ↦ (hbω i).mono_set (Set.Iic_subset_Iic.mpr hvT)) (fun i j ↦ hσsq i j v)
            have hS2_int := integrableOn_const_mul_sSup_sq (hXR_cont ω) (2 * K₂) t
            have hC_int : IntegrableOn (fun _ : ℝ≥0 ↦ 2 * K₁ + Mσ ^ 2) (Set.Ioc 0 t) nnvolume :=
              integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
            have hrhs_t : IntegrableOn (fun s ↦ (2 * K₁ + Mσ ^ 2) + 2 * K₂ * SR s ω ^ 2)
                (Set.Ioc 0 t) nnvolume := hC_int.add hS2_int
            have hsub : Set.Ioo 0 v ⊆ Set.Ioc 0 t :=
              Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right (hvu.trans hu.2))
            have h1 := (setIntegral_mono_on hlhs (hrhs_t.mono_set hsub) measurableSet_Ioo
              fun s hs ↦ by
                have hXeq : XR s ω = X s ω := by
                  dsimp only [XR]
                  rw [stoppedProcess_eq_of_le
                    ((WithTop.coe_lt_coe.mpr hs.2).trans_le hv_le_σ).le, hXω s]
                have hnorm_le := pow_le_pow_left₀ (norm_nonneg _)
                  (hXeq ▸ norm_le_sSup_norm_Icc (hXR_cont ω) le_rfl) 2
                have hσ_le : ∑ i : ι, ∑ j : κ, (σ s (X s ω) i j) ^ 2 ≤ Mσ ^ 2 := by
                  rw [← frobNorm_sq]; exact pow_le_pow_left₀ (frobNorm_nonneg _)
                    (hσ_bdd s (hs.2.le.trans hvT) _) 2
                nlinarith [hb_grow s (hs.2.le.trans hvT) (X s ω)]).trans
              (setIntegral_mono_set hrhs_t (.of_forall fun _ ↦ by positivity) hsub.eventuallySubset)
            rw [integral_add hC_int hS2_int, setIntegral_const_Ioc_nnvolume,
              integral_const_mul] at h1
            linarith [mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT)
              (by positivity : (0 : ℝ) ≤ 2 * K₁ + Mσ ^ 2)]
          rw [hXRu]; linarith [pow_le_pow_left₀ (norm_nonneg _) hξ0 2]
        have hstep := rpow_le_three_add (hSR_nn t ω) hA₀ (hMsup_nn ω) (by positivity) hp'_pos.le
          hS2_le
        rw [Real.mul_rpow (by positivity) hI_nn] at hstep
        have hhold := rpow_setIntegral_Ioc_sq_le hp'2 htT (fun s ↦ hSR_nn s ω)
          (continuous_sSup_norm_Icc (hXR_cont ω))
        linarith [mul_le_mul_of_nonneg_left hhold
          (mul_nonneg h3q (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * K₂) q))]
      have hI_int := integrable_setIntegral_Ioc_of_prod (hSR_prod_int t)
      have hM_int := hB'.integrable_sSup_abs_rpow_indepMultiIto hc hHR_bi t hq_pos hQ_int
      have hQ_bd_int : ∫ ω, multiItoQuadVar HR t ω ^ (q / 2) ∂P ≤
          (4 * Mσ ^ 2) ^ (q / 2) *
            (1 + (T : ℝ) ^ (q - 1) * ∫ ω, (∫ s in Set.Ioc 0 t, SR s ω ^ p' ∂nnvolume) ∂P) := by
        have hle1 := integral_mono_ae hQ_int
          (show Integrable (fun ω ↦ (4 * Mσ ^ 2) ^ (q / 2) *
              (1 + (T : ℝ) ^ (q - 1) * ∫ s in Set.Ioc 0 t, SR s ω ^ p' ∂nnvolume)) P from
            ((integrable_const 1).add (hI_int.const_mul _)).const_mul _)
          (hQ_le.mono fun ω hQω ↦ by
            have hI_nn : 0 ≤ ∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume :=
              setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
            have h1 : multiItoQuadVar HR t ω ^ (q / 2) ≤
                (4 * Mσ ^ 2) ^ (q / 2) * (∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume) ^ (q / 2) := by
              rw [← Real.mul_rpow (by positivity) hI_nn]
              exact Real.rpow_le_rpow (multiItoQuadVar_nonneg _ _ _) hQω (by positivity)
            have h2 := rpow_le_one_add_rpow hI_nn (by positivity : 0 ≤ q / 2)
              (by linarith : q / 2 ≤ q)
            have h3 := rpow_setIntegral_Ioc_sq_le hp'2 htT (fun s ↦ hSR_nn s ω)
              (continuous_sSup_norm_Icc (hXR_cont ω))
            exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith))
              (Real.rpow_nonneg (by positivity) _)))
        rwa [integral_const_mul, integral_add (integrable_const 1) (hI_int.const_mul _),
          integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul] at hle1
      have hM_mul := mul_le_mul_of_nonneg_left
        ((hB'.integral_sSup_abs_rpow_indepMultiIto_le_bdg hc hHR_bi t hq_pos hQ_int).trans
          (by simpa only [C_bdg, mul_assoc] using
            mul_le_mul_of_nonneg_left hQ_bd_int (bdgConst_nonneg q))) h3q
      have h12 : Integrable (fun ω ↦ 3 ^ q * A₀ ^ q + 3 ^ q * Msup ω ^ q) P :=
        (integrable_const _).add (hM_int.const_mul _)
      have hle_int := integral_mono_ae (hSR_int t)
        (show Integrable (fun ω ↦ 3 ^ q * A₀ ^ q + 3 ^ q * Msup ω ^ q +
            3 ^ q * (2 * K₂) ^ q * (T : ℝ) ^ (q - 1) *
              ∫ s in Set.Ioc 0 t, SR s ω ^ p' ∂nnvolume) P from h12.add (hI_int.const_mul _)) hpw_S
      rw [integral_add h12 (hI_int.const_mul _),
        integral_add (integrable_const _) (hM_int.const_mul _), integral_const, probReal_univ,
        smul_eq_mul, one_mul, integral_const_mul, integral_const_mul] at hle_int
      have hfub := fubini_Ioc_eq_intervalIntegral hr.1 (hSR_prod_int t)
        (hφ_int.aestronglyMeasurable.mono_set (Set.Ioc_subset_Ioc_right hr.2))
      change ∫ ω, SR t ω ^ p' ∂P ≤ A_c + B_c * ∫ s in (0 : ℝ)..r, φ s
      rw [show ∫ ω, (∫ s in Set.Ioc 0 t, SR s ω ^ p' ∂nnvolume) ∂P = ∫ s in (0 : ℝ)..r, φ s
        from hfub] at hle_int hM_mul
      dsimp only [A_c, B_c]; linarith
    refine ⟨hSR_int T, ?_⟩
    simpa only [φ, Real.toNNReal_coe] using
      PaperLib.ProbabilityTheory.le_mul_exp_of_integrable_integral_gronwall
        hφ_int hB_c hgron (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
  obtain ⟨hInt', hLe'⟩ := hbd'
  let S (ω : Ω) : ℝ := sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T)
  have hS_nn (ω : Ω) : 0 ≤ S ω := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  have hS_asm : AEStronglyMeasurable S P :=
    ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p')).comp_aestronglyMeasurable
      hInt'.aestronglyMeasurable).congr (.of_forall fun ω ↦ by
        dsimp only [Function.comp_apply]
        rw [← Real.rpow_mul (hS_nn ω), mul_one_div_cancel hp'_pos.ne', Real.rpow_one])
  have hdom : Integrable (fun ω ↦ (1 : ℝ) + S ω ^ p') P := (integrable_const 1).add hInt'
  have hIntp : Integrable (fun ω ↦ S ω ^ p) P :=
    hdom.mono' ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hS_asm)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hS_nn ω) p)]
        exact rpow_le_one_add_rpow (hS_nn ω) hp.le hpp')
  have hle := integral_mono hIntp hdom fun ω ↦ rpow_le_one_add_rpow (hS_nn ω) hp.le hpp'
  rw [integral_add (integrable_const 1) hInt', integral_const, probReal_univ, smul_eq_mul,
    mul_one] at hle
  exact ⟨hIntp, by linarith⟩

end OneSidedGrowthMoments

/-! ### Section 4: One-Sided-Lipschitz $L^p$ (`p ≥ 2`) Drift-Perturbation Bound -/

section OneSidedLipschitzPerturbation

/-- **One-sided-Lipschitz $L^p$ (`p ≥ 2`) drift-perturbation bound**: there exists a constant
`C ≥ 0` depending only on `T, p, L` such that for any two multi-Brownian SDE solutions `X` of
`(b₁, σ, ξ)` and `Y` of `(b₂, σ, ξ)` where `(b₂, σ)` is one-sided Lipschitz in `b₂` and
Frobenius-Lipschitz in `σ` with constant `L ≥ 0`, `sup_{t ∈ [0, T]} ‖X_t - Y_t‖ ^ p` is
`P`-integrable and bounded by `C * E[∫_0^T ‖b₁(s, X_s) - b₂(s, X_s)‖ ^ p ds]`. -/
theorem integral_sSup_norm_sub_rpow_le_of_oneSidedLipschitz
    (T : ℝ≥0) {p L : ℝ} (hp : 2 ≤ p) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
        (hB : IsFilteredIndepPreBrownian ℱ B P)
        (_hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
        {b₁ b₂ : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
        {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
        {ξ : Ω → EuclideanSpace ℝ ι} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι},
        IsMultiBrownianSDESolution hB T b₁ σ ξ X →
        IsMultiBrownianSDESolution hB T b₂ σ ξ Y →
        (∀ s ≤ T, ∀ x y, ⟪x - y, b₂ s x - b₂ s y⟫_ℝ ≤ L * ‖x - y‖ ^ 2) →
        (∀ s ≤ T, ∀ x y, frobNorm (σ s x - σ s y) ≤ L * ‖x - y‖) →
        (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ ‖b₁ s (X s ω) - b₂ s (X s ω)‖ ^ p)
          (Set.Ioc 0 T) nnvolume) →
        Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T,
          ‖b₁ s (X s ω) - b₂ s (X s ω)‖ ^ p ∂nnvolume) P →
        Integrable (fun ω ↦ sSup ((fun t ↦ ‖X t ω - Y t ω‖) '' Set.Icc 0 T) ^ p) P ∧
          ∫ ω, sSup ((fun t ↦ ‖X t ω - Y t ω‖) '' Set.Icc 0 T) ^ p ∂P ≤
            C * ∫ ω, (∫ s in Set.Ioc 0 T,
              ‖b₁ s (X s ω) - b₂ s (X s ω)‖ ^ p ∂nnvolume) ∂P := by
  let q : ℝ := p / 2
  have hq : 1 ≤ q := by dsimp only [q]; linarith
  have hq_pos : 0 < q := by linarith
  have h3q_pos : 0 < (3 : ℝ) ^ q := by positivity
  let δ : ℝ := 1 / (2 * 3 ^ q * (bdgConst q + 1))
  have hδ_pos : 0 < δ := by have := bdgConst_nonneg q; positivity
  let A_c : ℝ := 2 * 3 ^ q * (T : ℝ) ^ (q - 1)
  let B_c : ℝ := 2 * 3 ^ q * ((L + 1) ^ (2 * q) +
      bdgConst q * (1 / (4 * δ)) * (4 * L ^ 2) ^ q) * (T : ℝ) ^ (q - 1)
  have hA_c : 0 ≤ A_c := by positivity
  have hB_c : 0 ≤ B_c := by have := bdgConst_nonneg q; positivity
  refine ⟨A_c * Real.exp (B_c * (T : ℝ)), by positivity, ?_⟩
  intro ι κ Ω _ _ mΩ ℱ B P hB hc b₁ b₂ σ ξ X Y hX hY hb₂_lip hσ_lip hD_ae hD_int
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P; let hB' := hB.ambientNullAugmentation
  let Z (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι := X t ω - Y t ω
  have hZ_pred : IsStronglyPredictable ℱ Z := hX.isStronglyPredictable.sub hY.isStronglyPredictable
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) :=
    (hX.ae_continuous.and hY.ae_continuous).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2
  obtain ⟨Zc, hZc_sa, hZc_cont, hZc_ind⟩ := exists_everywhere_continuous_aug hZ_pred hZ_cont
  let H (j : κ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    2 * ∑ i : ι, (Z s ω).ofLp i * (σ s (X s ω) i j - σ s (Y s ω) i j)
  have hH_loc (j : κ) : LocallyBrownianIntegrable ℱ P (H j) :=
    locallyBrownianIntegrable_two_sum_mul hZ_pred hZ_cont
      (fun i k ↦ (hX.locallyBrownianIntegrable_diff i k).sub
        (hY.locallyBrownianIntegrable_diff i k)) j
  let D (s : ℝ≥0) (ω : Ω) : ℝ := ‖b₁ s (X s ω) - b₂ s (X s ω)‖
  let ID : ℝ := ∫ ω, (∫ s in Set.Ioc 0 T, D s ω ^ p ∂nnvolume) ∂P
  have hID_nn : 0 ≤ ID := integral_nonneg fun ω ↦
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  refine fatou_stopped_sSup_norm_rpow hZc_sa hZc_cont hZc_ind (by positivity) fun R ↦ ?_
  let ρ : Ω → WithTop ℝ≥0 :=
    fun ω ↦ Function.hittingAfter (fun t ↦ ‖Zc t ω‖) (Set.Ici (R : ℝ)) 0
  let σR (ω : Ω) : WithTop ℝ≥0 := min (T : WithTop ℝ≥0) (ρ ω)
  let ZR (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι := stoppedProcess Zc σR t ω
  let SR (t : ℝ≥0) (ω : Ω) : ℝ := sSup ((fun u ↦ ‖ZR u ω‖) '' Set.Icc 0 t)
  obtain ⟨hρ_stop, hρ_lt, hρ_le⟩ := hitting_norm_ge_props hZc_sa hZc_cont (R : ℝ)
  have hσR_stop : IsStoppingTime 𝒢 σR := (isStoppingTime_const 𝒢 T).min hρ_stop
  let HR (j : κ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ σR ω then H j s ω else 0
  have hHR_bi (j : κ) : BrownianIntegrable 𝒢 P (HR j) := by
    refine brownianIntegrable_ite_le_of_ae_bdd
      (locallyBrownianIntegrable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ)
        (hH_loc j)).isStronglyPredictable hσR_stop (C := 2 * L * (R : ℝ) ^ 2) fun S ↦ ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hZc_ind] with z hz hlt
    have hsT : z.1 ≤ T := WithTop.coe_le_coe.mp (hlt.le.trans (min_le_left _ _))
    have hZlt : ‖Z z.1 z.2‖ < (R : ℝ) := by
      rw [← hz z.1]; exact hρ_lt z.2 z.1 (hlt.trans_le (min_le_right _ _))
    have hσle : frobNorm (σ z.1 (X z.1 z.2) - σ z.1 (Y z.1 z.2)) ≤ L * (R : ℝ) :=
      (hσ_lip z.1 hsT _ _).trans (mul_le_mul_of_nonneg_left hZlt.le hL)
    exact (abs_two_inner_col_le (Z z.1 z.2) (σ z.1 (X z.1 z.2) - σ z.1 (Y z.1 z.2)) j).trans
      (by nlinarith [norm_nonneg (Z z.1 z.2),
        frobNorm_nonneg (σ z.1 (X z.1 z.2) - σ z.1 (Y z.1 z.2))])
  have hZR_sa : StronglyAdapted 𝒢 ZR := hZc_sa.stoppedProcess hZc_cont hσR_stop
  have hZR_cont (ω : Ω) : Continuous (fun t ↦ ZR t ω) := continuous_stoppedProcess (hZc_cont ω) σR
  have hZR_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖ZR t ω‖ ≤ (R : ℝ) :=
    (stoppedProcess_norm_le_of_hitting (T := T) (M₀ := 0) hρ_le (by
      filter_upwards [hZc_ind, hX.zero_ae_eq hc, hY.zero_ae_eq hc] with ω hω hX0 hY0
      rw [hω 0]; dsimp only [Z]; rw [hX0, hY0, sub_self, norm_zero])).mono fun _ hω t ↦
      (hω t).trans (max_le le_rfl (Nat.cast_nonneg R))
  obtain ⟨hSR_nn, hSR_mono, hSR_bdd, hSR_int, hSR_prod_int, hφ_int⟩ :=
    sSup_norm_rpow_regularity hZR_sa hZR_cont (by linarith : (0 : ℝ) ≤ p) hZR_bdd T SR rfl
  let φ (r : ℝ) : ℝ := ∫ ω, SR r.toNNReal ω ^ p ∂P
  have hgron : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), φ r ≤ A_c * ID + B_c * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr; let t : ℝ≥0 := r.toNNReal
    have htT : t ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    let Msup (ω : Ω) : ℝ := sSup ((fun u ↦ |indepMultiIto hB' HR u ω|) '' Set.Icc 0 t)
    have hMsup_nn (ω : Ω) : 0 ≤ Msup ω :=
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
    have hQ_le : ∀ᵐ ω ∂P, multiItoQuadVar HR t ω ≤
        4 * L ^ 2 * SR t ω ^ 2 * ∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume :=
      multiItoQuadVar_ite_le hHR_bi (fun ω ↦ integrableOn_const_mul_sSup_sq (hZR_cont ω) _ t)
        (fun _ _ ↦ by positivity) (hZc_ind.mono fun ω hZω s hs hlt ↦ by
          have hZeq : ZR s ω = Z s ω := by
            dsimp only [ZR]; rw [stoppedProcess_eq_of_le hlt.le, hZω s]
          have hnorm_s : ‖Z s ω‖ ≤ SR s ω := hZeq ▸ norm_le_sSup_norm_Icc (hZR_cont ω) le_rfl
          have ha := pow_le_pow_left₀ (norm_nonneg _) (hnorm_s.trans (hSR_mono ω hs.2)) 2
          have hb := pow_le_pow_left₀ (norm_nonneg _) hnorm_s 2
          calc ∑ j : κ, (H j s ω) ^ 2
              ≤ 4 * ‖Z s ω‖ ^ 2 * frobNorm (σ s (X s ω) - σ s (Y s ω)) ^ 2 :=
                sum_inner_col_sq_le (Z s ω) (σ s (X s ω) - σ s (Y s ω))
            _ ≤ 4 * ‖Z s ω‖ ^ 2 * (L * ‖Z s ω‖) ^ 2 := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (frobNorm_nonneg _) (hσ_lip s (hs.2.trans htT) _ _) 2)
                (by positivity)
            _ ≤ 4 * L ^ 2 * SR t ω ^ 2 * SR s ω ^ 2 := by
                have hab := mul_le_mul ha hb (sq_nonneg _) (sq_nonneg _)
                nlinarith [sq_nonneg L])
    have hQ_int : Integrable (fun ω ↦ multiItoQuadVar HR t ω ^ (q / 2)) P :=
      integrable_multiItoQuadVar_rpow hHR_bi (B := 4 * L ^ 2 * (R : ℝ) ^ 4 * (T : ℝ))
        (by positivity) (by
          filter_upwards [hQ_le, hSR_bdd] with ω hQω hSω
          exact hQω.trans ((mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hSR_nn t ω) (hSω t) 2) (by positivity))
            (setIntegral_Ioc_sq_le_mul htT (continuous_sSup_norm_Icc (hZR_cont ω))
              (fun s ↦ hSR_nn s ω) hSω)
            (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)
            (by positivity)).trans_eq (by ring)))
    have hpw_S : ∀ᵐ ω ∂P, SR t ω ^ p ≤ 3 ^ q * Msup ω ^ q +
        3 ^ q * (L + 1) ^ (2 * q) * (T : ℝ) ^ (q - 1) *
          (∫ s in Set.Ioc 0 t, SR s ω ^ p ∂nnvolume) +
        3 ^ q * (T : ℝ) ^ (q - 1) * ∫ s in Set.Ioc 0 T, D s ω ^ p ∂nnvolume := by
      filter_upwards [hX.ito_norm_sq_sub hY hc, hZc_ind, hD_ae,
        ae_all_iff.mpr fun i ↦ hX.ae_integrableOn_drift i,
        ae_all_iff.mpr fun i ↦ hY.ae_integrableOn_drift i,
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
          ((hX.locallyBrownianIntegrable_diff i j).sub
            (hY.locallyBrownianIntegrable_diff i j)).ae_integrableOn_sq,
        stopped_multiLocalItoIntegral_eq_indepMultiIto hB hc hH_loc hσR_stop hHR_bi,
        hB'.ae_continuous_indepMultiIto hc hHR_bi]
        with ω hito hZω hDω hb1ω hb2ω hσsq hMstop hcM
      have hD2_int := integrableOn_sq_of_rpow hp (fun _ ↦ norm_nonneg _) hDω
      have hIS_nn : 0 ≤ ∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
      have hID_t_nn : 0 ≤ ∫ s in Set.Ioc 0 t, D s ω ^ 2 ∂nnvolume :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
      have hS2_le : SR t ω ^ 2 ≤ Msup ω +
          (L + 1) ^ 2 * (∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume) +
          ∫ s in Set.Ioc 0 t, D s ω ^ 2 ∂nnvolume := by
        refine sSup_norm_Icc_sq_le (by have := hMsup_nn ω; positivity) fun u hu ↦ ?_
        let v := (min (u : WithTop ℝ≥0) (σR ω)).untopA
        have hv_eq : (v : WithTop ℝ≥0) = min (u : WithTop ℝ≥0) (σR ω) := coe_untopA_min_coe u _
        have hvu : v ≤ u := WithTop.coe_le_coe.mp (hv_eq ▸ min_le_left _ _)
        have hv_le_σ : (v : WithTop ℝ≥0) ≤ σR ω := hv_eq ▸ min_le_right _ _
        have hvT : v ≤ T := (hvu.trans hu.2).trans htT
        have hito_v := hito v hvT
        rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero] at hito_v
        have hZRu : ‖ZR u ω‖ ^ 2 = ‖Z v ω‖ ^ 2 := by change ‖Zc v ω‖ ^ 2 = _; rw [hZω v]
        have hM_le : indepMultiIto hB' HR u ω ≤ Msup ω := (le_abs_self _).trans
          (le_csSup (isCompact_Icc.image hcM.abs).bddAbove ⟨u, hu, rfl⟩)
        have hM_eq : multiLocalItoIntegral hB H v ω = indepMultiIto hB' HR u ω := by
          simpa only [stoppedProcess, v] using hMstop u
        have hint_le : ∫ s in Set.Iic v,
              (2 * ⟪Z s ω, b₁ s (X s ω) - b₂ s (Y s ω)⟫_ℝ +
                ∑ i : ι, ∑ j : κ, (σ s (X s ω) i j - σ s (Y s ω) i j) ^ 2) ∂nnvolume ≤
            (L + 1) ^ 2 * (∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume) +
              ∫ s in Set.Ioc 0 t, D s ω ^ 2 ∂nnvolume := by
          rw [nnvolume_restrict_Iic_eq_Ioo]
          have hlhs := integrableOn_ito_norm_sq_drift (z := fun s ↦ Z s ω)
            (db := fun s ↦ b₁ s (X s ω) - b₂ s (Y s ω))
            (dσ := fun i j s ↦ σ s (X s ω) i j - σ s (Y s ω) i j)
            (by simpa only [fun s ↦ hZω s] using hZc_cont ω)
            (fun i ↦ ((hb1ω i).sub (hb2ω i)).mono_set (Set.Iic_subset_Iic.mpr hvT))
            (fun i j ↦ hσsq i j v)
          have hS2_int := integrableOn_const_mul_sSup_sq (hZR_cont ω) ((L + 1) ^ 2) t
          have hD2_t := hD2_int.mono_set (Set.Ioc_subset_Ioc_right htT)
          have hrhs_t : IntegrableOn (fun s ↦ (L + 1) ^ 2 * SR s ω ^ 2 + D s ω ^ 2)
              (Set.Ioc 0 t) nnvolume := hS2_int.add hD2_t
          have hsub : Set.Ioo 0 v ⊆ Set.Ioc 0 t :=
            Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right (hvu.trans hu.2))
          have h1 := (setIntegral_mono_on hlhs (hrhs_t.mono_set hsub) measurableSet_Ioo
            fun s hs ↦ by
              have hsT : s ≤ T := hs.2.le.trans hvT
              have hZeq : ZR s ω = Z s ω := by
                dsimp only [ZR]
                rw [stoppedProcess_eq_of_le
                  ((WithTop.coe_lt_coe.mpr hs.2).trans_le hv_le_σ).le, hZω s]
              have hnorm_le := pow_le_pow_left₀ (norm_nonneg _)
                (hZeq ▸ norm_le_sSup_norm_Icc (hZR_cont ω) le_rfl) 2
              have h2b : 2 * ⟪Z s ω, b₁ s (X s ω) - b₂ s (Y s ω)⟫_ℝ ≤
                  (2 * L + 1) * ‖Z s ω‖ ^ 2 + D s ω ^ 2 := by
                rw [show b₁ s (X s ω) - b₂ s (Y s ω) =
                    (b₁ s (X s ω) - b₂ s (X s ω)) + (b₂ s (X s ω) - b₂ s (Y s ω)) by abel,
                  inner_add_right]
                nlinarith [real_inner_le_norm (Z s ω) (b₁ s (X s ω) - b₂ s (X s ω)),
                  hb₂_lip s hsT (X s ω) (Y s ω), sq_nonneg (‖Z s ω‖ - D s ω)]
              have hσ2 := sum_sq_sub_le_of_frobNorm_le (hσ_lip s hsT (X s ω) (Y s ω))
              rw [mul_pow] at hσ2; nlinarith [sq_nonneg (L + 1)]).trans
            (setIntegral_mono_set hrhs_t (.of_forall fun _ ↦ by positivity) hsub.eventuallySubset)
          rwa [integral_add hS2_int hD2_t, integral_const_mul] at h1
        rw [hZRu, hito_v, hM_eq]; linarith
      have hholdS := rpow_setIntegral_Ioc_sq_le hp htT (fun s ↦ hSR_nn s ω)
        (continuous_sSup_norm_Icc (hZR_cont ω))
      have hholdD : (∫ s in Set.Ioc 0 t, D s ω ^ 2 ∂nnvolume) ^ q ≤
          (T : ℝ) ^ (q - 1) * ∫ s in Set.Ioc 0 T, D s ω ^ p ∂nnvolume := by
        have heq : (fun s ↦ (D s ω ^ 2) ^ q) = fun s ↦ D s ω ^ p :=
          funext fun s ↦ rpow_sq_half (norm_nonneg _)
        have h1 := rpow_setIntegral_Ioc_le (f := fun s ↦ D s ω ^ 2) (t := t) hq
          (fun _ ↦ sq_nonneg _) (heq ▸ hDω.mono_set (Set.Ioc_subset_Ioc_right htT))
        rw [heq] at h1
        exact h1.trans (mul_le_mul (Real.rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr htT)
          (by linarith)) (setIntegral_mono_set hDω (.of_forall fun _ ↦
            Real.rpow_nonneg (norm_nonneg _) p) (Set.Ioc_subset_Ioc_right htT).eventuallySubset)
          (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          (Real.rpow_nonneg T.coe_nonneg _))
      have hL1q : ((L + 1) ^ 2) ^ q = (L + 1) ^ (2 * q) := by
        rw [← Real.rpow_natCast (L + 1) 2, ← Real.rpow_mul (by linarith)]; push_cast; rfl
      have hstep := rpow_le_three_add (hSR_nn t ω) (hMsup_nn ω) (by positivity) hID_t_nn
        (by linarith : 0 ≤ p) hS2_le
      rw [Real.mul_rpow (sq_nonneg _) hIS_nn, hL1q] at hstep
      linarith [mul_le_mul_of_nonneg_left hholdS
          (mul_nonneg h3q_pos.le (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ L + 1) (2 * q))),
        mul_le_mul_of_nonneg_left hholdD h3q_pos.le]
    have hI_int := integrable_setIntegral_Ioc_of_prod (hSR_prod_int t)
    have hM_int := hB'.integrable_sSup_abs_rpow_indepMultiIto hc hHR_bi t hq_pos hQ_int
    have hQ_bd_int : ∫ ω, multiItoQuadVar HR t ω ^ (q / 2) ∂P ≤
        δ * (∫ ω, SR t ω ^ p ∂P) + (1 / (4 * δ)) * (4 * L ^ 2) ^ q * (T : ℝ) ^ (q - 1) *
          ∫ ω, (∫ s in Set.Ioc 0 t, SR s ω ^ p ∂nnvolume) ∂P := by
      have hle1 := integral_mono_ae hQ_int
        (show Integrable (fun ω ↦ δ * SR t ω ^ p +
            (1 / (4 * δ)) * (4 * L ^ 2) ^ q * (T : ℝ) ^ (q - 1) *
              ∫ s in Set.Ioc 0 t, SR s ω ^ p ∂nnvolume) P from
          ((hSR_int t).const_mul δ).add (hI_int.const_mul _))
        (hQ_le.mono fun ω hQω ↦ by
          have hIS_nn : 0 ≤ ∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume :=
            setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
          have h1 : multiItoQuadVar HR t ω ^ (q / 2) ≤ SR t ω ^ q *
              ((4 * L ^ 2) ^ (q / 2) * (∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume) ^ (q / 2)) := by
            rw [← rpow_sq_half (hSR_nn t ω), ← Real.mul_rpow (by positivity) hIS_nn,
              ← Real.mul_rpow (sq_nonneg _) (by positivity),
              show SR t ω ^ 2 * (4 * L ^ 2 * ∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume) =
                4 * L ^ 2 * SR t ω ^ 2 * ∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume by ring]
            exact Real.rpow_le_rpow (multiItoQuadVar_nonneg _ _ _) hQω (by positivity)
          have hy := mul_le_young_sq (a := SR t ω ^ q)
            (b := (4 * L ^ 2) ^ (q / 2) *
              (∫ s in Set.Ioc 0 t, SR s ω ^ 2 ∂nnvolume) ^ (q / 2)) hδ_pos
          rw [rpow_half_sq (hSR_nn t ω), mul_pow, rpow_half_sq (by positivity),
            rpow_half_sq hIS_nn, ← mul_assoc] at hy
          have hholdS := rpow_setIntegral_Ioc_sq_le hp htT (fun s ↦ hSR_nn s ω)
            (continuous_sSup_norm_Icc (hZR_cont ω))
          linarith [mul_le_mul_of_nonneg_left hholdS
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * δ))
              (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * L ^ 2) q))])
      rwa [integral_add ((hSR_int t).const_mul δ) (hI_int.const_mul _),
        integral_const_mul, integral_const_mul] at hle1
    have hM_le : 3 ^ q * ∫ ω, Msup ω ^ q ∂P ≤
        (1 / 2) * (∫ ω, SR t ω ^ p ∂P) +
          3 ^ q * bdgConst q * (1 / (4 * δ)) * (4 * L ^ 2) ^ q * (T : ℝ) ^ (q - 1) *
            ∫ ω, (∫ s in Set.Ioc 0 t, SR s ω ^ p ∂nnvolume) ∂P := by
      have h1 := mul_le_mul_of_nonneg_left
        ((hB'.integral_sSup_abs_rpow_indepMultiIto_le_bdg hc hHR_bi t hq_pos hQ_int).trans
          (mul_le_mul_of_nonneg_left hQ_bd_int (bdgConst_nonneg q))) h3q_pos.le
      have hcoef : 3 ^ q * bdgConst q * δ ≤ 1 / 2 := by
        dsimp only [δ]
        have hden : 0 < 2 * 3 ^ q * (bdgConst q + 1) := by have := bdgConst_nonneg q; positivity
        rw [mul_one_div, div_le_iff₀ hden]; nlinarith [bdgConst_nonneg q]
      linarith [mul_le_mul_of_nonneg_right hcoef
        (integral_nonneg (μ := P) fun ω ↦ Real.rpow_nonneg (hSR_nn t ω) p)]
    have h12 : Integrable (fun ω ↦ 3 ^ q * Msup ω ^ q +
        3 ^ q * (L + 1) ^ (2 * q) * (T : ℝ) ^ (q - 1) *
          (∫ s in Set.Ioc 0 t, SR s ω ^ p ∂nnvolume)) P :=
      (hM_int.const_mul _).add (hI_int.const_mul _)
    have hle_int := integral_mono_ae (hSR_int t)
      (show Integrable (fun ω ↦ 3 ^ q * Msup ω ^ q +
          3 ^ q * (L + 1) ^ (2 * q) * (T : ℝ) ^ (q - 1) *
            (∫ s in Set.Ioc 0 t, SR s ω ^ p ∂nnvolume) +
          3 ^ q * (T : ℝ) ^ (q - 1) * ∫ s in Set.Ioc 0 T, D s ω ^ p ∂nnvolume) P from
        h12.add (hD_int.const_mul _)) hpw_S
    rw [integral_add h12 (hD_int.const_mul _),
      integral_add (hM_int.const_mul _) (hI_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hle_int
    have hfub := fubini_Ioc_eq_intervalIntegral hr.1 (hSR_prod_int t)
      (hφ_int.aestronglyMeasurable.mono_set (Set.Ioc_subset_Ioc_right hr.2))
    change ∫ ω, SR t ω ^ p ∂P ≤ A_c * ID + B_c * ∫ s in (0 : ℝ)..r, φ s
    rw [show ∫ ω, (∫ s in Set.Ioc 0 t, SR s ω ^ p ∂nnvolume) ∂P = ∫ s in (0 : ℝ)..r, φ s from hfub]
      at hle_int hM_le
    dsimp only [A_c, B_c, ID]; linarith
  refine ⟨hSR_int T, ?_⟩
  have hfin := PaperLib.ProbabilityTheory.le_mul_exp_of_integrable_integral_gronwall
    hφ_int hB_c hgron (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
  simpa only [φ, Real.toNNReal_coe, mul_assoc, mul_comm (Real.exp _), mul_left_comm] using hfin

end OneSidedLipschitzPerturbation

end ProbabilityTheory

end
end
