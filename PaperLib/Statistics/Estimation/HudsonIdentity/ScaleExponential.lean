module

public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Scale-Exponential Moments, Inverse-Norm Bound, and Stein Identity

This module establishes multivariate quadratic moments, inverse-norm integrability and Jensen
lower bounds, and the weighted Stein integration-by-parts identity for independent
scale-parameterized exponential product laws `Measure.pi fun i ↦ expMeasure (θ i)⁻¹`.

## Main declarations

- **Scale-exponential moments, inverse-norm bound & Stein IBP (`PaperLib.ProbabilityTheory`)**:
  `PaperLib.ProbabilityTheory.integral_sum_sub_sq_pi_expMeasure`,
  `PaperLib.ProbabilityTheory.integrable_sum_sq_rpow_neg_half_pi_expMeasure`,
  `PaperLib.ProbabilityTheory.integral_sum_sq_rpow_neg_half_ge_pi_expMeasure`,
  `PaperLib.ProbabilityTheory.integral_sub_mul_eq_mul_integral_fderiv_pi_expMeasure`.

## References

* S. B. Kologrivova, E. A. Pchelintsev, *Improved parameter estimation for a family of
  exponential distributions*, arXiv:2308.02641 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

private lemma inv_norm_le_sqrt_two_div_two_mul_rpow {u v R : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hR : 0 < R) (hsum : u ^ 2 + v ^ 2 ≤ R ^ 2) :
    R⁻¹ ≤ (Real.sqrt 2 / 2) * (u ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ))) := by
  have h0 : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le]; norm_num
  have h1 : (v ^ (1 / 2 : ℝ)) ^ 2 = v := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hv.le]; norm_num
  have hamgm : 2 * (u ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) ≤ u + v := by
    nlinarith [sq_nonneg (u ^ (1 / 2 : ℝ) - v ^ (1 / 2 : ℝ))]
  have hcs : u + v ≤ Real.sqrt 2 * R := (abs_le_of_sq_le_sq' (by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg (u - v), hsum])
      (by positivity)).2
  have hinv := inv_anti₀ (by positivity) (hamgm.trans hcs); rw [mul_inv] at hinv
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  calc R⁻¹ = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * R⁻¹) := by field_simp [hsqrt_ne]
    _ ≤ Real.sqrt 2 * (2 * (u ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg 2)
    _ = (Real.sqrt 2 / 2) * (u ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ))) := by
        rw [mul_inv, mul_inv, ← Real.rpow_neg hu.le, ← Real.rpow_neg hv.le]; ring

private lemma jensen_inv_le_of_integral_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {S : α → ℝ} (hS_nonneg : ∀ x, 0 ≤ S x) (hS_pos : ∀ᵐ x ∂μ, 0 < S x)
    (hS_meas : AEStronglyMeasurable S μ) (hS2_int : Integrable (fun x ↦ S x ^ 2) μ)
    (hinv_int : Integrable (fun x ↦ (S x)⁻¹) μ) {B : ℝ} (hB : 0 < B)
    (hB_sq : ∫ x, S x ^ 2 ∂μ ≤ B ^ 2) : B⁻¹ ≤ ∫ x, (S x)⁻¹ ∂μ := by
  have hS_int : Integrable S μ :=
    (hS2_int.add (integrable_const 1)).mono' hS_meas (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hS_nonneg x)]
      dsimp only [Pi.add_apply]; nlinarith [hS_nonneg x, sq_nonneg (S x - 1)])
  let m : ℝ := ∫ x, S x ∂μ
  have hm_pos : 0 < m := by
    rw [integral_pos_iff_support_of_nonneg hS_nonneg hS_int,
      measure_congr (show Function.support S =ᵐ[μ] Set.univ from by
        filter_upwards [hS_pos] with x hx; simp [hx.ne']), measure_univ]
    exact zero_lt_one
  have hm_le : m ≤ B := by
    have h2B : 2 * B * m ≤ ∫ x, (S x ^ 2 + B ^ 2) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (hS_int.const_mul _) (hS2_int.add (integrable_const (B ^ 2))) fun x ↦ ?_
      nlinarith [sq_nonneg (S x - B)]
    rw [integral_add hS2_int (integrable_const (B ^ 2)), integral_const] at h2B
    simp only [probReal_univ, one_smul] at h2B; nlinarith
  have hpt : ∀ᵐ x ∂μ, 2 * m⁻¹ - m⁻¹ ^ 2 * S x ≤ (S x)⁻¹ := by
    filter_upwards [hS_pos] with x hx
    rw [← sub_nonneg, show (S x)⁻¹ - (2 * m⁻¹ - m⁻¹ ^ 2 * S x) = (1 - S x * m⁻¹) ^ 2 * (S x)⁻¹ by
      calc (S x)⁻¹ - (2 * m⁻¹ - m⁻¹ ^ 2 * S x)
          = (S x)⁻¹ - 2 * (S x * (S x)⁻¹) * m⁻¹ + (S x * (S x)⁻¹) * S x * m⁻¹ ^ 2 := by
            rw [mul_inv_cancel₀ hx.ne']; ring
        _ = (1 - S x * m⁻¹) ^ 2 * (S x)⁻¹ := by ring]
    exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hx.le)
  have hm_id : m⁻¹ = 2 * m⁻¹ - m⁻¹ ^ 2 * m := by field_simp [hm_pos.ne']; ring
  calc B⁻¹ ≤ m⁻¹ := inv_anti₀ hm_pos hm_le
    _ = 2 * m⁻¹ - m⁻¹ ^ 2 * m := hm_id
    _ = ∫ x, (2 * m⁻¹ - m⁻¹ ^ 2 * S x) ∂μ := by
        rw [integral_sub (integrable_const _) (hS_int.const_mul _), integral_const,
          integral_const_mul]; simp [m]
    _ ≤ ∫ x, (S x)⁻¹ ∂μ :=
        integral_mono_ae ((integrable_const _).sub (hS_int.const_mul _)) hinv_int hpt

private lemma integrable_inv_pi_of_two_coords {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (u : ι → ℝ → ℝ) (hu_int : ∀ i, Integrable (fun t ↦ u i t ^ (-(1 / 2 : ℝ))) (μ i))
    {R : (ι → ℝ) → ℝ} (hR_meas : Measurable R)
    (hR_ae : ∀ᵐ x ∂Measure.pi μ, ∀ i₀ i₁, i₀ ≠ i₁ →
      0 < R x ∧ 0 < u i₀ (x i₀) ∧ 0 < u i₁ (x i₁) ∧ u i₀ (x i₀) ^ 2 + u i₁ (x i₁) ^ 2 ≤ R x ^ 2) :
    Integrable (fun x : ι → ℝ ↦ (R x)⁻¹) (Measure.pi μ) := by
  classical
  obtain ⟨i₀, i₁, h01⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let f : ι → ℝ → ℝ := fun i t ↦ if i = i₀ ∨ i = i₁ then u i t ^ (-(1 / 2 : ℝ)) else 1
  have hprod_eq (x : ι → ℝ) :
      ∏ i : ι, f i (x i) = u i₀ (x i₀) ^ (-(1 / 2 : ℝ)) * u i₁ (x i₁) ^ (-(1 / 2 : ℝ)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (x i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i ↦ f i (x i))
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
      Finset.prod_eq_one fun j hj ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj; simp [f, hj.2, hj.1],
      mul_one]; simp [f]
  have hf_int : Integrable (fun x : ι → ℝ ↦ ∏ i : ι, f i (x i)) (Measure.pi μ) :=
    Integrable.fintype_prod (f := f) fun i ↦ by
      by_cases hi : i = i₀ ∨ i = i₁
      · simpa [f, hi] using hu_int i
      · simp [f, hi]
  refine (hf_int.const_mul (Real.sqrt 2 / 2)).mono' hR_meas.inv.aestronglyMeasurable ?_
  filter_upwards [hR_ae] with x hx; obtain ⟨hRpos, hu0, hu1, hsum2⟩ := hx i₀ i₁ h01
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hRpos.le), hprod_eq]
  exact inv_norm_le_sqrt_two_div_two_mul_rpow hu0 hu1 hRpos hsum2

/-! ### Scale-Exponential Moments, Inverse-Norm Bound, and Stein Identity -/

section ScaleExponential

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma isProbabilityMeasure_expMeasure_inv {θ : ι → ℝ} (hθ : ∀ j, 0 < θ j) (j : ι) :
    IsProbabilityMeasure (expMeasure (θ j)⁻¹) :=
  isProbabilityMeasure_expMeasure (inv_pos.mpr (hθ j))

private lemma isProbabilityMeasure_pi_expMeasure_inv {θ : ι → ℝ} (hθ : ∀ j, 0 < θ j) :
    IsProbabilityMeasure (Measure.pi fun j ↦ expMeasure (θ j)⁻¹) :=
  have : ∀ j, IsProbabilityMeasure (expMeasure (θ j)⁻¹) := isProbabilityMeasure_expMeasure_inv hθ
  inferInstance

private lemma integral_Ioi_eq_sub_of_tendsto_nhdsGT_atTop {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t) (hf' : IntegrableOn f' (Ioi 0))
    (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) :
    ∫ t in Ioi (0 : ℝ), f' t = b - a := by
  classical
  let f₀ : ℝ → ℝ := fun t ↦ if t = 0 then a else f t
  have hcont0 : ContinuousWithinAt f₀ (Ici 0) 0 := by
    rw [ContinuousWithinAt, show f₀ 0 = a by simp [f₀], Metric.tendsto_nhdsWithin_nhds]
    intro ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp ha ε hε
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · simpa [f₀] using hε
    · simpa [f₀, ht_pos.ne'] using hδ (mem_Ioi.mpr ht_pos) hdist
  simpa [f₀] using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0
    (fun t ht ↦ (hderiv t ht).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs; simp [f₀, (mem_Ioi.mp hs).ne']))
    hf' (hb.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp [f₀, ht.ne']))

private lemma ae_pos_pi_expMeasure {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) :
    ∀ᵐ x ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹), ∀ i : ι, 0 < x i := by
  classical
  have : ∀ i, IsProbabilityMeasure (expMeasure (θ i)⁻¹) := isProbabilityMeasure_expMeasure_inv hθ
  rw [Filter.eventually_all]; intro i
  have heq : (Measure.pi fun j ↦ expMeasure (θ j)⁻¹).map (Function.eval i) =
      expMeasure (θ i)⁻¹ := by simpa using Measure.pi_map_eval (fun j ↦ expMeasure (θ j)⁻¹) i
  have hp : ∀ᵐ t ∂((Measure.pi fun j ↦ expMeasure (θ j)⁻¹).map (Function.eval i)), 0 < t := by
    rw [heq]; exact ae_pos_expMeasure (θ i)⁻¹
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hp

private lemma integrable_eval_pi_expMeasure {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) (i : ι)
    {f : ℝ → ℝ} (hf : Integrable f (expMeasure (θ i)⁻¹)) :
    Integrable (fun x : ι → ℝ ↦ f (x i)) (Measure.pi fun j ↦ expMeasure (θ j)⁻¹) := by
  classical
  have : ∀ j, IsProbabilityMeasure (expMeasure (θ j)⁻¹) := isProbabilityMeasure_expMeasure_inv hθ
  rw [← show (Measure.pi fun j ↦ expMeasure (θ j)⁻¹).map (fun x : ι → ℝ ↦ x i) =
      expMeasure (θ i)⁻¹ by simpa using Measure.pi_map_eval (fun j ↦ expMeasure (θ j)⁻¹) i]
    at hf
  exact hf.comp_measurable (measurable_pi_apply i)

private lemma integral_eval_pi_expMeasure {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) (i : ι)
    {f : ℝ → ℝ} (hf : Integrable f (expMeasure (θ i)⁻¹)) :
    ∫ x : ι → ℝ, f (x i) ∂(Measure.pi fun j ↦ expMeasure (θ j)⁻¹) =
      ∫ t : ℝ, f t ∂(expMeasure (θ i)⁻¹) := by
  classical
  have : ∀ j, IsProbabilityMeasure (expMeasure (θ j)⁻¹) := isProbabilityMeasure_expMeasure_inv hθ
  simpa [Function.update_self, integral_const, probReal_univ, one_smul] using
    (TauCeti.integral_integral_update_pi (fun j ↦ expMeasure (θ j)⁻¹) i
      (integrable_eval_pi_expMeasure hθ i hf)).symm

private lemma integrable_sub_sq_expMeasure {r c : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ ↦ (t - c) ^ 2) (expMeasure r) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [show (fun t : ℝ ↦ (t - c) ^ 2) = fun t ↦ t ^ 2 - 2 * c * t + c ^ 2 from
    funext fun t ↦ by ring]
  exact ((integrable_pow_expMeasure hr 2).sub
    ((by simpa using integrable_pow_expMeasure hr 1 : Integrable (fun t : ℝ ↦ t) _).const_mul
      (2 * c))).add (integrable_const _)

private lemma integral_sub_sq_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ t : ℝ, (t - r⁻¹) ^ 2 ∂(expMeasure r) = (r⁻¹) ^ 2 := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1 := integrable_pow_expMeasure hr 2
  have h2 := (by simpa using integrable_pow_expMeasure hr 1 :
    Integrable (fun t : ℝ ↦ t) _).const_mul (2 * r⁻¹)
  have h12 : Integrable (fun t : ℝ ↦ t ^ 2 - 2 * r⁻¹ * t) (expMeasure r) := h1.sub h2
  have hadd : ∫ t : ℝ, (t ^ 2 - 2 * r⁻¹ * t) + (r⁻¹) ^ 2 ∂(expMeasure r) =
      (∫ t : ℝ, t ^ 2 - 2 * r⁻¹ * t ∂(expMeasure r)) + ∫ _ : ℝ, (r⁻¹) ^ 2 ∂(expMeasure r) :=
    integral_add h12 (integrable_const ((r⁻¹) ^ 2))
  rw [show (fun t : ℝ ↦ (t - r⁻¹) ^ 2) = fun t ↦ (t ^ 2 - 2 * r⁻¹ * t) + (r⁻¹) ^ 2 from
      funext fun t ↦ by ring,
    hadd, integral_sub h1 h2, integral_const_mul, integral_sq_expMeasure hr,
    integral_id_expMeasure hr, integral_const]
  simp only [probReal_univ, one_smul]; field_simp [hr.ne']; ring

/-- **MLE quadratic risk** under independent exponential scale laws `expMeasure (θ i)⁻¹`:
`∫ x, ∑ i, (x i - θ i) ^ 2 ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹) = ∑ i, θ i ^ 2`. -/
theorem integral_sum_sub_sq_pi_expMeasure {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) :
    ∫ x : ι → ℝ, ∑ i : ι, (x i - θ i) ^ 2 ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹) =
      ∑ i : ι, θ i ^ 2 := by
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_eval_pi_expMeasure hθ i (integrable_sub_sq_expMeasure (inv_pos.mpr (hθ i)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hr : 0 < (θ i)⁻¹ := inv_pos.mpr (hθ i)
  rw [integral_eval_pi_expMeasure hθ i (integrable_sub_sq_expMeasure hr)]
  simpa [inv_inv] using integral_sub_sq_expMeasure hr

/-- **Inverse Euclidean norm integrability** under `Measure.pi fun i ↦ expMeasure (θ i)⁻¹` in
dimension `2 ≤ Fintype.card ι`: `fun x ↦ (∑ i, x i ^ 2) ^ (-(1 / 2 : ℝ))` is integrable. -/
theorem integrable_sum_sq_rpow_neg_half_pi_expMeasure (hcard : 2 ≤ Fintype.card ι)
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) :
    Integrable (fun x : ι → ℝ ↦ (∑ i : ι, x i ^ 2) ^ (-(1 / 2 : ℝ)))
      (Measure.pi fun i ↦ expMeasure (θ i)⁻¹) := by
  classical
  have : ∀ j, IsProbabilityMeasure (expMeasure (θ j)⁻¹) := isProbabilityMeasure_expMeasure_inv hθ
  refine (integrable_inv_pi_of_two_coords hcard (fun j ↦ expMeasure (θ j)⁻¹) (fun _ t ↦ t)
    (fun i ↦ (integrable_rpow_expMeasure_iff (inv_pos.mpr (hθ i)) (-(1 / 2 : ℝ))).mpr (by norm_num))
    (by fun_prop : Continuous fun x : ι → ℝ ↦ Real.sqrt (∑ i : ι, x i ^ 2)).measurable
    (by
      filter_upwards [ae_pos_pi_expMeasure hθ] with x hx i₀ i₁ h01
      have hsum_pos : 0 < ∑ i : ι, x i ^ 2 :=
        Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hx i)) ⟨i₀, Finset.mem_univ i₀⟩
      refine ⟨Real.sqrt_pos.mpr hsum_pos, hx i₀, hx i₁, ?_⟩
      rw [Real.sq_sqrt hsum_pos.le]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({i₀, i₁} : Finset ι)) (fun i _ _ ↦ sq_nonneg (x i))
      rw [Finset.sum_insert (by simp [h01]), Finset.sum_singleton] at hle; linarith)).congr
    (ae_of_all _ fun x ↦ by
      dsimp only; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)])

/-- **Jensen lower bound on inverse Euclidean norm** under `Measure.pi fun i ↦ expMeasure (θ i)⁻¹`
in dimension `2 ≤ Fintype.card ι`:
`(Real.sqrt 2 * Real.sqrt (∑ i, θ i ^ 2))⁻¹ ≤
∫ x, (∑ i, x i ^ 2) ^ (-(1 / 2 : ℝ)) ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹)`. -/
theorem integral_sum_sq_rpow_neg_half_ge_pi_expMeasure (hcard : 2 ≤ Fintype.card ι)
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) :
    (Real.sqrt 2 * Real.sqrt (∑ i : ι, θ i ^ 2))⁻¹ ≤
      ∫ x : ι → ℝ, (∑ i : ι, x i ^ 2) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : ∀ j, IsProbabilityMeasure (expMeasure (θ j)⁻¹) := isProbabilityMeasure_expMeasure_inv hθ
  let μ := Measure.pi fun i ↦ expMeasure (θ i)⁻¹
  let S : (ι → ℝ) → ℝ := fun x ↦ Real.sqrt (∑ i : ι, x i ^ 2)
  have hS2_int : Integrable (fun x : ι → ℝ ↦ S x ^ 2) μ := by
    simpa [S, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (_ : ℝ))] using
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_eval_pi_expMeasure hθ i (integrable_pow_expMeasure (inv_pos.mpr (hθ i)) 2))
  have hinv_eq : (fun x : ι → ℝ ↦ (S x)⁻¹) = fun x ↦ (∑ i : ι, x i ^ 2) ^ (-(1 / 2 : ℝ)) := by
    funext x; dsimp [S]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))]
  have hS_sq_val : ∫ x : ι → ℝ, S x ^ 2 ∂μ ≤ (Real.sqrt 2 * Real.sqrt (∑ i : ι, θ i ^ 2)) ^ 2 := by
    rw [show (fun x : ι → ℝ ↦ S x ^ 2) = fun x ↦ ∑ i : ι, x i ^ 2 from
        funext fun x ↦ Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)),
      integral_finsetSum Finset.univ (fun i _ ↦
        integrable_eval_pi_expMeasure hθ i (integrable_pow_expMeasure (inv_pos.mpr (hθ i)) 2)),
      mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (θ i)), Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [integral_eval_pi_expMeasure hθ i (integrable_pow_expMeasure (inv_pos.mpr (hθ i)) 2),
      integral_sq_expMeasure (inv_pos.mpr (hθ i))]
    field_simp [(hθ i).ne']
  rw [← hinv_eq]; exact jensen_inv_le_of_integral_sq_le μ (fun _ ↦ Real.sqrt_nonneg _)
    (by filter_upwards [ae_pos_pi_expMeasure hθ] with x hx
        exact Real.sqrt_pos.mpr (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hx i))
          Finset.univ_nonempty))
    (by dsimp [S]; fun_prop : Continuous S).aestronglyMeasurable hS2_int
    (by rw [hinv_eq]; exact integrable_sum_sq_rpow_neg_half_pi_expMeasure hcard hθ)
    (mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_pos.mpr (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hθ i)) Finset.univ_nonempty)))
    hS_sq_val

/-- **Scale-exponential integration by parts**: for `θ : ι → ℝ` with `∀ j, 0 < θ j` and a
function `g : (ι → ℝ) → ℝ` differentiable on `(0, ∞)^ι` whose weighted product
`t * g (Function.update x i t) * Real.exp (-(θ i)⁻¹ * t)` vanishes as `t → 0⁺` and `t → +∞`,
`∫ x, (x i - θ i) * g x ∂(Measure.pi fun j ↦ expMeasure (θ j)⁻¹) =
θ i * ∫ x, x i * fderiv ℝ g x (Pi.single i 1) ∂(Measure.pi fun j ↦ expMeasure (θ j)⁻¹)`. -/
theorem integral_sub_mul_eq_mul_integral_fderiv_pi_expMeasure [DecidableEq ι]
    {θ : ι → ℝ} (hθ : ∀ j, 0 < θ j) (i : ι) (g : (ι → ℝ) → ℝ)
    (hg_diff : ∀ x : ι → ℝ, (∀ j, 0 < x j) → DifferentiableAt ℝ g x)
    (hbnd0 : ∀ x : ι → ℝ, (∀ j ≠ i, 0 < x j) →
      Tendsto (fun t : ℝ ↦ t * g (Function.update x i t) * Real.exp (-(θ i)⁻¹ * t))
        (𝓝[>] 0) (𝓝 0))
    (hbndTop : ∀ x : ι → ℝ, (∀ j ≠ i, 0 < x j) →
      Tendsto (fun t : ℝ ↦ t * g (Function.update x i t) * Real.exp (-(θ i)⁻¹ * t)) atTop (𝓝 0))
    (hxg : Integrable (fun x ↦ (x i - θ i) * g x) (Measure.pi fun j ↦ expMeasure (θ j)⁻¹))
    (hdg : Integrable (fun x ↦ x i * fderiv ℝ g x (Pi.single i 1))
      (Measure.pi fun j ↦ expMeasure (θ j)⁻¹)) :
    ∫ x, (x i - θ i) * g x ∂(Measure.pi fun j ↦ expMeasure (θ j)⁻¹) =
      θ i * ∫ x, x i * fderiv ℝ g x (Pi.single i 1) ∂(Measure.pi fun j ↦ expMeasure (θ j)⁻¹) := by
  have : IsProbabilityMeasure (Measure.pi fun j ↦ expMeasure (θ j)⁻¹) :=
    isProbabilityMeasure_pi_expMeasure_inv hθ
  have : ∀ j, IsProbabilityMeasure (expMeasure (θ j)⁻¹) := isProbabilityMeasure_expMeasure_inv hθ
  let μ := Measure.pi fun j ↦ expMeasure (θ j)⁻¹
  let r : ℝ := (θ i)⁻¹
  have hr : 0 < r := inv_pos.mpr (hθ i)
  have hae_xd : ∀ᵐ x ∂μ,
      Integrable (fun t ↦ (t - θ i) * g (Function.update x i t)) (expMeasure r) ∧
      Integrable (fun t ↦ t * fderiv ℝ g (Function.update x i t) (Pi.single i 1))
        (expMeasure r) := by
    filter_upwards [TauCeti.ae_memLp_pi_update (fun j ↦ expMeasure (θ j)⁻¹) i
        (memLp_one_iff_integrable.mpr hxg),
      TauCeti.ae_memLp_pi_update (fun j ↦ expMeasure (θ j)⁻¹) i
        (memLp_one_iff_integrable.mpr hdg)] with x h1 h2
    exact ⟨by simpa [Function.update_self] using memLp_one_iff_integrable.mp h1,
      by simpa [Function.update_self] using memLp_one_iff_integrable.mp h2⟩
  have h1d : ∀ᵐ x ∂μ, ∫ t, (t - θ i) * g (Function.update x i t) ∂(expMeasure r) =
        θ i * ∫ t, t * fderiv ℝ g (Function.update x i t) (Pi.single i 1) ∂(expMeasure r) := by
    filter_upwards [ae_pos_pi_expMeasure hθ, hae_xd] with x hx ⟨hix, hid⟩
    let φ : ℝ → ℝ := fun t ↦ g (Function.update x i t)
    let φ' : ℝ → ℝ := fun t ↦ fderiv ℝ g (Function.update x i t) (Pi.single i 1)
    let H : ℝ → ℝ := fun t ↦ t * φ t * Real.exp (-r * t)
    let H' : ℝ → ℝ := fun t ↦ (t * φ' t - r * (t - θ i) * φ t) * Real.exp (-r * t)
    have hupd_eq : Function.update x i =
        fun t : ℝ ↦ Function.update x i 0 + t • Pi.single i (1 : ℝ) := by
      funext t j; by_cases hji : j = i <;> simp [hji]
    have hH_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt H (H' t) t := by
      intro t ht
      have hpos_upd : ∀ j : ι, 0 < Function.update x i t j := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa using mem_Ioi.mp ht
        · simpa [hji] using hx j
      have hφ : HasDerivAt φ (φ' t) t := (hg_diff _ hpos_upd).hasFDerivAt.comp_hasDerivAt t (by
        rw [hupd_eq]; simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add
          (Function.update x i 0))
      refine (((hasDerivAt_id t).mul hφ).mul ((hasDerivAt_id t).const_mul (-r)).exp).congr_deriv ?_
      dsimp [H']; have hrθ : r * θ i = 1 := inv_mul_cancel₀ (hθ i).ne'
      linear_combination -(φ t * Real.exp (-r * t)) * hrθ
    have hIoi_x : IntegrableOn (fun t ↦ (r * Real.exp (-r * t)) * ((t - θ i) * φ t)) (Ioi 0) := by
      simpa [smul_eq_mul] using (integrable_expMeasure_iff_integrableOn_Ioi hr _).mp hix
    have hIoi_d : IntegrableOn (fun t ↦ (r * Real.exp (-r * t)) * (t * φ' t)) (Ioi 0) := by
      simpa [smul_eq_mul] using (integrable_expMeasure_iff_integrableOn_Ioi hr _).mp hid
    have hH'_int : IntegrableOn H' (Ioi 0) :=
      IntegrableOn.congr_fun ((hIoi_d.const_mul r⁻¹).sub hIoi_x) (fun t _ ↦ by
        dsimp [H']; field_simp [hr.ne']) measurableSet_Ioi
    have hzero_mul : ∫ t in Ioi (0 : ℝ), (r * H' t) = 0 := by
      rw [MeasureTheory.integral_const_mul,
        integral_Ioi_eq_sub_of_tendsto_nhdsGT_atTop hH_deriv hH'_int
          (hbnd0 x fun j _ ↦ hx j) (hbndTop x fun j _ ↦ hx j), sub_self, mul_zero]
    have hzero_eq : (∫ t in Ioi (0 : ℝ), (r * Real.exp (-r * t)) * (t * φ' t)) =
        r * ∫ t in Ioi (0 : ℝ), (r * Real.exp (-r * t)) * ((t - θ i) * φ t) := by
      have hsp : ∫ t in Ioi (0 : ℝ), (r * H' t) =
          (∫ t in Ioi (0 : ℝ), (r * Real.exp (-r * t)) * (t * φ' t)) -
            r * ∫ t in Ioi (0 : ℝ), (r * Real.exp (-r * t)) * ((t - θ i) * φ t) := by
        rw [show (fun t : ℝ ↦ r * H' t) = fun t ↦ (r * Real.exp (-r * t)) * (t * φ' t) -
            r * ((r * Real.exp (-r * t)) * ((t - θ i) * φ t)) by funext t; dsimp [H']; ring,
          MeasureTheory.integral_sub hIoi_d (hIoi_x.const_mul r), MeasureTheory.integral_const_mul]
      exact sub_eq_zero.mp (hsp.symm.trans hzero_mul)
    rw [integral_expMeasure_eq_integral_Ioi hr (fun t ↦ (t - θ i) * φ t),
      integral_expMeasure_eq_integral_Ioi hr (fun t ↦ t * φ' t)]
    simp only [smul_eq_mul]; have hrθ : θ i * r = 1 := mul_inv_cancel₀ (hθ i).ne'
    calc ∫ t in Ioi (0 : ℝ), (r * Real.exp (-(r * t))) * ((t - θ i) * φ t)
        = θ i * (r * ∫ t in Ioi (0 : ℝ), (r * Real.exp (-(r * t))) * ((t - θ i) * φ t)) := by
          rw [← mul_assoc, hrθ, one_mul]
      _ = θ i * ∫ t in Ioi (0 : ℝ), (r * Real.exp (-(r * t))) * (t * φ' t) := by
          simpa [neg_mul] using congrArg (θ i * ·) hzero_eq.symm
  calc ∫ x, (x i - θ i) * g x ∂μ
      = ∫ x, ∫ t, (t - θ i) * g (Function.update x i t) ∂(expMeasure r) ∂μ := by
        simpa [Function.update_self] using
          (TauCeti.integral_integral_update_pi (fun j ↦ expMeasure (θ j)⁻¹) i hxg).symm
    _ = θ i * ∫ x, ∫ t, t * fderiv ℝ g (Function.update x i t) (Pi.single i 1)
          ∂(expMeasure r) ∂μ := by rw [integral_congr_ae h1d]; simp_rw [← integral_const_mul]
    _ = θ i * ∫ x, x i * fderiv ℝ g x (Pi.single i 1) ∂μ := by
        congr 1; simpa [Function.update_self] using
          TauCeti.integral_integral_update_pi (fun j ↦ expMeasure (θ j)⁻¹) i hdg

end ScaleExponential

end PaperLib.ProbabilityTheory
