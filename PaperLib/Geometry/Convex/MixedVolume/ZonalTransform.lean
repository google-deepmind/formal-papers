module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Zonal Integral Transform and Regularity of Zonal Extensions

This module develops the zonal integral transform $T_\alpha : C[-1, 1] \to C[-1, 1]$ introduced by
Brauner, Hofstätter, and Ortega-Moreno (2024) relating mixed volumes with reference balls to mixed
volumes with reference disks, together with its $C^2$ regularity on the punctured Euclidean space
(including across the poles $\pm u$) and the canonical zonal test profile $\bar{p} = T_m 1$.

## Main declarations

- `Convex.zonalTransform`: the zonal integral transform $T_\alpha f$ on $[-1, 1]$ (with $T_0 f = f$
  and continuous endpoint values at $\pm 1$).
- `Convex.intervalIntegrable_mul_one_sub_sq_rpow`, `Convex.continuousOn_zonalTransform`,
  `Convex.zonalTransform_add`, `Convex.zonalTransform_smul`, `Convex.zonalTransform_const_bound`:
  integrability, continuity, linearity, and sup-norm boundedness of $T_\alpha$ on $[-1, 1]$.
- `Convex.hasDerivAt_zonalTransform`, `Convex.zonalTransform_sub_mul_deriv`,
  `Convex.hasDerivAt_deriv_zonalTransform`, `Convex.contDiffOn_zonalTransform`: exact first and
  second derivatives and $C^2$ regularity of $T_\alpha f$ on $(-1, 1)$.
- `Convex.zonalHomogExt`, `Convex.zonalHomogExt_smul`, `Convex.hasFDerivAt_zonalHomogExt`,
  `Convex.gradient_zonalHomogExt`, `Convex.hasFDerivAt_gradient_zonalHomogExt`,
  `Convex.fderiv_gradient_zonalHomogExt_apply_self`,
  `Convex.fderiv_gradient_zonalHomogExt_apply_orth`,
  `Convex.fderiv_gradient_zonalHomogExt_apply_meridian`,
  `Convex.contDiffOn_zonalHomogExt_zonalTransform`: positively $1$-homogeneous zonal extension,
  exact tangential Hessian eigenvalues away from the polar axis, and full $C^2(\{0\}^c)$ regularity
  of $x \mapsto \|x\| (T_m f)(\langle u, x \rangle / \|x\|)$ for integer $m \ge 1$ and $f \in C^2$.
- `Convex.zonalTestProfile`, `Convex.zonalTestProfile_neg`, `Convex.zonalTestProfile_pos`,
  `Convex.zonalTestProfile_one`, `Convex.contDiffOn_zonalHomogExt_zonalTestProfile`: evenness,
  strict positivity, closed form for $m = 1$, $C^2$ regularity, and concrete evaluation witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace Convex

/-! ### Definition and basic evaluation API -/

/-- The zonal integral transform $T_\alpha$ acting on real functions on $[-1, 1]$: for
$\alpha \le 0$ it is the identity, for $\alpha > 0$ and $|s| < 1$ it is
$(1 - s^2)^{\alpha/2} f(s) + \alpha s \int_0^s f(t)(1 - t^2)^{(\alpha - 2)/2}\,dt$, and for
$|s| \ge 1$ it takes the continuous endpoint values at $\pm 1$. -/
def zonalTransform (α : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if α ≤ 0 then f s
  else if |s| < 1 then
    (1 - s ^ 2) ^ (α / 2) * f s +
      α * s * ∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ ((α - 2) / 2)
  else if 1 ≤ s then
    α * ∫ t in (0 : ℝ)..1, f t * (1 - t ^ 2) ^ ((α - 2) / 2)
  else
    (-α) * ∫ t in (0 : ℝ)..(-1 : ℝ), f t * (1 - t ^ 2) ^ ((α - 2) / 2)

theorem zonalTransform_def (α : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    zonalTransform α f s =
      if α ≤ 0 then f s
      else if |s| < 1 then
        (1 - s ^ 2) ^ (α / 2) * f s +
          α * s * ∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ ((α - 2) / 2)
      else if 1 ≤ s then
        α * ∫ t in (0 : ℝ)..1, f t * (1 - t ^ 2) ^ ((α - 2) / 2)
      else
        (-α) * ∫ t in (0 : ℝ)..(-1 : ℝ), f t * (1 - t ^ 2) ^ ((α - 2) / 2) := (rfl)

@[simp]
theorem zonalTransform_of_nonpos {α : ℝ} (hα : α ≤ 0) (f : ℝ → ℝ) :
    zonalTransform α f = f := by
  ext s; simp [zonalTransform, hα]

theorem zonalTransform_zero (f : ℝ → ℝ) : zonalTransform 0 f = f :=
  zonalTransform_of_nonpos le_rfl f

theorem zonalTransform_apply_of_abs_lt_one {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) {s : ℝ}
    (hs : |s| < 1) :
    zonalTransform α f s =
      (1 - s ^ 2) ^ (α / 2) * f s +
        α * s * ∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ ((α - 2) / 2) := by
  simp [zonalTransform, hα.not_ge, hs]

theorem zonalTransform_of_one_le {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) {s : ℝ} (hs : 1 ≤ s) :
    zonalTransform α f s = α * ∫ t in (0 : ℝ)..1, f t * (1 - t ^ 2) ^ ((α - 2) / 2) := by
  have hnot : ¬ |s| < 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  simp [zonalTransform, hα.not_ge, hnot, hs]

theorem zonalTransform_one {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) :
    zonalTransform α f 1 = α * ∫ t in (0 : ℝ)..1, f t * (1 - t ^ 2) ^ ((α - 2) / 2) :=
  zonalTransform_of_one_le hα f le_rfl

theorem zonalTransform_of_le_neg_one {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) {s : ℝ} (hs : s ≤ -1) :
    zonalTransform α f s =
      (-α) * ∫ t in (0 : ℝ)..(-1 : ℝ), f t * (1 - t ^ 2) ^ ((α - 2) / 2) := by
  have hnot : ¬ |s| < 1 := by rw [abs_of_nonpos (by linarith)]; linarith
  simp [zonalTransform, hα.not_ge, hnot, show ¬ (1 : ℝ) ≤ s by linarith]

theorem zonalTransform_neg_one {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) :
    zonalTransform α f (-1) =
      (-α) * ∫ t in (0 : ℝ)..(-1 : ℝ), f t * (1 - t ^ 2) ^ ((α - 2) / 2) :=
  zonalTransform_of_le_neg_one hα f le_rfl

/-- Unified formula for `zonalTransform α f` on all of `[-1, 1]` when `0 < α`. -/
theorem zonalTransform_apply_of_mem_Icc {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) {s : ℝ}
    (hs : s ∈ Icc (-1) 1) :
    zonalTransform α f s =
      (1 - s ^ 2) ^ (α / 2) * f s +
        α * s * ∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ ((α - 2) / 2) := by
  have hα2 : α / 2 ≠ 0 := by positivity
  by_cases h1 : s = 1
  · subst h1; rw [zonalTransform_one hα]; norm_num [Real.zero_rpow hα2]
  · by_cases hm1 : s = -1
    · subst hm1; rw [zonalTransform_neg_one hα]; norm_num [Real.zero_rpow hα2]
    · exact zonalTransform_apply_of_abs_lt_one hα f
        (abs_lt.mpr ⟨lt_of_le_of_ne hs.1 (Ne.symm hm1), lt_of_le_of_ne hs.2 h1⟩)

@[simp]
theorem zonalTransform_apply_zero (α : ℝ) (f : ℝ → ℝ) : zonalTransform α f 0 = f 0 := by
  by_cases hα : α ≤ 0
  · simp [hα]
  · rw [zonalTransform_apply_of_abs_lt_one (lt_of_not_ge hα) f (by norm_num)]; norm_num

/-! ### Integrability, continuity, linearity, evenness, and sup-norm boundedness -/

private lemma one_sub_sq_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-1) 1) : 0 < 1 - t ^ 2 := by
  nlinarith [ht.1, ht.2]

private lemma one_sub_sq_nonneg_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (-1) 1) : 0 ≤ 1 - t ^ 2 := by
  nlinarith [ht.1, ht.2]

private lemma intervalIntegrable_one_sub_sq_rpow_Icc {α : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ ((α - 2) / 2)) volume (-1) 1 := by
  have hexp : -1 < (α - 2) / 2 := by linarith
  have h01 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ ((α - 2) / 2) * (1 + t) ^ ((α - 2) / 2))
      volume 0 1 := by
    have hleft : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ ((α - 2) / 2)) volume 0 1 := by
      simpa using ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        hexp).comp_sub_left 1).symm
    refine hleft.mul_continuousOn (ContinuousOn.rpow_const
      (continuous_const.add continuous_id).continuousOn fun t ht ↦ ?_)
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht; exact Or.inl (by linarith [ht.1])
  have hm10 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ ((α - 2) / 2) * (1 + t) ^ ((α - 2) / 2))
      volume (-1) 0 := by
    have hright : IntervalIntegrable (fun t : ℝ ↦ (1 + t) ^ ((α - 2) / 2)) volume (-1) 0 := by
      simpa [add_comm] using (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        hexp).comp_add_right 1
    refine hright.continuousOn_mul (ContinuousOn.rpow_const
      (continuous_const.sub continuous_id).continuousOn fun t ht ↦ ?_)
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht; exact Or.inl (by linarith [ht.2])
  refine (hm10.trans h01).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1])]

/-- For `α > 0` and any function `f` continuous on `[-1, 1]`, the integrand
`t ↦ f t * (1 - t^2)^((α - 2) / 2)` is interval-integrable on every subinterval of `[-1, 1]`. -/
theorem intervalIntegrable_mul_one_sub_sq_rpow {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) {a b : ℝ} (ha : a ∈ Icc (-1) 1) (hb : b ∈ Icc (-1) 1) :
    IntervalIntegrable (fun t ↦ f t * (1 - t ^ 2) ^ ((α - 2) / 2)) volume a b := by
  have hfull : IntervalIntegrable (fun t ↦ f t * (1 - t ^ 2) ^ ((α - 2) / 2)) volume (-1) 1 := by
    refine (intervalIntegrable_one_sub_sq_rpow_Icc hα).continuousOn_mul ?_
    rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine hfull.mono_set ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact uIcc_subset_Icc ha hb

/-- For `α ≥ 0`, `zonalTransform α` maps functions continuous on `[-1, 1]` to functions continuous
on `[-1, 1]`. -/
theorem continuousOn_zonalTransform {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) : ContinuousOn (zonalTransform α f) (Icc (-1) 1) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simpa using hf
  · have hint := intervalIntegrable_mul_one_sub_sq_rpow hα_pos hf
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    have hprim : ContinuousOn
        (fun s ↦ ∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ ((α - 2) / 2)) (Icc (-1) 1) := by
      have h' := intervalIntegral.continuousOn_primitive_interval' hint
        (by norm_num : (0 : ℝ) ∈ uIcc (-1) 1)
      rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at h'
    have hpow : ContinuousOn (fun s : ℝ ↦ (1 - s ^ 2) ^ (α / 2)) (Icc (-1) 1) :=
      ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
        fun _ _ ↦ Or.inr (by positivity)
    exact ((hpow.mul hf).add ((continuousOn_const.mul continuousOn_id).mul hprim)).congr
      fun s hs ↦ zonalTransform_apply_of_mem_Icc hα_pos f hs

/-- Scalar homogeneity of `zonalTransform α`. -/
theorem zonalTransform_smul (α c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    zonalTransform α (fun t ↦ c * f t) s = c * zonalTransform α f s := by
  by_cases hα : α ≤ 0
  · simp [hα]
  · have hα_pos : 0 < α := lt_of_not_ge hα
    have hint : ∀ b : ℝ, ∫ t in (0 : ℝ)..b, (c * f t) * (1 - t ^ 2) ^ ((α - 2) / 2) =
        c * ∫ t in (0 : ℝ)..b, f t * (1 - t ^ 2) ^ ((α - 2) / 2) := fun b ↦ by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul c _
    by_cases hs : |s| < 1
    · rw [zonalTransform_apply_of_abs_lt_one hα_pos _ hs,
        zonalTransform_apply_of_abs_lt_one hα_pos _ hs, hint]; ring
    · by_cases h1 : 1 ≤ s
      · rw [zonalTransform_of_one_le hα_pos _ h1, zonalTransform_of_one_le hα_pos _ h1, hint]; ring
      · have hm1 : s ≤ -1 := by
          rcases le_or_gt 0 s with h0 | h0
          · rw [abs_of_nonneg h0] at hs; linarith
          · rw [abs_of_neg h0] at hs; linarith
        rw [zonalTransform_of_le_neg_one hα_pos _ hm1, zonalTransform_of_le_neg_one hα_pos _ hm1,
          hint]; ring

/-- Additivity of `zonalTransform α` on functions continuous on `[-1, 1]`. -/
theorem zonalTransform_add {α : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hg : ContinuousOn g (Icc (-1) 1)) (s : ℝ) :
    zonalTransform α (fun t ↦ f t + g t) s = zonalTransform α f s + zonalTransform α g s := by
  by_cases hα : α ≤ 0
  · simp [hα]
  · have hα_pos : 0 < α := lt_of_not_ge hα
    have h0 : (0 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
    have hint : ∀ b ∈ Icc (-1 : ℝ) 1,
        ∫ t in (0 : ℝ)..b, (f t + g t) * (1 - t ^ 2) ^ ((α - 2) / 2) =
          (∫ t in (0 : ℝ)..b, f t * (1 - t ^ 2) ^ ((α - 2) / 2)) +
          (∫ t in (0 : ℝ)..b, g t * (1 - t ^ 2) ^ ((α - 2) / 2)) := fun b hb ↦ by
      simp_rw [add_mul]
      exact intervalIntegral.integral_add
        (intervalIntegrable_mul_one_sub_sq_rpow hα_pos hf h0 hb)
        (intervalIntegrable_mul_one_sub_sq_rpow hα_pos hg h0 hb)
    by_cases hs : |s| < 1
    · rw [zonalTransform_apply_of_abs_lt_one hα_pos _ hs,
        zonalTransform_apply_of_abs_lt_one hα_pos _ hs,
        zonalTransform_apply_of_abs_lt_one hα_pos _ hs,
        hint s ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩]; ring
    · by_cases h1 : 1 ≤ s
      · rw [zonalTransform_of_one_le hα_pos _ h1, zonalTransform_of_one_le hα_pos _ h1,
          zonalTransform_of_one_le hα_pos _ h1, hint 1 ⟨by norm_num, le_rfl⟩]; ring
      · have hm1 : s ≤ -1 := by
          rcases le_or_gt 0 s with h0s | h0s
          · rw [abs_of_nonneg h0s] at hs; linarith
          · rw [abs_of_neg h0s] at hs; linarith
        rw [zonalTransform_of_le_neg_one hα_pos _ hm1, zonalTransform_of_le_neg_one hα_pos _ hm1,
          zonalTransform_of_le_neg_one hα_pos _ hm1, hint (-1) ⟨le_rfl, by norm_num⟩]; ring

/-- `zonalTransform α` preserves evenness on `[-1, 1]`. -/
theorem zonalTransform_neg_of_even {α : ℝ} {f : ℝ → ℝ}
    (heven : ∀ t ∈ Icc (-1) 1, f (-t) = f t) {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    zonalTransform α f (-s) = zonalTransform α f s := by
  by_cases hα : α ≤ 0
  · simp [hα, heven s hs]
  · have hα_pos : 0 < α := lt_of_not_ge hα
    rw [zonalTransform_apply_of_mem_Icc hα_pos f ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      zonalTransform_apply_of_mem_Icc hα_pos f hs]
    have hchg : ∫ t in (0 : ℝ)..(-s), f t * (1 - t ^ 2) ^ ((α - 2) / 2) =
        -∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ ((α - 2) / 2) := by
      have h1 := intervalIntegral.integral_comp_neg
        (fun t ↦ f t * (1 - t ^ 2) ^ ((α - 2) / 2)) (a := (0 : ℝ)) (b := s)
      simp only [neg_zero] at h1
      rw [intervalIntegral.integral_symm (0 : ℝ) (-s)] at h1
      have heq : ∫ t in (0 : ℝ)..s, f (-t) * (1 - (-t) ^ 2) ^ ((α - 2) / 2) =
          ∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ ((α - 2) / 2) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [heven t (uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hs ht), neg_sq]
      linarith
    rw [heven s hs, neg_sq, hchg]; ring

/-- Explicit sup-norm bound for `zonalTransform α` on `[-1, 1]` when `0 < α`. -/
theorem zonalTransform_const_bound {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ t ∈ Icc (-1) 1, |f t| ≤ M) {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    |zonalTransform α f s| ≤
      (1 + α * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ ((α - 2) / 2)) * M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hM 0 ⟨by norm_num, by norm_num⟩)
  have h1s : 0 ≤ 1 - s ^ 2 := one_sub_sq_nonneg_of_mem_Icc hs
  have hkern_sub : ∀ {a b : ℝ}, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 →
      IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ ((α - 2) / 2)) volume a b := fun ha hb ↦ by
    refine (intervalIntegrable_one_sub_sq_rpow_Icc hα).mono_set ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact uIcc_subset_Icc ha hb
  have h0Icc : (0 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  have h1Icc : (1 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, le_rfl⟩
  have hint_pos : ∀ {a b : ℝ}, a ∈ Icc (-1) 1 → b ∈ Icc (-1) 1 → a ≤ b →
      |∫ t in a..b, f t * (1 - t ^ 2) ^ ((α - 2) / 2)| ≤
        M * ∫ t in a..b, (1 - t ^ 2) ^ ((α - 2) / 2) := fun {a b} ha hb hab ↦ by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hab
      (f := fun t ↦ f t * (1 - t ^ 2) ^ ((α - 2) / 2))
      (g := fun t ↦ M * (1 - t ^ 2) ^ ((α - 2) / 2))
      (ae_of_all _ fun t ht ↦ by
        have htIcc : t ∈ Icc (-1) 1 := ⟨le_trans ha.1 ht.1.le, le_trans ht.2 hb.2⟩
        have hr := Real.rpow_nonneg (one_sub_sq_nonneg_of_mem_Icc htIcc) ((α - 2) / 2)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_right (hM t htIcc) hr)
      ((hkern_sub ha hb).const_mul M)
    rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hnorm
  have hint_mono : ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 →
      ∫ t in (0 : ℝ)..c, (1 - t ^ 2) ^ ((α - 2) / 2) ≤
        ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ ((α - 2) / 2) := fun {c} hc ↦ by
    have hcIcc : c ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hkern_sub h0Icc hcIcc) (hkern_sub hcIcc h1Icc)]
    have hnn : 0 ≤ ∫ t in c..1, (1 - t ^ 2) ^ ((α - 2) / 2) :=
      intervalIntegral.integral_nonneg hc.2 fun t ht ↦
        Real.rpow_nonneg (one_sub_sq_nonneg_of_mem_Icc ⟨by linarith [hc.1, ht.1], ht.2⟩) _
    linarith
  have hint_le : |∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ ((α - 2) / 2)| ≤
      M * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ ((α - 2) / 2) := by
    rcases le_or_gt 0 s with hs0 | hs0
    · exact le_trans (hint_pos h0Icc hs hs0)
        (mul_le_mul_of_nonneg_left (hint_mono ⟨hs0, hs.2⟩) hM0)
    · rw [intervalIntegral.integral_symm s 0, abs_neg]
      calc
        |∫ t in s..(0 : ℝ), f t * (1 - t ^ 2) ^ ((α - 2) / 2)|
            ≤ M * ∫ t in s..(0 : ℝ), (1 - t ^ 2) ^ ((α - 2) / 2) := hint_pos hs h0Icc hs0.le
        _ = M * ∫ t in (0 : ℝ)..(-s), (1 - t ^ 2) ^ ((α - 2) / 2) := by
          congr 1
          have hcomp := intervalIntegral.integral_comp_neg
            (fun t : ℝ ↦ (1 - t ^ 2) ^ ((α - 2) / 2)) (a := (0 : ℝ)) (b := -s)
          simp only [neg_zero, neg_neg, neg_sq] at hcomp; exact hcomp.symm
        _ ≤ M * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ ((α - 2) / 2) :=
          mul_le_mul_of_nonneg_left (hint_mono ⟨by linarith, by linarith [hs.1]⟩) hM0
  rw [zonalTransform_apply_of_mem_Icc hα f hs]
  calc
    |(1 - s ^ 2) ^ (α / 2) * f s +
        α * s * ∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ ((α - 2) / 2)|
        ≤ |(1 - s ^ 2) ^ (α / 2) * f s| +
          |α * s * ∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ ((α - 2) / 2)| := abs_add_le _ _
    _ = (1 - s ^ 2) ^ (α / 2) * |f s| +
          α * |s| * |∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ ((α - 2) / 2)| := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h1s _), abs_mul, abs_mul, abs_of_pos hα]
    _ ≤ 1 * M + α * 1 * (M * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ ((α - 2) / 2)) :=
        add_le_add
          (mul_le_mul (Real.rpow_le_one h1s (by nlinarith) (by positivity))
            (hM s hs) (abs_nonneg _) zero_le_one)
          (mul_le_mul (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hα.le) hint_le (abs_nonneg _)
            (by positivity))
    _ = (1 + α * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ ((α - 2) / 2)) * M := by ring

/-! ### Exact first and second derivatives on `(-1, 1)` -/

private lemma hasDerivAt_one_sub_sq_rpow {α s : ℝ} (hs : s ∈ Ioo (-1) 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (α / 2))
      (-α * s * (1 - s ^ 2) ^ ((α - 2) / 2)) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * s) s := by
    simpa [neg_mul] using ((hasDerivAt_id s).pow 2).const_sub (1 : ℝ)
  convert h1.rpow_const (p := α / 2) (Or.inl (one_sub_sq_pos_of_mem_Ioo hs).ne') using 1
  rw [show α / 2 - 1 = (α - 2) / 2 by ring]; ring

private lemma hasDerivAt_zonalIntegral {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) {s : ℝ} (hs : s ∈ Ioo (-1) 1) :
    HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, f t * (1 - t ^ 2) ^ ((α - 2) / 2))
      (f s * (1 - s ^ 2) ^ ((α - 2) / 2)) s := by
  have h0Icc : (0 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hcontOn : ContinuousOn (fun t ↦ f t * (1 - t ^ 2) ^ ((α - 2) / 2)) (Ioo (-1) 1) :=
    (hf.mono Ioo_subset_Icc_self).mul
      (ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
        fun t ht ↦ Or.inl (one_sub_sq_pos_of_mem_Ioo ht).ne')
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_mul_one_sub_sq_rpow hα hf h0Icc (Ioo_subset_Icc_self hs))
    (hcontOn.stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hcontOn.continuousAt (isOpen_Ioo.mem_nhds hs))

/-- Exact first derivative of `zonalTransform α f` on `(-1, 1)`. -/
theorem hasDerivAt_zonalTransform {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {s : ℝ} (hs : s ∈ Ioo (-1) 1) :
    HasDerivAt (zonalTransform α f)
      ((1 - s ^ 2) ^ (α / 2) * deriv f s +
        α * ∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ ((α - 2) / 2)) s := by
  have hsum := ((hasDerivAt_one_sub_sq_rpow (α := α) hs).mul
    (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt).add
    (((hasDerivAt_id s).const_mul α).mul
      (hasDerivAt_zonalIntegral hα hf.continuous.continuousOn hs))
  have hev : zonalTransform α f =ᶠ[𝓝 s] fun x ↦
      (1 - x ^ 2) ^ (α / 2) * f x +
        α * x * ∫ t in (0 : ℝ)..x, f t * (1 - t ^ 2) ^ ((α - 2) / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    exact zonalTransform_apply_of_mem_Icc hα f (Ioo_subset_Icc_self hx)
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_; simp only [id_eq]; ring

/-- Cancellation identity `T_α f(s) - s (T_α f)'(s) = (1 - s^2)^(α/2) (f(s) - s f'(s))` on
`(-1, 1)`. -/
theorem zonalTransform_sub_mul_deriv {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {s : ℝ} (hs : s ∈ Ioo (-1) 1) :
    zonalTransform α f s - s * deriv (zonalTransform α f) s =
      (1 - s ^ 2) ^ (α / 2) * (f s - s * deriv f s) := by
  rw [(hasDerivAt_zonalTransform hα hf hs).deriv,
    zonalTransform_apply_of_mem_Icc hα f (Ioo_subset_Icc_self hs)]
  ring

/-- Exact second derivative of `zonalTransform α f` on `(-1, 1)`. -/
theorem hasDerivAt_deriv_zonalTransform {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {s : ℝ} (hs : s ∈ Ioo (-1) 1) :
    HasDerivAt (deriv (zonalTransform α f))
      ((1 - s ^ 2) ^ ((α - 2) / 2) *
        (α * (f s - s * deriv f s) + (1 - s ^ 2) * deriv (deriv f) s)) s := by
  have hdf_c1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ (1 + 1) f)).2.2
  have hsum := ((hasDerivAt_one_sub_sq_rpow (α := α) hs).mul
    (hdf_c1.differentiable (by norm_num)).differentiableAt.hasDerivAt).add
    ((hasDerivAt_zonalIntegral hα hf.continuous.continuousOn hs).const_mul α)
  have hev : deriv (zonalTransform α f) =ᶠ[𝓝 s] fun x ↦
      (1 - x ^ 2) ^ (α / 2) * deriv f x +
        α * ∫ t in (0 : ℝ)..x, f t * (1 - t ^ 2) ^ ((α - 2) / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    exact (hasDerivAt_zonalTransform hα hf hx).deriv
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  have hrpow : (1 - s ^ 2) ^ (α / 2) = (1 - s ^ 2) ^ ((α - 2) / 2) * (1 - s ^ 2) := by
    conv_lhs => rw [show α / 2 = (α - 2) / 2 + 1 by ring]
    rw [Real.rpow_add (one_sub_sq_pos_of_mem_Ioo hs), Real.rpow_one]
  rw [hrpow]; ring

/-- `zonalTransform α f` is $C^2$ on `(-1, 1)` whenever `α > 0` and `f` is $C^2$. -/
theorem contDiffOn_zonalTransform {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiffOn ℝ 2 (zonalTransform α f) (Ioo (-1) 1) := by
  have hdf_c1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ (1 + 1) f)).2.2
  have hcont2 : ContinuousOn (deriv (deriv (zonalTransform α f))) (Ioo (-1) 1) := by
    refine ((ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
        fun s hs ↦ Or.inl (one_sub_sq_pos_of_mem_Ioo hs).ne').mul
      ((continuous_const.mul (hf.continuous.sub (continuous_id.mul hdf_c1.continuous))).add
        ((continuous_const.sub (continuous_pow 2)).mul
          (contDiff_one_iff_deriv.mp hdf_c1).2)).continuousOn).congr
      fun s hs ↦ (hasDerivAt_deriv_zonalTransform hα hf hs).deriv
  have hc1_deriv : ContDiffOn ℝ 1 (deriv (zonalTransform α f)) (Ioo (-1) 1) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun s hs ↦
        (hasDerivAt_deriv_zonalTransform hα hf hs).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr hcont2⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun s hs ↦ (hasDerivAt_zonalTransform hα hf hs).differentiableAt.differentiableWithinAt,
    by simp, hc1_deriv⟩

/-! ### Positively 1-homogeneous zonal extension and tangential Hessian -/

section ZonalHomog

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positively $1$-homogeneous zonal extension of a profile $g : \mathbb{R} \to \mathbb{R}$ with
respect to a pole $u$: $x \mapsto \|x\| \, g(\langle u, x \rangle / \|x\|)$. -/
def zonalHomogExt (g : ℝ → ℝ) (u x : E) : ℝ :=
  ‖x‖ * g (⟪u, x⟫ / ‖x‖)

theorem zonalHomogExt_def (g : ℝ → ℝ) (u x : E) :
    zonalHomogExt g u x = ‖x‖ * g (⟪u, x⟫ / ‖x‖) := (rfl)

@[simp]
theorem zonalHomogExt_zero_right (g : ℝ → ℝ) (u : E) : zonalHomogExt g u 0 = 0 := by
  simp [zonalHomogExt]

theorem zonalHomogExt_apply_of_norm_eq_one (g : ℝ → ℝ) (u : E) {v : E} (hv : ‖v‖ = 1) :
    zonalHomogExt g u v = g ⟪u, v⟫ := by
  simp [zonalHomogExt, hv]

/-- `zonalHomogExt g u` is positively $1$-homogeneous. -/
theorem zonalHomogExt_smul (g : ℝ → ℝ) (u x : E) {c : ℝ} (hc : 0 ≤ c) :
    zonalHomogExt g u (c • x) = c * zonalHomogExt g u x := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [zonalHomogExt]
  · by_cases hx : x = 0
    · simp [hx, zonalHomogExt]
    · have hnorm : ‖c • x‖ = c * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      rw [zonalHomogExt, zonalHomogExt, hnorm, inner_smul_right,
        mul_div_mul_left _ _ hc_pos.ne', mul_assoc]

private lemma hasFDerivAt_norm_ne_zero {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ x at hcomp
  rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
  convert hcomp using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

private lemma hasFDerivAt_unitVec {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖⁻¹ • y)
      (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ E -
        (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x))) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsm := ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x
    (hasFDerivAt_norm_ne_zero hx)).smul (hasFDerivAt_id x)
  change HasFDerivAt (fun y : E ↦ ‖y‖⁻¹ • y) _ x at hsm
  convert hsm using 1
  ext v
  change ‖x‖⁻¹ • (v - ⟪‖x‖⁻¹ • x, v⟫ • (‖x‖⁻¹ • x)) =
    ‖x‖⁻¹ • v + (-(‖x‖ ^ 2)⁻¹ * (‖x‖⁻¹ * ⟪x, v⟫)) • x
  simp only [real_inner_smul_left, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]; congr 2; field_simp [hpos.ne']

private lemma hasFDerivAt_zonalCoord (u : E) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ⟪u, y⟫ / ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ (u - (⟪u, x⟫ / ‖x‖) • (‖x‖⁻¹ • x))) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmul := (innerSL ℝ u).hasFDerivAt.mul
    ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x (hasFDerivAt_norm_ne_zero hx))
  change HasFDerivAt (fun y : E ↦ ⟪u, y⟫ * ‖y‖⁻¹) _ x at hmul
  simp_rw [← div_eq_mul_inv] at hmul
  convert hmul using 1
  ext v
  change ‖x‖⁻¹ * ⟪u - (⟪u, x⟫ / ‖x‖) • (‖x‖⁻¹ • x), v⟫ =
    ⟪u, x⟫ * (-(‖x‖ ^ 2)⁻¹ * (‖x‖⁻¹ * ⟪x, v⟫)) + ‖x‖⁻¹ * ⟪u, v⟫
  simp only [inner_sub_left, real_inner_smul_left]
  field_simp [hpos.ne']; ring

/-- Fréchet derivative of `zonalHomogExt g u` at any nonzero `x` where `g` is differentiable at
`⟪u, x⟫ / ‖x‖`. -/
theorem hasFDerivAt_zonalHomogExt {g : ℝ → ℝ} {g' : ℝ} (u : E) {x : E} (hx : x ≠ 0)
    (hg : HasDerivAt g g' (⟪u, x⟫ / ‖x‖)) :
    HasFDerivAt (zonalHomogExt g u)
      (innerSL ℝ ((g (⟪u, x⟫ / ‖x‖) - (⟪u, x⟫ / ‖x‖) * g') • (‖x‖⁻¹ • x) + g' • u)) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmul := (hasFDerivAt_norm_ne_zero hx).mul
    (hg.comp_hasFDerivAt x (hasFDerivAt_zonalCoord u hx))
  change HasFDerivAt (zonalHomogExt g u) _ x at hmul
  convert hmul using 1
  ext v
  change ⟪(g (⟪u, x⟫ / ‖x‖) - ⟪u, x⟫ / ‖x‖ * g') • (‖x‖⁻¹ • x) + g' • u, v⟫ =
    ‖x‖ * (g' * (‖x‖⁻¹ * ⟪u - (⟪u, x⟫ / ‖x‖) • (‖x‖⁻¹ • x), v⟫)) +
      g (⟪u, x⟫ / ‖x‖) * (‖x‖⁻¹ * ⟪x, v⟫)
  simp only [inner_add_left, real_inner_smul_left, inner_sub_left]
  field_simp [hpos.ne']; ring

/-- Exact gradient of `zonalHomogExt g u` at any nonzero `x` where `g` is differentiable at
`⟪u, x⟫ / ‖x‖`. -/
theorem gradient_zonalHomogExt [CompleteSpace E] {g : ℝ → ℝ} (u : E) {x : E} (hx : x ≠ 0)
    (hg : DifferentiableAt ℝ g (⟪u, x⟫ / ‖x‖)) :
    gradient (zonalHomogExt g u) x =
      (g (⟪u, x⟫ / ‖x‖) - (⟪u, x⟫ / ‖x‖) * deriv g (⟪u, x⟫ / ‖x‖)) • (‖x‖⁻¹ • x) +
        deriv g (⟪u, x⟫ / ‖x‖) • u := by
  have hgrad : HasGradientAt (zonalHomogExt g u)
      ((g (⟪u, x⟫ / ‖x‖) - (⟪u, x⟫ / ‖x‖) * deriv g (⟪u, x⟫ / ‖x‖)) • (‖x‖⁻¹ • x) +
        deriv g (⟪u, x⟫ / ‖x‖) • u) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_zonalHomogExt u hx hg.hasDerivAt using 1
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  exact hgrad.gradient

private lemma hasFDerivAt_zonalGradModel {g : ℝ → ℝ} (u : E) {x : E} (hx : x ≠ 0)
    (hg : HasDerivAt g (deriv g (⟪u, x⟫ / ‖x‖)) (⟪u, x⟫ / ‖x‖))
    (hg2 : HasDerivAt (deriv g) (deriv (deriv g) (⟪u, x⟫ / ‖x‖)) (⟪u, x⟫ / ‖x‖)) :
    HasFDerivAt
      (fun y : E ↦
        (g (⟪u, y⟫ / ‖y‖) - (⟪u, y⟫ / ‖y‖) * deriv g (⟪u, y⟫ / ‖y‖)) • (‖y‖⁻¹ • y) +
          deriv g (⟪u, y⟫ / ‖y‖) • u)
      (‖x‖⁻¹ •
        ((g (⟪u, x⟫ / ‖x‖) - (⟪u, x⟫ / ‖x‖) * deriv g (⟪u, x⟫ / ‖x‖)) •
            (ContinuousLinearMap.id ℝ E - (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x)) +
          deriv (deriv g) (⟪u, x⟫ / ‖x‖) •
            (innerSL ℝ (u - (⟪u, x⟫ / ‖x‖) • (‖x‖⁻¹ • x))).smulRight
              (u - (⟪u, x⟫ / ‖x‖) • (‖x‖⁻¹ • x)))) x := by
  set s := ⟪u, x⟫ / ‖x‖
  set xhat := ‖x‖⁻¹ • x
  set w := u - s • xhat
  have hA : HasDerivAt (fun t : ℝ ↦ g t - t * deriv g t) (-s * deriv (deriv g) s) s := by
    refine (hg.sub ((hasDerivAt_id s).mul hg2)).congr_deriv ?_; simp only [id_eq]; ring
  have hs_fd := hasFDerivAt_zonalCoord u hx
  have hsum := ((hA.comp_hasFDerivAt x hs_fd).smul (hasFDerivAt_unitVec hx)).add
    ((hg2.comp_hasFDerivAt x hs_fd).smul (hasFDerivAt_const u x))
  change HasFDerivAt
    (fun y : E ↦
      (g (⟪u, y⟫ / ‖y‖) - (⟪u, y⟫ / ‖y‖) * deriv g (⟪u, y⟫ / ‖y‖)) • (‖y‖⁻¹ • y) +
        deriv g (⟪u, y⟫ / ‖y‖) • u) _ x at hsum
  convert hsum using 1
  ext v
  change ‖x‖⁻¹ • ((g s - s * deriv g s) • (v - ⟪xhat, v⟫ • xhat) +
      deriv (deriv g) s • (⟪w, v⟫ • w)) =
    ((g s - s * deriv g s) • (‖x‖⁻¹ • (v - ⟪xhat, v⟫ • xhat)) +
      ((-s * deriv (deriv g) s) * (‖x‖⁻¹ * ⟪w, v⟫)) • xhat) +
    (deriv g s • (0 : E) + (deriv (deriv g) s * (‖x‖⁻¹ * ⟪w, v⟫)) • u)
  simp only [smul_zero, zero_add, w]; module

/-- Exact Fréchet derivative of `gradient (zonalHomogExt g u)` (the Hessian operator) at any
nonzero point `x` where `g` is $C^2$ near `⟪u, x⟫ / ‖x‖`. -/
theorem hasFDerivAt_gradient_zonalHomogExt [CompleteSpace E] {g : ℝ → ℝ} (u : E) {x : E}
    (hx : x ≠ 0) (hg : ContDiffAt ℝ 2 g (⟪u, x⟫ / ‖x‖)) :
    HasFDerivAt (gradient (zonalHomogExt g u))
      (‖x‖⁻¹ •
        ((g (⟪u, x⟫ / ‖x‖) - (⟪u, x⟫ / ‖x‖) * deriv g (⟪u, x⟫ / ‖x‖)) •
            (ContinuousLinearMap.id ℝ E - (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x)) +
          deriv (deriv g) (⟪u, x⟫ / ‖x‖) •
            (innerSL ℝ (u - (⟪u, x⟫ / ‖x‖) • (‖x‖⁻¹ • x))).smulRight
              (u - (⟪u, x⟫ / ‖x‖) • (‖x‖⁻¹ • x)))) x := by
  obtain ⟨U, hU_sub, hU_open, hsU⟩ := _root_.mem_nhds_iff.mp (hg.eventually (by norm_num))
  have hU_c2 : ContDiffOn ℝ 2 g U := fun y hy ↦ (hU_sub hy).contDiffWithinAt
  have hU_dc1 : ContDiffOn ℝ 1 (deriv g) U := hU_c2.deriv_of_isOpen hU_open (by norm_num)
  have hg1 := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hg2 := ((hU_dc1.differentiableOn (by norm_num)).differentiableAt
    (hU_open.mem_nhds hsU)).hasDerivAt
  have hev : gradient (zonalHomogExt g u) =ᶠ[𝓝 x] fun y : E ↦
      (g (⟪u, y⟫ / ‖y‖) - (⟪u, y⟫ / ‖y‖) * deriv g (⟪u, y⟫ / ‖y‖)) • (‖y‖⁻¹ • y) +
        deriv g (⟪u, y⟫ / ‖y‖) • u := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx,
      (hasFDerivAt_zonalCoord u hx).continuousAt.eventually (hg.eventually (by norm_num))]
      with y hy hy_c2
    exact gradient_zonalHomogExt u hy (hy_c2.differentiableAt (by norm_num))
  exact (hasFDerivAt_zonalGradModel u hx hg1 hg2).congr_of_eventuallyEq hev

/-- Radial kernel of the Hessian of `zonalHomogExt g u`: the Hessian annihilates the unit vector
`v` itself. -/
theorem fderiv_gradient_zonalHomogExt_apply_self [CompleteSpace E] {g : ℝ → ℝ} (u : E) {v : E}
    (hv : ‖v‖ = 1) (hg : ContDiffAt ℝ 2 g ⟪u, v⟫) :
    fderiv ℝ (gradient (zonalHomogExt g u)) v v = 0 := by
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  rw [(hasFDerivAt_gradient_zonalHomogExt u hv0 (by simpa [hv] using hg)).fderiv]
  simp [hv, real_inner_comm v u]

/-- Azimuthal eigenvalue of the tangential Hessian of `zonalHomogExt g u` at `v ∈ S(0, 1)`:
on `{u, v}ᗮ`, the Hessian acts as scalar multiplication by `g s - s * g'(s)` where `s = ⟪u, v⟫`. -/
theorem fderiv_gradient_zonalHomogExt_apply_orth [CompleteSpace E] {g : ℝ → ℝ} {u v w : E}
    (hv : ‖v‖ = 1) (hg : ContDiffAt ℝ 2 g ⟪u, v⟫) (hwu : ⟪u, w⟫ = 0) (hwv : ⟪v, w⟫ = 0) :
    fderiv ℝ (gradient (zonalHomogExt g u)) v w =
      (g ⟪u, v⟫ - ⟪u, v⟫ * deriv g ⟪u, v⟫) • w := by
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  rw [(hasFDerivAt_gradient_zonalHomogExt u hv0 (by simpa [hv] using hg)).fderiv]
  simp [hv, hwu, hwv]

/-- Meridional eigenvalue of the tangential Hessian of `zonalHomogExt g u` at `v ∈ S(0, 1)` with
`|⟪u, v⟫| < 1`: along the unit meridian vector `e_θ = (√(1 - s^2))⁻¹ • (u - s • v)`, the Hessian
acts as scalar multiplication by `g s - s * g'(s) + (1 - s^2) * g''(s)`. -/
theorem fderiv_gradient_zonalHomogExt_apply_meridian [CompleteSpace E] {g : ℝ → ℝ} {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hs : |⟪u, v⟫| < 1) (hg : ContDiffAt ℝ 2 g ⟪u, v⟫) :
    let s := ⟪u, v⟫
    let eθ := (√(1 - s ^ 2))⁻¹ • (u - s • v)
    fderiv ℝ (gradient (zonalHomogExt g u)) v eθ =
      (g s - s * deriv g s + (1 - s ^ 2) * deriv (deriv g) s) • eθ := by
  intro s eθ
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  have h1s_pos : 0 < 1 - s ^ 2 := one_sub_sq_pos_of_mem_Ioo (abs_lt.mp hs)
  have hsqrt_ne : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1s_pos).ne'
  rw [(hasFDerivAt_gradient_zonalHomogExt u hv0 (by simpa [hv] using hg)).fderiv]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvu : ⟪v, u⟫ = s := real_inner_comm u v
  have hv_w : ⟪v, u - s • v⟫ = 0 := by rw [inner_sub_right, inner_smul_right, hvv, hvu]; ring
  have hw_w : ⟪u - s • v, u - s • v⟫ = 1 - s ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, huu, hvv, hvu]; simp only [conj_trivial]; ring
  have hv_e : ⟪v, eθ⟫ = 0 := by simp [eθ, inner_smul_right, hv_w]
  have hmul_sq : (√(1 - s ^ 2))⁻¹ * (1 - s ^ 2) = √(1 - s ^ 2) := by
    calc
      (√(1 - s ^ 2))⁻¹ * (1 - s ^ 2)
          = (√(1 - s ^ 2))⁻¹ * (√(1 - s ^ 2) * √(1 - s ^ 2)) := by
            rw [Real.mul_self_sqrt h1s_pos.le]
      _ = √(1 - s ^ 2) := by field_simp [hsqrt_ne]
  have hw_e : ⟪u - s • v, eθ⟫ = √(1 - s ^ 2) := by simp only [eθ, inner_smul_right, hw_w, hmul_sq]
  have hre : √(1 - s ^ 2) • (u - s • v) = (1 - s ^ 2) • eθ := by
    simp only [eθ, smul_smul]; congr 1; rw [mul_comm, hmul_sq]
  change ‖v‖⁻¹ • ((g (s / ‖v‖) - s / ‖v‖ * deriv g (s / ‖v‖)) •
      (eθ - ⟪‖v‖⁻¹ • v, eθ⟫ • (‖v‖⁻¹ • v)) +
    deriv (deriv g) (s / ‖v‖) •
      (⟪u - (s / ‖v‖) • (‖v‖⁻¹ • v), eθ⟫ • (u - (s / ‖v‖) • (‖v‖⁻¹ • v)))) = _
  rw [hv, div_one, inv_one, one_smul, one_smul, hv_e, zero_smul, sub_zero, hw_e, hre,
    smul_smul (deriv (deriv g) s), ← add_smul]
  congr 1; ring

/-! ### Full $C^2(\{0\}^c)$ regularity of `zonalHomogExt (zonalTransform m f) u` across the poles -/

private lemma hasFDerivAt_of_punctured_line {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E → W} {L : E → E →L[ℝ] W} {u x₀ : E} {U : Set E}
    (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hx₀_line : x₀ ∈ Submodule.span ℝ ({u} : Set E))
    (hF_cont : ContinuousOn F U) (hL_cont : ContinuousAt L x₀)
    (hF_diff : ∀ x ∈ U, x ∉ Submodule.span ℝ ({u} : Set E) → HasFDerivAt F (L x) x)
    (hF_line : ∀ h ∈ Submodule.span ℝ ({u} : Set E), x₀ + h ∈ U → F (x₀ + h) - F x₀ = L x₀ h) :
    HasFDerivAt F (L x₀) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.continuousAt_iff.mp hL_cont c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hδ₁_pos hδ₂_pos)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hhU : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • h ∈ U := fun t ht ↦ hball₁ <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h))
      (lt_of_lt_of_le hh (min_le_left _ _))
  by_cases hh_line : h ∈ Submodule.span ℝ ({u} : Set E)
  · rw [hF_line h hh_line (by simpa using hhU 1 ⟨zero_le_one, le_rfl⟩), sub_self, norm_zero]
    exact mul_nonneg hc.le (norm_nonneg h)
  · set ψ : ℝ → W := fun t ↦ F (x₀ + t • h) - t • L x₀ h
    have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
      (hF_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        hhU).sub (continuous_id.smul continuous_const).continuousOn
    have hψ_deriv : ∀ t ∈ Ioc (0 : ℝ) 1,
        HasDerivAt ψ ((L (x₀ + t • h) - L x₀) h) t ∧
          ‖(L (x₀ + t • h) - L x₀) h‖ ≤ c * ‖h‖ := fun t ht ↦ by
      have hnot : x₀ + t • h ∉ Submodule.span ℝ ({u} : Set E) := fun hmem ↦ by
        have hth : t • h ∈ Submodule.span ℝ ({u} : Set E) := by
          simpa using Submodule.sub_mem _ hmem hx₀_line
        have hh' := Submodule.smul_mem _ t⁻¹ hth
        rw [smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul] at hh'; exact hh_line hh'
      have hpath : HasDerivAt (fun τ : ℝ ↦ x₀ + τ • h) h t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const h).const_add x₀
      have hF_t := (hF_diff (x₀ + t • h) (hhU t (Ioc_subset_Icc_self ht)) hnot).comp_hasDerivAt t
        hpath
      refine ⟨hF_t.sub (by simpa using (hasDerivAt_id t).smul_const (L x₀ h)), ?_⟩
      have hdist : dist (x₀ + t • h) x₀ < δ₂ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h))
          (lt_of_lt_of_le hh (min_le_right _ _))
      exact le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hball₂ hdist).le)
          (norm_nonneg h))
    have hbound_eps : ∀ ε ∈ Ioo (0 : ℝ) 1, ‖ψ 1 - ψ ε‖ ≤ (c * ‖h‖) * (1 - ε) := fun ε hε ↦
      norm_image_sub_le_of_norm_deriv_le_segment'
        (f := ψ) (f' := fun t ↦ (L (x₀ + t • h) - L x₀) h) (a := ε) (b := 1) (C := c * ‖h‖)
        (fun t ht ↦ (hψ_deriv t ⟨lt_of_lt_of_le hε.1 ht.1, ht.2⟩).1.hasDerivWithinAt)
        (fun t ht ↦ (hψ_deriv t ⟨lt_of_lt_of_le hε.1 ht.1, ht.2.le⟩).2) 1 ⟨hε.2.le, le_rfl⟩
    have htend_lhs : Tendsto (fun ε : ℝ ↦ ‖ψ 1 - ψ ε‖) (𝓝[>] 0) (𝓝 ‖ψ 1 - ψ 0‖) :=
      (tendsto_const_nhds.sub
        (((hψ_cont 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT zero_lt_one)))).norm
    have htend_rhs : Tendsto (fun ε : ℝ ↦ (c * ‖h‖) * (1 - ε)) (𝓝[>] 0) (𝓝 (c * ‖h‖)) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
        (continuous_id.continuousWithinAt : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).const_mul (c * ‖h‖))
    have hle := le_of_tendsto_of_tendsto htend_lhs htend_rhs
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hbound_eps)
    simpa [ψ, sub_right_comm] using hle

private lemma zonalCoord_mem_Icc {u x : E} (hu : ‖u‖ = 1) (hx : x ≠ 0) :
    ⟪u, x⟫ / ‖x‖ ∈ Icc (-1) 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hpos, div_le_one hpos]
  exact le_trans (abs_real_inner_le_norm u x) (by rw [hu, one_mul])

private lemma norm_sub_zonalCoord_smul_sq {u x : E} (hu : ‖u‖ = 1) (hx : x ≠ 0) :
    ‖u - (⟪u, x⟫ / ‖x‖) • (‖x‖⁻¹ • x)‖ ^ 2 = 1 - (⟪u, x⟫ / ‖x‖) ^ 2 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxhat : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  rw [norm_sub_sq_real, hu, norm_smul, hxhat, Real.norm_eq_abs, mul_one, sq_abs,
    inner_smul_right, inner_smul_right, div_eq_inv_mul]; ring

private lemma abs_zonalCoord_lt_one_of_not_mem_span {u x : E} (hu : ‖u‖ = 1) (hx : x ≠ 0)
    (hnot : x ∉ Submodule.span ℝ ({u} : Set E)) : |⟪u, x⟫ / ‖x‖| < 1 := by
  set s := ⟪u, x⟫ / ‖x‖
  refine lt_of_le_of_ne (abs_le.mpr (zonalCoord_mem_Icc hu hx)) fun heq ↦ hnot ?_
  have hsq := norm_sub_zonalCoord_smul_sq hu hx
  rw [show 1 - s ^ 2 = 0 by rw [← sq_abs, heq]; norm_num] at hsq
  have hvec : u = s • (‖x‖⁻¹ • x) := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hsne : s ≠ 0 := fun h0 ↦ by simp [h0] at heq
  have hx_eq : x = (‖x‖ * s⁻¹) • u := by
    rw [hvec, smul_smul, smul_smul]
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [show ‖x‖ * s⁻¹ * s * ‖x‖⁻¹ = 1 by field_simp [hpos.ne', hsne], one_smul]
  rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton u))

private lemma zonalCoord_smul_unit {u : E} (hu : ‖u‖ = 1) {c : ℝ} (hc : c ≠ 0) :
    ⟪u, c • u⟫ / ‖c • u‖ = if 0 < c then 1 else -1 := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  rw [inner_smul_right, huu, mul_one, norm_smul, hu, mul_one, Real.norm_eq_abs]
  split_ifs with hpos
  · rw [abs_of_pos hpos, div_self hpos.ne']
  · have hneg : c < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hc
    rw [abs_of_neg hneg, div_neg, div_self hneg.ne]

private def zonalGradModel (m : ℕ) (f : ℝ → ℝ) (u x : E) : E :=
  let s := ⟪u, x⟫ / ‖x‖
  ((1 - s ^ 2) ^ ((m : ℝ) / 2) * (f s - s * deriv f s)) • (‖x‖⁻¹ • x) +
    ((1 - s ^ 2) ^ ((m : ℝ) / 2) * deriv f s +
      (m : ℝ) * ∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2)) • u

private def zonalHessModel (m : ℕ) (f : ℝ → ℝ) (u x : E) : E →L[ℝ] E :=
  let s := ⟪u, x⟫ / ‖x‖
  let xhat := ‖x‖⁻¹ • x
  let w := u - s • xhat
  ‖x‖⁻¹ •
    (((1 - s ^ 2) ^ ((m : ℝ) / 2) * (f s - s * deriv f s)) •
        (ContinuousLinearMap.id ℝ E - (innerSL ℝ xhat).smulRight xhat) +
      ((1 - s ^ 2) ^ (((m : ℝ) - 2) / 2) *
          ((m : ℝ) * (f s - s * deriv f s) + (1 - s ^ 2) * deriv (deriv f) s)) •
        (innerSL ℝ w).smulRight w)

private lemma continuousOn_zonalCoord (u : E) :
    ContinuousOn (fun x : E ↦ ⟪u, x⟫ / ‖x‖) ({0}ᶜ) :=
  (innerSL ℝ u).continuous.continuousOn.div continuous_norm.continuousOn
    fun _ hx ↦ norm_ne_zero_iff.mpr hx

private lemma continuousOn_unitVec : ContinuousOn (fun x : E ↦ ‖x‖⁻¹ • x) ({0}ᶜ) :=
  (continuous_norm.continuousOn.inv₀ fun _ hx ↦ norm_ne_zero_iff.mpr hx).smul continuousOn_id

private lemma ball_smul_subset_compl_zero {u : E} (hu : ‖u‖ = 1) {c : ℝ} :
    Metric.ball (c • u) |c| ⊆ ({0}ᶜ : Set E) := fun y hy h0 ↦ by
  rw [h0, Metric.mem_ball, dist_zero_left, norm_smul, hu, mul_one, Real.norm_eq_abs] at hy
  exact lt_irrefl _ hy

private lemma zonalCoord_add_smul_eq {u : E} (hu : ‖u‖ = 1) {c t : ℝ} (hc : c ≠ 0)
    (ht : c • u + t • u ∈ Metric.ball (c • u) |c|) :
    ⟪u, c • u⟫ / ‖c • u‖ = (if 0 < c then 1 else -1) ∧
      ⟪u, (c + t) • u⟫ / ‖(c + t) • u‖ = (if 0 < c then 1 else -1) ∧
      (0 < c → 0 < c + t) ∧ (c < 0 → c + t < 0) := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
    Real.norm_eq_abs] at ht
  have hpos : 0 < c → 0 < c + t := fun h ↦ by rw [abs_of_pos h] at ht; linarith [(abs_lt.mp ht).1]
  have hneg : c < 0 → c + t < 0 := fun h ↦ by rw [abs_of_neg h] at ht; linarith [(abs_lt.mp ht).2]
  refine ⟨zonalCoord_smul_unit hu hc, ?_, hpos, hneg⟩
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rw [zonalCoord_smul_unit hu (hneg hc_neg).ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h (hneg hc_neg).not_gt,
      ite_eq_right_iff.mpr fun h ↦ absurd h hc_neg.not_gt]
  · rw [zonalCoord_smul_unit hu (hpos hc_pos).ne',
      ite_eq_left_iff.mpr fun h ↦ absurd (hpos hc_pos) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hc_pos h]

private lemma continuousOn_zonalGradModel {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {u : E} (hu : ‖u‖ = 1) : ContinuousOn (zonalGradModel m f u) ({0}ᶜ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm2_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hs_maps : MapsTo (fun x : E ↦ ⟪u, x⟫ / ‖x‖) ({0}ᶜ) (Icc (-1) 1) :=
    fun _ hx ↦ zonalCoord_mem_Icc hu hx
  have hpow : ContinuousOn (fun s : ℝ ↦ (1 - s ^ 2) ^ ((m : ℝ) / 2)) (Icc (-1) 1) :=
    ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
      fun _ _ ↦ Or.inr hm2_pos.le
  have hprim : ContinuousOn
      (fun s ↦ ∫ t in (0 : ℝ)..s, f t * (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2)) (Icc (-1) 1) := by
    have h' := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_mul_one_sub_sq_rpow hm_pos hf.continuous.continuousOn
        ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩)
      (by norm_num : (0 : ℝ) ∈ uIcc (-1) 1)
    rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at h'
  exact (((hpow.mul (hf.continuous.sub (continuous_id.mul hdf_cont)).continuousOn).comp
      (continuousOn_zonalCoord u) hs_maps).smul continuousOn_unitVec).add
    ((((hpow.mul hdf_cont.continuousOn).add (continuousOn_const.mul hprim)).comp
      (continuousOn_zonalCoord u) hs_maps).smul continuousOn_const)

private lemma continuousOn_zonalHessModel {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {u : E} (hu : ‖u‖ = 1) : ContinuousOn (zonalHessModel m f u) ({0}ᶜ) := by
  have hm2_pos : (0 : ℝ) < (m : ℝ) / 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    positivity
  have hdf_c1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ (1 + 1) f)).2.2
  set C : ℝ → ℝ := fun s ↦ (m : ℝ) * (f s - s * deriv f s) + (1 - s ^ 2) * deriv (deriv f) s
  have hC_cont : Continuous C :=
    (continuous_const.mul (hf.continuous.sub (continuous_id.mul hdf_c1.continuous))).add
      ((continuous_const.sub (continuous_pow 2)).mul (contDiff_one_iff_deriv.mp hdf_c1).2)
  have hs_maps : MapsTo (fun x : E ↦ ⟪u, x⟫ / ‖x‖) ({0}ᶜ) (Icc (-1) 1) :=
    fun _ hx ↦ zonalCoord_mem_Icc hu hx
  have hA_cont : ContinuousOn
      (fun s : ℝ ↦ (1 - s ^ 2) ^ ((m : ℝ) / 2) * (f s - s * deriv f s)) (Icc (-1) 1) :=
    (ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
      fun _ _ ↦ Or.inr hm2_pos.le).mul
      (hf.continuous.sub (continuous_id.mul hdf_c1.continuous)).continuousOn
  have hP_cont : ContinuousOn
      (fun x : E ↦ ContinuousLinearMap.id ℝ E -
        (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x)) ({0}ᶜ) :=
    continuousOn_const.sub
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous₂.continuousOn.comp
      (((innerSL ℝ).continuous.continuousOn.comp continuousOn_unitVec (mapsTo_univ _ _)).prodMk
        continuousOn_unitVec) (mapsTo_univ _ _))
  set T₂ : E → E →L[ℝ] E := fun x ↦
    ((1 - (⟪u, x⟫ / ‖x‖) ^ 2) ^ (((m : ℝ) - 2) / 2) * C (⟪u, x⟫ / ‖x‖)) •
      (innerSL ℝ (u - (⟪u, x⟫ / ‖x‖) • (‖x‖⁻¹ • x))).smulRight
        (u - (⟪u, x⟫ / ‖x‖) • (‖x‖⁻¹ • x))
  have hT₂_cont : ContinuousOn T₂ ({0}ᶜ) := fun x hx ↦ ContinuousAt.continuousWithinAt <| by
    have hs_at := (continuousOn_zonalCoord u).continuousAt (isOpen_compl_singleton.mem_nhds hx)
    by_cases hspan : x ∈ Submodule.span ℝ ({u} : Set E)
    · rw [Submodule.mem_span_singleton] at hspan; obtain ⟨c, rfl⟩ := hspan
      have h1s0 : 1 - (⟪u, c • u⟫ / ‖c • u‖) ^ 2 = 0 := by
        rw [zonalCoord_smul_unit hu (fun h ↦ by simp [h] at hx)]; split_ifs <;> norm_num
      have hw0 : u - (⟪u, c • u⟫ / ‖c • u‖) • (‖c • u‖⁻¹ • (c • u)) = 0 := by
        have hsq := norm_sub_zonalCoord_smul_sq hu hx; rw [h1s0] at hsq
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [ContinuousAt, show T₂ (c • u) = 0 by simp [T₂, hw0]]
      have hbound_tend : Tendsto
          (fun y : E ↦ (1 - (⟪u, y⟫ / ‖y‖) ^ 2) ^ ((m : ℝ) / 2) * |C (⟪u, y⟫ / ‖y‖)|)
          (𝓝 (c • u)) (𝓝 0) := by
        have hprod : ContinuousAt
            (fun y : E ↦ (1 - (⟪u, y⟫ / ‖y‖) ^ 2) ^ ((m : ℝ) / 2) * |C (⟪u, y⟫ / ‖y‖)|)
            (c • u) :=
          (((continuous_const.sub (continuous_pow 2)).continuousAt.comp hs_at).rpow_const
            (Or.inr hm2_pos.le)).mul ((continuous_abs.comp hC_cont).continuousAt.comp hs_at)
        rw [show (0 : ℝ) = (1 - (⟪u, c • u⟫ / ‖c • u‖) ^ 2) ^ ((m : ℝ) / 2) *
            |C (⟪u, c • u⟫ / ‖c • u‖)| by rw [h1s0, Real.zero_rpow hm2_pos.ne', zero_mul]]
        exact hprod.tendsto
      refine squeeze_zero_norm' ?_ hbound_tend
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      set sy := ⟪u, y⟫ / ‖y‖; set wy := u - sy • (‖y‖⁻¹ • y)
      have h1sy : 0 ≤ 1 - sy ^ 2 := one_sub_sq_nonneg_of_mem_Icc (zonalCoord_mem_Icc hu hy)
      have hop : ‖(innerSL ℝ wy).smulRight wy‖ ≤ ‖wy‖ ^ 2 :=
        ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ by
          simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
            Real.norm_eq_abs]
          calc
            |⟪wy, v⟫| * ‖wy‖ ≤ (‖wy‖ * ‖v‖) * ‖wy‖ :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm wy v) (norm_nonneg wy)
            _ = ‖wy‖ ^ 2 * ‖v‖ := by ring
      calc
        ‖T₂ y‖ = |(1 - sy ^ 2) ^ (((m : ℝ) - 2) / 2) * C sy| * ‖(innerSL ℝ wy).smulRight wy‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (1 - sy ^ 2) ^ (((m : ℝ) - 2) / 2) * |C sy| * (1 - sy ^ 2) := by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h1sy _)]
          exact mul_le_mul_of_nonneg_left (norm_sub_zonalCoord_smul_sq hu hy ▸ hop)
            (mul_nonneg (Real.rpow_nonneg h1sy _) (abs_nonneg _))
        _ = (1 - sy ^ 2) ^ ((m : ℝ) / 2) * |C sy| := by
          rcases h1sy.eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow hm2_pos.ne']; ring
          · rw [show (1 - sy ^ 2) ^ ((m : ℝ) / 2) =
                (1 - sy ^ 2) ^ (((m : ℝ) - 2) / 2) * (1 - sy ^ 2) by
              conv_lhs => rw [show (m : ℝ) / 2 = ((m : ℝ) - 2) / 2 + 1 by ring]
              rw [Real.rpow_add hpos, Real.rpow_one]]; ring
    · have hw_at : ContinuousAt (fun y : E ↦ u - (⟪u, y⟫ / ‖y‖) • (‖y‖⁻¹ • y)) x :=
        continuousAt_const.sub (hs_at.smul (continuousOn_unitVec.continuousAt
          (isOpen_compl_singleton.mem_nhds hx)))
      exact ((((continuous_const.sub (continuous_pow 2)).continuousAt.comp hs_at).rpow_const
          (Or.inl (one_sub_sq_pos_of_mem_Ioo (abs_lt.mp
            (abs_zonalCoord_lt_one_of_not_mem_span hu hx hspan))).ne')).mul
        (hC_cont.continuousAt.comp hs_at)).smul
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous₂.continuousAt.comp
          (((innerSL ℝ).continuous.continuousAt.comp hw_at).prodMk hw_at))
  exact (continuous_norm.continuousOn.inv₀ fun _ hx ↦ norm_ne_zero_iff.mpr hx).smul
    (((hA_cont.comp (continuousOn_zonalCoord u) hs_maps).smul hP_cont).add hT₂_cont)

private lemma hasFDerivAt_zonalHomogExt_zonalTransform {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {u : E} (hu : ‖u‖ = 1) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (zonalHomogExt (zonalTransform (m : ℝ) f) u)
      (innerSL ℝ (zonalGradModel m f u x)) x := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm2_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have hoff : ∀ y ∈ ({0}ᶜ : Set E), y ∉ Submodule.span ℝ ({u} : Set E) →
      HasFDerivAt (zonalHomogExt (zonalTransform (m : ℝ) f) u)
        (innerSL ℝ (zonalGradModel m f u y)) y := fun y hy hnot ↦ by
    have hs_ioo := abs_lt.mp (abs_zonalCoord_lt_one_of_not_mem_span hu hy hnot)
    have hgd := hasDerivAt_zonalTransform hm_pos hf hs_ioo
    have hsub := zonalTransform_sub_mul_deriv hm_pos hf hs_ioo
    rw [hgd.deriv] at hsub
    simpa [zonalGradModel, hsub] using hasFDerivAt_zonalHomogExt u hy hgd
  by_cases hspan : x ∈ Submodule.span ℝ ({u} : Set E)
  · rw [Submodule.mem_span_singleton] at hspan; obtain ⟨c, rfl⟩ := hspan
    have hc : c ≠ 0 := fun h ↦ by simp [h] at hx
    have hΦ_cont : ContinuousOn (zonalHomogExt (zonalTransform (m : ℝ) f) u) ({0}ᶜ) :=
      continuous_norm.continuousOn.mul
        ((continuousOn_zonalTransform hm_pos.le hf.continuous.continuousOn).comp
          (continuousOn_zonalCoord u) fun _ hy ↦ zonalCoord_mem_Icc hu hy)
    refine hasFDerivAt_of_punctured_line Metric.isOpen_ball (Metric.mem_ball_self (abs_pos.mpr hc))
      (Submodule.smul_mem _ c (Submodule.subset_span (mem_singleton u)))
      (hΦ_cont.mono (ball_smul_subset_compl_zero hu))
      ((innerSL ℝ).continuous.continuousAt.comp ((continuousOn_zonalGradModel hm hf hu).continuousAt
        (isOpen_compl_singleton.mem_nhds hx)))
      (fun y hy hnot ↦ hoff y (ball_smul_subset_compl_zero hu hy) hnot) ?_
    intro h hh_span hmem
    rw [Submodule.mem_span_singleton] at hh_span; obtain ⟨t, rfl⟩ := hh_span
    obtain ⟨hcs, hcts, hpos, hneg⟩ := zonalCoord_add_smul_eq hu hc hmem
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have hct_eq : c • u + t • u = (c + t) • u := (add_smul c t u).symm
    change ‖c • u + t • u‖ * zonalTransform (m : ℝ) f (⟪u, c • u + t • u⟫ / ‖c • u + t • u‖) -
        ‖c • u‖ * zonalTransform (m : ℝ) f (⟪u, c • u⟫ / ‖c • u‖) =
      ⟪zonalGradModel m f u (c • u), t • u⟫
    rw [hct_eq, hcts, zonalGradModel, hcs]
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hc_neg.not_gt, neg_sq, one_pow, sub_self,
        Real.zero_rpow hm2_pos.ne', zero_mul, zero_smul, zero_add, norm_smul, hu, mul_one,
        Real.norm_eq_abs, abs_of_neg hc_neg, abs_of_neg (hneg hc_neg), real_inner_smul_left,
        inner_smul_right, huu, zonalTransform_neg_one hm_pos]; ring
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hc_pos h, one_pow, sub_self,
        Real.zero_rpow hm2_pos.ne', zero_mul, zero_smul, zero_add, norm_smul, hu, mul_one,
        Real.norm_eq_abs, abs_of_pos hc_pos, abs_of_pos (hpos hc_pos), real_inner_smul_left,
        inner_smul_right, huu, zonalTransform_one hm_pos]; ring
  · exact hoff x hx hspan

private lemma hasFDerivAt_zonalGradModel_zonalTransform {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {u : E} (hu : ‖u‖ = 1) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (zonalGradModel m f u) (zonalHessModel m f u x) x := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm2_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have hoff : ∀ y ∈ ({0}ᶜ : Set E), y ∉ Submodule.span ℝ ({u} : Set E) →
      HasFDerivAt (zonalGradModel m f u) (zonalHessModel m f u y) y := fun y hy hnot ↦ by
    have hs_ioo := abs_lt.mp (abs_zonalCoord_lt_one_of_not_mem_span hu hy hnot)
    have hgd := hasDerivAt_zonalTransform hm_pos hf hs_ioo
    have hgd2 := hasDerivAt_deriv_zonalTransform hm_pos hf hs_ioo
    have hmodel := hasFDerivAt_zonalGradModel u hy (hgd.deriv ▸ hgd) (hgd2.deriv ▸ hgd2)
    have hev : zonalGradModel m f u =ᶠ[𝓝 y] fun z : E ↦
        (zonalTransform (m : ℝ) f (⟪u, z⟫ / ‖z‖) -
            (⟪u, z⟫ / ‖z‖) * deriv (zonalTransform (m : ℝ) f) (⟪u, z⟫ / ‖z‖)) • (‖z‖⁻¹ • z) +
          deriv (zonalTransform (m : ℝ) f) (⟪u, z⟫ / ‖z‖) • u := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy,
        ((continuousOn_zonalCoord u).continuousAt (isOpen_compl_singleton.mem_nhds hy))
          |>.preimage_mem_nhds (isOpen_Ioo.mem_nhds hs_ioo)] with z _ hz_ioo
      dsimp only [zonalGradModel]
      rw [← zonalTransform_sub_mul_deriv hm_pos hf hz_ioo,
        (hasDerivAt_zonalTransform hm_pos hf hz_ioo).deriv]
    convert hmodel.congr_of_eventuallyEq hev using 1
    dsimp only [zonalHessModel]
    rw [zonalTransform_sub_mul_deriv hm_pos hf hs_ioo, hgd2.deriv]
  by_cases hspan : x ∈ Submodule.span ℝ ({u} : Set E)
  · rw [Submodule.mem_span_singleton] at hspan; obtain ⟨c, rfl⟩ := hspan
    have hc : c ≠ 0 := fun h ↦ by simp [h] at hx
    refine hasFDerivAt_of_punctured_line Metric.isOpen_ball (Metric.mem_ball_self (abs_pos.mpr hc))
      (Submodule.smul_mem _ c (Submodule.subset_span (mem_singleton u)))
      ((continuousOn_zonalGradModel hm hf hu).mono (ball_smul_subset_compl_zero hu))
      ((continuousOn_zonalHessModel hm hf hu).continuousAt (isOpen_compl_singleton.mem_nhds hx))
      (fun y hy hnot ↦ hoff y (ball_smul_subset_compl_zero hu hy) hnot) ?_
    intro h hh_span hmem
    rw [Submodule.mem_span_singleton] at hh_span; obtain ⟨t, rfl⟩ := hh_span
    obtain ⟨hcs, hcts, _, _⟩ := zonalCoord_add_smul_eq hu hc hmem
    have h1s0 : 1 - (⟪u, c • u⟫ / ‖c • u‖) ^ 2 = 0 := by rw [hcs]; split_ifs <;> norm_num
    have hw0 : u - (⟪u, c • u⟫ / ‖c • u‖) • (‖c • u‖⁻¹ • (c • u)) = 0 := by
      have hsq := norm_sub_zonalCoord_smul_sq hu hx; rw [h1s0] at hsq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [show zonalHessModel m f u (c • u) = 0 by
      simp [zonalHessModel, h1s0, Real.zero_rpow hm2_pos.ne', hw0], zero_apply]
    have hct_eq : c • u + t • u = (c + t) • u := (add_smul c t u).symm
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · simp [zonalGradModel, hct_eq, hcts, hcs, ite_eq_right_iff.mpr fun h ↦ absurd h hc_neg.not_gt,
        Real.zero_rpow hm2_pos.ne']
    · simp [zonalGradModel, hct_eq, hcts, hcs, ite_eq_left_iff.mpr fun h ↦ absurd hc_pos h,
        Real.zero_rpow hm2_pos.ne']
  · exact hoff x hx hspan

/-- For every integer $m \ge 1$, every $f \in C^2(\mathbb{R})$, and every unit vector $u$, the
positively $1$-homogeneous zonal extension $x \mapsto \|x\| (T_m f)(\langle u, x \rangle / \|x\|)$
is $C^2$ on the entire punctured space $\{0\}^c$ (including at the poles $\pm u$). -/
theorem contDiffOn_zonalHomogExt_zonalTransform {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {u : E} (hu : ‖u‖ = 1) :
    ContDiffOn ℝ 2 (zonalHomogExt (zonalTransform (m : ℝ) f) u) ({0}ᶜ) := by
  have hG_c1 : ContDiffOn ℝ 1 (zonalGradModel m f u) ({0}ᶜ) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_fderivWithin isOpen_compl_singleton.uniqueDiffOn]
    refine ⟨fun x hx ↦ (hasFDerivAt_zonalGradModel_zonalTransform hm hf hu hx).differentiableAt
      |>.differentiableWithinAt, by simp, contDiffOn_zero.mpr <|
      (continuousOn_zonalHessModel hm hf hu).congr fun x hx ↦
        (hasFDerivAt_zonalGradModel_zonalTransform hm hf hu hx).hasFDerivWithinAt.fderivWithin
          (isOpen_compl_singleton.uniqueDiffWithinAt hx)⟩
  have hL_c1 : ContDiffOn ℝ 1 (fun x : E ↦ innerSL ℝ (zonalGradModel m f u x)) ({0}ᶜ) :=
    (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).contDiff.comp_contDiffOn hG_c1
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
    contDiffOn_succ_iff_fderivWithin isOpen_compl_singleton.uniqueDiffOn]
  exact ⟨fun x hx ↦ (hasFDerivAt_zonalHomogExt_zonalTransform hm hf hu hx).differentiableAt
      |>.differentiableWithinAt, by simp,
    hL_c1.congr fun x hx ↦
      (hasFDerivAt_zonalHomogExt_zonalTransform hm hf hu hx).hasFDerivWithinAt.fderivWithin
        (isOpen_compl_singleton.uniqueDiffWithinAt hx)⟩

end ZonalHomog

/-! ### Test function specialization `zonalTestProfile` and concrete witnesses -/

/-- The canonical zonal test profile $\bar{p}_m = T_m 1$ on $[-1, 1]$. -/
def zonalTestProfile (m : ℕ) (s : ℝ) : ℝ :=
  zonalTransform (m : ℝ) (fun _ ↦ 1) s

theorem zonalTestProfile_def (m : ℕ) (s : ℝ) :
    zonalTestProfile m s = zonalTransform (m : ℝ) (fun _ ↦ 1) s := (rfl)

@[simp]
theorem zonalTestProfile_zero (s : ℝ) : zonalTestProfile 0 s = 1 := by
  simp [zonalTestProfile]

/-- Evenness of `zonalTestProfile m` on `[-1, 1]`. -/
theorem zonalTestProfile_neg (m : ℕ) {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    zonalTestProfile m (-s) = zonalTestProfile m s :=
  zonalTransform_neg_of_even (fun _ _ ↦ rfl) hs

/-- Lower bound `1 ≤ zonalTestProfile m s` for all `m : ℕ` and `s ∈ [-1, 1]`. -/
theorem one_le_zonalTestProfile (m : ℕ) {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    1 ≤ zonalTestProfile m s := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hmono : MonotoneOn (zonalTestProfile m) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((continuousOn_zonalTransform hm_r.le continuousOn_const).mono
          (Icc_subset_Icc (by norm_num) le_rfl))
        (by
          rw [interior_Icc]
          exact fun t ht ↦ (hasDerivAt_zonalTransform hm_r contDiff_const
            ⟨by linarith [ht.1], ht.2⟩).differentiableAt.differentiableWithinAt)
        (by
          rw [interior_Icc]; intro t ht
          change 0 ≤ deriv (zonalTransform (m : ℝ) (fun _ ↦ 1)) t
          rw [(hasDerivAt_zonalTransform hm_r contDiff_const ⟨by linarith [ht.1], ht.2⟩).deriv]
          simp only [deriv_const', mul_zero, zero_add, one_mul]
          exact mul_nonneg hm_r.le (intervalIntegral.integral_nonneg ht.1.le fun u hu ↦
            Real.rpow_nonneg
              (one_sub_sq_nonneg_of_mem_Icc ⟨by linarith [hu.1], le_trans hu.2 ht.2.le⟩) _))
    have h0 : zonalTestProfile m 0 = 1 := by simp [zonalTestProfile]
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [← h0]; exact hmono ⟨le_rfl, by norm_num⟩ ⟨hs0, hs.2⟩ hs0
    · rw [← zonalTestProfile_neg m hs, ← h0]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith [hs.1]⟩ (by linarith)

/-- Strict positivity of `zonalTestProfile m` on `[-1, 1]`. -/
theorem zonalTestProfile_pos (m : ℕ) {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    0 < zonalTestProfile m s :=
  lt_of_lt_of_le zero_lt_one (one_le_zonalTestProfile m hs)

/-- Full $C^2(\{0\}^c)$ regularity of the positively $1$-homogeneous zonal test function
$p_u(x) = \|x\| \bar{p}_m(\langle u, x \rangle / \|x\|)$ for $m \ge 1$. -/
theorem contDiffOn_zonalHomogExt_zonalTestProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (hm : 1 ≤ m) {u : E} (hu : ‖u‖ = 1) :
    ContDiffOn ℝ 2 (zonalHomogExt (zonalTestProfile m) u) ({0}ᶜ) :=
  contDiffOn_zonalHomogExt_zonalTransform hm contDiff_const hu

/-- Closed-form expression `zonalTestProfile 1 s = √(1 - s^2) + s * arcsin s` on `[-1, 1]`. -/
theorem zonalTestProfile_one {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    zonalTestProfile 1 s = √(1 - s ^ 2) + s * Real.arcsin s := by
  have h1 : (0 : ℝ) < (1 : ℕ) := by norm_num
  have hcont_lhs : ContinuousOn (zonalTestProfile 1) (Icc (-1) 1) :=
    continuousOn_zonalTransform h1.le continuousOn_const
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦ √(1 - t ^ 2) + t * Real.arcsin t) (Icc (-1) 1) :=
    ((continuous_const.sub (continuous_pow 2)).sqrt.add
      (continuous_id.mul Real.continuous_arcsin)).continuousOn
  have h0Icc : (0 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  have heq_open : EqOn (zonalTestProfile 1)
      (fun t : ℝ ↦ √(1 - t ^ 2) + t * Real.arcsin t) (Ioo (-1) 1) := fun t ht ↦ by
    rw [zonalTestProfile, zonalTransform_apply_of_mem_Icc h1 _ (Ioo_subset_Icc_self ht)]
    simp only [Nat.cast_one, mul_one, one_mul]; rw [← Real.sqrt_eq_rpow]; congr 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.arcsin) (f' := fun x ↦ (1 - x ^ 2) ^ (((1 : ℝ) - 2) / 2))
      (a := (0 : ℝ)) (b := t)
      (fun x hx ↦ by
        have hxIoo : x ∈ Ioo (-1) 1 := by
          rw [mem_uIcc] at hx
          rcases hx with ⟨_, hxt⟩ | ⟨htx, _⟩
          · exact ⟨by linarith, lt_of_le_of_lt hxt ht.2⟩
          · exact ⟨lt_of_lt_of_le ht.1 htx, by linarith⟩
        refine (Real.hasDerivAt_arcsin hxIoo.1.ne' hxIoo.2.ne).congr_deriv ?_
        rw [show ((1 : ℝ) - 2) / 2 = -(1 / 2 : ℝ) by ring,
          Real.rpow_neg (one_sub_sq_pos_of_mem_Ioo hxIoo).le, ← Real.sqrt_eq_rpow, one_div])
      ((intervalIntegrable_one_sub_sq_rpow_Icc (by norm_num : (0 : ℝ) < 1)).mono_set (by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact uIcc_subset_Icc h0Icc (Ioo_subset_Icc_self ht)))
    rw [Real.arcsin_zero, sub_zero] at hftc
    exact congrArg (t * ·) hftc
  have hcl : closure (Ioo (-1 : ℝ) 1) ⊆
      {t ∈ Icc (-1 : ℝ) 1 | zonalTestProfile 1 t = √(1 - t ^ 2) + t * Real.arcsin t} :=
    closure_minimal (fun t ht ↦ ⟨Ioo_subset_Icc_self ht, heq_open ht⟩)
      (isClosed_Icc.isClosed_eq hcont_lhs hcont_rhs)
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hcl
  exact (hcl hs).2

/-- Concrete evaluation witness: `zonalTestProfile 1 0 = 1`. -/
theorem zonalTestProfile_one_zero : zonalTestProfile 1 0 = 1 := by
  simp [zonalTestProfile]

/-- Concrete evaluation witness: `zonalTestProfile 1 1 = π / 2`. -/
theorem zonalTestProfile_one_one : zonalTestProfile 1 1 = Real.pi / 2 := by
  rw [zonalTestProfile_one ⟨by norm_num, le_rfl⟩]; simp [Real.arcsin_one]

/-- Concrete evaluation witness: `zonalTransform 0 (fun s ↦ s) (-1) = -1`. -/
theorem zonalTransform_zero_id_neg_one : zonalTransform 0 (fun s ↦ s) (-1) = -1 := by
  simp

end Convex
