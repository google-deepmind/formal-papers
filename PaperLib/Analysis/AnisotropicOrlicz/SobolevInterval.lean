module

public import PaperLib.Analysis.AnisotropicOrlicz.Space
public import PaperLib.Analysis.AnisotropicOrlicz.SymplecticGFunction
public import Mathlib.Analysis.Convex.Integral
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Anisotropic Orlicz–Sobolev Spaces on Intervals and Poincaré–Wirtinger Inequality

Mean and oscillation decompositions on `[0, T]`, the anisotropic Poincaré–Wirtinger inequality
`φ(ũ(t)) ≤ T⁻¹ ∫₀ᵀ φ(T u'(s)) ds` for finite-valued Trudinger $G$-functions `φ`, uniform `L^∞`
oscillation bounds via coercivity `(P5)`, the Banach anisotropic Orlicz–Sobolev spaces
`W^{1,φ}([0, T], E)` (`AnisoOrliczSobolev`), uniform pointwise bounds on `[0, T]`, and nontrivial
concrete witnesses.

## Main declarations

* `MeasureTheory.intervalMean`, `MeasureTheory.intervalOscillation`,
  `MeasureTheory.intervalMean_add`, `MeasureTheory.intervalMean_smul`,
  `MeasureTheory.intervalMean_const`, `MeasureTheory.integral_intervalOscillation_eq_zero`,
  `MeasureTheory.intervalMean_intervalOscillation_eq_zero`.
* `MeasureTheory.aniso_poincare_wirtinger_bochner`, `MeasureTheory.aniso_poincare_wirtinger`,
  `MeasureTheory.aniso_poincare_wirtinger_norm_le_explicit`,
  `MeasureTheory.aniso_poincare_wirtinger_norm_le`.
* `MeasureTheory.AnisoOrliczSobolev`, `MeasureTheory.AnisoOrliczSobolev.instNormedAddCommGroup`,
  `MeasureTheory.AnisoOrliczSobolev.instNormedSpace`,
  `MeasureTheory.AnisoOrliczSobolev.instCompleteSpace`,
  `MeasureTheory.AnisoOrliczSobolev.norm_apply_le`.
* `MeasureTheory.nontrivial_anisoOrliczSobolev_const`,
  `MeasureTheory.nontrivial_anisoOrliczSobolev_linear`.

## References

* Stefania M. Demaria, Fernando D. Mazzone, *Existence of periodic solutions for Hamiltonian
  inclusion systems using Clarke duality*, arXiv:2608.19289 (2026) (source licensed under CC BY
  4.0).
-/

open Bornology Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace MeasureTheory

public noncomputable section

section IntervalMeanAndOscillation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral mean `T⁻¹ • ∫ t in 0..T, u t` of `u : ℝ → E` on `[0, T]`. -/
def intervalMean (T : ℝ) (u : ℝ → E) : E :=
  T⁻¹ • ∫ t in (0 : ℝ)..T, u t

theorem intervalMean_def (T : ℝ) (u : ℝ → E) :
    intervalMean T u = T⁻¹ • ∫ t in (0 : ℝ)..T, u t := by rfl

@[simp, grind =] theorem intervalMean_apply (T : ℝ) (u : ℝ → E) :
    intervalMean T u = T⁻¹ • ∫ t in (0 : ℝ)..T, u t := by rfl

/-- The mean of the zero function vanishes. -/
theorem intervalMean_zero (T : ℝ) : intervalMean T (0 : ℝ → E) = 0 := by
  rw [intervalMean_apply, Pi.zero_def, intervalIntegral.integral_zero, smul_zero]

/-- Additivity of `intervalMean` for interval-integrable functions on `0..T`. -/
theorem intervalMean_add {T : ℝ} {u v : ℝ → E} (hu : IntervalIntegrable u volume 0 T)
    (hv : IntervalIntegrable v volume 0 T) :
    intervalMean T (u + v) = intervalMean T u + intervalMean T v := by
  rw [intervalMean_apply, intervalMean_apply, intervalMean_apply]
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add hu hv, smul_add]

/-- Subtracting interval-integrable functions commutes with `intervalMean`. -/
theorem intervalMean_sub {T : ℝ} {u v : ℝ → E} (hu : IntervalIntegrable u volume 0 T)
    (hv : IntervalIntegrable v volume 0 T) :
    intervalMean T (u - v) = intervalMean T u - intervalMean T v := by
  rw [intervalMean_apply, intervalMean_apply, intervalMean_apply]
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub hu hv, smul_sub]

/-- Scalar homogeneity of `intervalMean`. -/
theorem intervalMean_smul (T c : ℝ) (u : ℝ → E) :
    intervalMean T (c • u) = c • intervalMean T u := by
  rw [intervalMean_apply, intervalMean_apply]
  simp only [Pi.smul_apply]
  rw [intervalIntegral.integral_smul, smul_comm]

/-- Negation commutes with `intervalMean`. -/
theorem intervalMean_neg (T : ℝ) (u : ℝ → E) :
    intervalMean T (-u) = -intervalMean T u := by
  rw [intervalMean_apply, intervalMean_apply]
  simp only [Pi.neg_apply]
  rw [intervalIntegral.integral_neg, smul_neg]

/-- The mean of a constant function `t ↦ c` on `[0, T]` (`0 < T`) equals `c`. -/
theorem intervalMean_const [CompleteSpace E] {T : ℝ} (hT : 0 < T) (c : E) :
    intervalMean T (fun _ ↦ c) = c := by
  rw [intervalMean_apply, intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ hT.ne', one_smul]

/-- Congruence of `intervalMean` along `Set.uIcc 0 T`. -/
theorem intervalMean_congr {T : ℝ} {u v : ℝ → E} (h : EqOn u v (Set.uIcc 0 T)) :
    intervalMean T u = intervalMean T v := by
  rw [intervalMean_apply, intervalMean_apply, intervalIntegral.integral_congr h]

/-- The zero-mean oscillation `u t - intervalMean T u` of `u : ℝ → E` on `[0, T]`. -/
def intervalOscillation (T : ℝ) (u : ℝ → E) (t : ℝ) : E :=
  u t - intervalMean T u

theorem intervalOscillation_def (T : ℝ) (u : ℝ → E) :
    intervalOscillation T u = fun t ↦ u t - intervalMean T u := by rfl

@[simp, grind =] theorem intervalOscillation_apply (T : ℝ) (u : ℝ → E) (t : ℝ) :
    intervalOscillation T u t = u t - intervalMean T u := by rfl

/-- The oscillation of the zero function vanishes. -/
theorem intervalOscillation_zero (T t : ℝ) :
    intervalOscillation T (0 : ℝ → E) t = 0 := by
  rw [intervalOscillation_apply, Pi.zero_apply, intervalMean_zero, sub_zero]

/-- Additivity of `intervalOscillation` for interval-integrable functions on `0..T`. -/
theorem intervalOscillation_add {T : ℝ} {u v : ℝ → E} (hu : IntervalIntegrable u volume 0 T)
    (hv : IntervalIntegrable v volume 0 T) (t : ℝ) :
    intervalOscillation T (u + v) t = intervalOscillation T u t + intervalOscillation T v t := by
  simp only [intervalOscillation_apply, Pi.add_apply, intervalMean_add hu hv]
  abel

/-- Scalar homogeneity of `intervalOscillation`. -/
theorem intervalOscillation_smul (T c : ℝ) (u : ℝ → E) (t : ℝ) :
    intervalOscillation T (c • u) t = c • intervalOscillation T u t := by
  rw [intervalOscillation_apply, intervalOscillation_apply, Pi.smul_apply, intervalMean_smul,
    smul_sub]

/-- Negation commutes with `intervalOscillation`. -/
theorem intervalOscillation_neg (T : ℝ) (u : ℝ → E) (t : ℝ) :
    intervalOscillation T (-u) t = -intervalOscillation T u t := by
  rw [intervalOscillation_apply, Pi.neg_apply, intervalMean_neg, intervalOscillation_apply]
  abel

/-- The integral of `intervalOscillation T u` over `0..T` vanishes whenever `0 < T` and `u` is
interval-integrable on `0..T`. -/
theorem integral_intervalOscillation_eq_zero [CompleteSpace E] {T : ℝ} (hT : 0 < T) {u : ℝ → E}
    (hu : IntervalIntegrable u volume 0 T) :
    ∫ t in (0 : ℝ)..T, intervalOscillation T u t = 0 := by
  have hc : IntervalIntegrable (fun _ : ℝ ↦ intervalMean T u) volume 0 T :=
    intervalIntegrable_const
  simp only [intervalOscillation_apply]
  rw [intervalIntegral.integral_sub hu hc, intervalIntegral.integral_const, sub_zero,
    intervalMean_apply, smul_smul, mul_inv_cancel₀ hT.ne', one_smul, sub_self]

/-- The mean of `intervalOscillation T u` on `[0, T]` vanishes (`0 < T`). -/
theorem intervalMean_intervalOscillation_eq_zero [CompleteSpace E] {T : ℝ} (hT : 0 < T) {u : ℝ → E}
    (hu : IntervalIntegrable u volume 0 T) :
    intervalMean T (intervalOscillation T u) = 0 := by
  rw [intervalMean_apply, integral_intervalOscillation_eq_zero hT hu, smul_zero]

/-- If `intervalMean T u = 0`, then `intervalOscillation T u t = u t`. -/
theorem intervalOscillation_eq_of_intervalMean_eq_zero {T : ℝ} {u : ℝ → E}
    (h : intervalMean T u = 0) (t : ℝ) :
    intervalOscillation T u t = u t := by
  rw [intervalOscillation_apply, h, sub_zero]

end IntervalMeanAndOscillation

section AnisoPoincareWirtinger

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private noncomputable def pwKernel2D (t s r : ℝ) : ℝ :=
  if s < t then (if s < r ∧ r ≤ t then 1 else 0)
  else (if t < r ∧ r ≤ s then -1 else 0)

private noncomputable def pwKernel1D (T t r : ℝ) : ℝ :=
  if r ≤ t then r else r - T

private lemma measurable_pwKernel2D (t : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ pwKernel2D t p.1 p.2) := by
  unfold pwKernel2D
  refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) ?_ ?_
  · refine Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) measurable_const measurable_const
  · refine Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)) measurable_const measurable_const

private lemma abs_pwKernel2D_le_one (t s r : ℝ) : |pwKernel2D t s r| ≤ 1 := by
  unfold pwKernel2D
  split_ifs <;> norm_num

omit [CompleteSpace E] in
private lemma integral_pwKernel2D_smul_right {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {u' : ℝ → E} {s : ℝ} (hs : s ∈ Set.Ioo 0 T) :
    ∫ r in Set.Ioo 0 T, pwKernel2D t s r • u' r = ∫ r in s..t, u' r := by
  rw [← integral_Ioc_eq_integral_Ioo]
  by_cases hst : s < t
  · have hsub : Set.Ioc s t ⊆ Set.Ioc 0 T := fun r hr ↦ ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    have hfun : EqOn (fun r ↦ pwKernel2D t s r • u' r)
        ((Set.Ioc s t).indicator u') (Set.Ioc 0 T) := by
      intro r _
      by_cases hr : r ∈ Set.Ioc s t
      · simp [pwKernel2D, hst, hr.1, hr.2]
      · simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hr
        rcases hr with hr1 | hr2
        · simp [pwKernel2D, hst, not_lt.2 hr1]
        · simp [pwKernel2D, hst, not_le.2 hr2]
    rw [setIntegral_congr_fun measurableSet_Ioc hfun, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 hsub, intervalIntegral.integral_of_le hst.le]
  · have hts : t ≤ s := not_lt.1 hst
    have hsub : Set.Ioc t s ⊆ Set.Ioc 0 T := fun r hr ↦ ⟨ht.1.trans_lt hr.1, hr.2.trans hs.2.le⟩
    have hfun : EqOn (fun r ↦ pwKernel2D t s r • u' r)
        (fun r ↦ -((Set.Ioc t s).indicator u' r)) (Set.Ioc 0 T) := by
      intro r _
      by_cases hr : r ∈ Set.Ioc t s
      · simp [pwKernel2D, hst, hr.1, hr.2]
      · simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hr
        rcases hr with hr1 | hr2
        · simp [pwKernel2D, hst, not_lt.2 hr1]
        · simp [pwKernel2D, hst, not_le.2 hr2]
    rw [setIntegral_congr_fun measurableSet_Ioc hfun, integral_neg,
      setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
      intervalIntegral.integral_symm, intervalIntegral.integral_of_le hts]

private lemma integral_pwKernel2D_left {T t r : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hr : r ∈ Set.Ioo 0 T) :
    ∫ s in Set.Ioo 0 T, pwKernel2D t s r = pwKernel1D T t r := by
  by_cases hrt : r ≤ t
  · have hsub : Set.Ioo 0 r ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right (hrt.trans ht.2)
    have hfun : EqOn (fun s ↦ pwKernel2D t s r) ((Set.Ioo 0 r).indicator (fun _ ↦ (1 : ℝ)))
        (Set.Ioo 0 T) := by
      intro s hs
      by_cases hsr : s < r
      · have hst : s < t := hsr.trans_le hrt
        have hmem : s ∈ Set.Ioo 0 r := ⟨hs.1, hsr⟩
        simp [pwKernel2D, hst, hsr, hrt, indicator_of_mem hmem]
      · have hmem : s ∉ Set.Ioo 0 r := fun h ↦ hsr h.2
        rw [indicator_of_notMem hmem]
        by_cases hst : s < t
        · simp [pwKernel2D, hst, hsr]
        · simp [pwKernel2D, hst, not_lt.2 hrt]
    rw [setIntegral_congr_fun measurableSet_Ioo hfun, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 hsub, setIntegral_const]
    simp [Measure.real, hr.1.le, pwKernel1D, hrt]
  · have htr : t < r := not_le.1 hrt
    have hsub : Set.Ico r T ⊆ Set.Ioo 0 T := fun s hs ↦ ⟨hr.1.trans_le hs.1, hs.2⟩
    have hfun : EqOn (fun s ↦ pwKernel2D t s r) ((Set.Ico r T).indicator (fun _ ↦ (-1 : ℝ)))
        (Set.Ioo 0 T) := by
      intro s hs
      by_cases hrs : r ≤ s
      · have hts : ¬ s < t := not_lt.2 (htr.le.trans hrs)
        have hmem : s ∈ Set.Ico r T := ⟨hrs, hs.2⟩
        simp [pwKernel2D, hts, htr, hrs, indicator_of_mem hmem]
      · have hmem : s ∉ Set.Ico r T := fun h ↦ hrs h.1
        rw [indicator_of_notMem hmem]
        by_cases hst : s < t
        · simp [pwKernel2D, hst, not_le.2 htr]
        · simp [pwKernel2D, hst, hrs]
    rw [setIntegral_congr_fun measurableSet_Ioo hfun, setIntegral_indicator measurableSet_Ico,
      Set.inter_eq_right.2 hsub, setIntegral_const]
    simp [Measure.real, hr.2.le, pwKernel1D, hrt]

private lemma abs_pwKernel1D_le {T t r : ℝ} (ht : t ∈ Set.Icc 0 T) (hr : r ∈ Set.Ioo 0 T) :
    |pwKernel1D T t r| ≤ T := by
  unfold pwKernel1D
  split_ifs with hrt
  · rw [abs_of_nonneg hr.1.le]
    exact hrt.trans ht.2
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hr.2.le)]
    linarith [hr.1]

private lemma intervalOscillation_eq_setIntegral_pwKernel1D {T t : ℝ} (hT : 0 < T)
    {u u' : ℝ → E} (hu' : IntegrableOn u' (Set.Ioo 0 T))
    (hftc : ∀ s ∈ Set.Icc 0 T, u s = u 0 + ∫ r in (0 : ℝ)..s, u' r) (ht : t ∈ Set.Icc 0 T) :
    intervalOscillation T u t = ∫ r in Set.Ioo 0 T, (T⁻¹ * pwKernel1D T t r) • u' r := by
  have hint' : IntervalIntegrable u' volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hu'
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := by
    have hprim := uIcc_of_le hT.le ▸
      (intervalIntegral.continuousOn_primitive_interval' hint' left_mem_uIcc)
    exact (continuousOn_const.add hprim).congr fun s hs ↦ hftc s hs
  have hu_int : IntervalIntegrable u volume 0 T :=
    hu_cont.intervalIntegrable_of_Icc hT.le
  have hdiff : ∀ s ∈ Set.Icc 0 T, u t - u s = ∫ r in s..t, u' r := by
    intro s hs
    have hsub_t : IntervalIntegrable u' volume 0 t :=
      hint'.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ ht))
    have hsub_s : IntervalIntegrable u' volume 0 s :=
      hint'.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ hs))
    rw [hftc t ht, hftc s hs, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left hsub_t hsub_s]
  have hosc_avg : intervalOscillation T u t = T⁻¹ • ∫ s in Set.Ioo 0 T, ∫ r in s..t, u' r := by
    rw [intervalOscillation_apply, intervalMean_apply]
    have hut : u t = T⁻¹ • ∫ _ in (0 : ℝ)..T, u t := by
      simp [intervalIntegral.integral_const, smul_smul, inv_mul_cancel₀ hT.ne']
    conv_lhs => rw [hut]
    rw [← smul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const hu_int,
      intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hdiff s (Ioo_subset_Icc_self hs)
  let μ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ pwKernel2D t p.1 p.2 • u' p.2) (μ.prod μ) := by
    have hu'_prod : Integrable (fun p : ℝ × ℝ ↦ u' p.2) (μ.prod μ) :=
      hu'.comp_snd μ
    have hsmul_meas :
        AEStronglyMeasurable (fun p : ℝ × ℝ ↦ pwKernel2D t p.1 p.2 • u' p.2) (μ.prod μ) :=
      (measurable_pwKernel2D t).aestronglyMeasurable.smul hu'_prod.aestronglyMeasurable
    refine hu'_prod.norm.mono' hsmul_meas (Eventually.of_forall fun p ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_pwKernel2D_le_one t p.1 p.2)
  have hfubini : ∫ s in Set.Ioo 0 T, ∫ r in Set.Ioo 0 T, pwKernel2D t s r • u' r =
      ∫ r in Set.Ioo 0 T, pwKernel1D T t r • u' r := by
    change ∫ s, ∫ r, pwKernel2D t s r • u' r ∂μ ∂μ = _
    rw [integral_integral_swap hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [integral_smul_const, integral_pwKernel2D_left ht hr]
  rw [hosc_avg]
  have hinner_eq : ∫ s in Set.Ioo 0 T, ∫ r in s..t, u' r =
      ∫ s in Set.Ioo 0 T, ∫ r in Set.Ioo 0 T, pwKernel2D t s r • u' r :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      (integral_pwKernel2D_smul_right ht hs).symm
  rw [hinner_eq, hfubini, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [smul_smul]

/-- **Anisotropic Poincaré–Wirtinger inequality (Bochner integral form)**: for any finite-valued
Trudinger $G$-function `φ`, `0 < T`, and function `u` with integrable weak derivative `u'` on
`(0, T)` satisfying `u(t) = u(0) + ∫₀ᵗ u'(s) ds` on `[0, T]`, if `s ↦ φ(T • u'(s))` is integrable
on `(0, T)`, then
`φ(intervalOscillation T u t) ≤ T⁻¹ * ∫ s in 0..T, φ(T • u'(s))` for all `t ∈ [0, T]`. -/
theorem aniso_poincare_wirtinger_bochner {φ : E → ℝ} (hφ : IsRealGFunction φ) {T : ℝ} (hT : 0 < T)
    {u u' : ℝ → E} (hu' : IntegrableOn u' (Set.Ioo 0 T))
    (hftc : ∀ s ∈ Set.Icc 0 T, u s = u 0 + ∫ r in (0 : ℝ)..s, u' r)
    (hintφ : IntegrableOn (fun s ↦ φ (T • u' s)) (Set.Ioo 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    φ (intervalOscillation T u t) ≤ T⁻¹ * ∫ s in (0 : ℝ)..T, φ (T • u' s) := by
  let μ := volume.restrict (Set.Ioo 0 T)
  let ν : Measure ℝ := ENNReal.ofReal T⁻¹ • μ
  have hν_univ : ν Set.univ = 1 := by
    simp [ν, μ, smul_apply, ← ENNReal.ofReal_mul (inv_nonneg.2 hT.le),
      inv_mul_cancel₀ hT.ne']
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  let w : ℝ → ℝ := (Set.Ioo 0 T).indicator (fun r ↦ T⁻¹ * pwKernel1D T t r)
  have hw_meas : Measurable w := by
    refine Measurable.indicator (measurable_const.mul ?_) measurableSet_Ioo
    unfold pwKernel1D
    exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_id (measurable_id.sub measurable_const)
  have hw_abs : ∀ r, |w r| ≤ 1 := by
    intro r
    by_cases hr : r ∈ Set.Ioo 0 T
    · simp only [w, indicator_of_mem hr, abs_mul, abs_of_pos (inv_pos.2 hT)]
      rw [inv_mul_le_iff₀ hT, mul_one]
      exact abs_pwKernel1D_le ht hr
    · simp [w, indicator_of_notMem hr]
  let f : ℝ → E := fun r ↦ w r • (T • u' r)
  have hf_eq_osc : ∫ r, f r ∂ν = intervalOscillation T u t := by
    rw [intervalOscillation_eq_setIntegral_pwKernel1D hT hu' hftc ht]
    change ∫ r, w r • (T • u' r) ∂(ENNReal.ofReal T⁻¹ • μ) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hT.le), ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    simp only [w, indicator_of_mem hr, smul_smul]
    congr 1
    field_simp [hT.ne']
  have hf_int : Integrable f ν := by
    refine ((Integrable.smul T hu').norm.mono'
      (hw_meas.aestronglyMeasurable.smul (hu'.aestronglyMeasurable.const_smul T))
      (Eventually.of_forall fun r ↦ ?_)).smul_measure ENNReal.ofReal_ne_top
    dsimp [f]
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw_abs r)
  have hφ_pt : ∀ r, φ (f r) ≤ φ (T • u' r) := by
    intro r
    dsimp [f]
    by_cases hw0 : 0 ≤ w r
    · have hw1 : w r ≤ 1 := (abs_le.1 (hw_abs r)).2
      exact (hφ.smul_le_of_le_one hw0 hw1 (T • u' r)).trans
        (mul_le_of_le_one_left (hφ.nonneg _) hw1)
    · have hw_neg0 : 0 ≤ -w r := neg_nonneg.2 (not_le.1 hw0).le
      have hw_neg1 : -w r ≤ 1 := by linarith [(abs_le.1 (hw_abs r)).1]
      have hneg_eq : w r • (T • u' r) = -((-w r) • (T • u' r)) := by rw [neg_smul, neg_neg]
      rw [hneg_eq, hφ.map_neg]
      exact (hφ.smul_le_of_le_one hw_neg0 hw_neg1 (T • u' r)).trans
        (mul_le_of_le_one_left (hφ.nonneg _) hw_neg1)
  have hφTu'_int : Integrable (fun r ↦ φ (T • u' r)) ν :=
    hintφ.smul_measure ENNReal.ofReal_ne_top
  have hφf_int : Integrable (φ ∘ f) ν := by
    refine hφTu'_int.mono' ?_ (Eventually.of_forall fun r ↦ ?_)
    · exact hφ.continuous.comp_aestronglyMeasurable hf_int.aestronglyMeasurable
    · dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg _)]
      exact hφ_pt r
  have hjensen := hφ.convexOn.map_integral_le hφ.continuous.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) hf_int hφf_int
  rw [hf_eq_osc] at hjensen
  calc φ (intervalOscillation T u t)
      ≤ ∫ r, φ (f r) ∂ν := hjensen
    _ ≤ ∫ r, φ (T • u' r) ∂ν := integral_mono hφf_int hφTu'_int hφ_pt
    _ = T⁻¹ * ∫ s in (0 : ℝ)..T, φ (T • u' s) := by
        change ∫ r, φ (T • u' r) ∂(ENNReal.ofReal T⁻¹ • μ) = _
        rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hT.le), smul_eq_mul,
          intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]

/-- **Anisotropic Poincaré–Wirtinger inequality (extended modular form)**: holds unconditionally
for every `u` with integrable weak derivative `u'` on `(0, T)` satisfying
`u(t) = u(0) + ∫₀ᵗ u'(s) ds` on `[0, T]`, without requiring `s ↦ φ(T • u'(s))` to be integrable. -/
theorem aniso_poincare_wirtinger {φ : E → ℝ} (hφ : IsRealGFunction φ) {T : ℝ} (hT : 0 < T)
    {u u' : ℝ → E} (hu' : IntegrableOn u' (Set.Ioo 0 T))
    (hftc : ∀ s ∈ Set.Icc 0 T, u s = u 0 + ∫ r in (0 : ℝ)..s, u' r)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ENNReal.ofReal (φ (intervalOscillation T u t)) ≤
      ENNReal.ofReal T⁻¹ * ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (φ (T • u' s)) := by
  by_cases htop : ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (φ (T • u' s)) = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 hT)).ne']
    exact le_top
  have hmeas : AEStronglyMeasurable (fun s ↦ φ (T • u' s)) (volume.restrict (Set.Ioo 0 T)) :=
    hφ.continuous.comp_aestronglyMeasurable (hu'.aestronglyMeasurable.const_smul T)
  have hintφ : IntegrableOn (fun s ↦ φ (T • u' s)) (Set.Ioo 0 T) := by
    refine ⟨hmeas, ?_⟩
    change ∫⁻ s in Set.Ioo 0 T, ‖φ (T • u' s)‖ₑ < ⊤
    have hcongr : ∫⁻ s in Set.Ioo 0 T, ‖φ (T • u' s)‖ₑ =
        ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (φ (T • u' s)) :=
      lintegral_congr fun s ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ.nonneg _)]
    rw [hcongr]
    exact lt_top_iff_ne_top.2 htop
  have hboch := aniso_poincare_wirtinger_bochner hφ hT hu' hftc hintφ ht
  calc ENNReal.ofReal (φ (intervalOscillation T u t))
      ≤ ENNReal.ofReal (T⁻¹ * ∫ s in (0 : ℝ)..T, φ (T • u' s)) :=
        ENNReal.ofReal_le_ofReal hboch
    _ = ENNReal.ofReal T⁻¹ * ENNReal.ofReal (∫ s in (0 : ℝ)..T, φ (T • u' s)) :=
        ENNReal.ofReal_mul (inv_nonneg.2 hT.le)
    _ = ENNReal.ofReal T⁻¹ * ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (φ (T • u' s)) := by
        congr 1
        rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal hintφ (Eventually.of_forall fun s ↦ hφ.nonneg _)]

/-- Explicit uniform `L^∞` oscillation bound from `(P5)` (`C * ‖x‖ ≤ φ x + 1`):
`‖intervalOscillation T u t‖ ≤ C⁻¹ * (1 + T) * ‖u'‖_{φ, (0, T)}`. -/
theorem aniso_poincare_wirtinger_norm_le_explicit {φ : E → ℝ} (hφ : IsRealGFunction φ)
    {C : ℝ} (hC : 0 < C) (hP5 : ∀ x : E, C * ‖x‖ ≤ φ x + 1) {T : ℝ} (hT : 0 < T)
    {u u' : ℝ → E} (hu'_mem : MemAnisoOrlicz φ u' (volume.restrict (Set.Ioo 0 T)))
    (hftc : ∀ s ∈ Set.Icc 0 T, u s = u 0 + ∫ r in (0 : ℝ)..s, u' r)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖intervalOscillation T u t‖ ≤
      C⁻¹ * (1 + T) * anisoLuxemburgNorm φ u' (volume.restrict (Set.Ioo 0 T)) := by
  have : Fact (IsRealGFunction φ) := ⟨hφ⟩
  have hu' : IntegrableOn u' (Set.Ioo 0 T) := by
    have h1 : IntegrableOn (hu'_mem.toAnisoOrliczSpace u') (Set.Ioo 0 T) := by
      simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo] using
        AnisoOrliczSpace.integrableOn_of_measure_ne_top
          (hu'_mem.toAnisoOrliczSpace u') (s := Set.Ioo 0 T) (by simp)
    exact h1.congr_fun_ae (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace hu'_mem)
  set N : ℝ := anisoLuxemburgNorm φ u' (volume.restrict (Set.Ioo 0 T))
  rcases eq_or_ne N 0 with hN0 | hN_ne
  · have hae : u' =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 :=
      (anisoLuxemburgNorm_eq_zero_iff_ae_eq_zero hφ hu'_mem).1 hN0
    have hint0 : ∀ s ∈ Set.Icc 0 T, ∫ r in (0 : ℝ)..s, u' r = 0 := by
      intro s hs
      rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_ae_eq_zero
        (ae_imp_of_ae_restrict
          (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hs.2) hae))
    have hu_const : ∀ s ∈ Set.Icc 0 T, u s = u 0 := fun s hs ↦ by
      rw [hftc s hs, hint0 s hs, add_zero]
    have hmean : intervalMean T u = u 0 := by
      rw [intervalMean_congr (fun s hs ↦ hu_const s (uIcc_of_le hT.le ▸ hs)),
        intervalMean_const hT]
    rw [intervalOscillation_apply, hu_const t ht, hmean, sub_self, norm_zero, hN0, mul_zero]
  · have hN_pos : 0 < N := lt_of_le_of_ne (anisoLuxemburgNorm_nonneg φ u' _) hN_ne.symm
    set α : ℝ := (T * N)⁻¹
    have hα_pos : 0 < α := inv_pos.2 (mul_pos hT hN_pos)
    have hftc_α : ∀ s ∈ Set.Icc 0 T, (α • u) s = (α • u) 0 + ∫ r in (0 : ℝ)..s, (α • u') r := by
      intro s hs
      simp only [Pi.smul_apply, intervalIntegral.integral_smul, ← smul_add, hftc s hs]
    have hpw := aniso_poincare_wirtinger hφ hT (Integrable.smul α hu') hftc_α ht
    have hTα : ∀ s, T • (α • u') s = N⁻¹ • u' s := fun s ↦ by
      simp only [Pi.smul_apply, smul_smul, α]
      congr 1
      field_simp [hT.ne', hN_pos.ne']
    have hmod_le : ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (φ (T • (α • u') s)) ≤ 1 := by
      rw [← anisoModular_apply]
      simp only [hTα]
      exact anisoModular_div_anisoLuxemburgNorm_le_one hφ hu'_mem hN_ne
    have hpw_le : ENNReal.ofReal (φ (intervalOscillation T (α • u) t)) ≤ ENNReal.ofReal T⁻¹ :=
      hpw.trans ((mul_le_mul_of_nonneg_left hmod_le zero_le).trans_eq (mul_one _))
    have hφ_real : φ (intervalOscillation T (α • u) t) ≤ T⁻¹ :=
      (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.2 hT.le)).1 hpw_le
    have h5 : C * (α * ‖intervalOscillation T u t‖) ≤
        φ (intervalOscillation T (α • u) t) + 1 := by
      have h := hP5 (intervalOscillation T (α • u) t)
      rw [intervalOscillation_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos] at h
      rw [intervalOscillation_smul]
      exact h
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : C * (α * ‖intervalOscillation T u t‖) ≤ T⁻¹ + 1) (mul_pos hT hN_pos).le
    have hleft :
        (T * N) * (C * (α * ‖intervalOscillation T u t‖)) = C * ‖intervalOscillation T u t‖ := by
      dsimp [α]
      field_simp [hT.ne', hN_pos.ne']
    have hright : (T * N) * (T⁻¹ + 1) = (1 + T) * N := by
      field_simp [hT.ne']
    rw [hleft, hright] at hmul
    rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hC]
    linarith

/-- **Uniform `L^∞` anisotropic Poincaré–Wirtinger inequality**: there exists `C_PW > 0`
depending only on `φ` such that for all `0 < T` and `u` with `u' ∈ MemAnisoOrlicz φ (Ioo 0 T)`,
`‖intervalOscillation T u t‖ ≤ C_PW * max T 1 * ‖u'‖_{φ, (0, T)}` for all `t ∈ [0, T]`. -/
theorem aniso_poincare_wirtinger_norm_le {φ : E → ℝ} (hφ : IsRealGFunction φ) :
    ∃ C_PW > (0 : ℝ), ∀ (T : ℝ) (_ : 0 < T) (u u' : ℝ → E),
      MemAnisoOrlicz φ u' (volume.restrict (Set.Ioo 0 T)) →
      (∀ s ∈ Set.Icc 0 T, u s = u 0 + ∫ r in (0 : ℝ)..s, u' r) →
      ∀ t ∈ Set.Icc 0 T,
        ‖intervalOscillation T u t‖ ≤
          C_PW * max T 1 * anisoLuxemburgNorm φ u' (volume.restrict (Set.Ioo 0 T)) := by
  obtain ⟨C, hC, hP5⟩ := hφ.exists_pos_mul_norm_le_add_one
  refine ⟨2 * C⁻¹, by positivity, fun T hT u u' hu'_mem hftc t ht ↦ ?_⟩
  refine (aniso_poincare_wirtinger_norm_le_explicit hφ hC hP5 hT hu'_mem hftc ht).trans ?_
  have h1T : 1 + T ≤ 2 * max T 1 := by
    linarith [le_max_left T 1, le_max_right T 1]
  have hN_nn : 0 ≤ anisoLuxemburgNorm φ u' (volume.restrict (Set.Ioo 0 T)) :=
    anisoLuxemburgNorm_nonneg φ u' _
  calc C⁻¹ * (1 + T) * anisoLuxemburgNorm φ u' (volume.restrict (Set.Ioo 0 T))
      ≤ C⁻¹ * (2 * max T 1) * anisoLuxemburgNorm φ u' (volume.restrict (Set.Ioo 0 T)) := by
        gcongr
    _ = 2 * C⁻¹ * max T 1 * anisoLuxemburgNorm φ u' (volume.restrict (Set.Ioo 0 T)) := by ring

end AnisoPoincareWirtinger

section AnisoOrliczSobolevSpace

private lemma memAnisoOrlicz_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {φ : E → ℝ} [hφ : Fact (IsRealGFunction φ)]
    {T : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 T)) :
    MemAnisoOrlicz φ f (volume.restrict (Set.Ioo 0 T)) := by
  let g : ℝ → E := (Set.Ioo 0 T).indicator f
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioo 0 T)) :=
    ((hf.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).indicator
      measurableSet_Ioo
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf.norm
  have hbd : ∀ t : ℝ, ‖g t‖ ≤ max M 0 := by
    intro t
    by_cases ht : t ∈ Set.Ioo 0 T
    · simp only [g, indicator_of_mem ht]
      exact (hM ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left M 0)
    · simp [g, indicator_of_notMem ht]
  have hg_mem : MemAnisoOrlicz φ g (volume.restrict (Set.Ioo 0 T)) :=
    memAnisoOrlicz_of_bdd_support (A := Set.Ioo 0 T) hg_meas measurableSet_Ioo (by simp)
      hbd fun t ht ↦ by simp [g, indicator_of_notMem ht]
  have hae : g =ᵐ[volume.restrict (Set.Ioo 0 T)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ indicator_of_mem ht f
  exact memAnisoOrlicz_iff.2
    ⟨(hf.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo, by
      rw [← anisoELuxemburgNorm_congr_ae hae]
      exact hg_mem.anisoELuxemburgNorm_lt_top⟩

/-- The **anisotropic Orlicz–Sobolev space** `W^{1,φ}([0, T], E)` consisting of continuous paths
`u : C(Set.Icc 0 T, E)` with weak derivative `derivOrlicz ∈ AnisoOrliczSpace E φ (Ioo 0 T)`
satisfying the fundamental theorem of calculus `u(t) = u(0) + ∫₀ᵗ u'(s) ds` on `[0, T]`. -/
structure AnisoOrliczSobolev (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : E → ℝ) [Fact (IsRealGFunction φ)] (T : ℝ) where
  /-- The continuous representative on `[0, T]`. -/
  toCont : C(Set.Icc 0 T, E)
  /-- The weak derivative in `AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T))`. -/
  derivOrlicz : AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T))
  ftc : ∀ t : Set.Icc 0 T,
    toCont t = toCont ⟨0, Set.left_mem_Icc.2 (t.property.1.trans t.property.2)⟩ +
      ∫ s in (0 : ℝ)..(t : ℝ), derivOrlicz s

namespace AnisoOrliczSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {φ : E → ℝ} [hφ : Fact (IsRealGFunction φ)] {T : ℝ}

/-- Global continuous extension of `u : AnisoOrliczSobolev E φ T` to `ℝ` obtained by clamping to
`[0, T]` when `0 ≤ T` and extending by `0` when `T < 0`. -/
def eval (u : AnisoOrliczSobolev E φ T) (t : ℝ) : E :=
  if hT : 0 ≤ T then
    u.toCont ⟨max 0 (min T t), le_max_left 0 _, max_le hT (min_le_left T t)⟩
  else 0

instance instCoeFun : CoeFun (AnisoOrliczSobolev E φ T) (fun _ ↦ ℝ → E) :=
  ⟨eval⟩

@[simp] theorem coeFn_apply (u : AnisoOrliczSobolev E φ T) (t : ℝ) :
    u t = if hT : 0 ≤ T then
      u.toCont ⟨max 0 (min T t), le_max_left 0 _, max_le hT (min_le_left T t)⟩
    else 0 := by rfl

/-- Evaluation of `u : AnisoOrliczSobolev E φ T` on `[0, T]` agrees with `u.toCont`. -/
theorem apply_eq_toCont (u : AnisoOrliczSobolev E φ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t = u.toCont ⟨t, ht⟩ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  simp only [coeFn_apply, hT, ↓reduceDIte]
  congr 1
  ext
  simp [min_eq_right ht.2, max_eq_right ht.1]

/-- Every element `u : AnisoOrliczSobolev E φ T` defines a globally continuous function on `ℝ`. -/
@[fun_prop] protected theorem continuous (u : AnisoOrliczSobolev E φ T) :
    Continuous (u : ℝ → E) := by
  by_cases hT : 0 ≤ T
  · have heq : (u : ℝ → E) = fun t ↦
        u.toCont ⟨max 0 (min T t), le_max_left 0 _, max_le hT (min_le_left T t)⟩ := by
      ext t; simp [coeFn_apply, hT]
    rw [heq]
    exact u.toCont.continuous.comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)
  · have heq : (u : ℝ → E) = fun _ ↦ (0 : E) := by
      ext t; simp [coeFn_apply, hT]
    rw [heq]
    exact continuous_const

/-- Fundamental theorem of calculus for `u : AnisoOrliczSobolev E φ T` on `[0, T]`. -/
theorem ftc_apply (u : AnisoOrliczSobolev E φ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t = u 0 + ∫ s in (0 : ℝ)..t, u.derivOrlicz s := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  rw [apply_eq_toCont u ht, apply_eq_toCont u (Set.left_mem_Icc.2 hT)]
  exact u.ftc ⟨t, ht⟩

/-- Extensionality on `[0, T]` and derivatives for `AnisoOrliczSobolev E φ T`. -/
@[ext] theorem ext {u v : AnisoOrliczSobolev E φ T} (hval : ∀ t ∈ Set.Icc 0 T, u t = v t)
    (hder : u.derivOrlicz = v.derivOrlicz) : u = v := by
  cases u with
  | mk tc1 d1 f1 =>
    cases v with
    | mk tc2 d2 f2 =>
      have htc : tc1 = tc2 := by
        ext ⟨t, ht⟩
        have h := hval t ht
        rw [apply_eq_toCont ⟨tc1, d1, f1⟩ ht, apply_eq_toCont ⟨tc2, d2, f2⟩ ht] at h
        exact h
      subst htc
      subst hder
      rfl

/-- `u.derivOrlicz` is interval-integrable on `0..T` whenever `0 ≤ T`. -/
theorem intervalIntegrable_deriv (u : AnisoOrliczSobolev E φ T) (hT : 0 ≤ T) :
    IntervalIntegrable (fun s ↦ u.derivOrlicz s) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
  simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo] using
    AnisoOrliczSpace.integrableOn_of_measure_ne_top u.derivOrlicz (s := Set.Ioo 0 T) (by simp)

/-- `u : ℝ → E` is interval-integrable on `0..T`. -/
theorem intervalIntegrable (u : AnisoOrliczSobolev E φ T) :
    IntervalIntegrable (fun t ↦ u t) volume 0 T :=
  u.continuous.intervalIntegrable 0 T

/-- Embedding of `u : AnisoOrliczSobolev E φ T` into `AnisoOrliczSpace E φ (Ioo 0 T)`. -/
def toOrlicz (u : AnisoOrliczSobolev E φ T) :
    AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T)) :=
  (memAnisoOrlicz_of_continuousOn_Icc u.continuous.continuousOn).toAnisoOrliczSpace u

theorem coeFn_toOrlicz (u : AnisoOrliczSobolev E φ T) :
    (u.toOrlicz : ℝ → E) =ᵐ[volume.restrict (Set.Ioo 0 T)] u :=
  AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _

@[simp] theorem norm_toOrlicz (u : AnisoOrliczSobolev E φ T) :
    ‖u.toOrlicz‖ = anisoLuxemburgNorm φ (fun t ↦ u t) (volume.restrict (Set.Ioo 0 T)) :=
  AnisoOrliczSpace.norm_toAnisoOrliczSpace _

instance instZero : Zero (AnisoOrliczSobolev E φ T) where
  zero :=
    { toCont := 0
      derivOrlicz := 0
      ftc := fun t ↦ by
        simp only [zero_apply, zero_add]
        have hae : (fun s ↦ ((0 : AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T))) s)) =ᵐ[
            volume.restrict (Set.Ioo 0 T)] 0 := AnisoOrliczSpace.coeFn_zero
        rw [intervalIntegral.integral_of_le t.property.1, integral_Ioc_eq_integral_Ioo]
        exact (setIntegral_eq_zero_of_ae_eq_zero
          (ae_imp_of_ae_restrict
            (ae_restrict_of_ae_restrict_of_subset
                (Set.Ioo_subset_Ioo_right t.property.2) hae))).symm }

@[simp] theorem toCont_zero : (0 : AnisoOrliczSobolev E φ T).toCont = 0 := by
  change (0 : C(Set.Icc 0 T, E)) = 0
  rfl

@[simp] theorem derivOrlicz_zero : (0 : AnisoOrliczSobolev E φ T).derivOrlicz = 0 := by
  change (0 : AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T))) = 0
  rfl

@[simp] theorem coeFn_zero : ((0 : AnisoOrliczSobolev E φ T) : ℝ → E) = 0 := by
  ext t; by_cases hT : 0 ≤ T <;> simp [coeFn_apply, hT]

instance instAdd : Add (AnisoOrliczSobolev E φ T) where
  add u v :=
    { toCont := u.toCont + v.toCont
      derivOrlicz := u.derivOrlicz + v.derivOrlicz
      ftc := fun t ↦ by
        have hT : 0 ≤ T := t.property.1.trans t.property.2
        have hsub : Set.uIcc (0 : ℝ) (t : ℝ) ⊆ Set.uIcc 0 T :=
          uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT]; exact t.property)
        have hu' : IntervalIntegrable (fun s ↦ u.derivOrlicz s) volume 0 t :=
          (u.intervalIntegrable_deriv hT).mono_set hsub
        have hv' : IntervalIntegrable (fun s ↦ v.derivOrlicz s) volume 0 t :=
          (v.intervalIntegrable_deriv hT).mono_set hsub
        have hae : (fun s ↦ (u.derivOrlicz + v.derivOrlicz) s) =ᵐ[
            volume.restrict (Set.Ioo 0 T)] fun s ↦ u.derivOrlicz s + v.derivOrlicz s :=
          AnisoOrliczSpace.coeFn_add u.derivOrlicz v.derivOrlicz
        have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ), (u.derivOrlicz + v.derivOrlicz) s =
            ∫ s in (0 : ℝ)..(t : ℝ), (u.derivOrlicz s + v.derivOrlicz s) := by
          rw [intervalIntegral.integral_of_le t.property.1, intervalIntegral.integral_of_le
              t.property.1,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_ae measurableSet_Ioo
            (ae_imp_of_ae_restrict
              (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right t.property.2) hae))
        simp only [add_apply, hint_eq, intervalIntegral.integral_add hu' hv',
          u.ftc t, v.ftc t]
        abel }

@[simp] theorem toCont_add (u v : AnisoOrliczSobolev E φ T) :
    (u + v).toCont = u.toCont + v.toCont := by rfl

@[simp] theorem derivOrlicz_add (u v : AnisoOrliczSobolev E φ T) :
    (u + v).derivOrlicz = u.derivOrlicz + v.derivOrlicz := by rfl

@[simp] theorem coeFn_add (u v : AnisoOrliczSobolev E φ T) :
    ((u + v : AnisoOrliczSobolev E φ T) : ℝ → E) = u + v := by
  ext t; by_cases hT : 0 ≤ T <;> simp [coeFn_apply, hT]

instance instNeg : Neg (AnisoOrliczSobolev E φ T) where
  neg u :=
    { toCont := -u.toCont
      derivOrlicz := -u.derivOrlicz
      ftc := fun t ↦ by
        have hae : (fun s ↦ (-u.derivOrlicz) s) =ᵐ[volume.restrict (Set.Ioo 0 T)]
            fun s ↦ -u.derivOrlicz s := AnisoOrliczSpace.coeFn_neg u.derivOrlicz
        have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ), (-u.derivOrlicz) s =
            ∫ s in (0 : ℝ)..(t : ℝ), -u.derivOrlicz s := by
          rw [intervalIntegral.integral_of_le t.property.1, intervalIntegral.integral_of_le
              t.property.1,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_ae measurableSet_Ioo
            (ae_imp_of_ae_restrict
              (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right t.property.2) hae))
        simp only [neg_apply, hint_eq, intervalIntegral.integral_neg, u.ftc t]
        abel }

@[simp] theorem toCont_neg (u : AnisoOrliczSobolev E φ T) : (-u).toCont = -u.toCont := by rfl

@[simp] theorem derivOrlicz_neg (u : AnisoOrliczSobolev E φ T) :
    (-u).derivOrlicz = -u.derivOrlicz := by rfl

@[simp] theorem coeFn_neg (u : AnisoOrliczSobolev E φ T) :
    ((-u : AnisoOrliczSobolev E φ T) : ℝ → E) = -u := by
  ext t; by_cases hT : 0 ≤ T <;> simp [coeFn_apply, hT]

instance instSub : Sub (AnisoOrliczSobolev E φ T) where
  sub u v :=
    { toCont := u.toCont - v.toCont
      derivOrlicz := u.derivOrlicz - v.derivOrlicz
      ftc := fun t ↦ by
        have h := (u + -v).ftc t
        simpa [sub_eq_add_neg] using h }

@[simp] theorem toCont_sub (u v : AnisoOrliczSobolev E φ T) :
    (u - v).toCont = u.toCont - v.toCont := by rfl

@[simp] theorem derivOrlicz_sub (u v : AnisoOrliczSobolev E φ T) :
    (u - v).derivOrlicz = u.derivOrlicz - v.derivOrlicz := by rfl

@[simp] theorem coeFn_sub (u v : AnisoOrliczSobolev E φ T) :
    ((u - v : AnisoOrliczSobolev E φ T) : ℝ → E) = u - v := by
  ext t; by_cases hT : 0 ≤ T <;> simp [coeFn_apply, hT]

instance instSMul : SMul ℝ (AnisoOrliczSobolev E φ T) where
  smul c u :=
    { toCont := c • u.toCont
      derivOrlicz := c • u.derivOrlicz
      ftc := fun t ↦ by
        have hae : (fun s ↦ (c • u.derivOrlicz) s) =ᵐ[volume.restrict (Set.Ioo 0 T)]
            fun s ↦ c • u.derivOrlicz s := AnisoOrliczSpace.coeFn_smul c u.derivOrlicz
        have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ), (c • u.derivOrlicz) s =
            ∫ s in (0 : ℝ)..(t : ℝ), c • u.derivOrlicz s := by
          rw [intervalIntegral.integral_of_le t.property.1, intervalIntegral.integral_of_le
              t.property.1,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_ae measurableSet_Ioo
            (ae_imp_of_ae_restrict
              (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right t.property.2) hae))
        simp only [smul_apply, hint_eq, intervalIntegral.integral_smul,
          u.ftc t, smul_add] }

@[simp] theorem toCont_smul (c : ℝ) (u : AnisoOrliczSobolev E φ T) :
    (c • u).toCont = c • u.toCont := by rfl

@[simp] theorem derivOrlicz_smul (c : ℝ) (u : AnisoOrliczSobolev E φ T) :
    (c • u).derivOrlicz = c • u.derivOrlicz := by rfl

@[simp] theorem coeFn_smul (c : ℝ) (u : AnisoOrliczSobolev E φ T) :
    ((c • u : AnisoOrliczSobolev E φ T) : ℝ → E) = c • u := by
  ext t; by_cases hT : 0 ≤ T <;> simp [coeFn_apply, hT]

instance instAddCommGroup : AddCommGroup (AnisoOrliczSobolev E φ T) where
  add_assoc a b c := by ext t _ <;> simp [add_assoc]
  zero_add a := by ext t _ <;> simp
  add_zero a := by ext t _ <;> simp
  neg_add_cancel a := by ext t _ <;> simp
  add_comm a b := by ext t _ <;> simp [add_comm]
  sub_eq_add_neg a b := by ext t _ <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module ℝ (AnisoOrliczSobolev E φ T) where
  one_smul a := by ext t _ <;> simp
  mul_smul c d a := by ext t _ <;> simp [mul_smul]
  smul_zero c := by ext t _ <;> simp
  smul_add c a b := by ext t _ <;> simp [smul_add]
  add_smul c d a := by ext t _ <;> simp [add_smul]
  zero_smul a := by ext t _ <;> simp

/-- The anisotropic Orlicz–Sobolev norm on `AnisoOrliczSobolev E φ T`:
for `0 < T`, `‖u‖ = ‖u‖_{φ, (0, T)} + ‖u'‖_{φ, (0, T)}` (with endpoint boundary term `‖u 0‖`
included when `T ≤ 0` so definiteness holds unconditionally for all `T : ℝ`). -/
instance instNorm : Norm (AnisoOrliczSobolev E φ T) where
  norm u :=
    anisoLuxemburgNorm φ (fun t ↦ u t) (volume.restrict (Set.Ioo 0 T)) +
      ‖u.derivOrlicz‖ + (if 0 < T then 0 else ‖u 0‖)

theorem norm_def (u : AnisoOrliczSobolev E φ T) :
    ‖u‖ = anisoLuxemburgNorm φ (fun t ↦ u t) (volume.restrict (Set.Ioo 0 T)) +
      ‖u.derivOrlicz‖ + (if 0 < T then 0 else ‖u 0‖) := by rfl

/-- For `0 < T`, `‖u‖ = ‖u‖_{φ, (0, T)} + ‖u'‖_{φ, (0, T)}`. -/
@[simp] theorem norm_eq_of_pos (hT : 0 < T) (u : AnisoOrliczSobolev E φ T) :
    ‖u‖ = anisoLuxemburgNorm φ (fun t ↦ u t) (volume.restrict (Set.Ioo 0 T)) +
      ‖u.derivOrlicz‖ := by
  simp [norm_def, hT]

private lemma toOrlicz_zero : (0 : AnisoOrliczSobolev E φ T).toOrlicz = 0 := by
  ext
  refine (coeFn_toOrlicz 0).trans (EventuallyEq.trans ?_ AnisoOrliczSpace.coeFn_zero.symm)
  simp

private lemma toOrlicz_add (u v : AnisoOrliczSobolev E φ T) :
    (u + v).toOrlicz = u.toOrlicz + v.toOrlicz := by
  ext
  refine (coeFn_toOrlicz (u + v)).trans ?_
  rw [coeFn_add]
  exact ((coeFn_toOrlicz u).add (coeFn_toOrlicz v)).symm.trans
    (AnisoOrliczSpace.coeFn_add u.toOrlicz v.toOrlicz).symm

private lemma toOrlicz_neg (u : AnisoOrliczSobolev E φ T) :
    (-u).toOrlicz = -u.toOrlicz := by
  ext
  refine (coeFn_toOrlicz (-u)).trans ?_
  rw [coeFn_neg]
  exact (coeFn_toOrlicz u).neg.symm.trans (AnisoOrliczSpace.coeFn_neg u.toOrlicz).symm

private lemma toOrlicz_sub (u v : AnisoOrliczSobolev E φ T) :
    (u - v).toOrlicz = u.toOrlicz - v.toOrlicz := by
  rw [sub_eq_add_neg, toOrlicz_add, toOrlicz_neg, sub_eq_add_neg]

private lemma toOrlicz_smul (c : ℝ) (u : AnisoOrliczSobolev E φ T) :
    (c • u).toOrlicz = c • u.toOrlicz := by
  ext
  refine (coeFn_toOrlicz (c • u)).trans ?_
  rw [coeFn_smul]
  exact ((coeFn_toOrlicz u).const_smul c).symm.trans
    (AnisoOrliczSpace.coeFn_smul c u.toOrlicz).symm

/-- `AnisoOrliczSobolev E φ T` is a normed abelian group. -/
instance instNormedAddCommGroup : NormedAddCommGroup (AnisoOrliczSobolev E φ T) :=
  fast_instance%
  AddGroupNorm.toNormedAddCommGroup
    { toFun := (norm : AnisoOrliczSobolev E φ T → ℝ)
      map_zero' := by
        rw [norm_def, ← norm_toOrlicz, toOrlicz_zero, norm_zero, derivOrlicz_zero, norm_zero,
          coeFn_zero, Pi.zero_apply, norm_zero]
        simp
      neg' := fun u ↦ by
        rw [norm_def, norm_def, ← norm_toOrlicz, ← norm_toOrlicz, toOrlicz_neg, norm_neg,
          derivOrlicz_neg, norm_neg, coeFn_neg, Pi.neg_apply, norm_neg]
      add_le' := fun u v ↦ by
        rw [norm_def, norm_def, norm_def, ← norm_toOrlicz, ← norm_toOrlicz, ← norm_toOrlicz,
          toOrlicz_add, derivOrlicz_add, coeFn_add, Pi.add_apply]
        have h1 := norm_add_le u.toOrlicz v.toOrlicz
        have h2 := norm_add_le u.derivOrlicz v.derivOrlicz
        split_ifs with hT
        · linarith
        · linarith [norm_add_le (u 0) (v 0)]
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        rw [norm_def, ← norm_toOrlicz] at hu
        have hnn1 : 0 ≤ ‖u.toOrlicz‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖u.derivOrlicz‖ := norm_nonneg _
        have hnn3 : 0 ≤ if 0 < T then (0 : ℝ) else ‖u 0‖ := by split_ifs <;> positivity
        have h1 : u.toOrlicz = 0 := norm_eq_zero.1 (by linarith)
        have h2 : u.derivOrlicz = 0 := norm_eq_zero.1 (by linarith)
        ext t ht
        · by_cases hT : 0 < T
          · have hae : (u : ℝ → E) =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 :=
              (coeFn_toOrlicz u).symm.trans ((AnisoOrliczSpace.eq_zero_iff_ae_eq_zero).1 h1)
            have heqOn : EqOn (u : ℝ → E) 0 (Set.Ioo 0 T) :=
              Measure.eqOn_open_of_ae_eq hae isOpen_Ioo u.continuous.continuousOn
                continuous_zero.continuousOn
            have hcl : EqOn (u : ℝ → E) 0 (Set.Icc 0 T) :=
              heqOn.of_subset_closure u.continuous.continuousOn continuous_zero.continuousOn
                Set.Ioo_subset_Icc_self (closure_Ioo hT.ne).ge
            rw [hcl ht, coeFn_zero, Pi.zero_apply]
          · have h3 : ‖u 0‖ = 0 := by
              have h3' : (if 0 < T then (0 : ℝ) else ‖u 0‖) = 0 := by linarith
              simpa [hT] using h3'
            have ht0 : t = 0 := le_antisymm (ht.2.trans (not_lt.1 hT)) ht.1
            subst ht0
            rw [norm_eq_zero.1 h3, coeFn_zero, Pi.zero_apply]
        · rw [h2, derivOrlicz_zero] }

/-- `AnisoOrliczSobolev E φ T` is a normed real vector space. -/
instance instNormedSpace : NormedSpace ℝ (AnisoOrliczSobolev E φ T) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, ← norm_toOrlicz, ← norm_toOrlicz, toOrlicz_smul, norm_smul,
      derivOrlicz_smul, norm_smul, coeFn_smul, Pi.smul_apply, norm_smul]
    split_ifs with hT
    · simp [mul_add]
    · simp only [Real.norm_eq_abs]
      linarith

omit [FiniteDimensional ℝ E] in
private lemma l1_norm_le_anisoLuxemburgNorm {c₅ : ℝ} (hc₅ : 0 < c₅)
    (hP5 : ∀ x : E, c₅ * ‖x‖ ≤ φ x + 1) (hT : 0 < T)
    (d : AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T))) :
    ∫ s in Set.Ioo 0 T, ‖d s‖ ≤ c₅⁻¹ * (1 + T) * ‖d‖ := by
  rcases eq_or_ne ‖d‖ 0 with h0 | hne
  · have hae : (d : ℝ → E) =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 :=
      (AnisoOrliczSpace.eq_zero_iff_ae_eq_zero).1 (norm_eq_zero.1 h0)
    rw [setIntegral_eq_zero_of_ae_eq_zero
      (ae_imp_of_ae_restrict (hae.mono fun s hs ↦ by simp [hs])), h0, mul_zero]
  · have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
    have hmod := anisoModular_div_anisoLuxemburgNorm_le_one hφ.out
      (AnisoOrliczSpace.memAnisoOrlicz d) hne
    have hpt : ∀ s, ‖d s‖ ≤ (‖d‖ / c₅) * (φ (‖d‖⁻¹ • d s) + 1) := fun s ↦ by
      have h5 := hP5 (‖d‖⁻¹ • d s)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)] at h5
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₅]
      have hmul := mul_le_mul_of_nonneg_left h5 hpos.le
      have hcancel : ‖d‖ * (c₅ * (‖d‖⁻¹ * ‖d s‖)) = c₅ * ‖d s‖ := by
        field_simp [hpos.ne']
      linarith
    have hint_φ : IntegrableOn (fun s ↦ φ (‖d‖⁻¹ • d s)) (Set.Ioo 0 T) := by
      refine ⟨hφ.out.continuous.comp_aestronglyMeasurable
        ((AnisoOrliczSpace.aestronglyMeasurable d).const_smul _), ?_⟩
      change ∫⁻ s in Set.Ioo 0 T, ‖φ (‖d‖⁻¹ • d s)‖ₑ < ⊤
      have hcongr : ∫⁻ s in Set.Ioo 0 T, ‖φ (‖d‖⁻¹ • d s)‖ₑ =
          ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (φ (‖d‖⁻¹ • d s)) :=
        lintegral_congr fun s ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ.out.nonneg _)]
      rw [hcongr, ← anisoModular_apply]
      exact hmod.trans_lt ENNReal.one_lt_top
    have hmod_real : ∫ s in Set.Ioo 0 T, φ (‖d‖⁻¹ • d s) ≤ 1 := by
      rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one,
        ofReal_integral_eq_lintegral_ofReal hint_φ
          (Eventually.of_forall fun s ↦ hφ.out.nonneg _), ENNReal.ofReal_one, ← anisoModular_apply]
      exact hmod
    have hint_d : IntegrableOn (fun s ↦ ‖d s‖) (Set.Ioo 0 T) := by
      have h1 := (AnisoOrliczSpace.integrableOn_of_measure_ne_top d
        (s := Set.Ioo 0 T) (by simp)).norm
      simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo] using h1
    have hint_rhs : IntegrableOn (fun s ↦ (‖d‖ / c₅) * (φ (‖d‖⁻¹ • d s) + 1)) (Set.Ioo 0 T) :=
      (hint_φ.add (integrableOn_const (C := (1 : ℝ)) (hs := by simp))).const_mul (‖d‖ / c₅)
    calc ∫ s in Set.Ioo 0 T, ‖d s‖
        ≤ ∫ s in Set.Ioo 0 T, (‖d‖ / c₅) * (φ (‖d‖⁻¹ • d s) + 1) :=
          setIntegral_mono_on hint_d hint_rhs measurableSet_Ioo fun s _ ↦ hpt s
      _ = (‖d‖ / c₅) * ((∫ s in Set.Ioo 0 T, φ (‖d‖⁻¹ • d s)) +
            volume.real (Set.Ioo 0 T)) := by
          rw [integral_const_mul,
            integral_add hint_φ (integrableOn_const (C := (1 : ℝ)) (hs := by simp)),
            setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ (‖d‖ / c₅) * (1 + T) := by
          have hvol : volume.real (Set.Ioo 0 T) = T := by simp [Measure.real, hT.le]
          rw [hvol]; gcongr
      _ = c₅⁻¹ * (1 + T) * ‖d‖ := by ring

/-- Uniform `L^∞` bound on `[0, T]` for `AnisoOrliczSobolev E φ T` (`0 < T`). -/
theorem norm_apply_le (hT : 0 < T) :
    ∃ C > (0 : ℝ), ∀ (u : AnisoOrliczSobolev E φ T) {t : ℝ}, t ∈ Set.Icc 0 T →
      ‖u t‖ ≤ C * ‖u‖ := by
  obtain ⟨C_PW, _, hpw⟩ := aniso_poincare_wirtinger_norm_le hφ.out
  obtain ⟨c₅, hc₅, hP5⟩ := hφ.out.exists_pos_mul_norm_le_add_one
  refine ⟨max (T⁻¹ * (c₅⁻¹ * (1 + T))) (C_PW * max T 1), by positivity, fun u t ht ↦ ?_⟩
  have hmean_le : ‖intervalMean T u‖ ≤ T⁻¹ * (c₅⁻¹ * (1 + T)) * ‖u.toOrlicz‖ := by
    have hL1' : ∫ s in Set.Ioo 0 T, ‖u s‖ ≤ c₅⁻¹ * (1 + T) * ‖u.toOrlicz‖ := by
      have heq_int : ∫ s in Set.Ioo 0 T, ‖u s‖ = ∫ s in Set.Ioo 0 T, ‖u.toOrlicz s‖ :=
        setIntegral_congr_ae measurableSet_Ioo
          (ae_imp_of_ae_restrict ((coeFn_toOrlicz u).symm.mono fun s hs ↦ by rw [hs]))
      rw [heq_int]
      exact l1_norm_le_anisoLuxemburgNorm hc₅ hP5 hT u.toOrlicz
    rw [intervalMean_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hT),
      intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    calc T⁻¹ * ‖∫ s in Set.Ioo 0 T, u s‖
        ≤ T⁻¹ * ∫ s in Set.Ioo 0 T, ‖u s‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 hT.le)
      _ ≤ T⁻¹ * (c₅⁻¹ * (1 + T) * ‖u.toOrlicz‖) :=
          mul_le_mul_of_nonneg_left hL1' (inv_nonneg.2 hT.le)
      _ = T⁻¹ * (c₅⁻¹ * (1 + T)) * ‖u.toOrlicz‖ := by ring
  have hosc_le : ‖intervalOscillation T u t‖ ≤ C_PW * max T 1 * ‖u.derivOrlicz‖ :=
    hpw T hT u u.derivOrlicz (AnisoOrliczSpace.memAnisoOrlicz u.derivOrlicz)
      (fun s hs ↦ u.ftc_apply hs) t ht
  have hdecomp : u t = intervalMean T u + intervalOscillation T u t := by
    simp [intervalOscillation_apply]
  rw [hdecomp, norm_eq_of_pos hT, ← norm_toOrlicz]
  set M := max (T⁻¹ * (c₅⁻¹ * (1 + T))) (C_PW * max T 1)
  calc ‖intervalMean T u + intervalOscillation T u t‖
      ≤ ‖intervalMean T u‖ + ‖intervalOscillation T u t‖ := norm_add_le _ _
    _ ≤ T⁻¹ * (c₅⁻¹ * (1 + T)) * ‖u.toOrlicz‖ + C_PW * max T 1 * ‖u.derivOrlicz‖ :=
        add_le_add hmean_le hosc_le
    _ ≤ M * ‖u.toOrlicz‖ + M * ‖u.derivOrlicz‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = M * (‖u.toOrlicz‖ + ‖u.derivOrlicz‖) := by ring

private lemma tendsto_toOrlicz_of_tendsto_uniform_Icc {u : ℕ → AnisoOrliczSobolev E φ T}
    {u₀ : ℝ → E} (hu₀ : Continuous u₀)
    (hunif : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 T, ‖u n t - u₀ t‖ < ε) :
    Tendsto (fun n ↦ (u n).toOrlicz) atTop
      (𝓝 ((memAnisoOrlicz_of_continuousOn_Icc (φ := φ) (T := T)
        hu₀.continuousOn).toAnisoOrliczSpace u₀)) := by
  let f₀ := (memAnisoOrlicz_of_continuousOn_Icc (φ := φ) (T := T)
    hu₀.continuousOn).toAnisoOrliczSpace u₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, M, hM⟩ := hφ.out.exists_bdd_nhds_zero
  set s : ℝ := min 1 ((max M 0 * max T 0 + 1)⁻¹)
  have hs_pos : 0 < s := by positivity
  have hs_le_one : s ≤ 1 := min_le_left _ _
  have hs_bound : s * (max M 0 * max T 0) ≤ 1 := by
    have h1 : s ≤ (max M 0 * max T 0 + 1)⁻¹ := min_le_right _ _
    have h2 : 0 ≤ max M 0 * max T 0 := by positivity
    calc s * (max M 0 * max T 0)
        ≤ (max M 0 * max T 0 + 1)⁻¹ * (max M 0 * max T 0) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ ≤ 1 := by
          rw [inv_mul_eq_div, div_le_one (by positivity)]
          linarith
  obtain ⟨N, hN⟩ := hunif ((ε / 2) * (s * δ)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, AnisoOrliczSpace.norm_def]
  have hae_diff : (((u n).toOrlicz - f₀ : AnisoOrliczSpace E φ _) : ℝ → E) =ᵐ[
      volume.restrict (Set.Ioo 0 T)] fun t ↦ u n t - u₀ t :=
    (AnisoOrliczSpace.coeFn_sub (u n).toOrlicz f₀).trans
      ((coeFn_toOrlicz (u n)).sub (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _))
  rw [anisoLuxemburgNorm_congr_ae hae_diff, anisoLuxemburgNorm_apply]
  have he_le : anisoELuxemburgNorm φ (fun t ↦ u n t - u₀ t) (volume.restrict (Set.Ioo 0 T)) ≤
      ENNReal.ofReal (ε / 2) := by
    refine (anisoELuxemburgNorm_le_ofReal_iff hφ.out
      ((u n).continuous.sub hu₀).aestronglyMeasurable (by positivity)).2 ?_
    have hpt : ∀ t ∈ Set.Ioo 0 T,
        ENNReal.ofReal (φ ((ε / 2)⁻¹ • (u n t - u₀ t))) ≤ ENNReal.ofReal (s * max M 0) := by
      intro t ht
      have ht_icc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
      have hnorm : ‖(s⁻¹ * (ε / 2)⁻¹) • (u n t - u₀ t)‖ ≤ δ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc,
          inv_mul_le_iff₀ hs_pos, inv_mul_le_iff₀ (by positivity)]
        have := (hN n hn t ht_icc).le
        linarith [show (ε / 2) * (s * δ) = s * ((ε / 2) * δ) by ring]
      have hdiv2 : ε / 2 ≠ 0 := by positivity
      have hrew : (ε / 2)⁻¹ • (u n t - u₀ t) = s • ((s⁻¹ * (ε / 2)⁻¹) • (u n t - u₀ t)) := by
        rw [smul_smul]; congr 1; field_simp [hs_pos.ne', hdiv2]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hrew]
      refine (hφ.out.smul_le_of_le_one hs_pos.le hs_le_one _).trans ?_
      exact mul_le_mul_of_nonneg_left ((hM _ hnorm).trans (le_max_left M 0)) hs_pos.le
    rw [anisoModular_apply]
    calc ∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal (φ ((ε / 2)⁻¹ • (u n t - u₀ t)))
        ≤ ∫⁻ _ in Set.Ioo 0 T, ENNReal.ofReal (s * max M 0) :=
          setLIntegral_mono' measurableSet_Ioo hpt
      _ = ENNReal.ofReal (s * max M 0) * volume (Set.Ioo 0 T) := setLIntegral_const _ _
      _ ≤ 1 := by
          by_cases hT : 0 ≤ T
          · rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity),
              ← max_eq_left hT, mul_assoc]
            exact ENNReal.ofReal_le_one.2 hs_bound
          · rw [Set.Ioo_eq_empty (not_lt.2 (not_le.1 hT).le), measure_empty, mul_zero]
            exact zero_le_one
  have hreal_le : (anisoELuxemburgNorm φ (fun t ↦ u n t - u₀ t)
      (volume.restrict (Set.Ioo 0 T))).toReal ≤ ε / 2 := by
    simpa [show (0 : ℝ) ≤ ε / 2 by positivity] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he_le
  exact hreal_le.trans_lt (by linarith)

/-- **Banach completeness** of `AnisoOrliczSobolev E φ T` for all `T : ℝ`. -/
instance instCompleteSpace : CompleteSpace (AnisoOrliczSobolev E φ T) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hder_cauchy : CauchySeq (fun n ↦ (u n).derivOrlicz) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm, ← derivOrlicz_sub]
    have hle : ‖(u n - u m).derivOrlicz‖ ≤ ‖u n - u m‖ := by
      rw [norm_def]
      have h1 : 0 ≤ anisoLuxemburgNorm φ (fun t ↦ (u n - u m) t)
          (volume.restrict (Set.Ioo 0 T)) := anisoLuxemburgNorm_nonneg _ _ _
      have h2 : 0 ≤ if 0 < T then (0 : ℝ) else ‖(u n - u m) 0‖ := by split_ifs <;> positivity
      linarith
    exact hle.trans_lt (by simpa [dist_eq_norm] using hN n hn m hm)
  obtain ⟨w', hw'_tend⟩ := cauchySeq_tendsto_of_complete hder_cauchy
  by_cases hT : 0 < T
  · obtain ⟨C, hC, hbd⟩ := norm_apply_le (E := E) (φ := φ) hT
    have hpt_cauchy : ∀ t ∈ Set.Icc 0 T, CauchySeq (fun n ↦ u n t) := fun t ht ↦ by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / C) (div_pos hε hC)
      refine ⟨N, fun n hn m hm ↦ ?_⟩
      rw [dist_eq_norm, ← Pi.sub_apply, ← coeFn_sub]
      calc ‖(u n - u m) t‖ ≤ C * ‖u n - u m‖ := hbd (u n - u m) ht
        _ < C * (ε / C) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN n hn m hm) hC
        _ = ε := mul_div_cancel₀ _ hC.ne'
    choose g hg_tend using fun t : Set.Icc 0 T ↦ cauchySeq_tendsto_of_complete
        (hpt_cauchy t.val t.property)
    have hunif_lim : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ t : Set.Icc 0 T,
        ‖u n t - g t‖ < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ((ε / 2) / C) (by positivity)
      refine ⟨N, fun n hn t ↦ ?_⟩
      have hlim_m : Tendsto (fun m ↦ ‖u n t - u m t‖) atTop (𝓝 ‖u n t - g t‖) :=
        (tendsto_const_nhds.sub (hg_tend t)).norm
      have hle : ‖u n t - g t‖ ≤ ε / 2 :=
        le_of_tendsto' (hlim_m.comp (tendsto_add_atTop_nat N)) fun k ↦ by
          have hm : N ≤ k + N := Nat.le_add_left N k
          change ‖u n t - u (k + N) t‖ ≤ ε / 2
          rw [← Pi.sub_apply, ← coeFn_sub]
          have hnm : ‖u n - u (k + N)‖ ≤ (ε / 2) / C := by
            simpa [dist_eq_norm] using (hN n hn (k + N) hm).le
          calc ‖(u n - u (k + N)) t‖ ≤ C * ‖u n - u (k + N)‖ := hbd (u n - u (k + N)) t.property
            _ ≤ C * ((ε / 2) / C) := mul_le_mul_of_nonneg_left hnm hC.le
            _ = ε / 2 := mul_div_cancel₀ _ hC.ne'
      linarith
    have hg_cont : Continuous g := by
      rw [Metric.continuous_iff]
      intro t₀ ε hε
      obtain ⟨N, hN⟩ := hunif_lim (ε / 3) (by positivity)
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuous_iff.1
        ((u N).continuous.comp continuous_subtypeVal) t₀ (ε / 3) (by positivity)
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      simp only [dist_eq_norm] at hδ_cont ⊢
      have h1 := hN N le_rfl t
      have h2 := hδ_cont t ht
      dsimp only [Function.comp_apply] at h2
      have h3 := hN N le_rfl t₀
      have htri : ‖g t - g t₀‖ ≤ ‖u N t - g t‖ + ‖u N t - u N t₀‖ + ‖u N t₀ - g t₀‖ := by
        calc ‖g t - g t₀‖ = ‖-(u N t - g t) + (u N t - u N t₀) + (u N t₀ - g t₀)‖ := by
              congr 1; abel
          _ ≤ ‖-(u N t - g t) + (u N t - u N t₀)‖ + ‖u N t₀ - g t₀‖ := norm_add_le _ _
          _ ≤ ‖-(u N t - g t)‖ + ‖u N t - u N t₀‖ + ‖u N t₀ - g t₀‖ := by
              linarith [norm_add_le (-(u N t - g t)) (u N t - u N t₀)]
          _ = ‖u N t - g t‖ + ‖u N t - u N t₀‖ + ‖u N t₀ - g t₀‖ := by rw [norm_neg]
      linarith
    have hg_ftc : ∀ t : Set.Icc 0 T,
        g t = g ⟨0, Set.left_mem_Icc.2 hT.le⟩ + ∫ s in (0 : ℝ)..(t : ℝ), w' s := by
      intro t
      have hlim_lhs : Tendsto (fun n ↦ u n t) atTop (𝓝 (g t)) := hg_tend t
      have hlim_0 : Tendsto (fun n ↦ u n 0) atTop (𝓝 (g ⟨0, Set.left_mem_Icc.2 hT.le⟩)) :=
        hg_tend ⟨0, Set.left_mem_Icc.2 hT.le⟩
      have hlim_int : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(t : ℝ), (u n).derivOrlicz s) atTop
          (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), w' s)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨c₅, hc₅, hP5⟩ := hφ.out.exists_pos_mul_norm_le_add_one
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hw'_tend (ε / (c₅⁻¹ * (1 + T))) (by positivity)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hint_diff : (∫ s in (0 : ℝ)..(t : ℝ), (u n).derivOrlicz s) -
            (∫ s in (0 : ℝ)..(t : ℝ), w' s) =
            ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), ((u n).derivOrlicz - w') s := by
          have hsub : Set.uIcc (0 : ℝ) (t : ℝ) ⊆ Set.uIcc 0 T :=
            uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT.le]; exact t.property)
          have hi1 : IntervalIntegrable (fun s ↦ (u n).derivOrlicz s) volume (0 : ℝ) (t : ℝ) :=
            ((u n).intervalIntegrable_deriv hT.le).mono_set hsub
          have hi2 : IntervalIntegrable (fun s ↦ w' s) volume (0 : ℝ) (t : ℝ) := by
            rw [intervalIntegrable_iff_integrableOn_Ioo_of_le t.property.1]
            have hw'_int : IntegrableOn (fun s ↦ w' s) (Set.Ioo 0 T) := by
              simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo] using
                AnisoOrliczSpace.integrableOn_of_measure_ne_top w' (s := Set.Ioo 0 T) (by simp)
            exact hw'_int.mono_set (Set.Ioo_subset_Ioo_right t.property.2)
          rw [← intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_of_le t.property.1,
            integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_ae measurableSet_Ioo
            (ae_imp_of_ae_restrict
              ((ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right t.property.2)
                (AnisoOrliczSpace.coeFn_sub (u n).derivOrlicz w')).mono fun _ hs ↦ hs.symm))
        simp only [dist_eq_norm, hint_diff]
        have hint_d_int : IntegrableOn (fun s ↦ ‖((u n).derivOrlicz - w') s‖) (Set.Ioo 0 T) := by
          simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo] using
            (AnisoOrliczSpace.integrableOn_of_measure_ne_top
              ((u n).derivOrlicz - w') (s := Set.Ioo 0 T) (by simp)).norm
        have hnorm_le : ‖∫ s in Set.Ioo (0 : ℝ) (t : ℝ), ((u n).derivOrlicz - w') s‖ ≤
            ∫ s in Set.Ioo 0 T, ‖((u n).derivOrlicz - w') s‖ :=
          (norm_integral_le_integral_norm _).trans
            (setIntegral_mono_set hint_d_int
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall (Set.Ioo_subset_Ioo_right t.property.2)))
        have hd_lt : ‖(u n).derivOrlicz - w'‖ < ε / (c₅⁻¹ * (1 + T)) := by
          simpa [dist_eq_norm] using hN n hn
        calc ‖∫ s in Set.Ioo (0 : ℝ) (t : ℝ), ((u n).derivOrlicz - w') s‖
            ≤ ∫ s in Set.Ioo 0 T, ‖((u n).derivOrlicz - w') s‖ := hnorm_le
          _ ≤ c₅⁻¹ * (1 + T) * ‖(u n).derivOrlicz - w'‖ :=
              l1_norm_le_anisoLuxemburgNorm hc₅ hP5 hT ((u n).derivOrlicz - w')
          _ < c₅⁻¹ * (1 + T) * (ε / (c₅⁻¹ * (1 + T))) :=
              mul_lt_mul_of_pos_left hd_lt (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      have heq_fn : (fun n ↦ u n t) =
          fun n ↦ u n 0 + ∫ s in (0 : ℝ)..(t : ℝ), (u n).derivOrlicz s :=
        funext fun n ↦ (u n).ftc_apply t.property
      rw [heq_fn] at hlim_lhs
      exact tendsto_nhds_unique hlim_lhs (hlim_0.add hlim_int)
    let u₀ : AnisoOrliczSobolev E φ T :=
      { toCont := ⟨g, hg_cont⟩
        derivOrlicz := w'
        ftc := hg_ftc }
    refine ⟨u₀, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : (fun n ↦ ‖u n - u₀‖) =
        fun n ↦ ‖(u n).toOrlicz - u₀.toOrlicz‖ + ‖(u n).derivOrlicz - w'‖ := by
      ext n
      rw [norm_eq_of_pos hT, ← norm_toOrlicz, toOrlicz_sub, derivOrlicz_sub]
    rw [hnorm_eq]
    have hlim_zero : Tendsto (fun n ↦ ‖(u n).toOrlicz - u₀.toOrlicz‖) atTop (𝓝 0) := by
      have hunif_icc : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 T, ‖u n t - u₀ t‖ < ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := hunif_lim ε hε
        refine ⟨N, fun n hn t ht ↦ ?_⟩
        have hu₀t : u₀ t = g ⟨t, ht⟩ := apply_eq_toCont u₀ ht
        rw [hu₀t]
        exact hN n hn ⟨t, ht⟩
      exact tendsto_iff_norm_sub_tendsto_zero.1
        (tendsto_toOrlicz_of_tendsto_uniform_Icc u₀.continuous hunif_icc)
    simpa using hlim_zero.add (tendsto_iff_norm_sub_tendsto_zero.1 hw'_tend)
  · rcases lt_or_eq_of_le (not_lt.1 hT) with hT_neg | rfl
    · have hemp : IsEmpty (Set.Icc 0 T) := ⟨fun x ↦ by linarith [x.property.1, x.property.2]⟩
      let u₀ : AnisoOrliczSobolev E φ T :=
        { toCont := ⟨fun x ↦ hemp.elim x, continuous_of_discreteTopology⟩
          derivOrlicz := w'
          ftc := fun x ↦ hemp.elim x }
      refine ⟨u₀, ?_⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm_eq : (fun n ↦ ‖u n - u₀‖) = fun n ↦ ‖(u n).derivOrlicz - w'‖ := by
        ext n
        simp only [norm_def, hT, ↓reduceIte, derivOrlicz_sub]
        have hvol : volume.restrict (Set.Ioo 0 T) = 0 := by
          rw [Set.Ioo_eq_empty (by linarith), Measure.restrict_empty]
        have hae0 : (fun t ↦ (u n - u₀) t) =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
          rw [hvol, Filter.EventuallyEq, Filter.Eventually, ae_zero]; simp
        have h0 : anisoLuxemburgNorm φ (fun t ↦ (u n - u₀) t)
            (volume.restrict (Set.Ioo 0 T)) = 0 := by
          rw [anisoLuxemburgNorm_congr_ae hae0, anisoLuxemburgNorm_zero hφ.out.map_zero]
        have h0_eval : (u n - u₀) 0 = 0 := by
          simp [coeFn_apply, not_le.2 hT_neg]
        rw [h0, h0_eval, norm_zero, zero_add, add_zero]
      rw [hnorm_eq]
      exact tendsto_iff_norm_sub_tendsto_zero.1 hw'_tend
    · have h0_cauchy : CauchySeq (fun n ↦ u n 0) := by
        rw [Metric.cauchySeq_iff] at hu ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hu ε hε
        refine ⟨N, fun n hn m hm ↦ ?_⟩
        rw [dist_eq_norm, ← Pi.sub_apply, ← coeFn_sub]
        have hle : ‖(u n - u m) 0‖ ≤ ‖u n - u m‖ := by
          simp only [norm_def, lt_irrefl (0 : ℝ), ↓reduceIte]
          have h1 : 0 ≤ anisoLuxemburgNorm φ (fun t ↦ (u n - u m) t)
              (volume.restrict (Set.Ioo 0 0)) := anisoLuxemburgNorm_nonneg _ _ _
          have h2 : 0 ≤ ‖(u n - u m).derivOrlicz‖ := norm_nonneg _
          linarith
        exact hle.trans_lt (by simpa [dist_eq_norm] using hN n hn m hm)
      obtain ⟨c₀, hc₀_tend⟩ := cauchySeq_tendsto_of_complete h0_cauchy
      let u₀ : AnisoOrliczSobolev E φ 0 :=
        { toCont := ⟨fun _ ↦ c₀, continuous_const⟩
          derivOrlicz := w'
          ftc := fun x ↦ by
            have hx : (x : ℝ) = 0 := le_antisymm x.property.2 x.property.1
            simp [hx] }
      refine ⟨u₀, ?_⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm_eq : (fun n ↦ ‖u n - u₀‖) =
          fun n ↦ ‖(u n).derivOrlicz - w'‖ + ‖u n 0 - c₀‖ := by
        ext n
        simp only [norm_def, lt_irrefl (0 : ℝ), ↓reduceIte, derivOrlicz_sub]
        have hvol : volume.restrict (Set.Ioo (0 : ℝ) 0) = 0 := by
          rw [Set.Ioo_self, Measure.restrict_empty]
        have hae0 : (fun t ↦ (u n - u₀) t) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 0)] 0 := by
          rw [hvol, Filter.EventuallyEq, Filter.Eventually, ae_zero]; simp
        have h0 : anisoLuxemburgNorm φ (fun t ↦ (u n - u₀) t)
            (volume.restrict (Set.Ioo (0 : ℝ) 0)) = 0 := by
          rw [anisoLuxemburgNorm_congr_ae hae0, anisoLuxemburgNorm_zero hφ.out.map_zero]
        have hu₀0 : u₀ 0 = c₀ := apply_eq_toCont u₀ (Set.left_mem_Icc.2 le_rfl)
        rw [h0, zero_add, coeFn_sub, Pi.sub_apply, hu₀0]
      rw [hnorm_eq]
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hw'_tend).add
        (tendsto_iff_norm_sub_tendsto_zero.1 hc₀_tend)

end AnisoOrliczSobolev

section Witnesses

/-- **Nontriviality witness 1**: for any finite-valued Trudinger $G$-function `φ`, `0 < T`, and
nonzero `c : E`, `AnisoOrliczSobolev E φ T` contains the nonzero constant path `t ↦ c`. -/
theorem nontrivial_anisoOrliczSobolev_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} [Fact (IsRealGFunction φ)]
    {T : ℝ} (hT : 0 < T) {c : E} (hc : c ≠ 0) :
    ∃ u : AnisoOrliczSobolev E φ T, u ≠ 0 := by
  let u : AnisoOrliczSobolev E φ T :=
    { toCont := ⟨fun _ ↦ c, continuous_const⟩
      derivOrlicz := 0
      ftc := fun t ↦ by
        have hae : (fun s ↦ ((0 : AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T))) s)) =ᵐ[
            volume.restrict (Set.Ioo 0 T)] 0 := AnisoOrliczSpace.coeFn_zero
        rw [intervalIntegral.integral_of_le t.property.1, integral_Ioc_eq_integral_Ioo]
        have hint0 : ∫ s in Set.Ioo 0 (t : ℝ),
            ((0 : AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T))) s) = 0 :=
          setIntegral_eq_zero_of_ae_eq_zero
            (ae_imp_of_ae_restrict
              (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right t.property.2) hae))
        change c = c + ∫ s in Set.Ioo 0 (t : ℝ),
          ((0 : AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T))) s)
        rw [hint0, add_zero] }
  refine ⟨u, fun hu0 ↦ ?_⟩
  have h0 : u 0 = (0 : AnisoOrliczSobolev E φ T) 0 := by rw [hu0]
  rw [AnisoOrliczSobolev.apply_eq_toCont u (Set.left_mem_Icc.2 hT.le),
    AnisoOrliczSobolev.coeFn_zero] at h0
  exact hc h0

/-- **Nontriviality witness 2**: for any finite-valued Trudinger $G$-function `φ`, `0 < T`, and
nonzero `c : E`, `AnisoOrliczSobolev E φ T` contains the affine path `t ↦ t • c` with nonzero
derivative `t ↦ c`. -/
theorem nontrivial_anisoOrliczSobolev_linear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} [Fact (IsRealGFunction φ)]
    {T : ℝ} (hT : 0 < T) {c : E} (hc : c ≠ 0) :
    ∃ u : AnisoOrliczSobolev E φ T, u.derivOrlicz ≠ 0 := by
  let d : AnisoOrliczSpace E φ (volume.restrict (Set.Ioo 0 T)) :=
    (memAnisoOrlicz_of_continuousOn_Icc (φ := φ) (T := T)
      (continuous_const (y := c)).continuousOn).toAnisoOrliczSpace (fun _ ↦ c)
  let u : AnisoOrliczSobolev E φ T :=
    { toCont := ⟨fun t : Set.Icc 0 T ↦ (t : ℝ) • c,
        continuous_subtypeVal.smul continuous_const⟩
      derivOrlicz := d
      ftc := fun t ↦ by
        have hae : (fun s ↦ d s) =ᵐ[volume.restrict (Set.Ioo 0 T)] fun _ ↦ c :=
          AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _
        have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ), d s = ∫ _ in (0 : ℝ)..(t : ℝ), c := by
          rw [intervalIntegral.integral_of_le t.property.1, intervalIntegral.integral_of_le
              t.property.1,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_ae measurableSet_Ioo
            (ae_imp_of_ae_restrict
              (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right t.property.2) hae))
        rw [hint_eq, intervalIntegral.integral_const, sub_zero]
        change (t : ℝ) • c = (0 : ℝ) • c + (t : ℝ) • c
        rw [zero_smul, zero_add] }
  refine ⟨u, fun hd0 ↦ ?_⟩
  have hT_eq : u T = u 0 := by
    rw [u.ftc_apply (Set.right_mem_Icc.2 hT.le)]
    have hae : (fun s ↦ d s) =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
      have h0 : d = 0 := hd0
      rw [h0]; exact AnisoOrliczSpace.coeFn_zero
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    have hint0 : ∫ s in Set.Ioo 0 T, d s = 0 :=
      setIntegral_eq_zero_of_ae_eq_zero (ae_imp_of_ae_restrict hae)
    change u 0 + ∫ s in Set.Ioo 0 T, d s = u 0
    rw [hint0, add_zero]
  rw [AnisoOrliczSobolev.apply_eq_toCont u (Set.right_mem_Icc.2 hT.le),
    AnisoOrliczSobolev.apply_eq_toCont u (Set.left_mem_Icc.2 hT.le)] at hT_eq
  change T • c = (0 : ℝ) • c at hT_eq
  simp only [zero_smul, smul_eq_zero, hT.ne', hc, or_self] at hT_eq

end Witnesses

end AnisoOrliczSobolevSpace

end

end MeasureTheory
