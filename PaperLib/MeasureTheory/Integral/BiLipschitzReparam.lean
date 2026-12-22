module

public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Integral.Scheffe

/-!
# Bi-Lipschitz One-Dimensional Reparametrizations and Shrinking-Complement Integral Convergence

This module develops reusable one-dimensional measure-theoretic reparametrization and convergence
infrastructure on compact intervals:
1. Bi-Lipschitz monotone reparametrizations `TauCeti.reparamMap` and their exact interval inverses
   `TauCeti.reparamInv`, with sharp difference bounds, Lipschitz constants, absolute continuity,
   and almost-everywhere derivatives.
2. Extended-valued `lintegral` and Bochner `integral` change-of-variables formulas over images of
   measurable subsets, image volume identities, displacement bounds from the identity, and the
   almost-everywhere chain rule for Lipschitz curves composed with `reparamInv`.
3. Continuous cumulative Lebesgue-measure slicing `TauCeti.exists_Icc_inter_volume_eq` via the
   intermediate value theorem.
4. Dominated and Scheffé-type convergence of set integrals over measurable subsets with shrinking
   complement, together with a concrete sharpness counterexample refuting the undominated claim.

## Main declarations

- `TauCeti.reparamMap`, `TauCeti.reparamInv`: monotone integral reparametrization and its exact
  interval inverse.
- `TauCeti.reparamMap_sub_bounds`, `TauCeti.strictMonoOn_reparamMap`,
  `TauCeti.lipschitzOnWith_reparamMap`, `TauCeti.absolutelyContinuousOnInterval_reparamMap`,
  `TauCeti.image_Icc_reparamMap`, `TauCeti.ae_hasDerivAt_reparamMap`.
- `TauCeti.reparamInv_reparamMap`, `TauCeti.reparamMap_reparamInv`,
  `TauCeti.strictMonoOn_reparamInv`, `TauCeti.lipschitzOnWith_reparamInv`,
  `TauCeti.absolutelyContinuousOnInterval_reparamInv`, `TauCeti.ae_hasDerivAt_reparamInv`.
- `TauCeti.measurableSet_image_reparamMap`, `TauCeti.setLIntegral_image_reparamMap`,
  `TauCeti.volume_image_reparamMap`, `TauCeti.setIntegral_image_reparamMap`.
- `TauCeti.lipschitzOnWith_comp_reparamInv`, `TauCeti.ae_deriv_comp_reparamInv`,
  `TauCeti.abs_reparamMap_sub_self_le`, `TauCeti.abs_reparamInv_sub_self_le`.
- `TauCeti.exists_Icc_inter_volume_eq`: intermediate-value slice selection for Lebesgue volume.
- `TauCeti.tendsto_setLIntegral_of_dominated_of_tendsto_measure_sdiff`,
  `TauCeti.tendsto_setIntegral_of_dominated_of_tendsto_measure_sdiff`,
  `TauCeti.tendsto_setIntegral_of_nonneg_of_tendsto_integral_of_tendsto_measure_sdiff`,
  `TauCeti.exists_counterexample_undominated_shrinking_complement`.

## References

* Carlo Mariconda, *Non-occurrence of gap for one-dimensional non autonomous functionals*,
  arXiv:2201.06155 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology

namespace TauCeti

section BiLipschitzReparam

/-- One-dimensional monotone reparametrization anchored at $t$ with speed $w$, given by
$\varphi(s) = t + \int_t^s w(u)\,du$. -/
noncomputable def reparamMap (t : ℝ) (w : ℝ → ℝ) (s : ℝ) : ℝ :=
  t + ∫ u in t..s, w u

/-- Definitional formula for `reparamMap`. -/
@[simp, grind =]
theorem reparamMap_def (t : ℝ) (w : ℝ → ℝ) (s : ℝ) :
    reparamMap t w s = t + ∫ u in t..s, w u := by rfl

/-- `reparamMap t w` fixes the left endpoint $t$. -/
theorem reparamMap_left (t : ℝ) (w : ℝ → ℝ) : reparamMap t w t = t := by
  simp

/-- Exact inverse of `reparamMap t w` on $[t, \varphi(T)]$, constructed via `Function.invFunOn`
on $[t, T]$. -/
noncomputable def reparamInv (t T : ℝ) (w : ℝ → ℝ) (u : ℝ) : ℝ :=
  Function.invFunOn (reparamMap t w) (Icc t T) u

/-- Definitional formula for `reparamInv`. -/
theorem reparamInv_def (t T : ℝ) (w : ℝ → ℝ) (u : ℝ) :
    reparamInv t T w u = Function.invFunOn (reparamMap t w) (Icc t T) u := by rfl

/-- Evaluation formula for `reparamInv`. -/
@[simp, grind =]
theorem reparamInv_apply (t T : ℝ) (w : ℝ → ℝ) (u : ℝ) :
    reparamInv t T w u = Function.invFunOn (reparamMap t w) (Icc t T) u := by rfl

private lemma integrableOn_Icc_of_measurable_bounded {t T c C : ℝ} {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    IntegrableOn w (Icc t T) volume := by
  refine Integrable.mono' (integrableOn_const (C := max |c| |C|) (hs := measure_Icc_lt_top.ne))
    hw_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_left |c| |C|)).trans ((neg_abs_le c).trans (hw_lo s hs)),
    (hw_hi s hs).trans ((le_abs_self C).trans (le_max_right |c| |C|))⟩

private lemma intervalIntegrable_of_sub_Icc {t T c C s₁ s₂ : ℝ} {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hs₁ : s₁ ∈ Icc t T) (hs₂ : s₂ ∈ Icc t T) :
    IntervalIntegrable w volume s₁ s₂ := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_Icc_of_measurable_bounded hw_meas hw_lo hw_hi).mono_set
    (uIoc_subset_uIcc.trans (Icc_subset_Icc (le_min hs₁.1 hs₂.1) (max_le hs₁.2 hs₂.2)))

/-- Sharp two-sided difference bounds for `reparamMap`: if $c \le w \le C$ on $[t, T]$ and
$t \le s_1 \le s_2 \le T$, then
$c (s_2 - s_1) \le \varphi(s_2) - \varphi(s_1) \le C (s_2 - s_1)$. -/
theorem reparamMap_sub_bounds {t T c C s₁ s₂ : ℝ} {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hs₁ : t ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ T) :
    c * (s₂ - s₁) ≤ reparamMap t w s₂ - reparamMap t w s₁ ∧
      reparamMap t w s₂ - reparamMap t w s₁ ≤ C * (s₂ - s₁) := by
  have htT : t ≤ T := hs₁.trans (hs₁₂.trans hs₂)
  have hmem₁ : s₁ ∈ Icc t T := ⟨hs₁, hs₁₂.trans hs₂⟩
  have hmem₂ : s₂ ∈ Icc t T := ⟨hs₁.trans hs₁₂, hs₂⟩
  have hint_ts₁ := intervalIntegrable_of_sub_Icc hw_meas hw_lo hw_hi ⟨le_rfl, htT⟩ hmem₁
  have hint_s₁₂ := intervalIntegrable_of_sub_Icc hw_meas hw_lo hw_hi hmem₁ hmem₂
  have hsub : reparamMap t w s₂ - reparamMap t w s₁ = ∫ u in s₁..s₂, w u := by
    simp only [reparamMap_def, add_sub_add_left_eq_sub]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_ts₁ hint_s₁₂]
    ring
  rw [hsub]
  have hlo : ∫ u in s₁..s₂, c ≤ ∫ u in s₁..s₂, w u :=
    intervalIntegral.integral_mono_on hs₁₂ intervalIntegrable_const hint_s₁₂ fun u hu ↦
      hw_lo u ⟨hs₁.trans hu.1, hu.2.trans hs₂⟩
  have hhi : ∫ u in s₁..s₂, w u ≤ ∫ u in s₁..s₂, C :=
    intervalIntegral.integral_mono_on hs₁₂ hint_s₁₂ intervalIntegrable_const fun u hu ↦
      hw_hi u ⟨hs₁.trans hu.1, hu.2.trans hs₂⟩
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using And.intro hlo hhi

private lemma monotoneOn_reparamMap_of_nonneg {t T c C : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hc : 0 ≤ c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) (hS : S ⊆ Icc t T) :
    MonotoneOn (reparamMap t w) S := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hb := (reparamMap_sub_bounds hw_meas hw_lo hw_hi (hS hs₁).1 hle (hS hs₂).2).1
  linarith [mul_nonneg hc (sub_nonneg.mpr hle)]

private lemma le_reparamMap_right {t T c C : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hc : 0 ≤ c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    t ≤ reparamMap t w T := by
  simpa [reparamMap_left] using monotoneOn_reparamMap_of_nonneg
    hc hw_meas hw_lo hw_hi Subset.rfl ⟨le_rfl, htT⟩ ⟨htT, le_rfl⟩ htT

private lemma lipschitzOnWith_of_monotoneOn_sub_le {f : ℝ → ℝ} {s : Set ℝ} {K : ℝ≥0}
    (hmono : MonotoneOn f s) (hsub : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f y - f x ≤ K * (y - x)) :
    LipschitzOnWith K f s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  wlog hle : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y hy x hx (le_of_not_ge hle)
  rw [Real.dist_eq, Real.dist_eq, ← abs_neg (f x - f y), neg_sub,
    abs_of_nonneg (sub_nonneg.mpr (hmono hx hy hle)),
    ← abs_neg (x - y), neg_sub, abs_of_nonneg (sub_nonneg.mpr hle)]
  exact hsub x hx y hy hle

/-- When $0 < c \le w \le C$ on $[t, T]$, `reparamMap t w` is strictly monotone on $[t, T]$. -/
theorem strictMonoOn_reparamMap {t T c C : ℝ} {w : ℝ → ℝ}
    (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    StrictMonoOn (reparamMap t w) (Icc t T) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  linarith [(reparamMap_sub_bounds hw_meas hw_lo hw_hi hs₁.1 hlt.le hs₂.2).1,
    mul_pos hc (sub_pos.mpr hlt)]

/-- When $0 \le c \le w \le C$ on $[t, T]$ (with $0 \le C$), `reparamMap t w` is $C$-Lipschitz
on $[t, T]$. -/
theorem lipschitzOnWith_reparamMap {t T c C : ℝ} {w : ℝ → ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    LipschitzOnWith ⟨C, hC⟩ (reparamMap t w) (Icc t T) :=
  lipschitzOnWith_of_monotoneOn_sub_le
    (monotoneOn_reparamMap_of_nonneg hc hw_meas hw_lo hw_hi Subset.rfl)
    fun _ hs₁ _ hs₂ hle ↦ (reparamMap_sub_bounds hw_meas hw_lo hw_hi hs₁.1 hle hs₂.2).2

/-- When $0 \le c \le w \le C$ on $[t, T]$ with $t \le T$, `reparamMap t w` is absolutely
continuous on $[t, T]$. -/
theorem absolutelyContinuousOnInterval_reparamMap {t T c C : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hc : 0 ≤ c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    AbsolutelyContinuousOnInterval (reparamMap t w) t T := by
  have hC : 0 ≤ C := hc.trans ((hw_lo t ⟨le_rfl, htT⟩).trans (hw_hi t ⟨le_rfl, htT⟩))
  have hlip : LipschitzOnWith ⟨C, hC⟩ (reparamMap t w) (uIcc t T) := by
    rw [uIcc_of_le htT]
    exact lipschitzOnWith_reparamMap hc hC hw_meas hw_lo hw_hi
  exact hlip.absolutelyContinuousOnInterval

/-- For $t \le T$ and $0 \le c \le w \le C$ on $[t, T]$, the image of $[t, T]$ under
`reparamMap t w` is $[t, \varphi(T)]$. -/
theorem image_Icc_reparamMap {t T c C : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hc : 0 ≤ c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    reparamMap t w '' Icc t T = Icc t (reparamMap t w T) := by
  have hC : 0 ≤ C := hc.trans ((hw_lo t ⟨le_rfl, htT⟩).trans (hw_hi t ⟨le_rfl, htT⟩))
  have hcont := (lipschitzOnWith_reparamMap hc hC hw_meas hw_lo hw_hi).continuousOn
  simpa [reparamMap_left] using hcont.image_Icc_of_monotoneOn htT
    (monotoneOn_reparamMap_of_nonneg hc hw_meas hw_lo hw_hi Subset.rfl)

/-- Almost everywhere on $[t, T]$, `reparamMap t w` has derivative $w(s)$ at $s$. -/
theorem ae_hasDerivAt_reparamMap {t T c C : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    ∀ᵐ s ∂volume.restrict (Icc t T), HasDerivAt (reparamMap t w) (w s) s := by
  have hint := intervalIntegrable_of_sub_Icc hw_meas hw_lo hw_hi ⟨le_rfl, htT⟩ ⟨htT, le_rfl⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hint.ae_hasDerivAt_integral] with s hs hs_mem
  have hs_uIcc : s ∈ uIcc t T := by rwa [uIcc_of_le htT]
  exact (hs hs_uIcc t left_mem_uIcc).const_add t

/-- Left-inverse identity: `reparamInv t T w (reparamMap t w s) = s` for every $s \in [t, T]$. -/
theorem reparamInv_reparamMap {t T c C : ℝ} {w : ℝ → ℝ}
    (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    ∀ s ∈ Icc t T, reparamInv t T w (reparamMap t w s) = s :=
  (strictMonoOn_reparamMap hc hw_meas hw_lo hw_hi).injOn.leftInvOn_invFunOn

/-- Right-inverse identity: `reparamMap t w (reparamInv t T w u) = u` for every
$u \in [t, \varphi(T)]$. -/
theorem reparamMap_reparamInv {t T c C : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hc : 0 ≤ c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    ∀ u ∈ Icc t (reparamMap t w T), reparamMap t w (reparamInv t T w u) = u := by
  have hsurj : SurjOn (reparamMap t w) (Icc t T) (Icc t (reparamMap t w T)) := by
    rw [SurjOn, image_Icc_reparamMap htT hc hw_meas hw_lo hw_hi]
  exact hsurj.rightInvOn_invFunOn

/-- `reparamInv t T w` maps $[t, \varphi(T)]$ into $[t, T]$. -/
theorem reparamInv_mapsTo {t T c C : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hc : 0 ≤ c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    MapsTo (reparamInv t T w) (Icc t (reparamMap t w T)) (Icc t T) := by
  have hsurj : SurjOn (reparamMap t w) (Icc t T) (Icc t (reparamMap t w T)) := by
    rw [SurjOn, image_Icc_reparamMap htT hc hw_meas hw_lo hw_hi]
  exact hsurj.mapsTo_invFunOn

/-- `reparamInv t T w` fixes the left endpoint $t$. -/
theorem reparamInv_left {t T c C : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    reparamInv t T w t = t := by
  simpa [reparamMap_left] using reparamInv_reparamMap hc hw_meas hw_lo hw_hi t ⟨le_rfl, htT⟩

/-- `reparamInv t T w` sends $\varphi(T)$ to the right endpoint $T$. -/
theorem reparamInv_right {t T c C : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    reparamInv t T w (reparamMap t w T) = T :=
  reparamInv_reparamMap hc hw_meas hw_lo hw_hi T ⟨htT, le_rfl⟩

/-- `reparamInv t T w` is strictly monotone on $[t, \varphi(T)]$. -/
theorem strictMonoOn_reparamInv {t T c C : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    StrictMonoOn (reparamInv t T w) (Icc t (reparamMap t w T)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hmaps := reparamInv_mapsTo htT hc.le hw_meas hw_lo hw_hi
  have hmono := (strictMonoOn_reparamMap hc hw_meas hw_lo hw_hi).monotoneOn
  by_contra hnotlt
  have hle := hmono (hmaps hu₂) (hmaps hu₁) (le_of_not_gt hnotlt)
  rw [reparamMap_reparamInv htT hc.le hw_meas hw_lo hw_hi u₁ hu₁,
    reparamMap_reparamInv htT hc.le hw_meas hw_lo hw_hi u₂ hu₂] at hle
  exact not_lt_of_ge hle hlt

/-- `reparamInv t T w` is $c^{-1}$-Lipschitz on $[t, \varphi(T)]$. -/
theorem lipschitzOnWith_reparamInv {t T c C : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    LipschitzOnWith ⟨c⁻¹, by positivity⟩ (reparamInv t T w) (Icc t (reparamMap t w T)) := by
  have hmaps := reparamInv_mapsTo htT hc.le hw_meas hw_lo hw_hi
  have hmono := (strictMonoOn_reparamInv htT hc hw_meas hw_lo hw_hi).monotoneOn
  refine lipschitzOnWith_of_monotoneOn_sub_le hmono fun u₁ hu₁ u₂ hu₂ hle ↦ ?_
  have hb := (reparamMap_sub_bounds hw_meas hw_lo hw_hi
    (hmaps hu₁).1 (hmono hu₁ hu₂ hle) (hmaps hu₂).2).1
  rw [reparamMap_reparamInv htT hc.le hw_meas hw_lo hw_hi u₁ hu₁,
    reparamMap_reparamInv htT hc.le hw_meas hw_lo hw_hi u₂ hu₂] at hb
  exact (le_inv_mul_iff₀ hc).mpr hb

/-- `reparamInv t T w` is absolutely continuous on $[t, \varphi(T)]$. -/
theorem absolutelyContinuousOnInterval_reparamInv {t T c C : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    AbsolutelyContinuousOnInterval (reparamInv t T w) t (reparamMap t w T) := by
  have hlip : LipschitzOnWith ⟨c⁻¹, by positivity⟩ (reparamInv t T w)
      (uIcc t (reparamMap t w T)) := by
    rw [uIcc_of_le (le_reparamMap_right htT hc.le hw_meas hw_lo hw_hi)]
    exact lipschitzOnWith_reparamInv htT hc hw_meas hw_lo hw_hi
  exact hlip.absolutelyContinuousOnInterval

private lemma volume_image_null_of_lipschitzOnWith {f : ℝ → ℝ} {s N : Set ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hNs : N ⊆ s) (hN0 : volume N = 0) :
    volume (f '' N) = 0 := by
  have hle := (hf.mono hNs).hausdorffMeasure_image_le zero_le_one
  rw [hausdorffMeasure_real, hN0, mul_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- Almost everywhere on $[t, \varphi(T)]$, `reparamInv t T w` has derivative
$(w(\psi(u)))^{-1}$ at $u$. -/
theorem ae_hasDerivAt_reparamInv {t T c C : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C) :
    ∀ᵐ u ∂volume.restrict (Icc t (reparamMap t w T)),
      HasDerivAt (reparamInv t T w) ((w (reparamInv t T w u))⁻¹) u := by
  have hC : 0 ≤ C := hc.le.trans ((hw_lo t ⟨le_rfl, htT⟩).trans (hw_hi t ⟨le_rfl, htT⟩))
  have hlipφ := lipschitzOnWith_reparamMap hc.le hC hw_meas hw_lo hw_hi
  have hlipψ := lipschitzOnWith_reparamInv htT hc hw_meas hw_lo hw_hi
  have hmaps := reparamInv_mapsTo htT hc.le hw_meas hw_lo hw_hi
  let B : Set ℝ := {s ∈ Icc t T | ¬ HasDerivAt (reparamMap t w) (w s) s}
  have hB0 : volume B = 0 := by
    have hae := ae_hasDerivAt_reparamMap htT hw_meas hw_lo hw_hi
    rw [ae_restrict_iff' measurableSet_Icc] at hae
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with s hs hsB using hsB.2 (hs hsB.1)
  have hnotB : ∀ᵐ u, u ∉ reparamMap t w '' B :=
    measure_eq_zero_iff_ae_notMem.mp
      (volume_image_null_of_lipschitzOnWith hlipφ (fun _ hs ↦ hs.1) hB0)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hnotB, volume.ae_ne t, volume.ae_ne (reparamMap t w T)] with u hu ut uT hu_mem
  have hnhds : Icc t (reparamMap t w T) ∈ 𝓝 u :=
    Icc_mem_nhds (lt_of_le_of_ne hu_mem.1 (Ne.symm ut)) (lt_of_le_of_ne hu_mem.2 uT)
  have hs_mem : reparamInv t T w u ∈ Icc t T := hmaps hu_mem
  have hderivφ : HasDerivAt (reparamMap t w) (w (reparamInv t T w u)) (reparamInv t T w u) :=
    not_not.mp fun hnot ↦ hu ⟨reparamInv t T w u, ⟨hs_mem, hnot⟩,
      reparamMap_reparamInv htT hc.le hw_meas hw_lo hw_hi u hu_mem⟩
  refine hderivφ.of_local_left_inverse (hlipψ.continuousOn.continuousAt hnhds)
    (hc.trans_le (hw_lo _ hs_mem)).ne' ?_
  filter_upwards [hnhds] with y hy
  exact reparamMap_reparamInv htT hc.le hw_meas hw_lo hw_hi y hy

/-- Concrete positive witness: for constant speed $w \equiv 2$ anchored at $0$,
$\varphi(s) = 2 s$. -/
theorem reparamMap_const_two (s : ℝ) :
    reparamMap 0 (fun _ ↦ (2 : ℝ)) s = 2 * s := by
  simp [reparamMap_def, mul_comm]

/-- Concrete positive witness: on $[0, 1]$ with constant speed $w \equiv 2$, the exact inverse
satisfies $\psi(u) = u / 2$ for every $u \in [0, 2]$. -/
theorem reparamInv_const_two {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 2) :
    reparamInv 0 1 (fun _ ↦ (2 : ℝ)) u = u / 2 := by
  have hu' : u ∈ Icc (0 : ℝ) (reparamMap 0 (fun _ ↦ (2 : ℝ)) 1) := by
    simpa [reparamMap_const_two] using hu
  have h := reparamMap_reparamInv (t := 0) (T := 1) (c := 2) (C := 2)
    zero_le_one (by norm_num) aestronglyMeasurable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) u hu'
  rw [reparamMap_const_two] at h
  linarith

end BiLipschitzReparam

section ChangeOfVariablesAndChainRule

/-- If $S \subseteq [t, T]$ is measurable and $0 \le c \le w \le C$ on $[t, T]$, then
$\varphi(S)$ is measurable. -/
theorem measurableSet_image_reparamMap {t T c C : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hc : 0 ≤ c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hS : MeasurableSet S) (hS_sub : S ⊆ Icc t T) :
    MeasurableSet (reparamMap t w '' S) :=
  hS.image_of_monotoneOn (monotoneOn_reparamMap_of_nonneg hc hw_meas hw_lo hw_hi hS_sub)

private lemma setLIntegral_image_reparamMap_aux {t T c C : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hS : MeasurableSet S) (hS_sub : S ⊆ Icc t T) :
    ∃ φ₁ : ℝ → ℝ, MeasurableEmbedding φ₁ ∧ EqOn φ₁ (reparamMap t w) (Icc t T) ∧
      volume.restrict (reparamMap t w '' S) =
        Measure.map φ₁ ((volume.restrict S).withDensity (fun τ ↦ ENNReal.ofReal (w τ))) := by
  let clamp : ℝ → ℝ := fun s ↦ max t (min T s)
  let φ₁ : ℝ → ℝ := fun s ↦ reparamMap t w (clamp s) + (s - clamp s)
  have hclamp_mem (s : ℝ) : clamp s ∈ Icc t T :=
    ⟨le_max_left _ _, max_le htT (min_le_left _ _)⟩
  have hclamp_mono : Monotone clamp := fun _ _ h ↦ max_le_max_left t (min_le_min_left T h)
  have hclamp_diff_mono : Monotone fun s ↦ s - clamp s := fun x y hxy ↦ by
    dsimp only [clamp]
    rcases min_cases T x with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩ <;>
      rcases min_cases T y with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩ <;>
      rw [hx₁, hy₁] <;>
      rcases max_cases t T with ⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩ <;>
      rcases max_cases t x with ⟨hxt₁, hxt₂⟩ | ⟨hxt₁, hxt₂⟩ <;>
      rcases max_cases t y with ⟨hyt₁, hyt₂⟩ | ⟨hyt₁, hyt₂⟩ <;>
      linarith
  have hC : 0 ≤ C := hc.le.trans ((hw_lo t ⟨le_rfl, htT⟩).trans (hw_hi t ⟨le_rfl, htT⟩))
  have hlip := lipschitzOnWith_reparamMap hc.le hC hw_meas hw_lo hw_hi
  have hsmono := strictMonoOn_reparamMap hc hw_meas hw_lo hw_hi
  have heq : EqOn φ₁ (reparamMap t w) (Icc t T) := fun s hs ↦ by
    have hcs : clamp s = s := by simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
    simp [φ₁, hcs]
  have hcont₁ : Continuous φ₁ := by
    have hcont_clamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    exact (hlip.continuousOn.comp_continuous hcont_clamp hclamp_mem).add
      (continuous_id.sub hcont_clamp)
  have hsmono₁ : StrictMono φ₁ := fun x y hxy ↦ by
    rcases eq_or_lt_of_le (hclamp_mono hxy.le) with hceq | hclt
    · dsimp only [φ₁]; rw [hceq]; linarith
    · exact add_lt_add_of_lt_of_le (hsmono (hclamp_mem x) (hclamp_mem y) hclt)
        (hclamp_diff_mono hxy.le)
  have hemb : MeasurableEmbedding φ₁ := hcont₁.measurableEmbedding hsmono₁.injective
  refine ⟨φ₁, hemb, heq, ?_⟩
  have hac := absolutelyContinuousOnInterval_reparamMap htT hc.le hw_meas hw_lo hw_hi
  have hmap := hac.map_withDensity_deriv_of_monotoneOn htT hsmono.monotoneOn
  rw [reparamMap_left] at hmap
  have hae_eq : reparamMap t w =ᵐ[(volume.restrict (Icc t T)).withDensity
      (fun τ ↦ ENNReal.ofReal (deriv (reparamMap t w) τ))] φ₁ :=
    withDensity_absolutelyContinuous _ _
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦ (heq hs).symm)
  rw [Measure.map_congr hae_eq] at hmap
  have hwd_eq : (volume.restrict (Icc t T)).withDensity
      (fun τ ↦ ENNReal.ofReal (deriv (reparamMap t w) τ)) =
      (volume.restrict (Icc t T)).withDensity (fun τ ↦ ENNReal.ofReal (w τ)) :=
    withDensity_congr_ae ((ae_hasDerivAt_reparamMap htT hw_meas hw_lo hw_hi).mono fun _ hτ ↦
      congrArg ENNReal.ofReal hτ.deriv)
  rw [hwd_eq] at hmap
  have hφS_meas := measurableSet_image_reparamMap hc.le hw_meas hw_lo hw_hi hS hS_sub
  have hφS_sub : reparamMap t w '' S ⊆ Icc t (reparamMap t w T) := by
    rw [← image_Icc_reparamMap htT hc.le hw_meas hw_lo hw_hi]
    exact image_mono hS_sub
  ext A hA
  have hB : MeasurableSet (A ∩ reparamMap t w '' S) := hA.inter hφS_meas
  rw [Measure.restrict_apply hA, ← inter_eq_left.mpr (inter_subset_right.trans hφS_sub),
    ← Measure.restrict_apply hB, ← hmap, Measure.map_apply hemb.measurable hB,
    Measure.map_apply hemb.measurable hA, withDensity_apply _ (hemb.measurable hB),
    withDensity_apply _ (hemb.measurable hA)]
  have hpre : φ₁ ⁻¹' (A ∩ reparamMap t w '' S) ∩ Icc t T = φ₁ ⁻¹' A ∩ S := by
    ext τ
    simp only [mem_inter_iff, mem_preimage, mem_image]
    refine ⟨?_, fun ⟨hAτ, hτS⟩ ↦ ⟨⟨hAτ, τ, hτS, (heq (hS_sub hτS)).symm⟩, hS_sub hτS⟩⟩
    rintro ⟨⟨hAτ, s, hsS, hs_eq⟩, _⟩
    rw [← heq (hS_sub hsS)] at hs_eq
    exact ⟨hAτ, hsmono₁.injective hs_eq ▸ hsS⟩
  rw [Measure.restrict_restrict (hemb.measurable hB), hpre,
    Measure.restrict_restrict (hemb.measurable hA)]

/-- Extended-valued Lebesgue change-of-variables formula on measurable subsets $S \subseteq [t, T]$
under `reparamMap t w` (requiring no measurability assumption on
$f : \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$). -/
theorem setLIntegral_image_reparamMap {t T c C : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hS : MeasurableSet S) (hS_sub : S ⊆ Icc t T) (f : ℝ → ℝ≥0∞) :
    ∫⁻ u in reparamMap t w '' S, f u =
      ∫⁻ τ in S, ENNReal.ofReal (w τ) * f (reparamMap t w τ) := by
  obtain ⟨φ₁, hemb, heq, hres⟩ :=
    setLIntegral_image_reparamMap_aux htT hc hw_meas hw_lo hw_hi hS hS_sub
  rw [hres, hemb.lintegral_map, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    (hw_meas.mono_set hS_sub).aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun hS fun τ hτ ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [heq (hS_sub hτ)]

/-- Volume of the image $\varphi(S)$ of a measurable subset $S \subseteq [t, T]$ under
`reparamMap t w`. -/
theorem volume_image_reparamMap {t T c C : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hS : MeasurableSet S) (hS_sub : S ⊆ Icc t T) :
    volume (reparamMap t w '' S) = ∫⁻ τ in S, ENNReal.ofReal (w τ) := by
  simpa using setLIntegral_image_reparamMap htT hc hw_meas hw_lo hw_hi hS hS_sub 1

/-- Bochner set-integral change-of-variables formula on measurable subsets $S \subseteq [t, T]$
under `reparamMap t w`. -/
theorem setIntegral_image_reparamMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t T c C : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hS : MeasurableSet S) (hS_sub : S ⊆ Icc t T) (f : ℝ → F) :
    ∫ u in reparamMap t w '' S, f u = ∫ τ in S, w τ • f (reparamMap t w τ) := by
  obtain ⟨φ₁, hemb, heq, hres⟩ :=
    setLIntegral_image_reparamMap_aux htT hc hw_meas hw_lo hw_hi hS hS_sub
  rw [hres, hemb.integral_map, integral_withDensity_eq_integral_toReal_smul₀
    (hw_meas.mono_set hS_sub).aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hS fun τ hτ ↦ ?_
  rw [ENNReal.toReal_ofReal (hc.le.trans (hw_lo τ (hS_sub hτ))), heq (hS_sub hτ)]

/-- Composing an $L$-Lipschitz curve $z : \mathbb{R} \to E$ on $[t, T]$ with `reparamInv t T w`
yields an $(L c^{-1})$-Lipschitz curve on $[t, \varphi(T)]$. -/
theorem lipschitzOnWith_comp_reparamInv {E : Type*} [PseudoMetricSpace E]
    {t T c C : ℝ} {L : ℝ≥0} {w : ℝ → ℝ} {z : ℝ → E}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hz : LipschitzOnWith L z (Icc t T)) :
    LipschitzOnWith (L * ⟨c⁻¹, by positivity⟩) (z ∘ reparamInv t T w)
      (Icc t (reparamMap t w T)) :=
  hz.comp (lipschitzOnWith_reparamInv htT hc hw_meas hw_lo hw_hi)
    (reparamInv_mapsTo htT hc.le hw_meas hw_lo hw_hi)

/-- Almost-everywhere chain rule for $z \circ \psi$ when $z : \mathbb{R} \to E$ is Lipschitz on
$[t, T]$ with values in a finite-dimensional real normed space $E$. -/
theorem ae_deriv_comp_reparamInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t T c C : ℝ} {L : ℝ≥0} {w : ℝ → ℝ} {z : ℝ → E}
    (htT : t ≤ T) (hc : 0 < c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hz : LipschitzOnWith L z (Icc t T)) :
    ∀ᵐ u ∂volume.restrict (Icc t (reparamMap t w T)),
      deriv (z ∘ reparamInv t T w) u =
        (w (reparamInv t T w u))⁻¹ • deriv z (reparamInv t T w u) := by
  have hz_ac : AbsolutelyContinuousOnInterval z t T := by
    have hz' : LipschitzOnWith L z (uIcc t T) := by rwa [uIcc_of_le htT]
    exact hz'.absolutelyContinuousOnInterval
  have hψ_ac := absolutelyContinuousOnInterval_reparamInv htT hc hw_meas hw_lo hw_hi
  have hφT := le_reparamMap_right htT hc.le hw_meas hw_lo hw_hi
  have hmono := (strictMonoOn_reparamInv htT hc hw_meas hw_lo hw_hi).monotoneOn
  have hmaps : MapsTo (reparamInv t T w) (Icc t (reparamMap t w T)) (uIcc t T) := by
    rw [uIcc_of_le htT]
    exact reparamInv_mapsTo htT hc.le hw_meas hw_lo hw_hi
  have hchain := hz_ac.ae_deriv_comp_of_monotoneOn hψ_ac hφT hmono hmaps
  have hderivψ := ae_hasDerivAt_reparamInv htT hc hw_meas hw_lo hw_hi
  rw [ae_restrict_iff' measurableSet_Icc] at hderivψ ⊢
  filter_upwards [hchain, hderivψ] with u hu₁ hu₂ hu_mem
  have hu_uIcc : u ∈ uIcc t (reparamMap t w T) := by rwa [uIcc_of_le hφT]
  rw [hu₁ hu_uIcc, (hu₂ hu_mem).deriv]

/-- Uniform displacement bound for `reparamMap`: for every $s \in [t, T]$,
$|\varphi(s) - s| \le \int_{[t, T]} |w(u) - 1|\,du$. -/
theorem abs_reparamMap_sub_self_le {t T c C s : ℝ} {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ u ∈ Icc t T, c ≤ w u) (hw_hi : ∀ u ∈ Icc t T, w u ≤ C)
    (hs : s ∈ Icc t T) :
    |reparamMap t w s - s| ≤ ∫ u in Icc t T, |w u - 1| := by
  have htT : t ≤ T := hs.1.trans hs.2
  have hw1_int : IntegrableOn (fun u ↦ w u - 1) (Icc t T) volume :=
    (integrableOn_Icc_of_measurable_bounded hw_meas hw_lo hw_hi).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hint_ts := intervalIntegrable_of_sub_Icc hw_meas hw_lo hw_hi ⟨le_rfl, htT⟩ hs
  have hdiff : reparamMap t w s - s = ∫ u in t..s, (w u - 1) := by
    rw [reparamMap_def, intervalIntegral.integral_sub hint_ts intervalIntegrable_const]
    simp [intervalIntegral.integral_const]
    ring
  rw [hdiff, intervalIntegral.integral_of_le hs.1, ← Real.norm_eq_abs]
  calc ‖∫ u in Ioc t s, (w u - 1)‖
      ≤ ∫ u in Ioc t s, ‖w u - 1‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Icc t T, ‖w u - 1‖ :=
        setIntegral_mono_set hw1_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2)).eventuallySubset
    _ = ∫ u in Icc t T, |w u - 1| := by simp_rw [Real.norm_eq_abs]

/-- Uniform displacement bound for `reparamInv` across the full image interval
$[t, \varphi(T)]$: $|\psi(u) - u| \le \int_{[t, T]} |w(s) - 1|\,ds$. -/
theorem abs_reparamInv_sub_self_le {t T c C u : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hc : 0 ≤ c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hu : u ∈ Icc t (reparamMap t w T)) :
    |reparamInv t T w u - u| ≤ ∫ s in Icc t T, |w s - 1| := by
  have hbound := abs_reparamMap_sub_self_le hw_meas hw_lo hw_hi
    (reparamInv_mapsTo htT hc hw_meas hw_lo hw_hi hu)
  rwa [reparamMap_reparamInv htT hc hw_meas hw_lo hw_hi u hu, abs_sub_comm] at hbound

/-- Uniform displacement bound for `reparamInv` on $[t, \min(T, \varphi(T))]$. -/
theorem abs_reparamInv_sub_self_le_of_mem_Icc_min {t T c C u : ℝ} {w : ℝ → ℝ}
    (htT : t ≤ T) (hc : 0 ≤ c) (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc t T)))
    (hw_lo : ∀ s ∈ Icc t T, c ≤ w s) (hw_hi : ∀ s ∈ Icc t T, w s ≤ C)
    (hu : u ∈ Icc t (min T (reparamMap t w T))) :
    |reparamInv t T w u - u| ≤ ∫ s in Icc t T, |w s - 1| :=
  abs_reparamInv_sub_self_le htT hc hw_meas hw_lo hw_hi ⟨hu.1, hu.2.trans (min_le_right _ _)⟩

end ChangeOfVariablesAndChainRule

section AtomlessIVTSlice

/-- Atomless intermediate-value slice selection: for any measurable subset $E \subseteq [t, T]$
($t \le T$) and $0 \le \alpha$ with $\mathrm{ofReal}(\alpha) \le \mathrm{volume}(E)$, there exists
$r \in [t, T]$ such that $\mathrm{volume}(E \cap [t, r]) = \mathrm{ofReal}(\alpha)$. -/
theorem exists_Icc_inter_volume_eq {t T α : ℝ} {E : Set ℝ}
    (htT : t ≤ T) (hE : MeasurableSet E) (hE_sub : E ⊆ Icc t T)
    (hα_nonneg : 0 ≤ α) (hα_le : ENNReal.ofReal α ≤ volume E) :
    ∃ r ∈ Icc t T, volume (E ∩ Icc t r) = ENNReal.ofReal α := by
  have hE_fin : volume E ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hE_sub)
  let F : ℝ → ℝ := fun r ↦ (volume (E ∩ Icc t r)).toReal
  have hF_mono : MonotoneOn F (Icc t T) := fun r₁ _ r₂ _ hle ↦
    ENNReal.toReal_mono (ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left))
      (measure_mono (inter_subset_inter_right E (Icc_subset_Icc_right hle)))
  have hF_lip : LipschitzOnWith 1 F (Icc t T) := by
    refine lipschitzOnWith_of_monotoneOn_sub_le hF_mono fun r₁ _ r₂ _ hle ↦ ?_
    have hsub : E ∩ Icc t r₁ ⊆ E ∩ Icc t r₂ := inter_subset_inter_right E (Icc_subset_Icc_right hle)
    have hfin₂ := ne_top_of_le_ne_top hE_fin (measure_mono (inter_subset_left (t := Icc t r₂)))
    have hfin₁ := ne_top_of_le_ne_top hfin₂ (measure_mono hsub)
    have hdiff_sub : (E ∩ Icc t r₂) \ (E ∩ Icc t r₁) ⊆ Ioc r₁ r₂ :=
      fun _ ⟨⟨hEx, htx, hxr₂⟩, hnot⟩ ↦ ⟨not_le.mp fun hxr₁ ↦ hnot ⟨hEx, htx, hxr₁⟩, hxr₂⟩
    rw [NNReal.coe_one, one_mul, ← ENNReal.toReal_sub_of_le (measure_mono hsub) hfin₂,
      ← measure_sdiff hsub (hE.inter measurableSet_Icc).nullMeasurableSet hfin₁]
    exact ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr hle)
      (Real.volume_Ioc ▸ measure_mono hdiff_sub)
  have hFt : F t = 0 := by
    have h0 : volume (E ∩ Icc t t) = 0 :=
      measure_mono_null (inter_subset_right.trans (by simp [Icc_self])) (measure_singleton t)
    dsimp only [F]
    rw [h0, ENNReal.toReal_zero]
  have hFT : F T = (volume E).toReal := by simp [F, inter_eq_left.mpr hE_sub]
  have hα_mem : α ∈ Icc (F t) (F T) := by
    rw [hFt, hFT]
    exact ⟨hα_nonneg, ENNReal.toReal_ofReal hα_nonneg ▸ ENNReal.toReal_mono hE_fin hα_le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc htT hF_lip.continuousOn hα_mem
  refine ⟨r, hr_mem, ?_⟩
  rw [← hr_eq, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left))]

end AtomlessIVTSlice

section ShrinkingComplementConvergence

private lemma tendsto_restrict_sdiff_zero {I : Set ℝ} {E : ℕ → Set ℝ}
    (hI : MeasurableSet I) (hE : ∀ h, MeasurableSet (E h) ∧ E h ⊆ I)
    (hE_sdiff : Tendsto (fun h ↦ volume (I \ E h)) atTop (𝓝 0)) :
    Tendsto ((volume.restrict I) ∘ fun h ↦ I \ E h) atTop (𝓝 0) :=
  hE_sdiff.congr fun h ↦ by
    rw [Function.comp_apply, Measure.restrict_apply (hI.diff (hE h).1),
      inter_eq_left.mpr sdiff_subset]

/-- Dominated convergence for extended-valued Lebesgue integrals over measurable subsets
$E_h \subseteq I$ whose complements satisfy $\mathrm{volume}(I \setminus E_h) \to 0$. -/
theorem tendsto_setLIntegral_of_dominated_of_tendsto_measure_sdiff
    {I : Set ℝ} {g_h : ℕ → ℝ → ℝ≥0∞} {g G : ℝ → ℝ≥0∞} {E : ℕ → Set ℝ}
    (hI : MeasurableSet I)
    (hg_meas : ∀ h, AEMeasurable (g_h h) (volume.restrict I))
    (hG_fin : ∫⁻ s in I, G s < ⊤)
    (hdom : ∀ h, ∀ᵐ s ∂volume.restrict I, g_h h s ≤ G s)
    (hlim : ∀ᵐ s ∂volume.restrict I, Tendsto (fun h ↦ g_h h s) atTop (𝓝 (g s)))
    (hE : ∀ h, MeasurableSet (E h) ∧ E h ⊆ I)
    (hE_sdiff : Tendsto (fun h ↦ volume (I \ E h)) atTop (𝓝 0)) :
    Tendsto (fun h ↦ ∫⁻ s in E h, g_h h s) atTop (𝓝 (∫⁻ s in I, g s)) := by
  have hfull := tendsto_lintegral_of_dominated_convergence' G hg_meas hdom hG_fin.ne hlim
  have hG_tail : Tendsto (fun h ↦ ∫⁻ s in I \ E h, G s) atTop (𝓝 0) :=
    (tendsto_setLIntegral_zero hG_fin.ne (tendsto_restrict_sdiff_zero hI hE hE_sdiff)).congr
      fun h ↦ by rw [Measure.restrict_restrict (hI.diff (hE h).1), inter_eq_left.mpr sdiff_subset]
  have hg_tail : Tendsto (fun h ↦ ∫⁻ s in I \ E h, g_h h s) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG_tail (fun _ ↦ zero_le) fun h ↦
      lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset sdiff_subset (hdom h))
  have hlo_lim : Tendsto (fun h ↦ (∫⁻ s in I, g_h h s) - ∫⁻ s in I \ E h, g_h h s)
      atTop (𝓝 (∫⁻ s in I, g s)) := by
    simpa using ENNReal.Tendsto.sub hfull hg_tail (Or.inr ENNReal.zero_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hfull (fun h ↦ ?_)
    (fun h ↦ lintegral_mono_set (hE h).2)
  have hsplit : ∫⁻ s in I, g_h h s =
      (∫⁻ s in E h, g_h h s) + ∫⁻ s in I \ E h, g_h h s := by
    rw [← lintegral_union (hI.diff (hE h).1) disjoint_sdiff_self_right,
      union_sdiff_cancel (hE h).2]
  exact tsub_le_iff_right.mpr hsplit.le

/-- Dominated convergence for real Bochner set integrals over measurable subsets $E_h \subseteq I$
whose complements satisfy $\mathrm{volume}(I \setminus E_h) \to 0$. -/
theorem tendsto_setIntegral_of_dominated_of_tendsto_measure_sdiff
    {I : Set ℝ} {g_h : ℕ → ℝ → ℝ} {g G : ℝ → ℝ} {E : ℕ → Set ℝ}
    (hI : MeasurableSet I)
    (hg_meas : ∀ h, AEStronglyMeasurable (g_h h) (volume.restrict I))
    (hG_int : IntegrableOn G I volume)
    (hdom : ∀ h, ∀ᵐ s ∂volume.restrict I, ‖g_h h s‖ ≤ G s)
    (hlim : ∀ᵐ s ∂volume.restrict I, Tendsto (fun h ↦ g_h h s) atTop (𝓝 (g s)))
    (hE : ∀ h, MeasurableSet (E h) ∧ E h ⊆ I)
    (hE_sdiff : Tendsto (fun h ↦ volume (I \ E h)) atTop (𝓝 0)) :
    Tendsto (fun h ↦ ∫ s in E h, g_h h s) atTop (𝓝 (∫ s in I, g s)) := by
  have hfull := tendsto_integral_of_dominated_convergence G hg_meas hG_int hdom hlim
  have hg_int (h : ℕ) : IntegrableOn (g_h h) I volume :=
    Integrable.mono' hG_int (hg_meas h) (hdom h)
  have hG_tail : Tendsto (fun h ↦ ∫ s in I \ E h, G s) atTop (𝓝 0) :=
    (hG_int.tendsto_setIntegral_nhds_zero (tendsto_restrict_sdiff_zero hI hE hE_sdiff)).congr
      fun h ↦ by rw [Measure.restrict_restrict (hI.diff (hE h).1), inter_eq_left.mpr sdiff_subset]
  have hg_tail : Tendsto (fun h ↦ ∫ s in I \ E h, g_h h s) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) hG_tail
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
      ((hg_int h).mono_set sdiff_subset).norm (hG_int.mono_set sdiff_subset)
      (ae_restrict_of_ae_restrict_of_subset sdiff_subset (hdom h)))
  have hsplit (h : ℕ) : ∫ s in E h, g_h h s =
      (∫ s in I, g_h h s) - ∫ s in I \ E h, g_h h s := by
    have hu := setIntegral_union (disjoint_sdiff_self_right (x := E h) (y := I))
      (hI.diff (hE h).1) ((hg_int h).mono_set (hE h).2) ((hg_int h).mono_set sdiff_subset)
    rw [union_sdiff_cancel (hE h).2] at hu
    linarith
  simp_rw [hsplit]
  simpa using hfull.sub hg_tail

/-- Scheffé-type set-integral convergence on shrinking complements: if $0 \le g_h$ almost
everywhere on $I$, $g_h \to g$ almost everywhere on $I$, $\int_I g_h \to \int_I g$, and
$\mathrm{volume}(I \setminus E_h) \to 0$, then $\int_{E_h} g_h \to \int_I g$. -/
theorem tendsto_setIntegral_of_nonneg_of_tendsto_integral_of_tendsto_measure_sdiff
    {I : Set ℝ} {g_h : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {E : ℕ → Set ℝ}
    (hI : MeasurableSet I)
    (hg_h_int : ∀ h, IntegrableOn (g_h h) I volume)
    (hg_int : IntegrableOn g I volume)
    (hg_nonneg : ∀ h, ∀ᵐ s ∂volume.restrict I, 0 ≤ g_h h s)
    (hlim : ∀ᵐ s ∂volume.restrict I, Tendsto (fun h ↦ g_h h s) atTop (𝓝 (g s)))
    (hint_lim : Tendsto (fun h ↦ ∫ s in I, g_h h s) atTop (𝓝 (∫ s in I, g s)))
    (hE : ∀ h, MeasurableSet (E h) ∧ E h ⊆ I)
    (hE_sdiff : Tendsto (fun h ↦ volume (I \ E h)) atTop (𝓝 0)) :
    Tendsto (fun h ↦ ∫ s in E h, g_h h s) atTop (𝓝 (∫ s in I, g s)) := by
  have hL1 := MeasureTheory.tendsto_integral_norm_sub_of_tendsto_integral
    hg_h_int hg_int hg_nonneg hlim hint_lim
  have hg_tail : Tendsto (fun h ↦ ∫ s in I \ E h, ‖g s‖) atTop (𝓝 0) :=
    (hg_int.norm.tendsto_setIntegral_nhds_zero (tendsto_restrict_sdiff_zero hI hE hE_sdiff)).congr
      fun h ↦ by rw [Measure.restrict_restrict (hI.diff (hE h).1), inter_eq_left.mpr sdiff_subset]
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) (by simpa using hL1.add hg_tail)
  have hsplit_g : ∫ s in I, g s = (∫ s in E h, g s) + ∫ s in I \ E h, g s := by
    rw [← setIntegral_union (disjoint_sdiff_self_right (x := E h) (y := I))
      (hI.diff (hE h).1) (hg_int.mono_set (hE h).2) (hg_int.mono_set sdiff_subset),
      union_sdiff_cancel (hE h).2]
  have hdiff : (∫ s in E h, g_h h s) - ∫ s in I, g s =
      (∫ s in E h, (g_h h s - g s)) - ∫ s in I \ E h, g s := by
    rw [integral_sub ((hg_h_int h).mono_set (hE h).2) (hg_int.mono_set (hE h).2), hsplit_g]
    ring
  have hmono_norm : ∫ s in E h, ‖g_h h s - g s‖ ≤ ∫ s in I, ‖g_h h s - g s‖ :=
    setIntegral_mono_set ((hg_h_int h).sub hg_int).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hE h).2.eventuallySubset
  rw [hdiff]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_integral_le_integral_norm _)
    (norm_integral_le_integral_norm _)).trans (add_le_add_left hmono_norm _))

/-- Sharpness counterexample to undominated shrinking-complement convergence: on $I = [0, 1]$, the
pulses $g_h(s) = (h + 1) \mathbf{1}_{(0, 1/(h + 1))}(s)$ are nonnegative and integrable on $I$,
converge pointwise everywhere on $I$ to $g \equiv 0$ (integrable on $I$), and $E_h = I$ satisfies
$\mathrm{volume}(I \setminus E_h) = 0 \to 0$, yet $\int_{E_h} g_h = 1$ for every $h$, so
$\int_{E_h} g_h \not\to \int_I g = 0$. -/
theorem exists_counterexample_undominated_shrinking_complement :
    let I : Set ℝ := Icc 0 1
    let g_h : ℕ → ℝ → ℝ :=
      fun h s ↦ ((h : ℝ) + 1) * (Ioo 0 (1 / ((h : ℝ) + 1))).indicator 1 s
    let g : ℝ → ℝ := 0
    let E : ℕ → Set ℝ := fun _ ↦ I
    MeasurableSet I ∧ volume I < ⊤ ∧
      (∀ h, IntegrableOn (g_h h) I volume) ∧
      (∀ h, ∀ s ∈ I, 0 ≤ g_h h s) ∧
      IntegrableOn g I volume ∧
      (∀ s ∈ I, Tendsto (fun h ↦ g_h h s) atTop (𝓝 (g s))) ∧
      (∀ h, MeasurableSet (E h) ∧ E h ⊆ I) ∧
      Tendsto (fun h ↦ volume (I \ E h)) atTop (𝓝 0) ∧
      (∀ h, ∫ s in E h, g_h h s = 1) ∧
      ¬ Tendsto (fun h ↦ ∫ s in E h, g_h h s) atTop (𝓝 (∫ s in I, g s)) := by
  intro I g_h g E
  have hpos (h : ℕ) : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have hsub (h : ℕ) : Ioo (0 : ℝ) (1 / ((h : ℝ) + 1)) ⊆ I := fun s hs ↦
    ⟨hs.1.le, hs.2.le.trans ((div_le_one (hpos h)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) h]))⟩
  have hg_int (h : ℕ) : IntegrableOn (g_h h) I volume :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioo).const_mul _
  have hg_nonneg (h : ℕ) (s : ℝ) (_ : s ∈ I) : 0 ≤ g_h h s :=
    mul_nonneg (hpos h).le (indicator_nonneg (fun _ _ ↦ zero_le_one) s)
  have hptwise (s : ℝ) (hs : s ∈ I) : Tendsto (fun h ↦ g_h h s) atTop (𝓝 (g s)) := by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [g_h, g]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ⌈1 / s⌉₊] with h hh
      have hgt : 1 / ((h : ℝ) + 1) < s := by
        have hlt : 1 / s < (h : ℝ) + 1 :=
          (Nat.le_ceil (1 / s)).trans_lt (by exact_mod_cast (hh.trans (Nat.lt_succ_self h)))
        rwa [div_lt_iff₀ hs_pos, mul_comm, ← div_lt_iff₀ (hpos h)] at hlt
      have hnot : s ∉ Ioo (0 : ℝ) (1 / ((h : ℝ) + 1)) := fun hmem ↦ not_lt_of_ge hgt.le hmem.2
      dsimp only [g_h, g, Pi.zero_apply]
      rw [indicator_of_notMem hnot, mul_zero]
  have hint_eq (h : ℕ) : ∫ s in E h, g_h h s = 1 := by
    change ∫ s in I, ((h : ℝ) + 1) * (Ioo 0 (1 / ((h : ℝ) + 1))).indicator (fun _ ↦ (1 : ℝ)) s = 1
    rw [integral_const_mul, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (hsub h), setIntegral_one_eq_measureReal,
      Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (div_nonneg zero_le_one (hpos h).le),
      mul_one_div_cancel (hpos h).ne']
  refine ⟨measurableSet_Icc, measure_Icc_lt_top, hg_int, hg_nonneg, integrableOn_zero, hptwise,
    fun _ ↦ ⟨measurableSet_Icc, Subset.rfl⟩, by simp [E], hint_eq, fun hconv ↦ ?_⟩
  simp only [hint_eq, g, Pi.zero_apply, integral_zero] at hconv
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hconv)

end ShrinkingComplementConvergence

end TauCeti
