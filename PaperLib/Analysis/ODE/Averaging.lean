/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Krylov–Bogolyubov–Mitropolsky Averaging, Compact Extensions, and Eckhaus Stability

Domain-agnostic ODE averaging theory under standard Lean axioms, extending
`PaperLib.Analysis.ODE.HyperbolicLinear`, `PaperLib.Analysis.ODE.LocalStability`, and
`PaperLib.Analysis.ODE.LyapunovComparison`:

1. **KBM vector fields, order bounds, and finite trigonometric sums**:
   `ODE.IsKBMVectorFieldOn`, `ODE.HasKBMOrderBound`, `ODE.HasKBMOrderBound.of_isKBMVectorFieldOn`,
   and finite trigonometric sum averaging via `ODE.trigAntideriv` and `ODE.trigAntiderivFDeriv`.
2. **Bogolyubov finite-time averaging and compact extensions**:
   $O(\sqrt{\delta})$ finite-time bound `ODE.norm_sub_le_of_hasKBMOrderBound` on `[0, ε⁻¹]`,
   compact local-to-global uniform Lipschitz extension `ODE.exists_lipschitzOn_of_compact_local`,
   and compact-set $O(\sqrt{\varepsilon})$ averaging with any equivalent metric `ρ`.
3. **Eckhaus–Sanchez-Palencia infinite-time averaging near a Hurwitz equilibrium**:
   global trapping and exponential-plus-$O(\varepsilon)$ attraction
   `ODE.exists_exp_attracting_averaging_of_isHurwitzStable` on finite-dimensional real normed
   spaces and its finite trigonometric sum corollary.
4. **Positive and sharpness witnesses**:
   `ODE.averaging_linear_cos_real_witness` (`-y + cos t` near `0` on `ℝ`) and the non-KBM
   `0`-Lipschitz counterexample `sin (log (t + 1)) • e₀` (`ODE.not_isKBMVectorFieldOn_sin_log`,
   `ODE.not_isKBMVectorFieldOn_sin_log_sphere_witness`).

## Main declarations

* `ODE.IsKBMVectorFieldOn`, `ODE.isKBMVectorFieldOn_def`, `ODE.isKBMVectorFieldOn_iff`,
  `ODE.HasKBMOrderBound`, `ODE.hasKBMOrderBound_def`, `ODE.hasKBMOrderBound_iff`,
  `ODE.HasKBMOrderBound.of_isKBMVectorFieldOn`.
* `ODE.trigAntideriv`, `ODE.trigAntiderivFDeriv`, `ODE.hasDerivAt_trigAntideriv`,
  `ODE.hasFDerivAt_uncurry_trigAntideriv`, `ODE.isKBMVectorFieldOn_trigSum`,
  `ODE.exists_hasKBMOrderBound_trigSum`.
* `ODE.norm_sub_le_of_hasKBMOrderBound`, `ODE.exists_lipschitzOn_of_compact_local`,
  `ODE.compact_averaging_of_hasKBMOrderBound`, `ODE.compact_averaging_bigO`,
  `ODE.compact_averaging_isBigO`.
* `ODE.exists_exp_attracting_averaging_of_isHurwitzStable`,
  `ODE.exists_exp_attracting_averaging_trigSum_of_isHurwitzStable`.
* `ODE.averaging_linear_cos_real_witness`, `ODE.not_isKBMVectorFieldOn_sin_log`,
  `ODE.not_isKBMVectorFieldOn_sin_log_sphere_witness`.

## References

* A. I. Komech, E. A. Kopylova, *On single-frequency asymptotics for the Maxwell-Bloch
  equations: pure states*, arXiv:2603.17888 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. KBM Vector Fields, Order Bounds, and Finite Trigonometric Sums -/

section KBMDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector field `v : ℝ → E → E` is a **KBM vector field** with average `vbar` on `K : Set E`
if `(1 / T) * ‖∫ s in 0..T, (v s y - vbar y)‖ → 0` as `T → ∞` uniformly for `y ∈ K`. -/
def IsKBMVectorFieldOn (v : ℝ → E → E) (vbar : E → E) (K : Set E) : Prop :=
  ∀ η > (0 : ℝ), ∃ T₀ > (0 : ℝ), ∀ T ≥ T₀, ∀ y ∈ K,
    (1 / T) * ‖∫ s in (0 : ℝ)..T, (v s y - vbar y)‖ ≤ η

theorem isKBMVectorFieldOn_def (v : ℝ → E → E) (vbar : E → E) (K : Set E) :
    IsKBMVectorFieldOn v vbar K = (∀ η > (0 : ℝ), ∃ T₀ > (0 : ℝ), ∀ T ≥ T₀, ∀ y ∈ K,
      (1 / T) * ‖∫ s in (0 : ℝ)..T, (v s y - vbar y)‖ ≤ η) := rfl

@[simp, grind =] theorem isKBMVectorFieldOn_iff {v : ℝ → E → E} {vbar : E → E} {K : Set E} :
    IsKBMVectorFieldOn v vbar K ↔ ∀ η > (0 : ℝ), ∃ T₀ > (0 : ℝ), ∀ T ≥ T₀, ∀ y ∈ K,
      (1 / T) * ‖∫ s in (0 : ℝ)..T, (v s y - vbar y)‖ ≤ η := Iff.rfl

theorem IsKBMVectorFieldOn.mono {v : ℝ → E → E} {vbar : E → E} {K K' : Set E}
    (h : IsKBMVectorFieldOn v vbar K) (hK : K' ⊆ K) : IsKBMVectorFieldOn v vbar K' :=
  fun η hη ↦ let ⟨T₀, hT₀, hbd⟩ := h η hη; ⟨T₀, hT₀, fun T hT y hy ↦ hbd T hT y (hK hy)⟩

/-- A vector field `v` satisfies the **KBM order bound** `δ` on `[0, ε⁻¹]` and `K` relative to
`vbar` if `ε * ‖∫ s in 0..T, (v s y - vbar y)‖ ≤ δ` for all `T ∈ [0, ε⁻¹]` and `y ∈ K`. -/
def HasKBMOrderBound (v : ℝ → E → E) (vbar : E → E) (K : Set E) (ε δ : ℝ) : Prop :=
  ∀ T ∈ Icc (0 : ℝ) ε⁻¹, ∀ y ∈ K, ε * ‖∫ s in (0 : ℝ)..T, (v s y - vbar y)‖ ≤ δ

theorem hasKBMOrderBound_def (v : ℝ → E → E) (vbar : E → E) (K : Set E) (ε δ : ℝ) :
    HasKBMOrderBound v vbar K ε δ =
      (∀ T ∈ Icc (0 : ℝ) ε⁻¹, ∀ y ∈ K, ε * ‖∫ s in (0 : ℝ)..T, (v s y - vbar y)‖ ≤ δ) := rfl

@[simp, grind =] theorem hasKBMOrderBound_iff {v : ℝ → E → E} {vbar : E → E} {K : Set E}
    {ε δ : ℝ} : HasKBMOrderBound v vbar K ε δ ↔
      ∀ T ∈ Icc (0 : ℝ) ε⁻¹, ∀ y ∈ K, ε * ‖∫ s in (0 : ℝ)..T, (v s y - vbar y)‖ ≤ δ := Iff.rfl

theorem HasKBMOrderBound.mono_set {v : ℝ → E → E} {vbar : E → E} {K K' : Set E} {ε δ : ℝ}
    (h : HasKBMOrderBound v vbar K ε δ) (hK : K' ⊆ K) : HasKBMOrderBound v vbar K' ε δ :=
  fun T hT y hy ↦ h T hT y (hK hy)

theorem HasKBMOrderBound.mono_bound {v : ℝ → E → E} {vbar : E → E} {K : Set E} {ε δ δ' : ℝ}
    (h : HasKBMOrderBound v vbar K ε δ) (hδ : δ ≤ δ') : HasKBMOrderBound v vbar K ε δ' :=
  fun T hT y hy ↦ (h T hT y hy).trans hδ

/-- Every uniformly bounded KBM vector field satisfies arbitrarily small `HasKBMOrderBound`. -/
theorem HasKBMOrderBound.of_isKBMVectorFieldOn {v : ℝ → E → E} {vbar : E → E} {K : Set E} {B : ℝ}
    (hB : 0 ≤ B) (hkbm : IsKBMVectorFieldOn v vbar K)
    (hbdd : ∀ t ≥ (0 : ℝ), ∀ y ∈ K, ‖v t y - vbar y‖ ≤ B) :
    ∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀, HasKBMOrderBound v vbar K ε η := by
  intro η hη; obtain ⟨T₀, hT₀, hbound⟩ := hkbm η hη
  refine ⟨η / (B * T₀ + 1), by positivity, fun ε hε T hT y hy ↦ ?_⟩
  rcases le_total T T₀ with hTT₀ | hT₀T
  · have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T) (C := B)
      (f := fun s ↦ v s y - vbar y) fun s hs ↦ by
        rw [uIoc_of_le hT.1] at hs; exact hbdd s hs.1.le y hy
    have hnorm : ‖∫ s in (0 : ℝ)..T, (v s y - vbar y)‖ ≤ B * T := by
      simpa [sub_zero, abs_of_nonneg hT.1] using hle
    exact (mul_le_mul_of_nonneg_left hnorm hε.1.le).trans <| (mul_le_mul hε.2 (by nlinarith)
      (mul_nonneg hB hT.1) (by positivity)).trans_eq (div_mul_cancel₀ η (by positivity))
  · have hT_pos : 0 < T := hT₀.trans_le hT₀T
    have hεT : ε * T ≤ 1 :=
      (mul_le_mul_of_nonneg_left hT.2 hε.1.le).trans_eq (mul_inv_cancel₀ hε.1.ne')
    calc ε * ‖∫ s in (0 : ℝ)..T, (v s y - vbar y)‖
        = (ε * T) * ((1 / T) * ‖∫ s in (0 : ℝ)..T, (v s y - vbar y)‖) := by field_simp [hT_pos.ne']
      _ ≤ 1 * η := mul_le_mul hεT (hbound T hT₀T y hy)
          (mul_nonneg (div_nonneg zero_le_one hT_pos.le) (norm_nonneg _)) zero_le_one
      _ = η := one_mul η

end KBMDefs

section TrigSum
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit time antiderivative of a finite trigonometric perturbation for nonzero `ν i`. -/
noncomputable def trigAntideriv (a b : ι → E → E) (ν : ι → ℝ) (t : ℝ) (y : E) : E :=
  ∑ i : ι, ((Real.sin (ν i * t) / ν i) • a i y - (Real.cos (ν i * t) / ν i) • b i y)

theorem trigAntideriv_def (a b : ι → E → E) (ν : ι → ℝ) : trigAntideriv a b ν = fun t y ↦
    ∑ i : ι, ((Real.sin (ν i * t) / ν i) • a i y - (Real.cos (ν i * t) / ν i) • b i y) := rfl

@[simp, grind =] theorem trigAntideriv_apply (a b : ι → E → E) (ν : ι → ℝ) (t : ℝ) (y : E) :
    trigAntideriv a b ν t y =
      ∑ i : ι, ((Real.sin (ν i * t) / ν i) • a i y - (Real.cos (ν i * t) / ν i) • b i y) := rfl

/-- Spatial Fréchet derivative of `ODE.trigAntideriv` built from `da i, db i`. -/
noncomputable def trigAntiderivFDeriv (da db : ι → E → (E →L[ℝ] E)) (ν : ι → ℝ) (t : ℝ)
    (y : E) : E →L[ℝ] E :=
  ∑ i : ι, ((Real.sin (ν i * t) / ν i) • da i y - (Real.cos (ν i * t) / ν i) • db i y)

theorem trigAntiderivFDeriv_def (da db : ι → E → (E →L[ℝ] E)) (ν : ι → ℝ) :
    trigAntiderivFDeriv da db ν = fun t y ↦
      ∑ i : ι, ((Real.sin (ν i * t) / ν i) • da i y - (Real.cos (ν i * t) / ν i) • db i y) := rfl

@[simp, grind =] theorem trigAntiderivFDeriv_apply (da db : ι → E → (E →L[ℝ] E)) (ν : ι → ℝ)
    (t : ℝ) (y : E) : trigAntiderivFDeriv da db ν t y =
      ∑ i : ι, ((Real.sin (ν i * t) / ν i) • da i y - (Real.cos (ν i * t) / ν i) • db i y) := rfl

private lemma hasDerivAt_sin_div_freq {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (r * s) / r) (Real.cos (r * t)) t :=
  (((Real.hasDerivAt_sin (r * t)).comp t ((hasDerivAt_id t).const_mul r)).div_const r).congr_deriv
    (by rw [mul_one, mul_div_cancel_right₀ _ hr])

private lemma hasDerivAt_cos_div_freq {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (r * s) / r) (-Real.sin (r * t)) t :=
  (((Real.hasDerivAt_cos (r * t)).comp t ((hasDerivAt_id t).const_mul r)).div_const r).congr_deriv
    (by rw [mul_one, mul_div_cancel_right₀ _ hr])

private lemma norm_trigWeightedSum_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p q : ι → F} {ν Mp Mq : ι → ℝ} (hp : ∀ i, ‖p i‖ ≤ Mp i) (hq : ∀ i, ‖q i‖ ≤ Mq i) (t : ℝ) :
    ‖∑ i : ι, ((Real.sin (ν i * t) / ν i) • p i - (Real.cos (ν i * t) / ν i) • q i)‖ ≤
      ∑ i : ι, (Mp i + Mq i) / |ν i| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hb (r : ℝ) (hr : |r| ≤ 1) (x : F) (Mx : ℝ) (hx : ‖x‖ ≤ Mx) :
      ‖(r / ν i) • x‖ ≤ Mx / |ν i| := by
    rw [norm_smul, Real.norm_eq_abs, abs_div]
    exact (mul_le_mul (div_le_div_of_nonneg_right hr (abs_nonneg _)) hx (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  exact (norm_sub_le _ _).trans ((add_le_add (hb _ (Real.abs_sin_le_one _) _ _ (hp i))
    (hb _ (Real.abs_cos_le_one _) _ _ (hq i))).trans_eq (add_div _ _ _).symm)

/-- Time derivative of `ODE.trigAntideriv a b ν · y` for nonzero frequencies `ν i`. -/
theorem hasDerivAt_trigAntideriv (a b : ι → E → E) {ν : ι → ℝ} (hν : ∀ i, ν i ≠ 0)
    (t : ℝ) (y : E) : HasDerivAt (fun s ↦ trigAntideriv a b ν s y)
      (∑ i : ι, (Real.cos (ν i * t) • a i y + Real.sin (ν i * t) • b i y)) t := by
  rw [show (fun s ↦ trigAntideriv a b ν s y) = fun s ↦ ∑ i : ι,
      ((Real.sin (ν i * s) / ν i) • a i y - (Real.cos (ν i * s) / ν i) • b i y) by funext s; simp]
  exact HasDerivAt.fun_sum fun i _ ↦ (((hasDerivAt_sin_div_freq (hν i) t).smul_const (a i y)).sub
    ((hasDerivAt_cos_div_freq (hν i) t).smul_const (b i y))).congr_deriv
      (by rw [neg_smul, sub_neg_eq_add])

/-- Exact interval integral evaluation of a finite trigonometric sum via `ODE.trigAntideriv`. -/
theorem intervalIntegral_trigSum_eq_sub [CompleteSpace E] (vbar : E → E) (a b : ι → E → E)
    {ν : ι → ℝ} (hν : ∀ i, ν i ≠ 0) (T : ℝ) (y : E) :
    ∫ s in (0 : ℝ)..T,
      ((vbar y + ∑ i : ι, (Real.cos (ν i * s) • a i y + Real.sin (ν i * s) • b i y)) - vbar y) =
      trigAntideriv a b ν T y - trigAntideriv a b ν 0 y := by
  rw [show (fun s ↦ (vbar y + ∑ i : ι,
      (Real.cos (ν i * s) • a i y + Real.sin (ν i * s) • b i y)) - vbar y) =
      fun s ↦ ∑ i : ι, (Real.cos (ν i * s) • a i y + Real.sin (ν i * s) • b i y) by funext s; abel]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_trigAntideriv a b hν s y)
    ((by fun_prop : Continuous fun s : ℝ ↦
      ∑ i : ι, (Real.cos (ν i * s) • a i y + Real.sin (ν i * s) • b i y)).intervalIntegrable 0 T)

/-- Uniform norm bound on `ODE.trigAntideriv a b ν t y` from mode bounds on `K`. -/
theorem norm_trigAntideriv_le {a b : ι → E → E} {ν : ι → ℝ} {K : Set E} {Ma Mb : ι → ℝ}
    (ha : ∀ i, ∀ y ∈ K, ‖a i y‖ ≤ Ma i) (hb : ∀ i, ∀ y ∈ K, ‖b i y‖ ≤ Mb i)
    (t : ℝ) {y : E} (hy : y ∈ K) : ‖trigAntideriv a b ν t y‖ ≤ ∑ i : ι, (Ma i + Mb i) / |ν i| :=
  norm_trigWeightedSum_le (fun i ↦ ha i y hy) (fun i ↦ hb i y hy) t

/-- Uniform operator norm bound on `ODE.trigAntiderivFDeriv da db ν t y` on `K`. -/
theorem norm_trigAntiderivFDeriv_le {da db : ι → E → (E →L[ℝ] E)} {ν : ι → ℝ} {K : Set E}
    {Mda Mdb : ι → ℝ} (hda : ∀ i, ∀ y ∈ K, ‖da i y‖ ≤ Mda i)
    (hdb : ∀ i, ∀ y ∈ K, ‖db i y‖ ≤ Mdb i) (t : ℝ) {y : E} (hy : y ∈ K) :
    ‖trigAntiderivFDeriv da db ν t y‖ ≤ ∑ i : ι, (Mda i + Mdb i) / |ν i| :=
  norm_trigWeightedSum_le (fun i ↦ hda i y hy) (fun i ↦ hdb i y hy) t

/-- Joint space-time Fréchet derivative of `Function.uncurry (ODE.trigAntideriv a b ν)`. -/
theorem hasFDerivAt_uncurry_trigAntideriv {a b : ι → E → E} {da db : ι → E → (E →L[ℝ] E)}
    {ν : ι → ℝ} (hν : ∀ i, ν i ≠ 0) {t : ℝ} {y : E}
    (ha : ∀ i, HasFDerivAt (a i) (da i y) y) (hb : ∀ i, HasFDerivAt (b i) (db i y) y) :
    HasFDerivAt (Function.uncurry (trigAntideriv a b ν))
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight
        (∑ i : ι, (Real.cos (ν i * t) • a i y + Real.sin (ν i * t) • b i y)) +
        (trigAntiderivFDeriv da db ν t y).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, y) := by
  rw [show Function.uncurry (trigAntideriv a b ν) = fun p : ℝ × E ↦ ∑ i : ι,
      ((Real.sin (ν i * p.1) / ν i) • a i p.2 - (Real.cos (ν i * p.1) / ν i) • b i p.2) by
    funext ⟨s, z⟩; simp]
  have hterm : ∀ i : ι, HasFDerivAt (fun p : ℝ × E ↦
      (Real.sin (ν i * p.1) / ν i) • a i p.2 - (Real.cos (ν i * p.1) / ν i) • b i p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight
        (Real.cos (ν i * t) • a i y + Real.sin (ν i * t) • b i y) +
        (((Real.sin (ν i * t) / ν i) • da i y - (Real.cos (ν i * t) / ν i) • db i y)).comp
          (ContinuousLinearMap.snd ℝ ℝ E)) (t, y) := fun i ↦ by
    have hs := (hasDerivAt_sin_div_freq (hν i) t).hasFDerivAt.comp (t, y)
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt
    have hc := (hasDerivAt_cos_div_freq (hν i) t).hasFDerivAt.comp (t, y)
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt
    refine ((hs.smul ((ha i).comp (t, y) (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt)).sub
      (hc.smul ((hb i).comp (t, y) (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt))).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩
    simp only [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_apply, ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul]
    module
  refine (HasFDerivAt.fun_sum fun i _ ↦ hterm i).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩
  simp [trigAntiderivFDeriv_apply, Finset.sum_add_distrib, Finset.smul_sum]

private lemma exists_trigSum_integral_bound [CompleteSpace E] (vbar : E → E) (a b : ι → E → E)
    {ν : ι → ℝ} (hν : ∀ i, ν i ≠ 0) {K : Set E}
    (ha : ∀ i, ∃ C : ℝ, ∀ y ∈ K, ‖a i y‖ ≤ C) (hb : ∀ i, ∃ C : ℝ, ∀ y ∈ K, ‖b i y‖ ≤ C) :
    ∃ M₀ ≥ (0 : ℝ), ∀ T : ℝ, ∀ y ∈ K, ‖∫ s in (0 : ℝ)..T, ((vbar y + ∑ i : ι,
      (Real.cos (ν i * s) • a i y + Real.sin (ν i * s) • b i y)) - vbar y)‖ ≤ 2 * M₀ := by
  choose Ma ha' using ha; choose Mb hb' using hb
  let M₀ : ℝ := max 0 (∑ i : ι, (max 0 (Ma i) + max 0 (Mb i)) / |ν i|)
  refine ⟨M₀, le_max_left _ _, fun T y hy ↦ ?_⟩
  rw [intervalIntegral_trigSum_eq_sub vbar a b hν T y]
  have hanti (t : ℝ) : ‖trigAntideriv a b ν t y‖ ≤ M₀ :=
    (norm_trigAntideriv_le (fun i z hz ↦ (ha' i z hz).trans (le_max_right _ _))
      (fun i z hz ↦ (hb' i z hz).trans (le_max_right _ _)) t hy).trans (le_max_right _ _)
  exact (norm_sub_le _ _).trans (by linarith [hanti T, hanti 0])

/-- Every finite trigonometric sum with nonzero frequencies and bounded coefficients on `K` is a
KBM vector field with average `vbar`. -/
theorem isKBMVectorFieldOn_trigSum [CompleteSpace E] (vbar : E → E) (a b : ι → E → E)
    {ν : ι → ℝ} (hν : ∀ i, ν i ≠ 0) {K : Set E}
    (ha : ∀ i, ∃ C : ℝ, ∀ y ∈ K, ‖a i y‖ ≤ C) (hb : ∀ i, ∃ C : ℝ, ∀ y ∈ K, ‖b i y‖ ≤ C) :
    IsKBMVectorFieldOn
      (fun t y ↦ vbar y + ∑ i : ι, (Real.cos (ν i * t) • a i y + Real.sin (ν i * t) • b i y))
      vbar K := by
  obtain ⟨M₀, _, hbd⟩ := exists_trigSum_integral_bound vbar a b hν ha hb
  intro η hη; refine ⟨(2 * M₀ + 1) / η, by positivity, fun T hT y hy ↦ ?_⟩
  calc (1 / T) * ‖∫ s in (0 : ℝ)..T, ((vbar y + ∑ i : ι,
        (Real.cos (ν i * s) • a i y + Real.sin (ν i * s) • b i y)) - vbar y)‖
      ≤ (1 / ((2 * M₀ + 1) / η)) * (2 * M₀) := mul_le_mul
        (one_div_le_one_div_of_le (by positivity) hT) (hbd T y hy) (norm_nonneg _) (by positivity)
    _ = η * ((2 * M₀) / (2 * M₀ + 1)) := by rw [one_div_div]; ring
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hη.le
    _ = η := mul_one η

/-- Every finite trigonometric sum with nonzero frequencies and bounded coefficients on `K` obeys an
explicit `O(ε)` KBM order bound `HasKBMOrderBound _ vbar K ε (C * ε)` for all `ε > 0`. -/
theorem exists_hasKBMOrderBound_trigSum [CompleteSpace E] (vbar : E → E) (a b : ι → E → E)
    {ν : ι → ℝ} (hν : ∀ i, ν i ≠ 0) {K : Set E}
    (ha : ∀ i, ∃ C : ℝ, ∀ y ∈ K, ‖a i y‖ ≤ C) (hb : ∀ i, ∃ C : ℝ, ∀ y ∈ K, ‖b i y‖ ≤ C) :
    ∃ C ≥ (0 : ℝ), ∀ ε > (0 : ℝ), HasKBMOrderBound
      (fun t y ↦ vbar y + ∑ i : ι, (Real.cos (ν i * t) • a i y + Real.sin (ν i * t) • b i y))
      vbar K ε (C * ε) := by
  obtain ⟨M₀, _, hbd⟩ := exists_trigSum_integral_bound vbar a b hν ha hb
  exact ⟨2 * M₀, by positivity, fun ε hε T _ y hy ↦
    (mul_le_mul_of_nonneg_left (hbd T y hy) hε.le).trans_eq (mul_comm _ _)⟩

end TrigSum

/-! ### 2. Bogolyubov Finite-Time Averaging Theorem and Compact Extensions -/

section Bogolyubov

private lemma continuousOn_comp_state {E : Type*} [NormedAddCommGroup E]
    {K : Set E} {s : Set ℝ} {v : ℝ → E → E} {y : ℝ → E} {L : ℝ} (hL : 0 ≤ L)
    (hv_cont : ∀ z ∈ K, ContinuousOn (fun t ↦ v t z) s)
    (hv_lip : ∀ t ∈ s, ∀ x ∈ K, ∀ z ∈ K, ‖v t x - v t z‖ ≤ L * ‖x - z‖)
    (hy_mem : ∀ t ∈ s, y t ∈ K) (hy_cont : ContinuousOn y s) :
    ContinuousOn (fun t ↦ v t (y t)) s := by
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  obtain ⟨δ₁, hδ₁, hvt⟩ :=
    Metric.continuousOn_iff.1 (hv_cont (y t₀) (hy_mem t₀ ht₀)) t₀ ht₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hyδ⟩ :=
    Metric.continuousOn_iff.1 hy_cont t₀ ht₀ (ε / (2 * (L + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  have hd1 := hvt t ht (hdist.trans_le (min_le_left _ _))
  have hd2 := hyδ t ht (hdist.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at hd1 hd2 ⊢
  have h1 := (hv_lip t ht (y t) (hy_mem t ht) (y t₀) (hy_mem t₀ ht₀)).trans
    (mul_le_mul_of_nonneg_left hd2.le hL)
  have h2 : L * (ε / (2 * (L + 1))) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  linarith [norm_sub_le_norm_sub_add_norm_sub (v t (y t)) (v t (y t₀)) (v t₀ (y t₀))]

section BogolyubovCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : Set E} {v : ℝ → E → E} {vbar : E → E} {L M ε δ : ℝ}
  (hL : 0 ≤ L) (hM : 0 ≤ M) (hε : 0 < ε)
  (hv_cont : ∀ z ∈ K, ContinuousOn (fun t ↦ v t z) (Icc 0 ε⁻¹))
  (hv_lip : ∀ t ∈ Icc 0 ε⁻¹, ∀ x ∈ K, ∀ z ∈ K, ‖v t x - v t z‖ ≤ L * ‖x - z‖)
  (hvbar_lip : ∀ x ∈ K, ∀ z ∈ K, ‖vbar x - vbar z‖ ≤ L * ‖x - z‖)
  (hvbar_bdd : ∀ x ∈ K, ‖vbar x‖ ≤ M) (hkbm : HasKBMOrderBound v vbar K ε δ)
  {ybar : ℝ → E} (hybar_mem : ∀ t ∈ Icc 0 ε⁻¹, ybar t ∈ K)
  (hybar_cont : ContinuousOn ybar (Icc 0 ε⁻¹))
  (hybar_deriv : ∀ t ∈ Ico 0 ε⁻¹, HasDerivWithinAt ybar (ε • vbar (ybar t)) (Ici 0) t)

include hL hε hv_cont hv_lip hvbar_lip hvbar_bdd hkbm hybar_mem hybar_cont hybar_deriv

private lemma norm_sub_integral_step_le {a b : ℝ} (hab : a ≤ b)
    (ha_mem : a ∈ Icc (0 : ℝ) ε⁻¹) (hb_mem : b ∈ Icc (0 : ℝ) ε⁻¹) :
    ε * ‖∫ s in a..b, (v s (ybar s) - vbar (ybar s))‖ ≤ L * M * (ε * (b - a)) ^ 2 + 2 * δ := by
  set z := ybar a; have hz_mem : z ∈ K := hybar_mem a ha_mem
  have hsub_ab : Icc a b ⊆ Icc (0 : ℝ) ε⁻¹ := fun s hs ↦ ⟨ha_mem.1.trans hs.1, hs.2.trans hb_mem.2⟩
  have hvy_c := continuousOn_comp_state hL hv_cont hv_lip hybar_mem hybar_cont
  have hvbar_c := continuousOn_comp_state hL (v := fun _ ↦ vbar) (fun _ _ ↦ continuousOn_const)
    (fun _ _ ↦ hvbar_lip) hybar_mem hybar_cont
  have hybar_diff : ∀ s ∈ Icc a b, ‖ybar s - z‖ ≤ ε * M * (s - a) := fun s hs ↦ by
    have hsub_as : Icc a s ⊆ Icc (0 : ℝ) ε⁻¹ :=
      fun r hr ↦ ⟨ha_mem.1.trans hr.1, (hr.2.trans hs.2).trans hb_mem.2⟩
    have hint_y := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
      (hybar_cont.mono hsub_as) (fun r hr ↦ let hm : r ∈ Ico (0 : ℝ) ε⁻¹ :=
        ⟨ha_mem.1.trans hr.1.le, hr.2.trans_le (hs.2.trans hb_mem.2)⟩
        (hybar_deriv r hm).mono fun _ hw ↦ hm.1.trans hw.le)
      (((continuousOn_const.smul hvbar_c).mono (uIcc_of_le hs.1 ▸ hsub_as)).intervalIntegrable)
    rw [← hint_y]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := s) (C := ε * M)
      (f := fun τ ↦ ε • vbar (ybar τ)) fun τ hτ ↦ by
        rw [uIoc_of_le hs.1] at hτ; rw [norm_smul, Real.norm_of_nonneg hε.le]
        exact mul_le_mul_of_nonneg_left (hvbar_bdd _ (hybar_mem τ (hsub_as ⟨hτ.1.le, hτ.2⟩))) hε.le
    simpa [abs_of_nonneg (sub_nonneg.mpr hs.1), mul_assoc] using hnorm
  have hint_fn (f : ℝ → E) (hf : ContinuousOn f (Icc 0 ε⁻¹)) : IntervalIntegrable f volume a b :=
    (hf.mono (uIcc_of_le hab ▸ hsub_ab)).intervalIntegrable
  have hI1_int := hint_fn (fun s ↦ v s (ybar s) - v s z) (hvy_c.sub (hv_cont z hz_mem))
  have hI2_int := hint_fn (fun s ↦ v s z - vbar z) ((hv_cont z hz_mem).sub continuousOn_const)
  have hI3_int := hint_fn (fun s ↦ vbar z - vbar (ybar s)) (continuousOn_const.sub hvbar_c)
  have hdecomp : ∫ s in a..b, (v s (ybar s) - vbar (ybar s)) = (∫ s in a..b, (v s (ybar s) - v s z))
      + (∫ s in a..b, (v s z - vbar z)) + (∫ s in a..b, (vbar z - vbar (ybar s))) := by
    rw [← intervalIntegral.integral_add hI1_int hI2_int,
      ← intervalIntegral.integral_add (hI1_int.add hI2_int) hI3_int]
    exact intervalIntegral.integral_congr fun s _ ↦ by abel
  have hlin_c : Continuous fun s : ℝ ↦ (L * ε * M) * (s - a) := by fun_prop
  have hlin_int : ∫ s in a..b, (L * ε * M) * (s - a) = (L * ε * M) * ((b - a) ^ 2 / 2) := by
    have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun r ↦ (r - a) ^ 2 / 2) (s - a) s := fun s _ ↦
      (((hasDerivAt_id s).sub_const a).pow 2).div_const 2 |>.congr_deriv (by simp)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub continuous_const).intervalIntegrable a b)]; simp
  have hI1_le : ‖∫ s in a..b, (v s (ybar s) - v s z)‖ ≤ (L * ε * M) * ((b - a) ^ 2 / 2) :=
    (intervalIntegral.norm_integral_le_integral_norm hab).trans <|
      (intervalIntegral.integral_mono_on hab hI1_int.norm (hlin_c.intervalIntegrable a b)
        fun s hs ↦ (hv_lip s (hsub_ab hs) (ybar s) (hybar_mem s (hsub_ab hs)) z hz_mem).trans
          ((mul_le_mul_of_nonneg_left (hybar_diff s hs) hL).trans_eq (by ring))).trans_eq hlin_int
  have hI3_le : ‖∫ s in a..b, (vbar z - vbar (ybar s))‖ ≤ (L * ε * M) * ((b - a) ^ 2 / 2) :=
    (intervalIntegral.norm_integral_le_integral_norm hab).trans <|
      (intervalIntegral.integral_mono_on hab hI3_int.norm (hlin_c.intervalIntegrable a b)
        fun s hs ↦ (hvbar_lip z hz_mem (ybar s) (hybar_mem s (hsub_ab hs))).trans
          ((mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using hybar_diff s hs) hL).trans_eq
            (by ring))).trans_eq hlin_int
  have hI2_le : ε * ‖∫ s in a..b, (v s z - vbar z)‖ ≤ 2 * δ := by
    have hc : ContinuousOn (fun s ↦ v s z - vbar z) (Icc 0 ε⁻¹) :=
      (hv_cont z hz_mem).sub continuousOn_const
    have hsub0 (c : ℝ) (hc_mem : c ∈ Icc (0 : ℝ) ε⁻¹) : uIcc 0 c ⊆ Icc 0 ε⁻¹ := by
      rw [uIcc_of_le hc_mem.1]; exact fun _ hs ↦ ⟨hs.1, hs.2.trans hc_mem.2⟩
    have h0a := (hc.mono (hsub0 a ha_mem)).intervalIntegrable (μ := volume)
    have h0b := (hc.mono (hsub0 b hb_mem)).intervalIntegrable (μ := volume)
    rw [← intervalIntegral.integral_interval_sub_left h0b h0a]
    calc ε * ‖(∫ s in (0 : ℝ)..b, (v s z - vbar z)) - (∫ s in (0 : ℝ)..a, (v s z - vbar z))‖
        ≤ ε * ‖∫ s in (0 : ℝ)..b, (v s z - vbar z)‖ +
            ε * ‖∫ s in (0 : ℝ)..a, (v s z - vbar z)‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hε.le
      _ ≤ δ + δ := add_le_add (hkbm b hb_mem z hz_mem) (hkbm a ha_mem z hz_mem)
      _ = 2 * δ := by ring
  have htri : ε * ‖(∫ s in a..b, (v s (ybar s) - v s z)) + (∫ s in a..b, (v s z - vbar z)) +
      (∫ s in a..b, (vbar z - vbar (ybar s)))‖ ≤ ε * (‖∫ s in a..b, (v s (ybar s) - v s z)‖ +
      ‖∫ s in a..b, (v s z - vbar z)‖ + ‖∫ s in a..b, (vbar z - vbar (ybar s))‖) :=
    mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hε.le
  rw [hdecomp]; nlinarith only [htri, hI1_le, hI3_le, hI2_le, hε]

include hM in
private lemma norm_sub_integral_time_error_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) {t : ℝ}
    (ht : t ∈ Icc 0 ε⁻¹) :
    ‖ε • ∫ s in (0 : ℝ)..t, (v s (ybar s) - vbar (ybar s))‖ ≤ (4 + L * M) * Real.sqrt δ := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp only [intervalIntegral.integral_same, smul_zero, norm_zero]; positivity
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  let N : ℕ := Nat.ceil (1 / Real.sqrt δ); have hN_ge : 1 / Real.sqrt δ ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hN_lt : (N : ℝ) < 1 / Real.sqrt δ + 1 := Nat.ceil_lt_add_one (by positivity)
  let h : ℝ := t / (N : ℝ); let tk : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have htk_mem : ∀ k ≤ N, tk k ∈ Icc (0 : ℝ) ε⁻¹ := fun k hk ↦ ⟨by positivity, by
    calc (k : ℝ) * h ≤ (N : ℝ) * (t / (N : ℝ)) := by gcongr
      _ = t := mul_div_cancel₀ t hN_pos.ne'
      _ ≤ ε⁻¹ := ht.2⟩
  have htk_le : ∀ k, tk k ≤ tk (k + 1) := fun k ↦ by
    dsimp [tk]; push_cast; linarith [div_pos ht_pos hN_pos]
  have hg_cont : ContinuousOn (fun s ↦ v s (ybar s) - vbar (ybar s)) (Icc 0 ε⁻¹) :=
    (continuousOn_comp_state hL hv_cont hv_lip hybar_mem hybar_cont).sub
      (continuousOn_comp_state hL (v := fun _ ↦ vbar) (fun _ _ ↦ continuousOn_const)
        (fun _ _ ↦ hvbar_lip) hybar_mem hybar_cont)
  have hsplit : ∫ s in (0 : ℝ)..t, (v s (ybar s) - vbar (ybar s)) =
      ∑ k ∈ Finset.range N, ∫ s in tk k..tk (k + 1), (v s (ybar s) - vbar (ybar s)) := by
    rw [show (0 : ℝ) = tk 0 by simp [tk],
      show t = tk N by simp [tk, h, mul_div_cancel₀ t hN_pos.ne'],
      ← intervalIntegral.sum_integral_adjacent_intervals]
    intro k hk; refine (hg_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le (htk_le k)]
    exact fun s hs ↦ ⟨(htk_mem k (by omega)).1.trans hs.1, hs.2.trans (htk_mem (k + 1) hk).2⟩
  rw [norm_smul, Real.norm_of_nonneg hε.le, hsplit]
  have hsum : ε * ‖∑ k ∈ Finset.range N, ∫ s in tk k..tk (k + 1), (v s (ybar s) - vbar (ybar s))‖ ≤
      (N : ℝ) * (L * M * (ε * h) ^ 2 + 2 * δ) := by
    calc ε * ‖∑ k ∈ Finset.range N, ∫ s in tk k..tk (k + 1), (v s (ybar s) - vbar (ybar s))‖
        ≤ ∑ k ∈ Finset.range N, ε * ‖∫ s in tk k..tk (k + 1), (v s (ybar s) - vbar (ybar s))‖ := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hε.le
      _ ≤ ∑ k ∈ Finset.range N, (L * M * (ε * h) ^ 2 + 2 * δ) := Finset.sum_le_sum fun k hk ↦ by
          have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
          simpa [show tk (k + 1) - tk k = h by dsimp [tk]; push_cast; ring] using
            norm_sub_integral_step_le hL hε hv_cont hv_lip hvbar_lip hvbar_bdd hkbm hybar_mem
              hybar_cont hybar_deriv (htk_le k) (htk_mem k (by omega)) (htk_mem (k + 1) hkN)
      _ = (N : ℝ) * (L * M * (ε * h) ^ 2 + 2 * δ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfin1 : (N : ℝ) * (L * M * (ε * h) ^ 2) ≤ L * M * Real.sqrt δ := by
    have hεt : ε * t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2 hε.le).trans_eq (mul_inv_cancel₀ hε.ne')
    have hsq1 : (ε * t) ^ 2 ≤ 1 := sq_le_one_iff₀ (mul_nonneg hε.le ht.1) |>.mpr hεt
    have hinvN : 1 / (N : ℝ) ≤ Real.sqrt δ := by
      have hmul := mul_le_mul_of_nonneg_left hN_ge hsqrt_pos.le
      rw [mul_one_div, div_self hsqrt_pos.ne'] at hmul; exact (div_le_iff₀ hN_pos).mpr hmul
    calc (N : ℝ) * (L * M * (ε * h) ^ 2) = L * M * (ε * t) ^ 2 * (1 / (N : ℝ)) := by
          dsimp [h]; field_simp [hN_pos.ne']
      _ ≤ L * M * 1 * Real.sqrt δ := by gcongr
      _ = L * M * Real.sqrt δ := by ring
  have hfin2 : (N : ℝ) * (2 * δ) ≤ 4 * Real.sqrt δ := by
    have hδ_le_sqrt : δ ≤ Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm.trans_le
      ((mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hδ1) hsqrt_pos.le).trans_eq (one_mul _))
    have hdiv : (1 / Real.sqrt δ) * δ = Real.sqrt δ := by
      rw [one_div_mul_eq_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hδ.le]
    calc (N : ℝ) * (2 * δ) ≤ (1 / Real.sqrt δ + 1) * (2 * δ) := by gcongr
      _ = 2 * ((1 / Real.sqrt δ) * δ) + 2 * δ := by ring
      _ = 2 * Real.sqrt δ + 2 * δ := by rw [hdiv]
      _ ≤ 4 * Real.sqrt δ := by linarith only [hδ_le_sqrt]
  linarith only [hsum, hfin1, hfin2]

include hM in
private lemma norm_sub_le_of_hasKBMOrderBound_pos (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {y : ℝ → E} (hy_mem : ∀ t ∈ Icc 0 ε⁻¹, y t ∈ K) (hy_cont : ContinuousOn y (Icc 0 ε⁻¹))
    (hy_deriv : ∀ t ∈ Ico 0 ε⁻¹, HasDerivWithinAt y (ε • v t (y t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc 0 ε⁻¹) :
    ‖y t - ybar t‖ ≤ Real.exp L * ‖y 0 - ybar 0‖ + Real.exp L * (4 + L * M) * Real.sqrt δ := by
  let g : ℝ → E := fun s ↦ v s (ybar s) - vbar (ybar s)
  have hg_cont : ContinuousOn g (Icc 0 ε⁻¹) :=
    (continuousOn_comp_state hL hv_cont hv_lip hybar_mem hybar_cont).sub
      (continuousOn_comp_state hL (v := fun _ ↦ vbar) (fun _ _ ↦ continuousOn_const)
        (fun _ _ ↦ hvbar_lip) hybar_mem hybar_cont)
  have hg_int : IntervalIntegrable g volume 0 ε⁻¹ :=
    hg_cont.intervalIntegrable_of_Icc (inv_nonneg.mpr hε.le)
  let R : ℝ → E := fun s ↦ ε • ∫ τ in (0 : ℝ)..s, g τ; let w : ℝ → E := fun s ↦ y s - ybar s - R s
  have hR_cont : ContinuousOn R (Icc 0 ε⁻¹) := continuousOn_const.smul <| by
    simpa only [uIcc_of_le (inv_nonneg.mpr hε.le)] using
      intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
  have hw_deriv : ∀ s ∈ Ico (0 : ℝ) ε⁻¹,
      HasDerivWithinAt w (ε • (v s (y s) - v s (ybar s))) (Ici s) s := fun s hs ↦ by
    have hs_mem : s ∈ Icc (0 : ℝ) ε⁻¹ := Ico_subset_Icc_self hs
    have hR_d : HasDerivWithinAt R (ε • g s) (Ici s) s := by
      have hg_s := hg_int.mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le (inv_nonneg.mpr hε.le)]; exact hs_mem))
      have hmeas : StronglyMeasurableAtFilter g (𝓝[>] s) :=
        ⟨Ioc s ε⁻¹, Ioc_mem_nhdsGT hs.2, (hg_cont.mono fun (r : ℝ) (hr : r ∈ Ioc s ε⁻¹) ↦
          ⟨hs.1.trans hr.1.le, hr.2⟩).aestronglyMeasurable measurableSet_Ioc⟩
      have hcwa : ContinuousWithinAt g (Ioi s) s := (hg_cont s hs_mem).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioo (s - 1) ε⁻¹, isOpen_Ioo, ⟨by linarith, hs.2⟩,
          fun _ ⟨⟨_, hr2⟩, hr3⟩ ↦ ⟨hs.1.trans hr3.le, hr2.le⟩⟩)
      exact (intervalIntegral.integral_hasDerivWithinAt_right hg_s hmeas hcwa).const_smul ε
    refine (((hy_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs.1)).sub
      ((hybar_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs.1)) |>.sub hR_d).congr_deriv ?_
    dsimp [g]; rw [← smul_sub, ← smul_sub]; congr 1; abel
  let B : ℝ := (4 + L * M) * Real.sqrt δ
  have hR_bd : ∀ s ∈ Icc (0 : ℝ) ε⁻¹, ‖R s‖ ≤ B := fun s hs ↦
    norm_sub_integral_time_error_le hL hM hε hv_cont hv_lip hvbar_lip hvbar_bdd hkbm hybar_mem
      hybar_cont hybar_deriv hδ hδ1 hs
  have hw_bd : ∀ s ∈ Ico (0 : ℝ) ε⁻¹,
      ‖ε • (v s (y s) - v s (ybar s))‖ ≤ (ε * L) * ‖w s‖ + (ε * L) * B := fun s hs ↦ by
    have hs_mem := Ico_subset_Icc_self hs; rw [norm_smul, Real.norm_of_nonneg hε.le]
    calc ε * ‖v s (y s) - v s (ybar s)‖ ≤ ε * (L * ‖w s + R s‖) := by
          gcongr
          simpa [w, sub_sub_cancel] using hv_lip s hs_mem _ (hy_mem s hs_mem) _ (hybar_mem s hs_mem)
      _ ≤ ε * (L * (‖w s‖ + ‖R s‖)) := by gcongr; exact norm_add_le _ _
      _ ≤ (ε * L) * (‖w s‖ + B) := by rw [mul_assoc]; gcongr; exact hR_bd s hs_mem
      _ = (ε * L) * ‖w s‖ + (ε * L) * B := mul_add _ _ _
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le ((hy_cont.sub hybar_cont).sub hR_cont)
    hw_deriv (by dsimp [w, R]; simp : ‖w 0‖ ≤ ‖y 0 - ybar 0‖) hw_bd t ht
  have hwt_le : ‖w t‖ ≤ Real.exp L * ‖y 0 - ybar 0‖ + (Real.exp L - 1) * B := by
    rw [sub_zero] at hgron
    have hεLt : ε * L * t ≤ L := by
      have : ε * t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2 hε.le).trans_eq (mul_inv_cancel₀ hε.ne')
      nlinarith only [this, hL]
    rcases hL.eq_or_lt with rfl | hL_pos
    · simpa [gronwallBound] using hgron
    · have hK_ne : ε * L ≠ 0 := (mul_pos hε hL_pos).ne'
      rw [gronwallBound_of_K_ne_0 hK_ne, mul_div_cancel_left₀ B hK_ne] at hgron
      have hexp := Real.exp_le_exp.mpr hεLt
      calc ‖w t‖ ≤ ‖y 0 - ybar 0‖ * Real.exp (ε * L * t) + B * (Real.exp (ε * L * t) - 1) := hgron
        _ ≤ ‖y 0 - ybar 0‖ * Real.exp L + B * (Real.exp L - 1) := add_le_add
            (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        _ = Real.exp L * ‖y 0 - ybar 0‖ + (Real.exp L - 1) * B := by ring
  calc ‖y t - ybar t‖ = ‖w t + R t‖ := by congr 1; dsimp [w]; abel
    _ ≤ ‖w t‖ + ‖R t‖ := norm_add_le _ _
    _ ≤ Real.exp L * ‖y 0 - ybar 0‖ + (Real.exp L - 1) * B + B := add_le_add hwt_le (hR_bd t ht)
    _ = Real.exp L * ‖y 0 - ybar 0‖ + Real.exp L * (4 + L * M) * Real.sqrt δ := by dsimp [B]; ring

omit hL hε hv_cont hv_lip hvbar_lip hvbar_bdd hkbm hybar_mem hybar_cont hybar_deriv in
/-- **Bogolyubov finite-time averaging theorem**: if `v` satisfies `ODE.HasKBMOrderBound v vbar K
ε δ` with `0 ≤ δ ≤ 1`, `v` and `vbar` are `L`-Lipschitz on `K`, `‖vbar‖ ≤ M` on `K`, and `y, ybar`
remain in `K` on `[0, ε⁻¹]` solving `y' = ε • v(t, y)` and `ybar' = ε • vbar(ybar)`, then for all
`t ∈ [0, ε⁻¹]`, `‖y t - ybar t‖ ≤ exp L * ‖y 0 - ybar 0‖ + exp L * (4 + L * M) * √δ`. -/
theorem norm_sub_le_of_hasKBMOrderBound (hL : 0 ≤ L) (hM : 0 ≤ M) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hv_cont : ∀ z ∈ K, ContinuousOn (fun t ↦ v t z) (Icc 0 ε⁻¹))
    (hv_lip : ∀ t ∈ Icc 0 ε⁻¹, ∀ x ∈ K, ∀ z ∈ K, ‖v t x - v t z‖ ≤ L * ‖x - z‖)
    (hvbar_lip : ∀ x ∈ K, ∀ z ∈ K, ‖vbar x - vbar z‖ ≤ L * ‖x - z‖)
    (hvbar_bdd : ∀ x ∈ K, ‖vbar x‖ ≤ M) (hkbm : HasKBMOrderBound v vbar K ε δ)
    {y ybar : ℝ → E} (hy_mem : ∀ t ∈ Icc 0 ε⁻¹, y t ∈ K)
    (hybar_mem : ∀ t ∈ Icc 0 ε⁻¹, ybar t ∈ K)
    (hy_cont : ContinuousOn y (Icc 0 ε⁻¹)) (hybar_cont : ContinuousOn ybar (Icc 0 ε⁻¹))
    (hy_deriv : ∀ t ∈ Ico 0 ε⁻¹, HasDerivWithinAt y (ε • v t (y t)) (Ici 0) t)
    (hybar_deriv : ∀ t ∈ Ico 0 ε⁻¹, HasDerivWithinAt ybar (ε • vbar (ybar t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc 0 ε⁻¹) :
    ‖y t - ybar t‖ ≤ Real.exp L * ‖y 0 - ybar 0‖ + Real.exp L * (4 + L * M) * Real.sqrt δ := by
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · rw [Real.sqrt_zero, mul_zero, add_zero]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let C : ℝ := Real.exp L * (4 + L * M) + 1; let δ' : ℝ := min 1 ((η / C) ^ 2)
    have hδ'_pos : 0 < δ' := lt_min zero_lt_one (sq_pos_of_pos (div_pos hη (by positivity)))
    have hbd := norm_sub_le_of_hasKBMOrderBound_pos hL hM hε hv_cont hv_lip hvbar_lip hvbar_bdd
      (hkbm.mono_bound hδ'_pos.le) hybar_mem hybar_cont hybar_deriv hδ'_pos (min_le_left _ _)
      hy_mem hy_cont hy_deriv ht
    have hsqrt : Real.sqrt δ' ≤ η / C :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
    calc ‖y t - ybar t‖ ≤ Real.exp L * ‖y 0 - ybar 0‖ + Real.exp L * (4 + L * M) * (η / C) :=
          hbd.trans (by gcongr)
      _ ≤ Real.exp L * ‖y 0 - ybar 0‖ + C * (η / C) := by gcongr; linarith
      _ = Real.exp L * ‖y 0 - ybar 0‖ + η := by rw [mul_div_cancel₀ η (by positivity)]
  · exact norm_sub_le_of_hasKBMOrderBound_pos hL hM hε hv_cont hv_lip hvbar_lip hvbar_bdd hkbm
      hybar_mem hybar_cont hybar_deriv hδ_pos hδ1 hy_mem hy_cont hy_deriv ht

end BogolyubovCore

/-- **Local-to-global uniform Lipschitz extension on compact sets**: if `M` is compact, `v t` is
locally Lipschitz on an open cover `U` of `M` uniformly in `t ∈ S`, and `dist (v t x) (v t z)` is
uniformly bounded across `t ∈ S` and `x, z ∈ M`, then `v` is globally Lipschitz on `M` uniformly
in `t ∈ S`. -/
theorem exists_lipschitzOn_of_compact_local {X Y α ι : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {M : Set X} {S : Set α} {U : ι → Set X} {v : α → X → Y}
    (hM : IsCompact M) (hU_open : ∀ i, IsOpen (U i)) (hU_cover : M ⊆ ⋃ i, U i)
    (hloc : ∀ i, ∃ L : ℝ≥0, ∀ t ∈ S, LipschitzOnWith L (v t) (U i))
    (hbdd : ∃ B : ℝ, ∀ t ∈ S, ∀ x ∈ M, ∀ z ∈ M, dist (v t x) (v t z) ≤ B) :
    ∃ L : ℝ≥0, ∀ t ∈ S, LipschitzOnWith L (v t) M := by
  choose L_loc hL_loc using hloc; obtain ⟨s, hs_cover⟩ := hM.elim_finite_subcover U hU_open hU_cover
  have hs_cov' : M ⊆ ⋃ i : s, U i.val := fun x hx ↦
    let ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs_cover hx); mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric hM (fun i : s ↦ hU_open i.val) hs_cov'
  obtain ⟨B₀, hB₀⟩ := hbdd; let B : ℝ := max B₀ 0
  let L_tail : ℝ≥0 := ⟨B / δ, div_nonneg (le_max_right _ _) hδ_pos.le⟩
  refine ⟨max (s.sup L_loc) L_tail, fun t ht x hx z hz ↦ ?_⟩
  rcases lt_or_ge (dist x z) δ with hlt | hge
  · obtain ⟨⟨i, his⟩, hball⟩ := hδ x hx
    exact ((hL_loc i t ht) (hball (mem_ball_self hδ_pos))
      (hball (by simpa [mem_ball, dist_comm] using hlt))).trans (mul_le_mul_of_nonneg_right
        (ENNReal.coe_le_coe.mpr ((Finset.le_sup his).trans (le_max_left _ _))) bot_le)
  · rw [edist_dist, edist_dist, ← Real.coe_toNNReal (dist (v t x) (v t z)) dist_nonneg,
      ← Real.coe_toNNReal (dist x z) dist_nonneg, ← ENNReal.coe_nnreal_eq,
      ← ENNReal.coe_nnreal_eq, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      NNReal.coe_mul, Real.coe_toNNReal _ dist_nonneg, Real.coe_toNNReal _ dist_nonneg]
    have hmul : B ≤ (B / δ) * dist x z := (div_mul_cancel₀ B hδ_pos.ne').symm.trans_le (by gcongr)
    exact ((hB₀ t ht x hx z hz).trans (le_max_left _ _)).trans
      (hmul.trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (le_max_right (s.sup L_loc) L_tail)) dist_nonneg))

/-- **Local-to-global Lipschitz extension for a single map on a compact set**. -/
theorem exists_lipschitzOn_of_compact_single {X Y ι : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {M : Set X} {U : ι → Set X} {f : X → Y}
    (hM : IsCompact M) (hU_open : ∀ i, IsOpen (U i)) (hU_cover : M ⊆ ⋃ i, U i)
    (hloc : ∀ i, ∃ L : ℝ≥0, LipschitzOnWith L f (U i)) : ∃ L : ℝ≥0, LipschitzOnWith L f M := by
  have hf_cont : ContinuousOn f M := fun x hx ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hU_cover hx); obtain ⟨L, hL⟩ := hloc i
    exact (hL.continuousOn.continuousWithinAt hxi).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨U i, hU_open i, hxi, fun _ hy ↦ hy.1⟩)
  obtain ⟨B, hB⟩ := Metric.isBounded_iff.mp (hM.image_of_continuousOn hf_cont).isBounded
  obtain ⟨L, hL⟩ := exists_lipschitzOn_of_compact_local (S := (univ : Set Unit)) (v := fun _ ↦ f)
    hM hU_open hU_cover (fun i ↦ let ⟨L, hL⟩ := hloc i; ⟨L, fun _ _ ↦ hL⟩)
    ⟨B, fun _ _ x hx z hz ↦ hB (mem_image_of_mem f hx) (mem_image_of_mem f hz)⟩
  exact ⟨L, hL () trivial⟩

section CompactAveraging

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Set E} {U : ι → Set E} {V : κ → Set E} {v : ℝ → E → E} {vbar : E → E}
  {ρ : E → E → ℝ} {c₁ c₂ B : ℝ}
  (hM : IsCompact M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
  (hρ : ∀ x ∈ M, ∀ z ∈ M, c₁ * ‖x - z‖ ≤ ρ x z ∧ ρ x z ≤ c₂ * ‖x - z‖)
  (hU_open : ∀ i, IsOpen (U i)) (hU_cover : M ⊆ ⋃ i, U i)
  (hv_loc : ∀ i, ∃ L : ℝ≥0, ∀ t ≥ (0 : ℝ), LipschitzOnWith L (v t) (U i))
  (hv_bdd : ∀ t ≥ (0 : ℝ), ∀ x ∈ M, ‖v t x‖ ≤ B)
  (hv_cont : ∀ z ∈ M, ContinuousOn (fun t ↦ v t z) (Ici 0))
  (hV_open : ∀ j, IsOpen (V j)) (hV_cover : M ⊆ ⋃ j, V j)
  (hvbar_loc : ∀ j, ∃ L : ℝ≥0, LipschitzOnWith L vbar (V j))

include hM hc₁ hc₂ hρ hU_open hU_cover hv_loc hv_bdd hv_cont hV_open hV_cover hvbar_loc

/-- **Compact-set finite-time averaging under a general KBM order bound and equivalent metric**. -/
theorem compact_averaging_of_hasKBMOrderBound :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ δ ∈ Icc (0 : ℝ) 1,
      HasKBMOrderBound v vbar M ε δ →
      ∀ y ybar : ℝ → E, (∀ t ∈ Icc 0 ε⁻¹, y t ∈ M) → (∀ t ∈ Icc 0 ε⁻¹, ybar t ∈ M) →
        ContinuousOn y (Icc 0 ε⁻¹) → ContinuousOn ybar (Icc 0 ε⁻¹) →
        (∀ t ∈ Ico 0 ε⁻¹, HasDerivWithinAt y (ε • v t (y t)) (Ici 0) t) →
        (∀ t ∈ Ico 0 ε⁻¹, HasDerivWithinAt ybar (ε • vbar (ybar t)) (Ici 0) t) →
        ∀ t ∈ Icc 0 ε⁻¹, ρ (y t) (ybar t) ≤ C₁ * ρ (y 0) (ybar 0) + C₂ * Real.sqrt δ := by
  obtain ⟨Lv, hLv⟩ := exists_lipschitzOn_of_compact_local (S := Ici (0 : ℝ)) hM hU_open hU_cover
    hv_loc ⟨2 * B, fun t ht x hx z hz ↦ by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hv_bdd t ht x hx, hv_bdd t ht z hz])⟩
  obtain ⟨Lvb, hLvb⟩ := exists_lipschitzOn_of_compact_single hM hV_open hV_cover hvbar_loc
  let L : ℝ := max (Lv : ℝ) (Lvb : ℝ)
  obtain ⟨Mbar₀, hMbar₀⟩ :=
    ((hM.image_of_continuousOn hLvb.continuousOn).isBounded).subset_closedBall 0
  let Mbar : ℝ := max Mbar₀ 0; let C₁ : ℝ := (c₂ / c₁) * Real.exp L
  let C₂ : ℝ := c₂ * Real.exp L * (4 + L * Mbar) + 1
  refine ⟨C₁, by positivity, C₂, by positivity,
    fun ε hε δ hδ hkbm y ybar hy_mem hybar_mem hy_c hybar_c hy_d hybar_d t ht ↦ ?_⟩
  have hbd := norm_sub_le_of_hasKBMOrderBound (L := L) (M := Mbar)
    (le_trans Lv.coe_nonneg (le_max_left _ _)) (le_max_right _ _) hε hδ.1 hδ.2
    (fun z hz ↦ (hv_cont z hz).mono Icc_subset_Ici_self)
    (fun s hs x hx z hz ↦ by
      have := (hLv s hs.1).dist_le_mul x hx z hz; rw [dist_eq_norm, dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left (Lv : ℝ) Lvb) (norm_nonneg _)))
    (fun x hx z hz ↦ by
      have := hLvb.dist_le_mul x hx z hz; rw [dist_eq_norm, dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right (Lv : ℝ) Lvb) (norm_nonneg _)))
    (fun x hx ↦ (show ‖vbar x‖ ≤ Mbar₀ by
      simpa only [mem_closedBall, dist_zero_right] using
        hMbar₀ (mem_image_of_mem vbar hx)).trans (le_max_left Mbar₀ 0))
    hkbm hy_mem hybar_mem hy_c hybar_c hy_d hybar_d ht
  have h0 : (0 : ℝ) ∈ Icc 0 ε⁻¹ := ⟨le_rfl, inv_nonneg.mpr hε.le⟩
  have hnorm0 : ‖y 0 - ybar 0‖ ≤ ρ (y 0) (ybar 0) / c₁ :=
    (le_div_iff₀ hc₁).mpr (by linarith [(hρ (y 0) (hy_mem 0 h0) (ybar 0) (hybar_mem 0 h0)).1])
  calc ρ (y t) (ybar t) ≤ c₂ * ‖y t - ybar t‖ := (hρ _ (hy_mem t ht) _ (hybar_mem t ht)).2
    _ ≤ c₂ * (Real.exp L * (ρ (y 0) (ybar 0) / c₁) + Real.exp L * (4 + L * Mbar) * Real.sqrt δ) :=
        mul_le_mul_of_nonneg_left (hbd.trans (by gcongr)) hc₂.le
    _ ≤ C₁ * ρ (y 0) (ybar 0) + C₂ * Real.sqrt δ := by
        have : C₁ * ρ (y 0) (ybar 0) + (c₂ * Real.exp L * (4 + L * Mbar)) * Real.sqrt δ =
            c₂ * (Real.exp L * (ρ (y 0) (ybar 0) / c₁) +
              Real.exp L * (4 + L * Mbar) * Real.sqrt δ) := by dsimp [C₁]; ring
        rw [← this]; gcongr; dsimp [C₂]; linarith

/-- **Compact-set `O(√ε)` finite-time averaging theorem**: on any compact set `M ⊆ E` with any
equivalent distance `ρ` and an `O(ε)` KBM order bound, `ρ (y t) (ybar t) ≤ C * (ρ (y 0) (ybar 0)
+ √ε)` uniformly for `ε ∈ (0, ε₀]` and `t ∈ [0, ε⁻¹]`. -/
theorem compact_averaging_bigO {C_kbm ε₁ : ℝ} (hC_kbm : 0 ≤ C_kbm) (hε₁ : 0 < ε₁)
    (hkbm : ∀ ε ∈ Ioc (0 : ℝ) ε₁, HasKBMOrderBound v vbar M ε (C_kbm * ε)) :
    ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ∀ y ybar : ℝ → E, (∀ t ∈ Icc 0 ε⁻¹, y t ∈ M) → (∀ t ∈ Icc 0 ε⁻¹, ybar t ∈ M) →
        ContinuousOn y (Icc 0 ε⁻¹) → ContinuousOn ybar (Icc 0 ε⁻¹) →
        (∀ t ∈ Ico 0 ε⁻¹, HasDerivWithinAt y (ε • v t (y t)) (Ici 0) t) →
        (∀ t ∈ Ico 0 ε⁻¹, HasDerivWithinAt ybar (ε • vbar (ybar t)) (Ici 0) t) →
        ∀ t ∈ Icc 0 ε⁻¹, ρ (y t) (ybar t) ≤ C * (ρ (y 0) (ybar 0) + Real.sqrt ε) := by
  obtain ⟨C₁, hC₁, C₂, _, hcomp⟩ := compact_averaging_of_hasKBMOrderBound hM hc₁ hc₂ hρ
    hU_open hU_cover hv_loc hv_bdd hv_cont hV_open hV_cover hvbar_loc
  refine ⟨max C₁ (C₂ * Real.sqrt C_kbm), lt_of_lt_of_le hC₁ (le_max_left _ _),
    min ε₁ (1 / (C_kbm + 1)), lt_min hε₁ (by positivity),
    fun ε hε y ybar hy_mem hybar_mem hy_c hybar_c hy_d hybar_d t ht ↦ ?_⟩
  have hδ1 : C_kbm * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hε.2.trans (min_le_right _ _)) hC_kbm).trans <|
      by rw [mul_one_div]; exact (div_le_one (by positivity)).2 (by linarith)
  have hbd := hcomp ε hε.1 (C_kbm * ε) ⟨mul_nonneg hC_kbm hε.1.le, hδ1⟩
    (hkbm ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩)
    y ybar hy_mem hybar_mem hy_c hybar_c hy_d hybar_d t ht
  have h0 : (0 : ℝ) ∈ Icc 0 ε⁻¹ := ⟨le_rfl, inv_nonneg.mpr hε.1.le⟩
  have hρ0_nn : 0 ≤ ρ (y 0) (ybar 0) := (mul_nonneg hc₁.le (norm_nonneg _)).trans
    (hρ (y 0) (hy_mem 0 h0) (ybar 0) (hybar_mem 0 h0)).1
  rw [Real.sqrt_mul hC_kbm] at hbd
  calc ρ (y t) (ybar t) ≤ C₁ * ρ (y 0) (ybar 0) + (C₂ * Real.sqrt C_kbm) * Real.sqrt ε := by
        linarith
    _ ≤ max C₁ (C₂ * Real.sqrt C_kbm) * (ρ (y 0) (ybar 0) + Real.sqrt ε) := by
        rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

/-- `Asymptotics.IsBigO` formulation of compact-set `O(√ε)` averaging for matched-initial
trajectory families. -/
theorem compact_averaging_isBigO {C_kbm ε₁ : ℝ} (hC_kbm : 0 ≤ C_kbm) (hε₁ : 0 < ε₁)
    (hkbm : ∀ ε ∈ Ioc (0 : ℝ) ε₁, HasKBMOrderBound v vbar M ε (C_kbm * ε))
    {y ybar : ℝ → ℝ → E}
    (hy_mem : ∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ t ∈ Icc 0 ε⁻¹, y ε t ∈ M)
    (hybar_mem : ∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ t ∈ Icc 0 ε⁻¹, ybar ε t ∈ M)
    (hy_cont : ∀ ε ∈ Ioc (0 : ℝ) ε₁, ContinuousOn (y ε) (Icc 0 ε⁻¹))
    (hybar_cont : ∀ ε ∈ Ioc (0 : ℝ) ε₁, ContinuousOn (ybar ε) (Icc 0 ε⁻¹))
    (hy_deriv : ∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ t ∈ Ico 0 ε⁻¹,
      HasDerivWithinAt (y ε) (ε • v t (y ε t)) (Ici 0) t)
    (hybar_deriv : ∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ t ∈ Ico 0 ε⁻¹,
      HasDerivWithinAt (ybar ε) (ε • vbar (ybar ε t)) (Ici 0) t)
    (hinit : ∀ ε ∈ Ioc (0 : ℝ) ε₁, y ε 0 = ybar ε 0) :
    (fun ε ↦ sSup ((fun t ↦ ρ (y ε t) (ybar ε t)) '' Icc 0 ε⁻¹)) =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
  obtain ⟨C, _, ε₀, hε₀, hcomp⟩ := compact_averaging_bigO hM hc₁ hc₂ hρ hU_open hU_cover hv_loc
    hv_bdd hv_cont hV_open hV_cover hvbar_loc hC_kbm hε₁ hkbm
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min hε₀ hε₁)] with ε hε
  have hε0 : ε ∈ Ioc (0 : ℝ) ε₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε1 : ε ∈ Ioc (0 : ℝ) ε₁ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have h0 : (0 : ℝ) ∈ Icc 0 ε⁻¹ := ⟨le_rfl, inv_nonneg.mpr hε.1.le⟩
  have hρ0 : ρ (y ε 0) (ybar ε 0) = 0 := by
    have h := hρ (y ε 0) (hy_mem ε hε1 0 h0) (ybar ε 0) (hybar_mem ε hε1 0 h0)
    exact le_antisymm (by simpa [hinit ε hε1] using h.2) (by simpa [hinit ε hε1] using h.1)
  have hpt : ∀ t ∈ Icc 0 ε⁻¹, ρ (y ε t) (ybar ε t) ≤ C * Real.sqrt ε := fun t ht ↦ by
    simpa [hρ0] using hcomp ε hε0 (y ε) (ybar ε) (hy_mem ε hε1) (hybar_mem ε hε1) (hy_cont ε hε1)
      (hybar_cont ε hε1) (hy_deriv ε hε1) (hybar_deriv ε hε1) t ht
  have hnonneg : 0 ≤ sSup ((fun t ↦ ρ (y ε t) (ybar ε t)) '' Icc 0 ε⁻¹) :=
    le_trans (le_of_eq hρ0.symm)
      (le_csSup ⟨C * Real.sqrt ε, by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht⟩ ⟨0, h0, rfl⟩)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.sqrt_nonneg ε)]
  exact csSup_le ⟨ρ (y ε 0) (ybar ε 0), 0, h0, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht)

end CompactAveraging

end Bogolyubov

/-! ### 3. Eckhaus–Sanchez-Palencia Infinite-Time Averaging Near a Hurwitz Equilibrium -/

section Eckhaus

section EckhausInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {yStar : H} {vbar : H → H} {B : H →L[ℝ] H} {v U : ℝ → H → H} {DU : ℝ → H → (H →L[ℝ] H)}
  {ρ₀ M₀ M₁ M_v L_vbar : ℝ}
  (hLvbar : 0 ≤ L_vbar) (hB : B.IsHurwitzStable)
  (hvbar_lip : ∀ x ∈ closedBall yStar ρ₀, ∀ z ∈ closedBall yStar ρ₀,
    ‖vbar x - vbar z‖ ≤ L_vbar * ‖x - z‖)
  (hU_bdd : ∀ t ≥ (0 : ℝ), ∀ y ∈ closedBall yStar ρ₀, ‖U t y‖ ≤ M₀)
  (hv_bdd : ∀ t ≥ (0 : ℝ), ∀ y ∈ closedBall yStar ρ₀, ‖v t y‖ ≤ M_v)
  (hDU_bdd : ∀ t ≥ (0 : ℝ), ∀ y ∈ closedBall yStar ρ₀, ‖DU t y‖ ≤ M₁)
  (hU_deriv : ∀ t ≥ (0 : ℝ), ∀ y ∈ closedBall yStar ρ₀,
    HasFDerivAt (Function.uncurry U)
      ((ContinuousLinearMap.fst ℝ ℝ H).smulRight (v t y - vbar y) +
        (DU t y).comp (ContinuousLinearMap.snd ℝ ℝ H)) (t, y))

include hLvbar hB hvbar_lip hU_bdd hv_bdd hDU_bdd hU_deriv

private lemma eckhaus_segment_bound {ρ₁ ρ c₁ c₂ Bbar ε T : ℝ}
    (hρ : ρ = min ρ₀ ρ₁) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hBbar : Bbar = c₁ * (ρ / 2) ^ 2)
    (hρ_pos : 0 < ρ) (hε : 0 < ε)
    (hrem : ∀ x : H, dist x yStar < ρ₁ → ‖vbar x - B (x - yStar)‖ ≤ (1 / (4 * c₂)) * ‖x - yStar‖)
    (hlow : ∀ x : H, c₁ * ‖x‖ ^ 2 ≤ B.lyapunovQuadratic x)
    (hup : ∀ x : H, B.lyapunovQuadratic x ≤ c₂ * ‖x‖ ^ 2)
    (hub : ∀ x w : H, |B.lyapunovBilinForm x w| ≤ c₂ * ‖x‖ * ‖w‖)
    {y : ℝ → H} (hy_cont : ContinuousOn y (Ici 0))
    (hy_deriv : ∀ t ≥ (0 : ℝ), y t ∈ closedBall yStar ρ₀ →
      HasDerivWithinAt y (ε • v t (y t)) (Ici 0) t)
    (hy_in : ∀ s ∈ Icc 0 T, y s ∈ closedBall yStar ρ₀)
    (hV0_le : B.lyapunovQuadratic (y 0 - ε • U 0 (y 0) - yStar) ≤ Bbar / 2)
    (hAV_le : 16 * c₂ ^ 3 * (L_vbar * M₀ + M₁ * M_v) ^ 2 * ε ^ 2 ≤ Bbar / 4) :
    ∀ s ∈ Icc 0 T, B.lyapunovQuadratic (y s - ε • U s (y s) - yStar) ≤ Bbar ∧
      B.lyapunovQuadratic (y s - ε • U s (y s) - yStar) ≤
        B.lyapunovQuadratic (y 0 - ε • U 0 (y 0) - yStar) * Real.exp (-ε * (1 / (4 * c₂)) * s) +
          (16 * c₂ ^ 3 * (L_vbar * M₀ + M₁ * M_v) ^ 2 * ε ^ 2) *
            (1 - Real.exp (-ε * (1 / (4 * c₂)) * s)) := by
  let z : ℝ → H := fun s ↦ y s - ε • U s (y s); let u : ℝ → H := fun s ↦ z s - yStar
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (u s); let μ_V : ℝ := 1 / (4 * c₂)
  let K_err : ℝ := L_vbar * M₀ + M₁ * M_v; let K_V : ℝ := 4 * c₂ ^ 2 * K_err ^ 2
  have hBbar_pos : 0 < Bbar := by rw [hBbar]; positivity
  have hμ_V : 0 < μ_V := by positivity
  have hU_cont : ContinuousOn (fun s ↦ U s (y s)) (Icc 0 T) := by
    have hpair : ContinuousOn (fun τ : ℝ ↦ (τ, y τ)) (Icc 0 T) :=
      continuousOn_id.prodMk (hy_cont.mono Icc_subset_Ici_self)
    have hU_on : ContinuousOn (Function.uncurry U) ((fun τ : ℝ ↦ (τ, y τ)) '' Icc 0 T) :=
      continuousOn_of_forall_continuousAt fun _ ⟨s, hs, hp⟩ ↦
        hp ▸ (hU_deriv s hs.1 (y s) (hy_in s hs)).continuousAt
    exact hU_on.comp hpair (mapsTo_image _ _)
  have hV_cont : ContinuousOn V (Icc 0 T) := hB.continuous_lyapunovQuadratic.comp_continuousOn
    (((hy_cont.mono Icc_subset_Ici_self).sub (continuousOn_const.smul hU_cont)).sub
      continuousOn_const)
  let V' : ℝ → ℝ := fun s ↦
    2 * B.lyapunovBilinForm (u s) (ε • vbar (y s) - ε ^ 2 • DU s (y s) (v s (y s)))
  have hV_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have hy_s := (hy_deriv s hs.1 (hy_in s hs)).mono (Set.Ici_subset_Ici.mpr hs.1)
    have hU_s : HasDerivWithinAt (Function.uncurry U ∘ fun τ : ℝ ↦ (τ, y τ))
        (((ContinuousLinearMap.fst ℝ ℝ H).smulRight (v s (y s) - vbar (y s)) +
          (DU s (y s)).comp (ContinuousLinearMap.snd ℝ ℝ H)) (1, ε • v s (y s))) (Ici s) s :=
      (hU_deriv s hs.1 (y s) (hy_in s hs)).comp_hasDerivWithinAt s
        ((hasDerivWithinAt_id s (Ici s)).prodMk hy_s)
    exact hB.hasDerivWithinAt_lyapunovQuadratic_comp (((hy_s.sub (hU_s.const_smul ε)).sub_const
      yStar).congr_deriv (by simp [one_smul, smul_add, smul_sub, smul_smul, ← sq]; abel))
  have hV_ineq : ∀ s ∈ Icc 0 T, V s ≤ Bbar → V' s ≤ -(ε * μ_V) * V s + ε * (K_V * ε ^ 2) :=
    fun s hs hVs ↦ by
      have hu_norm : ‖u s‖ ≤ ρ / 2 := le_of_sq_le_sq
        (le_of_mul_le_mul_left ((hlow _).trans (hVs.trans_eq hBbar)) hc₁) (by positivity)
      have hzs_mem : z s ∈ closedBall yStar ρ₀ := by
        rw [mem_closedBall, dist_eq_norm]
        exact hu_norm.trans ((half_lt_self hρ_pos).le.trans (hρ ▸ min_le_left _ _))
      have hzs_lt : dist (z s) yStar < ρ₁ := by
        rw [dist_eq_norm]
        exact hu_norm.trans_lt ((half_lt_self hρ_pos).trans_le (hρ ▸ min_le_right _ _))
      let w₁ : H := vbar (z s) - B (u s); let w₂ : H := vbar (y s) - vbar (z s)
      let w₃ : H := -(ε • DU s (y s) (v s (y s)))
      have hw₁ : ‖w₁‖ ≤ (1 / (4 * c₂)) * ‖u s‖ := hrem (z s) hzs_lt
      have hw₂ : ‖w₂‖ ≤ ε * (L_vbar * M₀) := by
        calc ‖w₂‖ ≤ L_vbar * ‖ε • U s (y s)‖ := by
              simpa [z, w₂] using hvbar_lip _ (hy_in s hs) _ hzs_mem
          _ = L_vbar * (ε * ‖U s (y s)‖) := by rw [norm_smul, Real.norm_of_nonneg hε.le]
          _ ≤ ε * (L_vbar * M₀) := (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hU_bdd s hs.1 (y s) (hy_in s hs)) hε.le) hLvbar).trans_eq
              (by ring)
      have hw₃ : ‖w₃‖ ≤ ε * (M₁ * M_v) := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
        exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          (hDU_bdd s hs.1 _ (hy_in s hs)) (hv_bdd s hs.1 _ (hy_in s hs)) (norm_nonneg _)
          (le_trans (norm_nonneg _) (hDU_bdd s hs.1 _ (hy_in s hs))))) hε.le
      have hderiv_eq : ε • vbar (y s) - ε ^ 2 • DU s (y s) (v s (y s)) =
          ε • (B (u s) + w₁ + (w₂ + w₃)) := by dsimp [w₁, w₂, w₃]; rw [sq, mul_smul]; module
      have hlyap : 2 * B.lyapunovBilinForm (u s) (B (u s)) = -(‖u s‖ ^ 2) :=
        hB.two_mul_lyapunovBilinForm_apply (u s)
      have hV's : V' s = ε * (-(‖u s‖ ^ 2) + 2 * B.lyapunovBilinForm (u s) w₁ +
          2 * B.lyapunovBilinForm (u s) (w₂ + w₃)) := by
        dsimp only [V']
        rw [hderiv_eq, ContinuousLinearMap.lyapunovBilinForm_smul_right,
          hB.lyapunovBilinForm_add_right, hB.lyapunovBilinForm_add_right]
        rw [show 2 * (ε * (B.lyapunovBilinForm (u s) (B (u s)) + B.lyapunovBilinForm (u s) w₁ +
            B.lyapunovBilinForm (u s) (w₂ + w₃))) = ε * (2 * B.lyapunovBilinForm (u s) (B (u s))
            + 2 * B.lyapunovBilinForm (u s) w₁ + 2 * B.lyapunovBilinForm (u s) (w₂ + w₃)) by ring,
          hlyap]
      have hb1 : 2 * B.lyapunovBilinForm (u s) w₁ ≤ (1 / 2 : ℝ) * ‖u s‖ ^ 2 := by
        have h1 : B.lyapunovBilinForm (u s) w₁ ≤ c₂ * ‖u s‖ * ‖w₁‖ :=
          (le_abs_self _).trans (hub _ _)
        calc 2 * B.lyapunovBilinForm (u s) w₁ ≤ 2 * (c₂ * ‖u s‖ * ‖w₁‖) := by gcongr
          _ ≤ 2 * (c₂ * ‖u s‖ * ((1 / (4 * c₂)) * ‖u s‖)) := by gcongr
          _ = (1 / 2 : ℝ) * ‖u s‖ ^ 2 := by field_simp [hc₂.ne']; ring
      have hb23 : 2 * B.lyapunovBilinForm (u s) (w₂ + w₃) ≤
          (1 / 4 : ℝ) * ‖u s‖ ^ 2 + K_V * ε ^ 2 := by
        have hw23 : ‖w₂ + w₃‖ ≤ ε * K_err := (norm_add_le _ _).trans (by linarith only [hw₂, hw₃])
        have h1 : B.lyapunovBilinForm (u s) (w₂ + w₃) ≤ c₂ * ‖u s‖ * ‖w₂ + w₃‖ :=
          (le_abs_self _).trans (hub _ _)
        have h2 : 2 * B.lyapunovBilinForm (u s) (w₂ + w₃) ≤ 2 * c₂ * ‖u s‖ * (ε * K_err) := by
          calc 2 * B.lyapunovBilinForm (u s) (w₂ + w₃) ≤ 2 * (c₂ * ‖u s‖ * ‖w₂ + w₃‖) := by gcongr
            _ ≤ 2 * (c₂ * ‖u s‖ * (ε * K_err)) := by gcongr
            _ = 2 * c₂ * ‖u s‖ * (ε * K_err) := by ring
        have hsq : 0 ≤ (1 / 2 * ‖u s‖ - 2 * c₂ * ε * K_err) ^ 2 := sq_nonneg _
        dsimp [K_V]; linarith only [h2, hsq]
      have hdiv : -(1 / 4 : ℝ) * ‖u s‖ ^ 2 ≤ -μ_V * V s := by
        have hpos : μ_V * V s ≤ (1 / 4 : ℝ) * ‖u s‖ ^ 2 := by
          dsimp [μ_V]; rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
          linarith only [hup (u s)]
        linarith only [hpos]
      rw [hV's]
      exact (mul_le_mul_of_nonneg_left (by
        linarith only [hb1, hb23, hdiv] : -(‖u s‖ ^ 2) + 2 * B.lyapunovBilinForm (u s) w₁ +
          2 * B.lyapunovBilinForm (u s) (w₂ + w₃) ≤ -μ_V * V s + K_V * ε ^ 2)
        hε.le).trans_eq (by ring)
  have hratio : ε * (K_V * ε ^ 2) / (ε * μ_V) = 16 * c₂ ^ 3 * K_err ^ 2 * ε ^ 2 := by
    dsimp [K_V, μ_V]; field_simp [hε.ne', hc₂.ne']; ring
  have hall_V : ∀ s ∈ Icc 0 T, V s ≤ Bbar := fun s hs ↦ by
    by_contra hgt; push Not at hgt
    let S_B : Set ℝ := {r ∈ Icc 0 T | Bbar ≤ V r}
    have hS_closed : IsClosed S_B := hV_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let s_star := sInf S_B
    have hs_mem : s_star ∈ S_B := hS_closed.csInf_mem ⟨s, hs, hgt.le⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have hs_pos : 0 < s_star := lt_of_le_of_ne hs_mem.1.1 fun h0 ↦ by
      linarith only [h0 ▸ hs_mem.2, hV0_le, hBbar_pos]
    have hless : ∀ r ∈ Ico 0 s_star, V r < Bbar := fun r hr ↦ by
      by_contra hnot
      exact (not_le_of_gt hr.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
        ⟨⟨hr.1, hr.2.le.trans hs_mem.1.2⟩, not_lt.mp hnot⟩)
    have hbd_r : ∀ r ∈ Ico 0 s_star, V r ≤ (3 / 4) * Bbar := fun r hr ↦ by
      have hIco := le_affine_exp_of_hasDerivWithinAt_le_Ico (μ := ε * μ_V) (c := ε * (K_V * ε ^ 2))
        (mul_pos hε hμ_V) (hV_cont.mono fun _ hx ↦ ⟨hx.1, hx.2.le.trans hs_mem.1.2⟩)
        (fun x hx ↦ hV_deriv x ⟨hx.1, hx.2.le.trans hs_mem.1.2⟩)
        (fun x hx ↦ hV_ineq x ⟨hx.1, hx.2.le.trans hs_mem.1.2⟩ (hless x hx).le) hr
      simp only [sub_zero, neg_mul, hratio, mul_assoc] at hIco
      have h1 := Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hε.le (mul_nonneg hμ_V.le hr.1)))
      have h0 : 0 ≤ Real.exp (-(ε * (μ_V * r))) := (Real.exp_pos _).le
      have hp1 := mul_le_mul hV0_le h1 h0 (by positivity)
      have hp2 : 16 * (c₂ ^ 3 * (K_err ^ 2 * (ε ^ 2 * (1 - Real.exp (-(ε * (μ_V * r))))))) ≤
          (Bbar / 4) * 1 := by
        have hAV' : 16 * (c₂ ^ 3 * (K_err ^ 2 * ε ^ 2)) ≤ Bbar / 4 := by
          simpa only [mul_assoc] using hAV_le
        calc 16 * (c₂ ^ 3 * (K_err ^ 2 * (ε ^ 2 * (1 - Real.exp (-(ε * (μ_V * r)))))))
            = (16 * (c₂ ^ 3 * (K_err ^ 2 * ε ^ 2))) * (1 - Real.exp (-(ε * (μ_V * r)))) := by ring
          _ ≤ (Bbar / 4) * 1 := mul_le_mul hAV' (by linarith only [h0]) (sub_nonneg.mpr h1)
                (by positivity)
      linarith only [hIco, hp1, hp2]
    have hne : (𝓝[Ico 0 s_star] s_star).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hs_pos]; infer_instance
    have hcwa : ContinuousWithinAt V (Ico 0 s_star) s_star :=
      (hV_cont s_star hs_mem.1).mono fun _ hr ↦ ⟨hr.1, hr.2.le.trans hs_mem.1.2⟩
    linarith only [le_of_tendsto hcwa (eventually_nhdsWithin_of_forall hbd_r), hs_mem.2, hBbar_pos]
  intro s hs; refine ⟨hall_V s hs, ?_⟩
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · simp
  · have hT_pos : 0 < T := hs_pos.trans_le hs.2
    have haff_Ico : ∀ r ∈ Ico 0 T, V r ≤ V 0 * Real.exp (-ε * μ_V * r) +
        (16 * c₂ ^ 3 * K_err ^ 2 * ε ^ 2) * (1 - Real.exp (-ε * μ_V * r)) := fun r hr ↦ by
      have hIco := le_affine_exp_of_hasDerivWithinAt_le_Ico (μ := ε * μ_V) (c := ε * (K_V * ε ^ 2))
        (mul_pos hε hμ_V) (hV_cont.mono Ico_subset_Icc_self)
        (fun x hx ↦ hV_deriv x (Ico_subset_Icc_self hx))
        (fun x hx ↦ hV_ineq x (Ico_subset_Icc_self hx) (hall_V x (Ico_subset_Icc_self hx))) hr
      simpa only [sub_zero, neg_mul, hratio, mul_assoc] using hIco
    rcases hs.2.eq_or_lt with rfl | hs_lt
    · have hne : (𝓝[Ico 0 s] s).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hT_pos]; infer_instance
      have hR_cont : Continuous (fun r : ℝ ↦ V 0 * Real.exp (-ε * μ_V * r) +
          (16 * c₂ ^ 3 * K_err ^ 2 * ε ^ 2) * (1 - Real.exp (-ε * μ_V * r))) := by fun_prop
      exact le_of_tendsto_of_tendsto ((hV_cont s hs).mono Ico_subset_Icc_self)
        hR_cont.continuousAt.continuousWithinAt (eventually_nhdsWithin_of_forall haff_Ico)
    · exact haff_Ico s ⟨hs.1, hs_lt⟩

private lemma exists_exp_attracting_averaging_innerProductSpace
    (hρ₀ : 0 < ρ₀) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hMv : 0 ≤ M_v)
    (hvbar0 : vbar yStar = 0) (hvbar_deriv : HasFDerivAt vbar B yStar) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) ρ₀, ∃ ε₀ > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ y : ℝ → H, ContinuousOn y (Ici 0) →
        (∀ t ≥ (0 : ℝ), y t ∈ closedBall yStar ρ₀ →
          HasDerivWithinAt y (ε • v t (y t)) (Ici 0) t) →
        ‖y 0 - yStar‖ < δ₀ →
        ∀ t ≥ (0 : ℝ), y t ∈ ball yStar ρ₀ ∧
          ‖y t - yStar‖ ≤ C * (ε + ‖y 0 - yStar‖ * Real.exp (-ε * μ * t)) := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1)); have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦
    ((le_abs_self _).trans (hub u u)).trans_eq (by ring)
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hvbar_deriv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  have hrem' : ∀ x : H, dist x yStar < ρ₁ →
      ‖vbar x - B (x - yStar)‖ ≤ (1 / (4 * c₂)) * ‖x - yStar‖ :=
    fun x hx ↦ by simpa [hvbar0] using hrem hx
  let ρ : ℝ := min ρ₀ ρ₁; have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  let Bbar : ℝ := c₁ * (ρ / 2) ^ 2; have hBbar : 0 < Bbar := by positivity
  let μ : ℝ := 1 / (8 * c₂); have hμ_pos : 0 < μ := by positivity
  let K_err : ℝ := L_vbar * M₀ + M₁ * M_v; have hK_err : 0 ≤ K_err := by positivity
  let r₀ : ℝ := Real.sqrt (Bbar / (2 * c₂)); have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  let δ₀ : ℝ := min (ρ₀ / 2) (r₀ / 2)
  let ε₀ : ℝ := min (ρ / (4 * (M₀ + 1)))
    (min (r₀ / (2 * (M₀ + 1))) (Real.sqrt (Bbar / (4 * (16 * c₂ ^ 3 * K_err ^ 2 + 1)))))
  let C : ℝ := M₀ + Real.sqrt (c₂ / c₁) * (1 + M₀ + 4 * c₂ * K_err) + 1
  refine ⟨δ₀, ⟨lt_min (half_pos hρ₀) (half_pos hr₀), (min_le_left _ _).trans_lt (half_lt_self hρ₀)⟩,
    ε₀, lt_min (by positivity) (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))),
    μ, hμ_pos, C, by positivity, fun ε hε y hy_cont hy_deriv hy0 ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hMdiv (a k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hle : ε ≤ a / (k * (M₀ + 1))) :
      ε * M₀ ≤ a / k := by
    calc ε * M₀ ≤ (a / (k * (M₀ + 1))) * M₀ := mul_le_mul_of_nonneg_right hle hM₀
      _ = (a / k) * (M₀ / (M₀ + 1)) := by field_simp [(by positivity : M₀ + 1 ≠ 0)]
      _ ≤ (a / k) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      _ = a / k := mul_one _
  have hεM₀_rho : ε * M₀ ≤ ρ / 4 := hMdiv ρ 4 hρ.le (by norm_num) (hε.2.trans (min_le_left _ _))
  have hV0_le : B.lyapunovQuadratic (y 0 - ε • U 0 (y 0) - yStar) ≤ Bbar / 2 := by
    have h0_mem : y 0 ∈ closedBall yStar ρ₀ := by
      rw [mem_closedBall, dist_eq_norm]
      exact hy0.le.trans ((min_le_left _ _).trans (half_lt_self hρ₀).le)
    have h2 : ε * M₀ ≤ r₀ / 2 :=
      hMdiv r₀ 2 hr₀.le two_pos (hε.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hu0 : ‖y 0 - ε • U 0 (y 0) - yStar‖ ≤ r₀ := by
      rw [sub_right_comm]; have hU0 := hU_bdd 0 le_rfl (y 0) h0_mem
      calc ‖(y 0 - yStar) - ε • U 0 (y 0)‖ ≤ ‖y 0 - yStar‖ + ‖ε • U 0 (y 0)‖ := norm_sub_le _ _
        _ ≤ r₀ / 2 + ε * M₀ := by
            rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
            exact add_le_add (hy0.le.trans (min_le_right _ _))
              (mul_le_mul_of_nonneg_left hU0 hε_pos.le)
        _ ≤ r₀ / 2 + r₀ / 2 := by linarith only [h2]
        _ = r₀ := add_halves r₀
    have hsq : ‖y 0 - ε • U 0 (y 0) - yStar‖ ^ 2 ≤ Bbar / (2 * c₂) := by
      have := pow_le_pow_left₀ (norm_nonneg _) hu0 2
      rwa [Real.sq_sqrt (div_pos hBbar (by positivity)).le] at this
    calc B.lyapunovQuadratic (y 0 - ε • U 0 (y 0) - yStar) ≤ c₂ * (Bbar / (2 * c₂)) :=
          (hup _).trans (mul_le_mul_of_nonneg_left hsq hc₂.le)
      _ = Bbar / 2 := by field_simp [hc₂.ne']
  have hAV_le : 16 * c₂ ^ 3 * K_err ^ 2 * ε ^ 2 ≤ Bbar / 4 := by
    have hε_sq : ε ^ 2 ≤ Bbar / (4 * (16 * c₂ ^ 3 * K_err ^ 2 + 1)) := by
      have h1 := pow_le_pow_left₀ hε_pos.le
        (hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))) 2
      rwa [Real.sq_sqrt (div_pos hBbar (by positivity)).le] at h1
    calc 16 * c₂ ^ 3 * K_err ^ 2 * ε ^ 2
        ≤ (16 * c₂ ^ 3 * K_err ^ 2 + 1) * (Bbar / (4 * (16 * c₂ ^ 3 * K_err ^ 2 + 1))) :=
          mul_le_mul (by linarith) hε_sq (sq_nonneg _) (by positivity)
      _ = Bbar / 4 := by field_simp [(by positivity : (16 * c₂ ^ 3 * K_err ^ 2 + 1 : ℝ) ≠ 0)]
  have hy_ball : ∀ t ≥ (0 : ℝ), y t ∈ ball yStar ρ₀ := by
    by_contra hnot; push Not at hnot
    let E_exit : Set ℝ := {t ∈ Ici (0 : ℝ) | ρ₀ ≤ ‖y t - yStar‖}
    have hE_closed : IsClosed E_exit :=
      (hy_cont.sub continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    obtain ⟨t0, ht0_ge, ht0_out⟩ := hnot; let t_star := sInf E_exit
    have hts_mem : t_star ∈ E_exit := hE_closed.csInf_mem
      ⟨t0, ht0_ge, by simpa [mem_ball, dist_eq_norm] using ht0_out⟩ ⟨0, fun _ h ↦ h.1⟩
    have hts_pos : 0 < t_star := lt_of_le_of_ne hts_mem.1 fun h0 ↦ by
      have := hts_mem.2; rw [← h0] at this
      linarith only [hy0, this, (min_le_left (ρ₀ / 2) (r₀ / 2)).trans (half_lt_self hρ₀).le]
    have hlt_prev : ∀ s ∈ Ico 0 t_star, ‖y s - yStar‖ < ρ₀ := fun s hs ↦ by
      by_contra hge; push Not at hge
      exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hs.1, hge⟩)
    have hts_le : ‖y t_star - yStar‖ ≤ ρ₀ := by
      have hne : (𝓝[Ico 0 t_star] t_star).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hts_pos]; infer_instance
      exact le_of_tendsto (((hy_cont t_star hts_mem.1).sub continuousWithinAt_const).norm.mono
        Ico_subset_Ici_self) (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_prev s hs).le)
    have hy_in : ∀ s ∈ Icc 0 t_star, y s ∈ closedBall yStar ρ₀ := fun s hs ↦ by
      rw [mem_closedBall, dist_eq_norm]
      exact hs.2.eq_or_lt.elim (fun h ↦ h ▸ hts_le) fun hlt ↦ (hlt_prev s ⟨hs.1, hlt⟩).le
    have hV_ts := (eckhaus_segment_bound hLvbar hB hvbar_lip hU_bdd hv_bdd hDU_bdd hU_deriv rfl
      hc₁ hc₂ rfl hρ hε_pos hrem' hlow hup hub hy_cont hy_deriv hy_in hV0_le hAV_le)
      t_star ⟨hts_pos.le, le_rfl⟩
    have huts : ‖y t_star - ε • U t_star (y t_star) - yStar‖ ≤ ρ / 2 :=
      le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow _).trans hV_ts.1) hc₁) (by positivity)
    have hUts := hU_bdd t_star hts_pos.le (y t_star) (hy_in t_star ⟨hts_pos.le, le_rfl⟩)
    have hlt_exit : ‖y t_star - yStar‖ < ρ₀ := by
      calc ‖y t_star - yStar‖ = ‖(y t_star - ε • U t_star (y t_star) - yStar) +
            ε • U t_star (y t_star)‖ := by congr 1; abel
        _ ≤ ‖y t_star - ε • U t_star (y t_star) - yStar‖ +
              ‖ε • U t_star (y t_star)‖ := norm_add_le _ _
        _ ≤ ρ / 2 + ε * M₀ := by
            rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
            exact add_le_add huts (mul_le_mul_of_nonneg_left hUts hε_pos.le)
        _ < ρ₀ := by linarith only [hεM₀_rho, min_le_left ρ₀ ρ₁, hρ]
    linarith only [hts_mem.2, hlt_exit]
  intro t ht; refine ⟨hy_ball t ht, ?_⟩
  have hy_in : ∀ s ∈ Icc 0 t, y s ∈ closedBall yStar ρ₀ :=
    fun s hs ↦ Metric.ball_subset_closedBall (hy_ball s hs.1)
  have hVt := (eckhaus_segment_bound hLvbar hB hvbar_lip hU_bdd hv_bdd hDU_bdd hU_deriv rfl hc₁
    hc₂ rfl hρ hε_pos hrem' hlow hup hub hy_cont hy_deriv hy_in hV0_le hAV_le) t ⟨ht, le_rfl⟩
  let u0 := y 0 - ε • U 0 (y 0) - yStar; let ut := y t - ε • U t (y t) - yStar
  have hVt_le : B.lyapunovQuadratic ut ≤
      c₂ * ‖u0‖ ^ 2 * Real.exp (-ε * (1 / (4 * c₂)) * t) + 16 * c₂ ^ 3 * K_err ^ 2 * ε ^ 2 :=
    hVt.2.trans (add_le_add (mul_le_mul_of_nonneg_right (hup u0) (Real.exp_pos _).le)
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)))
  have hut_sq : ‖ut‖ ^ 2 ≤ (Real.sqrt (c₂ / c₁) * ‖u0‖ * Real.exp (-ε * μ * t)) ^ 2 +
      (4 * c₂ * Real.sqrt (c₂ / c₁) * K_err * ε) ^ 2 := by
    have hsq_exp : (Real.exp (-ε * μ * t)) ^ 2 = Real.exp (-ε * (1 / (4 * c₂)) * t) := by
      rw [← Real.exp_natCast_mul]; congr 1; dsimp [μ]; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hc₂ hc₁).le, hsq_exp,
      mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_pos hc₂ hc₁).le]
    calc ‖ut‖ ^ 2 ≤ B.lyapunovQuadratic ut / c₁ :=
          (le_div_iff₀ hc₁).mpr (by rw [mul_comm]; exact hlow ut)
      _ ≤ (c₂ * ‖u0‖ ^ 2 * Real.exp (-ε * (1 / (4 * c₂)) * t) +
            16 * c₂ ^ 3 * K_err ^ 2 * ε ^ 2) / c₁ := div_le_div_of_nonneg_right hVt_le hc₁.le
      _ = (c₂ / c₁) * ‖u0‖ ^ 2 * Real.exp (-ε * (1 / (4 * c₂)) * t) +
            (4 ^ 2 * c₂ ^ 2 * (c₂ / c₁) * K_err ^ 2 * ε ^ 2) := by field_simp [hc₁.ne']; ring
  have hut_le : ‖ut‖ ≤ Real.sqrt (c₂ / c₁) * ‖u0‖ * Real.exp (-ε * μ * t) +
      4 * c₂ * Real.sqrt (c₂ / c₁) * K_err * ε := by
    have ha_nn : 0 ≤ Real.sqrt (c₂ / c₁) * ‖u0‖ * Real.exp (-ε * μ * t) := by positivity
    have hb_nn : 0 ≤ 4 * c₂ * Real.sqrt (c₂ / c₁) * K_err * ε := by positivity
    refine le_of_sq_le_sq (hut_sq.trans ?_) (by positivity)
    nlinarith only [mul_nonneg ha_nn hb_nn,
      add_sq (Real.sqrt (c₂ / c₁) * ‖u0‖ * Real.exp (-ε * μ * t))
        (4 * c₂ * Real.sqrt (c₂ / c₁) * K_err * ε)]
  have hu0_le : ‖u0‖ ≤ ‖y 0 - yStar‖ + ε * M₀ := by
    have hεU0 : ‖ε • U 0 (y 0)‖ ≤ ε * M₀ := by
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
      exact mul_le_mul_of_nonneg_left (hU_bdd 0 le_rfl (y 0) (hy_in 0 ⟨le_rfl, ht⟩)) hε_pos.le
    rw [show u0 = (y 0 - yStar) - ε • U 0 (y 0) by dsimp [u0]; rw [sub_right_comm]]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hεU0)
  have hut_le' : ‖ut‖ ≤ Real.sqrt (c₂ / c₁) * (‖y 0 - yStar‖ + ε * M₀) * Real.exp (-ε * μ * t) +
      4 * c₂ * Real.sqrt (c₂ / c₁) * K_err * ε := hut_le.trans (by gcongr)
  have hUt := hU_bdd t ht (y t) (hy_in t ⟨ht, le_rfl⟩)
  have hexp1 : Real.exp (-ε * μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [neg_mul, neg_mul, neg_nonpos]; exact mul_nonneg (mul_nonneg hε_pos.le hμ_pos.le) ht)
  have hexp_M₀ : Real.sqrt (c₂ / c₁) * (ε * M₀) * Real.exp (-ε * μ * t) ≤
      Real.sqrt (c₂ / c₁) * (ε * M₀) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
  have hsq_nn : 0 ≤ Real.sqrt (c₂ / c₁) := Real.sqrt_nonneg _
  have h4 : 0 ≤ 4 * c₂ * K_err := by positivity
  have hsq_le : Real.sqrt (c₂ / c₁) ≤ C := by dsimp [C]; nlinarith only [hsq_nn, hM₀, h4]
  have hC_ge : M₀ + Real.sqrt (c₂ / c₁) * (M₀ + 4 * c₂ * K_err) ≤ C := by
    dsimp [C]; nlinarith only [hsq_nn]
  have hεU : ‖ε • U t (y t)‖ ≤ ε * M₀ := by
    rw [norm_smul, Real.norm_of_nonneg hε_pos.le]; exact mul_le_mul_of_nonneg_left hUt hε_pos.le
  calc ‖y t - yStar‖ = ‖ut + ε • U t (y t)‖ := by congr 1; dsimp [ut]; abel
    _ ≤ ‖ut‖ + ‖ε • U t (y t)‖ := norm_add_le _ _
    _ ≤ (Real.sqrt (c₂ / c₁) * (‖y 0 - yStar‖ + ε * M₀) * Real.exp (-ε * μ * t) +
          4 * c₂ * Real.sqrt (c₂ / c₁) * K_err * ε) + ε * M₀ := add_le_add hut_le' hεU
    _ = Real.sqrt (c₂ / c₁) * (‖y 0 - yStar‖ * Real.exp (-ε * μ * t)) +
          Real.sqrt (c₂ / c₁) * (ε * M₀) * Real.exp (-ε * μ * t) +
          (4 * c₂ * Real.sqrt (c₂ / c₁) * K_err + M₀) * ε := by ring
    _ ≤ Real.sqrt (c₂ / c₁) * (‖y 0 - yStar‖ * Real.exp (-ε * μ * t)) +
          (M₀ + Real.sqrt (c₂ / c₁) * (M₀ + 4 * c₂ * K_err)) * ε := by linarith only [hexp_M₀]
    _ ≤ C * (‖y 0 - yStar‖ * Real.exp (-ε * μ * t)) + C * ε :=
        add_le_add (mul_le_mul_of_nonneg_right hsq_le (by positivity))
          (mul_le_mul_of_nonneg_right hC_ge hε_pos.le)
    _ = C * (ε + ‖y 0 - yStar‖ * Real.exp (-ε * μ * t)) := by ring

end EckhausInner

/-- **Eckhaus–Sanchez-Palencia infinite-time averaging near a Hurwitz equilibrium**: on any
finite-dimensional real normed space `E`, if `vbar yStar = 0` has Hurwitz-stable linearization `A`
and `U` is a bounded near-identity corrector with bounded spatial derivative `DU` satisfying
`∂_t U + ∂_y U = (v - vbar, DU)` on `[0, ∞) × closedBall yStar ρ₀`, then solutions starting
sufficiently close to `yStar` stay in `ball yStar ρ₀` for all `t ≥ 0` and satisfy
`‖y t - yStar‖ ≤ C * (ε + ‖y 0 - yStar‖ * exp (-ε * μ * t))`. -/
theorem exists_exp_attracting_averaging_of_isHurwitzStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {yStar : E} {vbar : E → E} {A : E →L[ℝ] E} {v U : ℝ → E → E} {DU : ℝ → E → (E →L[ℝ] E)}
    {ρ₀ M₀ M₁ M_v L_vbar : ℝ}
    (hρ₀ : 0 < ρ₀) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hMv : 0 ≤ M_v) (hLvbar : 0 ≤ L_vbar)
    (hvbar0 : vbar yStar = 0) (hvbar_deriv : HasFDerivAt vbar A yStar) (hA : A.IsHurwitzStable)
    (hvbar_lip : ∀ x ∈ closedBall yStar ρ₀, ∀ z ∈ closedBall yStar ρ₀,
      ‖vbar x - vbar z‖ ≤ L_vbar * ‖x - z‖)
    (hU_bdd : ∀ t ≥ (0 : ℝ), ∀ y ∈ closedBall yStar ρ₀, ‖U t y‖ ≤ M₀)
    (hv_bdd : ∀ t ≥ (0 : ℝ), ∀ y ∈ closedBall yStar ρ₀, ‖v t y‖ ≤ M_v)
    (hDU_bdd : ∀ t ≥ (0 : ℝ), ∀ y ∈ closedBall yStar ρ₀, ‖DU t y‖ ≤ M₁)
    (hU_deriv : ∀ t ≥ (0 : ℝ), ∀ y ∈ closedBall yStar ρ₀,
      HasFDerivAt (Function.uncurry U)
        ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (v t y - vbar y) +
          (DU t y).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, y)) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) ρ₀, ∃ ε₀ > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ y : ℝ → E, ContinuousOn y (Ici 0) →
        (∀ t ≥ (0 : ℝ), y t ∈ closedBall yStar ρ₀ →
          HasDerivWithinAt y (ε • v t (y t)) (Ici 0) t) →
        ‖y 0 - yStar‖ < δ₀ →
        ∀ t ≥ (0 : ℝ), y t ∈ ball yStar ρ₀ ∧
          ‖y t - yStar‖ ≤ C * (ε + ‖y 0 - yStar‖ * Real.exp (-ε * μ * t)) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨ρ₀ / 2, ⟨half_pos hρ₀, half_lt_self hρ₀⟩, 1, one_pos, 1, one_pos, 1, one_pos,
      fun ε hε y _ _ _ t _ ↦ ?_⟩
    simp [Subsingleton.elim (y t) yStar, Subsingleton.elim (y 0) yStar, hρ₀, hε.1.le]
  · let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let e : E ≃L[ℝ] H := ((Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv
    let B : H →L[ℝ] H := (e : E →L[ℝ] H).comp (A.comp (e.symm : H →L[ℝ] E))
    have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e A).mpr hA
    have hC₁ : 0 < ‖(e : E →L[ℝ] H)‖ := norm_pos_iff.mpr fun h ↦ by
      obtain ⟨x, hx⟩ := exists_ne (0 : E)
      have hex : e x = 0 := by simpa using DFunLike.congr_fun h x
      exact hx (e.injective (hex.trans (map_zero e).symm))
    have hC₂ : 0 < ‖(e.symm : H →L[ℝ] E)‖ := norm_pos_iff.mpr fun h ↦ by
      obtain ⟨x, hx⟩ := exists_ne (0 : E); exact hx (by simpa using DFunLike.congr_fun h (e x))
    let C₁ : ℝ := ‖(e : E →L[ℝ] H)‖; let C₂ : ℝ := ‖(e.symm : H →L[ℝ] E)‖
    let yStarH : H := e yStar; let rH : ℝ := ρ₀ / C₂
    let vbarH : H → H := fun w ↦ e (vbar (e.symm w))
    let vH : ℝ → H → H := fun t w ↦ e (v t (e.symm w))
    let UH : ℝ → H → H := fun t w ↦ e (U t (e.symm w))
    let DUH : ℝ → H → (H →L[ℝ] H) := fun t w ↦
      (e : E →L[ℝ] H).comp ((DU t (e.symm w)).comp (e.symm : H →L[ℝ] E))
    have hback_mem : ∀ w ∈ closedBall yStarH rH, e.symm w ∈ closedBall yStar ρ₀ := fun w hw ↦ by
      rw [mem_closedBall, dist_eq_norm] at hw ⊢
      rw [show e.symm w - yStar = (e.symm : H →L[ℝ] E) (w - yStarH) by simp [yStarH]]
      calc ‖(e.symm : H →L[ℝ] E) (w - yStarH)‖ ≤ C₂ * ‖w - yStarH‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₂ * (ρ₀ / C₂) := mul_le_mul_of_nonneg_left hw hC₂.le
        _ = ρ₀ := mul_div_cancel₀ ρ₀ hC₂.ne'
    have hvbarH_deriv : HasFDerivAt vbarH B yStarH := by
      have hf' : HasFDerivAt vbar A (e.symm yStarH) := by simpa [yStarH] using hvbar_deriv
      exact (e : E →L[ℝ] H).hasFDerivAt.comp yStarH
        (hf'.comp yStarH (e.symm : H →L[ℝ] E).hasFDerivAt)
    have hvbarH_lip : ∀ x ∈ closedBall yStarH rH, ∀ z ∈ closedBall yStarH rH,
        ‖vbarH x - vbarH z‖ ≤ (C₁ * L_vbar * C₂) * ‖x - z‖ := fun x hx z hz ↦ by
      rw [show vbarH x - vbarH z = (e : E →L[ℝ] H) (vbar (e.symm x) - vbar (e.symm z)) by
        simp [vbarH]]
      calc ‖(e : E →L[ℝ] H) (vbar (e.symm x) - vbar (e.symm z))‖
          ≤ C₁ * ‖vbar (e.symm x) - vbar (e.symm z)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₁ * (L_vbar * ‖(e.symm : H →L[ℝ] E) (x - z)‖) := by
            gcongr; simpa using hvbar_lip _ (hback_mem x hx) _ (hback_mem z hz)
        _ ≤ C₁ * (L_vbar * (C₂ * ‖x - z‖)) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = (C₁ * L_vbar * C₂) * ‖x - z‖ := by ring
    have hDUH_bdd : ∀ t ≥ (0 : ℝ), ∀ w ∈ closedBall yStarH rH, ‖DUH t w‖ ≤ C₁ * M₁ * C₂ :=
      fun t ht w hw ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hDU_bdd t ht _ (hback_mem w hw)) hC₂.le)) hC₁.le).trans_eq
          (by ring)
    have hUH_deriv : ∀ t ≥ (0 : ℝ), ∀ w ∈ closedBall yStarH rH,
        HasFDerivAt (Function.uncurry UH)
          ((ContinuousLinearMap.fst ℝ ℝ H).smulRight (vH t w - vbarH w) +
            (DUH t w).comp (ContinuousLinearMap.snd ℝ ℝ H)) (t, w) := fun t ht w hw ↦ by
      have hpair := hasFDerivAt_fst.prodMk ((e.symm : H →L[ℝ] E).hasFDerivAt.comp (t, w)
        hasFDerivAt_snd)
      refine ((e : E →L[ℝ] H).hasFDerivAt.comp (t, w)
        ((hU_deriv t ht (e.symm w) (hback_mem w hw)).comp (t, w) hpair)).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dt, dw⟩; simp [vH, vbarH, DUH]
    obtain ⟨δH, hδH, ε₀, hε₀, μ, hμ, CH, hCH, hmain⟩ :=
      exists_exp_attracting_averaging_innerProductSpace
        (mul_nonneg (mul_nonneg hC₁.le hLvbar) hC₂.le) hB hvbarH_lip
        (fun t ht w hw ↦ (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (hU_bdd t ht _ (hback_mem w hw)) hC₁.le))
        (fun t ht w hw ↦ (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (hv_bdd t ht _ (hback_mem w hw)) hC₁.le))
        hDUH_bdd hUH_deriv (div_pos hρ₀ hC₂) (mul_nonneg hC₁.le hM₀)
        (mul_nonneg (mul_nonneg hC₁.le hM₁) hC₂.le) (mul_nonneg hC₁.le hMv)
        (by simp [vbarH, yStarH, hvbar0]) hvbarH_deriv
    refine ⟨min (ρ₀ / 2) (δH / C₁), ⟨lt_min (half_pos hρ₀) (div_pos hδH.1 hC₁),
      (min_le_left _ _).trans_lt (half_lt_self hρ₀)⟩, ε₀, hε₀, μ, hμ, C₂ * CH * max 1 C₁,
      by positivity, fun ε hε y hy_cont hy_deriv hy0 t ht ↦ ?_⟩
    let w : ℝ → H := fun s ↦ e (y s)
    have hw_deriv : ∀ s ≥ (0 : ℝ), w s ∈ closedBall yStarH rH →
        HasDerivWithinAt w (ε • vH s (w s)) (Ici 0) s := fun s hs hw_mem ↦ by
      have hy_mem_s : y s ∈ closedBall yStar ρ₀ := by simpa [w] using hback_mem (w s) hw_mem
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, w, vH,
        ContinuousLinearEquiv.symm_apply_apply, map_smul] using
        (e : E →L[ℝ] H).hasFDerivAt.comp_hasDerivWithinAt s (hy_deriv s hs hy_mem_s)
    have hw0_le : ‖w 0 - yStarH‖ ≤ C₁ * ‖y 0 - yStar‖ := by
      rw [show w 0 - yStarH = (e : E →L[ℝ] H) (y 0 - yStar) by simp [w, yStarH]]
      exact ContinuousLinearMap.le_opNorm _ _
    have hw0 : ‖w 0 - yStarH‖ < δH :=
      hw0_le.trans_lt ((mul_lt_mul_of_pos_left (hy0.trans_le (min_le_right _ _)) hC₁).trans_eq
        (mul_div_cancel₀ δH hC₁.ne'))
    obtain ⟨hballH, hdecH⟩ :=
      hmain ε hε w (e.continuous.comp_continuousOn hy_cont) hw_deriv hw0 t ht
    have hback : ‖y t - yStar‖ ≤ C₂ * ‖w t - yStarH‖ := by
      rw [show y t - yStar = (e.symm : H →L[ℝ] E) (w t - yStarH) by simp [w, yStarH]]
      exact ContinuousLinearMap.le_opNorm _ _
    refine ⟨by
      rw [mem_ball, dist_eq_norm] at hballH ⊢
      exact hback.trans_lt ((mul_lt_mul_of_pos_left hballH hC₂).trans_eq
        (mul_div_cancel₀ ρ₀ hC₂.ne')), ?_⟩
    have h1 : ε ≤ max 1 C₁ * ε := le_mul_of_one_le_left hε.1.le (le_max_left _ _)
    have h2 : C₁ * ‖y 0 - yStar‖ * Real.exp (-ε * μ * t) ≤
        max 1 C₁ * (‖y 0 - yStar‖ * Real.exp (-ε * μ * t)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    calc ‖y t - yStar‖ ≤ C₂ * (CH * (ε + (C₁ * ‖y 0 - yStar‖) * Real.exp (-ε * μ * t))) :=
          hback.trans (mul_le_mul_of_nonneg_left (hdecH.trans (by gcongr)) hC₂.le)
      _ ≤ C₂ * (CH * (max 1 C₁ * ε + max 1 C₁ * (‖y 0 - yStar‖ * Real.exp (-ε * μ * t)))) := by
          gcongr
      _ = (C₂ * CH * max 1 C₁) * (ε + ‖y 0 - yStar‖ * Real.exp (-ε * μ * t)) := by ring

/-- **Eckhaus–Sanchez-Palencia averaging for finite trigonometric sums**: near a Hurwitz-stable
equilibrium `yStar` of `vbar`, any perturbation `v t y = vbar y + ∑ i, (cos (ν i * t) • a i y +
sin (ν i * t) • b i y)` with nonzero frequencies `ν i ≠ 0` and bounded coefficients and spatial
Fréchet derivatives on `closedBall yStar ρ₀` enjoys infinite-time trapping in `ball yStar ρ₀` and
`O(ε + ‖y 0 - yStar‖ * exp (-ε * μ * t))` convergence. -/
theorem exists_exp_attracting_averaging_trigSum_of_isHurwitzStable
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {yStar : E} {vbar : E → E} {A : E →L[ℝ] E} {a b : ι → E → E} {da db : ι → E → (E →L[ℝ] E)}
    {ν : ι → ℝ} {ρ₀ L_vbar : ℝ}
    (hρ₀ : 0 < ρ₀) (hLvbar : 0 ≤ L_vbar) (hν : ∀ i, ν i ≠ 0)
    (hvbar0 : vbar yStar = 0) (hvbar_deriv : HasFDerivAt vbar A yStar) (hA : A.IsHurwitzStable)
    (hvbar_lip : ∀ x ∈ closedBall yStar ρ₀, ∀ z ∈ closedBall yStar ρ₀,
      ‖vbar x - vbar z‖ ≤ L_vbar * ‖x - z‖)
    (ha_bdd : ∀ i, ∃ C : ℝ, ∀ y ∈ closedBall yStar ρ₀, ‖a i y‖ ≤ C)
    (hb_bdd : ∀ i, ∃ C : ℝ, ∀ y ∈ closedBall yStar ρ₀, ‖b i y‖ ≤ C)
    (hda_bdd : ∀ i, ∃ C : ℝ, ∀ y ∈ closedBall yStar ρ₀, ‖da i y‖ ≤ C)
    (hdb_bdd : ∀ i, ∃ C : ℝ, ∀ y ∈ closedBall yStar ρ₀, ‖db i y‖ ≤ C)
    (ha_deriv : ∀ i, ∀ y ∈ closedBall yStar ρ₀, HasFDerivAt (a i) (da i y) y)
    (hb_deriv : ∀ i, ∀ y ∈ closedBall yStar ρ₀, HasFDerivAt (b i) (db i y) y) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) ρ₀, ∃ ε₀ > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ y : ℝ → E, ContinuousOn y (Ici 0) →
        (∀ t ≥ (0 : ℝ), y t ∈ closedBall yStar ρ₀ →
          HasDerivWithinAt y
            (ε • (vbar (y t) + ∑ i : ι, (Real.cos (ν i * t) • a i (y t) +
              Real.sin (ν i * t) • b i (y t)))) (Ici 0) t) →
        ‖y 0 - yStar‖ < δ₀ →
        ∀ t ≥ (0 : ℝ), y t ∈ ball yStar ρ₀ ∧
          ‖y t - yStar‖ ≤ C * (ε + ‖y 0 - yStar‖ * Real.exp (-ε * μ * t)) := by
  choose Ma ha' using ha_bdd; choose Mb hb' using hb_bdd
  choose Mda hda' using hda_bdd; choose Mdb hdb' using hdb_bdd
  let v : ℝ → E → E := fun t y ↦
    vbar y + ∑ i : ι, (Real.cos (ν i * t) • a i y + Real.sin (ν i * t) • b i y)
  refine exists_exp_attracting_averaging_of_isHurwitzStable (v := v) (U := trigAntideriv a b ν)
    (DU := trigAntiderivFDeriv da db ν)
    (M₀ := max 0 (∑ i : ι, (max 0 (Ma i) + max 0 (Mb i)) / |ν i|))
    (M₁ := max 0 (∑ i : ι, (max 0 (Mda i) + max 0 (Mdb i)) / |ν i|))
    (M_v := L_vbar * ρ₀ + ∑ i : ι, (max 0 (Ma i) + max 0 (Mb i)))
    hρ₀ (le_max_left _ _) (le_max_left _ _)
    (add_nonneg (mul_nonneg hLvbar hρ₀.le)
      (Finset.sum_nonneg fun i _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _)))
    hLvbar hvbar0 hvbar_deriv hA hvbar_lip
    (fun t _ y hy ↦ (norm_trigAntideriv_le (fun i z hz ↦ (ha' i z hz).trans (le_max_right _ _))
      (fun i z hz ↦ (hb' i z hz).trans (le_max_right _ _)) t hy).trans (le_max_right _ _))
    (fun t _ y hy ↦ (norm_add_le _ _).trans (add_le_add
      (calc ‖vbar y‖ = ‖vbar y - vbar yStar‖ := by rw [hvbar0, sub_zero]
        _ ≤ L_vbar * ‖y - yStar‖ := hvbar_lip y hy yStar (mem_closedBall_self hρ₀.le)
        _ ≤ L_vbar * ρ₀ := mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hy) hLvbar)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_add_le _ _).trans (add_le_add
        (by rw [norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul (Real.abs_cos_le_one _) ((ha' i y hy).trans (le_max_right _ _))
              (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        (by rw [norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul (Real.abs_sin_le_one _) ((hb' i y hy).trans (le_max_right _ _))
              (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))))))
    (fun t _ y hy ↦ (norm_trigAntiderivFDeriv_le (fun i z hz ↦ (hda' i z hz).trans
      (le_max_right _ _)) (fun i z hz ↦ (hdb' i z hz).trans (le_max_right _ _)) t hy).trans
        (le_max_right _ _))
    (fun t _ y hy ↦ (hasFDerivAt_uncurry_trigAntideriv hν
      (fun i ↦ ha_deriv i y hy) (fun i ↦ hb_deriv i y hy)).congr_fderiv
      (by congr 2; dsimp [v]; abel))

end Eckhaus

/-! ### 4. Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive averaging witness on `ℝ`**: `v t y := -y + cos t` has average `vbar y := -y` with
KBM convergence, `O(ε)` KBM order bound `2 * ε`, and infinite-time exponential-plus-`O(ε)`
attraction into `ball 0 1` near the Hurwitz equilibrium `yStar = 0`. -/
theorem averaging_linear_cos_real_witness (K : Set ℝ) :
    IsKBMVectorFieldOn (fun t y : ℝ ↦ -y + Real.cos t) (fun y : ℝ ↦ -y) K ∧
      (∀ ε > (0 : ℝ), HasKBMOrderBound (fun t y : ℝ ↦ -y + Real.cos t) (fun y : ℝ ↦ -y) K ε
        (2 * ε)) ∧
      (∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ ε₀ > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ y : ℝ → ℝ, ContinuousOn y (Ici 0) →
          (∀ t ≥ (0 : ℝ), y t ∈ closedBall (0 : ℝ) 1 →
            HasDerivWithinAt y (ε • (-y t + Real.cos t)) (Ici 0) t) →
          ‖y 0 - 0‖ < δ₀ →
          ∀ t ≥ (0 : ℝ), y t ∈ ball (0 : ℝ) 1 ∧
            ‖y t - 0‖ ≤ C * (ε + ‖y 0 - 0‖ * Real.exp (-ε * μ * t))) := by
  let a : Unit → ℝ → ℝ := fun _ _ ↦ 1; let b : Unit → ℝ → ℝ := fun _ _ ↦ 0
  let da : Unit → ℝ → (ℝ →L[ℝ] ℝ) := fun _ _ ↦ 0; let db : Unit → ℝ → (ℝ →L[ℝ] ℝ) := fun _ _ ↦ 0
  let ν : Unit → ℝ := fun _ ↦ 1
  have hkbm : IsKBMVectorFieldOn (fun t y : ℝ ↦ -y + Real.cos t) (fun y : ℝ ↦ -y) K := by
    rw [show (fun t y : ℝ ↦ -y + Real.cos t) = fun t y : ℝ ↦ (-y) + ∑ i : Unit,
        (Real.cos (ν i * t) • a i y + Real.sin (ν i * t) • b i y) by funext t y; simp [a, b, ν]]
    exact isKBMVectorFieldOn_trigSum (fun y ↦ -y) a b (fun _ ↦ one_ne_zero)
      (fun _ ↦ ⟨1, fun _ _ ↦ by norm_num [a]⟩) (fun _ ↦ ⟨0, fun _ _ ↦ by norm_num [b]⟩)
  have hord : ∀ ε > (0 : ℝ), HasKBMOrderBound (fun t y : ℝ ↦ -y + Real.cos t) (fun y : ℝ ↦ -y)
      K ε (2 * ε) := fun ε hε T _ y _ ↦ by
    have hint : ∫ s in (0 : ℝ)..T, (-y + Real.cos s - -y) = Real.sin T := by
      rw [show (fun s : ℝ ↦ -y + Real.cos s - -y) = Real.cos by funext s; ring,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ Real.hasDerivAt_sin s)
          (Real.continuous_cos.intervalIntegrable 0 T), Real.sin_zero, sub_zero]
    rw [hint, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left (Real.abs_sin_le_one T) hε.le, hε]
  have hvbar_d : HasFDerivAt (fun y : ℝ ↦ -y) (-(ContinuousLinearMap.id ℝ ℝ)) 0 := by
    have hlin : ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) = -(ContinuousLinearMap.id ℝ ℝ) := by
      ext; simp
    simpa [hlin] using (hasDerivAt_id (0 : ℝ)).fun_neg.hasFDerivAt
  have heck := exists_exp_attracting_averaging_trigSum_of_isHurwitzStable (ι := Unit) (E := ℝ)
    (yStar := 0) (vbar := fun y ↦ -y) (A := -(ContinuousLinearMap.id ℝ ℝ)) (a := a) (b := b)
    (da := da) (db := db) (ν := ν) (ρ₀ := 1) (L_vbar := 1) one_pos zero_le_one
    (fun _ ↦ one_ne_zero) neg_zero hvbar_d ContinuousLinearMap.isHurwitzStable_neg_id
    (fun x _ z _ ↦ by rw [sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev, one_mul])
    (fun _ ↦ ⟨1, fun _ _ ↦ by norm_num [a]⟩) (fun _ ↦ ⟨0, fun _ _ ↦ by norm_num [b]⟩)
    (fun _ ↦ ⟨0, fun _ _ ↦ by norm_num [da]⟩) (fun _ ↦ ⟨0, fun _ _ ↦ by norm_num [db]⟩)
    (fun _ y _ ↦ hasFDerivAt_const (1 : ℝ) y) (fun _ y _ ↦ hasFDerivAt_const (0 : ℝ) y)
  exact ⟨hkbm, hord, by simpa only [a, b, ν, Fintype.univ_punit, Finset.sum_singleton, one_mul,
    smul_eq_mul, mul_one, mul_zero, add_zero] using heck⟩

private lemma integral_sin_log_add_one {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, Real.sin (Real.log (s + 1)) =
      ((T + 1) / 2) * (Real.sin (Real.log (T + 1)) - Real.cos (Real.log (T + 1))) + 1 / 2 := by
  let F : ℝ → ℝ :=
    fun s ↦ ((s + 1) / 2) * (Real.sin (Real.log (s + 1)) - Real.cos (Real.log (s + 1)))
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt F (Real.sin (Real.log (s + 1))) s := fun s hs ↦ by
    rw [uIcc_of_le hT] at hs; have hs1 : 0 < s + 1 := by linarith [hs.1]
    have hlog : HasDerivAt (fun r ↦ Real.log (r + 1)) (s + 1)⁻¹ s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log hs1.ne').comp s ((hasDerivAt_id s).add_const (1 : ℝ))
    have hlin : HasDerivAt (fun r ↦ (r + 1) / 2) (1 / 2) s := by
      simpa using ((hasDerivAt_id s).add_const 1).div_const 2
    refine (hlin.mul (((Real.hasDerivAt_sin _).comp s hlog).sub
      ((Real.hasDerivAt_cos _).comp s hlog))).congr_deriv ?_
    simp only [Function.comp_def, Pi.sub_apply]; field_simp [hs1.ne']; ring
  have hcont : ContinuousOn (fun s ↦ Real.sin (Real.log (s + 1))) (uIcc 0 T) := by
    rw [uIcc_of_le hT]; exact Real.continuous_sin.comp_continuousOn
      (ContinuousOn.log (by fun_prop) fun s hs ↦ by linarith [hs.1])
  simpa [F, sub_eq_add_neg] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- **Sharpness counterexample (`sin (log (t + 1))`)**: in any real Banach space `E` with a unit
vector `e₀` and any nonempty subset `K`, the vector field `v t y := sin (log (t + 1)) • e₀` is
`0`-Lipschitz in `y` uniformly in `t ≥ 0` and bounded by `1`, yet fails `ODE.IsKBMVectorFieldOn`
for every averaged field `vbar : E → E`. -/
theorem not_isKBMVectorFieldOn_sin_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {e₀ : E} (he₀ : ‖e₀‖ = 1) {K : Set E} (hK : K.Nonempty) :
    (∀ t : ℝ, LipschitzWith 0 (fun _ : E ↦ Real.sin (Real.log (t + 1)) • e₀)) ∧
      (∀ t : ℝ, ‖Real.sin (Real.log (t + 1)) • e₀‖ ≤ 1) ∧
      ∀ vbar : E → E,
        ¬ IsKBMVectorFieldOn (fun (t : ℝ) (_ : E) ↦ Real.sin (Real.log (t + 1)) • e₀) vbar K := by
  refine ⟨fun t x z ↦ by simp, fun t ↦ by
    rw [norm_smul, Real.norm_eq_abs, he₀, mul_one]; exact Real.abs_sin_le_one _,
    fun vbar hkbm ↦ ?_⟩
  obtain ⟨y, hy⟩ := hK; obtain ⟨T₀, _, hbound⟩ := hkbm (1 / 4) (by norm_num)
  let M : ℝ := max T₀ 1; let n : ℕ := Nat.ceil (Real.log (M + 1) / (2 * Real.pi)) + 1
  have hn_gt : Real.log (M + 1) < 2 * (n : ℝ) * Real.pi := by
    have hlt : Real.log (M + 1) / (2 * Real.pi) < (n : ℝ) := by
      have := Nat.le_ceil (Real.log (M + 1) / (2 * Real.pi)); dsimp [n]; push_cast; linarith
    linarith [(div_lt_iff₀ Real.two_pi_pos).mp hlt]
  let θ₁ : ℝ := 2 * (n : ℝ) * Real.pi + Real.pi / 2
  let θ₂ : ℝ := 2 * (n : ℝ) * Real.pi + 3 * Real.pi / 2
  let T₁ : ℝ := Real.exp θ₁ - 1; let T₂ : ℝ := Real.exp θ₂ - 1
  have hT_gt (θ : ℝ) (hθ : Real.log (M + 1) < θ) : M < Real.exp θ - 1 := by
    have h2 := Real.exp_lt_exp.mpr hθ; rw [Real.exp_log (by dsimp [M]; positivity)] at h2; linarith
  have hT₁_gt : M < T₁ := hT_gt θ₁ (by dsimp [θ₁]; linarith [Real.pi_pos])
  have hT₂_gt : M < T₂ := hT_gt θ₂ (by dsimp [θ₂]; linarith [Real.pi_pos])
  have hT₁_pos : 1 < T₁ := (le_max_right T₀ 1).trans_lt hT₁_gt
  have hT₂_pos : 1 < T₂ := (le_max_right T₀ 1).trans_lt hT₂_gt
  have havg : ∀ {T : ℝ}, 0 < T →
      (1 / T) • ∫ s in (0 : ℝ)..T, (Real.sin (Real.log (s + 1)) • e₀ - vbar y) =
        ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sin (Real.log (s + 1))) • e₀ - vbar y := fun {T} hT ↦ by
    have hcont : ContinuousOn (fun s ↦ Real.sin (Real.log (s + 1)) • e₀) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]; exact (Real.continuous_sin.comp_continuousOn
        (ContinuousOn.log (by fun_prop) fun s hs ↦ by linarith [hs.1])).smul continuousOn_const
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_const, sub_zero, smul_sub,
      smul_smul, smul_smul, one_div, inv_mul_cancel₀ hT.ne', one_smul]
  have hI₁ : ∫ s in (0 : ℝ)..T₁, Real.sin (Real.log (s + 1)) = T₁ / 2 + 1 := by
    rw [integral_sin_log_add_one (zero_lt_one.trans hT₁_pos).le,
      show Real.log (T₁ + 1) = θ₁ by dsimp [T₁]; rw [sub_add_cancel, Real.log_exp],
      show θ₁ = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by dsimp [θ₁]; ring,
      Real.sin_periodic.nat_mul, Real.cos_periodic.nat_mul, Real.sin_pi_div_two,
      Real.cos_pi_div_two]; ring
  have hI₂ : ∫ s in (0 : ℝ)..T₂, Real.sin (Real.log (s + 1)) = -(T₂ / 2) := by
    rw [integral_sin_log_add_one (zero_lt_one.trans hT₂_pos).le,
      show Real.log (T₂ + 1) = θ₂ by dsimp [T₂]; rw [sub_add_cancel, Real.log_exp],
      show θ₂ = (Real.pi / 2 + Real.pi) + (n : ℝ) * (2 * Real.pi) by dsimp [θ₂]; ring,
      Real.sin_periodic.nat_mul, Real.cos_periodic.nat_mul, Real.sin_add_pi, Real.cos_add_pi,
      Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hdiff : ((1 / T₁) • ∫ s in (0 : ℝ)..T₁, (Real.sin (Real.log (s + 1)) • e₀ - vbar y)) -
      ((1 / T₂) • ∫ s in (0 : ℝ)..T₂, (Real.sin (Real.log (s + 1)) • e₀ - vbar y)) =
      (1 + 1 / T₁) • e₀ := by
    rw [havg (by linarith), havg (by linarith), hI₁, hI₂,
      show (1 / T₁) * (T₁ / 2 + 1) = 1 / 2 + 1 / T₁ by field_simp [hT₁_pos.ne'],
      show (1 / T₂) * (-(T₂ / 2)) = -(1 / 2) by field_simp [hT₂_pos.ne'],
      sub_sub_sub_cancel_right, ← sub_smul]; congr 1; ring
  have hT_bd {T : ℝ} (hTM : M < T) :
      ‖(1 / T) • ∫ s in (0 : ℝ)..T, (Real.sin (Real.log (s + 1)) • e₀ - vbar y)‖ ≤ 1 / 4 := by
    have hT1 : 1 < T := (le_max_right T₀ 1).trans_lt hTM
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one (zero_lt_one.trans hT1).le)]
    exact hbound T ((le_max_left _ _).trans hTM.le) y hy
  have hnorm_le : ‖(1 + 1 / T₁) • e₀‖ ≤ 1 / 2 := by
    rw [← hdiff]; exact (norm_sub_le _ _).trans (by linarith [hT_bd hT₁_gt, hT_bd hT₂_gt])
  rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one] at hnorm_le
  linarith [show (0 : ℝ) < 1 / T₁ by positivity]

/-- **Sharpness counterexample on the unit circle in `EuclideanSpace ℝ (Fin 2)`**:
`v t y := sin (log (t + 1)) • e₀` is `0`-Lipschitz in `y` uniformly in `t ≥ 0` on the compact
circle `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, yet fails `ODE.IsKBMVectorFieldOn` for
every `vbar`. -/
theorem not_isKBMVectorFieldOn_sin_log_sphere_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    (∀ t : ℝ, LipschitzWith 0 (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (Real.log (t + 1)) • e₀)) ∧
    ∀ vbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ¬ IsKBMVectorFieldOn (fun t _ ↦ Real.sin (Real.log (t + 1)) • e₀) vbar
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  dsimp only; set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0
  obtain ⟨hlip, _, hnot⟩ := not_isKBMVectorFieldOn_sin_log he₀
    ⟨e₀, by rw [Metric.mem_sphere, dist_zero_right, he₀]⟩
  exact ⟨hlip, hnot⟩

end Witnesses

end ODE
