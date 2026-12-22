/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DuhemHysteresis.Operator

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Input-Parameterized Monotone Branches for Scalar Duhem Hysteresis

By rate-independence, the temporal parameterization of any monotone input segment can be
eliminated in favor of canonical input-parameterized ascending and descending branches:

1. **Forward ascending and descending branches (`duhemUpBranch`, `duhemDownBranch`)**:
   $\mathcal{Y}_1(\upsilon; \upsilon_0, \gamma_0) =
   \Phi(\upsilon_0 + \mathrm{id}, \gamma_0)(\upsilon - \upsilon_0)$ for $\upsilon \ge \upsilon_0$,
   and $\mathcal{Y}_2(\upsilon; \upsilon_0, \zeta_0) =
   \Phi(\upsilon_0 - \mathrm{id}, \zeta_0)(\upsilon_0 - \upsilon)$ for $\upsilon \le \upsilon_0$.
2. **Differential and integral characterizations**: everywhere differentiability of
   $\mathcal{Y}_1(\cdot; \upsilon_0, \gamma_0)$ on $(\upsilon_0, \infty)$ solving
   $\gamma'(\upsilon) = f_1(\upsilon, \gamma(\upsilon))$, symmetric terminal-value ODE for
   $\mathcal{Y}_2(\cdot; \upsilon_0, \zeta_0)$ on $(-\infty, \upsilon_0)$, semigroup composition,
   and uniqueness.
3. **Monotone input reduction (`duhemOp_eq_duhemUpBranch`, `duhemOp_eq_duhemDownBranch`)**:
   exact algebraic reduction $\Phi(u, \gamma_0)(t) = \mathcal{Y}_1(u(t); u(0), \gamma_0)$ for
   nondecreasing inputs and $\Phi(u, \zeta_0)(t) = \mathcal{Y}_2(u(t); u(0), \zeta_0)$ for
   nonincreasing inputs.
4. **Order preservation and non-intersection**: weak order preservation and strict order
   reflection on compact input ranges $[\upsilon_{\min}, \upsilon_{\max}]$.
5. **Global two-sided branches (`globalUpBranch`, `globalDownBranch`)**: global $C^1(\mathbb{R})$
   extensions across all $\upsilon \in \mathbb{R}$ when $(f_1, f_2)$ satisfies two-sided
   one-sided Lipschitz conditions.

## Main declarations

* `DuhemHysteresis.duhemUpBranch`, `DuhemHysteresis.duhemDownBranch`: forward ascending and
  descending input-parameterized branches.
* `DuhemHysteresis.hasDerivAt_duhemUpBranch`, `DuhemHysteresis.hasDerivAt_duhemDownBranch`,
  `DuhemHysteresis.duhemUpBranch_eq_add_integral`,
  `DuhemHysteresis.duhemDownBranch_eq_sub_integral`: branch ODEs and integral equations.
* `DuhemHysteresis.duhemOp_eq_duhemUpBranch`, `DuhemHysteresis.duhemOp_eq_duhemDownBranch`:
  reduction of `duhemOp` on monotone and antitone inputs.
* `DuhemHysteresis.duhemUpBranch_mono_initial`, `DuhemHysteresis.duhemDownBranch_mono_initial`,
  `DuhemHysteresis.duhemUpBranch_lt_of_end_lt`, `DuhemHysteresis.duhemDownBranch_lt_of_end_lt`:
  order preservation and non-intersection.
* `DuhemHysteresis.IsDuhemBackwardLipschitz`, `DuhemHysteresis.globalUpBranch`,
  `DuhemHysteresis.globalDownBranch`: global two-sided branch extensions on $\mathbb{R}$.

## References

* M. A. Vasquez-Beltran, B. Jayawardhana, R. Peletier, *Modeling and analysis of Duhem
  hysteresis operators with butterfly loops*, arXiv:2107.10101 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace DuhemHysteresis

section ForwardBranches

/-- Ascending input-parameterized branch `duhemUpBranch f₁ f₂ v₀ γ₀ v`, defined for `v ≥ v₀` as
the Duhem response at time `v - v₀` to the unit-speed increasing ramp `t ↦ v₀ + t` starting
from initial state `γ₀`. -/
@[expose] noncomputable def duhemUpBranch (f₁ f₂ : ℝ → ℝ → ℝ) (v₀ γ₀ v : ℝ) : ℝ :=
  duhemOp f₁ f₂ (fun t ↦ v₀ + t) γ₀ (v - v₀)

/-- Definitional unfolding of `DuhemHysteresis.duhemUpBranch`. -/
theorem duhemUpBranch_def (f₁ f₂ : ℝ → ℝ → ℝ) (v₀ γ₀ v : ℝ) :
    duhemUpBranch f₁ f₂ v₀ γ₀ v = duhemOp f₁ f₂ (fun t ↦ v₀ + t) γ₀ (v - v₀) := rfl

@[simp, grind =]
theorem duhemUpBranch_self (f₁ f₂ : ℝ → ℝ → ℝ) (v₀ γ₀ : ℝ) :
    duhemUpBranch f₁ f₂ v₀ γ₀ v₀ = γ₀ := by
  simp only [duhemUpBranch, sub_self, duhemOp_zero]

/-- Descending input-parameterized branch `duhemDownBranch f₁ f₂ v₀ ζ₀ v`, defined for `v ≤ v₀`
as the Duhem response at time `v₀ - v` to the unit-speed decreasing ramp `t ↦ v₀ - t` starting
from initial state `ζ₀`. -/
@[expose] noncomputable def duhemDownBranch (f₁ f₂ : ℝ → ℝ → ℝ) (v₀ ζ₀ v : ℝ) : ℝ :=
  duhemOp f₁ f₂ (fun t ↦ v₀ - t) ζ₀ (v₀ - v)

/-- Definitional unfolding of `DuhemHysteresis.duhemDownBranch`. -/
theorem duhemDownBranch_def (f₁ f₂ : ℝ → ℝ → ℝ) (v₀ ζ₀ v : ℝ) :
    duhemDownBranch f₁ f₂ v₀ ζ₀ v = duhemOp f₁ f₂ (fun t ↦ v₀ - t) ζ₀ (v₀ - v) := rfl

@[simp, grind =]
theorem duhemDownBranch_self (f₁ f₂ : ℝ → ℝ → ℝ) (v₀ ζ₀ : ℝ) :
    duhemDownBranch f₁ f₂ v₀ ζ₀ v₀ = ζ₀ := by
  simp only [duhemDownBranch, sub_self, duhemOp_zero]

private lemma locallyACOnNonneg_const_add (v₀ : ℝ) : LocallyACOnNonneg (fun t : ℝ ↦ v₀ + t) :=
  fun _ _ _ _ ↦ (LipschitzWith.const v₀).lipschitzOnWith.absolutelyContinuousOnInterval.add
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval

private lemma locallyACOnNonneg_const_sub (v₀ : ℝ) : LocallyACOnNonneg (fun t : ℝ ↦ v₀ - t) :=
  fun _ _ _ _ ↦ (LipschitzWith.const v₀).lipschitzOnWith.absolutelyContinuousOnInterval.sub
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval

private lemma duhemField_const_add (f₁ f₂ : ℝ → ℝ → ℝ) (v₀ s γ : ℝ) :
    duhemField f₁ f₂ (fun t ↦ v₀ + t) s γ = f₁ (v₀ + s) γ := by
  have hd : deriv (fun t : ℝ ↦ v₀ + t) s = 1 := ((hasDerivAt_id s).const_add v₀).deriv
  rw [duhemField_apply, hd, ite_eq_left zero_le_one, mul_one]

private lemma duhemField_const_sub (f₁ f₂ : ℝ → ℝ → ℝ) (v₀ s ζ : ℝ) :
    duhemField f₁ f₂ (fun t ↦ v₀ - t) s ζ = -f₂ (v₀ - s) ζ := by
  have hd : deriv (fun t : ℝ ↦ v₀ - t) s = -1 := ((hasDerivAt_id s).const_sub v₀).deriv
  rw [duhemField_apply, hd, ite_eq_right (by norm_num : ¬ (0 : ℝ) ≤ -1)]
  ring

private lemma rampUp_eq_add_integral {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (v₀ γ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    duhemOp f₁ f₂ (fun s ↦ v₀ + s) γ₀ t =
      γ₀ + ∫ s in 0..t, f₁ (v₀ + s) (duhemOp f₁ f₂ (fun r ↦ v₀ + r) γ₀ s) := by
  set y := duhemOp f₁ f₂ (fun s ↦ v₀ + s) γ₀
  have hy := isDuhemSolution_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_const_add v₀) γ₀
  have hcont : ContinuousOn y (Icc 0 t) :=
    hy.locallyACOnNonneg.continuousOn_Ici.mono fun s hs ↦ hs.1
  have hint : IntegrableOn (fun s ↦ f₁ (v₀ + s) (y s)) (Icc 0 t) :=
    (hf₁.comp_continuousOn ((continuousOn_const.add continuousOn_id).prodMk hcont)).integrableOn_Icc
  have hderiv : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt y (f₁ (v₀ + s) (y s)) s := by
    have hsub : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
    have h := ae_restrict_of_ae_restrict_of_subset hsub hy.ae_hasDerivAt
    simpa only [duhemField_const_add] using h
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht hint).mp ⟨hy.locallyACOnNonneg 0 t le_rfl ht, hderiv⟩ t (right_mem_Icc.mpr ht)
  simpa only [hy.initial] using heq

private lemma rampDown_eq_add_integral {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (v₀ ζ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    duhemOp f₁ f₂ (fun s ↦ v₀ - s) ζ₀ t =
      ζ₀ - ∫ s in 0..t, f₂ (v₀ - s) (duhemOp f₁ f₂ (fun r ↦ v₀ - r) ζ₀ s) := by
  set z := duhemOp f₁ f₂ (fun s ↦ v₀ - s) ζ₀
  have hz := isDuhemSolution_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_const_sub v₀) ζ₀
  have hcont : ContinuousOn z (Icc 0 t) :=
    hz.locallyACOnNonneg.continuousOn_Ici.mono fun s hs ↦ hs.1
  have hint : IntegrableOn (fun s ↦ -f₂ (v₀ - s) (z s)) (Icc 0 t) :=
    ContinuousOn.integrableOn_Icc
      ((hf₂.comp_continuousOn ((continuousOn_const.sub continuousOn_id).prodMk hcont)).neg)
  have hderiv : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt z (-f₂ (v₀ - s) (z s)) s := by
    have hsub : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
    have h := ae_restrict_of_ae_restrict_of_subset hsub hz.ae_hasDerivAt
    simpa only [duhemField_const_sub] using h
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht hint).mp ⟨hz.locallyACOnNonneg 0 t le_rfl ht, hderiv⟩ t (right_mem_Icc.mpr ht)
  rw [hz.initial, intervalIntegral.integral_neg, ← sub_eq_add_neg] at heq
  exact heq

/-- Integral equation for `duhemUpBranch` on `[v₀, v]` (`v₀ ≤ v`). -/
theorem duhemUpBranch_eq_add_integral {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (v₀ γ₀ : ℝ) {v : ℝ} (hv : v₀ ≤ v) :
    duhemUpBranch f₁ f₂ v₀ γ₀ v =
      γ₀ + ∫ s in v₀..v, f₁ s (duhemUpBranch f₁ f₂ v₀ γ₀ s) := by
  rw [duhemUpBranch_def, rampUp_eq_add_integral hf₁ hf₂ hLip hμ₁ hμ₂ v₀ γ₀ (sub_nonneg.mpr hv)]
  congr 1
  simp only [duhemUpBranch_def]
  simpa only [add_zero, add_sub_cancel, add_sub_cancel_left] using
    intervalIntegral.integral_comp_add_left (a := 0) (b := v - v₀)
      (fun s ↦ f₁ s (duhemOp f₁ f₂ (fun r ↦ v₀ + r) γ₀ (s - v₀))) v₀

/-- Integral equation for `duhemDownBranch` on `[v, v₀]` (`v ≤ v₀`). -/
theorem duhemDownBranch_eq_sub_integral {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (v₀ ζ₀ : ℝ) {v : ℝ} (hv : v ≤ v₀) :
    duhemDownBranch f₁ f₂ v₀ ζ₀ v =
      ζ₀ - ∫ s in v..v₀, f₂ s (duhemDownBranch f₁ f₂ v₀ ζ₀ s) := by
  rw [duhemDownBranch_def, rampDown_eq_add_integral hf₁ hf₂ hLip hμ₁ hμ₂ v₀ ζ₀ (sub_nonneg.mpr hv)]
  congr 1
  simp only [duhemDownBranch_def]
  simpa only [sub_zero, sub_sub_cancel] using
    intervalIntegral.integral_comp_sub_left (a := 0) (b := v₀ - v)
      (fun s ↦ f₂ s (duhemOp f₁ f₂ (fun r ↦ v₀ - r) ζ₀ (v₀ - s))) v₀

/-- Continuity of `v ↦ duhemUpBranch f₁ f₂ v₀ γ₀ v` on `[v₀, ∞)`. -/
theorem continuousOn_Ici_duhemUpBranch {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (v₀ γ₀ : ℝ) :
    ContinuousOn (duhemUpBranch f₁ f₂ v₀ γ₀) (Ici v₀) := by
  have hy := continuousOn_Ici_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_const_add v₀) γ₀
  exact hy.comp (continuous_id.sub continuous_const).continuousOn fun v hv ↦ sub_nonneg.mpr hv

/-- Continuity of `v ↦ duhemDownBranch f₁ f₂ v₀ ζ₀ v` on `(-∞, v₀]`. -/
theorem continuousOn_Iic_duhemDownBranch {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (v₀ ζ₀ : ℝ) :
    ContinuousOn (duhemDownBranch f₁ f₂ v₀ ζ₀) (Iic v₀) := by
  have hz := continuousOn_Ici_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_const_sub v₀) ζ₀
  exact hz.comp (continuous_const.sub continuous_id).continuousOn fun v hv ↦ sub_nonneg.mpr hv

/-- Classical differentiability of `duhemUpBranch f₁ f₂ v₀ γ₀` on `(v₀, ∞)`:
for every `v > v₀`, `(duhemUpBranch f₁ f₂ v₀ γ₀)'(v) = f₁ v (duhemUpBranch f₁ f₂ v₀ γ₀ v)`. -/
theorem hasDerivAt_duhemUpBranch {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (v₀ γ₀ : ℝ) {v : ℝ} (hv : v₀ < v) :
    HasDerivAt (duhemUpBranch f₁ f₂ v₀ γ₀) (f₁ v (duhemUpBranch f₁ f₂ v₀ γ₀ v)) v := by
  set y := duhemOp f₁ f₂ (fun s ↦ v₀ + s) γ₀
  have hy_cont : ContinuousOn y (Ici 0) :=
    continuousOn_Ici_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_const_add v₀) γ₀
  let g : ℝ → ℝ := fun s ↦ f₁ (v₀ + s) (y s)
  have hg_cont : ContinuousOn g (Ici 0) :=
    hf₁.comp_continuousOn ((continuousOn_const.add continuousOn_id).prodMk hy_cont)
  have hderiv_I : HasDerivAt (fun t ↦ γ₀ + ∫ s in 0..t, g s) (g (v - v₀)) (v - v₀) := by
    have his : IntervalIntegrable g volume 0 (v - v₀) :=
      (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (sub_pos.mpr hv).le
    have hmeas : StronglyMeasurableAtFilter g (𝓝 (v - v₀)) volume :=
      ⟨Ici 0, Ici_mem_nhds (sub_pos.mpr hv),
        hg_cont.aestronglyMeasurable measurableSet_Ici⟩
    exact (intervalIntegral.integral_hasDerivAt_right his hmeas
      (hg_cont.continuousAt (Ici_mem_nhds (sub_pos.mpr hv)))).const_add γ₀
  have hcomp : HasDerivAt ((fun t ↦ γ₀ + ∫ s in 0..t, g s) ∘ fun w ↦ w - v₀)
      (g (v - v₀) * 1) v :=
    hderiv_I.comp v ((hasDerivAt_id v).sub_const v₀)
  have hev : ((fun t ↦ γ₀ + ∫ s in 0..t, g s) ∘ fun w ↦ w - v₀) =ᶠ[𝓝 v]
      duhemUpBranch f₁ f₂ v₀ γ₀ :=
    eventuallyEq_of_mem (Ici_mem_nhds hv) fun w hw ↦
      (rampUp_eq_add_integral hf₁ hf₂ hLip hμ₁ hμ₂ v₀ γ₀ (sub_nonneg.mpr hw)).symm
  have hval : g (v - v₀) * 1 = f₁ v (duhemUpBranch f₁ f₂ v₀ γ₀ v) := by
    simp only [g, mul_one, add_sub_cancel]; rfl
  rw [← hval]
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- Classical differentiability of `duhemDownBranch f₁ f₂ v₀ ζ₀` on `(-∞, v₀)`:
for every `v < v₀`, `(duhemDownBranch f₁ f₂ v₀ ζ₀)'(v) = f₂ v (duhemDownBranch f₁ f₂ v₀ ζ₀ v)`. -/
theorem hasDerivAt_duhemDownBranch {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (v₀ ζ₀ : ℝ) {v : ℝ} (hv : v < v₀) :
    HasDerivAt (duhemDownBranch f₁ f₂ v₀ ζ₀) (f₂ v (duhemDownBranch f₁ f₂ v₀ ζ₀ v)) v := by
  set z := duhemOp f₁ f₂ (fun s ↦ v₀ - s) ζ₀
  have hz_cont : ContinuousOn z (Ici 0) :=
    continuousOn_Ici_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_const_sub v₀) ζ₀
  let g : ℝ → ℝ := fun s ↦ f₂ (v₀ - s) (z s)
  have hg_cont : ContinuousOn g (Ici 0) :=
    hf₂.comp_continuousOn ((continuousOn_const.sub continuousOn_id).prodMk hz_cont)
  have hderiv_I : HasDerivAt (fun t ↦ ζ₀ - ∫ s in 0..t, g s) (-g (v₀ - v)) (v₀ - v) := by
    have his : IntervalIntegrable g volume 0 (v₀ - v) :=
      (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (sub_pos.mpr hv).le
    have hmeas : StronglyMeasurableAtFilter g (𝓝 (v₀ - v)) volume :=
      ⟨Ici 0, Ici_mem_nhds (sub_pos.mpr hv),
        hg_cont.aestronglyMeasurable measurableSet_Ici⟩
    exact (intervalIntegral.integral_hasDerivAt_right his hmeas
      (hg_cont.continuousAt (Ici_mem_nhds (sub_pos.mpr hv)))).const_sub ζ₀
  have hcomp : HasDerivAt ((fun t ↦ ζ₀ - ∫ s in 0..t, g s) ∘ fun w ↦ v₀ - w)
      ((-g (v₀ - v)) * (-1)) v :=
    hderiv_I.comp v ((hasDerivAt_id v).const_sub v₀)
  have hev : ((fun t ↦ ζ₀ - ∫ s in 0..t, g s) ∘ fun w ↦ v₀ - w) =ᶠ[𝓝 v]
      duhemDownBranch f₁ f₂ v₀ ζ₀ :=
    eventuallyEq_of_mem (Iic_mem_nhds hv) fun w hw ↦
      (rampDown_eq_add_integral hf₁ hf₂ hLip hμ₁ hμ₂ v₀ ζ₀ (sub_nonneg.mpr hw)).symm
  have hval : (-g (v₀ - v)) * (-1) = f₂ v (duhemDownBranch f₁ f₂ v₀ ζ₀ v) := by
    simp only [g, neg_mul_neg, mul_one, sub_sub_cancel]; rfl
  rw [← hval]
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- Semigroup flow composition for `duhemUpBranch`: for `v₀ ≤ v₁ ≤ v₂`,
`duhemUpBranch f₁ f₂ v₀ γ₀ v₂ = duhemUpBranch f₁ f₂ v₁ (duhemUpBranch f₁ f₂ v₀ γ₀ v₁)`. -/
theorem duhemUpBranch_trans {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v₀ v₁ v₂ : ℝ} (h01 : v₀ ≤ v₁) (h12 : v₁ ≤ v₂) (γ₀ : ℝ) :
    duhemUpBranch f₁ f₂ v₀ γ₀ v₂ =
      duhemUpBranch f₁ f₂ v₁ (duhemUpBranch f₁ f₂ v₀ γ₀ v₁) v₂ := by
  have hshift := rightShift_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_const_add v₀)
    γ₀ (sub_nonneg.mpr h01) (sub_nonneg.mpr h12)
  have hramp : rightShift (v₁ - v₀) (fun t ↦ v₀ + t) = fun t ↦ v₁ + t := by
    ext t; simp only [rightShift_apply]; ring
  rw [rightShift_apply, hramp] at hshift
  simp only [duhemUpBranch_def]
  have htime : v₂ - v₀ = (v₂ - v₁) + (v₁ - v₀) := by ring
  rw [htime, hshift]

/-- Semigroup flow composition for `duhemDownBranch`: for `v₂ ≤ v₁ ≤ v₀`,
`duhemDownBranch f₁ f₂ v₀ ζ₀ v₂ = duhemDownBranch f₁ f₂ v₁ (duhemDownBranch f₁ f₂ v₀ ζ₀ v₁) v₂`. -/
theorem duhemDownBranch_trans {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v₂ v₁ v₀ : ℝ} (h21 : v₂ ≤ v₁) (h10 : v₁ ≤ v₀) (ζ₀ : ℝ) :
    duhemDownBranch f₁ f₂ v₀ ζ₀ v₂ =
      duhemDownBranch f₁ f₂ v₁ (duhemDownBranch f₁ f₂ v₀ ζ₀ v₁) v₂ := by
  have hshift := rightShift_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_const_sub v₀)
    ζ₀ (sub_nonneg.mpr h10) (sub_nonneg.mpr h21)
  have hramp : rightShift (v₀ - v₁) (fun t ↦ v₀ - t) = fun t ↦ v₁ - t := by
    ext t; simp only [rightShift_apply]; ring
  rw [rightShift_apply, hramp] at hshift
  simp only [duhemDownBranch_def]
  have htime : v₀ - v₂ = (v₁ - v₂) + (v₀ - v₁) := by ring
  rw [htime, hshift]

/-- Uniqueness for the forward initial-value problem `γ'(v) = f₁(v, γ(v))` on `[v₀, ∞)`:
any continuous function on `[v₀, ∞)` with `γ v₀ = γ₀` that satisfies `γ'(v) = f₁(v, γ(v))`
on `(v₀, ∞)` coincides with `duhemUpBranch f₁ f₂ v₀ γ₀` on `[v₀, ∞)`. -/
theorem eqOn_Ici_duhemUpBranch_of_hasDerivAt {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (_hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v₀ γ₀ : ℝ} {γ : ℝ → ℝ} (hcont : ContinuousOn γ (Ici v₀)) (hinit : γ v₀ = γ₀)
    (hderiv : ∀ v ∈ Ioi v₀, HasDerivAt γ (f₁ v (γ v)) v) :
    EqOn γ (duhemUpBranch f₁ f₂ v₀ γ₀) (Ici v₀) := by
  have hγ_shift : ContinuousOn (fun t ↦ γ (v₀ + t)) (Ici 0) :=
    hcont.comp (continuousOn_const.add continuousOn_id) fun t ht ↦ by
      change v₀ ≤ v₀ + t; linarith [mem_Ici.mp ht]
  let g : ℝ → ℝ := fun t ↦ f₁ (v₀ + t) (γ (v₀ + t))
  have hg_cont : ContinuousOn g (Ici 0) :=
    hf₁.comp_continuousOn ((continuousOn_const.add continuousOn_id).prodMk hγ_shift)
  have hy_sol : IsDuhemSolution f₁ f₂ (fun r ↦ v₀ + r) γ₀ (fun t ↦ γ (v₀ + t)) := by
    have hac : LocallyACOnNonneg (fun t ↦ γ (v₀ + t)) := by
      intro a b ha hab
      have hsub : uIcc a b ⊆ Ici 0 := by
        rw [uIcc_of_le hab]; exact Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)
      have hi : IntervalIntegrable g volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
        exact (hg_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).integrableOn_Icc
      exact (hγ_shift.mono hsub).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        countable_empty (fun t ht ↦ by
          rw [min_eq_left hab, max_eq_right hab] at ht
          have ht_pos : 0 < t := ha.trans_lt ht.1.1
          have h1 := (hderiv (v₀ + t) (by change v₀ < v₀ + t; linarith)).comp t
            ((hasDerivAt_id t).const_add v₀)
          have hfun : (fun r ↦ γ (v₀ + r)) = γ ∘ fun r ↦ v₀ + r := rfl
          rw [hfun]
          simpa only [g, mul_one] using h1) hi
    refine ⟨by simp only [add_zero, hinit], hac, ?_⟩
    rw [ae_restrict_iff' measurableSet_Ici]
    have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht0 ht
    have ht_pos : 0 < t := ht.lt_of_ne' ht0
    rw [duhemField_const_add]
    have h1 := (hderiv (v₀ + t) (by change v₀ < v₀ + t; linarith)).comp t
      ((hasDerivAt_id t).const_add v₀)
    have hfun : (fun r ↦ γ (v₀ + r)) = γ ∘ fun r ↦ v₀ + r := rfl
    rw [hfun, ← mul_one (f₁ (v₀ + t) (γ (v₀ + t)))]
    exact h1
  intro v hv
  have heq := duhemOp_eq_of_isDuhemSolution hLip hμ₁ hμ₂ (locallyACOnNonneg_const_add v₀) hy_sol
    (sub_nonneg.mpr hv)
  have heqv : v₀ + (v - v₀) = v := by ring
  rw [heqv] at heq
  exact heq.symm

/-- **Monotone input reduction**: if `u ∈ LocallyACOnNonneg` is nondecreasing on `[0, τ₁]` with
`0 ≤ τ₁`, then `duhemOp f₁ f₂ u γ₀ t = duhemUpBranch f₁ f₂ (u 0) γ₀ (u t)` for all
`t ∈ [0, τ₁]`. -/
theorem duhemOp_eq_duhemUpBranch {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) {τ₁ : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hu_mono : MonotoneOn u (Icc 0 τ₁)) (γ₀ : ℝ) :
    EqOn (duhemOp f₁ f₂ u γ₀) (fun t ↦ duhemUpBranch f₁ f₂ (u 0) γ₀ (u t)) (Icc 0 τ₁) := by
  let φ : ℝ → ℝ := fun t ↦ rightContinuation τ₁ u t - u 0
  have hconst : LocallyACOnNonneg (fun _ : ℝ ↦ u 0) :=
    fun _ _ _ _ ↦ (LipschitzWith.const (u 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hφ_ac : LocallyACOnNonneg φ := (locallyACOnNonneg_rightContinuation hτ₁ hu).sub hconst
  have hφ0 : φ 0 = 0 := by simp only [φ, rightContinuation_of_le u hτ₁, sub_self]
  have hφ_mono : MonotoneOn φ (Ici 0) :=
    fun s hs t ht hst ↦ sub_le_sub_right (monotoneOn_Ici_rightContinuation hτ₁ hu_mono hs ht hst) _
  have hcomp : (fun s ↦ u 0 + s) ∘ φ = rightContinuation τ₁ u := by
    ext t; simp only [Function.comp_apply, φ]; ring
  intro t ht
  have heq1 := duhemOp_eqOn_Icc_of_eqOn hf₁ hf₂ hLip hμ₁ hμ₂ hu
    (locallyACOnNonneg_rightContinuation hτ₁ hu) hτ₁
    (fun s hs ↦ (rightContinuation_of_le u hs.2).symm) γ₀ ht
  have heq2 := duhemOp_comp_of_monotoneOn hf₁ hf₂ hLip hμ₁ hμ₂
    (locallyACOnNonneg_const_add (u 0)) hφ_ac hφ0 hφ_mono γ₀ ht.1
  rw [hcomp] at heq2
  have hφt : φ t = u t - u 0 := by simp only [φ, rightContinuation_of_le u ht.2]
  exact heq1.trans (heq2.trans (by rw [hφt]; rfl))

/-- **Antitone input reduction**: if `u ∈ LocallyACOnNonneg` is nonincreasing on `[0, τ₂]` with
`0 ≤ τ₂`, then `duhemOp f₁ f₂ u ζ₀ t = duhemDownBranch f₁ f₂ (u 0) ζ₀ (u t)` for all
`t ∈ [0, τ₂]`. -/
theorem duhemOp_eq_duhemDownBranch {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) {τ₂ : ℝ} (hτ₂ : 0 ≤ τ₂)
    (hu_anti : AntitoneOn u (Icc 0 τ₂)) (ζ₀ : ℝ) :
    EqOn (duhemOp f₁ f₂ u ζ₀) (fun t ↦ duhemDownBranch f₁ f₂ (u 0) ζ₀ (u t)) (Icc 0 τ₂) := by
  let ψ : ℝ → ℝ := fun t ↦ u 0 - rightContinuation τ₂ u t
  have hconst : LocallyACOnNonneg (fun _ : ℝ ↦ u 0) :=
    fun _ _ _ _ ↦ (LipschitzWith.const (u 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hψ_ac : LocallyACOnNonneg ψ := hconst.sub (locallyACOnNonneg_rightContinuation hτ₂ hu)
  have hψ0 : ψ 0 = 0 := by simp only [ψ, rightContinuation_of_le u hτ₂, sub_self]
  have hψ_mono : MonotoneOn ψ (Ici 0) :=
    fun s hs t ht hst ↦ sub_le_sub_left (antitoneOn_Ici_rightContinuation hτ₂ hu_anti hs ht hst) _
  have hcomp : (fun s ↦ u 0 - s) ∘ ψ = rightContinuation τ₂ u := by
    ext t; simp only [Function.comp_apply, ψ]; ring
  intro t ht
  have heq1 := duhemOp_eqOn_Icc_of_eqOn hf₁ hf₂ hLip hμ₁ hμ₂ hu
    (locallyACOnNonneg_rightContinuation hτ₂ hu) hτ₂
    (fun s hs ↦ (rightContinuation_of_le u hs.2).symm) ζ₀ ht
  have heq2 := duhemOp_comp_of_monotoneOn hf₁ hf₂ hLip hμ₁ hμ₂
    (locallyACOnNonneg_const_sub (u 0)) hψ_ac hψ0 hψ_mono ζ₀ ht.1
  rw [hcomp] at heq2
  have hψt : ψ t = u 0 - u t := by simp only [ψ, rightContinuation_of_le u ht.2]
  exact heq1.trans (heq2.trans (by rw [hψt]; rfl))

/-- Lipschitz continuous dependence of `duhemUpBranch` on the initial state `γ₀`. -/
theorem abs_duhemUpBranch_sub_le {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v₀ v Λ : ℝ} (hv : v₀ ≤ v) (hΛ : 0 ≤ Λ)
    (hΛ_bd : ∀ w ∈ Icc v₀ v, μ₁ w ≤ Λ ∧ μ₂ w ≤ Λ) (γ₁ γ₂ : ℝ) :
    |duhemUpBranch f₁ f₂ v₀ γ₁ v - duhemUpBranch f₁ f₂ v₀ γ₂ v| ≤
      |γ₁ - γ₂| * Real.exp (Λ * (v - v₀)) := by
  have hbd : ∀ t ∈ Icc 0 (v - v₀), μ₁ (v₀ + t) ≤ Λ ∧ μ₂ (v₀ + t) ≤ Λ := fun t ht ↦
    hΛ_bd (v₀ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h := abs_duhemOp_sub_le hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_const_add v₀)
    (sub_nonneg.mpr hv) hΛ hbd γ₁ γ₂ (v - v₀) (right_mem_Icc.mpr (sub_nonneg.mpr hv))
  have hd : ∀ s : ℝ, deriv (fun t : ℝ ↦ v₀ + t) s = 1 :=
    fun s ↦ ((hasDerivAt_id s).const_add v₀).deriv
  have hint : (∫ s in 0..(v - v₀), |deriv (fun t ↦ v₀ + t) s|) = v - v₀ := by
    simp only [hd, abs_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [hint] at h
  exact h

/-- Lipschitz continuous dependence of `duhemDownBranch` on the initial state `ζ₀`. -/
theorem abs_duhemDownBranch_sub_le {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v v₀ Λ : ℝ} (hv : v ≤ v₀) (hΛ : 0 ≤ Λ)
    (hΛ_bd : ∀ w ∈ Icc v v₀, μ₁ w ≤ Λ ∧ μ₂ w ≤ Λ) (ζ₁ ζ₂ : ℝ) :
    |duhemDownBranch f₁ f₂ v₀ ζ₁ v - duhemDownBranch f₁ f₂ v₀ ζ₂ v| ≤
      |ζ₁ - ζ₂| * Real.exp (Λ * (v₀ - v)) := by
  have hbd : ∀ t ∈ Icc 0 (v₀ - v), μ₁ (v₀ - t) ≤ Λ ∧ μ₂ (v₀ - t) ≤ Λ := fun t ht ↦
    hΛ_bd (v₀ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := abs_duhemOp_sub_le hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_const_sub v₀)
    (sub_nonneg.mpr hv) hΛ hbd ζ₁ ζ₂ (v₀ - v) (right_mem_Icc.mpr (sub_nonneg.mpr hv))
  have hd : ∀ s : ℝ, deriv (fun t : ℝ ↦ v₀ - t) s = -1 :=
    fun s ↦ ((hasDerivAt_id s).const_sub v₀).deriv
  have hint : (∫ s in 0..(v₀ - v), |deriv (fun t ↦ v₀ - t) s|) = v₀ - v := by
    simp only [hd, abs_neg, abs_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one]
  rw [hint] at h
  exact h

/-- Continuity of `γ₀ ↦ duhemUpBranch f₁ f₂ v₀ γ₀ v` for `v₀ ≤ v`. -/
theorem continuous_duhemUpBranch_initial {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v₀ v : ℝ} (hv : v₀ ≤ v) :
    Continuous (fun γ₀ : ℝ ↦ duhemUpBranch f₁ f₂ v₀ γ₀ v) :=
  continuous_duhemOp_initial hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_const_add v₀)
    (sub_nonneg.mpr hv)

/-- Continuity of `ζ₀ ↦ duhemDownBranch f₁ f₂ v₀ ζ₀ v` for `v ≤ v₀`. -/
theorem continuous_duhemDownBranch_initial {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v v₀ : ℝ} (hv : v ≤ v₀) :
    Continuous (fun ζ₀ : ℝ ↦ duhemDownBranch f₁ f₂ v₀ ζ₀ v) :=
  continuous_duhemOp_initial hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_const_sub v₀)
    (sub_nonneg.mpr hv)

/-- Strict order reflection (non-intersection) for `duhemUpBranch`: if
`duhemUpBranch f₁ f₂ v₀ γₐ v₁ < duhemUpBranch f₁ f₂ v₀ γ_b v₁` for some `v₁ ≥ v₀`, then
`duhemUpBranch f₁ f₂ v₀ γₐ v < duhemUpBranch f₁ f₂ v₀ γ_b v` for all `v ∈ [v₀, v₁]`. -/
theorem duhemUpBranch_lt_of_end_lt {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v₀ v₁ : ℝ} (_hv₁ : v₀ ≤ v₁) {γₐ γ_b : ℝ}
    (hlt : duhemUpBranch f₁ f₂ v₀ γₐ v₁ < duhemUpBranch f₁ f₂ v₀ γ_b v₁) :
    ∀ v ∈ Icc v₀ v₁, duhemUpBranch f₁ f₂ v₀ γₐ v < duhemUpBranch f₁ f₂ v₀ γ_b v := by
  let yₐ := duhemUpBranch f₁ f₂ v₀ γₐ
  let y_b := duhemUpBranch f₁ f₂ v₀ γ_b
  have hno_eq : ∀ v ∈ Icc v₀ v₁, yₐ v ≠ y_b v := by
    intro v hv heq
    have h1 := duhemUpBranch_trans hf₁ hf₂ hLip hμ₁ hμ₂ hv.1 hv.2 γₐ
    have h2 := duhemUpBranch_trans hf₁ hf₂ hLip hμ₁ hμ₂ hv.1 hv.2 γ_b
    change yₐ v₁ = duhemUpBranch f₁ f₂ v (yₐ v) v₁ at h1
    change y_b v₁ = duhemUpBranch f₁ f₂ v (y_b v) v₁ at h2
    rw [heq] at h1
    exact hlt.ne (h1.trans h2.symm)
  intro v hv
  rcases lt_trichotomy (yₐ v) (y_b v) with hlt_v | heq_v | hgt_v
  · exact hlt_v
  · exact False.elim (hno_eq v hv heq_v)
  · have hcont : ContinuousOn (fun w ↦ yₐ w - y_b w) (Icc v v₁) :=
      ((continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ v₀ γₐ).sub
        (continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ v₀ γ_b)).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hv.1))
    have hmem0 : (0 : ℝ) ∈ Icc (yₐ v₁ - y_b v₁) (yₐ v - y_b v) :=
      ⟨by linarith [hlt], by linarith⟩
    obtain ⟨vₓ, hvₓ, hzero⟩ := intermediate_value_Icc' hv.2 hcont hmem0
    exact False.elim (hno_eq vₓ ⟨hv.1.trans hvₓ.1, hvₓ.2⟩ (sub_eq_zero.mp hzero))

/-- Weak order preservation for `duhemUpBranch`: if `γₐ ≤ γ_b`, then
`duhemUpBranch f₁ f₂ v₀ γₐ v ≤ duhemUpBranch f₁ f₂ v₀ γ_b v` for all `v ≥ v₀`. -/
theorem duhemUpBranch_mono_initial {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v₀ v : ℝ} (hv : v₀ ≤ v) {γₐ γ_b : ℝ} (hγ : γₐ ≤ γ_b) :
    duhemUpBranch f₁ f₂ v₀ γₐ v ≤ duhemUpBranch f₁ f₂ v₀ γ_b v := by
  by_contra! hgt
  obtain ⟨vₓ, hvₓ, hzero⟩ := intermediate_value_Icc hv
    ((continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ v₀ γₐ).sub
      (continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ v₀ γ_b) |>.mono Icc_subset_Ici_self)
    ⟨by change duhemUpBranch f₁ f₂ v₀ γₐ v₀ - duhemUpBranch f₁ f₂ v₀ γ_b v₀ ≤ 0
        rw [duhemUpBranch_self, duhemUpBranch_self]; exact sub_nonpos.mpr hγ, (sub_pos.mpr hgt).le⟩
  have h1 := duhemUpBranch_trans hf₁ hf₂ hLip hμ₁ hμ₂ hvₓ.1 hvₓ.2 γₐ
  have h2 := duhemUpBranch_trans hf₁ hf₂ hLip hμ₁ hμ₂ hvₓ.1 hvₓ.2 γ_b
  rw [sub_eq_zero.mp hzero] at h1
  linarith

/-- Strict order reflection (non-intersection) for `duhemDownBranch`: if
`duhemDownBranch f₁ f₂ v₀ ζₐ v₁ < duhemDownBranch f₁ f₂ v₀ ζ_b v₁` for some `v₁ ≤ v₀`, then
`duhemDownBranch f₁ f₂ v₀ ζₐ v < duhemDownBranch f₁ f₂ v₀ ζ_b v` for all `v ∈ [v₁, v₀]`. -/
theorem duhemDownBranch_lt_of_end_lt {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v₁ v₀ : ℝ} (_hv₁ : v₁ ≤ v₀) {ζₐ ζ_b : ℝ}
    (hlt : duhemDownBranch f₁ f₂ v₀ ζₐ v₁ < duhemDownBranch f₁ f₂ v₀ ζ_b v₁) :
    ∀ v ∈ Icc v₁ v₀, duhemDownBranch f₁ f₂ v₀ ζₐ v < duhemDownBranch f₁ f₂ v₀ ζ_b v := by
  let zₐ := duhemDownBranch f₁ f₂ v₀ ζₐ
  let z_b := duhemDownBranch f₁ f₂ v₀ ζ_b
  have hno_eq : ∀ v ∈ Icc v₁ v₀, zₐ v ≠ z_b v := by
    intro v hv heq
    have h1 := duhemDownBranch_trans hf₁ hf₂ hLip hμ₁ hμ₂ hv.1 hv.2 ζₐ
    have h2 := duhemDownBranch_trans hf₁ hf₂ hLip hμ₁ hμ₂ hv.1 hv.2 ζ_b
    change zₐ v₁ = duhemDownBranch f₁ f₂ v (zₐ v) v₁ at h1
    change z_b v₁ = duhemDownBranch f₁ f₂ v (z_b v) v₁ at h2
    rw [heq] at h1
    exact hlt.ne (h1.trans h2.symm)
  intro v hv
  rcases lt_trichotomy (zₐ v) (z_b v) with hlt_v | heq_v | hgt_v
  · exact hlt_v
  · exact False.elim (hno_eq v hv heq_v)
  · have hcont : ContinuousOn (fun w ↦ zₐ w - z_b w) (Icc v₁ v) :=
      ((continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ v₀ ζₐ).sub
        (continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ v₀ ζ_b)).mono
        (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hv.2))
    have hmem0 : (0 : ℝ) ∈ Icc (zₐ v₁ - z_b v₁) (zₐ v - z_b v) :=
      ⟨by linarith [hlt], by linarith⟩
    obtain ⟨vₓ, hvₓ, hzero⟩ := intermediate_value_Icc hv.1 hcont hmem0
    exact False.elim (hno_eq vₓ ⟨hvₓ.1, hvₓ.2.trans hv.2⟩ (sub_eq_zero.mp hzero))

/-- Weak order preservation for `duhemDownBranch`: if `ζₐ ≤ ζ_b`, then
`duhemDownBranch f₁ f₂ v₀ ζₐ v ≤ duhemDownBranch f₁ f₂ v₀ ζ_b v` for all `v ≤ v₀`. -/
theorem duhemDownBranch_mono_initial {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v v₀ : ℝ} (hv : v ≤ v₀) {ζₐ ζ_b : ℝ} (hζ : ζₐ ≤ ζ_b) :
    duhemDownBranch f₁ f₂ v₀ ζₐ v ≤ duhemDownBranch f₁ f₂ v₀ ζ_b v := by
  by_contra! hgt
  obtain ⟨vₓ, hvₓ, hzero⟩ := intermediate_value_Icc' hv
    ((continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ v₀ ζₐ).sub
      (continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ v₀ ζ_b) |>.mono Icc_subset_Iic_self)
    ⟨by change duhemDownBranch f₁ f₂ v₀ ζₐ v₀ - duhemDownBranch f₁ f₂ v₀ ζ_b v₀ ≤ 0
        rw [duhemDownBranch_self, duhemDownBranch_self]; exact sub_nonpos.mpr hζ,
      (sub_pos.mpr hgt).le⟩
  have h1 := duhemDownBranch_trans hf₁ hf₂ hLip hμ₁ hμ₂ hvₓ.1 hvₓ.2 ζₐ
  have h2 := duhemDownBranch_trans hf₁ hf₂ hLip hμ₁ hμ₂ hvₓ.1 hvₓ.2 ζ_b
  rw [sub_eq_zero.mp hzero] at h1
  linarith

end ForwardBranches

/-! ### Global two-sided branch extensions on `ℝ` -/

section GlobalTwoSidedBranches

/-- Spatial reflection of a Duhem vector field `f ↦ (fun v γ ↦ -f (-v) γ)` used to solve
branch ODEs backward in `v`. -/
@[expose] def reflectField (f : ℝ → ℝ → ℝ) (v γ : ℝ) : ℝ := -f (-v) γ

@[simp, grind =]
theorem reflectField_apply (f : ℝ → ℝ → ℝ) (v γ : ℝ) :
    reflectField f v γ = -f (-v) γ := rfl

/-- Backward one-sided Lipschitz condition ensuring global two-sided solvability of the branch
ODEs on all of `ℝ`. -/
@[expose] def IsDuhemBackwardLipschitz (f₁ f₂ : ℝ → ℝ → ℝ) (ν₁ ν₂ : ℝ → ℝ) : Prop :=
  (∀ v γ₁ γ₂, (f₁ v γ₁ - f₁ v γ₂) * (γ₁ - γ₂) ≥ -ν₁ v * (γ₁ - γ₂) ^ 2) ∧
    (∀ v γ₁ γ₂, (f₂ v γ₁ - f₂ v γ₂) * (γ₁ - γ₂) ≤ ν₂ v * (γ₁ - γ₂) ^ 2)

@[simp, grind =]
theorem isDuhemBackwardLipschitz_iff (f₁ f₂ : ℝ → ℝ → ℝ) (ν₁ ν₂ : ℝ → ℝ) :
    IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂ ↔
      (∀ v γ₁ γ₂, (f₁ v γ₁ - f₁ v γ₂) * (γ₁ - γ₂) ≥ -ν₁ v * (γ₁ - γ₂) ^ 2) ∧
        (∀ v γ₁ γ₂, (f₂ v γ₁ - f₂ v γ₂) * (γ₁ - γ₂) ≤ ν₂ v * (γ₁ - γ₂) ^ 2) := Iff.rfl

private lemma isDuhemOneSidedLipschitz_reflectField {f₁ f₂ : ℝ → ℝ → ℝ} {ν₁ ν₂ : ℝ → ℝ}
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) :
    IsDuhemOneSidedLipschitz (reflectField f₁) (reflectField f₂)
      (fun v ↦ ν₁ (-v)) (fun v ↦ ν₂ (-v)) :=
  ⟨fun v γ₁ γ₂ ↦ by simp only [reflectField_apply]; linarith [hBack.1 (-v) γ₁ γ₂],
   fun v γ₁ γ₂ ↦ by simp only [reflectField_apply]; linarith [hBack.2 (-v) γ₁ γ₂]⟩

private lemma isDuhemOneSidedLipschitz_reflectSwap {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) :
    IsDuhemOneSidedLipschitz (reflectField f₂) (reflectField f₁)
      (fun v ↦ μ₂ (-v)) (fun v ↦ μ₁ (-v)) :=
  ⟨fun v γ₁ γ₂ ↦ by simp only [reflectField_apply]; linarith [hLip.2 (-v) γ₁ γ₂],
   fun v γ₁ γ₂ ↦ by simp only [reflectField_apply]; linarith [hLip.1 (-v) γ₁ γ₂]⟩

private lemma continuous_reflectField {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (reflectField f)) :=
  (hf.comp ((continuous_fst.neg).prodMk continuous_snd)).neg

/-- Global ascending branch `globalUpBranch f₁ f₂ v₀ γ₀ v`, defined on all of `ℝ` by solving
`γ'(v) = f₁(v, γ(v))` forward for `v ≥ v₀` and backward for `v < v₀`. -/
@[expose] noncomputable def globalUpBranch (f₁ f₂ : ℝ → ℝ → ℝ) (v₀ γ₀ v : ℝ) : ℝ :=
  if v₀ ≤ v then duhemUpBranch f₁ f₂ v₀ γ₀ v
  else duhemUpBranch (reflectField f₁) (reflectField f₂) (-v₀) γ₀ (-v)

@[simp, grind =]
theorem globalUpBranch_self (f₁ f₂ : ℝ → ℝ → ℝ) (v₀ γ₀ : ℝ) :
    globalUpBranch f₁ f₂ v₀ γ₀ v₀ = γ₀ := by
  simp only [globalUpBranch, ite_eq_left le_rfl, duhemUpBranch_self]

theorem globalUpBranch_of_le (f₁ f₂ : ℝ → ℝ → ℝ) {v₀ v : ℝ} (γ₀ : ℝ) (hv : v₀ ≤ v) :
    globalUpBranch f₁ f₂ v₀ γ₀ v = duhemUpBranch f₁ f₂ v₀ γ₀ v :=
  ite_eq_left hv

theorem globalUpBranch_of_ge (f₁ f₂ : ℝ → ℝ → ℝ) {v v₀ : ℝ} (γ₀ : ℝ) (hv : v ≤ v₀) :
    globalUpBranch f₁ f₂ v₀ γ₀ v =
      duhemUpBranch (reflectField f₁) (reflectField f₂) (-v₀) γ₀ (-v) := by
  rcases hv.eq_or_lt with rfl | hlt
  · simp only [globalUpBranch_self, duhemUpBranch_self]
  · exact ite_eq_right (not_le_of_gt hlt)

/-- Global descending branch `globalDownBranch f₁ f₂ v₀ ζ₀ v`, defined on all of `ℝ` by solving
`γ'(v) = f₂(v, γ(v))` backward for `v ≤ v₀` and forward for `v > v₀`. -/
@[expose] noncomputable def globalDownBranch (f₁ f₂ : ℝ → ℝ → ℝ) (v₀ ζ₀ v : ℝ) : ℝ :=
  if v ≤ v₀ then duhemDownBranch f₁ f₂ v₀ ζ₀ v
  else duhemDownBranch (reflectField f₁) (reflectField f₂) (-v₀) ζ₀ (-v)

@[simp, grind =]
theorem globalDownBranch_self (f₁ f₂ : ℝ → ℝ → ℝ) (v₀ ζ₀ : ℝ) :
    globalDownBranch f₁ f₂ v₀ ζ₀ v₀ = ζ₀ := by
  simp only [globalDownBranch, ite_eq_left le_rfl, duhemDownBranch_self]

theorem globalDownBranch_of_ge (f₁ f₂ : ℝ → ℝ → ℝ) {v v₀ : ℝ} (ζ₀ : ℝ) (hv : v ≤ v₀) :
    globalDownBranch f₁ f₂ v₀ ζ₀ v = duhemDownBranch f₁ f₂ v₀ ζ₀ v :=
  ite_eq_left hv

theorem globalDownBranch_of_le (f₁ f₂ : ℝ → ℝ → ℝ) {v₀ v : ℝ} (ζ₀ : ℝ) (hv : v₀ ≤ v) :
    globalDownBranch f₁ f₂ v₀ ζ₀ v =
      duhemDownBranch (reflectField f₁) (reflectField f₂) (-v₀) ζ₀ (-v) := by
  rcases hv.eq_or_lt with rfl | hlt
  · simp only [globalDownBranch_self, duhemDownBranch_self]
  · exact ite_eq_right (not_le_of_gt hlt)

/-- Continuity of `globalUpBranch f₁ f₂ v₀ γ₀` on `ℝ`. -/
theorem continuous_globalUpBranch {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ γ₀ : ℝ) :
    Continuous (globalUpBranch f₁ f₂ v₀ γ₀) := by
  have h1 : ContinuousOn (globalUpBranch f₁ f₂ v₀ γ₀) (Ici v₀) :=
    (continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ v₀ γ₀).congr
      fun w hw ↦ globalUpBranch_of_le f₁ f₂ γ₀ hw
  have h2 : ContinuousOn (globalUpBranch f₁ f₂ v₀ γ₀) (Iic v₀) := by
    have hR := ContinuousOn.comp (s := Iic v₀)
      (continuousOn_Ici_duhemUpBranch (continuous_reflectField hf₁)
        (continuous_reflectField hf₂) (isDuhemOneSidedLipschitz_reflectField hBack)
        (hν₁.comp continuous_neg) (hν₂.comp continuous_neg) (-v₀) γ₀)
      continuous_neg.continuousOn fun w (hw : w ≤ v₀) ↦ neg_le_neg hw
    exact hR.congr fun w hw ↦ globalUpBranch_of_ge f₁ f₂ γ₀ hw
  rw [← continuousOn_univ, ← Iic_union_Ici (a := v₀)]
  exact h2.union_of_isClosed h1 isClosed_Iic isClosed_Ici

/-- Continuity of `globalDownBranch f₁ f₂ v₀ ζ₀` on `ℝ`. -/
theorem continuous_globalDownBranch {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ ζ₀ : ℝ) :
    Continuous (globalDownBranch f₁ f₂ v₀ ζ₀) := by
  have h1 : ContinuousOn (globalDownBranch f₁ f₂ v₀ ζ₀) (Iic v₀) :=
    (continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ v₀ ζ₀).congr
      fun w hw ↦ globalDownBranch_of_ge f₁ f₂ ζ₀ hw
  have h2 : ContinuousOn (globalDownBranch f₁ f₂ v₀ ζ₀) (Ici v₀) := by
    have hR := ContinuousOn.comp (s := Ici v₀)
      (continuousOn_Iic_duhemDownBranch (continuous_reflectField hf₁)
        (continuous_reflectField hf₂) (isDuhemOneSidedLipschitz_reflectField hBack)
        (hν₁.comp continuous_neg) (hν₂.comp continuous_neg) (-v₀) ζ₀)
      continuous_neg.continuousOn fun w (hw : v₀ ≤ w) ↦ neg_le_neg hw
    exact hR.congr fun w hw ↦ globalDownBranch_of_le f₁ f₂ ζ₀ hw
  rw [← continuousOn_univ, ← Iic_union_Ici (a := v₀)]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

/-- Global Volterra integral equation for `globalUpBranch f₁ f₂ v₀ γ₀` for all `v ∈ ℝ`:
`globalUpBranch f₁ f₂ v₀ γ₀ v = γ₀ + ∫ s in v₀..v, f₁ s (globalUpBranch f₁ f₂ v₀ γ₀ s)`. -/
theorem globalUpBranch_eq_add_integral {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ γ₀ v : ℝ) :
    globalUpBranch f₁ f₂ v₀ γ₀ v =
      γ₀ + ∫ s in v₀..v, f₁ s (globalUpBranch f₁ f₂ v₀ γ₀ s) := by
  rcases le_total v₀ v with hv | hv
  · rw [globalUpBranch_of_le f₁ f₂ γ₀ hv,
      duhemUpBranch_eq_add_integral hf₁ hf₂ hLip hμ₁ hμ₂ v₀ γ₀ hv]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hv] at hs
      rw [globalUpBranch_of_le f₁ f₂ γ₀ hs.1]
  · rw [globalUpBranch_of_ge f₁ f₂ γ₀ hv, duhemUpBranch_eq_add_integral
      (continuous_reflectField hf₁) (continuous_reflectField hf₂)
      (isDuhemOneSidedLipschitz_reflectField hBack)
      (hν₁.comp continuous_neg) (hν₂.comp continuous_neg) (-v₀) γ₀ (neg_le_neg hv)]
    congr 1
    have hcomp := intervalIntegral.integral_comp_neg (a := -v) (b := -v₀)
      (fun s ↦ f₁ s (globalUpBranch f₁ f₂ v₀ γ₀ s))
    simp only [neg_neg] at hcomp
    simp only [reflectField_apply, intervalIntegral.integral_neg,
      intervalIntegral.integral_symm (-v) (-v₀)]
    rw [← hcomp, neg_neg]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_comm, uIcc_of_le (neg_le_neg hv)] at hs
      simp only [globalUpBranch_of_ge f₁ f₂ γ₀ (neg_le.mp hs.1), neg_neg]

/-- Global Volterra integral equation for `globalDownBranch f₁ f₂ v₀ ζ₀` for all `v ∈ ℝ`:
`globalDownBranch f₁ f₂ v₀ ζ₀ v = ζ₀ + ∫ s in v₀..v, f₂ s (globalDownBranch f₁ f₂ v₀ ζ₀ s)`. -/
theorem globalDownBranch_eq_add_integral {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ ζ₀ v : ℝ) :
    globalDownBranch f₁ f₂ v₀ ζ₀ v =
      ζ₀ + ∫ s in v₀..v, f₂ s (globalDownBranch f₁ f₂ v₀ ζ₀ s) := by
  rcases le_total v v₀ with hv | hv
  · rw [globalDownBranch_of_ge f₁ f₂ ζ₀ hv,
      duhemDownBranch_eq_sub_integral hf₁ hf₂ hLip hμ₁ hμ₂ v₀ ζ₀ hv,
      intervalIntegral.integral_symm v v₀, ← sub_eq_add_neg]
    have hcongr : (∫ s in v..v₀, f₂ s (duhemDownBranch f₁ f₂ v₀ ζ₀ s)) =
        ∫ s in v..v₀, f₂ s (globalDownBranch f₁ f₂ v₀ ζ₀ s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hv] at hs
        rw [globalDownBranch_of_ge f₁ f₂ ζ₀ hs.2]
    rw [hcongr]
  · rw [globalDownBranch_of_le f₁ f₂ ζ₀ hv, duhemDownBranch_eq_sub_integral
      (continuous_reflectField hf₁) (continuous_reflectField hf₂)
      (isDuhemOneSidedLipschitz_reflectField hBack)
      (hν₁.comp continuous_neg) (hν₂.comp continuous_neg) (-v₀) ζ₀ (neg_le_neg hv)]
    have hcomp := intervalIntegral.integral_comp_neg (a := -v) (b := -v₀)
      (fun s ↦ f₂ s (globalDownBranch f₁ f₂ v₀ ζ₀ s))
    simp only [neg_neg] at hcomp
    simp only [reflectField_apply, intervalIntegral.integral_neg, sub_neg_eq_add]
    rw [← hcomp]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (neg_le_neg hv)] at hs
      rw [globalDownBranch_of_le f₁ f₂ ζ₀ (le_neg.mp hs.2), neg_neg]

/-- Global `C¹(ℝ)` differentiability of `globalUpBranch f₁ f₂ v₀ γ₀`:
`HasDerivAt (globalUpBranch f₁ f₂ v₀ γ₀) (f₁ v (globalUpBranch f₁ f₂ v₀ γ₀ v)) v` for all
`v ∈ ℝ`. -/
theorem hasDerivAt_globalUpBranch {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ γ₀ v : ℝ) :
    HasDerivAt (globalUpBranch f₁ f₂ v₀ γ₀) (f₁ v (globalUpBranch f₁ f₂ v₀ γ₀ v)) v := by
  let g : ℝ → ℝ := fun s ↦ f₁ s (globalUpBranch f₁ f₂ v₀ γ₀ s)
  have hg : Continuous g := hf₁.comp
    (continuous_id.prodMk (continuous_globalUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ γ₀))
  have hd : HasDerivAt (fun w ↦ γ₀ + ∫ s in v₀..w, g s) (g v) v :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable v₀ v)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add γ₀
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
    globalUpBranch_eq_add_integral hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ γ₀ w)

/-- Global `C¹(ℝ)` differentiability of `globalDownBranch f₁ f₂ v₀ ζ₀`:
`HasDerivAt (globalDownBranch f₁ f₂ v₀ ζ₀) (f₂ v (globalDownBranch f₁ f₂ v₀ ζ₀ v)) v` for all
`v ∈ ℝ`. -/
theorem hasDerivAt_globalDownBranch {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ ζ₀ v : ℝ) :
    HasDerivAt (globalDownBranch f₁ f₂ v₀ ζ₀) (f₂ v (globalDownBranch f₁ f₂ v₀ ζ₀ v)) v := by
  let g : ℝ → ℝ := fun s ↦ f₂ s (globalDownBranch f₁ f₂ v₀ ζ₀ s)
  have hg : Continuous g := hf₂.comp
    (continuous_id.prodMk (continuous_globalDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ ζ₀))
  have hd : HasDerivAt (fun w ↦ ζ₀ + ∫ s in v₀..w, g s) (g v) v :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable v₀ v)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add ζ₀
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
    globalDownBranch_eq_add_integral hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ ζ₀ w)

/-- Global integral identity for `globalUpBranch f₁ f₂ v₀ γ₀` for arbitrary endpoints
`a, b : ℝ`. -/
theorem globalUpBranch_sub_eq_integral {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ γ₀ a b : ℝ) :
    globalUpBranch f₁ f₂ v₀ γ₀ b - globalUpBranch f₁ f₂ v₀ γ₀ a =
      ∫ s in a..b, f₁ s (globalUpBranch f₁ f₂ v₀ γ₀ s) := by
  have hc := continuous_globalUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ γ₀
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_globalUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ γ₀ s)
    ((hf₁.comp (continuous_id.prodMk hc)).intervalIntegrable a b)).symm

/-- Global integral identity for `globalDownBranch f₁ f₂ v₀ ζ₀` for arbitrary endpoints
`a, b : ℝ`. -/
theorem globalDownBranch_sub_eq_integral {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ ζ₀ a b : ℝ) :
    globalDownBranch f₁ f₂ v₀ ζ₀ b - globalDownBranch f₁ f₂ v₀ ζ₀ a =
      ∫ s in a..b, f₂ s (globalDownBranch f₁ f₂ v₀ ζ₀ s) := by
  have hc := continuous_globalDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ ζ₀
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_globalDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ ζ₀ s)
    ((hf₂.comp (continuous_id.prodMk hc)).intervalIntegrable a b)).symm

/-- Global uniqueness of solutions to `γ'(v) = f₁(v, γ(v))` on `ℝ`. -/
theorem eq_globalUpBranch_of_hasDerivAt {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    {v₀ γ₀ : ℝ} {γ : ℝ → ℝ}
    (hderiv : ∀ v : ℝ, HasDerivAt γ (f₁ v (γ v)) v) (hinit : γ v₀ = γ₀) (v : ℝ) :
    γ v = globalUpBranch f₁ f₂ v₀ γ₀ v := by
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun w ↦ (hderiv w).continuousAt
  rcases le_total v₀ v with hv | hv
  · rw [globalUpBranch_of_le f₁ f₂ γ₀ hv]
    exact eqOn_Ici_duhemUpBranch_of_hasDerivAt hf₁ hf₂ hLip hμ₁ hμ₂ hcont.continuousOn hinit
      (fun w _ ↦ hderiv w) hv
  · rw [globalUpBranch_of_ge f₁ f₂ γ₀ hv]
    have hderivR : ∀ w : ℝ, HasDerivAt (fun x ↦ γ (-x))
        (reflectField f₁ w ((fun x ↦ γ (-x)) w)) w := fun w ↦
      ((hderiv (-w)).comp w (hasDerivAt_neg w)).congr_deriv (mul_neg_one _)
    have hinitR : (fun x ↦ γ (-x)) (-v₀) = γ₀ := by dsimp only; rw [neg_neg, hinit]
    have heq := eqOn_Ici_duhemUpBranch_of_hasDerivAt
      (f₁ := reflectField f₁) (f₂ := reflectField f₂)
      (continuous_reflectField hf₁) (continuous_reflectField hf₂)
      (isDuhemOneSidedLipschitz_reflectField hBack)
      (hν₁.comp continuous_neg) (hν₂.comp continuous_neg)
      (v₀ := -v₀) (γ₀ := γ₀) (γ := fun x ↦ γ (-x)) (hcont.comp continuous_neg).continuousOn
      hinitR (fun w _ ↦ hderivR w) (neg_le_neg hv)
    simpa only [neg_neg] using heq

/-- Global uniqueness of solutions to `ζ'(v) = f₂(v, ζ(v))` on `ℝ`. -/
theorem eq_globalDownBranch_of_hasDerivAt {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    {v₀ ζ₀ : ℝ} {ζ : ℝ → ℝ}
    (hderiv : ∀ v : ℝ, HasDerivAt ζ (f₂ v (ζ v)) v) (hinit : ζ v₀ = ζ₀) (v : ℝ) :
    ζ v = globalDownBranch f₁ f₂ v₀ ζ₀ v := by
  have hcont : Continuous ζ := continuous_iff_continuousAt.mpr fun w ↦ (hderiv w).continuousAt
  have hderivD : ∀ w : ℝ, HasDerivAt (globalDownBranch f₁ f₂ v₀ ζ₀)
      (f₂ w (globalDownBranch f₁ f₂ v₀ ζ₀ w)) w :=
    hasDerivAt_globalDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ ζ₀
  have hcD := continuous_globalDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ ζ₀
  rcases le_total v v₀ with hv | hv
  · have hderivR : ∀ (g : ℝ → ℝ), (∀ w : ℝ, HasDerivAt g (f₂ w (g w)) w) →
        ∀ w : ℝ, HasDerivAt (fun x ↦ g (-x)) (reflectField f₂ w ((fun x ↦ g (-x)) w)) w :=
      fun g hg w ↦ ((hg (-w)).comp w (hasDerivAt_neg w)).congr_deriv (mul_neg_one _)
    have hinit1 : (fun x ↦ ζ (-x)) (-v₀) = ζ₀ := by dsimp only; rw [neg_neg, hinit]
    have hinit2 : (fun x ↦ globalDownBranch f₁ f₂ v₀ ζ₀ (-x)) (-v₀) = ζ₀ := by
      dsimp only; rw [neg_neg, globalDownBranch_self]
    have heq1 := eqOn_Ici_duhemUpBranch_of_hasDerivAt
      (f₁ := reflectField f₂) (f₂ := reflectField f₁)
      (continuous_reflectField hf₂) (continuous_reflectField hf₁)
      (isDuhemOneSidedLipschitz_reflectSwap hLip)
      (hμ₂.comp continuous_neg) (hμ₁.comp continuous_neg) (v₀ := -v₀) (γ₀ := ζ₀)
      (γ := fun x ↦ ζ (-x)) (hcont.comp continuous_neg).continuousOn
      hinit1 (fun w _ ↦ hderivR ζ hderiv w) (neg_le_neg hv)
    have heq2 := eqOn_Ici_duhemUpBranch_of_hasDerivAt
      (f₁ := reflectField f₂) (f₂ := reflectField f₁)
      (continuous_reflectField hf₂) (continuous_reflectField hf₁)
      (isDuhemOneSidedLipschitz_reflectSwap hLip)
      (hμ₂.comp continuous_neg) (hμ₁.comp continuous_neg) (v₀ := -v₀) (γ₀ := ζ₀)
      (γ := fun x ↦ globalDownBranch f₁ f₂ v₀ ζ₀ (-x))
      (hcD.comp continuous_neg).continuousOn
      hinit2 (fun w _ ↦ hderivR _ hderivD w) (neg_le_neg hv)
    simp only [neg_neg] at heq1 heq2
    exact heq1.trans heq2.symm
  · have hLipSwap : IsDuhemOneSidedLipschitz f₂ f₁ ν₂ ν₁ := ⟨hBack.2, fun w γ₁ γ₂ ↦ hBack.1 w γ₁ γ₂⟩
    have heq1 := eqOn_Ici_duhemUpBranch_of_hasDerivAt hf₂ hf₁ hLipSwap hν₂ hν₁
      hcont.continuousOn hinit (fun w _ ↦ hderiv w) hv
    have heq2 := eqOn_Ici_duhemUpBranch_of_hasDerivAt hf₂ hf₁ hLipSwap hν₂ hν₁
      hcD.continuousOn (globalDownBranch_self f₁ f₂ v₀ ζ₀) (fun w _ ↦ hderivD w) hv
    exact heq1.trans heq2.symm

/-- Global flow property for `globalUpBranch` across arbitrary triples `v₀, v₁, v₂ : ℝ`. -/
theorem globalUpBranch_trans {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ γ₀ v₁ v₂ : ℝ) :
    globalUpBranch f₁ f₂ v₀ γ₀ v₂ =
      globalUpBranch f₁ f₂ v₁ (globalUpBranch f₁ f₂ v₀ γ₀ v₁) v₂ :=
  eq_globalUpBranch_of_hasDerivAt hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂
    (hasDerivAt_globalUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ γ₀) rfl v₂

/-- Global flow property for `globalDownBranch` across arbitrary triples `v₀, v₁, v₂ : ℝ`. -/
theorem globalDownBranch_trans {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ ζ₀ v₁ v₂ : ℝ) :
    globalDownBranch f₁ f₂ v₀ ζ₀ v₂ =
      globalDownBranch f₁ f₂ v₁ (globalDownBranch f₁ f₂ v₀ ζ₀ v₁) v₂ :=
  eq_globalDownBranch_of_hasDerivAt hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂
    (hasDerivAt_globalDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ ζ₀) rfl v₂

/-- Global continuous dependence of `γ₀ ↦ globalUpBranch f₁ f₂ v₀ γ₀ v` for any `v₀, v : ℝ`. -/
theorem continuous_globalUpBranch_initial {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ v : ℝ) :
    Continuous (fun γ₀ : ℝ ↦ globalUpBranch f₁ f₂ v₀ γ₀ v) := by
  rcases le_total v₀ v with hv | hv
  · simpa only [globalUpBranch_of_le f₁ f₂ _ hv] using
      continuous_duhemUpBranch_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv
  · simpa only [globalUpBranch_of_ge f₁ f₂ _ hv] using
      continuous_duhemUpBranch_initial (continuous_reflectField hf₁)
        (continuous_reflectField hf₂) (isDuhemOneSidedLipschitz_reflectField hBack)
        (hν₁.comp continuous_neg) (hν₂.comp continuous_neg) (neg_le_neg hv)

/-- Global continuous dependence of `ζ₀ ↦ globalDownBranch f₁ f₂ v₀ ζ₀ v` for any `v₀, v : ℝ`. -/
theorem continuous_globalDownBranch_initial {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ v : ℝ) :
    Continuous (fun ζ₀ : ℝ ↦ globalDownBranch f₁ f₂ v₀ ζ₀ v) := by
  rcases le_total v v₀ with hv | hv
  · simpa only [globalDownBranch_of_ge f₁ f₂ _ hv] using
      continuous_duhemDownBranch_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv
  · simpa only [globalDownBranch_of_le f₁ f₂ _ hv] using
      continuous_duhemDownBranch_initial (continuous_reflectField hf₁)
        (continuous_reflectField hf₂) (isDuhemOneSidedLipschitz_reflectField hBack)
        (hν₁.comp continuous_neg) (hν₂.comp continuous_neg) (neg_le_neg hv)

private lemma strictMono_of_continuous_injective {F : ℝ → ℝ}
    (hc : Continuous F) (hinj : Function.Injective F) {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀)
    (hinc : F a₀ < F b₀) : StrictMono F := by
  intro a b hab
  by_contra! hle
  let g : ℝ → ℝ := fun t ↦ F ((1 - t) * b₀ + t * b) - F ((1 - t) * a₀ + t * a)
  have hg : ContinuousOn g (Icc 0 1) := by fun_prop
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' zero_le_one hg
    (show (0 : ℝ) ∈ Icc (g 1) (g 0) from ⟨by simp [g, hle], by simp [g, hinc.le]⟩)
  have heq := hinj (sub_eq_zero.mp hzero)
  have hpos : 0 < (1 - t) * (b₀ - a₀) + t * (b - a) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using sub_pos.mpr hab₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hab₀).le)
        (mul_pos ht0 (sub_pos.mpr hab))
  linarith

/-- Strict global order preservation for `globalUpBranch` at every `v ∈ ℝ`:
`γₐ < γ_b → globalUpBranch f₁ f₂ v₀ γₐ v < globalUpBranch f₁ f₂ v₀ γ_b v`. -/
theorem globalUpBranch_strictMono_initial {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ v : ℝ) :
    StrictMono (fun γ₀ : ℝ ↦ globalUpBranch f₁ f₂ v₀ γ₀ v) := by
  have hinj : Function.Injective (fun γ₀ : ℝ ↦ globalUpBranch f₁ f₂ v₀ γ₀ v) := by
    intro a b heq
    dsimp only at heq
    have h1 := globalUpBranch_trans hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ a v v₀
    have h2 := globalUpBranch_trans hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ b v v₀
    rw [globalUpBranch_self] at h1 h2
    rw [h1, h2, heq]
  have hc := continuous_globalUpBranch_initial hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ v
  rcases lt_trichotomy (globalUpBranch f₁ f₂ v₀ 0 v) (globalUpBranch f₁ f₂ v₀ 1 v) with
    hlt | heq | hgt
  · exact strictMono_of_continuous_injective hc hinj zero_lt_one hlt
  · exact False.elim (zero_ne_one (hinj heq))
  · exact False.elim (by
      have hanti : StrictAnti (fun γ₀ : ℝ ↦ globalUpBranch f₁ f₂ v₀ γ₀ v) :=
        fun a b hab ↦ neg_lt_neg_iff.mp (strictMono_of_continuous_injective hc.neg
          (fun x y h ↦ hinj (neg_injective h)) zero_lt_one (neg_lt_neg hgt) hab)
      rcases le_total v₀ v with hv | hv
      · have hle := duhemUpBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv zero_le_one
        rw [← globalUpBranch_of_le f₁ f₂ _ hv, ← globalUpBranch_of_le f₁ f₂ _ hv] at hle
        exact hle.not_gt (hanti zero_lt_one)
      · have hLipR := isDuhemOneSidedLipschitz_reflectField hBack
        have hle := duhemUpBranch_mono_initial (continuous_reflectField hf₁)
          (continuous_reflectField hf₂) hLipR (hν₁.comp continuous_neg)
          (hν₂.comp continuous_neg) (neg_le_neg hv) zero_le_one
        rw [← globalUpBranch_of_ge f₁ f₂ _ hv, ← globalUpBranch_of_ge f₁ f₂ _ hv] at hle
        exact hle.not_gt (hanti zero_lt_one))

/-- Strict global order preservation for `globalDownBranch` at every `v ∈ ℝ`:
`ζₐ < ζ_b → globalDownBranch f₁ f₂ v₀ ζₐ v < globalDownBranch f₁ f₂ v₀ ζ_b v`. -/
theorem globalDownBranch_strictMono_initial {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ v : ℝ) :
    StrictMono (fun ζ₀ : ℝ ↦ globalDownBranch f₁ f₂ v₀ ζ₀ v) := by
  have hinj : Function.Injective (fun ζ₀ : ℝ ↦ globalDownBranch f₁ f₂ v₀ ζ₀ v) := by
    intro a b heq
    dsimp only at heq
    have h1 := globalDownBranch_trans hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ a v v₀
    have h2 := globalDownBranch_trans hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ b v v₀
    rw [globalDownBranch_self] at h1 h2
    rw [h1, h2, heq]
  have hc := continuous_globalDownBranch_initial hf₁ hf₂ hLip hμ₁ hμ₂ hBack hν₁ hν₂ v₀ v
  rcases lt_trichotomy (globalDownBranch f₁ f₂ v₀ 0 v) (globalDownBranch f₁ f₂ v₀ 1 v) with
    hlt | heq | hgt
  · exact strictMono_of_continuous_injective hc hinj zero_lt_one hlt
  · exact False.elim (zero_ne_one (hinj heq))
  · exact False.elim (by
      have hanti : StrictAnti (fun ζ₀ : ℝ ↦ globalDownBranch f₁ f₂ v₀ ζ₀ v) :=
        fun a b hab ↦ neg_lt_neg_iff.mp (strictMono_of_continuous_injective hc.neg
          (fun x y h ↦ hinj (neg_injective h)) zero_lt_one (neg_lt_neg hgt) hab)
      rcases le_total v v₀ with hv | hv
      · have hle := duhemDownBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv zero_le_one
        rw [← globalDownBranch_of_ge f₁ f₂ _ hv, ← globalDownBranch_of_ge f₁ f₂ _ hv] at hle
        exact hle.not_gt (hanti zero_lt_one)
      · have hLipR := isDuhemOneSidedLipschitz_reflectField hBack
        have hle := duhemDownBranch_mono_initial (continuous_reflectField hf₁)
          (continuous_reflectField hf₂) hLipR (hν₁.comp continuous_neg)
          (hν₂.comp continuous_neg) (neg_le_neg hv) zero_le_one
        rw [← globalDownBranch_of_le f₁ f₂ _ hv, ← globalDownBranch_of_le f₁ f₂ _ hv] at hle
        exact hle.not_gt (hanti zero_lt_one))

end GlobalTwoSidedBranches

end DuhemHysteresis
