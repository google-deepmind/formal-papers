module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Volterra Integral and Integro-Differential Equations: Basic Definitions

This module defines continuous solutions to nonlinear Volterra integral equations and nonlinear
Volterra integro-differential equations (VIDEs) on real Banach spaces, together with their basic
API and the Fundamental Theorem of Calculus equivalence between differential and integral forms on
compact intervals.

## Main definitions

- `PaperLib.MeasureTheory.IsVolterraIntegralSolOn`: continuous solutions of the nonlinear Volterra
  integral equation $y(t) = f(t) + \int_{t_0}^t K(t, s, y(s))\,ds$ on $I \subseteq \mathbb{R}$.
- `PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn`: continuous solutions of the nonlinear
  Volterra integro-differential initial-value problem
  $y'(t) = f(t, y(t)) + \int_{t_0}^t K(t, s, y(s))\,ds$ on $I \subseteq \mathbb{R}$ with
  $y(t_0) = y_0$.

## Main results

- `PaperLib.MeasureTheory.isVolterraIntegralSolOn_def`,
  `PaperLib.MeasureTheory.isVolterraIntegralSolOn_iff`,
  `PaperLib.MeasureTheory.IsVolterraIntegralSolOn.continuousOn`,
  `PaperLib.MeasureTheory.IsVolterraIntegralSolOn.apply_eq`,
  `PaperLib.MeasureTheory.IsVolterraIntegralSolOn.apply_initial`,
  `PaperLib.MeasureTheory.IsVolterraIntegralSolOn.congr`,
  `PaperLib.MeasureTheory.isVolterraIntegralSolOn_congr`,
  `PaperLib.MeasureTheory.IsVolterraIntegralSolOn.mono`: basic API for Volterra integral
  solutions.
- `PaperLib.MeasureTheory.isVolterraIntegroDiffSolOn_def`,
  `PaperLib.MeasureTheory.isVolterraIntegroDiffSolOn_iff`,
  `PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn.continuousOn`,
  `PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn.apply_initial`,
  `PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn.hasDerivWithinAt`,
  `PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn.hasDerivAt_of_mem_Ioo`,
  `PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn.congr`,
  `PaperLib.MeasureTheory.isVolterraIntegroDiffSolOn_congr`,
  `PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn.mono`: basic API for Volterra
  integro-differential solutions.
- `PaperLib.MeasureTheory.continuousOn_volterraIntegral_Icc`,
  `PaperLib.MeasureTheory.continuousOn_volterraIntegroDiffRHS_Icc`,
  `PaperLib.MeasureTheory.hasDerivWithinAt_volterraIntegroDiff_Icc`,
  `PaperLib.MeasureTheory.isVolterraIntegroDiffSolOn_iff_integral`: continuity of parametric
  Volterra integrals and equivalence between differential and integrated formulations on
  `Icc tmin tmax`.

## References

- G. Gripenberg, S. O. Londen, and O. Staffans, *Volterra Integral and Functional Equations*,
  Cambridge University Press, 1990, DOI `10.1017/cbo9780511662805`.
- H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, DOI `10.1017/cbo9780511543234`.
- J. A. Nohel, *Some problems in nonlinear Volterra integral equations*, Bull. Amer. Math. Soc.
  **68** (1962), 323–329, DOI `10.1090/s0002-9904-1962-10790-3`.
- S.-O. Londen, *On a nonlinear Volterra integral equation*, J. Differential Equations **14**
  (1973), 106–120, DOI `10.1016/0022-0396(73)90080-6`.
* Sachin Bhalekar, Jayvant Patade, *A Novel Third Order Numerical Method for Solving Volterra
  Integro-Differential Equations*, arXiv:1604.08863 (2016) (source licensed under CC BY 4.0).
-/

public section

open Function intervalIntegral MeasureTheory Set
open scoped Topology

namespace PaperLib.MeasureTheory

section BasicDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `y : ℝ → E` is a continuous solution of the nonlinear Volterra integral equation
`y t = f t + ∫ s in t₀..t, K t s (y s)` on `I : Set ℝ` if `y` is continuous on `I` and satisfies
this integral identity for every `t ∈ I`. -/
def IsVolterraIntegralSolOn (K : ℝ → ℝ → E → E) (f : ℝ → E) (t₀ : ℝ) (I : Set ℝ)
    (y : ℝ → E) : Prop :=
  ContinuousOn y I ∧ ∀ t ∈ I, y t = f t + ∫ s in t₀..t, K t s (y s)

/-- Definitional equality for `PaperLib.MeasureTheory.IsVolterraIntegralSolOn`. -/
theorem isVolterraIntegralSolOn_def (K : ℝ → ℝ → E → E) (f : ℝ → E) (t₀ : ℝ) (I : Set ℝ)
    (y : ℝ → E) :
    IsVolterraIntegralSolOn K f t₀ I y =
      (ContinuousOn y I ∧ ∀ t ∈ I, y t = f t + ∫ s in t₀..t, K t s (y s)) := by
  rfl

/-- Characterization of `PaperLib.MeasureTheory.IsVolterraIntegralSolOn`. -/
@[grind =]
theorem isVolterraIntegralSolOn_iff (K : ℝ → ℝ → E → E) (f : ℝ → E) (t₀ : ℝ) (I : Set ℝ)
    (y : ℝ → E) :
    IsVolterraIntegralSolOn K f t₀ I y ↔
      ContinuousOn y I ∧ ∀ t ∈ I, y t = f t + ∫ s in t₀..t, K t s (y s) := by
  exact Iff.rfl

/-- Continuity on `I` extracted from `PaperLib.MeasureTheory.IsVolterraIntegralSolOn`. -/
theorem IsVolterraIntegralSolOn.continuousOn {K : ℝ → ℝ → E → E} {f : ℝ → E} {t₀ : ℝ}
    {I : Set ℝ} {y : ℝ → E} (hy : IsVolterraIntegralSolOn K f t₀ I y) :
    ContinuousOn y I :=
  hy.1

/-- Pointwise integral identity extracted from `PaperLib.MeasureTheory.IsVolterraIntegralSolOn`. -/
theorem IsVolterraIntegralSolOn.apply_eq {K : ℝ → ℝ → E → E} {f : ℝ → E} {t₀ : ℝ}
    {I : Set ℝ} {y : ℝ → E} (hy : IsVolterraIntegralSolOn K f t₀ I y) {t : ℝ} (ht : t ∈ I) :
    y t = f t + ∫ s in t₀..t, K t s (y s) :=
  hy.2 t ht

/-- At the anchor point `t₀ ∈ I`, any solution of `IsVolterraIntegralSolOn` agrees with `f t₀`. -/
theorem IsVolterraIntegralSolOn.apply_initial {K : ℝ → ℝ → E → E} {f : ℝ → E} {t₀ : ℝ}
    {I : Set ℝ} {y : ℝ → E} (hy : IsVolterraIntegralSolOn K f t₀ I y) (ht₀ : t₀ ∈ I) :
    y t₀ = f t₀ := by
  simpa only [integral_same, add_zero] using hy.2 t₀ ht₀

/-- Congruence of `PaperLib.MeasureTheory.IsVolterraIntegralSolOn` under `EqOn` on an
order-connected domain `I` containing the anchor `t₀`. -/
theorem IsVolterraIntegralSolOn.congr {K : ℝ → ℝ → E → E} {f : ℝ → E} {t₀ : ℝ}
    {I : Set ℝ} {y₁ y₂ : ℝ → E} (ht₀ : t₀ ∈ I) (hI : I.OrdConnected)
    (hy : IsVolterraIntegralSolOn K f t₀ I y₁) (heq : EqOn y₁ y₂ I) :
    IsVolterraIntegralSolOn K f t₀ I y₂ := by
  refine ⟨hy.1.congr heq.symm, fun t ht ↦ ?_⟩
  rw [← heq ht, hy.2 t ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [heq (hI.uIcc_subset ht₀ ht hs)]

/-- Congruence equivalence for `PaperLib.MeasureTheory.IsVolterraIntegralSolOn` on an
order-connected domain `I` containing `t₀`. -/
theorem isVolterraIntegralSolOn_congr {K : ℝ → ℝ → E → E} {f : ℝ → E} {t₀ : ℝ}
    {I : Set ℝ} {y₁ y₂ : ℝ → E} (ht₀ : t₀ ∈ I) (hI : I.OrdConnected) (heq : EqOn y₁ y₂ I) :
    IsVolterraIntegralSolOn K f t₀ I y₁ ↔ IsVolterraIntegralSolOn K f t₀ I y₂ :=
  ⟨fun h ↦ h.congr ht₀ hI heq, fun h ↦ h.congr ht₀ hI heq.symm⟩

/-- Restriction of a Volterra integral solution to a subset `J ⊆ I`. -/
theorem IsVolterraIntegralSolOn.mono {K : ℝ → ℝ → E → E} {f : ℝ → E} {t₀ : ℝ}
    {I J : Set ℝ} {y : ℝ → E} (hy : IsVolterraIntegralSolOn K f t₀ I y) (hJI : J ⊆ I) :
    IsVolterraIntegralSolOn K f t₀ J y :=
  ⟨hy.1.mono hJI, fun t ht ↦ hy.2 t (hJI ht)⟩

/-- A function `y : ℝ → E` is a solution of the nonlinear Volterra integro-differential
initial-value problem `y'(t) = f t (y t) + ∫ s in t₀..t, K t s (y s)`, `y t₀ = y₀` on
`I : Set ℝ` if `y` is continuous on `I`, `y t₀ = y₀`, and `y` has derivative within `I` equal to
the right-hand side at every `t ∈ I`. -/
def IsVolterraIntegroDiffSolOn (f : ℝ → E → E) (K : ℝ → ℝ → E → E) (t₀ : ℝ) (y₀ : E)
    (I : Set ℝ) (y : ℝ → E) : Prop :=
  ContinuousOn y I ∧ y t₀ = y₀ ∧
    ∀ t ∈ I, HasDerivWithinAt y (f t (y t) + ∫ s in t₀..t, K t s (y s)) I t

/-- Definitional equality for `PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn`. -/
theorem isVolterraIntegroDiffSolOn_def (f : ℝ → E → E) (K : ℝ → ℝ → E → E) (t₀ : ℝ) (y₀ : E)
    (I : Set ℝ) (y : ℝ → E) :
    IsVolterraIntegroDiffSolOn f K t₀ y₀ I y =
      (ContinuousOn y I ∧ y t₀ = y₀ ∧
        ∀ t ∈ I, HasDerivWithinAt y (f t (y t) + ∫ s in t₀..t, K t s (y s)) I t) := by
  rfl

/-- Characterization of `PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn`. -/
@[grind =]
theorem isVolterraIntegroDiffSolOn_iff (f : ℝ → E → E) (K : ℝ → ℝ → E → E) (t₀ : ℝ) (y₀ : E)
    (I : Set ℝ) (y : ℝ → E) :
    IsVolterraIntegroDiffSolOn f K t₀ y₀ I y ↔
      ContinuousOn y I ∧ y t₀ = y₀ ∧
        ∀ t ∈ I, HasDerivWithinAt y (f t (y t) + ∫ s in t₀..t, K t s (y s)) I t := by
  exact Iff.rfl

/-- Continuity on `I` extracted from `PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn`. -/
theorem IsVolterraIntegroDiffSolOn.continuousOn {f : ℝ → E → E} {K : ℝ → ℝ → E → E}
    {t₀ : ℝ} {y₀ : E} {I : Set ℝ} {y : ℝ → E}
    (hy : IsVolterraIntegroDiffSolOn f K t₀ y₀ I y) :
    ContinuousOn y I :=
  hy.1

/-- Initial condition extracted from `PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn`. -/
theorem IsVolterraIntegroDiffSolOn.apply_initial {f : ℝ → E → E} {K : ℝ → ℝ → E → E}
    {t₀ : ℝ} {y₀ : E} {I : Set ℝ} {y : ℝ → E}
    (hy : IsVolterraIntegroDiffSolOn f K t₀ y₀ I y) :
    y t₀ = y₀ :=
  hy.2.1

/-- Pointwise derivative within `I` extracted from
`PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn`. -/
theorem IsVolterraIntegroDiffSolOn.hasDerivWithinAt {f : ℝ → E → E} {K : ℝ → ℝ → E → E}
    {t₀ : ℝ} {y₀ : E} {I : Set ℝ} {y : ℝ → E}
    (hy : IsVolterraIntegroDiffSolOn f K t₀ y₀ I y) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt y (f t (y t) + ∫ s in t₀..t, K t s (y s)) I t :=
  hy.2.2 t ht

/-- On an open interval `Ioo tmin tmax`, any `IsVolterraIntegroDiffSolOn` solution on
`Icc tmin tmax` has an ordinary two-sided derivative. -/
theorem IsVolterraIntegroDiffSolOn.hasDerivAt_of_mem_Ioo {f : ℝ → E → E} {K : ℝ → ℝ → E → E}
    {t₀ tmin tmax : ℝ} {y₀ : E} {y : ℝ → E}
    (hy : IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y) {t : ℝ}
    (ht : t ∈ Ioo tmin tmax) :
    HasDerivAt y (f t (y t) + ∫ s in t₀..t, K t s (y s)) t :=
  (hy.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Congruence of `PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn` under `EqOn` on an
order-connected domain `I` containing the initial time `t₀`. -/
theorem IsVolterraIntegroDiffSolOn.congr {f : ℝ → E → E} {K : ℝ → ℝ → E → E} {t₀ : ℝ}
    {y₀ : E} {I : Set ℝ} {y₁ y₂ : ℝ → E} (ht₀ : t₀ ∈ I) (hI : I.OrdConnected)
    (hy : IsVolterraIntegroDiffSolOn f K t₀ y₀ I y₁) (heq : EqOn y₁ y₂ I) :
    IsVolterraIntegroDiffSolOn f K t₀ y₀ I y₂ := by
  refine ⟨hy.1.congr heq.symm, ?_, fun t ht ↦ ?_⟩
  · rw [← heq ht₀, hy.2.1]
  · have hderiv := (hy.2.2 t ht).congr (fun s hs ↦ (heq hs).symm) (heq ht).symm
    have hrhs : f t (y₁ t) + ∫ s in t₀..t, K t s (y₁ s) =
        f t (y₂ t) + ∫ s in t₀..t, K t s (y₂ s) := by
      rw [heq ht]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [heq (hI.uIcc_subset ht₀ ht hs)]
    rwa [hrhs] at hderiv

/-- Congruence equivalence for `PaperLib.MeasureTheory.IsVolterraIntegroDiffSolOn` on an
order-connected domain `I` containing `t₀`. -/
theorem isVolterraIntegroDiffSolOn_congr {f : ℝ → E → E} {K : ℝ → ℝ → E → E} {t₀ : ℝ}
    {y₀ : E} {I : Set ℝ} {y₁ y₂ : ℝ → E} (ht₀ : t₀ ∈ I) (hI : I.OrdConnected)
    (heq : EqOn y₁ y₂ I) :
    IsVolterraIntegroDiffSolOn f K t₀ y₀ I y₁ ↔ IsVolterraIntegroDiffSolOn f K t₀ y₀ I y₂ :=
  ⟨fun h ↦ h.congr ht₀ hI heq, fun h ↦ h.congr ht₀ hI heq.symm⟩

/-- Restriction of a Volterra integro-differential solution to a subset `J ⊆ I`. -/
theorem IsVolterraIntegroDiffSolOn.mono {f : ℝ → E → E} {K : ℝ → ℝ → E → E} {t₀ : ℝ}
    {y₀ : E} {I J : Set ℝ} {y : ℝ → E}
    (hy : IsVolterraIntegroDiffSolOn f K t₀ y₀ I y) (hJI : J ⊆ I) :
    IsVolterraIntegroDiffSolOn f K t₀ y₀ J y :=
  ⟨hy.1.mono hJI, hy.2.1, fun t ht ↦ (hy.2.2 t (hJI ht)).mono hJI⟩

end BasicDefs

section CompactIntervalEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuity of the parameter-dependent nonlinear Volterra integral
`τ ↦ ∫ s in t₀..τ, K τ s (y s)` on `Icc tmin tmax` when `K` is jointly continuous on
`(Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ u` and `y` is continuous on `Icc tmin tmax` taking values in
`u`. -/
theorem continuousOn_volterraIntegral_Icc {K : ℝ → ℝ → E → E} {u : Set E}
    {t₀ tmin tmax : ℝ} {y : ℝ → E} (ht₀ : t₀ ∈ Icc tmin tmax)
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ u))
    (hy : ContinuousOn y (Icc tmin tmax)) (hy_mem : ∀ t ∈ Icc tmin tmax, y t ∈ u) :
    ContinuousOn (fun τ ↦ ∫ s in t₀..τ, K τ s (y s)) (Icc tmin tmax) := by
  have hle : tmin ≤ tmax := ht₀.1.trans ht₀.2
  let proj : ℝ → Icc tmin tmax := Set.projIcc tmin tmax hle
  let yext : ℝ → E := fun s ↦ y (proj s)
  have hyext_cont : Continuous yext :=
    (continuousOn_iff_continuous_domRestrict.mp hy).comp continuous_projIcc
  let G : ℝ → ℝ → E := fun τ s ↦ K (proj τ) (proj s) (yext s)
  have hG_map : Continuous (fun p : ℝ × ℝ ↦ (((proj p.1 : ℝ), (proj p.2 : ℝ)), yext p.2)) :=
    ((continuous_subtypeVal.comp continuous_projIcc).comp continuous_fst).prodMk
      ((continuous_subtypeVal.comp continuous_projIcc).comp continuous_snd) |>.prodMk
      (hyext_cont.comp continuous_snd)
  have hG_cont : Continuous G.uncurry := by
    refine hK.comp_continuous hG_map fun p ↦ ?_
    exact ⟨⟨(proj p.1).property, (proj p.2).property⟩, hy_mem _ (proj p.2).property⟩
  have hprim : Continuous (fun τ : ℝ ↦ ∫ s in t₀..τ, G τ s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG_cont continuous_id
  refine hprim.continuousOn.congr fun τ hτ ↦ ?_
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hsI : s ∈ Icc tmin tmax := uIcc_subset_Icc ht₀ hτ hs
  simp [G, yext, proj, Set.projIcc_of_mem hle hτ, Set.projIcc_of_mem hle hsI]

omit [NormedSpace ℝ E] in
private lemma continuousOn_comp_Icc {f : ℝ → E → E} {u : Set E} {tmin tmax : ℝ} {y : ℝ → E}
    (hf : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ u))
    (hy : ContinuousOn y (Icc tmin tmax)) (hy_mem : ∀ t ∈ Icc tmin tmax, y t ∈ u) :
    ContinuousOn (fun τ ↦ f τ (y τ)) (Icc tmin tmax) :=
  hf.comp (continuousOn_id.prodMk hy) fun t ht ↦ ⟨ht, hy_mem t ht⟩

/-- Continuity of the full VIDE right-hand side `τ ↦ f τ (y τ) + ∫ s in t₀..τ, K τ s (y s)` on
`Icc tmin tmax`. -/
theorem continuousOn_volterraIntegroDiffRHS_Icc {f : ℝ → E → E} {K : ℝ → ℝ → E → E}
    {u : Set E} {t₀ tmin tmax : ℝ} {y : ℝ → E} (ht₀ : t₀ ∈ Icc tmin tmax)
    (hf : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ u))
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ u))
    (hy : ContinuousOn y (Icc tmin tmax)) (hy_mem : ∀ t ∈ Icc tmin tmax, y t ∈ u) :
    ContinuousOn (fun τ ↦ f τ (y τ) + ∫ s in t₀..τ, K τ s (y s)) (Icc tmin tmax) :=
  (continuousOn_comp_Icc hf hy hy_mem).add (continuousOn_volterraIntegral_Icc ht₀ hK hy hy_mem)

variable [CompleteSpace E]

/-- Fundamental Theorem of Calculus Part 1 on `Icc tmin tmax` for the integrated nonlinear Volterra
integro-differential operator. -/
theorem hasDerivWithinAt_volterraIntegroDiff_Icc {f : ℝ → E → E} {K : ℝ → ℝ → E → E}
    {u : Set E} {t₀ tmin tmax : ℝ} {y₀ : E} {y : ℝ → E} (ht₀ : t₀ ∈ Icc tmin tmax)
    (hf : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ u))
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ u))
    (hy : ContinuousOn y (Icc tmin tmax)) (hy_mem : ∀ t ∈ Icc tmin tmax, y t ∈ u)
    {t : ℝ} (ht : t ∈ Icc tmin tmax) :
    HasDerivWithinAt
      (fun r ↦ y₀ + ∫ τ in t₀..r, (f τ (y τ) + ∫ s in t₀..τ, K τ s (y s)))
      (f t (y t) + ∫ s in t₀..t, K t s (y s)) (Icc tmin tmax) t := by
  have hrhs := continuousOn_volterraIntegroDiffRHS_Icc ht₀ hf hK hy hy_mem
  have : Fact (t ∈ Icc tmin tmax) := ⟨ht⟩
  refine HasDerivWithinAt.const_add y₀ ?_
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hrhs.mono (uIcc_subset_Icc ht₀ ht)).intervalIntegrable)
    (hrhs.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hrhs t ht)

/-- **Integral equivalence for nonlinear VIDEs on compact intervals**: when `f` is continuous on
`Icc tmin tmax ×ˢ u`, `K` is continuous on `(Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ u`,
`t₀ ∈ Icc tmin tmax`, and `y` stays in `u` on `Icc tmin tmax`, `y` solves the Volterra
problem on `Icc tmin tmax` if and only if `y` is continuous on `Icc tmin tmax` and satisfies
`y t = y₀ + ∫ τ in t₀..t, (f τ (y τ) + ∫ s in t₀..τ, K τ s (y s))` for every `t ∈ Icc tmin tmax`. -/
theorem isVolterraIntegroDiffSolOn_iff_integral {f : ℝ → E → E} {K : ℝ → ℝ → E → E}
    {u : Set E} {t₀ tmin tmax : ℝ} {y₀ : E} {y : ℝ → E} (ht₀ : t₀ ∈ Icc tmin tmax)
    (hf : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ u))
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × E ↦ K p.1.1 p.1.2 p.2)
      ((Icc tmin tmax ×ˢ Icc tmin tmax) ×ˢ u))
    (hy_mem : ∀ t ∈ Icc tmin tmax, y t ∈ u) :
    IsVolterraIntegroDiffSolOn f K t₀ y₀ (Icc tmin tmax) y ↔
      ContinuousOn y (Icc tmin tmax) ∧
        ∀ t ∈ Icc tmin tmax,
          y t = y₀ + ∫ τ in t₀..t, (f τ (y τ) + ∫ s in t₀..τ, K τ s (y s)) := by
  constructor
  · intro hy
    refine ⟨hy.continuousOn, fun t ht ↦ ?_⟩
    have hrhs := continuousOn_volterraIntegroDiffRHS_Icc ht₀ hf hK hy.continuousOn hy_mem
    have hsub : uIcc t₀ t ⊆ Icc tmin tmax := uIcc_subset_Icc ht₀ ht
    have hint : ∫ τ in t₀..t, (f τ (y τ) + ∫ s in t₀..τ, K τ s (y s)) = y t - y t₀ := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (hy.continuousOn.mono hsub)
        (fun τ hτ ↦ ?_) ((hrhs.mono hsub).intervalIntegrable)
      have hτ_int : τ ∈ Ioo tmin tmax := by
        have hτ' : τ ∈ uIcc t₀ t := Ioo_subset_Icc_self hτ
        rw [uIcc] at hτ'
        have hmin : tmin ≤ min t₀ t := le_min ht₀.1 ht.1
        have hmax : max t₀ t ≤ tmax := max_le ht₀.2 ht.2
        exact ⟨hmin.trans_lt hτ.1, hτ.2.trans_le hmax⟩
      exact (hy.hasDerivAt_of_mem_Ioo hτ_int).hasDerivWithinAt
    rw [hint, hy.apply_initial, add_sub_cancel]
  · rintro ⟨hy_cont, hy_eq⟩
    refine ⟨hy_cont, ?_, fun t ht ↦ ?_⟩
    · simpa only [integral_same, add_zero] using hy_eq t₀ ht₀
    · exact (hasDerivWithinAt_volterraIntegroDiff_Icc ht₀ hf hK hy_cont hy_mem ht).congr
        hy_eq (hy_eq t ht)

end CompactIntervalEquiv

end PaperLib.MeasureTheory
