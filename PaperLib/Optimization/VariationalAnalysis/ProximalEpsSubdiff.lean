/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential
public import PaperLib.Optimization.Nonconvex.WeaklyConvex

import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.GradientFlow.MoreauYosida.Convex

/-!
# Extended-Real Weak Convexity, Proximal $\varepsilon$-Subdifferentials, and Inexact Resolvents

Extended-real $\rho$-weak convexity (`IsWeaklyConvexEReal`), the class $\Gamma_\rho(E)$ of proper
lower-semicontinuous $\rho$-weakly convex functionals (`IsGammaRho`), global proximal
$\varepsilon$-subdifferentials (`proxEpsSubdiff`), $\varepsilon$-solutions (`IsEpsSolution`),
$\varepsilon$-proximal operators (`epsProxSet`), $C$-$\varepsilon$-criticality (`IsEpsCritical`),
the effective-domain identity for $\partial^\varepsilon_{\rho/2} h$ when $\varepsilon > 0$, and the
Brøndsted–Rockafellar perturbation inclusion for $\varepsilon$-proximal points.

## Main declarations

* `VariationalAnalysis.IsWeaklyConvexEReal`: global extended-real $\rho$-weak convexity on a real
  seminormed space, with `isWeaklyConvexEReal_def`, `isWeaklyConvexEReal_iff`, monotonicity,
  additivity, nonnegative scaling, quadratic-shift epigraph characterization
  (`isWeaklyConvexEReal_iff_convex_epigraph_add`), bridge to `TauCeti.GeodesicallyConvex`, and
  lifts from `PaperLib.Optimization.IsWeaklyConvexOn` and `TauCeti.HasLipschitzGrad`.
* `VariationalAnalysis.IsGammaRho`: proper lower-semicontinuous $\rho$-weakly convex extended-real
  functionals $\Gamma_\rho(E)$, with `isGammaRho_def`, `isGammaRho_iff`, projections,
  quadratic-shift regularity, and perturbation by weakly convex or smooth real functions.
* `VariationalAnalysis.proxEpsSubdiff`: global proximal $\varepsilon$-subdifferential
  $\partial^\varepsilon_C h(x_0)$, closedness, convexity, monotonicity in $\varepsilon$ and $C$,
  identification `proxEpsSubdiff_zero_eq_strongSubdifferential` with
  `TauCeti.strongSubdifferential (-2 * C)`, effective-domain identity
  `setOf_proxEpsSubdiff_nonempty_eq`, and smooth-gradient lower bounds.
* `VariationalAnalysis.IsEpsSolution`, `VariationalAnalysis.epsProxSet`, and
  `VariationalAnalysis.IsEpsCritical`: $\varepsilon$-minimizers, $\varepsilon$-proximal sets
  (reducing at $\varepsilon = 0$ to `TauCeti.moreauYosidaResolvent`), and
  $C$-$\varepsilon$-critical points.
* `VariationalAnalysis.exists_mem_proxEpsSubdiff_of_mem_epsProxSet` and
  `VariationalAnalysis.smul_sub_mem_proxEpsSubdiff_zero_of_mem_epsProxSet`: perturbation inclusion
  for $\varepsilon$-proximal points of $\Gamma_\rho(E)$ functionals, and exact subgradient
  characterization at $\varepsilon = 0$.
* `VariationalAnalysis.isGammaRho_abs_mul_sub`,
  `VariationalAnalysis.not_isWeaklyConvexEReal_abs_mul_sub_of_lt`,
  `VariationalAnalysis.isEpsCritical_abs_mul_sub`,
  `VariationalAnalysis.isGammaRho_neg_half_norm_sq`, and
  `VariationalAnalysis.not_isGammaRho_neg_half_norm_sq_of_lt`: non-vacuity and sharpness witnesses.

## References

* Ewa Bednarczuk, Giovanni Bruccola, Gabriele Scrivanti, The Hung Tran, *Forward-Backward
  algorithms for weakly convex problems*, arXiv:2303.14021 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Extended-real weak convexity and `IsGammaRho` -/

section WeakConvexityERealDefs

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ ρ' ρ₁ ρ₂ c : ℝ} {h h₁ h₂ : E → EReal}

/-- Extended-real *$\rho$-weak convexity* of `h : E → EReal`: `0 ≤ ρ` and for all `x, y : E` and
nonnegative weights `a + b = 1`,
`h (a • x + b • y) ≤ a * h x + b * h y + a * b * (ρ / 2) * ‖x - y‖ ^ 2`. -/
@[expose] def IsWeaklyConvexEReal (ρ : ℝ) (h : E → EReal) : Prop :=
  0 ≤ ρ ∧ ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    h (a • x + b • y) ≤
      (a : EReal) * h x + (b : EReal) * h y + ((a * b * (ρ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal)

/-- Definitional equality for `VariationalAnalysis.IsWeaklyConvexEReal`. -/
theorem isWeaklyConvexEReal_def (ρ : ℝ) (h : E → EReal) :
    IsWeaklyConvexEReal ρ h =
      (0 ≤ ρ ∧ ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        h (a • x + b • y) ≤
          (a : EReal) * h x + (b : EReal) * h y +
            ((a * b * (ρ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal)) := rfl

/-- Characterization of `VariationalAnalysis.IsWeaklyConvexEReal`. -/
theorem isWeaklyConvexEReal_iff :
    IsWeaklyConvexEReal ρ h ↔
      0 ≤ ρ ∧ ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        h (a • x + b • y) ≤
          (a : EReal) * h x + (b : EReal) * h y +
            ((a * b * (ρ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) := Iff.rfl

/-- The weak-convexity modulus `ρ` in `IsWeaklyConvexEReal ρ h` is nonnegative. -/
theorem IsWeaklyConvexEReal.nonneg (hwc : IsWeaklyConvexEReal ρ h) : 0 ≤ ρ := hwc.1

/-- Monotonicity of `IsWeaklyConvexEReal` in the weak-convexity modulus `ρ ≤ ρ'`. -/
theorem IsWeaklyConvexEReal.mono (hwc : IsWeaklyConvexEReal ρ h) (hρ : ρ ≤ ρ') :
    IsWeaklyConvexEReal ρ' h := by
  refine ⟨hwc.nonneg.trans hρ, fun x y a b ha hb hab ↦ (hwc.2 x y a b ha hb hab).trans ?_⟩
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
  have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  nlinarith

private lemma coe_mul_add_coe_mul_add_eq_top {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u v : EReal} (hu : u ≠ ⊥) (hv : v ≠ ⊥) (htop : u = ⊤ ∨ v = ⊤) :
    (a : EReal) * u + (b : EReal) * v + (r : EReal) = ⊤ := by
  rw [EReal.coe_mul_add_coe_mul_eq_top ha hb hu hv htop,
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

/-- Adding two extended-real weakly convex functions that never take `⊥` adds their moduli. -/
theorem IsWeaklyConvexEReal.add (hwc₁ : IsWeaklyConvexEReal ρ₁ h₁)
    (hwc₂ : IsWeaklyConvexEReal ρ₂ h₂) (hbot₁ : ∀ z, h₁ z ≠ ⊥) (hbot₂ : ∀ z, h₂ z ≠ ⊥) :
    IsWeaklyConvexEReal (ρ₁ + ρ₂) (h₁ + h₂) := by
  refine ⟨add_nonneg hwc₁.nonneg hwc₂.nonneg, fun x y a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp only [zero_smul, zero_add, one_smul, EReal.coe_zero, zero_mul, EReal.coe_one, one_mul,
      add_zero, le_refl]
  rcases hb.eq_or_lt with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp only [zero_smul, add_zero, one_smul, EReal.coe_zero, zero_mul, mul_zero, EReal.coe_one,
      one_mul, le_refl]
  have hx_bot : (h₁ + h₂) x ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hbot₁ x, hbot₂ x⟩
  have hy_bot : (h₁ + h₂) y ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hbot₁ y, hbot₂ y⟩
  by_cases hsum_top : (h₁ + h₂) x = ⊤ ∨ (h₁ + h₂) y = ⊤
  · rw [coe_mul_add_coe_mul_add_eq_top ha_pos hb_pos hx_bot hy_bot hsum_top]
    exact le_top
  push Not at hsum_top
  obtain ⟨h1x, h2x⟩ := (EReal.add_ne_top_iff_ne_top₂ (hbot₁ x) (hbot₂ x)).1 hsum_top.1
  obtain ⟨h1y, h2y⟩ := (EReal.add_ne_top_iff_ne_top₂ (hbot₁ y) (hbot₂ y)).1 hsum_top.2
  have step1 := hwc₁.2 x y a b ha_pos.le hb_pos.le hab
  have step2 := hwc₂.2 x y a b ha_pos.le hb_pos.le hab
  rw [← EReal.coe_toReal h1x (hbot₁ x), ← EReal.coe_toReal h1y (hbot₁ y),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add] at step1
  rw [← EReal.coe_toReal h2x (hbot₂ x), ← EReal.coe_toReal h2y (hbot₂ y),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add] at step2
  simp only [Pi.add_apply]
  rw [← EReal.coe_toReal h1x (hbot₁ x), ← EReal.coe_toReal h1y (hbot₁ y),
    ← EReal.coe_toReal h2x (hbot₂ x), ← EReal.coe_toReal h2y (hbot₂ y)]
  refine (add_le_add step1 step2).trans_eq ?_
  norm_cast
  ring

/-- Nonnegative scalar multiplication scales the modulus of `IsWeaklyConvexEReal`. -/
theorem IsWeaklyConvexEReal.smul (hwc : IsWeaklyConvexEReal ρ h) (hc : 0 ≤ c) :
    IsWeaklyConvexEReal (c * ρ) (fun z ↦ (c : EReal) * h z) := by
  refine ⟨mul_nonneg hc hwc.nonneg, fun x y a b ha hb hab ↦ ?_⟩
  have hstep := mul_le_mul_of_nonneg_left (hwc.2 x y a b ha hb hab) (EReal.coe_nonneg.2 hc)
  have hsub := EReal.coe_mul_coe_mul_add_coe_mul_sub (h x) (h y) hc a b
    (-(a * b * (ρ / 2) * ‖x - y‖ ^ 2))
  rw [sub_eq_add_neg (b := ((-(a * b * (ρ / 2) * ‖x - y‖ ^ 2) : ℝ) : EReal)),
    sub_eq_add_neg (b := ((c * -(a * b * (ρ / 2) * ‖x - y‖ ^ 2) : ℝ) : EReal)),
    mul_neg, EReal.coe_neg, EReal.coe_neg, neg_neg, neg_neg] at hsub
  refine hstep.trans_eq (hsub.trans ?_)
  congr 2
  ring

/-- The class $\Gamma_\rho(E)$ of proper, lower-semicontinuous, $\rho$-weakly convex extended-real
functionals `h : E → EReal`. -/
@[expose] def IsGammaRho (ρ : ℝ) (h : E → EReal) : Prop :=
  TauCeti.IsProper h ∧ LowerSemicontinuous h ∧ IsWeaklyConvexEReal ρ h

/-- Definitional equality for `VariationalAnalysis.IsGammaRho`. -/
theorem isGammaRho_def (ρ : ℝ) (h : E → EReal) :
    IsGammaRho ρ h =
      (TauCeti.IsProper h ∧ LowerSemicontinuous h ∧ IsWeaklyConvexEReal ρ h) := rfl

/-- Characterization of `VariationalAnalysis.IsGammaRho`. -/
theorem isGammaRho_iff :
    IsGammaRho ρ h ↔
      TauCeti.IsProper h ∧ LowerSemicontinuous h ∧ IsWeaklyConvexEReal ρ h := Iff.rfl

namespace IsGammaRho

/-- Properness projection from `IsGammaRho`. -/
theorem isProper (hh : IsGammaRho ρ h) : TauCeti.IsProper h := hh.1

/-- Lower semicontinuity projection from `IsGammaRho`. -/
theorem lowerSemicontinuous (hh : IsGammaRho ρ h) : LowerSemicontinuous h := hh.2.1

/-- Extended-real weak convexity projection from `IsGammaRho`. -/
theorem isWeaklyConvexEReal (hh : IsGammaRho ρ h) : IsWeaklyConvexEReal ρ h := hh.2.2

/-- Nonnegativity of the weak-convexity modulus in `IsGammaRho`. -/
theorem nonneg (hh : IsGammaRho ρ h) : 0 ≤ ρ := hh.isWeaklyConvexEReal.nonneg

/-- Monotonicity of `IsGammaRho` in the weak-convexity modulus `ρ ≤ ρ'`. -/
theorem mono (hh : IsGammaRho ρ h) (hρ : ρ ≤ ρ') : IsGammaRho ρ' h :=
  ⟨hh.isProper, hh.lowerSemicontinuous, hh.isWeaklyConvexEReal.mono hρ⟩

/-- The quadratically shifted energy `z ↦ h z + (ρ / 2) * ‖z‖ ^ 2` of `h ∈ Γ_ρ(E)` is lower
semicontinuous. -/
theorem add_quad_lowerSemicontinuous (hh : IsGammaRho ρ h) :
    LowerSemicontinuous (fun z : E ↦ h z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) := by
  have hcont : Continuous (fun z : E ↦ ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp ((continuous_norm.pow 2).const_mul (ρ / 2))
  exact hh.lowerSemicontinuous.add' hcont.lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

end IsGammaRho

end WeakConvexityERealDefs

section WeakConvexityERealInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ L : ℝ} {h : E → EReal}

private lemma norm_convex_combo_sq (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
  ring

/-- Equivalence between `IsWeaklyConvexEReal ρ h` (with `∀ z, h z ≠ ⊥`) and `0 ≤ ρ` together with
convexity of the real epigraph of `z ↦ h z + (ρ / 2) * ‖z‖ ^ 2` on a real inner product space. -/
theorem isWeaklyConvexEReal_iff_convex_epigraph_add (hbot : ∀ z, h z ≠ ⊥) :
    IsWeaklyConvexEReal ρ h ↔
      0 ≤ ρ ∧ Convex ℝ {p : E × ℝ | h p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
  constructor
  · intro hwc
    refine ⟨hwc.nonneg, fun ⟨x, rx⟩ hx ⟨y, ry⟩ hy a b ha hb hab ↦ ?_⟩
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    have hxt : h x ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.top_add_coe] at hx; exact not_le_of_gt (EReal.coe_lt_top rx) hx
    have hyt : h y ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.top_add_coe] at hy; exact not_le_of_gt (EReal.coe_lt_top ry) hy
    rw [← EReal.coe_toReal hxt (hbot x), ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
    rw [← EReal.coe_toReal hyt (hbot y), ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
    have hstep := hwc.2 x y a b ha hb hab
    rw [← EReal.coe_toReal hxt (hbot x), ← EReal.coe_toReal hyt (hbot y),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add] at hstep
    have hzt : h (a • x + b • y) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hstep
    rw [← EReal.coe_toReal hzt (hbot _), EReal.coe_le_coe_iff] at hstep
    rw [← EReal.coe_toReal hzt (hbot _), ← EReal.coe_add, EReal.coe_le_coe_iff,
      norm_convex_combo_sq x y ha hb hab]
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  · rintro ⟨hρ, hconv⟩
    refine ⟨hρ, fun x y a b ha hb hab ↦ ?_⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      simp only [zero_smul, zero_add, one_smul, EReal.coe_zero, zero_mul, EReal.coe_one, one_mul,
        add_zero, le_refl]
    rcases hb.eq_or_lt with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      simp only [zero_smul, add_zero, one_smul, EReal.coe_zero, zero_mul, mul_zero, EReal.coe_one,
        one_mul, le_refl]
    by_cases htop : h x = ⊤ ∨ h y = ⊤
    · rw [coe_mul_add_coe_mul_add_eq_top ha_pos hb_pos (hbot x) (hbot y) htop]
      exact le_top
    push Not at htop
    have hx_epi : (x, (h x).toReal + ρ / 2 * ‖x‖ ^ 2) ∈
        {p : E × ℝ | h p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
      rw [mem_ofPred_eq]; dsimp only
      conv_lhs => rw [← EReal.coe_toReal htop.1 (hbot x), ← EReal.coe_add]
    have hy_epi : (y, (h y).toReal + ρ / 2 * ‖y‖ ^ 2) ∈
        {p : E × ℝ | h p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
      rw [mem_ofPred_eq]; dsimp only
      conv_lhs => rw [← EReal.coe_toReal htop.2 (hbot y), ← EReal.coe_add]
    have hz_epi := hconv hx_epi hy_epi ha_pos.le hb_pos.le hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hz_epi
    have hzt : h (a • x + b • y) ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.top_add_coe] at hz_epi; exact not_le_of_gt (EReal.coe_lt_top _) hz_epi
    rw [← EReal.coe_toReal hzt (hbot _), ← EReal.coe_add, EReal.coe_le_coe_iff,
      norm_convex_combo_sq x y ha_pos.le hb_pos.le hab] at hz_epi
    rw [← EReal.coe_toReal hzt (hbot _), ← EReal.coe_toReal htop.1 (hbot x),
      ← EReal.coe_toReal htop.2 (hbot y), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- Forward epigraph convexity from `IsWeaklyConvexEReal` when `∀ z, h z ≠ ⊥`. -/
theorem IsWeaklyConvexEReal.convex_epigraph_add (hwc : IsWeaklyConvexEReal ρ h)
    (hbot : ∀ z, h z ≠ ⊥) :
    Convex ℝ {p : E × ℝ | h p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} :=
  ((isWeaklyConvexEReal_iff_convex_epigraph_add hbot).1 hwc).2

/-- Bridge from `IsWeaklyConvexEReal ρ h` (with `∀ z, h z ≠ ⊥`) to
`TauCeti.GeodesicallyConvex (-ρ) h`. -/
theorem IsWeaklyConvexEReal.geodesicallyConvex (hwc : IsWeaklyConvexEReal ρ h)
    (hbot : ∀ z, h z ≠ ⊥) : TauCeti.GeodesicallyConvex (-ρ) h := by
  rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub hbot]
  have heq : {p : E × ℝ | h p.1 - ((-ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
      {p : E × ℝ | h p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    ext p
    simp only [mem_ofPred_eq, sub_eq_add_neg, ← EReal.coe_neg]
    ring_nf
  rw [heq]
  exact hwc.convex_epigraph_add hbot

/-- Lifting global `PaperLib.Optimization.IsWeaklyConvexOn ρ f Set.univ` to `IsWeaklyConvexEReal`.
-/
theorem isWeaklyConvexEReal_of_isWeaklyConvexOn {f : E → ℝ}
    (hf : PaperLib.Optimization.IsWeaklyConvexOn ρ f univ) :
    IsWeaklyConvexEReal ρ (fun x ↦ (f x : EReal)) := by
  refine (isWeaklyConvexEReal_iff_convex_epigraph_add (fun _ ↦ EReal.coe_ne_bot _)).2
    ⟨hf.nonneg, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hconv := hf.convexOn.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hconv
  nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

/-- An `L`-smooth function `f` with `TauCeti.HasLipschitzGrad L f g` lifts to
`IsWeaklyConvexEReal L (fun x ↦ (f x : EReal))`. -/
theorem isWeaklyConvexEReal_of_hasLipschitzGrad {f : E → ℝ} {g : E → E}
    (hfg : TauCeti.HasLipschitzGrad L f g) :
    IsWeaklyConvexEReal L (fun x ↦ (f x : EReal)) :=
  isWeaklyConvexEReal_of_isWeaklyConvexOn
    ((PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2 hfg).isWeaklyConvexOn
      convex_univ)

namespace IsGammaRho

/-- Bridge from `IsGammaRho ρ h` to `TauCeti.GeodesicallyConvex (-ρ) h`. -/
theorem geodesicallyConvex (hh : IsGammaRho ρ h) : TauCeti.GeodesicallyConvex (-ρ) h :=
  hh.isWeaklyConvexEReal.geodesicallyConvex hh.isProper.ne_bot

/-- Convexity of the real epigraph of `z ↦ h z + (ρ / 2) * ‖z‖ ^ 2` for `h ∈ Γ_ρ(E)`. -/
theorem add_quad_convex_epigraph (hh : IsGammaRho ρ h) :
    Convex ℝ {p : E × ℝ | h p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} :=
  hh.isWeaklyConvexEReal.convex_epigraph_add hh.isProper.ne_bot

omit [InnerProductSpace ℝ E] in
private lemma lowerSemicontinuous_coe_of_lowerSemicontinuous {f : E → ℝ}
    (hf : LowerSemicontinuous f) : LowerSemicontinuous (fun z : E ↦ (f z : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  induction y with
  | bot =>
    have hbot : (fun z : E ↦ (f z : EReal)) ⁻¹' Ioi ⊥ = univ := by
      ext z; simp [EReal.bot_lt_coe]
    exact hbot ▸ isOpen_univ
  | top =>
    have htop : (fun z : E ↦ (f z : EReal)) ⁻¹' Ioi ⊤ = ∅ := by
      ext z; simp
    exact htop ▸ isOpen_empty
  | coe r =>
    have hcoe : (fun z : E ↦ (f z : EReal)) ⁻¹' Ioi (r : EReal) = f ⁻¹' Ioi r := by
      ext z; simp [EReal.coe_lt_coe_iff]
    exact hcoe ▸ hf.isOpen_preimage r

/-- Perturbing `h ∈ Γ_ρ(E)` by a lower-semicontinuous `ρf`-weakly convex real function `f` yields
an element of `Γ_{ρ + ρf}(E)`. -/
theorem add_coe_of_isWeaklyConvex (hh : IsGammaRho ρ h) {ρf : ℝ} {f : E → ℝ}
    (hf : PaperLib.Optimization.IsWeaklyConvexOn ρf f univ) (hf_lsc : LowerSemicontinuous f) :
    IsGammaRho (ρ + ρf) (fun z ↦ h z + (f z : EReal)) := by
  refine ⟨TauCeti.isProper_iff.2
      ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hh.isProper.ne_bot z, EReal.coe_ne_bot _⟩, ?_⟩, ?_,
    hh.isWeaklyConvexEReal.add (isWeaklyConvexEReal_of_isWeaklyConvexOn hf) hh.isProper.ne_bot
      (fun _ ↦ EReal.coe_ne_bot _)⟩
  · obtain ⟨x₀, hx₀⟩ := hh.isProper.exists_ne_top
    exact ⟨x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩
  · exact hh.lowerSemicontinuous.add' (lowerSemicontinuous_coe_of_lowerSemicontinuous hf_lsc)
      fun _ ↦ EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

/-- Perturbing `h ∈ Γ_ρ(E)` by an `L`-smooth real function `f` yields an element of `Γ_{ρ + L}(E)`.
-/
theorem add_coe_of_hasLipschitzGrad (hh : IsGammaRho ρ h) {f : E → ℝ} {g : E → E}
    (hfg : TauCeti.HasLipschitzGrad L f g) :
    IsGammaRho (ρ + L) (fun z ↦ h z + (f z : EReal)) :=
  hh.add_coe_of_isWeaklyConvex
    ((PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2 hfg).isWeaklyConvexOn
      convex_univ)
    hfg.continuous.lowerSemicontinuous

end IsGammaRho

end WeakConvexityERealInner

/-! ### Global proximal $\varepsilon$-subdifferential and effective-domain identity -/

section ProxEpsSubdiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C C₁ C₂ ε ε₁ ε₂ ρ : ℝ} {h : E → EReal} {x₀ v : E}

/-- The *global proximal $\varepsilon$-subdifferential* $\partial^\varepsilon_C h(x_0)$ of
`h : E → EReal` at `x₀ : E` with quadratic modulus `C : ℝ` and accuracy `ε : ℝ`: the set of
`v : E` such that `h x₀` is finite and
`h x₀ + (⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε) ≤ h x` for every `x : E`. -/
@[expose] def proxEpsSubdiff (C ε : ℝ) (h : E → EReal) (x₀ : E) : Set E :=
  {v : E | h x₀ ≠ ⊥ ∧ h x₀ ≠ ⊤ ∧
    ∀ x : E, h x₀ + ((⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε : ℝ) : EReal) ≤ h x}

/-- Defining set-builder formula for `VariationalAnalysis.proxEpsSubdiff`. -/
theorem proxEpsSubdiff_def (C ε : ℝ) (h : E → EReal) (x₀ : E) :
    proxEpsSubdiff C ε h x₀ =
      {v : E | h x₀ ≠ ⊥ ∧ h x₀ ≠ ⊤ ∧
        ∀ x : E, h x₀ + ((⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε : ℝ) : EReal) ≤ h x} := rfl

/-- Membership characterization for `VariationalAnalysis.proxEpsSubdiff`. -/
theorem mem_proxEpsSubdiff_iff :
    v ∈ proxEpsSubdiff C ε h x₀ ↔
      h x₀ ≠ ⊥ ∧ h x₀ ≠ ⊤ ∧
        ∀ x : E, h x₀ + ((⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε : ℝ) : EReal) ≤ h x := Iff.rfl

/-- Membership characterization for `proxEpsSubdiff` of a real-valued function (`f · : EReal`).
-/
theorem mem_proxEpsSubdiff_coe_iff (f : E → ℝ) :
    v ∈ proxEpsSubdiff C ε (fun z ↦ (f z : EReal)) x₀ ↔
      ∀ x : E, f x₀ + ⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε ≤ f x := by
  simp only [mem_proxEpsSubdiff_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff]
  refine forall_congr' fun x ↦ ?_
  ring_nf

/-- If `v ∈ proxEpsSubdiff C ε h x₀`, then `h x₀ ≠ ⊥`. -/
theorem ne_bot_of_mem_proxEpsSubdiff (hv : v ∈ proxEpsSubdiff C ε h x₀) : h x₀ ≠ ⊥ := hv.1

/-- If `v ∈ proxEpsSubdiff C ε h x₀`, then `h x₀ ≠ ⊤`. -/
theorem ne_top_of_mem_proxEpsSubdiff (hv : v ∈ proxEpsSubdiff C ε h x₀) : h x₀ ≠ ⊤ := hv.2.1

/-- If `proxEpsSubdiff C ε h x₀` is nonempty, then `h x ≠ ⊥` for every `x : E`. -/
theorem apply_ne_bot_of_mem_proxEpsSubdiff (hv : v ∈ proxEpsSubdiff C ε h x₀) (x : E) :
    h x ≠ ⊥ := by
  intro hx
  have hle := hv.2.2 x
  rw [hx, le_bot_iff, EReal.add_eq_bot_iff] at hle
  exact hle.elim hv.1 (EReal.coe_ne_bot _)

/-- `proxEpsSubdiff C ε h x₀` is empty where `h x₀ = ⊥`. -/
theorem proxEpsSubdiff_eq_empty_of_eq_bot (hx : h x₀ = ⊥) : proxEpsSubdiff C ε h x₀ = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ ne_bot_of_mem_proxEpsSubdiff hv hx

/-- `proxEpsSubdiff C ε h x₀` is empty where `h x₀ = ⊤`. -/
theorem proxEpsSubdiff_eq_empty_of_eq_top (hx : h x₀ = ⊤) : proxEpsSubdiff C ε h x₀ = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ ne_top_of_mem_proxEpsSubdiff hv hx

/-- For every `C, ε, h, x₀`, `proxEpsSubdiff C ε h x₀` is norm-closed. -/
theorem isClosed_proxEpsSubdiff (C ε : ℝ) (h : E → EReal) (x₀ : E) :
    IsClosed (proxEpsSubdiff C ε h x₀) := by
  rcases eq_or_ne (h x₀) ⊥ with hbot | hbot
  · rw [proxEpsSubdiff_eq_empty_of_eq_bot hbot]; exact isClosed_empty
  rcases eq_or_ne (h x₀) ⊤ with htop | htop
  · rw [proxEpsSubdiff_eq_empty_of_eq_top htop]; exact isClosed_empty
  have heq : proxEpsSubdiff C ε h x₀ =
      ⋂ x : E, {v : E | h x₀ + ((⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε : ℝ) : EReal) ≤ h x} := by
    ext v; simp [mem_proxEpsSubdiff_iff, hbot, htop]
  rw [heq]
  refine isClosed_iInter fun x ↦ ?_
  rcases eq_or_ne (h x) ⊥ with hxb | hxb
  · have hemp : {v : E | h x₀ + ((⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε : ℝ) : EReal) ≤ h x} =
        ∅ := eq_empty_of_forall_notMem fun v hv ↦ by
      rw [mem_ofPred_eq, hxb, le_bot_iff, EReal.add_eq_bot_iff] at hv
      exact hv.elim hbot (EReal.coe_ne_bot _)
    exact hemp ▸ isClosed_empty
  rcases eq_or_ne (h x) ⊤ with hxt | hxt
  · simp [hxt]
  have hset : {v : E | h x₀ + ((⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε : ℝ) : EReal) ≤ h x} =
      (fun v : E ↦ (h x₀).toReal + ⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε) ⁻¹' Iic (h x).toReal := by
    ext v
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic]
    conv_lhs =>
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hxt hxb, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
    constructor <;> intro hle <;> linarith
  rw [hset]
  have hcont : Continuous (fun v : E ↦ (h x₀).toReal + ⟪v, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε) :=
    ((continuous_const.add (continuous_id.inner continuous_const)).sub continuous_const).sub
      continuous_const
  exact isClosed_Iic.preimage hcont

/-- For every `C, ε, h, x₀`, `proxEpsSubdiff C ε h x₀` is convex. -/
theorem convex_proxEpsSubdiff (C ε : ℝ) (h : E → EReal) (x₀ : E) :
    Convex ℝ (proxEpsSubdiff C ε h x₀) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  refine ⟨hv₁.1, hv₁.2.1, fun x ↦ ?_⟩
  rcases eq_or_ne (h x) ⊤ with hxt | hxt
  · exact hxt ▸ le_top
  have hxb := apply_ne_bot_of_mem_proxEpsSubdiff hv₁ x
  have h1 := hv₁.2.2 x
  have h2 := hv₂.2.2 x
  rw [← EReal.coe_toReal hv₁.2.1 hv₁.1, ← EReal.coe_toReal hxt hxb, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h1 h2 ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hlin : a * ((h x₀).toReal + (⟪v₁, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε)) +
      b * ((h x₀).toReal + (⟪v₂, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε)) =
      (h x₀).toReal + (a * ⟪v₁, x - x₀⟫ + b * ⟪v₂, x - x₀⟫ - C * ‖x - x₀‖ ^ 2 - ε) := by
    have h0 : (a + b) * ((h x₀).toReal - C * ‖x - x₀‖ ^ 2 - ε) =
        (h x₀).toReal - C * ‖x - x₀‖ ^ 2 - ε := by rw [hab, one_mul]
    linarith
  have hrhs : a * (h x).toReal + b * (h x).toReal = (h x).toReal := by rw [← add_mul, hab, one_mul]
  linarith

/-- Monotonicity of `proxEpsSubdiff` in the accuracy `ε₁ ≤ ε₂`. -/
theorem proxEpsSubdiff_mono_eps (hε : ε₁ ≤ ε₂) :
    proxEpsSubdiff C ε₁ h x₀ ⊆ proxEpsSubdiff C ε₂ h x₀ := fun _ hv ↦
  ⟨hv.1, hv.2.1, fun x ↦ le_trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 (by linarith)))
    (hv.2.2 x)⟩

/-- Monotonicity of `proxEpsSubdiff` in the quadratic modulus `C₁ ≤ C₂`. -/
theorem proxEpsSubdiff_mono_const (hC : C₁ ≤ C₂) :
    proxEpsSubdiff C₁ ε h x₀ ⊆ proxEpsSubdiff C₂ ε h x₀ := fun _ hv ↦
  ⟨hv.1, hv.2.1, fun x ↦ le_trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2
    (by nlinarith [sq_nonneg ‖x - x₀‖]))) (hv.2.2 x)⟩

/-- Exact bridge at `ε = 0`: `proxEpsSubdiff C 0 h x = TauCeti.strongSubdifferential (-2 * C) h x`.
-/
theorem proxEpsSubdiff_zero_eq_strongSubdifferential (C : ℝ) (h : E → EReal) (x : E) :
    proxEpsSubdiff C 0 h x = TauCeti.strongSubdifferential (-2 * C) h x := by
  ext v
  simp only [mem_proxEpsSubdiff_iff, TauCeti.mem_strongSubdifferential_iff, sub_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  ring_nf

/-- **Effective domain of the proximal $\varepsilon$-subdifferential**: on a Hilbert space, for
`h ∈ Γ_ρ(E)` and `ε > 0`, `proxEpsSubdiff (ρ / 2) ε h x₀` is nonempty iff `h x₀ ≠ ⊤`. -/
theorem proxEpsSubdiff_nonempty_iff_ne_top [CompleteSpace E]
    (hh : IsGammaRho ρ h) (hε : 0 < ε) :
    (proxEpsSubdiff (ρ / 2) ε h x₀).Nonempty ↔ h x₀ ≠ ⊤ := by
  refine ⟨fun ⟨_, hv⟩ ↦ ne_top_of_mem_proxEpsSubdiff hv, fun hx₀ ↦ ?_⟩
  set ψ : E → EReal := fun z ↦ h z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  have hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2} := hh.add_quad_convex_epigraph
  have hlsc : LowerSemicontinuous ψ := hh.add_quad_lowerSemicontinuous
  have hbot : ∀ z, ψ z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.2 ⟨hh.isProper.ne_bot z, EReal.coe_ne_bot _⟩
  set r₀ : ℝ := (h x₀).toReal
  set t : ℝ := r₀ + ρ / 2 * ‖x₀‖ ^ 2 - ε
  have ht : (t : EReal) < ψ x₀ := by
    change (t : EReal) < h x₀ + ((ρ / 2 * ‖x₀‖ ^ 2 : ℝ) : EReal)
    rw [← EReal.coe_toReal hx₀ (hh.isProper.ne_bot x₀), ← EReal.coe_add, EReal.coe_lt_coe_iff]
    dsimp only [t, r₀]
    linarith
  obtain ⟨ℓ, c, hle, hℓx₀⟩ := TauCeti.exists_affine_le_of_lt hconv hlsc hbot ht
  set w : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hw (x : E) : ⟪w, x⟫ = ℓ x := InnerProductSpace.toDual_symm_apply
  refine ⟨w - ρ • x₀, hh.isProper.ne_bot x₀, hx₀, fun x ↦ ?_⟩
  rcases eq_or_ne (h x) ⊤ with hxt | hxt
  · exact hxt ▸ le_top
  have hlex := hle x
  change ((ℓ x + c : ℝ) : EReal) ≤ h x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) at hlex
  rw [← EReal.coe_toReal hxt (hh.isProper.ne_bot x), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hlex
  rw [← EReal.coe_toReal hx₀ (hh.isProper.ne_bot x₀), ← EReal.coe_toReal hxt (hh.isProper.ne_bot x),
    ← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_left, real_inner_smul_left,
    inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm x x₀]
  have hc_eq : c = r₀ + ρ / 2 * ‖x₀‖ ^ 2 - ε - ⟪w, x₀⟫ := by
    rw [← hw x₀] at hℓx₀; dsimp only [t, r₀] at hℓx₀; linarith
  rw [← hw x, hc_eq] at hlex
  dsimp only [r₀] at hlex
  linarith

/-- Set equality form of `proxEpsSubdiff_nonempty_iff_ne_top`:
`{x | (proxEpsSubdiff (ρ / 2) ε h x).Nonempty} = {x | h x ≠ ⊤}`. -/
theorem setOf_proxEpsSubdiff_nonempty_eq [CompleteSpace E]
    (hh : IsGammaRho ρ h) (hε : 0 < ε) :
    {x : E | (proxEpsSubdiff (ρ / 2) ε h x).Nonempty} = {x : E | h x ≠ ⊤} := by
  ext x; exact proxEpsSubdiff_nonempty_iff_ne_top hh hε

private lemma tendsto_slope_le_of_weaklyConvexEReal {g : E → E} {x y : E}
    (hwc : IsWeaklyConvexEReal ρ h) (hbot : ∀ z, h z ≠ ⊥) (hx : h x ≠ ⊤) (hy : h y ≠ ⊤)
    (hev : ∀ᶠ t : ℝ in 𝓝[>] 0, h ((1 - t) • x + t • y) ≠ ⊤)
    (hd : HasFDerivAt (fun z ↦ (h z).toReal) (innerSL ℝ (g x)) x) :
    (h x).toReal + ⟪g x, y - x⟫ - ρ / 2 * ‖y - x‖ ^ 2 ≤ (h y).toReal := by
  have hline : HasDerivAt (fun t : ℝ ↦ (h ((1 - t) • x + t • y)).toReal) ⟪g x, y - x⟫ 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hd0 : HasFDerivAt (fun z ↦ (h z).toReal) (innerSL ℝ (g x)) (x + (0 : ℝ) • (y - x)) := by
      simpa only [zero_smul, add_zero] using hd
    have hcomp := hd0.comp_hasDerivAt 0 hpath
    have hfun : (fun t : ℝ ↦ (h (x + t • (y - x))).toReal) =
        fun t : ℝ ↦ (h ((1 - t) • x + t • y)).toReal := by
      ext t; congr 2; module
    simpa [hfun, Function.comp_def, innerSL_apply_apply] using hcomp
  have hslope : Tendsto (fun t : ℝ ↦ ((h ((1 - t) • x + t • y)).toReal - (h x).toReal) / t)
      (𝓝[>] 0) (𝓝 ⟪g x, y - x⟫) := by
    have hmono : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
    have hlim := (hasDerivAt_iff_tendsto_slope.1 hline).mono_left hmono
    refine hlim.congr fun t ↦ ?_
    simp [slope_def_field]
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ((h ((1 - t) • x + t • y)).toReal - (h x).toReal) / t ≤
        (h y).toReal - (h x).toReal + (1 - t) * (ρ / 2 * ‖y - x‖ ^ 2) := by
    filter_upwards [hev, Ioo_mem_nhdsGT zero_lt_one] with t htop ht
    have hsec := hwc.2 x y (1 - t) t (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← EReal.coe_toReal htop (hbot _), ← EReal.coe_toReal hx (hbot x),
      ← EReal.coe_toReal hy (hbot y), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff, norm_sub_rev x y] at hsec
    rw [div_le_iff₀ ht.1]
    linarith
  have hrhs : Tendsto (fun t : ℝ ↦ (h y).toReal - (h x).toReal + (1 - t) * (ρ / 2 * ‖y - x‖ ^ 2))
      (𝓝[>] 0) (𝓝 ((h y).toReal - (h x).toReal + ρ / 2 * ‖y - x‖ ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦
        (h y).toReal - (h x).toReal + (1 - t) * (ρ / 2 * ‖y - x‖ ^ 2)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  linarith [le_of_tendsto_of_tendsto hslope hrhs hbound]

/-- **Global smooth-gradient lower bound**: if `fun z ↦ (f z : EReal)` is `ρ`-weakly convex and
`f` has Fréchet gradient `g x` at `x`, then
`g x ∈ proxEpsSubdiff (ρ / 2) 0 (fun z ↦ (f z : EReal)) x`. -/
theorem mem_proxEpsSubdiff_zero_of_hasFDerivAt {f : E → ℝ} {g : E → E} {x : E}
    (hwc : IsWeaklyConvexEReal ρ (fun z ↦ (f z : EReal)))
    (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    g x ∈ proxEpsSubdiff (ρ / 2) 0 (fun z ↦ (f z : EReal)) x := by
  rw [mem_proxEpsSubdiff_coe_iff]
  intro y
  have hreal := tendsto_slope_le_of_weaklyConvexEReal (y := y) hwc (fun _ ↦ EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) (EReal.coe_ne_top _) (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
    (by simpa only [EReal.toReal_coe] using hd)
  simp only [EReal.toReal_coe] at hreal
  linarith

/-- **Open-locus smooth-gradient lower bound for extended-real weakly convex functions**: if `h` is
`IsWeaklyConvexEReal ρ h`, never takes `⊥`, is finite on an open set `U` containing `x₀`, and
`z ↦ (h z).toReal` has Fréchet gradient `g x₀` at `x₀`, then
`g x₀ ∈ proxEpsSubdiff (ρ / 2) 0 h x₀`. -/
theorem mem_proxEpsSubdiff_zero_of_isOpen {g : E → E} {U : Set E}
    (hwc : IsWeaklyConvexEReal ρ h) (hbot : ∀ z, h z ≠ ⊥)
    (hU : IsOpen U) (hx : x₀ ∈ U) (hU_top : ∀ z ∈ U, h z ≠ ⊤)
    (hd : HasFDerivAt (fun z ↦ (h z).toReal) (innerSL ℝ (g x₀)) x₀) :
    g x₀ ∈ proxEpsSubdiff (ρ / 2) 0 h x₀ := by
  refine ⟨hbot x₀, hU_top x₀ hx, fun y ↦ ?_⟩
  rcases eq_or_ne (h y) ⊤ with hyt | hyt
  · exact hyt ▸ le_top
  have hpath_cont : Continuous (fun t : ℝ ↦ (1 - t) • x₀ + t • y) := by fun_prop
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) • x₀ + t • y ∈ U :=
    nhdsWithin_le_nhds ((hpath_cont.tendsto 0).eventually (by simpa using hU.mem_nhds hx))
  have hreal := tendsto_slope_le_of_weaklyConvexEReal hwc hbot (hU_top x₀ hx) hyt
    (hev_mem.mono fun _ ht ↦ hU_top _ ht) hd
  rw [← EReal.coe_toReal (hU_top x₀ hx) (hbot x₀), ← EReal.coe_toReal hyt (hbot y),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- On a convex set `U`, `PaperLib.Optimization.IsWeaklyConvexOn ρ f U` with Fréchet derivative
`innerSL ℝ (g x₀)` at `x₀ ∈ U` places `g x₀` in `proxEpsSubdiff (ρ / 2) 0` of `f` extended by `⊤`
outside `U`. -/
theorem mem_proxEpsSubdiff_zero_ite_of_isWeaklyConvexOn {f : E → ℝ} {g : E → E} {U : Set E}
    (hf : PaperLib.Optimization.IsWeaklyConvexOn ρ f U) (hx : x₀ ∈ U)
    (hd : HasFDerivAt f (innerSL ℝ (g x₀)) x₀) :
    g x₀ ∈ proxEpsSubdiff (ρ / 2) 0 (fun z ↦ by classical exact if z ∈ U then (f z : EReal) else ⊤)
      x₀ := by
  classical
  refine ⟨by simp [hx], by simp [hx], fun y ↦ ?_⟩
  by_cases hy : y ∈ U
  · simp only [hx, hy, ↓reduceIte, sub_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hf.add_inner_sub_half_le_of_hasFDerivAt hx hy hd]
  · simp [hy]

/-- First-order characterization of weak convexity on an open convex set `U`: for `f : E → ℝ`
with Fréchet gradient field `g` on open convex `U`, `PaperLib.Optimization.IsWeaklyConvexOn ρ f U`
holds iff `0 ≤ ρ` and `f x + ⟪g x, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 ≤ f y` for all `x, y ∈ U`. -/
theorem isWeaklyConvexOn_iff_forall_mem_add_inner_sub_le {f : E → ℝ} {g : E → E} {U : Set E}
    (hU : IsOpen U) (hU_conv : Convex ℝ U)
    (hd : ∀ x ∈ U, HasFDerivWithinAt f (innerSL ℝ (g x)) U x) :
    PaperLib.Optimization.IsWeaklyConvexOn ρ f U ↔
      0 ≤ ρ ∧ ∀ x ∈ U, ∀ y ∈ U, f x + ⟪g x, y - x⟫ - ρ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hd_at : ∀ x ∈ U, HasFDerivAt f (innerSL ℝ (g x)) x :=
    fun x hx ↦ (hd x hx).hasFDerivAt (hU.mem_nhds hx)
  refine ⟨fun hf ↦ ⟨hf.nonneg, fun x hx y hy ↦
      hf.add_inner_sub_half_le_of_hasFDerivAt hx hy (hd_at x hx)⟩, fun ⟨hρ, hsub⟩ ↦ ?_⟩
  rw [PaperLib.Optimization.isWeaklyConvexOn_iff_strongConvexOn]
  refine ⟨hρ, hU_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hz : z ∈ U := hU_conv hx hy ha hb hab
  have hzx := hsub z hz x hx
  have hzy := hsub z hz y hy
  obtain rfl : b = 1 - a := by linarith
  have hxz : x - z = (1 - a) • (x - y) := by simp only [z]; module
  have hyz : y - z = (-a) • (x - y) := by simp only [z]; module
  have hcomb : a * ⟪g z, x - z⟫ + (1 - a) * ⟪g z, y - z⟫ = 0 := by
    rw [hxz, hyz, real_inner_smul_right, real_inner_smul_right]; ring
  have hnorm : a * ‖x - z‖ ^ 2 + (1 - a) * ‖y - z‖ ^ 2 = a * (1 - a) * ‖x - y‖ ^ 2 := by
    rw [hxz, hyz, norm_smul, norm_smul, Real.norm_of_nonneg hb, norm_neg,
      Real.norm_of_nonneg ha, mul_pow, mul_pow]; ring
  have hquad : a * (ρ / 2 * ‖x - z‖ ^ 2) + (1 - a) * (ρ / 2 * ‖y - z‖ ^ 2) =
      ρ / 2 * (a * (1 - a) * ‖x - y‖ ^ 2) := by
    calc a * (ρ / 2 * ‖x - z‖ ^ 2) + (1 - a) * (ρ / 2 * ‖y - z‖ ^ 2)
        = ρ / 2 * (a * ‖x - z‖ ^ 2 + (1 - a) * ‖y - z‖ ^ 2) := by ring
      _ = ρ / 2 * (a * (1 - a) * ‖x - y‖ ^ 2) := by rw [hnorm]
  simp only [smul_eq_mul, neg_div]
  linarith [mul_le_mul_of_nonneg_left hzx ha, mul_le_mul_of_nonneg_left hzy hb]

end ProxEpsSubdiff

/-! ### $\varepsilon$-solutions, $\varepsilon$-proximal sets, and $\varepsilon$-criticality -/

section EpsSolutionDefs

variable {E : Type*} {ε ε₁ ε₂ : ℝ} {h : E → EReal} {x : E}

/-- An element `x : E` is an *$\varepsilon$-solution* of `h : E → EReal` if `h x` is finite and
`h x ≤ h y + ε` for every `y : E`. -/
@[expose] def IsEpsSolution (ε : ℝ) (h : E → EReal) (x : E) : Prop :=
  h x ≠ ⊥ ∧ h x ≠ ⊤ ∧ ∀ y : E, h x ≤ h y + (ε : EReal)

/-- Definitional equality for `VariationalAnalysis.IsEpsSolution`. -/
theorem isEpsSolution_def (ε : ℝ) (h : E → EReal) (x : E) :
    IsEpsSolution ε h x = (h x ≠ ⊥ ∧ h x ≠ ⊤ ∧ ∀ y : E, h x ≤ h y + (ε : EReal)) := rfl

/-- Characterization of `VariationalAnalysis.IsEpsSolution`. -/
theorem isEpsSolution_iff :
    IsEpsSolution ε h x ↔ h x ≠ ⊥ ∧ h x ≠ ⊤ ∧ ∀ y : E, h x ≤ h y + (ε : EReal) := Iff.rfl

/-- If `IsEpsSolution ε h x`, then `h x ≠ ⊥`. -/
theorem IsEpsSolution.ne_bot (hx : IsEpsSolution ε h x) : h x ≠ ⊥ := hx.1

/-- If `IsEpsSolution ε h x`, then `h x ≠ ⊤`. -/
theorem IsEpsSolution.ne_top (hx : IsEpsSolution ε h x) : h x ≠ ⊤ := hx.2.1

/-- Monotonicity of `IsEpsSolution` in `ε₁ ≤ ε₂`. -/
theorem IsEpsSolution.mono (hx : IsEpsSolution ε₁ h x) (hε : ε₁ ≤ ε₂) :
    IsEpsSolution ε₂ h x :=
  ⟨hx.1, hx.2.1, fun y ↦ (hx.2.2 y).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hε))⟩

/-- For proper `h`, `IsEpsSolution 0 h x` holds iff `x` is a global minimizer (`IsMinOn h univ x`).
-/
theorem isEpsSolution_zero_iff_isMinOn (hh : TauCeti.IsProper h) :
    IsEpsSolution 0 h x ↔ IsMinOn h univ x := by
  simp only [isEpsSolution_iff, EReal.coe_zero, add_zero, isMinOn_univ_iff]
  refine ⟨fun hmin ↦ hmin.2.2, fun hmin ↦ ⟨hh.ne_bot x, ?_, hmin⟩⟩
  obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
  exact ne_top_of_le_ne_top hx₀ (hmin x₀)

end EpsSolutionDefs

section EpsProxSetDefs

variable {E : Type*} [SeminormedAddCommGroup E] {ε α : ℝ} {h : E → EReal} {x y : E}

/-- The *$\varepsilon$-proximal set* $\varepsilon\text{-}\mathrm{prox}_{\alpha h}(y)$: all
$\varepsilon$-solutions of the quadratically regularized problem
`z ↦ h z + ‖z - y‖ ^ 2 / (2 * α)`. -/
@[expose] def epsProxSet (ε α : ℝ) (h : E → EReal) (y : E) : Set E :=
  {x : E | IsEpsSolution ε (fun z ↦ h z + ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) x}

/-- Defining set-builder expression for `VariationalAnalysis.epsProxSet`. -/
theorem epsProxSet_def (ε α : ℝ) (h : E → EReal) (y : E) :
    epsProxSet ε α h y =
      {x : E | IsEpsSolution ε (fun z ↦ h z + ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) x} := rfl

/-- Membership characterization for `VariationalAnalysis.epsProxSet`. -/
@[simp, grind =]
theorem mem_epsProxSet_iff :
    x ∈ epsProxSet ε α h y ↔
      IsEpsSolution ε (fun z ↦ h z + ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) x := Iff.rfl

/-- At `ε = 0` with `0 < α` and proper `h`, `epsProxSet 0 α h y` coincides with
`TauCeti.moreauYosidaResolvent h (Real.toNNReal α) y`. -/
theorem epsProxSet_zero_eq_moreauYosidaResolvent (hh : TauCeti.IsProper h) (hα : 0 < α) (y : E) :
    epsProxSet 0 α h y = TauCeti.moreauYosidaResolvent h (Real.toNNReal α) y := by
  set τ : ℝ≥0 := Real.toNNReal α
  have hτ : 0 < τ := Real.toNNReal_pos.2 hα
  have hτ_coe : (τ : ℝ) = α := Real.coe_toNNReal α hα.le
  have hprop : TauCeti.IsProper (fun z : E ↦ h z + ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hh.ne_bot z, EReal.coe_ne_bot _⟩, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
    exact ⟨x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩
  ext x
  rw [mem_epsProxSet_iff, isEpsSolution_zero_iff_isMinOn hprop,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  have heq (w : E) :
      ((‖w - y‖ ^ 2 / (2 * α) : ℝ) : EReal) = (edist y w ^ 2 / (2 * τ) : ℝ≥0∞) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, norm_sub_rev, hτ_coe]
  rw [heq x, heq z]

end EpsProxSetDefs

section EpsCriticalAndInclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C ε ρ α : ℝ} {h : E → EReal} {x x₀ y xε : E}

/-- A point `x : E` is *$C$-$\varepsilon$-critical* for `h : E → EReal` if
`0 ∈ proxEpsSubdiff C ε h x`. -/
@[expose] def IsEpsCritical (C ε : ℝ) (h : E → EReal) (x : E) : Prop :=
  (0 : E) ∈ proxEpsSubdiff C ε h x

/-- Definitional equality for `VariationalAnalysis.IsEpsCritical`. -/
theorem isEpsCritical_def (C ε : ℝ) (h : E → EReal) (x : E) :
    IsEpsCritical C ε h x = ((0 : E) ∈ proxEpsSubdiff C ε h x) := rfl

/-- Simplification characterization for `VariationalAnalysis.IsEpsCritical`. -/
@[simp, grind =]
theorem isEpsCritical_iff :
    IsEpsCritical C ε h x ↔ (0 : E) ∈ proxEpsSubdiff C ε h x := Iff.rfl

/-- **Exact proximal subdifferential inclusion at `ε = 0`** when `α * ρ < 1`: if `h ∈ Γ_ρ(E)`,
`0 < α`, `α * ρ < 1`, and `x₀ ∈ epsProxSet 0 α h y`, then
`α⁻¹ • (y - x₀) ∈ proxEpsSubdiff (ρ / 2) 0 h x₀`. -/
theorem smul_sub_mem_proxEpsSubdiff_zero_of_mem_epsProxSet
    (hh : IsGammaRho ρ h) (hα : 0 < α) (hαρ : α * ρ < 1) (hx₀ : x₀ ∈ epsProxSet 0 α h y) :
    α⁻¹ • (y - x₀) ∈ proxEpsSubdiff (ρ / 2) 0 h x₀ := by
  set τ : ℝ≥0 := Real.toNNReal α
  have hτ : 0 < τ := Real.toNNReal_pos.2 hα
  have hτ_coe : (τ : ℝ) = α := Real.coe_toNNReal α hα.le
  have hres : x₀ ∈ TauCeti.moreauYosidaResolvent h τ y := by
    rwa [← epsProxSet_zero_eq_moreauYosidaResolvent hh.isProper hα y]
  have hsub := TauCeti.smul_sub_mem_strongSubdifferential_of_mem_moreauYosidaResolvent
    hh.isProper hh.geodesicallyConvex hτ (by rw [hτ_coe]; linarith) hres
  rw [hτ_coe] at hsub
  rw [proxEpsSubdiff_zero_eq_strongSubdifferential]
  simpa only [show -2 * (ρ / 2) = -ρ by ring] using hsub

/-- **Exact proximal characterization at `ε = 0`** for `α * ρ < 1`: `x₀ ∈ epsProxSet 0 α h y`
if and only if `α⁻¹ • (y - x₀) ∈ proxEpsSubdiff (ρ / 2) 0 h x₀`. -/
theorem mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff
    (hh : IsGammaRho ρ h) (hα : 0 < α) (hαρ : α * ρ < 1) :
    x₀ ∈ epsProxSet 0 α h y ↔ α⁻¹ • (y - x₀) ∈ proxEpsSubdiff (ρ / 2) 0 h x₀ := by
  refine ⟨smul_sub_mem_proxEpsSubdiff_zero_of_mem_epsProxSet hh hα hαρ, fun hv ↦ ?_⟩
  rw [mem_epsProxSet_iff, isEpsSolution_iff]
  refine ⟨EReal.add_ne_bot_iff.2 ⟨hv.1, EReal.coe_ne_bot _⟩,
    EReal.add_ne_top hv.2.1 (EReal.coe_ne_top _), fun z ↦ ?_⟩
  rcases eq_or_ne (h z) ⊤ with hzt | hzt
  · rw [hzt, EReal.top_add_coe, EReal.top_add_coe]; exact le_top
  have hzb := apply_ne_bot_of_mem_proxEpsSubdiff hv z
  have hsub := hv.2.2 z
  rw [← EReal.coe_toReal hv.2.1 hv.1, ← EReal.coe_toReal hzt hzb, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hsub
  rw [← EReal.coe_toReal hv.2.1 hv.1, ← EReal.coe_toReal hzt hzb, ← EReal.coe_add,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hid : ‖z - y‖ ^ 2 / (2 * α) =
      ‖x₀ - y‖ ^ 2 / (2 * α) - ⟪α⁻¹ • (y - x₀), z - x₀⟫ + ‖z - x₀‖ ^ 2 / (2 * α) := by
    rw [show z - y = (z - x₀) + (x₀ - y) by abel, norm_add_sq_real,
      show ⟪z - x₀, x₀ - y⟫ = -⟪y - x₀, z - x₀⟫ by
        rw [real_inner_comm, show x₀ - y = -(y - x₀) by abel, inner_neg_left],
      real_inner_smul_left]
    field_simp
    ring
  have hquad : 0 ≤ (1 - α * ρ) / (2 * α) * ‖z - x₀‖ ^ 2 := by
    have h1 : 0 ≤ 1 - α * ρ := by linarith
    positivity
  have hdiff : ‖z - x₀‖ ^ 2 / (2 * α) - ρ / 2 * ‖z - x₀‖ ^ 2 =
      (1 - α * ρ) / (2 * α) * ‖z - x₀‖ ^ 2 := by field_simp
  linarith

/-- **Proximal $\varepsilon$-subgradient perturbation inclusion**: on a Hilbert space `E`, if
`h ∈ Γ_ρ(E)`, `α > 0`, `ε ≥ 0`, and `xε ∈ epsProxSet ε α h y`, then there exists a perturbation
`e : E` with `‖e‖ ^ 2 / (2 * α) ≤ ε` such that
`α⁻¹ • (y - xε - e) ∈ proxEpsSubdiff (ρ / 2) ε h xε`. -/
theorem exists_mem_proxEpsSubdiff_of_mem_epsProxSet [CompleteSpace E]
    (hh : IsGammaRho ρ h) (hα : 0 < α) (hε : 0 ≤ ε) (hxε : xε ∈ epsProxSet ε α h y) :
    ∃ e : E, ‖e‖ ^ 2 / (2 * α) ≤ ε ∧
      α⁻¹ • (y - xε - e) ∈ proxEpsSubdiff (ρ / 2) ε h xε := by
  have hxε_bot : h xε ≠ ⊥ := hh.isProper.ne_bot xε
  have hxε_top : h xε ≠ ⊤ := fun htop ↦ by
    have hpen := hxε.2.1
    dsimp only at hpen
    simp [htop] at hpen
  by_cases hcase : α * ρ < 1
  · set τ : ℝ≥0 := Real.toNNReal α
    have hτ : 0 < τ := Real.toNNReal_pos.2 hα
    have hτ_coe : (τ : ℝ) = α := Real.coe_toNNReal α hα.le
    have hlamτ : 0 < 1 + (-ρ) * (τ : ℝ) := by rw [hτ_coe]; linarith
    obtain ⟨xbar, hxbar⟩ :=
      hh.geodesicallyConvex.moreauYosidaResolvent_nonempty
        hh.lowerSemicontinuous hh.isProper.ne_bot hτ hlamτ y
    have hsub_bar := TauCeti.smul_sub_mem_strongSubdifferential_of_mem_moreauYosidaResolvent
      hh.isProper hh.geodesicallyConvex hτ hlamτ hxbar
    rw [hτ_coe] at hsub_bar
    have hbar_bot : h xbar ≠ ⊥ := TauCeti.ne_bot_of_mem_strongSubdifferential hsub_bar
    have hbar_top : h xbar ≠ ⊤ := TauCeti.ne_top_of_mem_strongSubdifferential hsub_bar
    have hmin_bar := hxε.2.2 xbar
    dsimp only at hmin_bar
    rw [← EReal.coe_toReal hxε_top hxε_bot, ← EReal.coe_toReal hbar_top hbar_bot,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_bar
    have hbar_at_xε :=
      TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential hsub_bar hxε_top
    have hid_norm : ‖xε - y‖ ^ 2 / (2 * α) - ‖xbar - y‖ ^ 2 / (2 * α) +
        ⟪α⁻¹ • (y - xbar), xε - xbar⟫ = ‖xbar - xε‖ ^ 2 / (2 * α) := by
      rw [show xε - y = (xε - xbar) + (xbar - y) by abel, norm_add_sq_real,
        show ⟪xε - xbar, xbar - y⟫ = -⟪y - xbar, xε - xbar⟫ by
          rw [real_inner_comm, show xbar - y = -(y - xbar) by abel, inner_neg_left],
        real_inner_smul_left, norm_sub_rev xε xbar]
      field_simp
      ring
    have hquad_eps : (1 - α * ρ) / (2 * α) * ‖xbar - xε‖ ^ 2 ≤ ε := by
      have hid_coef : (1 - α * ρ) / (2 * α) * ‖xbar - xε‖ ^ 2 =
          ‖xbar - xε‖ ^ 2 / (2 * α) + (-ρ / 2) * ‖xε - xbar‖ ^ 2 := by
        rw [norm_sub_rev xbar xε]; field_simp; ring
      linarith
    refine ⟨(1 - α * ρ) • (xbar - xε), ?_, hxε_bot, hxε_top, fun x ↦ ?_⟩
    · have h1 : 1 - α * ρ ≤ 1 := by
        have hnn : 0 ≤ α * ρ := mul_nonneg hα.le hh.nonneg
        linarith
      have hsq_le : (1 - α * ρ) ^ 2 / (2 * α) * ‖xbar - xε‖ ^ 2 ≤
          (1 - α * ρ) / (2 * α) * ‖xbar - xε‖ ^ 2 := by
        have hpos1 : 0 ≤ 1 - α * ρ := by linarith
        have hmul : (1 - α * ρ) * (1 - α * ρ) ≤ 1 * (1 - α * ρ) :=
          mul_le_mul_of_nonneg_right h1 hpos1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_le_div_iff_of_pos_right (by positivity)]
        nlinarith [sq_nonneg ‖xbar - xε‖, mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖xbar - xε‖)]
      have heq_e : ‖(1 - α * ρ) • (xbar - xε)‖ ^ 2 / (2 * α) =
          (1 - α * ρ) ^ 2 / (2 * α) * ‖xbar - xε‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - α * ρ), mul_pow]
        ring
      linarith
    · rcases eq_or_ne (h x) ⊤ with hxt | hxt
      · exact hxt ▸ le_top
      have hxb : h x ≠ ⊥ := hh.isProper.ne_bot x
      have hbar_at_x := TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential hsub_bar hxt
      rw [← EReal.coe_toReal hxε_top hxε_bot, ← EReal.coe_toReal hxt hxb,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hv_eq : α⁻¹ • (y - xε - (1 - α * ρ) • (xbar - xε)) =
          α⁻¹ • (y - xbar) + ρ • (xbar - xε) := by
        have h1 : y - xε - (1 - α * ρ) • (xbar - xε) =
            (y - xbar) + (α * ρ) • (xbar - xε) := by
          module
        rw [h1, smul_add, smul_smul, inv_mul_cancel_left₀ hα.ne']
      rw [hv_eq, inner_add_left, real_inner_smul_left (xbar - xε) (x - xε) ρ]
      have hdiff_u : ⟪α⁻¹ • (y - xbar), x - xbar⟫ - ⟪α⁻¹ • (y - xbar), xε - xbar⟫ =
          ⟪α⁻¹ • (y - xbar), x - xε⟫ := by
        rw [← inner_sub_right, sub_sub_sub_cancel_right]
      have hnorm_x : ‖x - xbar‖ ^ 2 =
          ‖x - xε‖ ^ 2 - 2 * ⟪xbar - xε, x - xε⟫ + ‖xbar - xε‖ ^ 2 := by
        rw [show x - xbar = (x - xε) - (xbar - xε) by abel, norm_sub_sq_real,
          real_inner_comm (x - xε) (xbar - xε)]
      rw [hnorm_x, show -ρ / 2 * (‖x - xε‖ ^ 2 - 2 * ⟪xbar - xε, x - xε⟫ + ‖xbar - xε‖ ^ 2) =
        -(ρ / 2 * ‖x - xε‖ ^ 2) + ρ * ⟪xbar - xε, x - xε⟫ - ρ / 2 * ‖xbar - xε‖ ^ 2 by ring]
        at hbar_at_x
      have hrem : 0 ≤ (1 - α * ρ) / (2 * α) * ‖xbar - xε‖ ^ 2 := by
        have hpos1 : 0 ≤ 1 - α * ρ := by linarith
        positivity
      have hrem_eq : ‖xbar - xε‖ ^ 2 / (2 * α) - ρ / 2 * ‖xbar - xε‖ ^ 2 =
          (1 - α * ρ) / (2 * α) * ‖xbar - xε‖ ^ 2 := by field_simp
      linarith
  · have hαρ : 1 ≤ α * ρ := not_lt.1 hcase
    refine ⟨0, by simpa using hε, hxε_bot, hxε_top, fun x ↦ ?_⟩
    rcases eq_or_ne (h x) ⊤ with hxt | hxt
    · exact hxt ▸ le_top
    have hxb : h x ≠ ⊥ := hh.isProper.ne_bot x
    have hmin := hxε.2.2 x
    dsimp only at hmin
    rw [← EReal.coe_toReal hxε_top hxε_bot, ← EReal.coe_toReal hxt hxb,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
    rw [← EReal.coe_toReal hxε_top hxε_bot, ← EReal.coe_toReal hxt hxb,
      ← EReal.coe_add, EReal.coe_le_coe_iff, sub_zero]
    have hid_norm : ‖xε - y‖ ^ 2 / (2 * α) - ‖x - y‖ ^ 2 / (2 * α) =
        ⟪α⁻¹ • (y - xε), x - xε⟫ - 1 / (2 * α) * ‖x - xε‖ ^ 2 := by
      rw [show x - y = (x - xε) + (xε - y) by abel, norm_add_sq_real,
        show ⟪x - xε, xε - y⟫ = -⟪y - xε, x - xε⟫ by
          rw [real_inner_comm, show xε - y = -(y - xε) by abel, inner_neg_left],
        real_inner_smul_left]
      field_simp
      ring
    have hcoeff : 1 / (2 * α) ≤ ρ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hquad_le : 1 / (2 * α) * ‖x - xε‖ ^ 2 ≤ ρ / 2 * ‖x - xε‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    linarith

end EpsCriticalAndInclusion

/-! ### Non-vacuity and separating witnesses -/

section Witnesses

/-- Non-vacuity witness on `ℝ`: for any `a, b : ℝ`, `x ↦ |(x - a) * (x - b)|` belongs to
`Γ_2(ℝ)`. -/
theorem isGammaRho_abs_mul_sub (a b : ℝ) :
    IsGammaRho 2 (fun x : ℝ ↦ ((|(x - a) * (x - b)| : ℝ) : EReal)) := by
  refine ⟨TauCeti.isProper_coe _, ?_, ?_⟩
  · exact (continuous_coe_real_ereal.comp (by fun_prop : Continuous fun x : ℝ ↦
      |(x - a) * (x - b)|)).lowerSemicontinuous
  · have hwc : PaperLib.Optimization.IsWeaklyConvexOn 2 (fun x : ℝ ↦ |(x - a) * (x - b)|) univ := by
      rw [PaperLib.Optimization.isWeaklyConvexOn_iff]
      refine ⟨by norm_num, ?_⟩
      have h1 : ConvexOn ℝ univ (fun x : ℝ ↦ 2 * x ^ 2 - (a + b) * x + a * b) := by
        have hsq : ConvexOn ℝ univ (fun x : ℝ ↦ 2 * x ^ 2) :=
          ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ by
            simp only [smul_eq_mul]
            obtain rfl : t = 1 - s := by linarith
            nlinarith [sq_nonneg (x - y), mul_nonneg hs ht]⟩
        have haff : ConvexOn ℝ univ (fun x : ℝ ↦ -(a + b) * x + a * b) :=
          ⟨convex_univ, fun x _ y _ s t _ _ hst ↦ by
            simp only [smul_eq_mul]
            linarith [show a * b = s * (a * b) + t * (a * b) by rw [← add_mul, hst, one_mul]]⟩
        exact (hsq.add haff).congr fun x _ ↦ by simp only [Pi.add_apply]; ring
      have h2 : ConvexOn ℝ univ (fun x : ℝ ↦ (a + b) * x - a * b) :=
        ⟨convex_univ, fun x _ y _ s t _ _ hst ↦ by
          simp only [smul_eq_mul]
          linarith [show -(a * b) = s * (-(a * b)) + t * (-(a * b)) by
            rw [← add_mul, hst, one_mul]]⟩
      refine (h1.sup h2).congr fun x _ ↦ ?_
      simp only [Pi.sup_apply, Real.norm_eq_abs, sq_abs]
      rcases le_total 0 ((x - a) * (x - b)) with hnn | hnp
      · rw [abs_of_nonneg hnn]
        rw [sup_eq_left.2 (by nlinarith : (a + b) * x - a * b ≤ 2 * x ^ 2 - (a + b) * x + a * b)]
        ring
      · rw [abs_of_nonpos hnp]
        rw [sup_eq_right.2 (by nlinarith : 2 * x ^ 2 - (a + b) * x + a * b ≤ (a + b) * x - a * b)]
        ring
    exact isWeaklyConvexEReal_of_isWeaklyConvexOn hwc

/-- Sharpness witness on `ℝ`: for `a < b`, `x ↦ |(x - a) * (x - b)|` is not `ρ`-weakly convex
for any `ρ < 2`. -/
theorem not_isWeaklyConvexEReal_abs_mul_sub_of_lt {a b ρ : ℝ} (hab : a < b) (hρ : ρ < 2) :
    ¬ IsWeaklyConvexEReal ρ (fun x : ℝ ↦ ((|(x - a) * (x - b)| : ℝ) : EReal)) := by
  intro hwc
  have hsec := hwc.2 a b (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (a + b) / 2 := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at hsec
  simp only [sub_self, zero_mul, mul_zero, abs_zero, EReal.coe_zero, add_zero,
    zero_add, Real.norm_eq_abs, sq_abs] at hsec
  have hval : |((a + b) / 2 - a) * ((a + b) / 2 - b)| = (b - a) ^ 2 / 4 := by
    have hprod : ((a + b) / 2 - a) * ((a + b) / 2 - b) = -((b - a) ^ 2 / 4) := by ring
    rw [hprod, abs_neg, abs_of_nonneg (by positivity)]
  rw [hval, EReal.coe_le_coe_iff] at hsec
  have hsq : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.2 hab)
  have hpow : (a - b) ^ 2 = (b - a) ^ 2 := by ring
  rw [hpow] at hsec
  nlinarith

/-- Non-trivial criticality witness on `ℝ`: for any `0 ≤ ε`, `0` belongs to
`proxEpsSubdiff 1 ε (fun x ↦ ((|(x - a) * (x - b)| : ℝ) : EReal)) ((a + b) / 2)`. -/
theorem zero_mem_proxEpsSubdiff_abs_mul_sub {a b ε : ℝ} (hε : 0 ≤ ε) :
    (0 : ℝ) ∈ proxEpsSubdiff 1 ε (fun x : ℝ ↦ ((|(x - a) * (x - b)| : ℝ) : EReal))
      ((a + b) / 2) := by
  rw [mem_proxEpsSubdiff_coe_iff]
  intro x
  simp only [inner_zero_left, add_zero, one_mul, Real.norm_eq_abs, sq_abs]
  have hval : |((a + b) / 2 - a) * ((a + b) / 2 - b)| = (b - a) ^ 2 / 4 := by
    have hprod : ((a + b) / 2 - a) * ((a + b) / 2 - b) = -((b - a) ^ 2 / 4) := by ring
    rw [hprod, abs_neg, abs_of_nonneg (by positivity)]
  have hlow : -((x - a) * (x - b)) ≤ |(x - a) * (x - b)| := neg_le_abs _
  have hid : -((x - a) * (x - b)) = (b - a) ^ 2 / 4 - (x - (a + b) / 2) ^ 2 := by ring
  linarith

/-- `((a + b) / 2)` is a `1`-`ε`-critical point of `x ↦ |(x - a) * (x - b)|` for every `0 ≤ ε`. -/
theorem isEpsCritical_abs_mul_sub {a b ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsCritical 1 ε (fun x : ℝ ↦ ((|(x - a) * (x - b)| : ℝ) : EReal)) ((a + b) / 2) :=
  zero_mem_proxEpsSubdiff_abs_mul_sub hε

section InnerProductWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Concrete witness on any real inner product space: `x ↦ -(1 / 2) * ‖x‖ ^ 2` belongs to
`Γ_1(E)`. -/
theorem isGammaRho_neg_half_norm_sq :
    IsGammaRho 1 (fun x : E ↦ ((-(1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  refine ⟨TauCeti.isProper_coe _, ?_, ?_⟩
  · exact (continuous_coe_real_ereal.comp
      ((continuous_norm.pow 2).const_mul (-(1 / 2 : ℝ)))).lowerSemicontinuous
  · exact isWeaklyConvexEReal_of_isWeaklyConvexOn
      PaperLib.Optimization.isWeaklyConvexOn_neg_half_norm_sq

/-- Sharpness witness: on any nontrivial real inner product space, `x ↦ -(1 / 2) * ‖x‖ ^ 2` does
not belong to `Γ_ρ(E)` for any `ρ < 1`. -/
theorem not_isGammaRho_neg_half_norm_sq_of_lt [Nontrivial E] {ρ : ℝ} (hρ : ρ < 1) :
    ¬ IsGammaRho ρ (fun x : E ↦ ((-(1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  intro hh
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hsec := hh.isWeaklyConvexEReal.2 v (-v) (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by rw [smul_neg, add_neg_cancel]
  dsimp only at hsec
  rw [hmid, norm_zero, norm_neg, show v - -v = (2 : ℝ) • v by module, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsec
  simp only [sq, mul_zero, EReal.coe_zero, ← EReal.coe_mul, ← EReal.coe_add] at hsec
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hsec
  nlinarith [sq_pos_of_pos (norm_pos_iff.2 hv)]

end InnerProductWitness

end Witnesses

end VariationalAnalysis

end
