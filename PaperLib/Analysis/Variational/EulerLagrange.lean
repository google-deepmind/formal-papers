/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Du Bois-Reymond's Lemma and the `C¹` Euler–Lagrange Calculus of Variations

Integral calculus of variations on `[a, b] ⊆ ℝ` (`a < b`) for `C¹` curves in a real Hilbert space
`E`, formulated via `derivWithin u (Icc a b)` without `C²` regularity assumptions, and bridged to
`TauCeti.lagrangianAction` (`TauCeti.intervalAction_eq_lagrangianAction`).

## Main declarations

* `TauCeti.du_bois_reymond_iff`, `TauCeti.du_bois_reymond_exists_const_iff`,
  `TauCeti.fundamental_lemma_calculus_of_variations_iff`: Du Bois-Reymond and fundamental lemmas.
* `TauCeti.intervalAction`, `TauCeti.intervalAction_eq_lagrangianAction`, `TauCeti.firstVariation`.
* `TauCeti.intervalIntegrable_lagrangian_iff`,
  `TauCeti.intervalIntegrable_lagrangian_of_continuous`, `TauCeti.hasDerivAt_intervalAction`,
  `TauCeti.hasDerivAt_intervalAction_of_continuous`, `TauCeti.firstVariation_eq_zero_of_isLocalMin`.
* `TauCeti.exists_eq_add_integral_of_firstVariation_eq_zero`,
  `TauCeti.contDiffOn_momentum_and_eulerLagrange`,
  `TauCeti.firstVariation_eq_inner_sub_inner_of_eulerLagrange`,
  `TauCeti.momentum_right_eq_zero_of_free_right`, `TauCeti.momentum_left_eq_zero_of_free_left`,
  `TauCeti.intervalAction_le_of_convexOn`, `TauCeti.intervalAction_le_of_convexOn_of_continuous`.
* `TauCeti.not_hasDerivAt_intervalAction_of_not_intervalIntegrable`,
  `TauCeti.exists_du_bois_reymond_witnesses`, `TauCeti.exists_free_particle_eulerLagrange_witness`.

## References

* Milan Jirásek, Emma La Malfa Ribolla, Martin Horák, *Efficient formulation of a geometrically
  nonlinear beam element*, arXiv:2104.09262 (2021) (source licensed under CC BY 4.0).
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

namespace TauCeti

section NormedHelpers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}

private theorem integral_congr_Icc {f g : ℝ → F} (hab : a ≤ b) (h : ∀ t ∈ Icc a b, f t = g t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr (uIcc_of_le hab ▸ h)

private theorem continuousOn_jet_Icc {u : ℝ → F} (hab : a < b) (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    ContinuousOn (fun t ↦ (t, u t, derivWithin u (Icc a b) t)) (Icc a b) :=
  continuousOn_id.prodMk
    (hu.continuousOn.prodMk (hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl))

variable [CompleteSpace F] {f : ℝ → F}

private theorem hasDerivWithinAt_primitive_Icc (hf : ContinuousOn f (Icc a b)) {t : ℝ}
    (ht : t ∈ Icc a b) : HasDerivWithinAt (fun x ↦ ∫ s in a..x, f s) (f t) (Icc a b) t := by
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

private theorem derivWithin_primitive_Icc (hab : a < b) (hf : ContinuousOn f (Icc a b)) {t : ℝ}
    (ht : t ∈ Icc a b) : derivWithin (fun x ↦ ∫ s in a..x, f s) (Icc a b) t = f t :=
  (hasDerivWithinAt_primitive_Icc hf ht).derivWithin (uniqueDiffOn_Icc hab t ht)

private theorem contDiffOn_primitive_Icc (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ContDiffOn ℝ 1 (fun x ↦ ∫ s in a..x, f s) (Icc a b) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).2
    ⟨fun _ ht ↦ (hasDerivWithinAt_primitive_Icc hf ht).differentiableWithinAt,
      hf.congr fun _ ht ↦ derivWithin_primitive_Icc hab hf ht⟩

end NormedHelpers

section InnerHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : ℝ} {F η : ℝ → E}

private theorem integral_inner_derivWithin_add_eq_sub (hab : a < b)
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    (∫ t in a..b, (⟪derivWithin F (Icc a b) t, η t⟫_ℝ + ⟪F t, derivWithin η (Icc a b) t⟫_ℝ)) =
      ⟪F b, η b⟫_ℝ - ⟪F a, η a⟫_ℝ := by
  have hu := uniqueDiffOn_Icc hab
  have hFd := hF.differentiableOn one_ne_zero; have hηd := hη.differentiableOn one_ne_zero
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ ⟪F s, η s⟫_ℝ)
      (⟪derivWithin F (Icc a b) t, η t⟫_ℝ + ⟪F t, derivWithin η (Icc a b) t⟫_ℝ) t := fun t ht ↦ by
    simpa only [add_comm] using ((hFd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.inner ℝ
      (hηd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hint : IntervalIntegrable
      (fun t ↦ ⟪derivWithin F (Icc a b) t, η t⟫_ℝ + ⟪F t, derivWithin η (Icc a b) t⟫_ℝ)
      volume a b := (((hF.continuousOn_derivWithin hu le_rfl).inner hη.continuousOn).add
    (hF.continuousOn.inner
      (hη.continuousOn_derivWithin hu le_rfl))).intervalIntegrable_of_Icc hab.le
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hF.continuousOn.inner hη.continuousOn) hderiv hint

private theorem integral_inner_derivWithin_eq_sub (hab : a < b)
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    (∫ t in a..b, ⟪derivWithin F (Icc a b) t, η t⟫_ℝ) =
      ⟪F b, η b⟫_ℝ - ⟪F a, η a⟫_ℝ - ∫ t in a..b, ⟪F t, derivWithin η (Icc a b) t⟫_ℝ := by
  have hu := uniqueDiffOn_Icc hab
  have hint₁ : IntervalIntegrable (fun t ↦ ⟪derivWithin F (Icc a b) t, η t⟫_ℝ) volume a b :=
    ((hF.continuousOn_derivWithin hu le_rfl).inner hη.continuousOn).intervalIntegrable_of_Icc hab.le
  have hint₂ : IntervalIntegrable (fun t ↦ ⟪F t, derivWithin η (Icc a b) t⟫_ℝ) volume a b :=
    (hF.continuousOn.inner (hη.continuousOn_derivWithin hu le_rfl)).intervalIntegrable_of_Icc hab.le
  have hsum := integral_inner_derivWithin_add_eq_sub hab hF hη
  rw [intervalIntegral.integral_add hint₁ hint₂] at hsum; linarith

end InnerHelpers

section DuBoisReymond

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E} {a b : ℝ}

/-- **Du Bois-Reymond's lemma (interval-average form).** On a real Hilbert space `E`, for `a <
b` and `f : ℝ → E` continuous on `Icc a b`, `∫ t in a..b, ⟪f t, derivWithin η (Icc a b) t⟫_ℝ =
0` for every `C¹` map `η : ℝ → E` on `Icc a b` with `η a = 0` and `η b = 0` if and only if
`f` equals its interval average `(b - a)⁻¹ • ∫ s in a..b, f s` at every point of `Icc a b`. -/
theorem du_bois_reymond_iff (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    (∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
      ∫ t in a..b, ⟪f t, derivWithin η (Icc a b) t⟫_ℝ = 0) ↔
      ∀ t ∈ Icc a b, f t = (b - a)⁻¹ • ∫ s in a..b, f s := by
  set c : E := (b - a)⁻¹ • ∫ s in a..b, f s
  constructor
  · intro h
    set η : ℝ → E := fun t ↦ ∫ s in a..t, (f s - c)
    have hfc : ContinuousOn (fun s ↦ f s - c) (Icc a b) := hf.sub continuousOn_const
    have hη : ContDiffOn ℝ 1 η (Icc a b) := contDiffOn_primitive_Icc hab hfc
    have hη' : ∀ t ∈ Icc a b, derivWithin η (Icc a b) t = f t - c :=
      fun t ht ↦ derivWithin_primitive_Icc hab hfc ht
    have hηa : η a = 0 := intervalIntegral.integral_same
    have hηb : η b = 0 := by
      simp only [η, intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hab.le)
        intervalIntegrable_const, intervalIntegral.integral_const, c,
        smul_inv_smul₀ (sub_ne_zero.2 hab.ne'), sub_self]
    have htest : ∫ t in a..b, ⟪f t, f t - c⟫_ℝ = 0 := by
      rw [← h η hη hηa hηb]; exact integral_congr_Icc hab.le (f := fun t ↦ ⟪f t, f t - c⟫_ℝ)
        (g := fun t ↦ ⟪f t, derivWithin η (Icc a b) t⟫_ℝ) fun t ht ↦ by rw [hη' t ht]
    have hconst : ∫ t in a..b, ⟪c, f t - c⟫_ℝ = 0 := by
      have hstep := integral_inner_derivWithin_add_eq_sub hab (contDiffOn_const (c := c)) hη
      have hzero : (∫ t in a..b, (⟪derivWithin (fun _ : ℝ ↦ c) (Icc a b) t, η t⟫_ℝ +
          ⟪c, derivWithin η (Icc a b) t⟫_ℝ)) = ∫ t in a..b, ⟪c, f t - c⟫_ℝ :=
        integral_congr_Icc hab.le fun t ht ↦ by simp [hη' t ht]
      rw [hzero, hηa, hηb, inner_zero_right, sub_self] at hstep; exact hstep
    have hnorm : ∫ t in a..b, ‖f t - c‖ ^ 2 = 0 := by
      have hsub : ∫ t in a..b, (⟪f t, f t - c⟫_ℝ - ⟪c, f t - c⟫_ℝ) = 0 := by
        rw [intervalIntegral.integral_sub ((hf.inner hfc).intervalIntegrable_of_Icc hab.le)
          ((continuousOn_const.inner hfc).intervalIntegrable_of_Icc hab.le), htest, hconst,
          sub_zero]
      rw [← hsub]; exact intervalIntegral.integral_congr (f := fun t ↦ ‖f t - c‖ ^ 2)
        (g := fun t ↦ ⟪f t, f t - c⟫_ℝ - ⟪c, f t - c⟫_ℝ) fun t _ ↦ by
        change ‖f t - c‖ ^ 2 = ⟪f t, f t - c⟫_ℝ - ⟪c, f t - c⟫_ℝ
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    intro t ht; by_contra hne
    linarith [intervalIntegral.integral_pos hab (f := fun s ↦ ‖f s - c‖ ^ 2) (hfc.norm.pow 2)
      (fun _ _ ↦ sq_nonneg _) ⟨t, ht, pow_pos (norm_sub_pos_iff.2 hne) 2⟩]
  · intro hfc η hη hηa hηb
    rw [integral_congr_Icc hab.le (g := fun t ↦ ⟪derivWithin (fun _ : ℝ ↦ c) (Icc a b) t, η t⟫_ℝ +
        ⟪c, derivWithin η (Icc a b) t⟫_ℝ) (fun t ht ↦ by simp [hfc t ht]),
      integral_inner_derivWithin_add_eq_sub hab (contDiffOn_const (c := c)) hη,
      hηa, hηb, inner_zero_right, sub_self]

/-- **Du Bois-Reymond's lemma (constant-existence form).** On a real Hilbert space `E`, for `a <
b` and `f : ℝ → E` continuous on `Icc a b`, `∫ t in a..b, ⟪f t, derivWithin η (Icc a b) t⟫_ℝ =
0` for every `C¹` map `η : ℝ → E` on `Icc a b` with `η a = 0` and `η b = 0` if and only if
`f` is constant on `Icc a b`. -/
theorem du_bois_reymond_exists_const_iff (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    (∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
      ∫ t in a..b, ⟪f t, derivWithin η (Icc a b) t⟫_ℝ = 0) ↔ ∃ c : E, ∀ t ∈ Icc a b, f t = c := by
  rw [du_bois_reymond_iff hab hf]
  refine ⟨fun h ↦ ⟨(b - a)⁻¹ • ∫ s in a..b, f s, h⟩, fun ⟨c, hc⟩ t ht ↦ ?_⟩
  rw [hc t ht, integral_congr_Icc hab.le (g := fun _ ↦ c) fun s hs ↦ hc s hs,
    intervalIntegral.integral_const, inv_smul_smul₀ (sub_ne_zero.2 hab.ne')]

/-- **Fundamental lemma of the calculus of variations.** On a real Hilbert space `E`, for `a <
b` and `f : ℝ → E` continuous on `Icc a b`, `∫ t in a..b, ⟪f t, η t⟫_ℝ = 0` for every `C¹` map
`η : ℝ → E` on `Icc a b` satisfying `η a = 0` and `η b = 0` if and only if `f t = 0` for all
`t ∈ Icc a b`. -/
theorem fundamental_lemma_calculus_of_variations_iff (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    (∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
      ∫ t in a..b, ⟪f t, η t⟫_ℝ = 0) ↔ ∀ t ∈ Icc a b, f t = 0 := by
  constructor
  · intro h
    set F : ℝ → E := fun t ↦ ∫ s in a..t, f s
    have hF : ContDiffOn ℝ 1 F (Icc a b) := contDiffOn_primitive_Icc hab hf
    have hF' : ∀ t ∈ Icc a b, derivWithin F (Icc a b) t = f t :=
      fun t ht ↦ derivWithin_primitive_Icc hab hf ht
    have hdb : ∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
        ∫ t in a..b, ⟪F t, derivWithin η (Icc a b) t⟫_ℝ = 0 := fun η hη hηa hηb ↦ by
      have hibp := integral_inner_derivWithin_eq_sub hab hF hη
      rw [integral_congr_Icc hab.le (g := fun t ↦ ⟪f t, η t⟫_ℝ) fun t ht ↦ by rw [hF' t ht],
        h η hη hηa hηb, hηa, hηb, inner_zero_right, inner_zero_right, sub_self] at hibp; linarith
    obtain ⟨c, hc⟩ := (du_bois_reymond_exists_const_iff hab hF.continuousOn).1 hdb
    intro t ht; rw [← hF' t ht, Filter.EventuallyEq.derivWithin_eq
      (eventually_nhdsWithin_of_forall fun s hs ↦ hc s hs) (hc t ht)]; simp
  · intro hf0 η _ _ _
    rw [integral_congr_Icc hab.le (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by simp [hf0 t ht],
      intervalIntegral.integral_zero]

end DuBoisReymond

section ActionDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Lagrangian action** of a curve `u : ℝ → E` on `[a, b]`, evaluated using
`derivWithin u (Icc a b)`. -/
noncomputable def intervalAction (L : ℝ × E × E → ℝ) (u : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, L (t, u t, derivWithin u (Icc a b) t)

/-- The defining interval-integral formula for `TauCeti.intervalAction`. -/
theorem intervalAction_def (L : ℝ × E × E → ℝ) (u : ℝ → E) (a b : ℝ) :
    intervalAction L u a b = ∫ t in a..b, L (t, u t, derivWithin u (Icc a b) t) := (rfl)

/-- The Lagrangian action over a degenerate interval `[a, a]` vanishes. -/
@[simp, grind =] theorem intervalAction_same (L : ℝ × E × E → ℝ) (u : ℝ → E) (a : ℝ) :
    intervalAction L u a a = 0 := intervalIntegral.integral_same

/-- The Lagrangian action of the identically zero Lagrangian vanishes. -/
@[simp, grind =] theorem intervalAction_zero_left (u : ℝ → E) (a b : ℝ) :
    intervalAction 0 u a b = 0 := intervalIntegral.integral_zero

/-- On `[a, b]` (`a ≤ b`),
`TauCeti.intervalAction` agrees unconditionally with `TauCeti.lagrangianAction` for
`t ↦ (q, v) ↦ L (t, q, v)`, since `derivWithin u (Icc a b)` agrees with `deriv u` on `Ioo a b` and
the endpoints have Lebesgue measure zero. -/
theorem intervalAction_eq_lagrangianAction (L : ℝ × E × E → ℝ) (u : ℝ → E) {a b : ℝ}
    (hab : a ≤ b) :
    intervalAction L u a b = lagrangianAction (fun t pv ↦ L (t, pv.1, pv.2)) u a b := by
  rw [intervalAction_def, lagrangianAction_def]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(Ioo_ae_eq_Ioc : (Ioo a b : Set ℝ) =ᵐ[volume] Ioc a b).mem_iff] with t ht htIoc
  rw [uIoc_of_le hab] at htIoc
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds (ht.2 htIoc).1 (ht.2 htIoc).2)]

end ActionDefs

section FirstVariationDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **first variation** of the Lagrangian action at `u : ℝ → E` in direction `η : ℝ → E` on
`[a, b]` with respect to partial gradient fields `Gq, Gv : ℝ × E × E → E`. -/
noncomputable def firstVariation (Gq Gv : ℝ × E × E → E) (u η : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (⟪Gq (t, u t, derivWithin u (Icc a b) t), η t⟫_ℝ +
    ⟪Gv (t, u t, derivWithin u (Icc a b) t), derivWithin η (Icc a b) t⟫_ℝ)

/-- The defining interval-integral formula for `TauCeti.firstVariation`. -/
theorem firstVariation_def (Gq Gv : ℝ × E × E → E) (u η : ℝ → E) (a b : ℝ) :
    firstVariation Gq Gv u η a b = ∫ t in a..b, (⟪Gq (t, u t, derivWithin u (Icc a b) t), η t⟫_ℝ +
      ⟪Gv (t, u t, derivWithin u (Icc a b) t), derivWithin η (Icc a b) t⟫_ℝ) := (rfl)

/-- The first variation over a degenerate interval `[a, a]` vanishes. -/
@[simp, grind =] theorem firstVariation_same (Gq Gv : ℝ × E × E → E) (u η : ℝ → E) (a : ℝ) :
    firstVariation Gq Gv u η a a = 0 := intervalIntegral.integral_same

/-- The first variation in the identically zero direction `0` vanishes. -/
@[simp, grind =] theorem firstVariation_zero_right (Gq Gv : ℝ × E × E → E) (u : ℝ → E) (a b : ℝ) :
    firstVariation Gq Gv u 0 a b = 0 := by simp [firstVariation_def]

/-- Scalar homogeneity of `TauCeti.firstVariation` in the variation direction `η`. -/
@[simp, grind =]
theorem firstVariation_smul_right (Gq Gv : ℝ × E × E → E) (u : ℝ → E) (c : ℝ) (η : ℝ → E)
    (a b : ℝ) : firstVariation Gq Gv u (c • η) a b = c * firstVariation Gq Gv u η a b := by
  rw [firstVariation_def, firstVariation_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Pi.smul_apply, derivWithin_const_smul_field, real_inner_smul_right, real_inner_smul_right,
    mul_add]

private theorem intervalIntegrable_firstVariation_integrand {Gq Gv : ℝ × E × E → E}
    {u η : ℝ → E} {a b : ℝ} (hab : a < b) (hGq : Continuous Gq) (hGv : Continuous Gv)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    IntervalIntegrable (fun t ↦ ⟪Gq (t, u t, derivWithin u (Icc a b) t), η t⟫_ℝ +
      ⟪Gv (t, u t, derivWithin u (Icc a b) t), derivWithin η (Icc a b) t⟫_ℝ) volume a b := by
  have hjet := continuousOn_jet_Icc hab hu
  exact (((hGq.comp_continuousOn hjet).inner hη.continuousOn).add
    ((hGv.comp_continuousOn hjet).inner
      (hη.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl))).intervalIntegrable_of_Icc hab.le

/-- Additivity of `TauCeti.firstVariation` in `C¹` variation directions on `[a, b]` (`a ≤ b`). -/
theorem firstVariation_add_right {Gq Gv : ℝ × E × E → E} {u η₁ η₂ : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hGq : Continuous Gq) (hGv : Continuous Gv) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hη₁ : ContDiffOn ℝ 1 η₁ (Icc a b)) (hη₂ : ContDiffOn ℝ 1 η₂ (Icc a b)) :
    firstVariation Gq Gv u (η₁ + η₂) a b =
      firstVariation Gq Gv u η₁ a b + firstVariation Gq Gv u η₂ a b := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  rw [firstVariation_def, firstVariation_def, firstVariation_def,
    ← intervalIntegral.integral_add
      (intervalIntegrable_firstVariation_integrand hab' hGq hGv hu hη₁)
      (intervalIntegrable_firstVariation_integrand hab' hGq hGv hu hη₂)]
  refine integral_congr_Icc hab fun t ht ↦ ?_
  rw [Pi.add_apply, derivWithin_add (hη₁.differentiableOn one_ne_zero t ht)
    (hη₂.differentiableOn one_ne_zero t ht), inner_add_right, inner_add_right]; ring

end FirstVariationDefs

section ActionVariationAndConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : ℝ × E × E → ℝ} {Gq Gv : ℝ × E × E → E} {u η w : ℝ → E} {a b : ℝ}

private theorem hasDerivAt_lagrangian_line (hL : ∀ t ∈ Icc a b, ∀ q v : E,
    HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    {t : ℝ} (ht : t ∈ Icc a b) (q₀ v₀ δq δv : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ L (t, q₀ + r • δq, v₀ + r • δv))
      (⟪Gq (t, q₀ + s • δq, v₀ + s • δv), δq⟫_ℝ + ⟪Gv (t, q₀ + s • δq, v₀ + s • δv), δv⟫_ℝ) s := by
  let γ : ℝ → E × E := fun r ↦ (q₀ + r • δq, v₀ + r • δv)
  have hpair : HasDerivAt γ (δq, δv) s := by
    simpa [γ] using ((hasDerivAt_id s).smul_const (δq, δv)).const_add (q₀, v₀)
  have hLs : HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q₀ + s • δq, v₀ + s • δv))).coprod
        (innerSL ℝ (Gv (t, q₀ + s • δq, v₀ + s • δv)))) (γ s) :=
    hL t ht (q₀ + s • δq) (v₀ + s • δv)
  exact (hLs.comp_hasDerivAt s hpair).congr_deriv (by simp [coprod_apply, innerSL_apply_apply])

private theorem lagrangian_sub_eq_integral (hGq : Continuous Gq) (hGv : Continuous Gv)
    (hL : ∀ t ∈ Icc a b, ∀ q v : E, HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    {t : ℝ} (ht : t ∈ Icc a b) (q₀ v₀ q₁ v₁ : E) :
    L (t, q₁, v₁) - L (t, q₀, v₀) = ∫ θ in (0 : ℝ)..1,
      (⟪Gq (t, q₀ + θ • (q₁ - q₀), v₀ + θ • (v₁ - v₀)), q₁ - q₀⟫_ℝ +
        ⟪Gv (t, q₀ + θ • (q₁ - q₀), v₀ + θ • (v₁ - v₀)), v₁ - v₀⟫_ℝ) := by
  have hpath : Continuous (fun θ : ℝ ↦ (t, q₀ + θ • (q₁ - q₀), v₀ + θ • (v₁ - v₀))) :=
    continuous_const.prodMk ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hcont : Continuous (fun θ : ℝ ↦
      ⟪Gq (t, q₀ + θ • (q₁ - q₀), v₀ + θ • (v₁ - v₀)), q₁ - q₀⟫_ℝ +
        ⟪Gv (t, q₀ + θ • (q₁ - q₀), v₀ + θ • (v₁ - v₀)), v₁ - v₀⟫_ℝ) :=
    ((hGq.comp hpath).inner continuous_const).add ((hGv.comp hpath).inner continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hasDerivAt_lagrangian_line hL ht q₀ v₀ (q₁ - q₀) (v₁ - v₀) θ)
    (hcont.intervalIntegrable _ _)]; simp [add_sub_cancel]

private theorem continuousOn_lagrangian_sub (hab : a < b) (hGq : Continuous Gq)
    (hGv : Continuous Gv)
    (hL : ∀ t ∈ Icc a b, ∀ q v : E, HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hw : ContDiffOn ℝ 1 w (Icc a b)) :
    ContinuousOn (fun t ↦ L (t, w t, derivWithin w (Icc a b) t) -
      L (t, u t, derivWithin u (Icc a b) t)) (Icc a b) := by
  have hu_diff := uniqueDiffOn_Icc hab
  let u' := derivWithin u (Icc a b); let w' := derivWithin w (Icc a b)
  let Φ : Icc a b → ℝ → ℝ := fun x θ ↦
    ⟪Gq (x.val, u x.val + θ • (w x.val - u x.val), u' x.val +
      θ • (w' x.val - u' x.val)), w x.val - u x.val⟫_ℝ +
      ⟪Gv (x.val, u x.val + θ • (w x.val - u x.val), u' x.val +
        θ • (w' x.val - u' x.val)), w' x.val - u' x.val⟫_ℝ
  have hval : Continuous (fun p : Icc a b × ℝ ↦ (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hu_r := hu.continuousOn.comp_continuous hval fun p ↦ p.1.property
  have hw_r := hw.continuousOn.comp_continuous hval fun p ↦ p.1.property
  have hu'_r :=
    (hu.continuousOn_derivWithin hu_diff le_rfl).comp_continuous hval fun p ↦ p.1.property
  have hw'_r :=
    (hw.continuousOn_derivWithin hu_diff le_rfl).comp_continuous hval fun p ↦ p.1.property
  have hjet : Continuous (fun p : Icc a b × ℝ ↦
      (p.1.val, u p.1.val + p.2 • (w p.1.val - u p.1.val), u' p.1.val +
        p.2 • (w' p.1.val - u' p.1.val))) :=
    hval.prodMk ((hu_r.add (continuous_snd.smul (hw_r.sub hu_r))).prodMk
      (hu'_r.add (continuous_snd.smul (hw'_r.sub hu'_r))))
  have hΦ : Continuous Φ.uncurry :=
    ((hGq.comp hjet).inner (hw_r.sub hu_r)).add ((hGv.comp hjet).inner (hw'_r.sub hu'_r))
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_parametric_integral_of_continuous (μ := volume) (s := Icc (0 : ℝ) 1) hΦ
    isCompact_Icc).congr fun x ↦ ?_; simp only [domRestrict_apply]
  rw [lagrangian_sub_eq_integral hGq hGv hL x.property (u x.val) (u' x.val) (w x.val) (w' x.val),
    intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]

/-- Along any `C¹` trajectory `u` on `[a, b]` (`a < b`),
`t ↦ L (t, u t, derivWithin u (Icc a b) t)` is interval-integrable on
`a..b` if and only if the baseline slice `t ↦ L (t, 0, 0)` is interval-integrable on `a..b`. -/
theorem intervalIntegrable_lagrangian_iff (hab : a < b) (hGq : Continuous Gq) (hGv : Continuous Gv)
    (hL : ∀ t ∈ Icc a b, ∀ q v : E, HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    IntervalIntegrable (fun t ↦ L (t, u t, derivWithin u (Icc a b) t)) volume a b ↔
      IntervalIntegrable (fun t ↦ L (t, 0, 0)) volume a b := by
  have hdiff : IntervalIntegrable
      (fun t ↦ L (t, u t, derivWithin u (Icc a b) t) - L (t, 0, 0)) volume a b :=
    ((continuousOn_lagrangian_sub hab hGq hGv hL (contDiffOn_const (c := (0 : E))) hu).congr
      fun t _ ↦ by simp).intervalIntegrable_of_Icc hab.le
  exact ⟨fun h ↦ by simpa only [sub_sub_cancel] using h.sub hdiff,
    fun h ↦ by simpa only [add_sub_cancel] using h.add hdiff⟩

/-- Any jointly continuous Lagrangian `L : ℝ × E × E → ℝ` is interval-integrable along every
`C¹` trajectory `u` on `[a, b]` (`a < b`). -/
theorem intervalIntegrable_lagrangian_of_continuous (hab : a < b) (hL_cont : Continuous L)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    IntervalIntegrable (fun t ↦ L (t, u t, derivWithin u (Icc a b) t)) volume a b :=
  (hL_cont.comp_continuousOn (continuousOn_jet_Icc hab hu)).intervalIntegrable_of_Icc hab.le

/-- **Directional derivative of the Lagrangian action (`C¹` variations).** For `a <
b`, continuous partial gradients `Gq, Gv : ℝ × E × E → E` of `(q, v) ↦ L (t, q, v)` on `Icc a
b`, and `C¹` curves `u, η : ℝ → E` on `Icc a b` with `t ↦ L (t, u t, derivWithin u (Icc a b) t)`
interval-integrable on `a..b`, `s ↦ intervalAction L (fun t ↦ u t + s • η t) a
b` has derivative `firstVariation Gq Gv u η a b` at `s = 0`. -/
theorem hasDerivAt_intervalAction (hab : a < b) (hGq : Continuous Gq) (hGv : Continuous Gv)
    (hL : ∀ t ∈ Icc a b, ∀ q v : E, HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b))
    (hLint : IntervalIntegrable (fun t ↦ L (t, u t, derivWithin u (Icc a b) t)) volume a b) :
    HasDerivAt (fun s : ℝ ↦ intervalAction L (fun t ↦ u t + s • η t) a b)
      (firstVariation Gq Gv u η a b) 0 := by
  have hu_diff := uniqueDiffOn_Icc hab
  let u' := derivWithin u (Icc a b); let η' := derivWithin η (Icc a b)
  let F : ℝ → ℝ → ℝ := fun s t ↦ L (t, u t + s • η t, u' t + s • η' t)
  let F' : ℝ → ℝ → ℝ := fun s t ↦ ⟪Gq (t, u t + s • η t, u' t + s • η' t), η t⟫_ℝ +
    ⟪Gv (t, u t + s • η t, u' t + s • η' t), η' t⟫_ℝ
  have hderiv_lin : ∀ s : ℝ, ∀ t ∈ Icc a b,
      derivWithin (fun r ↦ u r + s • η r) (Icc a b) t = u' t + s • η' t := fun s t ht ↦
    ((hu.differentiableOn one_ne_zero t ht).hasDerivWithinAt.fun_add
      ((hη.differentiableOn one_ne_zero t ht).hasDerivWithinAt.const_smul s)).derivWithin
      (hu_diff t ht)
  have hF'_cont : ContinuousOn F'.uncurry (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
    have hsnd : MapsTo Prod.snd (Icc (-1 : ℝ) 1 ×ˢ Icc a b) (Icc a b) := fun _ hp ↦ hp.2
    have hu_p := hu.continuousOn.comp continuousOn_snd hsnd
    have hη_p := hη.continuousOn.comp continuousOn_snd hsnd
    have hu'_p := (hu.continuousOn_derivWithin hu_diff le_rfl).comp continuousOn_snd hsnd
    have hη'_p := (hη.continuousOn_derivWithin hu_diff le_rfl).comp continuousOn_snd hsnd
    have hjet : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, u p.2 + p.1 • η p.2, u' p.2 + p.1 • η' p.2))
        (Icc (-1 : ℝ) 1 ×ˢ Icc a b) :=
      continuousOn_snd.prodMk ((hu_p.add (continuousOn_fst.smul hη_p)).prodMk
        (hu'_p.add (continuousOn_fst.smul hη'_p)))
    exact ((hGq.comp_continuousOn hjet).inner hη_p).add ((hGv.comp_continuousOn hjet).inner hη'_p)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cont.norm
  have hFs_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) (volume.restrict (Ι a b)) := fun s ↦ by
    have hs := (intervalIntegrable_lagrangian_iff hab hGq hGv hL (hu.add (hη.const_smul s))).2
      ((intervalIntegrable_lagrangian_iff hab hGq hGv hL hu).1 hLint)
    have hs' : IntervalIntegrable (F s) volume a b := hs.congr fun t ht ↦ by
      rw [uIoc_of_le hab.le] at ht; simp only [F, hderiv_lin s t (Ioc_subset_Icc_self ht)]
    simpa only [uIoc_of_le hab.le] using hs'.1.aestronglyMeasurable
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Ι a b)) := by
    have hF'0_int : IntervalIntegrable (F' 0) volume a b :=
      (hF'_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
        fun _ ht ↦ ⟨⟨by norm_num, by norm_num⟩, ht⟩).intervalIntegrable_of_Icc hab.le
    simpa only [uIoc_of_le hab.le] using hF'0_int.1.aestronglyMeasurable
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Icc (-1 : ℝ) 1) (bound := fun _ ↦ M)
    (Icc_mem_nhds (by norm_num) (by norm_num)) (Eventually.of_forall hFs_meas)
    (by simpa [F, u'] using hLint) hF'0_meas (Eventually.of_forall fun t ht s hs ↦ by
      rw [uIoc_of_le hab.le] at ht
      exact hM (mem_image_of_mem (fun x : ℝ × ℝ ↦ ‖F'.uncurry x‖)
        (mk_mem_prod hs (Ioc_subset_Icc_self ht)))) intervalIntegrable_const
    (Eventually.of_forall fun t ht s _ ↦ by
      rw [uIoc_of_le hab.le] at ht
      exact hasDerivAt_lagrangian_line hL (Ioc_subset_Icc_self ht)
        (u t) (u' t) (η t) (η' t) s)).2
  have haction_eq : (fun s : ℝ ↦ ∫ t in a..b, F s t) =
      fun s : ℝ ↦ intervalAction L (fun t ↦ u t + s • η t) a b := by
    ext s; exact (integral_congr_Icc hab.le fun t ht ↦ by simp [F, hderiv_lin s t ht]).symm
  have hfv_eq : (∫ t in a..b, F' 0 t) = firstVariation Gq Gv u η a b :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [F', u', η']
  rwa [haction_eq, hfv_eq] at hmain

/-- Specialization of `TauCeti.hasDerivAt_intervalAction` when `L` is jointly continuous. -/
theorem hasDerivAt_intervalAction_of_continuous (hab : a < b) (hL_cont : Continuous L)
    (hGq : Continuous Gq) (hGv : Continuous Gv)
    (hL : ∀ t ∈ Icc a b, ∀ q v : E, HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    HasDerivAt (fun s : ℝ ↦ intervalAction L (fun t ↦ u t + s • η t) a b)
      (firstVariation Gq Gv u η a b) 0 :=
  hasDerivAt_intervalAction hab hGq hGv hL hu hη
    (intervalIntegrable_lagrangian_of_continuous hab hL_cont hu)

/-- If `s = 0` is a local minimum of `s ↦ intervalAction L (fun t ↦ u t + s • η t) a b`, then the
first variation `firstVariation Gq Gv u η a b` vanishes. -/
theorem firstVariation_eq_zero_of_isLocalMin (hab : a < b) (hGq : Continuous Gq)
    (hGv : Continuous Gv)
    (hL : ∀ t ∈ Icc a b, ∀ q v : E, HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b))
    (hLint : IntervalIntegrable (fun t ↦ L (t, u t, derivWithin u (Icc a b) t)) volume a b)
    (hmin : IsLocalMin (fun s : ℝ ↦ intervalAction L (fun t ↦ u t + s • η t) a b) 0) :
    firstVariation Gq Gv u η a b = 0 :=
  hmin.hasDerivAt_eq_zero (hasDerivAt_intervalAction hab hGq hGv hL hu hη hLint)

/-- **Global minimality under joint convexity.** For `a < b`, continuous partial gradients
`Gq, Gv : ℝ × E × E → E` of `(q, v) ↦ L (t, q, v)` on `Icc a b`, and a `C¹` curve `u : ℝ → E` on
`Icc a b` with `t ↦ L (t, u t, derivWithin u (Icc a b) t)` interval-integrable on `a..b`, if
`(q, v) ↦ L (t, q, v)` is convex on `E × E` for every `t ∈ Icc a b` and `u` has vanishing first
variation along all `C¹` variations on `Icc a b` vanishing at `a` and `b`, then
`intervalAction L u a b ≤ intervalAction L w a b` for every `C¹` curve `w : ℝ → E` on `Icc a b`
satisfying `w a = u a` and `w b = u b`. -/
theorem intervalAction_le_of_convexOn (hab : a < b) (hGq : Continuous Gq) (hGv : Continuous Gv)
    (hL : ∀ t ∈ Icc a b, ∀ q v : E, HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hconv : ∀ t ∈ Icc a b, ConvexOn ℝ univ (fun p : E × E ↦ L (t, p.1, p.2)))
    (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hLint : IntervalIntegrable (fun t ↦ L (t, u t, derivWithin u (Icc a b) t)) volume a b)
    (hstat : ∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
      firstVariation Gq Gv u η a b = 0)
    (hw : ContDiffOn ℝ 1 w (Icc a b)) (hwa : w a = u a) (hwb : w b = u b) :
    intervalAction L u a b ≤ intervalAction L w a b := by
  have hwint : IntervalIntegrable (fun t ↦ L (t, w t, derivWithin w (Icc a b) t)) volume a b :=
    (intervalIntegrable_lagrangian_iff hab hGq hGv hL hw).2
      ((intervalIntegrable_lagrangian_iff hab hGq hGv hL hu).1 hLint)
  set η : ℝ → E := w - u; have hη : ContDiffOn ℝ 1 η (Icc a b) := hw.sub hu
  have hfv0 := hstat η hη (sub_eq_zero.2 hwa) (sub_eq_zero.2 hwb)
  have hfv_int := intervalIntegrable_firstVariation_integrand hab hGq hGv hu hη
  have hpt : ∀ t ∈ Icc a b, ⟪Gq (t, u t, derivWithin u (Icc a b) t), η t⟫_ℝ +
        ⟪Gv (t, u t, derivWithin u (Icc a b) t), derivWithin η (Icc a b) t⟫_ℝ ≤
        L (t, w t, derivWithin w (Icc a b) t) - L (t, u t, derivWithin u (Icc a b) t) := by
    intro t ht; let z₀ : E × E := (u t, derivWithin u (Icc a b) t)
    let z₁ : E × E := (w t, derivWithin w (Icc a b) t)
    have hη'_t := derivWithin_sub (hw.differentiableOn one_ne_zero t ht)
      (hu.differentiableOn one_ne_zero t ht)
    have hline_conv : ConvexOn ℝ univ
        (fun r : ℝ ↦ L (t, (AffineMap.lineMap z₀ z₁ r).1, (AffineMap.lineMap z₀ z₁ r).2)) :=
      (hconv t ht).comp_affineMap (AffineMap.lineMap z₀ z₁)
    have hd0 : HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, z₀.1, z₀.2))).coprod (innerSL ℝ (Gv (t, z₀.1, z₀.2))))
        (AffineMap.lineMap z₀ z₁ (0 : ℝ)) := by
      rw [AffineMap.lineMap_apply_zero]; exact hL t ht z₀.1 z₀.2
    have hline_deriv : HasDerivAt
        (fun r : ℝ ↦ L (t, (AffineMap.lineMap z₀ z₁ r).1, (AffineMap.lineMap z₀ z₁ r).2))
        (⟪Gq (t, z₀.1, z₀.2), z₁.1 - z₀.1⟫_ℝ + ⟪Gv (t, z₀.1, z₀.2), z₁.2 - z₀.2⟫_ℝ) 0 :=
      (hd0.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap).congr_deriv
        (by simp [coprod_apply, innerSL_apply_apply])
    have hslope := hline_conv.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
      zero_lt_one hline_deriv
    rw [slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero,
      div_one] at hslope; simpa only [z₀, z₁, η, Pi.sub_apply, hη'_t] using hslope
  have hint_le := intervalIntegral.integral_mono_on hab.le hfv_int (hwint.sub hLint) hpt
  rw [← firstVariation_def, hfv0, intervalIntegral.integral_sub hwint hLint,
    ← intervalAction_def, ← intervalAction_def] at hint_le; linarith

/-- Specialization of `TauCeti.intervalAction_le_of_convexOn` when `L` is jointly continuous. -/
theorem intervalAction_le_of_convexOn_of_continuous (hab : a < b) (hL_cont : Continuous L)
    (hGq : Continuous Gq) (hGv : Continuous Gv)
    (hL : ∀ t ∈ Icc a b, ∀ q v : E, HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hconv : ∀ t ∈ Icc a b, ConvexOn ℝ univ (fun p : E × E ↦ L (t, p.1, p.2)))
    (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hstat : ∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
      firstVariation Gq Gv u η a b = 0)
    (hw : ContDiffOn ℝ 1 w (Icc a b)) (hwa : w a = u a) (hwb : w b = u b) :
    intervalAction L u a b ≤ intervalAction L w a b :=
  intervalAction_le_of_convexOn hab hGq hGv hL hconv hu
    (intervalIntegrable_lagrangian_of_continuous hab hL_cont hu) hstat hw hwa hwb

end ActionVariationAndConvexity

section EulerLagrangeEquations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Gq Gv : ℝ × E × E → E} {u : ℝ → E} {a b : ℝ}

/-- **Du Bois-Reymond's integrated Euler–Lagrange equation.** On a real Hilbert space
`E`, if a `C¹` curve `u : ℝ → E` on `Icc a b` (`a < b`) satisfies
`firstVariation Gq Gv u η a b = 0` for every `C¹` variation `η` on `Icc a b` with `η a = 0` and
`η b = 0`, where `Gq` and `Gv` are continuous, then there exists `c : E` such that `Gv (t, u t,
derivWithin u (Icc a b) t) = c + ∫ s in a..t, Gq (s, u s, derivWithin u (Icc a b) s)` for every
`t ∈ Icc a b`. -/
theorem exists_eq_add_integral_of_firstVariation_eq_zero (hab : a < b) (hGq : Continuous Gq)
    (hGv : Continuous Gv) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hstat : ∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
      firstVariation Gq Gv u η a b = 0) :
    ∃ c : E, ∀ t ∈ Icc a b, Gv (t, u t, derivWithin u (Icc a b) t) =
      c + ∫ s in a..t, Gq (s, u s, derivWithin u (Icc a b) s) := by
  have hjet := continuousOn_jet_Icc hab hu
  let fu := fun t ↦ Gq (t, u t, derivWithin u (Icc a b) t)
  let pu := fun t ↦ Gv (t, u t, derivWithin u (Icc a b) t)
  have hfu : ContinuousOn fu (Icc a b) := hGq.comp_continuousOn hjet
  have hpu : ContinuousOn pu (Icc a b) := hGv.comp_continuousOn hjet
  let P : ℝ → E := fun t ↦ ∫ s in a..t, fu s
  have hP : ContDiffOn ℝ 1 P (Icc a b) := contDiffOn_primitive_Icc hab hfu
  have hP' : ∀ t ∈ Icc a b, derivWithin P (Icc a b) t = fu t :=
    fun t ht ↦ derivWithin_primitive_Icc hab hfu ht
  have hdb : ∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
      ∫ t in a..b, ⟪pu t - P t, derivWithin η (Icc a b) t⟫_ℝ = 0 := fun η hη hηa hηb ↦ by
    have hη' := hη.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    have hibp := integral_inner_derivWithin_eq_sub hab hP hη
    rw [integral_congr_Icc hab.le (g := fun t ↦ ⟪fu t, η t⟫_ℝ) fun t ht ↦ by rw [hP' t ht],
      hηa, hηb, inner_zero_right, inner_zero_right, sub_self, zero_sub] at hibp
    have hfv := hstat η hη hηa hηb; rw [firstVariation_def, intervalIntegral.integral_add
      ((hfu.inner hη.continuousOn).intervalIntegrable_of_Icc hab.le)
      ((hpu.inner hη').intervalIntegrable_of_Icc hab.le), hibp] at hfv
    have hsub : (∫ t in a..b, ⟪pu t - P t, derivWithin η (Icc a b) t⟫_ℝ) =
        (∫ t in a..b, ⟪pu t, derivWithin η (Icc a b) t⟫_ℝ) -
          ∫ t in a..b, ⟪P t, derivWithin η (Icc a b) t⟫_ℝ := by
      rw [← intervalIntegral.integral_sub ((hpu.inner hη').intervalIntegrable_of_Icc hab.le)
        ((hP.continuousOn.inner hη').intervalIntegrable_of_Icc hab.le)]
      exact intervalIntegral.integral_congr fun t _ ↦ inner_sub_left _ _ _
    linarith
  obtain ⟨c, hc⟩ := (du_bois_reymond_exists_const_iff hab (hpu.sub hP.continuousOn)).1 hdb
  exact ⟨c, fun t ht ↦ eq_add_of_sub_eq (hc t ht)⟩

/-- **Strong Euler–Lagrange equation and `C¹` momentum regularity.** Under the hypotheses of
`TauCeti.exists_eq_add_integral_of_firstVariation_eq_zero`, the canonical momentum
`t ↦ Gv (t, u t, derivWithin u (Icc a b) t)` is `C¹` on `Icc a b` and satisfies `derivWithin (fun s
↦ Gv (s, u s, derivWithin u (Icc a b) s)) (Icc a b) t = Gq (t, u t, derivWithin u (Icc a b)
t)` for all `t ∈ Icc a b`. -/
theorem contDiffOn_momentum_and_eulerLagrange (hab : a < b) (hGq : Continuous Gq)
    (hGv : Continuous Gv) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hstat : ∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
      firstVariation Gq Gv u η a b = 0) :
    ContDiffOn ℝ 1 (fun t ↦ Gv (t, u t, derivWithin u (Icc a b) t)) (Icc a b) ∧
      ∀ t ∈ Icc a b, derivWithin (fun s ↦ Gv (s, u s, derivWithin u (Icc a b) s)) (Icc a b) t =
        Gq (t, u t, derivWithin u (Icc a b) t) := by
  obtain ⟨c, hc⟩ := exists_eq_add_integral_of_firstVariation_eq_zero hab hGq hGv hu hstat
  have hfu : ContinuousOn (fun t ↦ Gq (t, u t, derivWithin u (Icc a b) t)) (Icc a b) :=
    hGq.comp_continuousOn (continuousOn_jet_Icc hab hu)
  refine ⟨(contDiffOn_const.add (contDiffOn_primitive_Icc hab hfu)).congr fun t ht ↦ hc t ht,
    fun t ht ↦ ?_⟩
  rw [Filter.EventuallyEq.derivWithin_eq
    (eventually_nhdsWithin_of_forall fun s hs ↦ hc s hs) (hc t ht),
    ((hasDerivWithinAt_const t (Icc a b) c).fun_add
      (hasDerivWithinAt_primitive_Icc hfu ht)).derivWithin (uniqueDiffOn_Icc hab t ht), zero_add]

/-- **Endpoint boundary formula along a `C¹` solution of the Euler–Lagrange equation.** When `u` is
stationary against fixed-endpoint `C¹` variations on `Icc a b` (`a <
b`), its first variation along any `C¹` variation `η` on `Icc a b` equals `⟪Gv (b, u b, derivWithin
u (Icc a b) b), η b⟫_ℝ - ⟪Gv (a, u a, derivWithin u (Icc a b) a), η a⟫_ℝ`. -/
theorem firstVariation_eq_inner_sub_inner_of_eulerLagrange (hab : a < b) (hGq : Continuous Gq)
    (hGv : Continuous Gv) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hstat : ∀ ζ : ℝ → E, ContDiffOn ℝ 1 ζ (Icc a b) → ζ a = 0 → ζ b = 0 →
      firstVariation Gq Gv u ζ a b = 0) {η : ℝ → E} (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    firstVariation Gq Gv u η a b = ⟪Gv (b, u b, derivWithin u (Icc a b) b), η b⟫_ℝ -
      ⟪Gv (a, u a, derivWithin u (Icc a b) a), η a⟫_ℝ := by
  obtain ⟨hpu, hEL⟩ := contDiffOn_momentum_and_eulerLagrange hab hGq hGv hu hstat
  rw [firstVariation_def, ← integral_inner_derivWithin_add_eq_sub hab hpu hη]
  exact integral_congr_Icc hab.le fun t ht ↦ by rw [hEL t ht]

/-- **Natural boundary condition at a free right endpoint.** If `firstVariation Gq Gv u η a b = 0`
for every `C¹` variation `η : ℝ → E` on `Icc a b` (`a < b`) with `η a = 0`, then `Gv (b, u b,
derivWithin u (Icc a b) b) = 0`. -/
theorem momentum_right_eq_zero_of_free_right (hab : a < b) (hGq : Continuous Gq)
    (hGv : Continuous Gv) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hstat : ∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 →
      firstVariation Gq Gv u η a b = 0) : Gv (b, u b, derivWithin u (Icc a b) b) = 0 := by
  let pb : E := Gv (b, u b, derivWithin u (Icc a b) b)
  let η : ℝ → E := fun t ↦ ((t - a) / (b - a)) • pb
  have hη : ContDiffOn ℝ 1 η (Icc a b) :=
    ((contDiffOn_id.sub contDiffOn_const).div_const (b - a)).smul contDiffOn_const
  have hbd := firstVariation_eq_inner_sub_inner_of_eulerLagrange hab hGq hGv hu
    (fun ζ hζ hζa _ ↦ hstat ζ hζ hζa) hη
  rw [hstat η hη (by simp [η]), show η a = 0 by simp [η],
    show η b = pb by simp [η, div_self (sub_ne_zero.2 hab.ne')], inner_zero_right, sub_zero] at hbd
  exact inner_self_eq_zero.1 hbd.symm

/-- **Natural boundary condition at a free left endpoint.** If `firstVariation Gq Gv u η a b = 0`
for every `C¹` variation `η : ℝ → E` on `Icc a b` (`a < b`) with `η b = 0`, then `Gv (a, u a,
derivWithin u (Icc a b) a) = 0`. -/
theorem momentum_left_eq_zero_of_free_left (hab : a < b) (hGq : Continuous Gq)
    (hGv : Continuous Gv) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hstat : ∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η b = 0 →
      firstVariation Gq Gv u η a b = 0) : Gv (a, u a, derivWithin u (Icc a b) a) = 0 := by
  let pa : E := Gv (a, u a, derivWithin u (Icc a b) a)
  let η : ℝ → E := fun t ↦ ((b - t) / (b - a)) • pa
  have hη : ContDiffOn ℝ 1 η (Icc a b) :=
    ((contDiffOn_const.sub contDiffOn_id).div_const (b - a)).smul contDiffOn_const
  have hbd := firstVariation_eq_inner_sub_inner_of_eulerLagrange hab hGq hGv hu
    (fun ζ hζ _ hζb ↦ hstat ζ hζ hζb) hη
  rw [hstat η hη (by simp [η]), show η a = pa by simp [η, div_self (sub_ne_zero.2 hab.ne')],
    show η b = 0 by simp [η], inner_zero_right, zero_sub] at hbd
  exact inner_self_eq_zero.1 (neg_eq_zero.1 hbd.symm)

end EulerLagrangeEquations

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Sharpness counterexample
(`IntervalIntegrable` guard in `TauCeti.hasDerivAt_intervalAction`).** On any nontrivial real inner
product space `E` and `a < b`, `L (t, q, _) = (t - a)⁻¹ + ⟪v₀,
q⟫_ℝ` satisfies every hypothesis of `TauCeti.hasDerivAt_intervalAction` and
`TauCeti.firstVariation_eq_zero_of_isLocalMin` except `IntervalIntegrable`, yet `s = 0` minimizes
`s ↦ intervalAction L (fun t ↦ u t + s • η t) a b` while `firstVariation Gq Gv u η a b ≠ 0` and
`HasDerivAt` at `s = 0` fails. -/
theorem not_hasDerivAt_intervalAction_of_not_intervalIntegrable [Nontrivial E] {a b : ℝ}
    (hab : a < b) : ∃ (L : ℝ × E × E → ℝ) (Gq Gv : ℝ × E × E → E) (u η : ℝ → E),
      Continuous Gq ∧ Continuous Gv ∧
      (∀ t ∈ Icc a b, ∀ q v : E, HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v)) ∧
      ContDiffOn ℝ 1 u (Icc a b) ∧ ContDiffOn ℝ 1 η (Icc a b) ∧
      IsLocalMin (fun s : ℝ ↦ intervalAction L (fun t ↦ u t + s • η t) a b) 0 ∧
      firstVariation Gq Gv u η a b ≠ 0 ∧
      ¬ HasDerivAt (fun s : ℝ ↦ intervalAction L (fun t ↦ u t + s • η t) a b)
          (firstVariation Gq Gv u η a b) 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let L : ℝ × E × E → ℝ := fun z ↦ (z.1 - a)⁻¹ + ⟪v₀, z.2.1⟫_ℝ
  let Gq : ℝ × E × E → E := fun _ ↦ v₀; let Gv : ℝ × E × E → E := fun _ ↦ 0
  let u : ℝ → E := fun _ ↦ 0; let η : ℝ → E := fun _ ↦ v₀
  have hL : ∀ t ∈ Icc a b, ∀ q v : E, HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v) := fun t _ q v ↦
    ((hasFDerivAt_const (t - a)⁻¹ (q, v)).add
      ((innerSL ℝ v₀).comp (fst ℝ E E)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp [Gq, Gv])
  have hnot_inv : ¬ IntervalIntegrable (fun t : ℝ ↦ (t - a)⁻¹) volume a b := by
    rw [intervalIntegrable_sub_inv_iff, uIcc_of_le hab.le]; push Not
    exact ⟨hab.ne, left_mem_Icc.2 hab.le⟩
  have hact_zero : ∀ s : ℝ, intervalAction L (fun t ↦ u t + s • η t) a b = 0 := fun s ↦ by
    have hnot_s : ¬ IntegrableOn
        (fun t : ℝ ↦ (t - a)⁻¹ + ⟪v₀, (0 : E) + s • v₀⟫_ℝ) (Ioc a b) := fun hs ↦ by
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ (t - a)⁻¹ + ⟪v₀, (0 : E) + s • v₀⟫_ℝ) volume a b :=
        ⟨hs, Ioc_eq_empty hab.not_gt ▸ integrableOn_empty⟩
      have hsub := hint.sub (intervalIntegrable_const (c := ⟪v₀, (0 : E) + s • v₀⟫_ℝ))
      exact hnot_inv (by simpa only [add_sub_cancel_right] using hsub)
    rw [intervalAction_def, intervalIntegral.integral_of_le hab.le]
    exact MeasureTheory.integral_undef hnot_s
  have hfv_pos : 0 < firstVariation Gq Gv u η a b := by
    rw [firstVariation_def, intervalIntegral.integral_congr
      (g := fun _ ↦ ‖v₀‖ ^ 2) (fun _ _ ↦ by simp [Gq, Gv, η]),
      intervalIntegral.integral_const, smul_eq_mul]
    exact mul_pos (sub_pos.2 hab) (pow_pos (norm_pos_iff.2 hv₀) 2)
  refine ⟨L, Gq, Gv, u, η, continuous_const, continuous_const, hL, contDiffOn_const,
    contDiffOn_const, by simp_rw [hact_zero]; exact isLocalMin_const, hfv_pos.ne', fun hd ↦ ?_⟩
  simp_rw [hact_zero] at hd; linarith [hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))]

variable [CompleteSpace E] [Nontrivial E]

/-- Non-tautology witnesses on `[0, 1]` for Du Bois-Reymond's lemma and the fundamental lemma of
the calculus of variations on any nontrivial Hilbert space `E`. -/
theorem exists_du_bois_reymond_witnesses :
    ∃ f₁ f₂ : ℝ → E, ContinuousOn f₁ (Icc (0 : ℝ) 1) ∧ ContinuousOn f₂ (Icc (0 : ℝ) 1) ∧
      (∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc 0 1) → η 0 = 0 → η 1 = 0 →
        ∫ t in (0 : ℝ)..1, ⟪f₁ t, derivWithin η (Icc 0 1) t⟫_ℝ = 0) ∧
      ¬ (∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc 0 1) → η 0 = 0 → η 1 = 0 →
        ∫ t in (0 : ℝ)..1, ⟪f₁ t, η t⟫_ℝ = 0) ∧
      ¬ (∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc 0 1) → η 0 = 0 → η 1 = 0 →
        ∫ t in (0 : ℝ)..1, ⟪f₂ t, derivWithin η (Icc 0 1) t⟫_ℝ = 0) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hf₂ : ContinuousOn (fun t : ℝ ↦ t • v₀) (Icc 0 1) :=
    continuousOn_id.smul continuousOn_const
  refine ⟨fun _ ↦ v₀, fun t ↦ t • v₀, continuousOn_const, hf₂,
    (du_bois_reymond_exists_const_iff zero_lt_one continuousOn_const).2 ⟨v₀, fun _ _ ↦ rfl⟩,
    ?_, ?_⟩
  · rw [fundamental_lemma_calculus_of_variations_iff (f := fun _ ↦ v₀) zero_lt_one
      continuousOn_const]; exact fun h ↦ hv₀ (h 0 (left_mem_Icc.2 zero_le_one))
  · rw [du_bois_reymond_exists_const_iff zero_lt_one hf₂]; rintro ⟨c, hc⟩
    have h0 := hc 0 (left_mem_Icc.2 zero_le_one); have h1 := hc 1 (right_mem_Icc.2 zero_le_one)
    simp only [zero_smul, one_smul] at h0 h1; exact hv₀ (h1.trans h0.symm)

/-- **Active Hilbert-space free-particle Euler–Lagrange witness.** On any nontrivial real Hilbert
space `E`, for `L (t, q, v) = (1 / 2) * ‖v‖ ^ 2` on `[0, 1]` and `v₀ ≠ 0`, the linear trajectory `u
t = t • v₀` has strictly positive action, solves the strong Euler–Lagrange equation, and globally
minimizes `intervalAction L · 0 1` among `C¹` curves from `0` to `v₀`, whereas `w t = (t ^ 2) • v₀`
has strictly larger action and nonzero first variation. -/
theorem exists_free_particle_eulerLagrange_witness :
    ∃ (L : ℝ × E × E → ℝ) (Gq Gv : ℝ × E × E → E) (v₀ : E) (u w : ℝ → E),
      v₀ ≠ 0 ∧ Continuous L ∧ Continuous Gq ∧ Continuous Gv ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ q v : E, HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ConvexOn ℝ univ (fun p : E × E ↦ L (t, p.1, p.2))) ∧
      ContDiffOn ℝ 1 u (Icc 0 1) ∧ ContDiffOn ℝ 1 w (Icc 0 1) ∧
      u 0 = 0 ∧ u 1 = v₀ ∧ w 0 = 0 ∧ w 1 = v₀ ∧ 0 < intervalAction L u 0 1 ∧
      (∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc 0 1) → η 0 = 0 → η 1 = 0 →
        firstVariation Gq Gv u η 0 1 = 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1,
        derivWithin (fun s ↦ Gv (s, u s, derivWithin u (Icc 0 1) s)) (Icc 0 1) t =
          Gq (t, u t, derivWithin u (Icc 0 1) t)) ∧
      (∀ γ : ℝ → E, ContDiffOn ℝ 1 γ (Icc 0 1) → γ 0 = 0 → γ 1 = v₀ →
        intervalAction L u 0 1 ≤ intervalAction L γ 0 1) ∧
      intervalAction L u 0 1 < intervalAction L w 0 1 ∧
      (∃ η : ℝ → E, ContDiffOn ℝ 1 η (Icc 0 1) ∧ η 0 = 0 ∧ η 1 = 0 ∧
        firstVariation Gq Gv w η 0 1 ≠ 0) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let L : ℝ × E × E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2.2‖ ^ 2
  let Gq : ℝ × E × E → E := fun _ ↦ 0; let Gv : ℝ × E × E → E := fun z ↦ z.2.2
  let u : ℝ → E := fun t ↦ t • v₀; let w : ℝ → E := fun t ↦ (t ^ 2) • v₀
  have hL_cont : Continuous L := continuous_const.mul (continuous_snd.snd.norm.pow 2)
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q v : E, HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v) := fun _ _ q v ↦
    (((hasStrictFDerivAt_norm_sq (snd ℝ E E (q, v))).hasFDerivAt.comp (q, v)
      (snd ℝ E E).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp [Gq, Gv])
  have hconv : ∀ t ∈ Icc (0 : ℝ) 1, ConvexOn ℝ univ (fun p : E × E ↦ L (t, p.1, p.2)) := by
    refine fun _ _ ↦ ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
    simp only [L, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have htri := (norm_add_le (a • p₁.2) (b • p₂.2)).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : a * ‖p₁.2‖ ^ 2 + b * ‖p₂.2‖ ^ 2 - (a * ‖p₁.2‖ + b * ‖p₂.2‖) ^ 2 =
        a * b * (‖p₁.2‖ - ‖p₂.2‖) ^ 2 := by
      conv_lhs => rw [← mul_one (a * ‖p₁.2‖ ^ 2), ← mul_one (b * ‖p₂.2‖ ^ 2), ← hab]
      ring
    nlinarith [sq_nonneg (‖p₁.2‖ - ‖p₂.2‖), mul_nonneg ha hb]
  have hu : ContDiffOn ℝ 1 u (Icc 0 1) := contDiffOn_id.smul contDiffOn_const
  have hw : ContDiffOn ℝ 1 w (Icc 0 1) := (contDiffOn_id.pow 2).smul contDiffOn_const
  have hu_diff := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hu' : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) t = v₀ := fun t ht ↦ by
    simpa using ((hasDerivWithinAt_id t (Icc 0 1)).smul_const v₀).derivWithin (hu_diff t ht)
  have hw' : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin w (Icc 0 1) t = ((2 : ℝ) * t) • v₀ := fun t ht ↦
    (((by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt) :
      HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) _ _ t).smul_const v₀).derivWithin (hu_diff t ht)
  have hv₀_pos : 0 < ‖v₀‖ ^ 2 := pow_pos (norm_pos_iff.2 hv₀) 2
  have hint_t2 : (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
      simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_pow 3 t).div_const (3 : ℝ))
      ((continuous_pow 2).intervalIntegrable _ _)]; norm_num
  have hact_u : intervalAction L u 0 1 = (1 / 2 : ℝ) * ‖v₀‖ ^ 2 := by
    rw [intervalAction_def, integral_congr_Icc zero_le_one
      (g := fun _ ↦ (1 / 2 : ℝ) * ‖v₀‖ ^ 2) (fun t ht ↦ by simp [L, hu' t ht]),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hact_w : intervalAction L w 0 1 = (2 / 3 : ℝ) * ‖v₀‖ ^ 2 := by
    rw [intervalAction_def, integral_congr_Icc zero_le_one
      (g := fun t ↦ (2 * ‖v₀‖ ^ 2) * t ^ 2) (fun t ht ↦ by
        rw [hw' t ht]; simp only [L, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring),
      intervalIntegral.integral_const_mul, hint_t2]; ring
  have hstat_u : ∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc 0 1) → η 0 = 0 → η 1 = 0 →
      firstVariation Gq Gv u η 0 1 = 0 := fun η hη hη0 hη1 ↦ by
    have hcongr := integral_congr_Icc zero_le_one
      (f := fun t ↦ ⟪Gq (t, u t, derivWithin u (Icc 0 1) t), η t⟫_ℝ +
        ⟪Gv (t, u t, derivWithin u (Icc 0 1) t), derivWithin η (Icc 0 1) t⟫_ℝ)
      (g := fun t ↦ ⟪v₀, derivWithin η (Icc 0 1) t⟫_ℝ) fun t ht ↦ by simp [Gq, Gv, hu' t ht]
    rw [firstVariation_def, hcongr]
    exact (du_bois_reymond_exists_const_iff (f := fun _ ↦ v₀) zero_lt_one continuousOn_const).2
      ⟨v₀, fun _ _ ↦ rfl⟩ η hη hη0 hη1
  have hEL_u := (contDiffOn_momentum_and_eulerLagrange zero_lt_one continuous_const
    continuous_snd.snd hu hstat_u).2
  refine ⟨L, Gq, Gv, v₀, u, w, hv₀, hL_cont, continuous_const, continuous_snd.snd, hL, hconv,
    hu, hw, by simp [u], by simp [u], by simp [w], by simp [w], by linarith, hstat_u, hEL_u,
    fun γ hγ hγ0 hγ1 ↦ intervalAction_le_of_convexOn zero_lt_one continuous_const
      continuous_snd.snd hL hconv hu
      (intervalIntegrable_lagrangian_of_continuous zero_lt_one hL_cont hu) hstat_u hγ
      (by simp [u, hγ0]) (by simp [u, hγ1]),
    by linarith, w - u, hw.sub hu, by simp [w, u], by simp [w, u], ?_⟩
  rw [firstVariation_def, integral_congr_Icc zero_le_one
    (g := fun t ↦ ‖v₀‖ ^ 2 * (4 * t ^ 2 - 2 * t)) (fun t ht ↦ by
      have hwu' : derivWithin (w - u) (Icc 0 1) t = ((2 : ℝ) * t - 1) • v₀ := by
        rw [derivWithin_sub (hw.differentiableOn one_ne_zero t ht)
          (hu.differentiableOn one_ne_zero t ht), hw' t ht, hu' t ht, sub_smul, one_smul]
      simp only [Gq, Gv, inner_zero_left, zero_add, hwu', hw' t ht, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq]; ring),
    intervalIntegral.integral_const_mul]
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ 4 * (s ^ 3 / 3) - s ^ 2) (4 * t ^ 2 - 2 * t) t := fun t _ ↦
    ((((hasDerivAt_pow 3 t).div_const (3 : ℝ)).const_mul (4 : ℝ)).sub
      (hasDerivAt_pow 2 t)).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (((continuous_const.mul
    (continuous_pow 2)).sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  exact (by nlinarith : (0 : ℝ) < _).ne'

end Witnesses

end TauCeti
