/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.PeanoBaker.Caratheodory
public import TauCeti.Analysis.Matrix.Normed

import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Inhomogeneous Linear, Two-Sided Sylvester, and Nilpotent Block Peano–Baker Systems

This module develops variation-of-parameters formulas and explicit evaluations for
time-dependent linear differential systems via the Carathéodory Peano–Baker (Dyson) series on
compact intervals `[0, b]`:

1. **Banach-space inhomogeneous linear ODEs**: `PeanoBaker.linearInhomSol` for
   `U'(t) = A(t) (U(t)) + F(t)` with `U(0) = C` on any real Banach space `E`, establishing
   continuity, absolute continuity, a.e. differentiability, the Volterra integral equation, the
   two-way Carathéodory integral and AC / a.e.-derivative characterizations, and everywhere
   `HasDerivWithinAt` regularity and uniqueness under `ContinuousOn`.
2. **Matrix inhomogeneous linear ODEs**: `Matrix.linearLeftSol` for
   `U'(t) = A(t) * U(t) + F(t)` in `Matrix n r 𝕜` over any `RCLike 𝕜`, deduced via the
   continuous algebra/module action of `Matrix n n 𝕜` on `Matrix n r 𝕜`.
3. **Two-sided Sylvester matrix ODEs**: `Matrix.sylvesterODESol` for
   `U'(t) = A(t) * U(t) + U(t) * B(t) + P(t)` in `Matrix n m 𝕜`, establishing Carathéodory
   equivalence, AC / a.e.-derivative equivalence, `HasDerivWithinAt` regularity and uniqueness
   under `ContinuousOn`, and specialization to `Matrix.linearLeftSol` when `B = 0`.
4. **Nilpotent lower-triangular block evaluation and `2 × 2` witness**: exact truncation at
   order `1` of `TauCeti.dysonSeriesLeft`, `TauCeti.dysonSeries`, and `NormedSpace.exp` of the
   integral for strictly lower-triangular block paths `fromBlocks 0 0 R 0`, together with an
   explicit non-constant `2 × 2` witness on `[0, 1]`.

## Main declarations

* `PeanoBaker.linearInhomSol`, `PeanoBaker.linearInhomSol_def`, `PeanoBaker.linearInhomSol_zero`,
  `PeanoBaker.continuousOn_linearInhomSol`,
  `PeanoBaker.absolutelyContinuousOnInterval_linearInhomSol`,
  `PeanoBaker.ae_hasDerivAt_linearInhomSol_of_isBoundedIntegrableOn`,
  `PeanoBaker.linearInhomSol_eq_add_intervalIntegral`, `PeanoBaker.caratheodoryLinear_iff`,
  `PeanoBaker.ac_ae_hasDerivAt_linear_iff`,
  `PeanoBaker.hasDerivWithinAt_linearInhomSol_of_continuousOn`,
  `PeanoBaker.eqOn_linearInhomSol_of_hasDerivWithinAt`.
* `Matrix.linearLeftSol`, `Matrix.linearLeftSol_def`, `Matrix.linearLeftSol_zero`,
  `Matrix.continuousOn_linearLeftSol`, `Matrix.absolutelyContinuousOnInterval_linearLeftSol`,
  `Matrix.ae_hasDerivAt_linearLeftSol`, `Matrix.caratheodoryLinearLeft_iff`,
  `Matrix.ac_ae_hasDerivAt_linearLeft_iff`,
  `Matrix.hasDerivWithinAt_linearLeftSol_of_continuousOn`,
  `Matrix.eqOn_linearLeftSol_of_hasDerivWithinAt`.
* `Matrix.sylvesterODESol`, `Matrix.sylvesterODESol_def`, `Matrix.sylvesterODESol_zero`,
  `Matrix.continuousOn_sylvesterODESol`,
  `Matrix.absolutelyContinuousOnInterval_sylvesterODESol`,
  `Matrix.ae_hasDerivAt_sylvesterODESol`, `Matrix.caratheodorySylvester_iff`,
  `Matrix.ac_ae_hasDerivAt_sylvester_iff`,
  `Matrix.hasDerivWithinAt_sylvesterODESol_of_continuousOn`,
  `Matrix.eqOn_sylvesterODESol_of_hasDerivWithinAt`,
  `Matrix.sylvesterODESol_eq_linearLeftSol_of_zero`.
* `Matrix.dysonTermLeft_fromBlocks_zero_zero_zero`,
  `Matrix.dysonTerm_fromBlocks_zero_zero_zero`,
  `Matrix.dysonSeriesLeft_fromBlocks_zero_zero_zero`,
  `Matrix.dysonSeries_fromBlocks_zero_zero_zero`,
  `Matrix.exp_integral_fromBlocks_zero_zero_zero`.
* `Matrix.nilpotentLowerPath`, `Matrix.nilpotentLowerPath_def`,
  `Matrix.nilpotentLowerPath_apply`, `Matrix.sylvesterNilpotentWitness_eval`.

## References

* Yimin Yan, *The General Solutions of Linear ODE and Riccati Equation*, arXiv:1006.4804 (2011)
  (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set
open scoped Interval Matrix Matrix.Norms.Operator Nat NNReal Topology

noncomputable section

private lemma integrableOn_bilinear_continuousOn_integrableOn
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {u : ℝ → E₁} {v : ℝ → E₂} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hv : IntegrableOn v (Icc a b) volume) :
    IntegrableOn (fun s ↦ B (u s) (v s)) (Icc a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hmeas : AEStronglyMeasurable (fun s ↦ B (u s) (v s)) (volume.restrict (Icc a b)) :=
    B.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      ((hu.aestronglyMeasurable measurableSet_Icc).prodMk hv.aestronglyMeasurable)
  refine (hv.norm.const_mul (‖B‖ * max M 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  calc ‖B (u s) (v s)‖
    _ ≤ ‖B‖ * ‖u s‖ * ‖v s‖ := B.le_opNorm₂ (u s) (v s)
    _ ≤ ‖B‖ * max M 0 * ‖v s‖ := by
        gcongr
        exact (hM s hs).trans (le_max_left M 0)

private lemma ac_bilinear {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {u : ℝ → E₁} {v : ℝ → E₂} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ B (u t) (v t)) a b :=
  (hu.prodMk hv).comp_of_contDiffAt
    fun _ _ ↦ B.isBoundedBilinearMap.contDiff.contDiffAt

private lemma ae_hasDerivAt_congr_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v f : ℝ → E} {a b : ℝ} (huv : EqOn u v (Icc a b))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt v (f t) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt u (f t) t := by
  rw [ae_restrict_iff' measurableSet_Icc] at hd ⊢
  have hne_a : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  have hne_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hd, hne_a, hne_b] with t hdt hta htb ht
  refine (hdt ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (ht.1.lt_of_ne' hta) (ht.2.lt_of_ne htb)] with s hs
  exact huv (Ioo_subset_Icc_self hs)

private lemma hasDerivWithinAt_primitive_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} {b t : ℝ} (hg : ContinuousOn g (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (g t) (Icc 0 b) t := by
  have hb : 0 ≤ b := ht.1.trans ht.2
  have hfact : Fact (t ∈ Icc 0 b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 b) (t := Icc 0 b)
    ((hg.intervalIntegrable_of_Icc hb).mono_set
      (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hb ▸ ht)))
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

private lemma eq_add_integral_of_hasDerivWithinAt_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u f : ℝ → E} {b : ℝ} (hu : ContinuousOn u (Icc 0 b))
    (hf : ContinuousOn f (Icc 0 b))
    (hd : ∀ t ∈ Icc 0 b, HasDerivWithinAt u (f t) (Icc 0 b) t) :
    ∀ t ∈ Icc 0 b, u t = u 0 + ∫ s in (0 : ℝ)..t, f s := by
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  have hint : IntervalIntegrable f volume 0 t :=
    (hf.mono hsub).intervalIntegrable_of_Icc ht.1
  have hderiv_ioo : ∀ s ∈ Ioo 0 t, HasDerivAt u (f s) s := fun s hs ↦
    (hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hu.mono hsub) hderiv_ioo hint]
  abel

namespace PeanoBaker

open TauCeti

/-! ### Banach-space inhomogeneous linear ODEs -/

section BanachLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Variation-of-parameters solution of the inhomogeneous linear ODE
`U'(t) = A(t) (U(t)) + F(t)` with initial value `U(0) = C` in a real normed space `E`. -/
@[expose] def linearInhomSol (A : ℝ → E →L[ℝ] E) (F : ℝ → E) (C : E) (t : ℝ) : E :=
  TauCeti.dysonSeriesLeft A t (C + ∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-A) s (F s))

/-- Definitional unfolding of `PeanoBaker.linearInhomSol`. -/
theorem linearInhomSol_def (A : ℝ → E →L[ℝ] E) (F : ℝ → E) (C : E) (t : ℝ) :
    linearInhomSol A F C t =
      TauCeti.dysonSeriesLeft A t (C + ∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-A) s (F s)) :=
  rfl

@[simp, grind =]
theorem linearInhomSol_zero (A : ℝ → E →L[ℝ] E) (F : ℝ → E) (C : E) :
    linearInhomSol A F C 0 = C := by
  simp [linearInhomSol_def]

private lemma caratheodoryLipschitz_linearInhom {A : ℝ → E →L[ℝ] E} {F : ℝ → E} {b : ℝ}
    (hA : IsBoundedIntegrableOn A 0 b) (hF : IntegrableOn F (Icc 0 b) volume) :
    ODE.IsCaratheodoryLipschitzOn (fun s x ↦ A s x + F s) 0 b (fun s ↦ ‖A s‖) :=
  ODE.isCaratheodoryLipschitzOn_linear hA.le hA.integrableOn.aestronglyMeasurable
    hA.integrableOn.norm hF

variable [CompleteSpace E]

private lemma integrableOn_dysonSeries_neg_apply {A : ℝ → E →L[ℝ] E} {F : ℝ → E} {b : ℝ}
    (hA : IsBoundedIntegrableOn A 0 b) (hF : IntegrableOn F (Icc 0 b) volume) :
    IntegrableOn (fun s ↦ dysonSeries (-A) s (F s)) (Icc 0 b) volume :=
  integrableOn_bilinear_continuousOn_integrableOn (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
    (continuousOn_dysonSeries_of_isBoundedIntegrableOn hA.neg) hF

/-- Continuity of `PeanoBaker.linearInhomSol A F C` on `[0, b]` for bounded integrable `A` and
Bochner integrable `F`. -/
theorem continuousOn_linearInhomSol {A : ℝ → E →L[ℝ] E} {F : ℝ → E} {b : ℝ} (C : E)
    (hA : IsBoundedIntegrableOn A 0 b) (hF : IntegrableOn F (Icc 0 b) volume) :
    ContinuousOn (linearInhomSol A F C) (Icc 0 b) := by
  have hint := integrableOn_dysonSeries_neg_apply hA hF
  have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, dysonSeries (-A) s (F s)) (Icc 0 b) := by
    have hp := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hA.le ▸ hint)
    rwa [uIcc_of_le hA.le] at hp
  exact (continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hA).clm_apply
    (continuousOn_const.add hprim)

/-- Absolute continuity of `PeanoBaker.linearInhomSol A F C` on `[0, b]` for bounded integrable `A`
and Bochner integrable `F`. -/
theorem absolutelyContinuousOnInterval_linearInhomSol {A : ℝ → E →L[ℝ] E} {F : ℝ → E} {b : ℝ}
    (C : E) (hA : IsBoundedIntegrableOn A 0 b) (hF : IntegrableOn F (Icc 0 b) volume) :
    AbsolutelyContinuousOnInterval (linearInhomSol A F C) 0 b := by
  have hint_iv : IntervalIntegrable (fun s ↦ dysonSeries (-A) s (F s)) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hA.le).mpr
      (integrableOn_dysonSeries_neg_apply hA hF)
  have hV_ac : AbsolutelyContinuousOnInterval
      (fun t ↦ C + ∫ s in (0 : ℝ)..t, dysonSeries (-A) s (F s)) 0 b :=
    ((LipschitzWith.const C).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hint_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  exact ac_bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
    (absolutelyContinuousOnInterval_dysonSeriesLeft hA) hV_ac

/-- Almost-everywhere differential equation `U'(t) = A(t) (U(t)) + F(t)` satisfied by
`PeanoBaker.linearInhomSol A F C` on `[0, b]`. -/
theorem ae_hasDerivAt_linearInhomSol_of_isBoundedIntegrableOn
    {A : ℝ → E →L[ℝ] E} {F : ℝ → E} {b : ℝ} (C : E)
    (hA : IsBoundedIntegrableOn A 0 b) (hF : IntegrableOn F (Icc 0 b) volume) :
    ∀ᵐ t ∂volume.restrict (Icc 0 b),
      HasDerivAt (linearInhomSol A F C) (A t (linearInhomSol A F C t) + F t) t := by
  let V : ℝ → E := fun t ↦ C + ∫ s in (0 : ℝ)..t, dysonSeries (-A) s (F s)
  have hint := integrableOn_dysonSeries_neg_apply hA hF
  have hV_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 b),
      HasDerivAt V (dysonSeries (-A) t (F t)) t :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := V) hA.le hint).mpr fun t _ ↦ by simp [V]).2
  filter_upwards [ae_hasDerivAt_dysonSeriesLeft_of_isBoundedIntegrableOn hA, hV_deriv,
    ae_restrict_mem measurableSet_Icc] with t hE hV ht
  refine (hE.clm_apply hV).congr_deriv ?_
  have hrec : dysonSeriesLeft A t (dysonSeries (-A) t (F t)) = F t := by
    rw [← mul_apply_eq_comp,
      dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn hA ht, one_apply_eq_self]
  rw [hrec, mul_apply_eq_comp, linearInhomSol_def, add_comm]

/-- Volterra integral equation satisfied by `PeanoBaker.linearInhomSol A F C` on `[0, b]`. -/
theorem linearInhomSol_eq_add_intervalIntegral {A : ℝ → E →L[ℝ] E} {F : ℝ → E} {b : ℝ} (C : E)
    (hA : IsBoundedIntegrableOn A 0 b) (hF : IntegrableOn F (Icc 0 b) volume) :
    ∀ t ∈ Icc 0 b, linearInhomSol A F C t =
      C + ∫ s in (0 : ℝ)..t, (A s (linearInhomSol A F C s) + F s) := by
  have hf := caratheodoryLipschitz_linearInhom hA hF
  have hint := hf.integrableOn_comp (continuousOn_linearInhomSol C hA hF)
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := linearInhomSol A F C) hA.le hint).mp
    ⟨absolutelyContinuousOnInterval_linearInhomSol C hA hF,
      ae_hasDerivAt_linearInhomSol_of_isBoundedIntegrableOn C hA hF⟩
  intro t ht
  simpa only [linearInhomSol_zero] using heq t ht

/-- **Carathéodory integral characterization for Banach-space inhomogeneous linear ODEs**: on
`[0, b]`, `U` is continuous with `U 0 = C` and solves
`U t = C + ∫ s in 0..t, (A s (U s) + F s)` if and only if `U` agrees on `[0, b]` with
`PeanoBaker.linearInhomSol A F C`. -/
theorem caratheodoryLinear_iff {A : ℝ → E →L[ℝ] E} {F U : ℝ → E} {b : ℝ} {C : E}
    (hA : IsBoundedIntegrableOn A 0 b) (hF : IntegrableOn F (Icc 0 b) volume) :
    (ContinuousOn U (Icc 0 b) ∧ U 0 = C ∧
      ∀ t ∈ Icc 0 b, U t = C + ∫ s in (0 : ℝ)..t, (A s (U s) + F s)) ↔
      EqOn U (linearInhomSol A F C) (Icc 0 b) := by
  have hf := caratheodoryLipschitz_linearInhom hA hF
  constructor
  · rintro ⟨hU_cont, _, hU_int⟩
    have h1 := hf.eqOn_forwardSol_of_eq_add_intervalIntegral hU_cont hU_int
    have h2 := hf.eqOn_forwardSol_of_eq_add_intervalIntegral
      (continuousOn_linearInhomSol C hA hF)
      (linearInhomSol_eq_add_intervalIntegral C hA hF)
    exact h1.trans h2.symm
  · intro heq
    refine ⟨(continuousOn_linearInhomSol C hA hF).congr heq,
      (heq (left_mem_Icc.mpr hA.le)).trans (linearInhomSol_zero A F C), fun t ht ↦ ?_⟩
    rw [heq ht, linearInhomSol_eq_add_intervalIntegral C hA hF t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc 0 b := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    rw [heq hs_mem]

/-- **AC / almost-everywhere derivative characterization for Banach-space inhomogeneous linear
ODEs**: on `[0, b]`, `U` is absolutely continuous with `U 0 = C` and satisfies
`HasDerivAt U (A t (U t) + F t) t` almost everywhere on `[0, b]` if and only if `U` agrees on
`[0, b]` with `PeanoBaker.linearInhomSol A F C`. -/
theorem ac_ae_hasDerivAt_linear_iff {A : ℝ → E →L[ℝ] E} {F U : ℝ → E} {b : ℝ} {C : E}
    (hA : IsBoundedIntegrableOn A 0 b) (hF : IntegrableOn F (Icc 0 b) volume) :
    (AbsolutelyContinuousOnInterval U 0 b ∧ U 0 = C ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 b), HasDerivAt U (A t (U t) + F t) t) ↔
      EqOn U (linearInhomSol A F C) (Icc 0 b) := by
  have hf := caratheodoryLipschitz_linearInhom hA hF
  constructor
  · rintro ⟨hU_ac, hU0, hU_deriv⟩
    have hU_cont : ContinuousOn U (Icc 0 b) :=
      hU_ac.continuousOn'.mono (uIcc_of_le hA.le).symm.subset
    have hint := hf.integrableOn_comp hU_cont
    have hU_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := U) hA.le hint).mp ⟨hU_ac, hU_deriv⟩
    exact (caratheodoryLinear_iff hA hF).mp
      ⟨hU_cont, hU0, fun t ht ↦ by simpa only [hU0] using hU_int t ht⟩
  · intro heq
    have hU_ac : AbsolutelyContinuousOnInterval U 0 b :=
      (absolutelyContinuousOnInterval_linearInhomSol C hA hF).congr fun _ ht ↦
        (heq (uIcc_of_le hA.le ▸ ht)).symm
    have hU0 : U 0 = C := (heq (left_mem_Icc.mpr hA.le)).trans (linearInhomSol_zero A F C)
    have hd_sol := ae_hasDerivAt_linearInhomSol_of_isBoundedIntegrableOn C hA hF
    have hd_U := ae_hasDerivAt_congr_of_eqOn heq hd_sol
    refine ⟨hU_ac, hU0, ?_⟩
    filter_upwards [hd_U, ae_restrict_mem measurableSet_Icc] with t ht hmem
    rwa [← heq hmem] at ht

/-- Classical `C¹` regularity on `[0, b]`: when `A` and `F` are continuous on `[0, b]`,
`PeanoBaker.linearInhomSol A F C` has derivative `A t (U t) + F t` within `[0, b]` at every
`t ∈ [0, b]`. -/
theorem hasDerivWithinAt_linearInhomSol_of_continuousOn {A : ℝ → E →L[ℝ] E} {F : ℝ → E}
    {b t : ℝ} (C : E) (hA : ContinuousOn A (Icc 0 b)) (hF : ContinuousOn F (Icc 0 b))
    (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (linearInhomSol A F C)
      (A t (linearInhomSol A F C t) + F t) (Icc 0 b) t := by
  have hb : 0 ≤ b := ht.1.trans ht.2
  have hbA := isBoundedIntegrableOn_of_continuousOn hb hA
  have hg : ContinuousOn (fun s ↦ dysonSeries (-A) s (F s)) (Icc 0 b) :=
    (continuousOn_dysonSeries_of_isBoundedIntegrableOn hbA.neg).clm_apply hF
  have hV : HasDerivWithinAt (fun r ↦ C + ∫ s in (0 : ℝ)..r, dysonSeries (-A) s (F s))
      (dysonSeries (-A) t (F t)) (Icc 0 b) t :=
    (hasDerivWithinAt_primitive_of_continuousOn hg ht).const_add C
  have hE := hasDerivWithinAt_dysonSeriesLeft_of_continuousOn hA ht
  refine (hE.clm_apply hV).congr_deriv ?_
  have hrec : dysonSeriesLeft A t (dysonSeries (-A) t (F t)) = F t := by
    rw [← mul_apply_eq_comp,
      dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn hbA ht, one_apply_eq_self]
  rw [hrec, mul_apply_eq_comp, linearInhomSol_def, add_comm]

/-- Classical `C¹` uniqueness on `[0, b]`: any continuous curve `U` on `[0, b]` with `U 0 = C` and
`HasDerivWithinAt U (A t (U t) + F t) (Icc 0 b) t` at every `t ∈ [0, b]` agrees on `[0, b]` with
`PeanoBaker.linearInhomSol A F C`. -/
theorem eqOn_linearInhomSol_of_hasDerivWithinAt {A : ℝ → E →L[ℝ] E} {F U : ℝ → E}
    {b : ℝ} {C : E} (hb : 0 ≤ b) (hA : ContinuousOn A (Icc 0 b)) (hF : ContinuousOn F (Icc 0 b))
    (hU_cont : ContinuousOn U (Icc 0 b)) (hU0 : U 0 = C)
    (hU_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt U (A t (U t) + F t) (Icc 0 b) t) :
    EqOn U (linearInhomSol A F C) (Icc 0 b) := by
  have hbA := isBoundedIntegrableOn_of_continuousOn hb hA
  have hRHS : ContinuousOn (fun s ↦ A s (U s) + F s) (Icc 0 b) :=
    ContinuousOn.add (hA.clm_apply hU_cont) hF
  have hU_int := eq_add_integral_of_hasDerivWithinAt_Icc hU_cont hRHS hU_deriv
  exact (caratheodoryLinear_iff hbA hF.integrableOn_Icc).mp
    ⟨hU_cont, hU0, fun t ht ↦ by rw [← hU0]; exact hU_int t ht⟩

end BanachLinear

end PeanoBaker

namespace Matrix

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### Continuous linear multiplication helpers on rectangular matrices -/

section MatrixMulCLM

private def mulLeftMatrixLM (n r 𝕜 : Type*) [Fintype n] [RCLike 𝕜] :
    Matrix n n 𝕜 →ₗ[ℝ] Matrix n r 𝕜 →ₗ[ℝ] Matrix n r 𝕜 where
  toFun M :=
    { toFun := fun Z ↦ M * Z
      map_add' := fun X Y ↦ Matrix.mul_add M X Y
      map_smul' := fun c X ↦ Matrix.mul_smul M c X }
  map_add' M₁ M₂ := LinearMap.ext fun Z ↦ Matrix.add_mul M₁ M₂ Z
  map_smul' c M := LinearMap.ext fun Z ↦ Matrix.smul_mul c M Z

private def mulLeftMatrixCLM (n r 𝕜 : Type*) [Fintype n] [Fintype r] [RCLike 𝕜] :
    Matrix n n 𝕜 →L[ℝ] Matrix n r 𝕜 →L[ℝ] Matrix n r 𝕜 :=
  LinearMap.mkContinuous₂ (mulLeftMatrixLM n r 𝕜) 1
    (fun M Z ↦ by simpa only [mulLeftMatrixLM, LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      Matrix.linfty_opNorm_mul M Z)

@[simp]
private lemma mulLeftMatrixCLM_apply {n r 𝕜 : Type*} [Fintype n] [Fintype r] [RCLike 𝕜]
    (M : Matrix n n 𝕜) (Z : Matrix n r 𝕜) :
    mulLeftMatrixCLM n r 𝕜 M Z = M * Z := rfl

private def mulRightMatrixLM (n m 𝕜 : Type*) [Fintype m] [RCLike 𝕜] :
    Matrix n m 𝕜 →ₗ[ℝ] Matrix m m 𝕜 →ₗ[ℝ] Matrix n m 𝕜 where
  toFun Z :=
    { toFun := fun N ↦ Z * N
      map_add' := fun X Y ↦ Matrix.mul_add Z X Y
      map_smul' := fun c X ↦ Matrix.mul_smul Z c X }
  map_add' Z₁ Z₂ := LinearMap.ext fun N ↦ Matrix.add_mul Z₁ Z₂ N
  map_smul' c Z := LinearMap.ext fun N ↦ Matrix.smul_mul c Z N

private def mulRightMatrixCLM (n m 𝕜 : Type*) [Fintype n] [Fintype m] [RCLike 𝕜] :
    Matrix n m 𝕜 →L[ℝ] Matrix m m 𝕜 →L[ℝ] Matrix n m 𝕜 :=
  LinearMap.mkContinuous₂ (mulRightMatrixLM n m 𝕜) 1
    (fun Z N ↦ by simpa only [mulRightMatrixLM, LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      Matrix.linfty_opNorm_mul Z N)

@[simp]
private lemma mulRightMatrixCLM_apply {n m 𝕜 : Type*} [Fintype n] [Fintype m] [RCLike 𝕜]
    (Z : Matrix n m 𝕜) (N : Matrix m m 𝕜) :
    mulRightMatrixCLM n m 𝕜 Z N = Z * N := rfl

private lemma dysonTerm_mulLeftMatrixCLM {n r 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [RCLike 𝕜] {p : ℝ → Matrix n n 𝕜} {b : ℝ}
    (hp : PeanoBaker.IsBoundedIntegrableOn p 0 b) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 b) :
    TauCeti.dysonTerm (fun s ↦ mulLeftMatrixCLM n r 𝕜 (p s)) k t =
      mulLeftMatrixCLM n r 𝕜 (TauCeti.dysonTerm p k t) := by
  induction k generalizing t with
  | zero =>
    ext Z i j
    simp
  | succ k ih =>
    have hmul : PeanoBaker.IsBoundedIntegrableOn (fun s ↦ TauCeti.dysonTerm p k s * p s) 0 b :=
      (PeanoBaker.isBoundedIntegrableOn_of_continuousOn hp.le
        (PeanoBaker.continuousOn_dysonTerm_Icc_of_isBoundedIntegrableOn hp k)).mul hp
    have hint := hmul.intervalIntegrable_of_mem (left_mem_Icc.mpr hp.le) ht
    rw [TauCeti.dysonTerm_succ, TauCeti.dysonTerm_succ,
      ← (mulLeftMatrixCLM n r 𝕜).intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc 0 b := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    rw [ih hs_mem]
    ext Z
    simp [Matrix.mul_assoc]

private lemma dysonSeries_mulLeftMatrixCLM {n r 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [RCLike 𝕜] {p : ℝ → Matrix n n 𝕜} {b t : ℝ}
    (hp : PeanoBaker.IsBoundedIntegrableOn p 0 b) (ht : t ∈ Icc 0 b) :
    TauCeti.dysonSeries (fun s ↦ mulLeftMatrixCLM n r 𝕜 (p s)) t =
      mulLeftMatrixCLM n r 𝕜 (TauCeti.dysonSeries p t) := by
  rw [PeanoBaker.dysonSeries_eq_tsum_dysonTerm, PeanoBaker.dysonSeries_eq_tsum_dysonTerm,
    (mulLeftMatrixCLM n r 𝕜).map_tsum
      (PeanoBaker.summable_dysonTerm_of_isBoundedIntegrableOn hp ht)]
  exact tsum_congr fun k ↦ dysonTerm_mulLeftMatrixCLM hp k ht

private lemma dysonTermLeft_mulLeftMatrixCLM {n r 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [RCLike 𝕜] {p : ℝ → Matrix n n 𝕜} {b : ℝ}
    (hp : PeanoBaker.IsBoundedIntegrableOn p 0 b) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 b) :
    PeanoBaker.dysonTermLeft (fun s ↦ mulLeftMatrixCLM n r 𝕜 (p s)) k t =
      mulLeftMatrixCLM n r 𝕜 (PeanoBaker.dysonTermLeft p k t) := by
  induction k generalizing t with
  | zero =>
    ext Z i j
    simp
  | succ k ih =>
    have hmul : PeanoBaker.IsBoundedIntegrableOn
        (fun s ↦ p s * PeanoBaker.dysonTermLeft p k s) 0 b :=
      hp.mul (PeanoBaker.isBoundedIntegrableOn_of_continuousOn hp.le
        (PeanoBaker.continuousOn_dysonTermLeft_Icc_of_isBoundedIntegrableOn hp k))
    have hint := hmul.intervalIntegrable_of_mem (left_mem_Icc.mpr hp.le) ht
    rw [PeanoBaker.dysonTermLeft_succ, PeanoBaker.dysonTermLeft_succ,
      ← (mulLeftMatrixCLM n r 𝕜).intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc 0 b := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    rw [ih hs_mem]
    ext Z
    simp [Matrix.mul_assoc]

private lemma dysonSeriesLeft_mulLeftMatrixCLM {n r 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [RCLike 𝕜] {p : ℝ → Matrix n n 𝕜} {b t : ℝ}
    (hp : PeanoBaker.IsBoundedIntegrableOn p 0 b) (ht : t ∈ Icc 0 b) :
    TauCeti.dysonSeriesLeft (fun s ↦ mulLeftMatrixCLM n r 𝕜 (p s)) t =
      mulLeftMatrixCLM n r 𝕜 (TauCeti.dysonSeriesLeft p t) := by
  rw [PeanoBaker.dysonSeriesLeft_eq_tsum_dysonTermLeft,
    PeanoBaker.dysonSeriesLeft_eq_tsum_dysonTermLeft,
    (mulLeftMatrixCLM n r 𝕜).map_tsum
      (PeanoBaker.summable_dysonTermLeft_of_isBoundedIntegrableOn hp ht)]
  exact tsum_congr fun k ↦ dysonTermLeft_mulLeftMatrixCLM hp k ht

end MatrixMulCLM

/-! ### Matrix inhomogeneous linear ODEs -/

section MatrixLinearLeft

variable {n r 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype r] [RCLike 𝕜]

/-- Variation-of-parameters solution of the matrix inhomogeneous linear ODE
`U'(t) = A(t) * U(t) + F(t)` with initial value `U(0) = C` in `Matrix n r 𝕜`. -/
@[expose] def linearLeftSol (A : ℝ → Matrix n n 𝕜) (F : ℝ → Matrix n r 𝕜)
    (C : Matrix n r 𝕜) (t : ℝ) : Matrix n r 𝕜 :=
  TauCeti.dysonSeriesLeft A t * (C + ∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-A) s * F s)

/-- Definitional unfolding of `Matrix.linearLeftSol`. -/
theorem linearLeftSol_def (A : ℝ → Matrix n n 𝕜) (F : ℝ → Matrix n r 𝕜)
    (C : Matrix n r 𝕜) (t : ℝ) :
    linearLeftSol A F C t =
      TauCeti.dysonSeriesLeft A t * (C + ∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-A) s * F s) :=
  rfl

@[simp, grind =]
theorem linearLeftSol_zero (A : ℝ → Matrix n n 𝕜) (F : ℝ → Matrix n r 𝕜) (C : Matrix n r 𝕜) :
    linearLeftSol A F C 0 = C := by
  simp [linearLeftSol_def]

private lemma linearLeftSol_eq_linearInhomSol_on {A : ℝ → Matrix n n 𝕜} {b : ℝ}
    (F : ℝ → Matrix n r 𝕜) (C : Matrix n r 𝕜)
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) :
    EqOn (linearLeftSol A F C)
      (PeanoBaker.linearInhomSol (fun s ↦ mulLeftMatrixCLM n r 𝕜 (A s)) F C) (Icc 0 b) := by
  intro t ht
  rw [linearLeftSol_def, PeanoBaker.linearInhomSol_def, dysonSeriesLeft_mulLeftMatrixCLM hA ht,
    mulLeftMatrixCLM_apply]
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_mem : s ∈ Icc 0 b := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
  have hneg : (-(fun u ↦ mulLeftMatrixCLM n r 𝕜 (A u))) =
      fun u ↦ mulLeftMatrixCLM n r 𝕜 ((-A) u) := by
    ext u Z
    simp
  rw [hneg, dysonSeries_mulLeftMatrixCLM hA.neg hs_mem, mulLeftMatrixCLM_apply]

/-- Continuity of `Matrix.linearLeftSol A F C` on `[0, b]` for bounded integrable `A` and
Bochner integrable `F`. -/
theorem continuousOn_linearLeftSol {A : ℝ → Matrix n n 𝕜} {F : ℝ → Matrix n r 𝕜} {b : ℝ}
    (C : Matrix n r 𝕜) (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b)
    (hF : IntegrableOn F (Icc 0 b) volume) :
    ContinuousOn (linearLeftSol A F C) (Icc 0 b) :=
  (PeanoBaker.continuousOn_linearInhomSol C (hA.clm_comp (mulLeftMatrixCLM n r 𝕜)) hF).congr
    (linearLeftSol_eq_linearInhomSol_on F C hA)

/-- Absolute continuity of `Matrix.linearLeftSol A F C` on `[0, b]` for bounded integrable `A`
and Bochner integrable `F`. -/
theorem absolutelyContinuousOnInterval_linearLeftSol {A : ℝ → Matrix n n 𝕜}
    {F : ℝ → Matrix n r 𝕜} {b : ℝ} (C : Matrix n r 𝕜)
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hF : IntegrableOn F (Icc 0 b) volume) :
    AbsolutelyContinuousOnInterval (linearLeftSol A F C) 0 b :=
  (PeanoBaker.absolutelyContinuousOnInterval_linearInhomSol C
    (hA.clm_comp (mulLeftMatrixCLM n r 𝕜)) hF).congr fun _ ht ↦
    (linearLeftSol_eq_linearInhomSol_on F C hA (uIcc_of_le hA.le ▸ ht)).symm

/-- Almost-everywhere differential equation `U'(t) = A(t) * U(t) + F(t)` satisfied by
`Matrix.linearLeftSol A F C` on `[0, b]`. -/
theorem ae_hasDerivAt_linearLeftSol {A : ℝ → Matrix n n 𝕜} {F : ℝ → Matrix n r 𝕜} {b : ℝ}
    (C : Matrix n r 𝕜) (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b)
    (hF : IntegrableOn F (Icc 0 b) volume) :
    ∀ᵐ t ∂volume.restrict (Icc 0 b),
      HasDerivAt (linearLeftSol A F C) (A t * linearLeftSol A F C t + F t) t := by
  have heq := linearLeftSol_eq_linearInhomSol_on F C hA
  have hd := ae_hasDerivAt_congr_of_eqOn heq
    (PeanoBaker.ae_hasDerivAt_linearInhomSol_of_isBoundedIntegrableOn C
      (hA.clm_comp (mulLeftMatrixCLM n r 𝕜)) hF)
  filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with t ht hmem
  simpa only [mulLeftMatrixCLM_apply, ← heq hmem] using ht

/-- **Carathéodory integral characterization for matrix inhomogeneous linear ODEs**: on `[0, b]`,
`U` is continuous with `U 0 = C` and solves `U t = C + ∫ s in 0..t, (A s * U s + F s)` if and only
if `U` agrees on `[0, b]` with `Matrix.linearLeftSol A F C`. -/
theorem caratheodoryLinearLeft_iff {A : ℝ → Matrix n n 𝕜} {F U : ℝ → Matrix n r 𝕜}
    {b : ℝ} {C : Matrix n r 𝕜} (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b)
    (hF : IntegrableOn F (Icc 0 b) volume) :
    (ContinuousOn U (Icc 0 b) ∧ U 0 = C ∧
      ∀ t ∈ Icc 0 b, U t = C + ∫ s in (0 : ℝ)..t, (A s * U s + F s)) ↔
      EqOn U (linearLeftSol A F C) (Icc 0 b) := by
  have heq := linearLeftSol_eq_linearInhomSol_on F C hA
  have hiff := PeanoBaker.caratheodoryLinear_iff (U := U) (C := C)
    (hA.clm_comp (mulLeftMatrixCLM n r 𝕜)) hF
  simp only [mulLeftMatrixCLM_apply] at hiff
  exact hiff.trans ⟨fun h ↦ h.trans heq.symm, fun h ↦ h.trans heq⟩

/-- **AC / almost-everywhere derivative characterization for matrix inhomogeneous linear ODEs**:
on `[0, b]`, `U` is absolutely continuous with `U 0 = C` and satisfies
`HasDerivAt U (A t * U t + F t) t` almost everywhere on `[0, b]` if and only if `U` agrees on
`[0, b]` with `Matrix.linearLeftSol A F C`. -/
theorem ac_ae_hasDerivAt_linearLeft_iff {A : ℝ → Matrix n n 𝕜} {F U : ℝ → Matrix n r 𝕜}
    {b : ℝ} {C : Matrix n r 𝕜} (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b)
    (hF : IntegrableOn F (Icc 0 b) volume) :
    (AbsolutelyContinuousOnInterval U 0 b ∧ U 0 = C ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 b), HasDerivAt U (A t * U t + F t) t) ↔
      EqOn U (linearLeftSol A F C) (Icc 0 b) := by
  have heq := linearLeftSol_eq_linearInhomSol_on F C hA
  have hiff := PeanoBaker.ac_ae_hasDerivAt_linear_iff (U := U) (C := C)
    (hA.clm_comp (mulLeftMatrixCLM n r 𝕜)) hF
  simp only [mulLeftMatrixCLM_apply] at hiff
  exact hiff.trans ⟨fun h ↦ h.trans heq.symm, fun h ↦ h.trans heq⟩

/-- Classical `C¹` regularity on `[0, b]` for `Matrix.linearLeftSol`: when `A` and `F` are
continuous on `[0, b]`, `HasDerivWithinAt` holds at every `t ∈ [0, b]`. -/
theorem hasDerivWithinAt_linearLeftSol_of_continuousOn {A : ℝ → Matrix n n 𝕜}
    {F : ℝ → Matrix n r 𝕜} {b t : ℝ} (C : Matrix n r 𝕜)
    (hA : ContinuousOn A (Icc 0 b)) (hF : ContinuousOn F (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (linearLeftSol A F C)
      (A t * linearLeftSol A F C t + F t) (Icc 0 b) t := by
  have hbA := PeanoBaker.isBoundedIntegrableOn_of_continuousOn (ht.1.trans ht.2) hA
  have heq := linearLeftSol_eq_linearInhomSol_on F C hbA
  have hd := PeanoBaker.hasDerivWithinAt_linearInhomSol_of_continuousOn (A := fun s ↦
    mulLeftMatrixCLM n r 𝕜 (A s)) C ((mulLeftMatrixCLM n r 𝕜).continuous.comp_continuousOn hA)
    hF ht
  have hd' := hd.congr heq (heq ht)
  exact hd'.congr_deriv (by rw [mulLeftMatrixCLM_apply, ← heq ht])

/-- Classical `C¹` uniqueness on `[0, b]` for `Matrix.linearLeftSol`. -/
theorem eqOn_linearLeftSol_of_hasDerivWithinAt {A : ℝ → Matrix n n 𝕜}
    {F U : ℝ → Matrix n r 𝕜} {b : ℝ} {C : Matrix n r 𝕜} (hb : 0 ≤ b)
    (hA : ContinuousOn A (Icc 0 b)) (hF : ContinuousOn F (Icc 0 b))
    (hU_cont : ContinuousOn U (Icc 0 b)) (hU0 : U 0 = C)
    (hU_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt U (A t * U t + F t) (Icc 0 b) t) :
    EqOn U (linearLeftSol A F C) (Icc 0 b) := by
  have hbA := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb hA
  exact (PeanoBaker.eqOn_linearInhomSol_of_hasDerivWithinAt hb
    ((mulLeftMatrixCLM n r 𝕜).continuous.comp_continuousOn hA) hF hU_cont hU0 hU_deriv).trans
    (linearLeftSol_eq_linearInhomSol_on F C hbA).symm

end MatrixLinearLeft

/-! ### Two-sided Sylvester matrix ODEs -/

section SylvesterODE

variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [RCLike 𝕜]

private def sylvesterLinearOp (A : Matrix n n 𝕜) (B : Matrix m m 𝕜) :
    Matrix n m 𝕜 →L[ℝ] Matrix n m 𝕜 :=
  mulLeftMatrixCLM n m 𝕜 A + (mulRightMatrixCLM n m 𝕜).flip B

@[simp]
private lemma sylvesterLinearOp_apply (A : Matrix n n 𝕜) (B : Matrix m m 𝕜) (U : Matrix n m 𝕜) :
    sylvesterLinearOp A B U = A * U + U * B := by
  simp [sylvesterLinearOp]

private lemma caratheodoryLipschitz_sylvester {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix n m 𝕜} {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : IntegrableOn P (Icc 0 b) volume) :
    ODE.IsCaratheodoryLipschitzOn (fun s (U : Matrix n m 𝕜) ↦ A s * U + U * B s + P s) 0 b
      (fun s ↦ ‖sylvesterLinearOp (A s) (B s)‖) := by
  have hL : PeanoBaker.IsBoundedIntegrableOn (fun s ↦ sylvesterLinearOp (A s) (B s)) 0 b :=
    (hA.clm_comp (mulLeftMatrixCLM n m 𝕜)).add
      (hB.clm_comp (mulRightMatrixCLM n m 𝕜).flip)
  have hlin := ODE.isCaratheodoryLipschitzOn_linear (E := Matrix n m 𝕜)
    (A := fun s ↦ sylvesterLinearOp (A s) (B s)) hA.le
    hL.integrableOn.aestronglyMeasurable hL.integrableOn.norm hP
  simpa only [sylvesterLinearOp_apply] using hlin

variable [DecidableEq n] [DecidableEq m]

/-- Variation-of-parameters solution of the two-sided inhomogeneous Sylvester matrix ODE
`U'(t) = A(t) * U(t) + U(t) * B(t) + P(t)` with initial value `U(0) = C` in `Matrix n m 𝕜`. -/
@[expose] def sylvesterODESol (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix n m 𝕜) (C : Matrix n m 𝕜) (t : ℝ) : Matrix n m 𝕜 :=
  TauCeti.dysonSeriesLeft A t *
    (C + ∫ s in (0 : ℝ)..t,
      TauCeti.dysonSeries (-A) s * P s * TauCeti.dysonSeriesLeft (-B) s) *
    TauCeti.dysonSeries B t

/-- Definitional unfolding of `Matrix.sylvesterODESol`. -/
theorem sylvesterODESol_def (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix n m 𝕜) (C : Matrix n m 𝕜) (t : ℝ) :
    sylvesterODESol A B P C t =
      TauCeti.dysonSeriesLeft A t *
        (C + ∫ s in (0 : ℝ)..t,
          TauCeti.dysonSeries (-A) s * P s * TauCeti.dysonSeriesLeft (-B) s) *
        TauCeti.dysonSeries B t :=
  rfl

@[simp, grind =]
theorem sylvesterODESol_zero (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix n m 𝕜) (C : Matrix n m 𝕜) :
    sylvesterODESol A B P C 0 = C := by
  simp [sylvesterODESol_def]

private lemma integrableOn_sylvesterIntegrand {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix n m 𝕜} {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : IntegrableOn P (Icc 0 b) volume) :
    IntegrableOn (fun s ↦ TauCeti.dysonSeries (-A) s * P s * TauCeti.dysonSeriesLeft (-B) s)
      (Icc 0 b) volume := by
  have h1 : IntegrableOn (fun s ↦ TauCeti.dysonSeries (-A) s * P s) (Icc 0 b) volume :=
    integrableOn_bilinear_continuousOn_integrableOn (mulLeftMatrixCLM n m 𝕜)
      (PeanoBaker.continuousOn_dysonSeries_of_isBoundedIntegrableOn hA.neg) hP
  exact integrableOn_bilinear_continuousOn_integrableOn (mulRightMatrixCLM n m 𝕜).flip
    (PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hB.neg) h1

/-- Continuity of `Matrix.sylvesterODESol A B P C` on `[0, b]` for bounded integrable `A, B` and
Bochner integrable `P`. -/
theorem continuousOn_sylvesterODESol {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix n m 𝕜} {b : ℝ} (C : Matrix n m 𝕜)
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : IntegrableOn P (Icc 0 b) volume) :
    ContinuousOn (sylvesterODESol A B P C) (Icc 0 b) := by
  have hint := integrableOn_sylvesterIntegrand hA hB hP
  have hprim : ContinuousOn
      (fun t ↦ ∫ s in (0 : ℝ)..t,
        TauCeti.dysonSeries (-A) s * P s * TauCeti.dysonSeriesLeft (-B) s) (Icc 0 b) := by
    have hp := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hA.le ▸ hint)
    rwa [uIcc_of_le hA.le] at hp
  have hleft : ContinuousOn
      (fun t ↦ TauCeti.dysonSeriesLeft A t *
        (C + ∫ s in (0 : ℝ)..t,
          TauCeti.dysonSeries (-A) s * P s * TauCeti.dysonSeriesLeft (-B) s)) (Icc 0 b) :=
    ((mulLeftMatrixCLM n m 𝕜).continuous.comp_continuousOn
      (PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hA)).clm_apply
      (continuousOn_const.add hprim)
  exact ((mulRightMatrixCLM n m 𝕜).continuous.comp_continuousOn hleft).clm_apply
    (PeanoBaker.continuousOn_dysonSeries_of_isBoundedIntegrableOn hB)

/-- Absolute continuity of `Matrix.sylvesterODESol A B P C` on `[0, b]` for bounded integrable
`A, B` and Bochner integrable `P`. -/
theorem absolutelyContinuousOnInterval_sylvesterODESol {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix n m 𝕜} {b : ℝ} (C : Matrix n m 𝕜)
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : IntegrableOn P (Icc 0 b) volume) :
    AbsolutelyContinuousOnInterval (sylvesterODESol A B P C) 0 b := by
  have hint_iv : IntervalIntegrable
      (fun s ↦ TauCeti.dysonSeries (-A) s * P s * TauCeti.dysonSeriesLeft (-B) s) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hA.le).mpr
      (integrableOn_sylvesterIntegrand hA hB hP)
  have hW_ac : AbsolutelyContinuousOnInterval
      (fun t ↦ C + ∫ s in (0 : ℝ)..t,
        TauCeti.dysonSeries (-A) s * P s * TauCeti.dysonSeriesLeft (-B) s) 0 b :=
    ((LipschitzWith.const C).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hint_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hEW_ac := ac_bilinear (mulLeftMatrixCLM n m 𝕜)
    (PeanoBaker.absolutelyContinuousOnInterval_dysonSeriesLeft hA) hW_ac
  exact ac_bilinear (mulRightMatrixCLM n m 𝕜) hEW_ac
    (PeanoBaker.absolutelyContinuousOnInterval_dysonSeries hB)

private lemma sylvester_deriv_algebra {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix n m 𝕜} {C : Matrix n m 𝕜} {b t : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (ht : t ∈ Icc 0 b) :
    let g : Matrix n m 𝕜 :=
      TauCeti.dysonSeries (-A) t * P t * TauCeti.dysonSeriesLeft (-B) t
    let W : Matrix n m 𝕜 :=
      C + ∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-A) s * P s * TauCeti.dysonSeriesLeft (-B) s
    ((A t * TauCeti.dysonSeriesLeft A t) * W + TauCeti.dysonSeriesLeft A t * g) *
        TauCeti.dysonSeries B t +
      (TauCeti.dysonSeriesLeft A t * W) * (TauCeti.dysonSeries B t * B t) =
      A t * sylvesterODESol A B P C t + sylvesterODESol A B P C t * B t + P t := by
  intro g W
  have hrecA := PeanoBaker.dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn hA ht
  have hrecB := PeanoBaker.dysonSeriesLeft_neg_mul_dysonSeries_of_isBoundedIntegrableOn hB ht
  have hmid : TauCeti.dysonSeriesLeft A t * g * TauCeti.dysonSeries B t = P t := by
    calc TauCeti.dysonSeriesLeft A t *
          (TauCeti.dysonSeries (-A) t * P t * TauCeti.dysonSeriesLeft (-B) t) *
          TauCeti.dysonSeries B t
      _ = (TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeries (-A) t) * P t *
          (TauCeti.dysonSeriesLeft (-B) t * TauCeti.dysonSeries B t) := by
          simp only [Matrix.mul_assoc]
      _ = (1 : Matrix n n 𝕜) * P t * (1 : Matrix m m 𝕜) := by rw [hrecA, hrecB]
      _ = P t := by simp
  have h1 : (TauCeti.dysonSeriesLeft A t * W) * (TauCeti.dysonSeries B t * B t) =
      sylvesterODESol A B P C t * B t := by
    simp only [sylvesterODESol_def, W, Matrix.mul_assoc]
  have h2 : (A t * TauCeti.dysonSeriesLeft A t) * W * TauCeti.dysonSeries B t =
      A t * sylvesterODESol A B P C t := by
    simp only [sylvesterODESol_def, W, Matrix.mul_assoc]
  rw [Matrix.add_mul, hmid, h1, h2]
  abel

/-- Almost-everywhere differential equation
`U'(t) = A(t) * U(t) + U(t) * B(t) + P(t)` satisfied by `Matrix.sylvesterODESol A B P C` on
`[0, b]`. -/
theorem ae_hasDerivAt_sylvesterODESol {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix n m 𝕜} {b : ℝ} (C : Matrix n m 𝕜)
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : IntegrableOn P (Icc 0 b) volume) :
    ∀ᵐ t ∂volume.restrict (Icc 0 b),
      HasDerivAt (sylvesterODESol A B P C)
        (A t * sylvesterODESol A B P C t + sylvesterODESol A B P C t * B t + P t) t := by
  let W : ℝ → Matrix n m 𝕜 := fun t ↦
    C + ∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-A) s * P s * TauCeti.dysonSeriesLeft (-B) s
  have hint := integrableOn_sylvesterIntegrand hA hB hP
  have hW_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 b),
      HasDerivAt W (TauCeti.dysonSeries (-A) t * P t * TauCeti.dysonSeriesLeft (-B) t) t :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := W) hA.le hint).mpr fun t _ ↦ by simp [W]).2
  filter_upwards [PeanoBaker.ae_hasDerivAt_dysonSeriesLeft_of_isBoundedIntegrableOn hA,
    PeanoBaker.ae_hasDerivAt_dysonSeries_of_isBoundedIntegrableOn hB,
    hW_deriv, ae_restrict_mem measurableSet_Icc] with t hE hF hW ht
  let g : Matrix n m 𝕜 := TauCeti.dysonSeries (-A) t * P t * TauCeti.dysonSeriesLeft (-B) t
  have hEW : HasDerivAt (fun s ↦ TauCeti.dysonSeriesLeft A s * W s)
      ((A t * TauCeti.dysonSeriesLeft A t) * W t + TauCeti.dysonSeriesLeft A t * g) t :=
    (((mulLeftMatrixCLM n m 𝕜).hasFDerivAt.comp_hasDerivAt t hE).clm_apply hW).congr_deriv
      (by simp [g, add_comm])
  have hEWF : HasDerivAt (sylvesterODESol A B P C)
      (((A t * TauCeti.dysonSeriesLeft A t) * W t + TauCeti.dysonSeriesLeft A t * g) *
          TauCeti.dysonSeries B t +
        (TauCeti.dysonSeriesLeft A t * W t) * (TauCeti.dysonSeries B t * B t)) t :=
    (((mulRightMatrixCLM n m 𝕜).hasFDerivAt.comp_hasDerivAt t hEW).clm_apply hF).congr_deriv
      (by simp [Matrix.add_mul, add_comm])
  exact hEWF.congr_deriv (sylvester_deriv_algebra hA hB ht)

private lemma sylvesterODESol_eq_add_intervalIntegral {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix n m 𝕜} {b : ℝ} (C : Matrix n m 𝕜)
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : IntegrableOn P (Icc 0 b) volume) :
    ∀ t ∈ Icc 0 b, sylvesterODESol A B P C t = C + ∫ s in (0 : ℝ)..t,
      (A s * sylvesterODESol A B P C s + sylvesterODESol A B P C s * B s + P s) := by
  have hf := caratheodoryLipschitz_sylvester hA hB hP
  have hint := hf.integrableOn_comp (continuousOn_sylvesterODESol C hA hB hP)
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := sylvesterODESol A B P C) hA.le hint).mp
    ⟨absolutelyContinuousOnInterval_sylvesterODESol C hA hB hP,
      ae_hasDerivAt_sylvesterODESol C hA hB hP⟩
  intro t ht
  simpa only [sylvesterODESol_zero] using heq t ht

/-- **Carathéodory integral characterization for two-sided Sylvester matrix ODEs**: on `[0, b]`,
`U` is continuous with `U 0 = C` and solves
`U t = C + ∫ s in 0..t, (A s * U s + U s * B s + P s)` if and only if `U` agrees on `[0, b]` with
`Matrix.sylvesterODESol A B P C`. -/
theorem caratheodorySylvester_iff {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P U : ℝ → Matrix n m 𝕜} {b : ℝ} {C : Matrix n m 𝕜}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : IntegrableOn P (Icc 0 b) volume) :
    (ContinuousOn U (Icc 0 b) ∧ U 0 = C ∧
      ∀ t ∈ Icc 0 b, U t = C + ∫ s in (0 : ℝ)..t, (A s * U s + U s * B s + P s)) ↔
      EqOn U (sylvesterODESol A B P C) (Icc 0 b) := by
  have hf := caratheodoryLipschitz_sylvester hA hB hP
  constructor
  · rintro ⟨hU_cont, _, hU_int⟩
    have h1 := hf.eqOn_forwardSol_of_eq_add_intervalIntegral hU_cont hU_int
    have h2 := hf.eqOn_forwardSol_of_eq_add_intervalIntegral
      (continuousOn_sylvesterODESol C hA hB hP)
      (sylvesterODESol_eq_add_intervalIntegral C hA hB hP)
    exact h1.trans h2.symm
  · intro heq
    refine ⟨(continuousOn_sylvesterODESol C hA hB hP).congr heq,
      (heq (left_mem_Icc.mpr hA.le)).trans (sylvesterODESol_zero A B P C), fun t ht ↦ ?_⟩
    rw [heq ht, sylvesterODESol_eq_add_intervalIntegral C hA hB hP t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc 0 b := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    rw [heq hs_mem]

/-- **AC / almost-everywhere derivative characterization for two-sided Sylvester matrix ODEs**:
on `[0, b]`, `U` is absolutely continuous with `U 0 = C` and satisfies
`HasDerivAt U (A t * U t + U t * B t + P t) t` almost everywhere on `[0, b]` if and only if `U`
agrees on `[0, b]` with `Matrix.sylvesterODESol A B P C`. -/
theorem ac_ae_hasDerivAt_sylvester_iff {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P U : ℝ → Matrix n m 𝕜} {b : ℝ} {C : Matrix n m 𝕜}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : IntegrableOn P (Icc 0 b) volume) :
    (AbsolutelyContinuousOnInterval U 0 b ∧ U 0 = C ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 b), HasDerivAt U (A t * U t + U t * B t + P t) t) ↔
      EqOn U (sylvesterODESol A B P C) (Icc 0 b) := by
  have hf := caratheodoryLipschitz_sylvester hA hB hP
  constructor
  · rintro ⟨hU_ac, hU0, hU_deriv⟩
    have hU_cont : ContinuousOn U (Icc 0 b) :=
      hU_ac.continuousOn'.mono (uIcc_of_le hA.le).symm.subset
    have hint := hf.integrableOn_comp hU_cont
    have hU_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := U) hA.le hint).mp ⟨hU_ac, hU_deriv⟩
    exact (caratheodorySylvester_iff hA hB hP).mp
      ⟨hU_cont, hU0, fun t ht ↦ by simpa only [hU0] using hU_int t ht⟩
  · intro heq
    have hU_ac : AbsolutelyContinuousOnInterval U 0 b :=
      (absolutelyContinuousOnInterval_sylvesterODESol C hA hB hP).congr fun _ ht ↦
        (heq (uIcc_of_le hA.le ▸ ht)).symm
    have hU0 : U 0 = C := (heq (left_mem_Icc.mpr hA.le)).trans (sylvesterODESol_zero A B P C)
    have hd_sol := ae_hasDerivAt_sylvesterODESol C hA hB hP
    have hd_U := ae_hasDerivAt_congr_of_eqOn heq hd_sol
    refine ⟨hU_ac, hU0, ?_⟩
    filter_upwards [hd_U, ae_restrict_mem measurableSet_Icc] with t ht hmem
    rwa [← heq hmem] at ht

/-- Classical `C¹` regularity on `[0, b]` for `Matrix.sylvesterODESol`: when `A`, `B`, and `P`
are continuous on `[0, b]`, `HasDerivWithinAt` holds at every `t ∈ [0, b]`. -/
theorem hasDerivWithinAt_sylvesterODESol_of_continuousOn {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix n m 𝕜} {b t : ℝ} (C : Matrix n m 𝕜)
    (hA : ContinuousOn A (Icc 0 b)) (hB : ContinuousOn B (Icc 0 b))
    (hP : ContinuousOn P (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (sylvesterODESol A B P C)
      (A t * sylvesterODESol A B P C t + sylvesterODESol A B P C t * B t + P t) (Icc 0 b) t := by
  have hb : 0 ≤ b := ht.1.trans ht.2
  have hbA := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb hA
  have hbB := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb hB
  let g : ℝ → Matrix n m 𝕜 :=
    fun s ↦ TauCeti.dysonSeries (-A) s * P s * TauCeti.dysonSeriesLeft (-B) s
  have hg : ContinuousOn g (Icc 0 b) := by
    have hg1 : ContinuousOn (fun s ↦ TauCeti.dysonSeries (-A) s * P s) (Icc 0 b) :=
      ((mulLeftMatrixCLM n m 𝕜).continuous.comp_continuousOn
        (PeanoBaker.continuousOn_dysonSeries_of_isBoundedIntegrableOn hbA.neg)).clm_apply hP
    exact ((mulRightMatrixCLM n m 𝕜).continuous.comp_continuousOn hg1).clm_apply
      (PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hbB.neg)
  let W : ℝ → Matrix n m 𝕜 := fun r ↦ C + ∫ s in (0 : ℝ)..r, g s
  have hW : HasDerivWithinAt W (g t) (Icc 0 b) t :=
    (hasDerivWithinAt_primitive_of_continuousOn hg ht).const_add C
  have hE := PeanoBaker.hasDerivWithinAt_dysonSeriesLeft_of_continuousOn hA ht
  have hF := PeanoBaker.hasDerivWithinAt_dysonSeries_of_continuousOn hB ht
  have hEW : HasDerivWithinAt (fun r ↦ TauCeti.dysonSeriesLeft A r * W r)
      ((A t * TauCeti.dysonSeriesLeft A t) * W t + TauCeti.dysonSeriesLeft A t * g t)
      (Icc 0 b) t :=
    (((mulLeftMatrixCLM n m 𝕜).hasFDerivAt.comp_hasDerivWithinAt t hE).clm_apply hW).congr_deriv
      (by simp [add_comm])
  have hEWF : HasDerivWithinAt (sylvesterODESol A B P C)
      (((A t * TauCeti.dysonSeriesLeft A t) * W t + TauCeti.dysonSeriesLeft A t * g t) *
          TauCeti.dysonSeries B t +
        (TauCeti.dysonSeriesLeft A t * W t) * (TauCeti.dysonSeries B t * B t)) (Icc 0 b) t :=
    (((mulRightMatrixCLM n m 𝕜).hasFDerivAt.comp_hasDerivWithinAt t hEW).clm_apply hF).congr_deriv
      (by simp [Matrix.add_mul, add_comm])
  exact hEWF.congr_deriv (sylvester_deriv_algebra hbA hbB ht)

/-- Classical `C¹` uniqueness on `[0, b]` for `Matrix.sylvesterODESol`. -/
theorem eqOn_sylvesterODESol_of_hasDerivWithinAt {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P U : ℝ → Matrix n m 𝕜} {b : ℝ} {C : Matrix n m 𝕜} (hb : 0 ≤ b)
    (hA : ContinuousOn A (Icc 0 b)) (hB : ContinuousOn B (Icc 0 b))
    (hP : ContinuousOn P (Icc 0 b)) (hU_cont : ContinuousOn U (Icc 0 b)) (hU0 : U 0 = C)
    (hU_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt U (A t * U t + U t * B t + P t) (Icc 0 b) t) :
    EqOn U (sylvesterODESol A B P C) (Icc 0 b) := by
  have hbA := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb hA
  have hbB := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb hB
  have hAU : ContinuousOn (fun s ↦ A s * U s) (Icc 0 b) :=
    ((mulLeftMatrixCLM n m 𝕜).continuous.comp_continuousOn hA).clm_apply hU_cont
  have hUB : ContinuousOn (fun s ↦ U s * B s) (Icc 0 b) :=
    ((mulRightMatrixCLM n m 𝕜).continuous.comp_continuousOn hU_cont).clm_apply hB
  have hRHS : ContinuousOn (fun s ↦ A s * U s + U s * B s + P s) (Icc 0 b) :=
    ContinuousOn.add (ContinuousOn.add hAU hUB) hP
  have hU_int := eq_add_integral_of_hasDerivWithinAt_Icc hU_cont hRHS hU_deriv
  exact (caratheodorySylvester_iff hbA hbB hP.integrableOn_Icc).mp
    ⟨hU_cont, hU0, fun t ht ↦ by rw [← hU0]; exact hU_int t ht⟩

/-- When `B = 0`, `Matrix.sylvesterODESol A 0 P C t` specializes to
`Matrix.linearLeftSol A P C t`. -/
theorem sylvesterODESol_eq_linearLeftSol_of_zero (A : ℝ → Matrix n n 𝕜) (P : ℝ → Matrix n m 𝕜)
    (C : Matrix n m 𝕜) (t : ℝ) :
    sylvesterODESol A 0 P C t = linearLeftSol A P C t := by
  have hd0 : ∀ s : ℝ, TauCeti.dysonSeries (0 : ℝ → Matrix m m 𝕜) s = 1 := fun s ↦ by
    rw [PeanoBaker.dysonSeries_eq_tsum_dysonTerm, tsum_eq_single 0]
    · simp
    · intro k hk
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [TauCeti.dysonTerm_succ]
  have hdL0 : ∀ s : ℝ, TauCeti.dysonSeriesLeft (0 : ℝ → Matrix m m 𝕜) s = 1 := fun s ↦ by
    have h0 : (0 : ℝ → Matrix m m 𝕜) = fun _ ↦ 0 := rfl
    rw [h0, TauCeti.dysonSeriesLeft_const, smul_zero, NormedSpace.exp_zero]
  simp [sylvesterODESol_def, linearLeftSol_def, neg_zero, hd0, hdL0]

end SylvesterODE

/-! ### Nilpotent lower-triangular block evaluation -/

section NilpotentBlock

variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [RCLike 𝕜]

private lemma fromBlocks_zero_zero_zero_mul (M N : Matrix m n 𝕜) :
    Matrix.fromBlocks (0 : Matrix n n 𝕜) (0 : Matrix n m 𝕜) M (0 : Matrix m m 𝕜) *
      Matrix.fromBlocks (0 : Matrix n n 𝕜) (0 : Matrix n m 𝕜) N (0 : Matrix m m 𝕜) = 0 := by
  simp [Matrix.fromBlocks_multiply]

private def fromBlocks₂₁CLM :
    Matrix m n 𝕜 →L[ℝ] Matrix (n ⊕ m) (n ⊕ m) 𝕜 where
  toLinearMap :=
    { toFun := fun R ↦ Matrix.fromBlocks 0 0 R 0
      map_add' := fun X Y ↦ by simp [Matrix.fromBlocks_add]
      map_smul' := fun c X ↦ by simp [Matrix.fromBlocks_smul] }
  cont := by
    rw [Matrix.linftyOpTopologicalSpace_eq m n 𝕜,
      Matrix.linftyOpTopologicalSpace_eq (n ⊕ m) (n ⊕ m) 𝕜]
    refine continuous_matrix fun i j ↦ ?_
    cases i <;> cases j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id.matrix_elem _ _
    · exact continuous_const

@[simp]
private lemma fromBlocks₂₁CLM_apply (R : Matrix m n 𝕜) :
    fromBlocks₂₁CLM (n := n) (m := m) (𝕜 := 𝕜) R = Matrix.fromBlocks 0 0 R 0 := rfl

variable [DecidableEq n] [DecidableEq m]

/-- Iterated left Dyson integrals of a strictly lower-triangular block path
`t ↦ Matrix.fromBlocks 0 0 (R t) 0`: equal to `1` for `k = 0`, `fromBlocks 0 0 (∫ 0..t, R) 0` for
`k = 1`, and `0` for `k ≥ 2`. -/
theorem dysonTermLeft_fromBlocks_zero_zero_zero {R : ℝ → Matrix m n 𝕜} {b : ℝ}
    (hR : PeanoBaker.IsBoundedIntegrableOn R 0 b) {t : ℝ} (ht : t ∈ Icc 0 b) :
    PeanoBaker.dysonTermLeft
        (fun s ↦ Matrix.fromBlocks (0 : Matrix n n 𝕜) 0 (R s) (0 : Matrix m m 𝕜)) 0 t = 1 ∧
      PeanoBaker.dysonTermLeft
        (fun s ↦ Matrix.fromBlocks (0 : Matrix n n 𝕜) 0 (R s) (0 : Matrix m m 𝕜)) 1 t =
        Matrix.fromBlocks 0 0 (∫ s in (0 : ℝ)..t, R s) 0 ∧
      ∀ k : ℕ, PeanoBaker.dysonTermLeft
        (fun s ↦ Matrix.fromBlocks (0 : Matrix n n 𝕜) 0 (R s) (0 : Matrix m m 𝕜)) (k + 2) t =
        0 := by
  let L := fromBlocks₂₁CLM (n := n) (m := m) (𝕜 := 𝕜)
  let P : ℝ → Matrix (n ⊕ m) (n ⊕ m) 𝕜 := fun s ↦ Matrix.fromBlocks 0 0 (R s) 0
  have h1 : ∀ u ∈ Icc 0 b, PeanoBaker.dysonTermLeft P 1 u =
      Matrix.fromBlocks 0 0 (∫ s in (0 : ℝ)..u, R s) 0 := by
    intro u hu
    rw [PeanoBaker.dysonTermLeft_succ]
    simp only [PeanoBaker.dysonTermLeft_zero, mul_one]
    have hcomm := L.intervalIntegral_comp_comm
      (hR.intervalIntegrable_of_mem (left_mem_Icc.mpr hR.le) hu)
    simpa only [L, P, fromBlocks₂₁CLM_apply] using hcomm
  refine ⟨PeanoBaker.dysonTermLeft_zero P t, h1 t ht, fun k ↦ ?_⟩
  induction k generalizing t with
  | zero =>
    change PeanoBaker.dysonTermLeft P 2 t = 0
    rw [PeanoBaker.dysonTermLeft_succ]
    have hcongr : ∀ s ∈ uIcc 0 t, P s * PeanoBaker.dysonTermLeft P 1 s = 0 := by
      intro s hs
      have hs_mem : s ∈ Icc 0 b := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
      rw [h1 s hs_mem]
      exact fromBlocks_zero_zero_zero_mul (R s) _
    rw [intervalIntegral.integral_congr hcongr]
    simp
  | succ k ih =>
    change PeanoBaker.dysonTermLeft P (k + 3) t = 0
    rw [PeanoBaker.dysonTermLeft_succ]
    have hcongr : ∀ s ∈ uIcc 0 t, P s * PeanoBaker.dysonTermLeft P (k + 2) s = 0 := by
      intro s hs
      have hs_mem : s ∈ Icc 0 b := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
      have h0 : PeanoBaker.dysonTermLeft P (k + 2) s = 0 := ih hs_mem
      rw [h0, mul_zero]
    rw [intervalIntegral.integral_congr hcongr]
    simp

/-- Iterated right Dyson integrals of a strictly lower-triangular block path
`t ↦ Matrix.fromBlocks 0 0 (R t) 0`: equal to `1` for `k = 0`, `fromBlocks 0 0 (∫ 0..t, R) 0` for
`k = 1`, and `0` for `k ≥ 2`. -/
theorem dysonTerm_fromBlocks_zero_zero_zero {R : ℝ → Matrix m n 𝕜} {b : ℝ}
    (hR : PeanoBaker.IsBoundedIntegrableOn R 0 b) {t : ℝ} (ht : t ∈ Icc 0 b) :
    TauCeti.dysonTerm
        (fun s ↦ Matrix.fromBlocks (0 : Matrix n n 𝕜) 0 (R s) (0 : Matrix m m 𝕜)) 0 t = 1 ∧
      TauCeti.dysonTerm
        (fun s ↦ Matrix.fromBlocks (0 : Matrix n n 𝕜) 0 (R s) (0 : Matrix m m 𝕜)) 1 t =
        Matrix.fromBlocks 0 0 (∫ s in (0 : ℝ)..t, R s) 0 ∧
      ∀ k : ℕ, TauCeti.dysonTerm
        (fun s ↦ Matrix.fromBlocks (0 : Matrix n n 𝕜) 0 (R s) (0 : Matrix m m 𝕜)) (k + 2) t =
        0 := by
  let L := fromBlocks₂₁CLM (n := n) (m := m) (𝕜 := 𝕜)
  let P : ℝ → Matrix (n ⊕ m) (n ⊕ m) 𝕜 := fun s ↦ Matrix.fromBlocks 0 0 (R s) 0
  have h1 : ∀ u ∈ Icc 0 b, TauCeti.dysonTerm P 1 u =
      Matrix.fromBlocks 0 0 (∫ s in (0 : ℝ)..u, R s) 0 := by
    intro u hu
    rw [TauCeti.dysonTerm_succ]
    simp only [TauCeti.dysonTerm_zero, one_mul]
    have hcomm := L.intervalIntegral_comp_comm
      (hR.intervalIntegrable_of_mem (left_mem_Icc.mpr hR.le) hu)
    simpa only [L, P, fromBlocks₂₁CLM_apply] using hcomm
  refine ⟨TauCeti.dysonTerm_zero P t, h1 t ht, fun k ↦ ?_⟩
  induction k generalizing t with
  | zero =>
    change TauCeti.dysonTerm P 2 t = 0
    rw [TauCeti.dysonTerm_succ]
    have hcongr : ∀ s ∈ uIcc 0 t, TauCeti.dysonTerm P 1 s * P s = 0 := by
      intro s hs
      have hs_mem : s ∈ Icc 0 b := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
      rw [h1 s hs_mem]
      exact fromBlocks_zero_zero_zero_mul _ (R s)
    rw [intervalIntegral.integral_congr hcongr]
    simp
  | succ k ih =>
    change TauCeti.dysonTerm P (k + 3) t = 0
    rw [TauCeti.dysonTerm_succ]
    have hcongr : ∀ s ∈ uIcc 0 t, TauCeti.dysonTerm P (k + 2) s * P s = 0 := by
      intro s hs
      have hs_mem : s ∈ Icc 0 b := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
      have h0 : TauCeti.dysonTerm P (k + 2) s = 0 := ih hs_mem
      rw [h0, zero_mul]
    rw [intervalIntegral.integral_congr hcongr]
    simp

private lemma tsum_pair_of_ge_two_zero {G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    {f : ℕ → G} (h : ∀ k : ℕ, f (k + 2) = 0) :
    (∑' k : ℕ, f k) = f 0 + f 1 := by
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
    rcases k with _ | _ | k
    · exact absurd (by simp) hk
    · exact absurd (by simp) hk
    · exact h k]
  simp [Finset.sum_range_succ]

/-- Exact closed form of `TauCeti.dysonSeriesLeft` for a bounded integrable strictly
lower-triangular block path `t ↦ Matrix.fromBlocks 0 0 (R t) 0` on `[0, b]`. -/
theorem dysonSeriesLeft_fromBlocks_zero_zero_zero {R : ℝ → Matrix m n 𝕜} {b t : ℝ}
    (hR : PeanoBaker.IsBoundedIntegrableOn R 0 b) (ht : t ∈ Icc 0 b) :
    TauCeti.dysonSeriesLeft
        (fun s ↦ Matrix.fromBlocks (0 : Matrix n n 𝕜) 0 (R s) (0 : Matrix m m 𝕜)) t =
      Matrix.fromBlocks (1 : Matrix n n 𝕜) 0 (∫ s in (0 : ℝ)..t, R s) (1 : Matrix m m 𝕜) := by
  obtain ⟨h0, h1, hge⟩ := dysonTermLeft_fromBlocks_zero_zero_zero (n := n) hR ht
  rw [PeanoBaker.dysonSeriesLeft_eq_tsum_dysonTermLeft, tsum_pair_of_ge_two_zero hge, h0, h1,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  simp

/-- Exact closed form of `TauCeti.dysonSeries` for a bounded integrable strictly
lower-triangular block path `t ↦ Matrix.fromBlocks 0 0 (R t) 0` on `[0, b]`. -/
theorem dysonSeries_fromBlocks_zero_zero_zero {R : ℝ → Matrix m n 𝕜} {b t : ℝ}
    (hR : PeanoBaker.IsBoundedIntegrableOn R 0 b) (ht : t ∈ Icc 0 b) :
    TauCeti.dysonSeries
        (fun s ↦ Matrix.fromBlocks (0 : Matrix n n 𝕜) 0 (R s) (0 : Matrix m m 𝕜)) t =
      Matrix.fromBlocks (1 : Matrix n n 𝕜) 0 (∫ s in (0 : ℝ)..t, R s) (1 : Matrix m m 𝕜) := by
  obtain ⟨h0, h1, hge⟩ := dysonTerm_fromBlocks_zero_zero_zero (n := n) hR ht
  rw [PeanoBaker.dysonSeries_eq_tsum_dysonTerm, tsum_pair_of_ge_two_zero hge, h0, h1,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  simp

/-- Exact closed form of `NormedSpace.exp (∫ s in 0..t, fromBlocks 0 0 (R s) 0)` for a bounded
integrable path `R` on `[0, b]`. -/
theorem exp_integral_fromBlocks_zero_zero_zero {R : ℝ → Matrix m n 𝕜} {b t : ℝ}
    (hR : PeanoBaker.IsBoundedIntegrableOn R 0 b) (ht : t ∈ Icc 0 b) :
    NormedSpace.exp
        (∫ s in (0 : ℝ)..t, Matrix.fromBlocks (0 : Matrix n n 𝕜) 0 (R s) (0 : Matrix m m 𝕜)) =
      Matrix.fromBlocks (1 : Matrix n n 𝕜) 0 (∫ s in (0 : ℝ)..t, R s) (1 : Matrix m m 𝕜) := by
  let L := fromBlocks₂₁CLM (n := n) (m := m) (𝕜 := 𝕜)
  have hp : PeanoBaker.IsBoundedIntegrableOn
      (fun s ↦ Matrix.fromBlocks (0 : Matrix n n 𝕜) 0 (R s) (0 : Matrix m m 𝕜)) 0 b :=
    hR.clm_comp L
  have hcomm : ∀ u ∈ Icc 0 b,
      Commute (Matrix.fromBlocks (0 : Matrix n n 𝕜) 0 (R u) (0 : Matrix m m 𝕜))
        (∫ s in (0 : ℝ)..u, Matrix.fromBlocks (0 : Matrix n n 𝕜) 0 (R s) (0 : Matrix m m 𝕜)) := by
    intro u hu
    have hint : (∫ s in (0 : ℝ)..u,
        Matrix.fromBlocks (0 : Matrix n n 𝕜) 0 (R s) (0 : Matrix m m 𝕜)) =
        Matrix.fromBlocks 0 0 (∫ s in (0 : ℝ)..u, R s) 0 := by
      simpa only [L, fromBlocks₂₁CLM_apply] using
        L.intervalIntegral_comp_comm
          (hR.intervalIntegrable_of_mem (left_mem_Icc.mpr hR.le) hu)
    rw [hint, Commute, SemiconjBy, fromBlocks_zero_zero_zero_mul, fromBlocks_zero_zero_zero_mul]
  have hexp := PeanoBaker.dysonSeriesLeft_eq_exp_integral_of_commute hp hcomm ht
  rw [← hexp, dysonSeriesLeft_fromBlocks_zero_zero_zero hR ht]

end NilpotentBlock

/-! ### Concrete non-constant `2 × 2` witness on `[0, 1]` -/

section Witness

/-- Non-constant strictly lower-triangular `2 × 2` matrix path `[[0, 0], [2t, 0]]` on `ℝ`. -/
@[expose] def nilpotentLowerPath (t : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0 0 (Matrix.of fun _ _ : Fin 1 ↦ 2 * t) 0

/-- Definitional unfolding of `Matrix.nilpotentLowerPath`. -/
theorem nilpotentLowerPath_def (t : ℝ) :
    nilpotentLowerPath t = Matrix.fromBlocks 0 0 (Matrix.of fun _ _ : Fin 1 ↦ 2 * t) 0 := rfl

@[simp, grind =]
theorem nilpotentLowerPath_apply (t : ℝ) (i j : Fin 1 ⊕ Fin 1) :
    nilpotentLowerPath t i j =
      match i, j with
      | Sum.inr _, Sum.inl _ => 2 * t
      | _, _ => 0 := by
  rcases i with _ | _ <;> rcases j with _ | _ <;> simp [nilpotentLowerPath_def]

/-- Explicit non-constant `2 × 2` witness on `[0, 1]`: `nilpotentLowerPath` is non-constant, its
Dyson series and exponential integral at `t = 1` equal the lower-unitriangular block matrix with all
lower-triangular blocks equal to `1`, and the two-sided Sylvester solution
`sylvesterODESol nilpotentLowerPath (-nilpotentLowerPath) 1 0` at `t = 1` evaluates to `1`
(distinct from its initial value `0`). -/
theorem sylvesterNilpotentWitness_eval :
    let blockOne : Matrix (Fin 1) (Fin 1) ℝ := 1
    nilpotentLowerPath 1 ≠ nilpotentLowerPath 0 ∧
      TauCeti.dysonSeriesLeft nilpotentLowerPath 1 =
        Matrix.fromBlocks blockOne 0 blockOne blockOne ∧
      TauCeti.dysonSeries nilpotentLowerPath 1 =
        Matrix.fromBlocks blockOne 0 blockOne blockOne ∧
      NormedSpace.exp (∫ s in (0 : ℝ)..1, nilpotentLowerPath s) =
        Matrix.fromBlocks blockOne 0 blockOne blockOne ∧
      sylvesterODESol nilpotentLowerPath (-nilpotentLowerPath) 1 0 1 = 1 ∧
      sylvesterODESol nilpotentLowerPath (-nilpotentLowerPath) 1 0 1 ≠
        sylvesterODESol nilpotentLowerPath (-nilpotentLowerPath) 1 0 0 := by
  intro blockOne
  have hne : nilpotentLowerPath 1 ≠ nilpotentLowerPath 0 := by
    intro h
    have hval := congrArg (fun M ↦ M (Sum.inr 0) (Sum.inl 0)) h
    simp at hval
  let R : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of fun _ _ ↦ 2 * t
  have hR_cont : Continuous R := by
    rw [Matrix.linftyOpTopologicalSpace_eq (Fin 1) (Fin 1) ℝ]
    exact continuous_matrix fun _ _ ↦ by fun_prop
  have hR_bp : PeanoBaker.IsBoundedIntegrableOn R 0 1 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn zero_le_one hR_cont.continuousOn
  have hint_R : (∫ s in (0 : ℝ)..1, R s) = blockOne := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    let e : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun M ↦ M 0 0
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        cont := by
          rw [Matrix.linftyOpTopologicalSpace_eq (Fin 1) (Fin 1) ℝ]
          exact (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1)) }
    have hev : (∫ s in (0 : ℝ)..1, R s) 0 0 = ∫ s in (0 : ℝ)..1, R s 0 0 :=
      (e.intervalIntegral_comp_comm hR_bp.intervalIntegrable).symm
    rw [hev]
    have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := fun s ↦ by
      simpa using hasDerivAt_pow 2 s
    have h2s : (∫ s in (0 : ℝ)..1, R s 0 0) = 1 := by
      change (∫ s in (0 : ℝ)..1, 2 * s) = 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      norm_num
    simpa [blockOne] using h2s
  have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hEL := dysonSeriesLeft_fromBlocks_zero_zero_zero (n := Fin 1) hR_bp ht1
  have hER := dysonSeries_fromBlocks_zero_zero_zero (n := Fin 1) hR_bp ht1
  have hExp := exp_integral_fromBlocks_zero_zero_zero (n := Fin 1) hR_bp ht1
  rw [hint_R] at hEL hER hExp
  have hA_cont : ContinuousOn nilpotentLowerPath (Icc 0 1) :=
    ((fromBlocks₂₁CLM (n := Fin 1) (m := Fin 1) (𝕜 := ℝ)).continuous.comp hR_cont).continuousOn
  let P1 : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
  let U : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun t ↦ t • 1
  have hU_cont : ContinuousOn U (Icc 0 1) :=
    (continuous_id.smul continuous_const).continuousOn
  have hU0 : U 0 = 0 := by simp [U]
  have hP1_cont : ContinuousOn P1 (Icc 0 1) := continuousOn_const
  have hU_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U
        (nilpotentLowerPath t * U t + U t * (-nilpotentLowerPath) t + P1 t)
        (Icc 0 1) t := by
    intro t _
    have hd : HasDerivWithinAt U ((1 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))
        (Icc 0 1) t := (hasDerivWithinAt_id t (Icc 0 1)).smul_const 1
    refine hd.congr_deriv ?_
    simp [U, P1]
  have hsylv_eq := eqOn_sylvesterODESol_of_hasDerivWithinAt zero_le_one hA_cont hA_cont.neg
    hP1_cont hU_cont hU0 hU_deriv ht1
  have hsylv1 : sylvesterODESol nilpotentLowerPath (-nilpotentLowerPath) 1 0 1 = 1 := by
    simpa only [U, one_smul, P1] using hsylv_eq.symm
  refine ⟨hne, hEL, hER, hExp, hsylv1, ?_⟩
  rw [hsylv1, sylvesterODESol_zero]
  intro h10
  have hval := congrArg (fun M ↦ M (Sum.inl 0) (Sum.inl 0)) h10
  simp at hval

end Witness

end Matrix

end
