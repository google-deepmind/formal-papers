/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Global $L^1_{\mathrm{loc}}$ Linear Propagators, Variation of Constants, and Volterra Comparison

Extends the compact-interval $L^1$-Carathéodory linear propagator `ODE.l1LinearPropagator` to
locally integrable operator families `A : ℝ → E →L[ℝ] E` on a real Banach space `E`:

1. **Global $L^1_{\mathrm{loc}}$ propagator groupoid and calculus**: global cocycle law,
   invertibility, topological linear isomorphism `ODE.l1LinearPropagatorEquiv`, joint continuity
   in `(t, s)`, and forward/backward absolute continuity with a.e.\ backward derivative
   `(d/ds) U_A(t, s) = -U_A(t, s) ∘L A(s)`.
2. **Inhomogeneous $L^1_{\mathrm{loc}}$ Carathéodory equations**: variation-of-constants operator
   `ODE.l1VariationOfConstants`, Duhamel equivalence in both Volterra integral and
   AC/a.e.-derivative forms, interval and global uniqueness, and flow cocycle law.
3. **Periodic $L^1_{\mathrm{loc}}$ systems and Floquet cocycles**: period-shift and integer-shift
   invariance, monodromy conjugation, integer-power equivalence cocycle, and the Bloch--Floquet
   multiplier equivalence `ODE.exists_ne_zero_ae_hasDerivAt_and_add_eq_smul_iff`.
4. **Comparison inequalities**: scalar $L^1$ linear differential inequality comparison, forced
   Coppel--Lozinskii logarithmic-norm bounds, and nonautonomous $L^1$ Volterra convolution bounds.
5. **Discontinuous witnesses**: explicit indicator-weighted inhomogeneous witness with exact
   Coppel--Lozinskii equality attainment, $2$-periodic discontinuous $2 \times 2$ square-wave
   monodromy and Floquet multiplier witness, and non-periodic separation witness.

## Main declarations

* `ODE.l1LinearPropagator_comp_of_locallyIntegrable`, `ODE.l1LinearPropagator_inv`,
  `ODE.isUnit_l1LinearPropagator_of_locallyIntegrable`, `ODE.l1LinearPropagatorEquiv`,
  `ODE.l1LinearPropagatorEquiv_def`, `ODE.l1LinearPropagatorEquiv_apply`,
  `ODE.l1LinearPropagatorEquiv_symm_apply`, `ODE.toContinuousLinearMap_l1LinearPropagatorEquiv`,
  `ODE.l1LinearPropagatorEquiv_symm`, `ODE.l1LinearPropagatorEquiv_self`,
  `ODE.l1LinearPropagatorEquiv_mul`.
* `ODE.absolutelyContinuousOnInterval_l1LinearPropagator_of_locallyIntegrable`,
  `ODE.ae_hasDerivAt_l1LinearPropagator_of_locallyIntegrable`,
  `ODE.continuous_l1LinearPropagator_left`, `ODE.continuous_l1LinearPropagator_right`,
  `ODE.continuous_l1LinearPropagator`,
  `ODE.absolutelyContinuousOnInterval_l1LinearPropagator_right`,
  `ODE.ae_hasDerivAt_l1LinearPropagator_right`,
  `ODE.l1LinearPropagator_apply_eq_add_intervalIntegral`.
* `ODE.l1VariationOfConstants`, `ODE.l1VariationOfConstants_def`,
  `ODE.l1VariationOfConstants_self`, `ODE.intervalIntegrable_l1LinearPropagator_apply`,
  `ODE.l1VariationOfConstants_eq_comp_add_integral`,
  `ODE.absolutelyContinuousOnInterval_l1VariationOfConstants`,
  `ODE.ae_hasDerivAt_l1VariationOfConstants`, `ODE.l1VariationOfConstants_eq_add_intervalIntegral`,
  `ODE.l1VariationOfConstants_eq_iff_eq_add_intervalIntegral`,
  `ODE.l1VariationOfConstants_eq_iff_ae_hasDerivAt`, `ODE.existsUnique_eqOn_l1VariationOfConstants`,
  `ODE.existsUnique_ae_hasDerivAt_l1VariationOfConstants`, `ODE.l1VariationOfConstants_comp`.
* `ODE.l1LinearPropagator_add_period`, `ODE.l1LinearPropagator_add_int_mul`,
  `ODE.l1LinearPropagator_monodromy_conj`, `ODE.l1LinearPropagatorEquiv_int_mul_add`,
  `ODE.l1LinearPropagator_nat_mul`, `ODE.exists_ne_zero_ae_hasDerivAt_and_add_eq_smul_iff`,
  `ODE.l1VariationOfConstants_add_period`.
* `ODE.le_exp_integral_add_integral_of_ae_deriv_le`,
  `ODE.norm_le_exp_integral_logNorm_add_integral_norm`, `ODE.norm_l1VariationOfConstants_le`,
  `ODE.le_add_integral_exp_mul_of_le_add_integral_mul_l1`,
  `ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_monotone`,
  `ODE.norm_le_add_integral_norm_exp_of_norm_le_add_integral`.
* `ODE.l1VariationOfConstants_indicator_zero_two`, `ODE.l1LinearPropagator_squareWave_two_zero`.

## References

* Fritz Colonius, Alexandre Santana, Juliana Setti, *Controllability of periodic linear systems,
  the Poincare sphere, and quasi-affine systems*, arXiv:2212.05308 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace ODE

section Helpers

private lemma locallyIntegrable_to_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : LocallyIntegrable f volume) (a b : ℝ) :
    AEStronglyMeasurable f (volume.restrict (Icc a b)) ∧ IntegrableOn (fun τ ↦ ‖f τ‖) (Icc a b) :=
  have hI := hf.integrableOn_isCompact isCompact_Icc (k := Icc a b)
  ⟨hI.aestronglyMeasurable, hI.norm⟩

private lemma locallyIntegrable_to_uIcc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : LocallyIntegrable f volume) (s t : ℝ) :
    AEStronglyMeasurable f (volume.restrict (uIcc s t)) ∧ IntegrableOn (fun τ ↦ ‖f τ‖) (uIcc s t) :=
  locallyIntegrable_to_Icc hf (min s t) (max s t)

private lemma intervalIntegrable_of_integrableOn_uIcc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {s t : ℝ} (hf : IntegrableOn f (Icc (min s t) (max s t))) :
    IntervalIntegrable f volume s t :=
  ⟨hf.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc (min_le_left _ _) (le_max_right _ _))),
    hf.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc (min_le_right _ _) (le_max_left _ _)))⟩

private lemma integrableOn_clm_apply_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E →L[ℝ] E} {g : ℝ → E} {a b : ℝ}
    (hF : ContinuousOn F (Icc a b)) (hg : IntegrableOn g (Icc a b)) :
    IntegrableOn (fun s ↦ F s (g s)) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hev : AEStronglyMeasurable (fun s ↦ F s (g s)) (volume.restrict (Icc a b)) :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      ((hF.aestronglyMeasurable measurableSet_Icc).prodMk hg.aestronglyMeasurable)
  refine (hg.norm.const_mul (max M 0)).mono' hev ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ((F s).le_opNorm (g s)).trans
    (mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))

private lemma integrableOn_mul_continuousOn_l1 {k ψ : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hψ : ContinuousOn ψ (Icc a b)) :
    IntegrableOn (fun s ↦ k s * ψ s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hψ.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma ae_ne_real (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by
  simp [ae_iff, measure_singleton]

end Helpers

/-! ### 1. Global $L^1_{\mathrm{loc}}$ propagator groupoid, continuity, and backward derivative -/

section GlobalPropagator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Global cocycle (Chapman--Kolmogorov) law** for `ODE.l1LinearPropagator` under
`LocallyIntegrable A volume`. -/
theorem l1LinearPropagator_comp_of_locallyIntegrable {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (t s r : ℝ) :
    l1LinearPropagator A t s ∘L l1LinearPropagator A s r = l1LinearPropagator A t r := by
  let a : ℝ := min (min r s) t
  let b : ℝ := max (max r s) t
  have hab : a ≤ b := by grind
  obtain ⟨hAm, hAn⟩ := locallyIntegrable_to_Icc hA a b
  exact l1LinearPropagator_comp hab hAm hAn ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
    ⟨by grind, by grind⟩

/-- **Global time-reversal inverse law** for `ODE.l1LinearPropagator` under
`LocallyIntegrable A volume`. -/
theorem l1LinearPropagator_inv {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume) (s t : ℝ) :
    l1LinearPropagator A s t ∘L l1LinearPropagator A t s = 1 := by
  simpa only [l1LinearPropagator_self] using l1LinearPropagator_comp_of_locallyIntegrable hA s t s

/-- Every propagator `ODE.l1LinearPropagator A t s` is an invertible unit in `E →L[ℝ] E` under
`LocallyIntegrable A volume`. -/
theorem isUnit_l1LinearPropagator_of_locallyIntegrable {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (t s : ℝ) :
    IsUnit (l1LinearPropagator A t s) :=
  ⟨⟨l1LinearPropagator A t s, l1LinearPropagator A s t,
    l1LinearPropagator_inv hA t s, l1LinearPropagator_inv hA s t⟩, rfl⟩

/-- The **propagator topological linear equivalence** `E ≃L[ℝ] E` induced by
`ODE.l1LinearPropagator A t s` and its two-sided inverse `ODE.l1LinearPropagator A s t`. -/
noncomputable def l1LinearPropagatorEquiv (A : ℝ → E →L[ℝ] E)
    (hA : LocallyIntegrable A volume) (t s : ℝ) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (l1LinearPropagator A t s) (l1LinearPropagator A s t)
    (l1LinearPropagator_inv hA t s) (l1LinearPropagator_inv hA s t)

/-- Definitional formula for `ODE.l1LinearPropagatorEquiv`. -/
theorem l1LinearPropagatorEquiv_def (A : ℝ → E →L[ℝ] E)
    (hA : LocallyIntegrable A volume) (t s : ℝ) :
    l1LinearPropagatorEquiv A hA t s =
      ContinuousLinearEquiv.ofContinuousLinearMap (l1LinearPropagator A t s)
          (l1LinearPropagator A s t)
        (l1LinearPropagator_inv hA t s) (l1LinearPropagator_inv hA s t) := rfl

@[simp, grind =]
theorem l1LinearPropagatorEquiv_apply (A : ℝ → E →L[ℝ] E) (hA : LocallyIntegrable A volume)
    (t s : ℝ) (x : E) :
    l1LinearPropagatorEquiv A hA t s x = l1LinearPropagator A t s x := rfl

@[simp, grind =]
theorem l1LinearPropagatorEquiv_symm_apply (A : ℝ → E →L[ℝ] E) (hA : LocallyIntegrable A volume)
    (t s : ℝ) (x : E) :
    (l1LinearPropagatorEquiv A hA t s).symm x = l1LinearPropagator A s t x := rfl

@[simp, grind =]
theorem toContinuousLinearMap_l1LinearPropagatorEquiv (A : ℝ → E →L[ℝ] E)
    (hA : LocallyIntegrable A volume) (t s : ℝ) :
    (l1LinearPropagatorEquiv A hA t s : E →L[ℝ] E) = l1LinearPropagator A t s := rfl

@[simp, grind =]
theorem l1LinearPropagatorEquiv_symm (A : ℝ → E →L[ℝ] E) (hA : LocallyIntegrable A volume)
    (t s : ℝ) :
    (l1LinearPropagatorEquiv A hA t s).symm = l1LinearPropagatorEquiv A hA s t := rfl

@[simp, grind =]
theorem l1LinearPropagatorEquiv_self (A : ℝ → E →L[ℝ] E) (hA : LocallyIntegrable A volume)
    (t : ℝ) :
    l1LinearPropagatorEquiv A hA t t = 1 := by
  ext x
  change l1LinearPropagator A t t x = x
  simp

/-- Group multiplication law for `ODE.l1LinearPropagatorEquiv`. -/
theorem l1LinearPropagatorEquiv_mul (A : ℝ → E →L[ℝ] E) (hA : LocallyIntegrable A volume)
    (t s r : ℝ) :
    l1LinearPropagatorEquiv A hA t s * l1LinearPropagatorEquiv A hA s r =
      l1LinearPropagatorEquiv A hA t r := by
  ext x
  change l1LinearPropagator A t s (l1LinearPropagator A s r x) = l1LinearPropagator A t r x
  rw [← ContinuousLinearMap.comp_apply, l1LinearPropagator_comp_of_locallyIntegrable hA]

/-- Forward absolute continuity of `t ↦ ODE.l1LinearPropagator A t s` on any `[a, b]` under
`LocallyIntegrable A volume`. -/
theorem absolutelyContinuousOnInterval_l1LinearPropagator_of_locallyIntegrable
    {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume) (s a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ l1LinearPropagator A t s) a b := by
  let a' : ℝ := min (min a b) s
  let b' : ℝ := max (max a b) s
  have ha'b' : a' ≤ b' := (min_le_right _ _).trans (le_max_right _ _)
  have hsub : uIcc a b ⊆ uIcc a' b' := by
    rw [uIcc_of_le ha'b']
    exact fun x hx ↦ ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩
  obtain ⟨hAm, hAn⟩ := locallyIntegrable_to_Icc hA a' b'
  exact (absolutelyContinuousOnInterval_l1LinearPropagator ha'b' hAm hAn
    ⟨min_le_right _ _, le_max_right _ _⟩).mono hsub

/-- Forward a.e.\ differential equation for `t ↦ ODE.l1LinearPropagator A t s` on any `[a, b]`
under `LocallyIntegrable A volume`. -/
theorem ae_hasDerivAt_l1LinearPropagator_of_locallyIntegrable {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (s a b : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun τ ↦ l1LinearPropagator A τ s) (A t ∘L l1LinearPropagator A t s) t := by
  let a' : ℝ := min a s
  let b' : ℝ := max b s
  have hsub : Icc a b ⊆ Icc a' b' := fun x hx ↦
    ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩
  obtain ⟨hAm, hAn⟩ := locallyIntegrable_to_Icc hA a' b'
  exact ae_restrict_of_ae_restrict_of_subset hsub
    (ae_hasDerivAt_l1LinearPropagator ((min_le_right _ _).trans (le_max_right _ _))
      hAm hAn ⟨min_le_right _ _, le_max_right _ _⟩)

/-- Continuity of `t ↦ ODE.l1LinearPropagator A t s` on `ℝ`. -/
theorem continuous_l1LinearPropagator_left {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (s : ℝ) :
    Continuous (fun t ↦ l1LinearPropagator A t s) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hcont : ContinuousOn (fun t ↦ l1LinearPropagator A t s) (Icc (t₀ - 1) (t₀ + 1)) := by
    rw [← uIcc_of_le (by linarith)]
    exact (absolutelyContinuousOnInterval_l1LinearPropagator_of_locallyIntegrable
      hA s (t₀ - 1) (t₀ + 1)).continuousOn
  exact hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma ringInverse_l1LinearPropagator {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (t s : ℝ) :
    Ring.inverse (l1LinearPropagator A t s) = l1LinearPropagator A s t := by
  let u : (E →L[ℝ] E)ˣ :=
    ⟨l1LinearPropagator A t s, l1LinearPropagator A s t,
      l1LinearPropagator_inv hA t s, l1LinearPropagator_inv hA s t⟩
  exact Ring.inverse_unit u

/-- Continuity of `s ↦ ODE.l1LinearPropagator A t s` on `ℝ`. -/
theorem continuous_l1LinearPropagator_right {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (t : ℝ) :
    Continuous (fun s ↦ l1LinearPropagator A t s) := by
  have h0 : Continuous (fun s ↦ l1LinearPropagator A 0 s) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    let u : (E →L[ℝ] E)ˣ :=
      ⟨l1LinearPropagator A s₀ 0, l1LinearPropagator A 0 s₀,
        l1LinearPropagator_inv hA s₀ 0, l1LinearPropagator_inv hA 0 s₀⟩
    have hinv : ContinuousAt Ring.inverse (l1LinearPropagator A s₀ 0) :=
      (hasFDerivAt_ringInverse (𝕜 := ℝ) u).continuousAt
    have hcomp : ContinuousAt (fun s ↦ Ring.inverse (l1LinearPropagator A s 0)) s₀ :=
      hinv.comp (f := fun s ↦ l1LinearPropagator A s 0)
        ((continuous_l1LinearPropagator_left hA 0).continuousAt (x := s₀))
    exact hcomp.congr (Eventually.of_forall fun s ↦ ringInverse_l1LinearPropagator hA s 0)
  have hfac : (fun s ↦ l1LinearPropagator A t s) =
      fun s ↦ l1LinearPropagator A t 0 ∘L l1LinearPropagator A 0 s := by
    ext1 s; exact (l1LinearPropagator_comp_of_locallyIntegrable hA t 0 s).symm
  rw [hfac]
  exact ((ContinuousLinearMap.compL ℝ E E E (l1LinearPropagator A t 0)).continuous).comp h0

/-- Joint continuity of `(t, s) ↦ ODE.l1LinearPropagator A t s` on `ℝ × ℝ`. -/
theorem continuous_l1LinearPropagator {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) :
    Continuous (fun p : ℝ × ℝ ↦ l1LinearPropagator A p.1 p.2) := by
  have hfac : (fun p : ℝ × ℝ ↦ l1LinearPropagator A p.1 p.2) =
      fun p : ℝ × ℝ ↦ l1LinearPropagator A p.1 0 ∘L l1LinearPropagator A 0 p.2 := by
    ext1 p; exact (l1LinearPropagator_comp_of_locallyIntegrable hA p.1 0 p.2).symm
  rw [hfac]
  exact ((ContinuousLinearMap.compL ℝ E E E).continuous₂).comp
    (((continuous_l1LinearPropagator_left hA 0).comp continuous_fst).prodMk
      ((continuous_l1LinearPropagator_right hA 0).comp continuous_snd))

omit [CompleteSpace E] in
private lemma absolutelyContinuousOnInterval_of_left_right_inv {f g : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg_bdd : ∃ M : ℝ, ∀ s ∈ uIcc a b, ‖g s‖ ≤ M)
    (hfg : ∀ s, f s ∘L g s = 1) (hgf : ∀ s, g s ∘L f s = 1) :
    AbsolutelyContinuousOnInterval g a b := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a left_mem_uIcc)
  have hid (σ τ : ℝ) : g σ - g τ = g σ ∘L (f τ - f σ) ∘L g τ := by
    ext1 x
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    have h1 := congrArg (fun L : E →L[ℝ] E ↦ L x) (hfg τ)
    have h2 := congrArg (fun L : E →L[ℝ] E ↦ L (g τ x)) (hgf σ)
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1 h2
    rw [h1, h2]
  have hlim := Filter.Tendsto.const_mul (M * M) hf
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    ?_ hlim
  refine Filter.eventually_inf_principal.mpr (Eventually.of_forall fun F hF ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [dist_eq_norm, hid, dist_eq_norm, norm_sub_rev]
  have h1 : ‖g (F.2 i).1‖ ≤ M := hM _ (hF.1 i hi).1
  have h2 : ‖g (F.2 i).2‖ ≤ M := hM _ (hF.1 i hi).2
  calc ‖g (F.2 i).1 ∘L (f (F.2 i).2 - f (F.2 i).1) ∘L g (F.2 i).2‖
    _ ≤ ‖g (F.2 i).1‖ * (‖f (F.2 i).2 - f (F.2 i).1‖ * ‖g (F.2 i).2‖) :=
        ((g (F.2 i).1).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left ((f (F.2 i).2 - f (F.2 i).1).opNorm_comp_le _)
            (norm_nonneg _))
    _ ≤ M * (‖f (F.2 i).2 - f (F.2 i).1‖ * M) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM0
    _ = M * M * ‖f (F.2 i).2 - f (F.2 i).1‖ := by ring

/-- Backward absolute continuity of `s ↦ ODE.l1LinearPropagator A t s` on any `[a, b]` under
`LocallyIntegrable A volume`. -/
theorem absolutelyContinuousOnInterval_l1LinearPropagator_right {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (t a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun s ↦ l1LinearPropagator A t s) a b := by
  have h0 : AbsolutelyContinuousOnInterval (fun s ↦ l1LinearPropagator A 0 s) a b :=
    absolutelyContinuousOnInterval_of_left_right_inv
      (absolutelyContinuousOnInterval_l1LinearPropagator_of_locallyIntegrable hA 0 a b)
      (isCompact_uIcc.exists_bound_of_continuousOn
        (continuous_l1LinearPropagator_right hA 0).continuousOn (s := uIcc a b))
      (fun s ↦ l1LinearPropagator_inv hA s 0) (fun s ↦ l1LinearPropagator_inv hA 0 s)
  have hcomp : AbsolutelyContinuousOnInterval
      (fun s ↦ (ContinuousLinearMap.compL ℝ E E E (l1LinearPropagator A t 0))
        (l1LinearPropagator A 0 s)) a b :=
    (ContinuousLinearMap.compL ℝ E E E
      (l1LinearPropagator A t 0)).lipschitzWith.comp_absolutelyContinuousOnInterval h0
  exact hcomp.congr fun s _ ↦ by
    dsimp only
    rw [ContinuousLinearMap.compL_apply]
    exact l1LinearPropagator_comp_of_locallyIntegrable hA t 0 s

/-- **Backward a.e.\ differential equation** for `s ↦ ODE.l1LinearPropagator A t s` on any
`[a, b]`: `(d/ds) U_A(t, s) = -U_A(t, s) ∘L A(s)` a.e.\ on `[a, b]`. -/
theorem ae_hasDerivAt_l1LinearPropagator_right {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (t a b : ℝ) :
    ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt (fun σ ↦ l1LinearPropagator A t σ) (-(l1LinearPropagator A t s ∘L A s)) s := by
  filter_upwards [ae_hasDerivAt_l1LinearPropagator_of_locallyIntegrable hA 0 a b] with s hs
  let u : (E →L[ℝ] E)ˣ :=
    ⟨l1LinearPropagator A s 0, l1LinearPropagator A 0 s,
      l1LinearPropagator_inv hA s 0, l1LinearPropagator_inv hA 0 s⟩
  have hinv : HasDerivAt (fun σ ↦ Ring.inverse (l1LinearPropagator A σ 0))
      (-(l1LinearPropagator A 0 s ∘L A s)) s := by
    refine ((hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt s hs).congr_deriv ?_
    change -((l1LinearPropagator A 0 s) ∘L (A s ∘L l1LinearPropagator A s 0) ∘L
      l1LinearPropagator A 0 s) = -(l1LinearPropagator A 0 s ∘L A s)
    rw [ContinuousLinearMap.comp_assoc (A s), l1LinearPropagator_inv hA s 0]
    ext1 x; simp
  have h0 : HasDerivAt (fun σ ↦ l1LinearPropagator A 0 σ)
      (-(l1LinearPropagator A 0 s ∘L A s)) s :=
    hinv.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦
      (ringInverse_l1LinearPropagator hA σ 0).symm)
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.compL ℝ E E E (l1LinearPropagator A t 0)
  have ht : HasDerivAt (fun σ ↦ L (l1LinearPropagator A 0 σ))
      (L (-(l1LinearPropagator A 0 s ∘L A s))) s := L.hasFDerivAt.comp_hasDerivAt s h0
  refine (ht.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ ?_)).congr_deriv ?_
  · exact (l1LinearPropagator_comp_of_locallyIntegrable hA t 0 σ).symm
  · dsimp only [L, ContinuousLinearMap.compL_apply]
    rw [ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc,
      l1LinearPropagator_comp_of_locallyIntegrable hA t 0 s]

/-- **Pointwise Volterra integral equation** for `ODE.l1LinearPropagator A t s x`. -/
theorem l1LinearPropagator_apply_eq_add_intervalIntegral {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (t s : ℝ) (x : E) :
    l1LinearPropagator A t s x = x + ∫ τ in s..t, A τ (l1LinearPropagator A τ s x) := by
  obtain ⟨hAm, hAn⟩ := locallyIntegrable_to_uIcc hA s t
  have hU_eq := l1LinearPropagator_eq_one_add_intervalIntegral hAm hAn t right_mem_uIcc
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
  have hAU_on :
      IntegrableOn (fun τ ↦ A τ ∘L l1LinearPropagator A τ s) (Icc (min s t) (max s t)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_l1LinearPropagator_left hA s).continuousOn
    have hm : AEStronglyMeasurable (fun τ ↦ A τ ∘L l1LinearPropagator A τ s)
        (volume.restrict (Icc (min s t) (max s t))) :=
      ((ContinuousLinearMap.compL ℝ E E E).continuous₂).comp_aestronglyMeasurable
        (hAm.prodMk ((continuous_l1LinearPropagator_left hA s).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self))
    refine (hAn.mul_const (max M 0)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact ((A τ).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left M 0)) (norm_nonneg _))
  have hAU_iv := intervalIntegrable_of_integrableOn_uIcc hAU_on
  have h1 := congrArg ev hU_eq
  rwa [map_add, ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply,
    one_apply_eq_self, ← ev.intervalIntegral_comp_comm hAU_iv] at h1

end GlobalPropagator

/-! ### 2. Inhomogeneous $L^1_{\mathrm{loc}}$-Carathéodory equations and variation of constants -/

section VariationOfConstants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Duhamel variation-of-constants operator** for `y'(t) = A(t) y(t) + g(t)` with
`y(t₀) = x₀`: `U_A(t, t₀) x₀ + ∫ s in t₀..t, U_A(t, s) (g s)`. -/
noncomputable def l1VariationOfConstants (A : ℝ → E →L[ℝ] E) (g : ℝ → E) (t₀ : ℝ) (x₀ : E)
    (t : ℝ) : E :=
  l1LinearPropagator A t t₀ x₀ + ∫ s in t₀..t, l1LinearPropagator A t s (g s)

/-- Definitional unfolding of `ODE.l1VariationOfConstants`. -/
theorem l1VariationOfConstants_def (A : ℝ → E →L[ℝ] E) (g : ℝ → E) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    l1VariationOfConstants A g t₀ x₀ t =
      l1LinearPropagator A t t₀ x₀ + ∫ s in t₀..t, l1LinearPropagator A t s (g s) := rfl

@[simp, grind =]
theorem l1VariationOfConstants_self (A : ℝ → E →L[ℝ] E) (g : ℝ → E) (t₀ : ℝ) (x₀ : E) :
    l1VariationOfConstants A g t₀ x₀ t₀ = x₀ := by
  simp [l1VariationOfConstants]

/-- Interval integrability of `s ↦ ODE.l1LinearPropagator A t s (g s)` on `[a, b]`. -/
theorem intervalIntegrable_l1LinearPropagator_apply {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    (hA : LocallyIntegrable A volume) (hg : LocallyIntegrable g volume) (t a b : ℝ) :
    IntervalIntegrable (fun s ↦ l1LinearPropagator A t s (g s)) volume a b :=
  intervalIntegrable_of_integrableOn_uIcc <|
    integrableOn_clm_apply_of_continuousOn
      (continuous_l1LinearPropagator_right hA t).continuousOn
      (hg.integrableOn_isCompact isCompact_Icc)

/-- Cocycle factorization of `ODE.l1VariationOfConstants` through any reference time `r`. -/
theorem l1VariationOfConstants_eq_comp_add_integral {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    (hA : LocallyIntegrable A volume) (hg : LocallyIntegrable g volume) (t₀ : ℝ) (x₀ : E)
    (r t : ℝ) :
    l1VariationOfConstants A g t₀ x₀ t =
      l1LinearPropagator A t r
        (l1LinearPropagator A r t₀ x₀ + ∫ s in t₀..t, l1LinearPropagator A r s (g s)) := by
  rw [l1VariationOfConstants_def, map_add, ← ContinuousLinearMap.comp_apply,
    l1LinearPropagator_comp_of_locallyIntegrable hA t r t₀,
    ← (l1LinearPropagator A t r).intervalIntegral_comp_comm
      (intervalIntegrable_l1LinearPropagator_apply hA hg r t₀ t)]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← ContinuousLinearMap.comp_apply, l1LinearPropagator_comp_of_locallyIntegrable hA t r s]

private lemma l1VariationOfConstants_ac_and_ae_hasDerivAt {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    (hA : LocallyIntegrable A volume) (hg : LocallyIntegrable g volume) (t₀ : ℝ) (x₀ : E)
    (a b : ℝ) :
    AbsolutelyContinuousOnInterval (l1VariationOfConstants A g t₀ x₀) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (l1VariationOfConstants A g t₀ x₀)
          (A t (l1VariationOfConstants A g t₀ x₀ t) + g t) t := by
  let a' : ℝ := min (min a b) t₀
  let b' : ℝ := max (max a b) t₀
  have ha'b' : a' ≤ b' := (min_le_right _ _).trans (le_max_right _ _)
  have hsub_u : uIcc a b ⊆ uIcc a' b' := by
    rw [uIcc_of_le ha'b']
    exact fun x hx ↦ ⟨(min_le_left (min a b) t₀).trans hx.1,
      hx.2.trans (le_max_left (max a b) t₀)⟩
  have hsub_Icc : Icc a b ⊆ Icc a' b' := Icc_subset_Icc (by grind) (by grind)
  let w : ℝ → E := fun t ↦ x₀ + ∫ s in t₀..t, l1LinearPropagator A t₀ s (g s)
  have hw_iv : IntervalIntegrable (fun s ↦ l1LinearPropagator A t₀ s (g s)) volume a' b' :=
    intervalIntegrable_l1LinearPropagator_apply hA hg t₀ a' b'
  have ht₀_mem : t₀ ∈ uIcc a' b' := uIcc_of_le ha'b' ▸ ⟨min_le_right _ _, le_max_right _ _⟩
  have hw_ac : AbsolutelyContinuousOnInterval w a' b' :=
    ((LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hw_iv.absolutelyContinuousOnInterval_intervalIntegral' ht₀_mem)
  have hU_ac : AbsolutelyContinuousOnInterval (fun t ↦ l1LinearPropagator A t t₀) a' b' :=
    absolutelyContinuousOnInterval_l1LinearPropagator_of_locallyIntegrable hA t₀ a' b'
  have hy_eq : ∀ t : ℝ, l1VariationOfConstants A g t₀ x₀ t = l1LinearPropagator A t t₀ (w t) :=
    fun t ↦ by simpa only [w, l1LinearPropagator_self, one_apply_eq_self] using
      l1VariationOfConstants_eq_comp_add_integral hA hg t₀ x₀ t₀ t
  have hy_ac' : AbsolutelyContinuousOnInterval (fun t ↦ l1LinearPropagator A t t₀ (w t)) a' b' :=
    (hU_ac.prodMk hw_ac).comp_of_contDiffAt
      (fun _ _ ↦ (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).isBoundedBilinearMap.contDiff.contDiffAt)
  refine ⟨(hy_ac'.mono hsub_u).congr fun t _ ↦ (hy_eq t).symm, ?_⟩
  have hw_ae : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt w (l1LinearPropagator A t₀ t (g t)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hw_iv.ae_hasDerivAt_integral] with t htd ht
    exact (htd (uIcc_of_le ha'b' ▸ hsub_Icc ht) t₀ ht₀_mem).const_add x₀
  filter_upwards [ae_hasDerivAt_l1LinearPropagator_of_locallyIntegrable hA t₀ a b, hw_ae]
    with t hU_d hw_d
  have hy_d := hU_d.clm_apply hw_d
  refine (hy_d.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ hy_eq τ)).congr_deriv ?_
  rw [ContinuousLinearMap.comp_apply, ← hy_eq t, ← ContinuousLinearMap.comp_apply,
    l1LinearPropagator_inv hA t t₀, one_apply_eq_self]

/-- Local absolute continuity of `ODE.l1VariationOfConstants A g t₀ x₀` on every `[a, b]`. -/
theorem absolutelyContinuousOnInterval_l1VariationOfConstants {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    (hA : LocallyIntegrable A volume) (hg : LocallyIntegrable g volume) (t₀ : ℝ) (x₀ : E)
    (a b : ℝ) :
    AbsolutelyContinuousOnInterval (l1VariationOfConstants A g t₀ x₀) a b :=
  (l1VariationOfConstants_ac_and_ae_hasDerivAt hA hg t₀ x₀ a b).1

/-- Almost-everywhere inhomogeneous Carathéodory differential equation solved by
`ODE.l1VariationOfConstants A g t₀ x₀` on every `[a, b]`. -/
theorem ae_hasDerivAt_l1VariationOfConstants {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    (hA : LocallyIntegrable A volume) (hg : LocallyIntegrable g volume) (t₀ : ℝ) (x₀ : E)
    (a b : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (l1VariationOfConstants A g t₀ x₀)
        (A t (l1VariationOfConstants A g t₀ x₀ t) + g t) t :=
  (l1VariationOfConstants_ac_and_ae_hasDerivAt hA hg t₀ x₀ a b).2

omit [CompleteSpace E] in
private lemma isCaratheodoryLipschitzOn_affineLinear {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    (hA : LocallyIntegrable A volume) (hg : LocallyIntegrable g volume) {a b : ℝ} (hab : a ≤ b) :
    IsCaratheodoryLipschitzOn (fun t x ↦ A t x + g t) a b (fun t ↦ ‖A t‖) := by
  obtain ⟨hAm, hAn⟩ := locallyIntegrable_to_Icc hA a b
  exact isCaratheodoryLipschitzOn_linear hab hAm hAn (hg.integrableOn_isCompact isCompact_Icc)

/-- Volterra integral identity satisfied by `ODE.l1VariationOfConstants A g t₀ x₀` on `ℝ`. -/
theorem l1VariationOfConstants_eq_add_intervalIntegral {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    (hA : LocallyIntegrable A volume) (hg : LocallyIntegrable g volume) (t₀ : ℝ) (x₀ : E)
    (t : ℝ) :
    l1VariationOfConstants A g t₀ x₀ t =
      x₀ + ∫ s in t₀..t, (A s (l1VariationOfConstants A g t₀ x₀ s) + g s) := by
  let a : ℝ := min t₀ t
  let b : ℝ := max t₀ t
  have hab : a ≤ b := min_le_max
  obtain ⟨hy_ac, hy_deriv⟩ := l1VariationOfConstants_ac_and_ae_hasDerivAt hA hg t₀ x₀ a b
  have hRHS_int : IntegrableOn
      (fun s ↦ A s (l1VariationOfConstants A g t₀ x₀ s) + g s) (Icc a b) :=
    (isCaratheodoryLipschitzOn_affineLinear hA hg hab).integrableOn_comp
      (uIcc_of_le hab ▸ hy_ac.continuousOn)
  have heq := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hRHS_int).mp ⟨hy_ac, hy_deriv⟩
  have hRHS_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hRHS_int
  have ht_mem : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have ht₀_mem : t₀ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hRHS_iv.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ left_mem_Icc.mpr hab)
      (uIcc_of_le hab ▸ ht₀_mem)))
    (hRHS_iv.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ ht₀_mem) (uIcc_of_le hab ▸ ht_mem)))
  have ht₀_eq := heq t₀ ht₀_mem
  rw [l1VariationOfConstants_self] at ht₀_eq
  have ha_eq : l1VariationOfConstants A g t₀ x₀ a =
      x₀ - ∫ s in a..t₀, (A s (l1VariationOfConstants A g t₀ x₀ s) + g s) :=
    eq_sub_of_add_eq ht₀_eq.symm
  rw [heq t ht_mem, ← hsplit, ha_eq]
  abel

/-- **Duhamel integral equivalence on `[a, b]`**: a continuous curve `y` on `[a, b]` satisfies the
Volterra equation `y t = x₀ + ∫ s in t₀..t, (A s (y s) + g s)` on `[a, b]` iff it agrees with
`ODE.l1VariationOfConstants A g t₀ x₀` on `[a, b]`. -/
theorem l1VariationOfConstants_eq_iff_eq_add_intervalIntegral {A : ℝ → E →L[ℝ] E} {g y : ℝ → E}
    {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b) (hA : LocallyIntegrable A volume)
    (hg : LocallyIntegrable g volume) (hy : ContinuousOn y (Icc a b)) (x₀ : E) :
    (∀ t ∈ Icc a b, y t = x₀ + ∫ s in t₀..t, (A s (y s) + g s)) ↔
      ∀ t ∈ Icc a b, y t = l1VariationOfConstants A g t₀ x₀ t := by
  constructor
  · intro h_int t ht
    let v : ℝ → E := l1VariationOfConstants A g t₀ x₀
    let z : ℝ → E := fun r ↦ y r - v r
    have hv_ac := absolutelyContinuousOnInterval_l1VariationOfConstants hA hg t₀ x₀ a b
    have hz_cont : ContinuousOn z (uIcc t₀ t) :=
      ((hy.mono (by rw [← uIcc_of_le hab])).sub hv_ac.continuousOn).mono
        (uIcc_subset_uIcc (uIcc_of_le hab ▸ ht₀) (uIcc_of_le hab ▸ ht))
    have hAy_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((isCaratheodoryLipschitzOn_affineLinear hA hg hab).integrableOn_comp hy)
    have hAv_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((isCaratheodoryLipschitzOn_affineLinear hA hg hab).integrableOn_comp
        (uIcc_of_le hab ▸ hv_ac.continuousOn))
    have hz_int : ∀ r ∈ uIcc t₀ t, z r = z t₀ + ∫ s in t₀..r, A s (z s) := fun r hr ↦ by
      have hsub_t : uIcc t₀ t ⊆ Icc a b :=
        uIcc_of_le hab ▸ uIcc_subset_uIcc (uIcc_of_le hab ▸ ht₀) (uIcc_of_le hab ▸ ht)
      have hr' : r ∈ Icc a b := hsub_t hr
      have hsub : uIcc t₀ r ⊆ uIcc a b :=
        uIcc_subset_uIcc (uIcc_of_le hab ▸ ht₀) (uIcc_of_le hab ▸ hr')
      have hzt₀ : z t₀ = 0 := by simp [z, v, h_int t₀ ht₀]
      rw [hzt₀, zero_add]
      simp only [z, v, map_sub]
      rw [h_int r hr', l1VariationOfConstants_eq_add_intervalIntegral hA hg t₀ x₀ r]
      have hsub_iv := intervalIntegral.integral_sub (hAy_iv.mono_set hsub) (hAv_iv.mono_set hsub)
      exact (add_sub_add_left_eq_sub _ _ x₀).trans (by
        rw [← hsub_iv]; congr 1; ext s; abel)
    obtain ⟨hAm, hAn⟩ := locallyIntegrable_to_uIcc hA t₀ t
    have hprop := eq_l1LinearPropagator_apply hAm hAn hz_cont hz_int
    have hzt₀ : z t₀ = 0 := by simp [z, v, h_int t₀ ht₀]
    rw [hzt₀, map_zero] at hprop
    exact sub_eq_zero.mp hprop
  · intro h_eq t ht
    have hsub : uIcc t₀ t ⊆ Icc a b :=
      uIcc_of_le hab ▸ uIcc_subset_uIcc (uIcc_of_le hab ▸ ht₀) (uIcc_of_le hab ▸ ht)
    rw [h_eq t ht, l1VariationOfConstants_eq_add_intervalIntegral hA hg t₀ x₀ t]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by rw [h_eq s (hsub hs)]

/-- **Duhamel AC/a.e.-derivative equivalence on `[a, b]`**: `y` is AC on `[a, b]` with
`y t₀ = x₀` and `HasDerivAt y (A t (y t) + g t) t` a.e.\ on `[a, b]` iff `y` agrees with
`ODE.l1VariationOfConstants A g t₀ x₀` on `[a, b]`. -/
theorem l1VariationOfConstants_eq_iff_ae_hasDerivAt {A : ℝ → E →L[ℝ] E} {g y : ℝ → E}
    {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b) (hA : LocallyIntegrable A volume)
    (hg : LocallyIntegrable g volume) (x₀ : E) :
    (AbsolutelyContinuousOnInterval y a b ∧ y t₀ = x₀ ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (A t (y t) + g t) t) ↔
      ∀ t ∈ Icc a b, y t = l1VariationOfConstants A g t₀ x₀ t := by
  constructor
  · rintro ⟨hy_ac, hy₀, hy_deriv⟩
    have hAy_int : IntegrableOn (fun s ↦ A s (y s) + g s) (Icc a b) :=
      (isCaratheodoryLipschitzOn_affineLinear hA hg hab).integrableOn_comp
        (uIcc_of_le hab ▸ hy_ac.continuousOn)
    have heq := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hAy_int).mp ⟨hy_ac, hy_deriv⟩
    have hAy_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hAy_int
    refine (l1VariationOfConstants_eq_iff_eq_add_intervalIntegral hab ht₀ hA hg
      (uIcc_of_le hab ▸ hy_ac.continuousOn) x₀).mp fun t ht ↦ ?_
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hAy_iv.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ left_mem_Icc.mpr hab)
        (uIcc_of_le hab ▸ ht₀)))
      (hAy_iv.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ ht₀) (uIcc_of_le hab ▸ ht)))
    rw [heq t ht, ← hy₀, heq t₀ ht₀, ← hsplit]
    abel
  · intro h_eq
    let v : ℝ → E := l1VariationOfConstants A g t₀ x₀
    obtain ⟨hv_ac, hv_deriv⟩ := l1VariationOfConstants_ac_and_ae_hasDerivAt hA hg t₀ x₀ a b
    refine ⟨hv_ac.congr fun t ht ↦ (h_eq t (uIcc_of_le hab ▸ ht)).symm,
      (h_eq t₀ ht₀).trans (l1VariationOfConstants_self A g t₀ x₀), ?_⟩
    have hIoo_ae : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_ne_real a, ae_ne_real b] with t hta htb ht
      exact ⟨ht.1.lt_of_ne' hta, ht.2.lt_of_ne htb⟩
    filter_upwards [hv_deriv, hIoo_ae] with t hvt htIoo
    have hev : y =ᶠ[𝓝 t] v := Filter.mem_of_superset (Ioo_mem_nhds htIoo.1 htIoo.2)
      fun s hs ↦ h_eq s (Ioo_subset_Icc_self hs)
    rw [h_eq t (Ioo_subset_Icc_self htIoo)]
    exact hvt.congr_of_eventuallyEq hev

/-- **Interval well-posedness**: on `[a, b]` containing `t₀`, there exists an AC inhomogeneous
Carathéodory solution and every such solution agrees with `ODE.l1VariationOfConstants A g t₀ x₀` on
`[a, b]`. -/
theorem existsUnique_eqOn_l1VariationOfConstants {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b) (hA : LocallyIntegrable A volume)
    (hg : LocallyIntegrable g volume) (x₀ : E) :
    (∃ y : ℝ → E, AbsolutelyContinuousOnInterval y a b ∧ y t₀ = x₀ ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (A t (y t) + g t) t) ∧
    ∀ y : ℝ → E, (AbsolutelyContinuousOnInterval y a b ∧ y t₀ = x₀ ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (A t (y t) + g t) t) →
      EqOn y (l1VariationOfConstants A g t₀ x₀) (Icc a b) :=
  ⟨⟨l1VariationOfConstants A g t₀ x₀,
      (l1VariationOfConstants_eq_iff_ae_hasDerivAt hab ht₀ hA hg x₀).mpr fun _ _ ↦ rfl⟩,
    fun _ hy ↦ (l1VariationOfConstants_eq_iff_ae_hasDerivAt hab ht₀ hA hg x₀).mp hy⟩

/-- **Global well-posedness on `ℝ`**: `ODE.l1VariationOfConstants A g t₀ x₀` is the unique global
locally AC solution of `y' = A t y + g t` with `y t₀ = x₀`. -/
theorem existsUnique_ae_hasDerivAt_l1VariationOfConstants {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    (hA : LocallyIntegrable A volume) (hg : LocallyIntegrable g volume) (t₀ : ℝ) (x₀ : E) :
    ∃! y : ℝ → E, y t₀ = x₀ ∧ (∀ a b : ℝ, AbsolutelyContinuousOnInterval y a b) ∧
      ∀ a b : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (A t (y t) + g t) t := by
  refine ⟨l1VariationOfConstants A g t₀ x₀, ⟨l1VariationOfConstants_self A g t₀ x₀,
    absolutelyContinuousOnInterval_l1VariationOfConstants hA hg t₀ x₀,
    ae_hasDerivAt_l1VariationOfConstants hA hg t₀ x₀⟩, ?_⟩
  rintro y ⟨hy₀, hy_ac, hy_deriv⟩
  ext1 t
  exact (l1VariationOfConstants_eq_iff_ae_hasDerivAt (a := min t₀ t) (b := max t₀ t)
    min_le_max ⟨min_le_left _ _, le_max_left _ _⟩ hA hg x₀).mp
    ⟨hy_ac _ _, hy₀, hy_deriv _ _⟩ t ⟨min_le_right _ _, le_max_right _ _⟩

/-- **Flow cocycle law** for `ODE.l1VariationOfConstants`. -/
theorem l1VariationOfConstants_comp {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    (hA : LocallyIntegrable A volume) (hg : LocallyIntegrable g volume) (t₀ s : ℝ) (x₀ : E)
    (t : ℝ) :
    l1VariationOfConstants A g s (l1VariationOfConstants A g t₀ x₀ s) t =
      l1VariationOfConstants A g t₀ x₀ t := by
  have heq := (existsUnique_ae_hasDerivAt_l1VariationOfConstants hA hg s
    (l1VariationOfConstants A g t₀ x₀ s)).unique
    ⟨l1VariationOfConstants_self A g s _,
      absolutelyContinuousOnInterval_l1VariationOfConstants hA hg s _,
      ae_hasDerivAt_l1VariationOfConstants hA hg s _⟩
    ⟨rfl, absolutelyContinuousOnInterval_l1VariationOfConstants hA hg t₀ x₀,
      ae_hasDerivAt_l1VariationOfConstants hA hg t₀ x₀⟩
  exact congrFun heq t

end VariationOfConstants

/-! ### 3. Periodic $L^1_{\mathrm{loc}}$ systems, monodromy cocycle, and Floquet multipliers -/

section PeriodicPropagator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Period-shift invariance** of `ODE.l1LinearPropagator` for `T`-periodic
`LocallyIntegrable A volume`. -/
theorem l1LinearPropagator_add_period {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hper : Function.Periodic A T) (t s : ℝ) :
    l1LinearPropagator A (t + T) (s + T) = l1LinearPropagator A t s := by
  ext x
  let z : ℝ → E := fun τ ↦ l1LinearPropagator A (τ + T) (s + T) x
  have hz_cont : ContinuousOn z (uIcc s t) :=
    ((ContinuousLinearMap.apply ℝ E x).continuous.comp
      ((continuous_l1LinearPropagator_left hA (s + T)).comp
        (continuous_add_const T))).continuousOn
  have hz_int : ∀ r ∈ uIcc s t, z r = z s + ∫ τ in s..r, A τ (z τ) := fun r _ ↦ by
    have hz_s : z s = x := by simp [z]
    rw [hz_s]
    have hcomp : (∫ τ in s..r, A τ (z τ)) =
        ∫ ξ in (s + T)..(r + T), A ξ (l1LinearPropagator A ξ (s + T) x) := by
      calc (∫ τ in s..r, A τ (z τ))
        _ = ∫ τ in s..r, A (τ + T) (l1LinearPropagator A (τ + T) (s + T) x) :=
            intervalIntegral.integral_congr fun τ _ ↦ by simp only [z, hper τ]
        _ = ∫ ξ in (s + T)..(r + T), A ξ (l1LinearPropagator A ξ (s + T) x) :=
            intervalIntegral.integral_comp_add_right
              (fun ξ ↦ A ξ (l1LinearPropagator A ξ (s + T) x)) T (a := s) (b := r)
    rw [hcomp]
    exact l1LinearPropagator_apply_eq_add_intervalIntegral hA (r + T) (s + T) x
  obtain ⟨hAm, hAn⟩ := locallyIntegrable_to_uIcc hA s t
  have heq := eq_l1LinearPropagator_apply hAm hAn hz_cont hz_int
  simpa only [z, l1LinearPropagator_self, one_apply_eq_self] using heq

/-- **Integer period-shift invariance** of `ODE.l1LinearPropagator` for `T`-periodic
`LocallyIntegrable A volume`. -/
theorem l1LinearPropagator_add_int_mul {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hper : Function.Periodic A T) (k : ℤ) (t s : ℝ) :
    l1LinearPropagator A (t + k * T) (s + k * T) = l1LinearPropagator A t s := by
  induction k using Int.induction_on generalizing t s with
  | zero => simp
  | succ n ih =>
    rw [show t + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (t + (n : ℤ) * T) + T by push_cast; ring,
      show s + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (s + (n : ℤ) * T) + T by push_cast; ring,
      l1LinearPropagator_add_period hA hper, ih]
  | pred n ih =>
    have hstep := l1LinearPropagator_add_period hA hper (t - T) (s - T)
    rw [sub_add_cancel, sub_add_cancel] at hstep
    rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T = (t - T) + (-(n : ℤ) : ℤ) * T by push_cast; ring,
      show s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T = (s - T) + (-(n : ℤ) : ℤ) * T by push_cast; ring,
      ih, hstep]

/-- **Monodromy base-point conjugation** for `T`-periodic `LocallyIntegrable A volume`. -/
theorem l1LinearPropagator_monodromy_conj {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T : ℝ} (hper : Function.Periodic A T) (τ : ℝ) :
    l1LinearPropagator A (T + τ) τ =
      l1LinearPropagator A τ 0 ∘L l1LinearPropagator A T 0 ∘L l1LinearPropagator A 0 τ := by
  calc l1LinearPropagator A (T + τ) τ
    _ = l1LinearPropagator A (T + τ) 0 ∘L l1LinearPropagator A 0 τ :=
        (l1LinearPropagator_comp_of_locallyIntegrable hA (T + τ) 0 τ).symm
    _ = (l1LinearPropagator A (τ + T) (0 + T) ∘L l1LinearPropagator A T 0) ∘L
          l1LinearPropagator A 0 τ := by
        rw [add_comm τ T, zero_add, l1LinearPropagator_comp_of_locallyIntegrable hA (T + τ) T 0]
    _ = l1LinearPropagator A τ 0 ∘L l1LinearPropagator A T 0 ∘L l1LinearPropagator A 0 τ := by
        rw [l1LinearPropagator_add_period hA hper τ 0, ContinuousLinearMap.comp_assoc]

/-- **Integer-power monodromy cocycle** for `ODE.l1LinearPropagatorEquiv`. -/
theorem l1LinearPropagatorEquiv_int_mul_add {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T : ℝ} (hper : Function.Periodic A T)
    (τ : ℝ) (k : ℤ) :
    (l1LinearPropagatorEquiv A hA (T + τ) τ) ^ k =
      l1LinearPropagatorEquiv A hA (k * T + τ) τ := by
  let U := l1LinearPropagatorEquiv A hA (T + τ) τ
  change U ^ k = l1LinearPropagatorEquiv A hA (k * T + τ) τ
  have hshift (m : ℤ) :
      l1LinearPropagatorEquiv A hA (((m + 1 : ℤ) : ℝ) * T + τ) ((m : ℝ) * T + τ) = U := by
    ext x
    change l1LinearPropagator A (((m + 1 : ℤ) : ℝ) * T + τ) ((m : ℝ) * T + τ) x =
      l1LinearPropagator A (T + τ) τ x
    rw [show (((m + 1 : ℤ) : ℝ) * T + τ) = (T + τ) + m * T by push_cast; ring,
      show ((m : ℝ) * T + τ) = τ + m * T by ring,
      l1LinearPropagator_add_int_mul hA hper m (T + τ) τ]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, ((Commute.refl U).zpow_left n).eq, ih, ← hshift n,
      l1LinearPropagatorEquiv_mul]
  | pred n ih =>
    have hinv : U⁻¹ = l1LinearPropagatorEquiv A hA (((-(n : ℤ) - 1 : ℤ) : ℝ) * T + τ)
        (((-(n : ℤ) : ℤ) : ℝ) * T + τ) := by
      have hs := hshift (-(n : ℤ) - 1)
      rw [show ((-(n : ℤ) - 1 + 1 : ℤ) : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring] at hs
      rw [← hs]
      ext x; rfl
    rw [zpow_sub_one, ((Commute.refl U).inv_right.zpow_left (-n : ℤ)).eq, ih, hinv,
      l1LinearPropagatorEquiv_mul]

/-- **Natural-number monodromy power law**: `U_A(n T, 0) = U_A(T, 0)^n`. -/
theorem l1LinearPropagator_nat_mul {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hper : Function.Periodic A T) (n : ℕ) :
    l1LinearPropagator A (n * T) 0 = l1LinearPropagator A T 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, pow_succ',
      ContinuousLinearMap.mul_def, ← ih]
    have hstep : l1LinearPropagator A (n * T + T) (n * T) = l1LinearPropagator A T 0 := by
      have hper_n := l1LinearPropagator_add_int_mul hA hper (n : ℤ) T 0
      rwa [zero_add, add_comm T ((n : ℤ) * T), Int.cast_natCast] at hper_n
    rw [← hstep, l1LinearPropagator_comp_of_locallyIntegrable hA (n * T + T) (n * T) 0]

/-- **Bloch--Floquet multiplier characterization** for `T`-periodic `LocallyIntegrable A volume`:
existence of a nonzero locally AC solution `w` of `w' = A t w` a.e.\ with `w(t + T) = μ • w(t)` is
equivalent to `μ` being an eigenvalue of the monodromy operator `ODE.l1LinearPropagator A T 0`. -/
theorem exists_ne_zero_ae_hasDerivAt_and_add_eq_smul_iff {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T : ℝ} (hper : Function.Periodic A T) (μ : ℝ) :
    (∃ w : ℝ → E, w ≠ 0 ∧
      (∀ a b : ℝ, AbsolutelyContinuousOnInterval w a b) ∧
      (∀ a b : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt w (A t (w t)) t) ∧
      ∀ t : ℝ, w (t + T) = μ • w t) ↔
      ∃ x₀ : E, x₀ ≠ 0 ∧ l1LinearPropagator A T 0 x₀ = μ • x₀ := by
  constructor
  · rintro ⟨w, hw_ne, hw_ac, hw_deriv, hw_twist⟩
    have hw_rep (t : ℝ) : w t = l1LinearPropagator A t 0 (w 0) := by
      obtain ⟨hAm, hAn⟩ := locallyIntegrable_to_uIcc hA 0 t
      exact eq_l1LinearPropagator_apply_of_ae_hasDerivAt hAm hAn (hw_ac 0 t)
        (hw_deriv (min 0 t) (max 0 t))
    refine ⟨w 0, fun h0 ↦ hw_ne (funext fun t ↦ by rw [hw_rep t, h0, map_zero, Pi.zero_apply]), ?_⟩
    exact (hw_rep T).symm.trans (by simpa only [zero_add] using hw_twist 0)
  · rintro ⟨x₀, hx₀, heig⟩
    let w : ℝ → E := fun t ↦ l1LinearPropagator A t 0 x₀
    refine ⟨w, ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun t ↦ ?_⟩
    · intro h0
      exact hx₀ (by simpa [w] using congrFun h0 0)
    · exact (ContinuousLinearMap.apply ℝ E x₀).lipschitzWith.comp_absolutelyContinuousOnInterval
        (absolutelyContinuousOnInterval_l1LinearPropagator_of_locallyIntegrable hA 0 a b)
    · filter_upwards [ae_hasDerivAt_l1LinearPropagator_of_locallyIntegrable hA 0 a b] with t ht
      exact (ContinuousLinearMap.apply ℝ E x₀).hasFDerivAt.comp_hasDerivAt t ht
    · dsimp only [w]
      have hshift : l1LinearPropagator A (t + T) T = l1LinearPropagator A t 0 := by
        simpa only [zero_add] using l1LinearPropagator_add_period hA hper t 0
      rw [← l1LinearPropagator_comp_of_locallyIntegrable hA (t + T) T 0,
        ContinuousLinearMap.comp_apply, hshift, heig, map_smul]

/-- **Periodic forcing shift invariance** for `ODE.l1VariationOfConstants` when both `A` and `g`
are `T`-periodic. -/
theorem l1VariationOfConstants_add_period {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    (hA : LocallyIntegrable A volume) {T : ℝ} (hAper : Function.Periodic A T)
    (hgper : Function.Periodic g T) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    l1VariationOfConstants A g (t₀ + T) x₀ (t + T) = l1VariationOfConstants A g t₀ x₀ t := by
  rw [l1VariationOfConstants_def, l1VariationOfConstants_def,
    l1LinearPropagator_add_period hA hAper t t₀]
  congr 1
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun s ↦ l1LinearPropagator A (t + T) s (g s)) T (a := t₀) (b := t)
  rw [← hcomp]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [l1LinearPropagator_add_period hA hAper t s, hgper s]

end PeriodicPropagator

/-! ### 4. Linear differential inequalities, logarithmic-norm bounds, and Volterra comparison -/

section ComparisonAndVolterra

private lemma le_exp_integral_add_integral_of_ae_deriv_le_aux {z α β : ℝ → ℝ} {a b : ℝ}
    (hz_ac : AbsolutelyContinuousOnInterval z a b)
    (hα : IntegrableOn α (Icc a b)) (hβ : IntegrableOn β (Icc a b))
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      DifferentiableAt ℝ z t → deriv z t ≤ α t * z t + β t) :
    ∀ t ∈ Icc a b,
      z t ≤ z a * Real.exp (∫ s in a..t, α s) +
        ∫ s in a..t, Real.exp (∫ τ in s..t, α τ) * β s := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  have hα_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hα
  let K : ℝ → ℝ := fun r ↦ ∫ τ in a..r, α τ
  let Φ : ℝ → ℝ := fun r ↦ z r * Real.exp (-K r)
  have hK_ac : AbsolutelyContinuousOnInterval K a b :=
    hα_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hz_t : AbsolutelyContinuousOnInterval z a t := hz_ac.mono hsub
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a t :=
    hz_t.mul ((hK_ac.neg.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt).mono hsub)
  have hd_le : ∀ᵐ s ∂volume.restrict (Icc a t), deriv Φ s ≤ β s * Real.exp (-K s) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv, hz_t.ae_differentiableAt,
      hα_i.ae_hasDerivAt_integral] with s hsd hsz hsK hst
    have hsb : s ∈ Icc a b := ⟨hst.1, hst.2.trans ht.2⟩
    have hsz_d : DifferentiableAt ℝ z s := hsz (uIcc_of_le ht.1 ▸ hst)
    have hdΦ : HasDerivAt Φ ((deriv z s - α s * z s) * Real.exp (-K s)) s :=
      (hsz_d.hasDerivAt.mul (hsK (uIcc_of_le hab ▸ hsb) a left_mem_uIcc).neg.exp).congr_deriv
        (by simp only [K, Pi.neg_apply]; ring)
    rw [hdΦ.deriv]
    exact mul_le_mul_of_nonneg_right (by linarith [hsd hsb hsz_d]) (Real.exp_nonneg _)
  have hrhs_cont : ContinuousOn (fun s ↦ Real.exp (-K s)) (Icc a t) :=
    (Real.continuous_exp.comp continuous_neg).comp_continuousOn
      ((hK_ac.mono hsub).continuousOn.mono (by rw [uIcc_of_le ht.1]))
  have hrhs_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (integrableOn_mul_continuousOn_l1 (hβ.mono_set (Icc_subset_Icc_right ht.2)) hrhs_cont)
  have hint_le : Φ t - Φ a ≤ ∫ s in a..t, β s * Real.exp (-K s) := by
    rw [← hΦ_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict ht.1 hΦ_ac.intervalIntegrable_deriv
      hrhs_iv hd_le
  have hΦa : Φ a = z a := by simp [Φ, K]
  have hm := mul_le_mul_of_nonneg_right (by linarith [hint_le, hΦa] :
    z t * Real.exp (-K t) ≤ z a + ∫ s in a..t, β s * Real.exp (-K s)) (Real.exp_nonneg (K t))
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, add_mul,
    ← intervalIntegral.integral_mul_const] at hm
  refine hm.trans_eq (congrArg (z a * Real.exp (K t) + ·)
    (intervalIntegral.integral_congr fun s hs ↦ ?_))
  rw [uIcc_of_le ht.1] at hs
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hα_i.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact Icc_subset_Icc_right (hs.2.trans ht.2)))
    (hα_i.mono_set (by
      rw [uIcc_of_le hs.2, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2))
  have hKt : K t - K s = ∫ τ in s..t, α τ := by dsimp only [K]; linarith
  calc β s * Real.exp (-K s) * Real.exp (K t)
    _ = (Real.exp (K t) * Real.exp (-K s)) * β s := by ring
    _ = Real.exp (K t + -K s) * β s := by rw [← Real.exp_add]
    _ = Real.exp (∫ τ in s..t, α τ) * β s := by rw [← sub_eq_add_neg, hKt]

/-- **Scalar $L^1$ linear differential inequality comparison**: if `z` is AC on `[a, b]` and
satisfies `deriv z t ≤ α t * z t + β t` a.e.\ on `[a, b]` with `α, β ∈ L¹([a, b])`, then
`z t ≤ z a * exp (∫ s in a..t, α s) + ∫ s in a..t, exp (∫ τ in s..t, α τ) * β s`. -/
theorem le_exp_integral_add_integral_of_ae_deriv_le {z α β : ℝ → ℝ} {a b : ℝ}
    (hz_ac : AbsolutelyContinuousOnInterval z a b)
    (hα : IntegrableOn α (Icc a b)) (hβ : IntegrableOn β (Icc a b))
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv z t ≤ α t * z t + β t) :
    ∀ t ∈ Icc a b,
      z t ≤ z a * Real.exp (∫ s in a..t, α s) +
        ∫ s in a..t, Real.exp (∫ τ in s..t, α τ) * β s :=
  le_exp_integral_add_integral_of_ae_deriv_le_aux hz_ac hα hβ (hderiv.mono fun _ ht _ ↦ ht)

/-- **Forced Coppel--Lozinskii logarithmic-norm comparison** for Banach-space (and arbitrary
real normed-space) $L^1_{\mathrm{loc}}$-Carathéodory ODEs `y'(t) = A(t) y(t) + g(t)` on `[a, b]`.
-/
theorem norm_le_exp_integral_logNorm_add_integral_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : ℝ → E →L[ℝ] E} {g y : ℝ → E} {a b : ℝ}
    (hA : LocallyIntegrable A volume) (hg : LocallyIntegrable g volume)
    (hy_ac : AbsolutelyContinuousOnInterval y a b)
    (hy_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (A t (y t) + g t) t) :
    ∀ t ∈ Icc a b,
      ‖y t‖ ≤ ‖y a‖ * Real.exp (∫ s in a..t, (A s).logNorm) +
        ∫ s in a..t, Real.exp (∫ τ in s..t, (A τ).logNorm) * ‖g s‖ := by
  obtain ⟨hAm, hAn⟩ := locallyIntegrable_to_Icc hA a b
  obtain ⟨_, hgn⟩ := locallyIntegrable_to_Icc hg a b
  refine le_exp_integral_add_integral_of_ae_deriv_le_aux
    (lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hy_ac)
    (integrableOn_logNorm hAm hAn) hgn
    (hy_deriv.mono fun s hys hsn ↦ ?_)
  calc deriv (fun r ↦ ‖y r‖) s
    _ ≤ NormedSpace.normTangentPos (y s) (A s (y s) + g s) := (deriv_norm_comp_bounds hys hsn).2
    _ ≤ NormedSpace.normTangentPos (y s) (A s (y s)) +
          NormedSpace.normTangentPos (y s) (g s) :=
        NormedSpace.normTangentPos_add_le (y s) (A s (y s)) (g s)
    _ ≤ (A s).logNorm * ‖y s‖ + ‖g s‖ :=
        add_le_add (ContinuousLinearMap.normTangentPos_apply_le_logNorm_mul_norm (A s) (y s))
          (NormedSpace.normTangentPos_le_norm (y s) (g s))

/-- **Forced Coppel--Lozinskii norm bound** for `ODE.l1VariationOfConstants` on `[t₀, t]`. -/
theorem norm_l1VariationOfConstants_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    (hA : LocallyIntegrable A volume) (hg : LocallyIntegrable g volume)
    {t₀ t : ℝ} (ht : t₀ ≤ t) (x₀ : E) :
    ‖l1VariationOfConstants A g t₀ x₀ t‖ ≤
      ‖x₀‖ * Real.exp (∫ s in t₀..t, (A s).logNorm) +
        ∫ s in t₀..t, Real.exp (∫ τ in s..t, (A τ).logNorm) * ‖g s‖ := by
  simpa only [l1VariationOfConstants_self] using
    norm_le_exp_integral_logNorm_add_integral_norm hA hg
      (absolutelyContinuousOnInterval_l1VariationOfConstants hA hg t₀ x₀ t₀ t)
      (ae_hasDerivAt_l1VariationOfConstants hA hg t₀ x₀ t₀ t) t ⟨ht, le_rfl⟩

/-- **Nonautonomous $L^1$ Volterra convolution inequality (kernel form)**: if `u, ψ` are
continuous on `[a, b]`, `k ∈ L¹([a, b])` with `0 ≤ k` a.e.\ on `[a, b]`, and
`u t ≤ ψ t + ∫ s in a..t, k s * u s` on `[a, b]`, then
`u t ≤ ψ t + ∫ s in a..t, exp (∫ τ in s..t, k τ) * k s * ψ s` on `[a, b]`. -/
theorem le_add_integral_exp_mul_of_le_add_integral_mul_l1 {u ψ k : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hψ : ContinuousOn ψ (Icc a b))
    (hk : IntegrableOn k (Icc a b)) (hk₀ : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (hle : ∀ t ∈ Icc a b, u t ≤ ψ t + ∫ s in a..t, k s * u s) :
    ∀ t ∈ Icc a b,
      u t ≤ ψ t + ∫ s in a..t, Real.exp (∫ τ in s..t, k τ) * k s * ψ s := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  let I : ℝ → ℝ := fun r ↦ ∫ s in a..r, k s * u s
  have hku_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (integrableOn_mul_continuousOn_l1 hk hu)
  have hI_ac : AbsolutelyContinuousOnInterval I a b :=
    hku_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hI_deriv : ∀ᵐ s ∂volume.restrict (Icc a b), deriv I s ≤ k s * I s + k s * ψ s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hk₀, hku_iv.ae_hasDerivAt_integral]
      with s hsk hsI hsb
    rw [(hsI (uIcc_of_le hab ▸ hsb) a left_mem_uIcc).deriv]
    have hle_s := hle s hsb
    dsimp only [I] at hle_s ⊢
    nlinarith [hsk hsb]
  have hcomp := le_exp_integral_add_integral_of_ae_deriv_le hI_ac hk
    (integrableOn_mul_continuousOn_l1 hk hψ) hI_deriv t ht
  have hIa : I a = 0 := by simp [I]
  rw [hIa, zero_mul, zero_add] at hcomp
  have hcongr : (∫ s in a..t, Real.exp (∫ τ in s..t, k τ) * (k s * ψ s)) =
      ∫ s in a..t, Real.exp (∫ τ in s..t, k τ) * k s * ψ s :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith [hle t ht, hcomp, hcongr]

/-- **Exponential Volterra comparison for nondecreasing forcing**: under the hypotheses of
`ODE.le_add_integral_exp_mul_of_le_add_integral_mul_l1`, if `ψ` is also nondecreasing on `[a, b]`,
then `u t ≤ ψ t * Real.exp (∫ s in a..t, k s)` for all `t ∈ [a, b]`. -/
theorem le_mul_exp_integral_of_le_add_integral_mul_l1_monotone {u ψ k : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hψ_cont : ContinuousOn ψ (Icc a b))
    (hψ_mono : MonotoneOn ψ (Icc a b))
    (hk : IntegrableOn k (Icc a b)) (hk₀ : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (hle : ∀ t ∈ Icc a b, u t ≤ ψ t + ∫ s in a..t, k s * u s) :
    ∀ t ∈ Icc a b, u t ≤ ψ t * Real.exp (∫ s in a..t, k s) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hkern := le_add_integral_exp_mul_of_le_add_integral_mul_l1 hu hψ_cont hk hk₀ hle t ht
  have hk_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hk
  let K : ℝ → ℝ := fun r ↦ ∫ τ in a..r, k τ
  let F : ℝ → ℝ := fun s ↦ -Real.exp (K t - K s)
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  have hK_ac := hk_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hF_ac : AbsolutelyContinuousOnInterval F a t :=
    ((((LipschitzWith.const (K t)).lipschitzOnWith.absolutelyContinuousOnInterval).sub
      hK_ac).comp_of_contDiffAt (φ := fun r ↦ -Real.exp r)
        fun _ _ ↦ Real.contDiff_exp.neg.contDiffAt).mono hsub
  have hK_diff : ∀ s ∈ Icc a t, K t - K s = ∫ τ in s..t, k τ := fun s hs ↦ by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hk_i.mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact Icc_subset_Icc_right (hs.2.trans ht.2)))
      (hk_i.mono_set (by
        rw [uIcc_of_le hs.2, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2))
    dsimp only [K]; linarith
  have hF_congr : ∀ᵐ s, s ∈ uIoc a t → Real.exp (∫ τ in s..t, k τ) * k s = deriv F s := by
    filter_upwards [hk_i.ae_hasDerivAt_integral] with s hsK hst
    rw [uIoc_of_le ht.1] at hst
    have hdK := hsK (uIcc_of_le hab ▸ ⟨hst.1.le, hst.2.trans ht.2⟩) a left_mem_uIcc
    have hdF : HasDerivAt F (k s * Real.exp (K t - K s)) s :=
      ((hdK.const_sub (K t)).exp.neg).congr_deriv (by ring)
    rw [hdF.deriv, hK_diff s ⟨hst.1.le, hst.2⟩, mul_comm]
  have hint_kern : (∫ s in a..t, Real.exp (∫ τ in s..t, k τ) * k s) =
      Real.exp (∫ τ in a..t, k τ) - 1 := by
    rw [intervalIntegral.integral_congr_ae hF_congr, hF_ac.integral_deriv_eq_sub]
    simp only [F, K, sub_self, Real.exp_zero, intervalIntegral.integral_same, sub_zero]
    ring
  have hE_cont : ContinuousOn (fun s ↦ Real.exp (K t - K s)) (Icc a t) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.sub
      ((hK_ac.mono hsub).continuousOn.mono (by rw [uIcc_of_le ht.1])))
  have hEk_int : IntegrableOn (fun s ↦ Real.exp (∫ τ in s..t, k τ) * k s) (Icc a t) := by
    refine (integrableOn_mul_continuousOn_l1
      (hk.mono_set (Icc_subset_Icc_right ht.2)) hE_cont).congr_fun
      (fun s hs ↦ by dsimp only; rw [hK_diff s hs, mul_comm]) measurableSet_Icc
  have hEkψ_int : IntegrableOn (fun s ↦ Real.exp (∫ τ in s..t, k τ) * k s * ψ s) (Icc a t) :=
    (integrableOn_mul_continuousOn_l1 hEk_int
      (hψ_cont.mono (Icc_subset_Icc_right ht.2))).congr_fun (fun _ _ ↦ rfl) measurableSet_Icc
  have hmono_ae : ∀ᵐ s ∂volume.restrict (Icc a t),
      Real.exp (∫ τ in s..t, k τ) * k s * ψ s ≤
        Real.exp (∫ τ in s..t, k τ) * k s * ψ t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hk₀] with s hsk hst
    have hsb : s ∈ Icc a b := ⟨hst.1, hst.2.trans ht.2⟩
    exact mul_le_mul_of_nonneg_left (hψ_mono hsb ht hst.2)
      (mul_nonneg (Real.exp_nonneg _) (hsk hsb))
  have hint_le := intervalIntegral.integral_mono_ae_restrict ht.1
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hEkψ_int)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hEk_int).mul_const (ψ t))
    hmono_ae
  rw [intervalIntegral.integral_mul_const, hint_kern] at hint_le
  linarith

/-- **Banach-space norm Volterra convolution inequality**: if `y : ℝ → E` is continuous on
`[a, b]`, `ψ` is continuous on `[a, b]`, `k ∈ L¹([a, b])` is a.e.\ nonnegative, and
`‖y t‖ ≤ ψ t + ∫ s in a..t, k s * ‖y s‖` on `[a, b]`, then
`‖y t‖ ≤ ψ t + ∫ s in a..t, Real.exp (∫ τ in s..t, k τ) * k s * ψ s` on `[a, b]`. -/
theorem norm_le_add_integral_norm_exp_of_norm_le_add_integral {E : Type*}
    [NormedAddCommGroup E] {y : ℝ → E} {ψ k : ℝ → ℝ} {a b : ℝ}
    (hy : ContinuousOn y (Icc a b)) (hψ : ContinuousOn ψ (Icc a b))
    (hk : IntegrableOn k (Icc a b)) (hk₀ : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (hle : ∀ t ∈ Icc a b, ‖y t‖ ≤ ψ t + ∫ s in a..t, k s * ‖y s‖) :
    ∀ t ∈ Icc a b,
      ‖y t‖ ≤ ψ t + ∫ s in a..t, Real.exp (∫ τ in s..t, k τ) * k s * ψ s :=
  le_add_integral_exp_mul_of_le_add_integral_mul_l1 hy.norm hψ hk hk₀ hle

end ComparisonAndVolterra

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma locallyIntegrable_smul_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (B : E →L[ℝ] E) :
    LocallyIntegrable (fun t ↦ f t • B) volume := by
  intro t
  obtain ⟨U, hU, hInt⟩ := hf t
  refine ⟨U, hU, (hInt.norm.mul_const ‖B‖).mono'
    ((continuous_id.smul continuous_const).comp_aestronglyMeasurable hInt.aestronglyMeasurable)
    (Eventually.of_forall fun τ ↦ ?_)⟩
  rw [norm_smul, Real.norm_eq_abs]

private lemma integral_indicator_Icc_eq_zero {a b c d : ℝ} (hab : a ≤ b)
    (hdisj : b ≤ c ∨ d ≤ a) :
    (∫ s in a..b, (Icc c d).indicator (fun _ ↦ (1 : ℝ)) s) = 0 := by
  have heq : ∀ᵐ s, s ∈ uIoc a b → (Icc c d).indicator (fun _ ↦ (1 : ℝ)) s = 0 := by
    filter_upwards [ae_ne_real a, ae_ne_real b] with s _ hsb hs
    rw [uIoc_of_le hab] at hs
    refine Set.indicator_of_notMem (fun hm ↦ ?_) _
    rcases hdisj with hbc | hda
    · exact hsb (le_antisymm hs.2 (hbc.trans hm.1))
    · linarith [hs.1, hm.2, hda]
  rw [intervalIntegral.integral_congr_ae heq]; simp

private lemma integral_indicator_Icc_eq_sub {a b c d : ℝ} (hab : a ≤ b)
    (hac : c ≤ a) (hbd : b ≤ d) :
    (∫ s in a..b, (Icc c d).indicator (fun _ ↦ (1 : ℝ)) s) = b - a := by
  have heq : ∀ s ∈ uIcc a b, (Icc c d).indicator (fun _ ↦ (1 : ℝ)) s = 1 := fun s hs ↦ by
    rw [uIcc_of_le hab] at hs
    exact Set.indicator_of_mem (⟨hac.trans hs.1, hs.2.trans hbd⟩ : s ∈ Icc c d) _
  rw [intervalIntegral.integral_congr heq]; simp

/-- **Discontinuous inhomogeneous indicator witness** on `[0, 2]`: both `A t = χ_{[0, 1]}(t) • 1`
and `g t = χ_{[1, 2]}(t)` are locally integrable and discontinuous on `[0, 2]`, the Duhamel
solution with `y(0) = 1` satisfies `y(2) = Real.exp 1 + 1`, and this attains exact equality in
`ODE.norm_l1VariationOfConstants_le`. -/
theorem l1VariationOfConstants_indicator_zero_two :
    let χ₁ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
    let χ₂ : ℝ → ℝ := (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))
    let A : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ χ₁ t • (1 : ℝ →L[ℝ] ℝ)
    ¬ ContinuousOn A (Icc 0 2) ∧ ¬ ContinuousOn χ₂ (Icc 0 2) ∧
      LocallyIntegrable A volume ∧ LocallyIntegrable χ₂ volume ∧
      l1VariationOfConstants A χ₂ 0 1 2 = Real.exp 1 + 1 ∧
      ‖(1 : ℝ)‖ * Real.exp (∫ s in (0 : ℝ)..2, (A s).logNorm) +
          ∫ s in (0 : ℝ)..2, Real.exp (∫ τ in s..2, (A τ).logNorm) * ‖χ₂ s‖ =
        Real.exp 1 + 1 := by
  intro χ₁ χ₂ A
  have hχ₁_loc : LocallyIntegrable χ₁ volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hχ₂_loc : LocallyIntegrable χ₂ volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hA_loc : LocallyIntegrable A volume := locallyIntegrable_smul_clm hχ₁_loc 1
  have hχ₂_nc : ¬ ContinuousOn χ₂ (Icc 0 2) := fun hc ↦ by
    have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝[Icc 0 2] 1) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)),
          Eventually.of_forall fun n : ℕ ↦
            ⟨by linarith [inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] :
               (1 : ℝ) ≤ n + 2)],
             by linarith [inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n] :
               (0 : ℝ) < n + 2)]⟩⟩
    have hlim := (hc 1 (by norm_num)).tendsto.comp hseq
    have hev0 : (χ₂ ∘ fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) = fun _ ↦ (0 : ℝ) := by
      ext n; dsimp [χ₂]; refine Set.indicator_of_notMem (fun hm ↦ ?_) _
      linarith [hm.1, inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n] : (0 : ℝ) < n + 2)]
    rw [show χ₂ 1 = 1 from Set.indicator_of_mem (by norm_num) _, hev0] at hlim
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)
  let y : ℝ → ℝ := fun t ↦ Real.exp (min t 1) + max (t - 1) 0
  have hy_cont : ContinuousOn y (Icc 0 2) := by fun_prop
  have hy_eq : ∀ t ∈ Icc (0 : ℝ) 2, y t = 1 + ∫ s in (0 : ℝ)..t, (A s (y s) + χ₂ s) := by
    intro t ht
    have h_ae1 : ∀ r ∈ Icc (0 : ℝ) 1,
        (∫ s in (0 : ℝ)..r, (A s (y s) + χ₂ s)) = Real.exp r - 1 := fun r hr ↦ by
      have hc : (∫ s in (0 : ℝ)..r, (A s (y s) + χ₂ s)) = ∫ s in (0 : ℝ)..r, Real.exp s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_ne_real 1] with s hs1 hsr
        rw [uIoc_of_le hr.1] at hsr
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hsr.1.le, hsr.2.trans hr.2⟩
        have hs12 : s ∉ Icc (1 : ℝ) 2 := fun hm ↦ hs1 (le_antisymm (hsr.2.trans hr.2) hm.1)
        simp [A, χ₁, χ₂, Set.indicator_of_mem hs01, Set.indicator_of_notMem hs12, y,
          min_eq_left hs01.2, max_eq_right (by linarith [hs01.2] : s - 1 ≤ 0)]
      have hexp := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ Real.hasDerivAt_exp s) (Real.continuous_exp.intervalIntegrable 0 r)
      rw [hc, hexp, Real.exp_zero]
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [h_ae1 t ⟨ht.1, ht1⟩]
      dsimp only [y]
      rw [min_eq_left ht1, max_eq_right (by linarith)]; ring
    · have hAy_iv := intervalIntegrable_of_integrableOn_uIcc (by
        rw [min_eq_left ht.1, max_eq_right ht.1]
        exact ((isCaratheodoryLipschitzOn_affineLinear hA_loc hχ₂_loc ht.1).integrableOn_comp
          (hy_cont.mono (Icc_subset_Icc_right ht.2))))
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hAy_iv.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le ht.1]
                             exact Icc_subset_Icc_right ht1.le))
        (hAy_iv.mono_set (by rw [uIcc_of_le ht1.le, uIcc_of_le ht.1]
                             exact Icc_subset_Icc_left zero_le_one))
      have h1t : (∫ s in (1 : ℝ)..t, (A s (y s) + χ₂ s)) = t - 1 := by
        have hc : (∫ s in (1 : ℝ)..t, (A s (y s) + χ₂ s)) = ∫ _ in (1 : ℝ)..t, (1 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [ae_ne_real 1] with s hs1 hsr
          rw [uIoc_of_le ht1.le] at hsr
          have hs01 : s ∉ Icc (0 : ℝ) 1 := fun hm ↦ hs1 (le_antisymm hm.2 hsr.1.le)
          have hs12 : s ∈ Icc (1 : ℝ) 2 := ⟨hsr.1.le, hsr.2.trans ht.2⟩
          simp [A, χ₁, χ₂, Set.indicator_of_notMem hs01, Set.indicator_of_mem hs12]
        rw [hc]; simp
      rw [← hadj, h_ae1 1 ⟨zero_le_one, le_rfl⟩, h1t]
      dsimp only [y]
      rw [min_eq_right ht1.le, max_eq_left (by linarith)]; ring
  have hy_voc : l1VariationOfConstants A χ₂ 0 1 2 = Real.exp 1 + 1 := by
    have heq := ((l1VariationOfConstants_eq_iff_eq_add_intervalIntegral (by norm_num)
      ⟨le_rfl, by norm_num⟩ hA_loc hχ₂_loc hy_cont 1).mp hy_eq) 2 ⟨by norm_num, le_rfl⟩
    rw [← heq]; norm_num [y]
  have hlog_eq (s : ℝ) : (A s).logNorm = χ₁ s := by simp [A]
  have hbound : ‖(1 : ℝ)‖ * Real.exp (∫ s in (0 : ℝ)..2, (A s).logNorm) +
      ∫ s in (0 : ℝ)..2, Real.exp (∫ τ in s..2, (A τ).logNorm) * ‖χ₂ s‖ = Real.exp 1 + 1 := by
    simp_rw [hlog_eq]
    have hχ₁_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mpr
      (hχ₁_loc.integrableOn_isCompact isCompact_Icc (k := Icc 0 2))
    have hχ₂_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mpr
      (hχ₂_loc.integrableOn_isCompact isCompact_Icc (k := Icc 0 2))
    have h02_int : (∫ s in (0 : ℝ)..2, χ₁ s) = 1 := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hχ₁_iv.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
                             exact Icc_subset_Icc_right (by norm_num)))
        (hχ₁_iv.mono_set (by rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2),
                                 uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
                             exact Icc_subset_Icc_left zero_le_one))
      have h01 := integral_indicator_Icc_eq_sub (c := 0) (d := 1) zero_le_one le_rfl le_rfl
      have h12 := integral_indicator_Icc_eq_zero (c := 0) (d := 1)
        (by norm_num : (1 : ℝ) ≤ 2) (Or.inr le_rfl)
      change (∫ s in (0 : ℝ)..1, χ₁ s) = 1 - 0 at h01
      change (∫ s in (1 : ℝ)..2, χ₁ s) = 0 at h12
      linarith
    have hint_rhs : (∫ s in (0 : ℝ)..2, Real.exp (∫ τ in s..2, χ₁ τ) * ‖χ₂ s‖) = 1 := by
      have heq_f : ∀ᵐ s, s ∈ uIoc (0 : ℝ) 2 →
          Real.exp (∫ τ in s..2, χ₁ τ) * ‖χ₂ s‖ = χ₂ s := by
        filter_upwards [ae_ne_real 1] with s _ _
        by_cases hm : s ∈ Icc (1 : ℝ) 2
        · have hs12 := integral_indicator_Icc_eq_zero (c := 0) (d := 1) hm.2 (Or.inr hm.1)
          change (∫ τ in s..2, χ₁ τ) = 0 at hs12
          simp [χ₂, Set.indicator_of_mem hm, hs12]
        · simp [χ₂, Set.indicator_of_notMem hm]
      rw [intervalIntegral.integral_congr_ae heq_f]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hχ₂_iv.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
                             exact Icc_subset_Icc_right (by norm_num)))
        (hχ₂_iv.mono_set (by rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2),
                                 uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
                             exact Icc_subset_Icc_left zero_le_one))
      have h01 := integral_indicator_Icc_eq_zero (c := 1) (d := 2) zero_le_one (Or.inl le_rfl)
      have h12 := integral_indicator_Icc_eq_sub (c := 1) (d := 2)
        (by norm_num : (1 : ℝ) ≤ 2) le_rfl le_rfl
      change (∫ s in (0 : ℝ)..1, χ₂ s) = 0 at h01
      change (∫ s in (1 : ℝ)..2, χ₂ s) = 2 - 1 at h12
      linarith
    rw [h02_int, hint_rhs]; simp
  exact ⟨l1LinearPropagator_indicator_zero_two.1, hχ₂_nc, hA_loc, hχ₂_loc, hy_voc, hbound⟩

private lemma squareWave_not_continuous :
    ¬ Continuous ({t : ℝ | Int.fract (t / 2) < 1 / 2}.indicator (fun _ ↦ (1 : ℝ))) := by
  intro hw_cont
  let w : ℝ → ℝ := {t : ℝ | Int.fract (t / 2) < 1 / 2}.indicator (fun _ ↦ (1 : ℝ))
  have hseq : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 3)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))).neg
  have hlim := (hw_cont.tendsto 0).comp hseq
  have hev0 : (w ∘ fun n : ℕ ↦ -(((n : ℝ) + 3)⁻¹)) = fun _ ↦ (0 : ℝ) := by
    ext n; dsimp [w]
    have hn : (0 : ℝ) < (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv1 : ((n : ℝ) + 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hfl : Int.floor (-(((n : ℝ) + 3)⁻¹) / 2) = -1 := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith [inv_pos.mpr hn]⟩
    refine Set.indicator_of_notMem (fun hm ↦ ?_) _
    rw [Set.mem_ofPred_eq, Int.fract, hfl] at hm
    push_cast at hm
    have hlt3 : ((n : ℝ) + 3)⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith : (3 : ℝ) ≤ n + 3)
    linarith
  have hw0 : w 0 = 1 := Set.indicator_of_mem (by
    rw [Set.mem_ofPred_eq, zero_div, Int.fract_zero]; norm_num) _
  change Tendsto (w ∘ fun n : ℕ ↦ -(((n : ℝ) + 3)⁻¹)) atTop (𝓝 (w 0)) at hlim
  rw [hw0, hev0] at hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

private lemma squareWave_integral_two :
    (∫ s in (0 : ℝ)..2, {t : ℝ | Int.fract (t / 2) < 1 / 2}.indicator (fun _ ↦ (1 : ℝ)) s) =
      1 := by
  let w : ℝ → ℝ := {t : ℝ | Int.fract (t / 2) < 1 / 2}.indicator (fun _ ↦ (1 : ℝ))
  have hmeas_set : MeasurableSet {t : ℝ | Int.fract (t / 2) < 1 / 2} :=
    measurableSet_lt (measurable_fract.comp (measurable_id.div_const 2)) measurable_const
  have hw_loc : LocallyIntegrable w volume := (locallyIntegrable_const (1 : ℝ)).indicator hmeas_set
  have hw_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mpr
    (hw_loc.integrableOn_isCompact isCompact_Icc (k := Icc 0 2))
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hw_iv.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
                        exact Icc_subset_Icc_right (by norm_num)))
    (hw_iv.mono_set (by rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2),
                            uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
                        exact Icc_subset_Icc_left zero_le_one))
  have h01 : (∫ s in (0 : ℝ)..1, w s) = 1 := by
    have heq : ∀ᵐ s, s ∈ uIoc (0 : ℝ) 1 → w s = 1 := by
      filter_upwards [ae_ne_real 1] with s hs1 hs
      rw [uIoc_of_le zero_le_one] at hs
      have hlt1 : s < 1 := hs.2.lt_of_ne hs1
      have hfl : Int.fract (s / 2) = s / 2 :=
        Int.fract_eq_self.mpr ⟨by linarith [hs.1], by linarith⟩
      exact Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, hfl]; linarith) _
    rw [intervalIntegral.integral_congr_ae heq]; simp
  have h12 : (∫ s in (1 : ℝ)..2, w s) = 0 := by
    have heq : ∀ᵐ s, s ∈ uIoc (1 : ℝ) 2 → w s = 0 := by
      filter_upwards [ae_ne_real 2] with s hs2 hs
      rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
      have hlt2 : s < 2 := hs.2.lt_of_ne hs2
      have hfl : Int.fract (s / 2) = s / 2 :=
        Int.fract_eq_self.mpr ⟨by linarith [hs.1], by linarith⟩
      exact Set.indicator_of_notMem (fun hm ↦ by
        simp only [Set.mem_ofPred_eq, hfl] at hm; linarith [hs.1]) _
    rw [intervalIntegral.integral_congr_ae heq]; simp
  change (∫ s in (0 : ℝ)..1, w s) + (∫ s in (1 : ℝ)..2, w s) = ∫ s in (0 : ℝ)..2, w s at hadj
  linarith

/-- **Periodic discontinuous $2 \times 2$ square-wave monodromy witness** and **non-periodic
separation witness**: `A(t) = w(t) • diag(1, -1)` with `2`-periodic square wave `w` is
discontinuous and locally integrable, has exact monodromy `diag(e, e⁻¹)` at `T = 2` and
`diag(e², e⁻²)` at `2T = 4`, admits a nonzero Floquet solution with multiplier `e`, while a
compactly supported indicator operator violates `l1LinearPropagator_add_period`. -/
theorem l1LinearPropagator_squareWave_two_zero :
    let w : ℝ → ℝ := {t : ℝ | Int.fract (t / 2) < 1 / 2}.indicator (fun _ ↦ (1 : ℝ))
    let B₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toLpCLM 2 (Matrix.diagonal ![1, -1])
    let A : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun t ↦ w t • B₀
    ¬ Continuous A ∧ LocallyIntegrable A volume ∧ Function.Periodic A 2 ∧
      l1LinearPropagator A 2 0 = Matrix.toLpCLM 2 (Matrix.diagonal ![Real.exp 1, Real.exp (-1)]) ∧
      l1LinearPropagator A (2 * 2) 0 =
        Matrix.toLpCLM 2 (Matrix.diagonal ![Real.exp 2, Real.exp (-2)]) ∧
      (∃ z : ℝ → EuclideanSpace ℝ (Fin 2), z ≠ 0 ∧
        (∀ a b : ℝ, AbsolutelyContinuousOnInterval z a b) ∧
        (∀ a b : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt z (A t (z t)) t) ∧
        ∀ t : ℝ, z (t + 2) = Real.exp 1 • z t) ∧
      l1LinearPropagator (fun t ↦ (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t •
        (1 : ℝ →L[ℝ] ℝ)) (2 + 2) (0 + 2) ≠
        l1LinearPropagator (fun t ↦ (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t •
          (1 : ℝ →L[ℝ] ℝ)) 2 0 := by
  intro w B₀ A
  have hmeas_set : MeasurableSet {t : ℝ | Int.fract (t / 2) < 1 / 2} :=
    measurableSet_lt (measurable_fract.comp (measurable_id.div_const 2)) measurable_const
  have hw_loc : LocallyIntegrable w volume := (locallyIntegrable_const (1 : ℝ)).indicator hmeas_set
  have hA_loc : LocallyIntegrable A volume := locallyIntegrable_smul_clm hw_loc B₀
  have hw_per : Function.Periodic w 2 := fun t ↦ by
    simp only [w, Set.indicator_apply, Set.mem_ofPred_eq,
      show (t + 2) / 2 = t / 2 + 1 by ring, Int.fract_add_one]
  have hA_per : Function.Periodic A 2 := fun t ↦ by simp [A, hw_per t]
  let e₀ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 1 1
  have hBe₀ : B₀ e₀ = e₀ := by
    ext i; fin_cases i <;> simp [B₀, e₀, Matrix.toLpCLM_apply]
  have hBe₁ : B₀ e₁ = -e₁ := by
    ext i; fin_cases i <;> simp [B₀, e₁, Matrix.toLpCLM_apply]
  have hA_nc : ¬ Continuous A := fun hc ↦ squareWave_not_continuous (by
    have hcoord : Continuous fun t ↦ (A t e₀).ofLp 0 :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) e₀).continuous.comp hc)
    exact hcoord.congr fun t ↦ by dsimp only [A]; rw [smul_apply, hBe₀]; simp [e₀]; norm_num [w])
  have hU20 : l1LinearPropagator A 2 0 =
      Matrix.toLpCLM 2 (Matrix.diagonal ![Real.exp 1, Real.exp (-1)]) := by
    ext1 x
    let K : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, w s
    have hw_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mpr
      (hw_loc.integrableOn_isCompact isCompact_Icc (k := Icc 0 2))
    have hK_ac : AbsolutelyContinuousOnInterval K 0 2 :=
      hw_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    let z : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ Real.exp (K t) • (x.ofLp 0 • e₀) + Real.exp (-K t) • (x.ofLp 1 • e₁)
    have hz_ac : AbsolutelyContinuousOnInterval z 0 2 :=
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (x.ofLp 0 • e₀)).lipschitzWith.comp_absolutelyContinuousOnInterval
        (hK_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt)).add
        ((ContinuousLinearMap.toSpanSingleton ℝ
          (x.ofLp 1 • e₁)).lipschitzWith.comp_absolutelyContinuousOnInterval
          (hK_ac.neg.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt))
    have hz_deriv : ∀ᵐ t ∂volume.restrict (uIcc 0 2), HasDerivAt z (A t (z t)) t := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2), ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hw_iv.ae_hasDerivAt_integral] with t htK ht
      have hdK := htK (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ ht) 0 left_mem_uIcc
      have hd0 : HasDerivAt (fun τ ↦ Real.exp (K τ) • (x.ofLp 0 • e₀))
          ((w t * Real.exp (K t)) • (x.ofLp 0 • e₀)) t :=
        ((hdK.exp).smul_const (x.ofLp 0 • e₀)).congr_deriv (by dsimp only [K]; rw [mul_comm])
      have hd1 : HasDerivAt (fun τ ↦ Real.exp (-K τ) • (x.ofLp 1 • e₁))
          ((-w t * Real.exp (-K t)) • (x.ofLp 1 • e₁)) t :=
        (((hdK.neg).exp).smul_const (x.ofLp 1 • e₁)).congr_deriv (by
          dsimp only [K, Pi.neg_apply]; ring_nf)
      refine (hd0.add hd1).congr_deriv ?_
      simp only [A, z, smul_apply, map_add, map_smul, hBe₀, hBe₁, smul_neg]
      module
    obtain ⟨hAm, hAn⟩ := locallyIntegrable_to_uIcc hA_loc 0 2
    have hrep := eq_l1LinearPropagator_apply_of_ae_hasDerivAt hAm hAn hz_ac hz_deriv
    have hz0 : z 0 = x := by
      ext i; fin_cases i <;> simp [z, K, e₀, e₁]
    have hK2 : K 2 = 1 := squareWave_integral_two
    have hz2 : z 2 = Matrix.toLpCLM 2 (Matrix.diagonal ![Real.exp 1, Real.exp (-1)]) x := by
      ext i; fin_cases i <;>
        simp [z, hK2, e₀, e₁, Matrix.toLpCLM_apply, Matrix.mulVec_diagonal]
    rw [hz0, hz2] at hrep
    exact hrep.symm
  have hU40 : l1LinearPropagator A (2 * 2) 0 =
      Matrix.toLpCLM 2 (Matrix.diagonal ![Real.exp 2, Real.exp (-2)]) := by
    rw [show (2 * 2 : ℝ) = ((2 : ℕ) : ℝ) * 2 by norm_num,
      l1LinearPropagator_nat_mul hA_loc hA_per 2, hU20, sq,
      ContinuousLinearMap.mul_def, ← Matrix.toLpCLM_mul, Matrix.diagonal_mul_diagonal]
    congr 2; ext i; fin_cases i <;> simp [← Real.exp_add] <;> ring
  have heig : ∃ z : ℝ → EuclideanSpace ℝ (Fin 2), z ≠ 0 ∧
      (∀ a b : ℝ, AbsolutelyContinuousOnInterval z a b) ∧
      (∀ a b : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt z (A t (z t)) t) ∧
      ∀ t : ℝ, z (t + 2) = Real.exp 1 • z t := by
    refine (exists_ne_zero_ae_hasDerivAt_and_add_eq_smul_iff hA_loc hA_per (Real.exp 1)).mpr
      ⟨e₀, fun h ↦ by simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h,
        ?_⟩
    rw [hU20]
    ext i; fin_cases i <;> simp [e₀, Matrix.toLpCLM_apply]
  have hnonper : l1LinearPropagator (fun t ↦ (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t •
      (1 : ℝ →L[ℝ] ℝ)) (2 + 2) (0 + 2) ≠
      l1LinearPropagator (fun t ↦ (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t •
        (1 : ℝ →L[ℝ] ℝ)) 2 0 := by
    let A₀ : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t •
      (1 : ℝ →L[ℝ] ℝ)
    have h42 : l1LinearPropagator A₀ (2 + 2) (0 + 2) = 1 := by
      have hA₀_loc : LocallyIntegrable A₀ volume :=
        locallyIntegrable_smul_clm ((locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Icc) 1
      have heq := l1LinearPropagator_apply_eq_add_intervalIntegral hA₀_loc (2 + 2) (0 + 2) (1 : ℝ)
      have hzero : (∫ τ in (0 + 2 : ℝ)..(2 + 2), A₀ τ (l1LinearPropagator A₀ τ (0 + 2) 1)) = 0 :=
        intervalIntegral.integral_zero_ae (Eventually.of_forall fun τ hτ ↦ by
          rw [uIoc_of_le (by norm_num)] at hτ
          have hm : τ ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [hτ.1, h.2]
          simp [A₀, Set.indicator_of_notMem hm])
      rw [hzero, add_zero] at heq
      exact ContinuousLinearMap.ext_ring (by simpa using heq)
    have h20 : l1LinearPropagator A₀ 2 0 = Real.exp 1 • (1 : ℝ →L[ℝ] ℝ) :=
      l1LinearPropagator_indicator_zero_two.2.1
    rw [h42, h20]
    intro h
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h
    simp only [one_apply_eq_self, smul_apply, smul_eq_mul, mul_one] at h1
    linarith [Real.add_one_le_exp (1 : ℝ)]
  exact ⟨hA_nc, hA_loc, hA_per, hU20, hU40, heig, hnonper⟩

end Witnesses

end ODE
