module

public import PaperLib.Analysis.PDE.NeumannEvolution.Spectral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Linear Neumann Parabolic Evolution in $H^1(0, T; L^2(\Omega)) \cap C^0([0, T]; W^{1,2}(\Omega))$

For any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), horizon `T > 0`, diffusivity `κ > 0`, initial
datum `u₀ ∈ W^{1,2}(Ω)`, and forcing `h ∈ L²(0, T; L²(Ω))`, this module constructs the unique
strong-in-time parabolic trajectory `u ∈ C⁰([0, T]; W^{1,2}(Ω))` with weak time derivative
`u' ∈ L²(0, T; L²(Ω))` solving the homogeneous Neumann parabolic equation
`κ ⟪u'(t), v⟫_{L²} + ⟪∇u(t), ∇v⟫_{L²} = ⟪h(t), v⟫_{L²}` for a.e. `t ∈ (0, T)` and all
`v ∈ W^{1,2}(Ω)`, via explicit variation of constants on the countable Neumann eigenbasis.

## Main declarations

* `TauCeti.PDE.IsLinearNeumannParabolicSolution`: strong-in-time homogeneous Neumann parabolic
  solution predicate in `H¹(0, T; L²(Ω)) ∩ C⁰([0, T]; W^{1,2}(Ω))`.
* `TauCeti.PDE.linearNeumannParabolic_l2_energy_identity`: `L²(Ω)` energy identity
  `(κ / 2) ‖u(t)‖_{L²}² + ∫₀ᵗ ‖∇u(s)‖_{L²}² ds = (κ / 2) ‖u₀‖_{L²}² + ∫₀ᵗ ⟪h(s), u(s)⟫_{L²} ds`.
* `TauCeti.PDE.eqOn_and_ae_eq_of_isLinearNeumannParabolicSolution`: uniqueness of `u` on `[0, T]`
  and `u'` a.e. on `(0, T)`.
* `TauCeti.PDE.exists_linearNeumannParabolic_H1H_C0V` and
  `TauCeti.PDE.existsUnique_linearNeumannParabolic_H1H_C0V`: spectral Galerkin existence,
  uniqueness, and exact `H¹(0, T; H)` gradient energy identity
  `κ ∫₀ᵗ ‖u'(s)‖² ds + (1 / 2) ‖∇u(t)‖² = (1 / 2) ‖∇u₀‖² + ∫₀ᵗ ⟪h(s), u'(s)⟫ ds`.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Solution predicate, $L^2$-testing identity, and uniqueness -/

section SolutionAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Strong-in-time homogeneous Neumann parabolic solution on `[0, T]` with initial datum
`u₀ ∈ W^{1,2}(Ω)`, diffusivity `κ`, and forcing `h : ℝ → L²(Ω)`:
1. `u` is continuous from `[0, T]` into `W^{1,2}(Ω)` with `u 0 = u₀`;
2. `u' ∈ L²(0, T; L²(Ω))` satisfies `W1p.value (u t) = W1p.value u₀ + ∫₀ᵗ u'(s) ds` on `[0, T]`;
3. for a.e. `t ∈ (0, T)` and all `v ∈ W^{1,2}(Ω)`,
   `κ ⟪u'(t), v⟫_{L²} + ⟪∇u(t), ∇v⟫_{L²} = ⟪h(t), v⟫_{L²}`. -/
def IsLinearNeumannParabolicSolution (Ω : Opens E) (T κ : ℝ) (u₀ : W1p volume Ω 2)
    (h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) (u : ℝ → W1p volume Ω 2)
    (u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧ MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
  (∀ t ∈ Icc 0 T, W1p.value (u t) = W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s) ∧
  ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : W1p volume Ω 2,
    κ * ⟪u' t, W1p.value v⟫_ℝ + ⟪W1p.gradient (u t), W1p.gradient v⟫_ℝ = ⟪h t, W1p.value v⟫_ℝ

/-- Unfolding characterization of `IsLinearNeumannParabolicSolution`. -/
@[simp, grind =]
theorem isLinearNeumannParabolicSolution_iff {Ω : Opens E} {T κ : ℝ} {u₀ : W1p volume Ω 2}
    {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {u : ℝ → W1p volume Ω 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))} :
    IsLinearNeumannParabolicSolution Ω T κ u₀ h u u' ↔
      ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧ MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T, W1p.value (u t) = W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : W1p volume Ω 2,
        κ * ⟪u' t, W1p.value v⟫_ℝ + ⟪W1p.gradient (u t), W1p.gradient v⟫_ℝ =
          ⟪h t, W1p.value v⟫_ℝ :=
  Iff.rfl

private lemma isFiniteMeasure_restrict_Ioo_local (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-- Fundamental theorem of calculus for `t ↦ (1 / 2) ‖w(t)‖²` when `w(t) = w₀ + ∫₀ᵗ w'(s) ds`
in a real Hilbert space `H` with `w' ∈ L²(0, T; H)`. -/
theorem half_norm_sq_bochner_primitive_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (hT : 0 ≤ T)
    (w₀ : H) {w' : ℝ → H} (hw' : MemLp w' 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (1 / 2 : ℝ) * ‖w₀ + ∫ s in (0 : ℝ)..t, w' s‖ ^ 2 =
      (1 / 2 : ℝ) * ‖w₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪w' s, w₀ + ∫ r in (0 : ℝ)..s, w' r⟫_ℝ := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  set w : ℝ → H := fun s ↦ w₀ + ∫ r in (0 : ℝ)..s, w' r
  have hw'_int : IntegrableOn w' (Ioo 0 T) volume := hw'.integrable one_le_two
  have hw_cont : ContinuousOn w (Icc 0 T) := continuousOn_const.add
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hw'_int
      ⟨le_rfl, hT⟩)
  have hw_mem : MemLp w 2 (volume.restrict (Ioo 0 T)) :=
    hw_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hwd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ w w' 1 :=
    ((TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩)
      (v := (1 : ℝ)) w₀).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hw'_int))
      |>.congr_ae_deriv (.of_forall fun s ↦ zero_add (w' s))
  let ι : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  have hwd_dual : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun s ↦ ι.gelfandDual (ι (w s))) (fun s ↦ innerSL ℝ (w' s)) 1 :=
    (hwd.clm_comp (innerSL ℝ)).congr_ae (.of_forall fun s ↦ by
      ext v; change innerSL ℝ (w s) v = ι.gelfandDual (ι (w s)) v
      rw [innerSL_apply_apply, ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply])
  have hid := hwd_dual.norm_sq_sub_norm_sq_eq_of_gelfandDual hw_mem
    ((innerSL ℝ (E := H)).comp_memLp' hw') hw_cont (.of_forall fun _ ↦ rfl) ⟨le_rfl, hT⟩ ht
  rw [show w 0 = w₀ by simp [w], show ∫ r in (0 : ℝ)..t, (innerSL ℝ (w' r)) (w r) =
    ∫ r in (0 : ℝ)..t, ⟪w' r, w r⟫_ℝ from rfl] at hid
  change (1 / 2 : ℝ) * ‖w t‖ ^ 2 = (1 / 2 : ℝ) * ‖w₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪w' s, w s⟫_ℝ
  linarith

/-- **$L^2(\Omega)$ testing energy identity** for any strong-in-time linear Neumann parabolic
solution:
`(κ / 2) ‖u(t)‖_{L²}² + ∫₀ᵗ ‖∇u(s)‖_{L²}² ds = (κ / 2) ‖u₀‖_{L²}² + ∫₀ᵗ ⟪h(s), u(s)⟫_{L²} ds`. -/
theorem linearNeumannParabolic_l2_energy_identity {Ω : Opens E} {T κ : ℝ} (hT : 0 ≤ T)
    {u₀ : W1p volume Ω 2} {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u : ℝ → W1p volume Ω 2} {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsol : IsLinearNeumannParabolicSolution Ω T κ u₀ h u u') {t : ℝ} (ht : t ∈ Icc 0 T) :
    (κ / 2) * ‖W1p.value (u t)‖ ^ 2 + ∫ s in (0 : ℝ)..t, ‖W1p.gradient (u s)‖ ^ 2 =
      (κ / 2) * ‖W1p.value u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪h s, W1p.value (u s)⟫_ℝ := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  rcases hsol with ⟨hu_cont, _, hu'_mem, hu_ftc, hpde⟩
  have hnorm := half_norm_sq_bochner_primitive_eq hT (W1p.value u₀) hu'_mem ht
  rw [← hu_ftc t ht] at hnorm
  have hval_cont : ContinuousOn (fun s ↦ W1p.value (u s)) (Icc 0 T) :=
    (W1p.value (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn hu_cont
  have hgrad_cont : ContinuousOn (fun s ↦ ‖W1p.gradient (u s)‖ ^ 2) (Icc 0 T) :=
    (((W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      hu_cont).norm).pow 2
  have hval_mem : MemLp (fun s ↦ W1p.value (u s)) 2 (volume.restrict (Ioo 0 T)) :=
    hval_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hu'_int : IntervalIntegrable (fun s ↦ κ * ⟪u' s, W1p.value (u s)⟫_ℝ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      (((hu'_mem.integrable_inner hval_mem).const_mul κ).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hgrad_int : IntervalIntegrable (fun s ↦ ‖W1p.gradient (u s)‖ ^ 2) volume 0 t :=
    (hgrad_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hprim_eq : ∫ s in (0 : ℝ)..t, ⟪u' s, W1p.value u₀ + ∫ r in (0 : ℝ)..s, u' r⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪u' s, W1p.value (u s)⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs; rw [hu_ftc s ⟨hs.1.le, hs.2.trans ht.2⟩]
  rw [hprim_eq] at hnorm
  have hpde_int : (∫ s in (0 : ℝ)..t, κ * ⟪u' s, W1p.value (u s)⟫_ℝ) +
      (∫ s in (0 : ℝ)..t, ‖W1p.gradient (u s)‖ ^ 2) =
      ∫ s in (0 : ℝ)..t, ⟪h s, W1p.value (u s)⟫_ℝ := by
    rw [← intervalIntegral.integral_add hu'_int hgrad_int, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hpde_t := (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hpde).mono
      fun s hs ↦ by simpa only [real_inner_self_eq_norm_sq] using hs (u s)
    rwa [ae_restrict_iff' measurableSet_Ioo] at hpde_t
  have hkint : ∫ s in (0 : ℝ)..t, κ * ⟪u' s, W1p.value (u s)⟫_ℝ =
      κ * ∫ s in (0 : ℝ)..t, ⟪u' s, W1p.value (u s)⟫_ℝ :=
    intervalIntegral.integral_const_mul κ _
  linarith [congrArg (κ * ·) hnorm, hkint]

/-- **Uniqueness of strong-in-time linear Neumann parabolic solutions.** Any two solutions on
`[0, T]` (`κ > 0`) with the same initial datum `u₀` and forcing `h` agree everywhere on `[0, T]`,
and their time derivatives agree almost everywhere on `(0, T)`. -/
theorem eqOn_and_ae_eq_of_isLinearNeumannParabolicSolution {Ω : Opens E} {T κ : ℝ}
    (hT : 0 ≤ T) (hκ : 0 < κ) {u₀ : W1p volume Ω 2}
    {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {u₁ u₂ : ℝ → W1p volume Ω 2}
    {u₁' u₂' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h₁ : IsLinearNeumannParabolicSolution Ω T κ u₀ h u₁ u₁')
    (h₂ : IsLinearNeumannParabolicSolution Ω T κ u₀ h u₂ u₂') :
    EqOn u₁ u₂ (Icc 0 T) ∧ u₁' =ᵐ[volume.restrict (Ioo 0 T)] u₂' := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  set w : ℝ → W1p volume Ω 2 := fun t ↦ u₁ t - u₂ t
  set w' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)) := fun t ↦ u₁' t - u₂' t
  have hv0 : W1p.value (0 : W1p volume Ω 2) = 0 := map_zero _
  have hw_sol : IsLinearNeumannParabolicSolution Ω T κ 0 0 w w' := by
    refine ⟨h₁.1.sub h₂.1, by simp [w, h₁.2.1, h₂.2.1], h₁.2.2.1.sub h₂.2.2.1, fun t ht ↦ ?_, ?_⟩
    · have hint1 : IntervalIntegrable u₁' volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
          ((h₁.2.2.1.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
      have hint2 : IntervalIntegrable u₂' volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
          ((h₂.2.2.1.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
      have hvsub : W1p.value (w t) = W1p.value (u₁ t) - W1p.value (u₂ t) := map_sub _ _ _
      rw [hvsub, hv0, zero_add, h₁.2.2.2.1 t ht, h₂.2.2.2.1 t ht, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hint1 hint2]
    · filter_upwards [h₁.2.2.2.2, h₂.2.2.2.2] with t ht₁ ht₂ v
      have hgv : W1p.gradient (w t) = W1p.gradient (u₁ t) - W1p.gradient (u₂ t) := map_sub _ _ _
      dsimp only [w']
      rw [Pi.zero_apply, inner_zero_left, inner_sub_left, hgv, inner_sub_left]
      linarith [ht₁ v, ht₂ v]
  have hw_eq0 : ∀ t ∈ Icc 0 T, u₁ t = u₂ t := fun t ht ↦ by
    have hen := linearNeumannParabolic_l2_energy_identity hT hw_sol ht
    rw [hv0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
      show ∫ s in (0 : ℝ)..t, ⟪(0 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) s,
        W1p.value (w s)⟫_ℝ = 0 by simp] at hen
    have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖W1p.gradient (w s)‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg ‖W1p.gradient (w s)‖
    have hval0 : W1p.value (w t) = 0 :=
      norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by nlinarith [sq_nonneg ‖W1p.value (w t)‖]
    exact sub_eq_zero.mp (W1p.ext_value (hval0.trans hv0.symm))
  refine ⟨hw_eq0, ?_⟩
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact .of_forall fun t ht ↦ False.elim (lt_irrefl 0 (ht.1.trans ht.2))
  · have hint : IntervalIntegrable w' volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr (hw_sol.2.2.1.integrable one_le_two)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hint.ae_hasDerivAt_integral] with t ht ht_mem
    have hd1 := ht (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self ht_mem) 0 left_mem_uIcc
    have hd0 : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, w' s) 0 t :=
      (hasDerivAt_const t (0 : Lp ℝ 2 (volume.restrict (Ω : Set E)))).congr_of_eventuallyEq <|
        Filter.Eventually.mono (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun r hr ↦ by
          have hftc := hw_sol.2.2.2.1 r (Ioo_subset_Icc_self hr)
          dsimp only [w] at hftc
          rw [sub_eq_zero.mpr (hw_eq0 r (Ioo_subset_Icc_self hr)), hv0, zero_add] at hftc
          exact hftc.symm
    exact sub_eq_zero.mp (hd1.unique hd0)

end SolutionAndUniqueness

/-! ### Scalar 1D variation-of-constants mode solver and uniform energy identity -/

section ScalarModeODE

/-- Exact variation-of-constants trajectory for the scalar mode ODE
`κ c'(t) + μ c(t) = g(t)`, `c(0) = c₀`. -/
def neumannModeCoeff (κ μ c₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(μ / κ) * t) * c₀ +
    κ⁻¹ * Real.exp (-(μ / κ) * t) * ∫ s in (0 : ℝ)..t, Real.exp ((μ / κ) * s) * g s

/-- Time-derivative candidate `c'(t) = κ⁻¹ (g(t) - μ c(t))` for `neumannModeCoeff`. -/
def neumannModeDeriv (κ μ c₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  κ⁻¹ * (g t - μ * neumannModeCoeff κ μ c₀ g t)

@[simp]
theorem neumannModeCoeff_zero (κ μ c₀ : ℝ) (g : ℝ → ℝ) :
    neumannModeCoeff κ μ c₀ g 0 = c₀ := by
  simp [neumannModeCoeff]

theorem neumannMode_ode_pointwise {κ : ℝ} (hκ : 0 < κ) (μ c₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    κ * neumannModeDeriv κ μ c₀ g t + μ * neumannModeCoeff κ μ c₀ g t = g t := by
  dsimp only [neumannModeDeriv]
  rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
  ring

private lemma exp_mul_integrableOn {T : ℝ} (α : ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 T) volume) :
    IntegrableOn (fun s ↦ Real.exp (α * s) * g s) (Ioo 0 T) volume := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (α * s)) := by fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := T)
    |>.exists_bound_of_continuousOn hcont.continuousOn
  refine (hg.norm.const_mul M).mono' (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM s (Ioo_subset_Icc_self hs)) (norm_nonneg (g s))

private lemma continuousOn_neumannModeCoeff {T : ℝ} (hT : 0 ≤ T) (κ μ c₀ : ℝ)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) :
    ContinuousOn (neumannModeCoeff κ μ c₀ g) (Icc 0 T) :=
  ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(μ / κ) * t) * c₀).continuousOn).add <|
    ((by fun_prop : Continuous fun t : ℝ ↦ κ⁻¹ * Real.exp (-(μ / κ) * t)).continuousOn).mul
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        (exp_mul_integrableOn (μ / κ) hg) ⟨le_rfl, hT⟩)

private lemma absolutelyContinuousOnInterval_neumannModeCoeff {T : ℝ} (hT : 0 ≤ T) (κ μ c₀ : ℝ)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) :
    AbsolutelyContinuousOnInterval (neumannModeCoeff κ μ c₀ g) 0 T := by
  have hint : IntervalIntegrable (fun s ↦ Real.exp ((μ / κ) * s) * g s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr (exp_mul_integrableOn (μ / κ) hg)
  have hc1 : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (-(μ / κ) * t) * c₀) := by fun_prop
  have hc2 : ContDiff ℝ 1 (fun t : ℝ ↦ κ⁻¹ * Real.exp (-(μ / κ) * t)) := by fun_prop
  exact hc1.contDiffOn.absolutelyContinuousOnInterval.add
    (hc2.contDiffOn.absolutelyContinuousOnInterval.fun_mul
      (hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc))

private lemma ae_hasDerivAt_neumannModeCoeff {T : ℝ} (hT : 0 ≤ T) {κ : ℝ} (hκ : 0 < κ)
    (μ c₀ : ℝ) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) :
    ∀ᵐ t, t ∈ uIcc 0 T →
      HasDerivAt (neumannModeCoeff κ μ c₀ g) (neumannModeDeriv κ μ c₀ g t) t := by
  have hint : IntervalIntegrable (fun s ↦ Real.exp ((μ / κ) * s) * g s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr (exp_mul_integrableOn (μ / κ) hg)
  filter_upwards [hint.ae_hasDerivAt_integral] with t ht ht_mem
  have hd_e1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(μ / κ) * r))
      (Real.exp (-(μ / κ) * t) * -(μ / κ)) t :=
    (((hasDerivAt_id' t).const_mul (-(μ / κ))).congr_deriv (mul_one _)).exp
  refine ((hd_e1.mul_const c₀).add
    ((hd_e1.const_mul κ⁻¹).mul (ht ht_mem 0 left_mem_uIcc))).congr_deriv ?_
  have hexp_cancel : Real.exp (-(μ / κ) * t) * Real.exp ((μ / κ) * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  dsimp only [neumannModeDeriv, neumannModeCoeff]
  have hrew : κ⁻¹ * (Real.exp (-(μ / κ) * t) * -(μ / κ)) *
        (∫ s in (0 : ℝ)..t, Real.exp ((μ / κ) * s) * g s) +
      κ⁻¹ * Real.exp (-(μ / κ) * t) * (Real.exp ((μ / κ) * t) * g t) =
      κ⁻¹ * (Real.exp (-(μ / κ) * t) * Real.exp ((μ / κ) * t)) * g t -
        κ⁻¹ * μ * (κ⁻¹ * Real.exp (-(μ / κ) * t) *
          ∫ s in (0 : ℝ)..t, Real.exp ((μ / κ) * s) * g s) := by
    field_simp [hκ.ne']; ring
  rw [hrew, hexp_cancel, mul_one]; field_simp [hκ.ne']; ring

private lemma neumannModeCoeff_ftc {T : ℝ} (hT : 0 ≤ T) {κ : ℝ} (hκ : 0 < κ)
    (μ c₀ : ℝ) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) {t : ℝ} (ht : t ∈ Icc 0 T) :
    neumannModeCoeff κ μ c₀ g t = c₀ + ∫ s in (0 : ℝ)..t, neumannModeDeriv κ μ c₀ g s := by
  have hac := (absolutelyContinuousOnInterval_neumannModeCoeff hT κ μ c₀ hg).mono
    (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hftc := hac.integral_deriv_eq_sub
  rw [neumannModeCoeff_zero] at hftc
  have hd_eq : ∫ s in (0 : ℝ)..t, deriv (neumannModeCoeff κ μ c₀ g) s =
      ∫ s in (0 : ℝ)..t, neumannModeDeriv κ μ c₀ g s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_hasDerivAt_neumannModeCoeff hT hκ μ c₀ hg] with s hs hs_mem
    rw [uIoc_of_le ht.1] at hs_mem
    exact (hs (by rw [uIcc_of_le hT]; exact ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩)).deriv
  linarith

private lemma memLp_neumannModeDeriv {T : ℝ} (hT : 0 ≤ T) (κ μ c₀ : ℝ)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    MemLp (neumannModeDeriv κ μ c₀ g) 2 (volume.restrict (Ioo 0 T)) := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  exact (hg.sub (((continuousOn_neumannModeCoeff hT κ μ c₀ (hg.integrable one_le_two))
    |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2)
    |>.const_mul μ)).const_mul κ⁻¹

/-- **Exact modewise energy identity** for the scalar variation-of-constants trajectory:
`κ ∫₀ᵗ (c'(s))² ds + (μ / 2) c(t)² = (μ / 2) c₀² + ∫₀ᵗ g(s) c'(s) ds`, together with the
uniform a priori bound `κ ∫₀ᵀ (c')² + μ c(t)² ≤ 2 (μ c₀² + κ⁻¹ ∫₀ᵀ g²)`. -/
private lemma neumannMode_energy_identity {T : ℝ} (hT : 0 ≤ T) {κ : ℝ} (hκ : 0 < κ)
    {μ : ℝ} (hμ : 0 ≤ μ) (c₀ : ℝ) {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    κ * (∫ s in (0 : ℝ)..t, neumannModeDeriv κ μ c₀ g s ^ 2) +
        (μ / 2) * neumannModeCoeff κ μ c₀ g t ^ 2 =
      (μ / 2) * c₀ ^ 2 + (∫ s in (0 : ℝ)..t, g s * neumannModeDeriv κ μ c₀ g s) ∧
    κ * (∫ s in (0 : ℝ)..T, neumannModeDeriv κ μ c₀ g s ^ 2) +
        μ * neumannModeCoeff κ μ c₀ g t ^ 2 ≤
      2 * (μ * c₀ ^ 2 + κ⁻¹ * ∫ s in Ioo 0 T, g s ^ 2) := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  set c := neumannModeCoeff κ μ c₀ g
  set c' := neumannModeDeriv κ μ c₀ g
  have hg_int : IntegrableOn g (Ioo 0 T) volume := hg.integrable one_le_two
  have hc'_mem : MemLp c' 2 (volume.restrict (Ioo 0 T)) := memLp_neumannModeDeriv hT κ μ c₀ hg
  have hident : ∀ r ∈ Icc 0 T, κ * (∫ s in (0 : ℝ)..r, c' s ^ 2) + (μ / 2) * c r ^ 2 =
      (μ / 2) * c₀ ^ 2 + ∫ s in (0 : ℝ)..r, g s * c' s := fun r hr ↦ by
    have hac := (absolutelyContinuousOnInterval_neumannModeCoeff hT κ μ c₀ hg_int).mono
      (by rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hr.2)
    have hftc_sq := (hac.fun_mul hac).integral_deriv_eq_sub
    rw [neumannModeCoeff_zero] at hftc_sq
    have hd_sq : ∫ s in (0 : ℝ)..r, deriv (fun i ↦ c i * c i) s =
        ∫ s in (0 : ℝ)..r, 2 * c s * c' s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_hasDerivAt_neumannModeCoeff hT hκ μ c₀ hg_int] with s hs hs_mem
      have hs_T : s ∈ uIcc 0 T := by
        rw [uIoc_of_le hr.1] at hs_mem; rw [uIcc_of_le hT]; exact ⟨hs_mem.1.le, hs_mem.2.trans hr.2⟩
      rw [((hs hs_T).fun_mul (hs hs_T)).deriv]; ring
    rw [hd_sq] at hftc_sq
    have hc_mem : MemLp c 2 (volume.restrict (Ioo 0 T)) :=
      (continuousOn_neumannModeCoeff hT κ μ c₀ hg_int).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    have hi1 : IntervalIntegrable (fun s ↦ κ * c' s ^ 2) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr
        ((hc'_mem.integrable_sq.const_mul κ).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl))
    have hi2 : IntervalIntegrable (fun s ↦ μ * c s * c' s) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr
        (((hc_mem.integrable_mul hc'_mem).const_mul μ |>.congr
          (.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl))
    have hode_int : (∫ s in (0 : ℝ)..r, κ * c' s ^ 2) + (∫ s in (0 : ℝ)..r, μ * c s * c' s) =
        ∫ s in (0 : ℝ)..r, g s * c' s := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ ?_)
      calc κ * c' s ^ 2 + μ * c s * c' s = (κ * c' s + μ * c s) * c' s := by ring
        _ = g s * c' s := by rw [neumannMode_ode_pointwise hκ μ c₀ g s]
    have hc2 : ∫ s in (0 : ℝ)..r, μ * c s * c' s = (μ / 2) * ∫ s in (0 : ℝ)..r, 2 * c s * c' s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr_ae (.of_forall fun _ _ ↦ by ring)
    rw [intervalIntegral.integral_const_mul κ _, hc2, hftc_sq] at hode_int
    linarith [sq (c r), sq c₀]
  refine ⟨hident t ht, ?_⟩
  have hyoung : ∀ r ∈ Icc 0 T, (κ / 2) * (∫ s in (0 : ℝ)..r, c' s ^ 2) + (μ / 2) * c r ^ 2 ≤
      (μ / 2) * c₀ ^ 2 + (1 / (2 * κ)) * ∫ s in Ioo 0 T, g s ^ 2 := fun r hr ↦ by
    have hi_gc' : IntervalIntegrable (fun s ↦ g s * c' s) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr
        ((hg.integrable_mul hc'_mem).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl))
    have hi_c : IntervalIntegrable (fun s ↦ (κ / 2) * c' s ^ 2) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr
        ((hc'_mem.integrable_sq.const_mul (κ / 2)).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl))
    have hi_g : IntervalIntegrable (fun s ↦ (1 / (2 * κ)) * g s ^ 2) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr
        ((hg.integrable_sq.const_mul (1 / (2 * κ))).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl))
    have hle_y : ∫ s in (0 : ℝ)..r, g s * c' s ≤
        (κ / 2) * (∫ s in (0 : ℝ)..r, c' s ^ 2) + (1 / (2 * κ)) * ∫ s in (0 : ℝ)..r, g s ^ 2 := by
      have h1 := intervalIntegral.integral_mono_on hr.1 hi_gc' (hi_c.add hi_g) fun s _ ↦ by
        have hdiff : (κ / 2) * c' s ^ 2 + (1 / (2 * κ)) * g s ^ 2 - g s * c' s =
            (1 / (2 * κ)) * (κ * c' s - g s) ^ 2 := by field_simp [hκ.ne']; ring
        linarith [show 0 ≤ (1 / (2 * κ)) * (κ * c' s - g s) ^ 2 by positivity]
      rwa [intervalIntegral.integral_add hi_c hi_g, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h1
    have hg_mono : ∫ s in (0 : ℝ)..r, g s ^ 2 ≤ ∫ s in Ioo 0 T, g s ^ 2 := by
      rw [intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set hg.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
        (Ioo_subset_Ioo_right hr.2).eventuallySubset
    nlinarith [hident r hr, mul_le_mul_of_nonneg_left hg_mono (show 0 ≤ 1 / (2 * κ) by positivity)]
  have hT_bd := hyoung T ⟨hT, le_rfl⟩
  have ht_bd := hyoung t ht
  rw [show 1 / (2 * κ) = (1 / 2) * κ⁻¹ by ring] at hT_bd ht_bd
  have hc'_nn : 0 ≤ ∫ s in (0 : ℝ)..t, c' s ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg (c' s)
  nlinarith [hc'_nn, show 0 ≤ (μ / 2) * c T ^ 2 by positivity]

/-- Elementary Cauchy–Schwarz on `(0, t) ⊆ (0, T)`: `(∫_{Ioo 0 t} |f|)² ≤ T ∫_{Ioo 0 T} f²`. -/
private lemma setIntegral_abs_sq_le_mul_setIntegral_sq {T t : ℝ} (hT : 0 ≤ T)
    (ht : t ∈ Icc 0 T) {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    (∫ s in Ioo 0 t, |f s|) ^ 2 ≤ T * ∫ s in Ioo 0 T, f s ^ 2 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [Ioo_self, Measure.restrict_empty, integral_zero_measure, zero_pow two_ne_zero]
    exact mul_nonneg hT (integral_nonneg fun _ ↦ sq_nonneg _)
  · have := isFiniteMeasure_restrict_Ioo_local 0 t
    have hf_t := hf.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo 0 t)) := memLp_const 1
    set u₁ := h1_mem.toLp (fun _ : ℝ ↦ (1 : ℝ)); set uf := hf_t.abs.toLp |f|
    have hcs := real_inner_le_norm u₁ uf
    have hinner : ⟪u₁, uf⟫_ℝ = ∫ s in Ioo 0 t, |f s| := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [h1_mem.coeFn_toLp, hf_t.abs.coeFn_toLp] with s hs1 hsf
      change ⟪u₁ s, uf s⟫_ℝ = |f s|
      rw [hs1, hsf, Pi.abs_apply, RCLike.inner_apply, conj_trivial, mul_one]
    rw [hinner] at hcs
    have hnorm1 : ‖u₁‖ ^ 2 = t := by
      rw [← Lp.integral_norm_sq_eq_norm_sq u₁, integral_congr_ae
        (h1_mem.coeFn_toLp.mono fun s hs ↦ by rw [hs, norm_one, one_pow]),
        setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal ht.1, smul_eq_mul, mul_one]
    have hnormf : ‖uf‖ ^ 2 ≤ ∫ s in Ioo 0 T, f s ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq uf, integral_congr_ae
        (hf_t.abs.coeFn_toLp.mono fun s hs ↦ by
          rw [hs, Pi.abs_apply, Real.norm_eq_abs, abs_abs, sq_abs])]
      exact setIntegral_mono_set hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
        (Ioo_subset_Ioo_right ht.2).eventuallySubset
    calc (∫ s in Ioo 0 t, |f s|) ^ 2
        ≤ (‖u₁‖ * ‖uf‖) ^ 2 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hcs 2
      _ = t * ‖uf‖ ^ 2 := by rw [mul_pow, hnorm1]
      _ ≤ T * ∫ s in Ioo 0 T, f s ^ 2 := mul_le_mul ht.2 hnormf (sq_nonneg _) hT

end ScalarModeODE

/-! ### Spectral synthesis and existence in $H^1(0, T; H) \cap C^0([0, T]; V)$ -/

section SpectralExistence

/-- Parseval identity for `L²(0, T; H)` along a countable `HilbertBasis` of `H`:
`∑' i, ∫_{(0, T)} ⟪h(s), b_i⟫² ds = ∫_{(0, T)} ‖h(s)‖² ds`. -/
private lemma hasSum_setIntegral_inner_sq_of_hilbertBasis {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {T : ℝ} {h : ℝ → H}
    (hh : MemLp h 2 (volume.restrict (Ioo 0 T))) :
    HasSum (fun i ↦ ∫ s in Ioo 0 T, ⟪h s, b i⟫_ℝ ^ 2) (∫ s in Ioo 0 T, ‖h s‖ ^ 2) := by
  let ν := volume.restrict (Ioo 0 T)
  have hh_sq : Integrable (fun s ↦ ‖h s‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have hpt : ∀ s, HasSum (fun i ↦ ⟪h s, b i⟫_ℝ ^ 2) (‖h s‖ ^ 2) := fun s ↦ by
    rw [← real_inner_self_eq_norm_sq]
    exact (b.hasSum_inner_mul_inner (h s) (h s)).congr_fun fun i ↦ by
      rw [real_inner_comm (b i) (h s), sq]
  have hmeas : ∀ i, AEStronglyMeasurable (fun s ↦ ⟪h s, b i⟫_ℝ ^ 2) ν := fun i ↦
    (hh.aestronglyMeasurable.inner aestronglyMeasurable_const).pow 2
  have hl : ∫⁻ s, ∑' i, ENNReal.ofReal (⟪h s, b i⟫_ℝ ^ 2) ∂ν =
      ∑' i, ∫⁻ s, ENNReal.ofReal (⟪h s, b i⟫_ℝ ^ 2) ∂ν :=
    lintegral_tsum fun i ↦ (hmeas i).aemeasurable.ennreal_ofReal
  have hl_lhs : ∫⁻ s, ∑' i, ENNReal.ofReal (⟪h s, b i⟫_ℝ ^ 2) ∂ν =
      ENNReal.ofReal (∫ s, ‖h s‖ ^ 2 ∂ν) :=
    (lintegral_congr fun s ↦ by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hpt s).summable,
        (hpt s).tsum_eq]).trans
      (ofReal_integral_eq_lintegral_ofReal hh_sq (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hi_int : ∀ i, Integrable (fun s ↦ ⟪h s, b i⟫_ℝ ^ 2) ν := fun i ↦ by
    refine hh_sq.mono' (hmeas i) (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := real_inner_le_norm (h s) (b i); have h2 := real_inner_le_norm (-(h s)) (b i)
    rw [b.orthonormal.1 i, mul_one] at h1 h2; rw [inner_neg_left, norm_neg] at h2
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, h1⟩) 2
  have hl_rhs : ∀ i, ∫⁻ s, ENNReal.ofReal (⟪h s, b i⟫_ℝ ^ 2) ∂ν =
      ENNReal.ofReal (∫ s, ⟪h s, b i⟫_ℝ ^ 2 ∂ν) := fun i ↦
    (ofReal_integral_eq_lintegral_ofReal (hi_int i) (.of_forall fun _ ↦ sq_nonneg _)).symm
  simp_rw [hl_rhs] at hl; rw [hl_lhs] at hl
  have hsummable : Summable (fun i ↦ ∫ s, ⟪h s, b i⟫_ℝ ^ 2 ∂ν) :=
    (ENNReal.summable_toReal (hl ▸ ENNReal.ofReal_ne_top)).congr fun _ ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
  have h1 := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsummable
  rw [← hl] at h1
  rw [← (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp h1]
  exact hsummable.hasSum

/-- Modewise uniform `W^{1,2}` bound for `neumannModeCoeff`:
`(1 + μ) c(t)² ≤ 2 (1 + μ) c₀² + 2 (T κ⁻² + κ⁻¹) ∫_{(0, T)} g²`. -/
private lemma neumannMode_w1p_bound {T κ μ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hμ : 0 ≤ μ)
    (c₀ : ℝ) {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (1 + μ) * neumannModeCoeff κ μ c₀ g t ^ 2 ≤
      2 * (1 + μ) * c₀ ^ 2 + 2 * (T * (κ⁻¹) ^ 2 + κ⁻¹) * ∫ s in Ioo 0 T, g s ^ 2 := by
  have hen := (neumannMode_energy_identity hT.le hκ hμ c₀ hg ht).2
  have hc_var_sq : neumannModeCoeff κ μ c₀ g t ^ 2 ≤
      2 * c₀ ^ 2 + 2 * T * (κ⁻¹) ^ 2 * ∫ s in Ioo 0 T, g s ^ 2 := by
    dsimp only [neumannModeCoeff]
    have habs1 : |Real.exp (-(μ / κ) * t) * c₀| ≤ |c₀| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) <| Real.exp_le_one_iff.mpr <| by
        have := mul_nonneg (div_nonneg hμ hκ.le) ht.1; linarith
    have hg_int : IntegrableOn g (Ioo 0 T) volume := hg.integrable one_le_two
    have hexp_g_int := (exp_mul_integrableOn (μ / κ) hg_int).mono_set (Ioo_subset_Ioo_right ht.2)
    have habs2 : |κ⁻¹ * Real.exp (-(μ / κ) * t) *
          ∫ s in (0 : ℝ)..t, Real.exp ((μ / κ) * s) * g s| ≤ κ⁻¹ * ∫ s in Ioo 0 t, |g s| := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
        abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hκ), abs_of_pos (Real.exp_pos _), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hκ.le)
      calc Real.exp (-(μ / κ) * t) * |∫ s in Ioo 0 t, Real.exp ((μ / κ) * s) * g s|
          ≤ Real.exp (-(μ / κ) * t) * ∫ s in Ioo 0 t, |Real.exp ((μ / κ) * s) * g s| :=
            mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.exp_pos _).le
        _ = ∫ s in Ioo 0 t, Real.exp (-(μ / κ) * t) * |Real.exp ((μ / κ) * s) * g s| :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ s in Ioo 0 t, |g s| :=
            setIntegral_mono_on (hexp_g_int.abs.const_mul _)
              ((hg_int.mono_set (Ioo_subset_Ioo_right ht.2)).abs) measurableSet_Ioo fun s hs ↦ by
                rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
                exact mul_le_of_le_one_left (abs_nonneg _) <| Real.exp_le_one_iff.mpr <| by
                  have := mul_nonneg (div_nonneg hμ hκ.le) (sub_nonneg.mpr hs.2.le); linarith
    have hcs_g := setIntegral_abs_sq_le_mul_setIntegral_sq hT.le ht hg
    have hsq_le := pow_le_pow_left₀ (abs_nonneg _)
      ((abs_add_le _ _).trans (add_le_add habs1 habs2)) 2
    rw [sq_abs] at hsq_le
    nlinarith [sq_abs c₀, sq_nonneg (|c₀| - κ⁻¹ * ∫ s in Ioo 0 t, |g s|),
      mul_le_mul_of_nonneg_left hcs_g (show 0 ≤ 2 * (κ⁻¹) ^ 2 by positivity)]
  have hc'_nn : 0 ≤ ∫ s in (0 : ℝ)..T, neumannModeDeriv κ μ c₀ g s ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun s _ ↦ sq_nonneg (neumannModeDeriv κ μ c₀ g s)
  linarith [mul_nonneg hκ.le hc'_nn]

/-- Continuity on `[0, T]` of a Hilbert-space curve whose `HilbertBasis` coordinates are continuous
on `[0, T]` and uniformly square-dominated by a summable sequence `M`. -/
private lemma continuousOn_of_hilbertBasis_dominated {ι V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (fV : HilbertBasis ι ℝ V) {T : ℝ} {u : ℝ → V}
    {q : ι → ℝ → ℝ} {M : ι → ℝ} (hM_sum : Summable M)
    (hq_cont : ∀ i, ContinuousOn (q i) (Icc 0 T))
    (hq_bd : ∀ i, ∀ t ∈ Icc 0 T, q i t ^ 2 ≤ M i)
    (hu_repr : ∀ t ∈ Icc 0 T, ∀ i, fV.repr (u t) i = q i t) :
    ContinuousOn u (Icc 0 T) := by
  classical
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  have htail : ∀ᶠ S : Finset ι in atTop, dist (∑ i ∈ S, M i) (∑' i, M i) < ε ^ 2 / 8 :=
    Metric.tendsto_nhds.mp hM_sum.hasSum (ε ^ 2 / 8) (by positivity)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp htail
  have hfin_cont : ContinuousOn (fun t ↦ ∑ i ∈ S, (q i t - q i t₀) ^ 2) (Icc 0 T) :=
    continuousOn_finsetSum S fun i _ ↦ ((hq_cont i).sub continuousOn_const).pow 2
  obtain ⟨δ, hδ, hfin_lt⟩ := Metric.continuousOn_iff.mp hfin_cont t₀ ht₀ (ε ^ 2 / 2) (by positivity)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have hnorm_sq : ‖u t - u t₀‖ ^ 2 = ∑' i, (q i t - q i t₀) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    refine ((fV.hasSum_inner_mul_inner (u t - u t₀) (u t - u t₀)).congr_fun fun i ↦ ?_).tsum_eq.symm
    rw [real_inner_comm (fV i) _, ← fV.repr_apply_apply, map_sub, FunLike.coe_sub, Pi.sub_apply,
      hu_repr t ht i, hu_repr t₀ ht₀ i, sq]
  have hterm_le : ∀ i, (q i t - q i t₀) ^ 2 ≤ 4 * M i := fun i ↦ by
    nlinarith [hq_bd i t ht, hq_bd i t₀ ht₀, sq_nonneg (q i t + q i t₀)]
  have hsum_diff : Summable (fun i ↦ (q i t - q i t₀) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le (hM_sum.mul_left 4)
  let Sc : Set ι := (S : Set ι)ᶜ
  have hsplit : ∑' i, (q i t - q i t₀) ^ 2 =
      (∑ i ∈ S, (q i t - q i t₀) ^ 2) + ∑' i : Sc, (q i t - q i t₀) ^ 2 :=
    (hsum_diff.sum_add_tsum_compl (s := S)).symm
  have htail_M : ∑' i : Sc, M i < ε ^ 2 / 8 := by
    have h1 : ∑' i : Sc, M i = ∑' i, M i - ∑ i ∈ S, M i :=
      eq_sub_iff_add_eq'.mpr (hM_sum.sum_add_tsum_compl (s := S))
    have h2 := hS S le_rfl
    rw [Real.dist_eq, abs_of_nonpos] at h2
    · linarith
    · linarith [hM_sum.sum_le_tsum S (fun i _ ↦ (sq_nonneg (q i t₀)).trans (hq_bd i t₀ ht₀))]
  have htail_le : ∑' i : Sc, (q i t - q i t₀) ^ 2 ≤ 4 * ∑' i : Sc, M i := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun i ↦ hterm_le i) (hsum_diff.subtype (· ∈ Sc))
      ((hM_sum.mul_left 4).subtype (· ∈ Sc))
  have hfin_val : ∑ i ∈ S, (q i t - q i t₀) ^ 2 < ε ^ 2 / 2 := by
    have hf := hfin_lt t ht hdist
    simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, Real.dist_eq, sub_zero] at hf
    exact (le_abs_self _).trans_lt hf
  rw [dist_eq_norm]; nlinarith [norm_nonneg (u t - u t₀), show ‖u t - u t₀‖ ^ 2 < ε ^ 2 by linarith]

/-- Construction of an `L²(0, T; H)` derivative curve `u'` from measurable scalar mode derivatives
`c' i ∈ L²(0, T)` satisfying `∑' i, ∫_{(0, T)} (c' i)² < ∞`. -/
private lemma exists_memLp_of_hilbertBasis_sq_summable {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {T : ℝ} {c' : ι → ℝ → ℝ}
    (hc'_mem : ∀ i, MemLp (c' i) 2 (volume.restrict (Ioo 0 T)))
    (hsum_int : Summable (fun i ↦ ∫ s in Ioo 0 T, c' i s ^ 2)) :
    ∃ u' : ℝ → H, MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ i, ⟪u' s, b i⟫_ℝ = c' i s) ∧
      (∀ t ∈ Icc 0 T, HasSum (fun i ↦ ∫ s in (0 : ℝ)..t, c' i s ^ 2)
        (∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2)) := by
  classical
  have : SeparableSpace H := separableSpace_of_hilbertBasis b
  let ν := volume.restrict (Ioo 0 T)
  have hmeas_sq : ∀ i, AEMeasurable (fun s ↦ ENNReal.ofReal (c' i s ^ 2)) ν := fun i ↦
    ((hc'_mem i).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal
  have hl_tsum : ∫⁻ s, ∑' i, ENNReal.ofReal (c' i s ^ 2) ∂ν =
      ENNReal.ofReal (∑' i, ∫ s, c' i s ^ 2 ∂ν) := by
    rw [lintegral_tsum hmeas_sq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_int]
    exact tsum_congr fun i ↦ (ofReal_integral_eq_lintegral_ofReal (hc'_mem i).integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hae_fin : ∀ᵐ s ∂ν, ∑' i, ENNReal.ofReal (c' i s ^ 2) < ∞ :=
    ae_lt_top' (AEMeasurable.tsum hmeas_sq) (hl_tsum.symm ▸ ENNReal.ofReal_ne_top)
  let S_good : Set ℝ := {s | ∑' i, ENNReal.ofReal (c' i s ^ 2) < ∞}
  have hgood_sum : ∀ s ∈ S_good, Memℓp (fun i ↦ c' i s) 2 := fun s hs ↦ by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact (ENNReal.summable_toReal hs.ne).congr fun i ↦ by
      rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofNat, Real.norm_eq_abs,
        Real.rpow_two, sq_abs]
  let u' : ℝ → H := fun s ↦
    if hs : s ∈ S_good then b.repr.symm ⟨fun i ↦ c' i s, hgood_sum s hs⟩ else 0
  have hu'_coord : ∀ᵐ s ∂ν, ∀ i, ⟪u' s, b i⟫_ℝ = c' i s := by
    filter_upwards [hae_fin] with s hs i
    have hu's : u' s = b.repr.symm ⟨fun j ↦ c' j s, hgood_sum s hs⟩ := dite_eq_left hs
    rw [hu's, real_inner_comm, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply,
      lp.coe_mk]
  have hu'_norm_sq : (fun s ↦ ‖u' s‖ ^ 2) =ᵐ[ν] fun s ↦ ∑' i, c' i s ^ 2 := by
    filter_upwards [hu'_coord] with s hs; rw [← real_inner_self_eq_norm_sq]
    refine ((b.hasSum_inner_mul_inner (u' s) (u' s)).congr_fun fun i ↦ ?_).tsum_eq.symm
    rw [real_inner_comm (u' s) (b i), hs i, sq]
  have hu'_aemeas : AEStronglyMeasurable u' ν := by
    rw [TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)]; intro v
    have hv_sum : ∀ᵐ s ∂ν, HasSum (fun i ↦ ⟪v, b i⟫_ℝ * c' i s) ⟪v, u' s⟫_ℝ := by
      filter_upwards [hu'_coord] with s hs
      exact (b.hasSum_inner_mul_inner v (u' s)).congr_fun fun i ↦ by
        rw [real_inner_comm (u' s) (b i), hs i]
    exact aestronglyMeasurable_of_tendsto_ae _ (fun S ↦ Finset.aestronglyMeasurable_fun_sum S
      fun i _ ↦ (hc'_mem i).aestronglyMeasurable.const_mul _) (hv_sum.mono fun _ hs ↦ hs)
  have hu'_int_sq : Integrable (fun s ↦ ‖u' s‖ ^ 2) ν := by
    refine ⟨hu'_aemeas.norm.pow 2, (hasFiniteIntegral_congr hu'_norm_sq).mpr ?_⟩
    refine (lintegral_congr_ae ?_).trans_lt (hl_tsum.trans_lt ENNReal.ofReal_lt_top)
    filter_upwards [hae_fin] with s hs
    rw [Real.eNorm_eq_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        ((ENNReal.summable_toReal hs.ne).congr fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _))]
  have hu'_mem : MemLp u' 2 ν := (memLp_two_iff_integrable_sq_norm hu'_aemeas).mpr hu'_int_sq
  refine ⟨u', hu'_mem, hu'_coord, fun t ht ↦ ?_⟩
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  refine (hasSum_setIntegral_inner_sq_of_hilbertBasis b
    (hu'_mem.mono_measure (Measure.restrict_mono hsub le_rfl))).congr_fun fun i ↦ ?_
  rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae <| (ae_restrict_of_ae_restrict_of_subset hsub hu'_coord).mono fun s hs ↦
    by dsimp only; rw [hs i]

/-- Polarized Parseval identity on `(0, t)` for `h, u' ∈ L²(0, T; H)`:
`∑' i, ∫₀ᵗ ⟪h(s), b_i⟫ c'_i(s) ds = ∫₀ᵗ ⟪h(s), u'(s)⟫ ds`. -/
private lemma hasSum_intervalIntegral_inner_of_hilbertBasis {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {T t : ℝ} (ht : t ∈ Icc 0 T) {h u' : ℝ → H} {c' : ι → ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioo 0 T))) (hu' : MemLp u' 2 (volume.restrict (Ioo 0 T)))
    (hu'_coord : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ i, ⟪u' s, b i⟫_ℝ = c' i s) :
    HasSum (fun i ↦ ∫ s in (0 : ℝ)..t, ⟪h s, b i⟫_ℝ * c' i s)
      (∫ s in (0 : ℝ)..t, ⟪h s, u' s⟫_ℝ) := by
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hh_p : MemLp (fun s ↦ h s + u' s) 2 (volume.restrict (Ioo 0 t)) :=
    (hh.add hu').mono_measure (Measure.restrict_mono hsub le_rfl)
  have hh_m : MemLp (fun s ↦ h s - u' s) 2 (volume.restrict (Ioo 0 t)) :=
    (hh.sub hu').mono_measure (Measure.restrict_mono hsub le_rfl)
  have hpolar := ((hasSum_setIntegral_inner_sq_of_hilbertBasis b hh_p).sub
    (hasSum_setIntegral_inner_sq_of_hilbertBasis b hh_m)).mul_left (1 / 4 : ℝ)
  rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  have hrhs : (1 / 4 : ℝ) * ((∫ s in Ioo 0 t, ‖h s + u' s‖ ^ 2) -
      ∫ s in Ioo 0 t, ‖h s - u' s‖ ^ 2) = ∫ s in Ioo 0 t, ⟪h s, u' s⟫_ℝ := by
    rw [← integral_sub ((memLp_two_iff_integrable_sq_norm hh_p.aestronglyMeasurable).mp hh_p)
      ((memLp_two_iff_integrable_sq_norm hh_m.aestronglyMeasurable).mp hh_m), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun s ↦ by
      dsimp only; rw [norm_add_sq_real, norm_sub_sq_real]; ring)
  rw [hrhs] at hpolar
  refine hpolar.congr_fun fun i ↦ ?_
  rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  have hp_int : Integrable (fun s ↦ ⟪h s + u' s, b i⟫_ℝ ^ 2) (volume.restrict (Ioo 0 t)) :=
    (((innerSL ℝ (b i)).comp_memLp' hh_p).integrable_sq).congr (.of_forall fun s ↦ by
      change ⟪b i, h s + u' s⟫_ℝ ^ 2 = ⟪h s + u' s, b i⟫_ℝ ^ 2; rw [real_inner_comm])
  have hm_int : Integrable (fun s ↦ ⟪h s - u' s, b i⟫_ℝ ^ 2) (volume.restrict (Ioo 0 t)) :=
    (((innerSL ℝ (b i)).comp_memLp' hh_m).integrable_sq).congr (.of_forall fun s ↦ by
      change ⟪b i, h s - u' s⟫_ℝ ^ 2 = ⟪h s - u' s, b i⟫_ℝ ^ 2; rw [real_inner_comm])
  rw [← integral_sub hp_int hm_int, ← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hu'_coord] with s hs
  rw [inner_add_left, inner_sub_left, hs i]; ring

/-- Synthesis of a continuous `V`-valued curve from uniformly square-dominated continuous
`HilbertBasis` coordinates on `[0, T]`. -/
private lemma exists_continuousOn_of_hilbertBasis_modes {ι V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (fV : HilbertBasis ι ℝ V) {T : ℝ} (hT : 0 ≤ T) (u₀ : V) {q : ι → ℝ → ℝ} {M : ι → ℝ}
    (hM_sum : Summable M) (hq_cont : ∀ i, ContinuousOn (q i) (Icc 0 T))
    (hq_bd : ∀ i, ∀ t ∈ Icc 0 T, q i t ^ 2 ≤ M i) (hq0 : ∀ i, q i 0 = fV.repr u₀ i) :
    ∃ u : ℝ → V,
      ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧ ∀ t ∈ Icc 0 T, ∀ i, fV.repr (u t) i = q i t := by
  classical
  have hmem : ∀ t ∈ Icc 0 T, Memℓp (fun i ↦ q i t) 2 := fun t ht ↦ by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hM_sum
    · rw [ENNReal.toReal_ofNat, Real.rpow_two]; exact sq_nonneg _
    · rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]; exact hq_bd i t ht
  let u : ℝ → V := fun t ↦
    if ht : t ∈ Icc 0 T then fV.repr.symm ⟨fun i ↦ q i t, hmem t ht⟩ else u₀
  have hu_repr : ∀ t ∈ Icc 0 T, ∀ i, fV.repr (u t) i = q i t := fun t ht i ↦ by
    have hut : u t = fV.repr.symm ⟨fun j ↦ q j t, hmem t ht⟩ := dite_eq_left ht
    rw [hut, LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
  refine ⟨u, continuousOn_of_hilbertBasis_dominated fV hM_sum hq_cont hq_bd hu_repr, ?_, hu_repr⟩
  exact fV.repr.injective (lp.ext (funext fun i ↦ (hu_repr 0 ⟨le_rfl, hT⟩ i).trans (hq0 i)))

/-- Summability of `L²(0, T)` norms of the scalar mode derivatives `neumannModeDeriv`. -/
private lemma summable_setIntegral_neumannModeDeriv_sq {ι : Type*} {T κ : ℝ} (hT : 0 < T)
    (hκ : 0 < κ) {μ c₀ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {g : ι → ℝ → ℝ}
    (hg_mem : ∀ i, MemLp (g i) 2 (volume.restrict (Ioo 0 T)))
    (hμc₀_sum : Summable (fun i ↦ μ i * c₀ i ^ 2))
    (hg_sum : Summable (fun i ↦ ∫ s in Ioo 0 T, g i s ^ 2)) :
    Summable (fun i ↦ ∫ s in Ioo 0 T, neumannModeDeriv κ (μ i) (c₀ i) (g i) s ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    ((hμc₀_sum.add (hg_sum.mul_left κ⁻¹)).mul_left (2 * κ⁻¹))
  have hen := (neumannMode_energy_identity hT.le hκ (hμ i) (c₀ i) (hg_mem i) ⟨hT.le, le_rfl⟩).2
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hen
  have h1 : κ * (∫ s in Ioo 0 T, neumannModeDeriv κ (μ i) (c₀ i) (g i) s ^ 2) ≤
      2 * (μ i * c₀ i ^ 2 + κ⁻¹ * ∫ s in Ioo 0 T, g i s ^ 2) :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (hμ i) (sq_nonneg _))) hen
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hκ.le)
  rw [inv_mul_cancel_left₀ hκ.ne'] at h2
  calc ∫ s in Ioo 0 T, neumannModeDeriv κ (μ i) (c₀ i) (g i) s ^ 2
      ≤ κ⁻¹ * (2 * (μ i * c₀ i ^ 2 + κ⁻¹ * ∫ s in Ioo 0 T, g i s ^ 2)) := h2
    _ = 2 * κ⁻¹ * (μ i * c₀ i ^ 2 + κ⁻¹ * ∫ s in Ioo 0 T, g i s ^ 2) := by ring

/-- Abstract mode-curve constructor in a Hilbert space `V` given a `HilbertBasis` `fV`. -/
private lemma exists_u_of_hilbertBasis {ι H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ H) (fV : HilbertBasis ι ℝ V) (val : V → H) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i)
    (hrepr : ∀ (w : V) (i : ι), fV.repr w i = Real.sqrt (1 + μ i) * ⟪val w, b i⟫_ℝ)
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (u₀ : V)
    (hμc₀_sum : Summable (fun i ↦ μ i * ⟪val u₀, b i⟫_ℝ ^ 2))
    {h : ℝ → H}
    (hg_mem : ∀ i, MemLp (fun s ↦ ⟪h s, b i⟫_ℝ) 2 (volume.restrict (Ioo 0 T)))
    (hg_sum : Summable (fun i ↦ ∫ s in Ioo 0 T, ⟪h s, b i⟫_ℝ ^ 2)) :
    ∃ u : ℝ → V,
      ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧
      ∀ t ∈ Icc 0 T, ∀ i,
        ⟪val (u t), b i⟫_ℝ =
          neumannModeCoeff κ (μ i) ⟪val u₀, b i⟫_ℝ (fun s ↦ ⟪h s, b i⟫_ℝ) t := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  have hc₀_sum : Summable (fun i ↦ ⟪val u₀, b i⟫_ℝ ^ 2) :=
    ((b.hasSum_inner_mul_inner (val u₀) (val u₀)).congr_fun fun i ↦ by
      rw [real_inner_comm (val u₀) (b i), sq]).summable
  have hM_V_sum : Summable (fun i ↦ 2 * ⟪val u₀, b i⟫_ℝ ^ 2 +
      2 * (μ i * ⟪val u₀, b i⟫_ℝ ^ 2) +
      2 * (T * (κ⁻¹) ^ 2 + κ⁻¹) * ∫ s in Ioo 0 T, ⟪h s, b i⟫_ℝ ^ 2) :=
    ((hc₀_sum.mul_left 2).add (hμc₀_sum.mul_left 2)).add
      (hg_sum.mul_left (2 * (T * (κ⁻¹) ^ 2 + κ⁻¹)))
  have hq_cont : ∀ i, ContinuousOn (fun t ↦ Real.sqrt (1 + μ i) *
      neumannModeCoeff κ (μ i) ⟪val u₀, b i⟫_ℝ (fun s ↦ ⟪h s, b i⟫_ℝ) t) (Icc 0 T) :=
    fun i ↦ continuousOn_const.mul
      (continuousOn_neumannModeCoeff hT.le κ (μ i) ⟪val u₀, b i⟫_ℝ
        ((hg_mem i).integrable one_le_two))
  have hq_bd : ∀ i, ∀ t ∈ Icc 0 T,
      (Real.sqrt (1 + μ i) *
        neumannModeCoeff κ (μ i) ⟪val u₀, b i⟫_ℝ (fun s ↦ ⟪h s, b i⟫_ℝ) t) ^ 2 ≤
      2 * ⟪val u₀, b i⟫_ℝ ^ 2 + 2 * (μ i * ⟪val u₀, b i⟫_ℝ ^ 2) +
        2 * (T * (κ⁻¹) ^ 2 + κ⁻¹) * ∫ s in Ioo 0 T, ⟪h s, b i⟫_ℝ ^ 2 := fun i t ht ↦ by
    rw [mul_pow, Real.sq_sqrt (by linarith [hμ i])]
    have hbd := neumannMode_w1p_bound hT hκ (hμ i) ⟪val u₀, b i⟫_ℝ (hg_mem i) ht
    linarith
  have hq0 : ∀ i, Real.sqrt (1 + μ i) *
      neumannModeCoeff κ (μ i) ⟪val u₀, b i⟫_ℝ (fun s ↦ ⟪h s, b i⟫_ℝ) 0 = fV.repr u₀ i :=
    fun i ↦ by rw [hrepr u₀ i, neumannModeCoeff_zero]
  obtain ⟨u, hu_cont, hu0, hu_repr⟩ :=
    exists_continuousOn_of_hilbertBasis_modes fV hT.le u₀ hM_V_sum hq_cont hq_bd hq0
  refine ⟨u, hu_cont, hu0, fun t ht i ↦ ?_⟩
  have h1 := hu_repr t ht i
  rw [hrepr (u t) i] at h1
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (by linarith [hμ i])).ne' h1

/-- Spectral synthesis of the strong-in-time parabolic trajectory from any countable Neumann
eigenbasis `(b, e, μ)`. -/
private lemma exists_linearNeumannParabolic_of_eigenbasis {E ι : Type*} [Countable ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ)
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (u₀ : W1p volume Ω 2)
    {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hh : MemLp h 2 (volume.restrict (Ioo 0 T))) :
    ∃ (u : ℝ → W1p volume Ω 2)
      (u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))),
      IsLinearNeumannParabolicSolution Ω T κ u₀ h u u' ∧
      ∀ t ∈ Icc 0 T,
        κ * (∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2) + (1 / 2) * ‖W1p.gradient (u t)‖ ^ 2 =
          (1 / 2) * ‖W1p.gradient u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪h s, u' s⟫_ℝ := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  have hg_mem : ∀ i, MemLp (fun s ↦ ⟪h s, b i⟫_ℝ) 2 (volume.restrict (Ioo 0 T)) := fun i ↦
    ((innerSL ℝ (b i)).comp_memLp' hh).ae_eq (.of_forall fun s ↦ real_inner_comm (h s) (b i))
  have hparseval_sq := hasSum_mul_inner_sq_norm_gradient_sq Ω b e μ hμ he_val he_eig
  have hparseval_bilin := hasSum_mul_inner_mul_inner_gradient Ω b e μ hμ he_val he_eig
  have hg_sum := (hasSum_setIntegral_inner_sq_of_hilbertBasis b hh).summable
  obtain ⟨u, hu_cont, hu0, hu_coord⟩ := exists_u_of_hilbertBasis b
    (hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig) W1p.value μ hμ
    (hilbertBasisW1pOfNeumannEigenbasis_repr_apply Ω b e μ hμ he_val he_eig)
    hT hκ u₀ (hparseval_sq u₀).summable hg_mem hg_sum
  have hc'_sum_int := summable_setIntegral_neumannModeDeriv_sq hT hκ hμ hg_mem
    (hparseval_sq u₀).summable hg_sum
  obtain ⟨u', hu'_mem, hu'_coord, hu'_parseval⟩ :=
    exists_memLp_of_hilbertBasis_sq_summable b (fun i ↦ memLp_neumannModeDeriv hT.le κ (μ i)
      ⟪W1p.value u₀, b i⟫_ℝ (hg_mem i)) hc'_sum_int
  have hu_ftc : ∀ t ∈ Icc 0 T, W1p.value (u t) = W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s := by
    intro t ht
    have hint_u' : IntervalIntegrable u' volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        ((hu'_mem.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
    apply b.repr.injective
    refine lp.ext (funext fun i ↦ ?_)
    rw [map_add, FunLike.coe_add, Pi.add_apply, b.repr_apply_apply, b.repr_apply_apply,
      b.repr_apply_apply, real_inner_comm (W1p.value (u t)) (b i), hu_coord t ht i,
      real_inner_comm (W1p.value u₀) (b i),
      neumannModeCoeff_ftc hT.le hκ (μ i) _ ((hg_mem i).integrable one_le_two) ht]
    congr 1
    have hcomm := (innerSL ℝ (b i)).intervalIntegral_comp_comm hint_u'
    change (∫ s in (0 : ℝ)..t, _) = (innerSL ℝ (b i)) (∫ s in (0 : ℝ)..t, u' s)
    rw [← hcomm, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae <| (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right ht.2) hu'_coord).mono fun s hs ↦ by
        change _ = ⟪b i, u' s⟫_ℝ; rw [real_inner_comm (u' s) (b i), hs i]
  have hpde : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : W1p volume Ω 2,
      κ * ⟪u' t, W1p.value v⟫_ℝ + ⟪W1p.gradient (u t), W1p.gradient v⟫_ℝ =
        ⟪h t, W1p.value v⟫_ℝ := by
    filter_upwards [hu'_coord, ae_restrict_mem measurableSet_Ioo] with t ht_u' ht_mem v
    have hs1 := ((b.hasSum_inner_mul_inner (u' t) (W1p.value v)).mul_left κ).congr_fun fun i ↦ by
      rw [ht_u' i, real_inner_comm (W1p.value v) (b i)]
    have hs2 := (hparseval_bilin (u t) v).congr_fun fun i ↦ by
      rw [hu_coord t (Ioo_subset_Icc_self ht_mem) i]
    have hs3 := (b.hasSum_inner_mul_inner (h t) (W1p.value v)).congr_fun fun i ↦ by
      rw [real_inner_comm (W1p.value v) (b i)]
    refine (hs1.add hs2).unique (hs3.congr_fun fun i ↦ ?_)
    have hode := neumannMode_ode_pointwise hκ (μ i) ⟪W1p.value u₀, b i⟫_ℝ (fun s ↦ ⟪h s, b i⟫_ℝ) t
    calc κ * (neumannModeDeriv κ (μ i) ⟪W1p.value u₀, b i⟫_ℝ (fun s ↦ ⟪h s, b i⟫_ℝ) t *
            ⟪W1p.value v, b i⟫_ℝ) +
          μ i * neumannModeCoeff κ (μ i) ⟪W1p.value u₀, b i⟫_ℝ (fun s ↦ ⟪h s, b i⟫_ℝ) t *
            ⟪W1p.value v, b i⟫_ℝ
        = (κ * neumannModeDeriv κ (μ i) ⟪W1p.value u₀, b i⟫_ℝ (fun s ↦ ⟪h s, b i⟫_ℝ) t +
            μ i * neumannModeCoeff κ (μ i) ⟪W1p.value u₀, b i⟫_ℝ (fun s ↦ ⟪h s, b i⟫_ℝ) t) *
            ⟪W1p.value v, b i⟫_ℝ := by ring
      _ = ⟪h t, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ := by rw [hode]
  refine ⟨u, u', ⟨hu_cont, hu0, hu'_mem, hu_ftc, hpde⟩, fun t ht ↦ ?_⟩
  have hs_u' := (hu'_parseval t ht).mul_left κ
  have hs_grad_t := ((hparseval_sq (u t)).mul_left (1 / 2)).congr_fun fun i ↦ by
    rw [hu_coord t ht i]
  have hs_grad_0 := (hparseval_sq u₀).mul_left (1 / 2)
  have hs_forcing := hasSum_intervalIntegral_inner_of_hilbertBasis b ht hh hu'_mem hu'_coord
  refine (hs_u'.add hs_grad_t).unique ((hs_grad_0.add hs_forcing).congr_fun fun i ↦ ?_)
  have hen := (neumannMode_energy_identity hT.le hκ (hμ i) ⟪W1p.value u₀, b i⟫_ℝ (hg_mem i) ht).1
  linarith

/-- **Spectral Galerkin existence in $H^1(0, T; L^2(\Omega)) \cap C^0([0, T]; W^{1,2}(\Omega))$.**
On any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), for `T > 0`, `κ > 0`, `u₀ ∈ W^{1,2}(Ω)`, and
`h ∈ L²(0, T; L²(Ω))`, there exist `u : ℝ → W^{1,2}(Ω)` and `u' : ℝ → L²(Ω)` solving the linear
homogeneous Neumann parabolic problem and satisfying the exact gradient energy identity
`κ ∫₀ᵗ ‖u'(s)‖² ds + (1 / 2) ‖∇u(t)‖² = (1 / 2) ‖∇u₀‖² + ∫₀ᵗ ⟪h(s), u'(s)⟫ ds` on `[0, T]`. -/
theorem exists_linearNeumannParabolic_H1H_C0V {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (u₀ : W1p volume Ω 2)
    {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hh : MemLp h 2 (volume.restrict (Ioo 0 T))) :
    ∃ (u : ℝ → W1p volume Ω 2)
      (u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))),
      IsLinearNeumannParabolicSolution Ω T κ u₀ h u u' ∧
      ∀ t ∈ Icc 0 T,
        κ * (∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2) + (1 / 2) * ‖W1p.gradient (u t)‖ ^ 2 =
          (1 / 2) * ‖W1p.gradient u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪h s, u' s⟫_ℝ := by
  obtain ⟨ι, hcount, b, e, μ, hμ, he_val, he_eig, _, _⟩ :=
    exists_neumannEigenbasis_of_isSmoothBoundedDomain hN hΩ
  exact exists_linearNeumannParabolic_of_eigenbasis b e μ hμ he_val he_eig hT hκ u₀ hh

/-- **Existence and uniqueness** of the strong-in-time linear homogeneous Neumann parabolic
trajectory on `[0, T]` (`T > 0`, `κ > 0`) on any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), with
uniqueness up to equality on `[0, T]` for `u` and a.e. equality on `(0, T)` for `u'`. -/
theorem existsUnique_linearNeumannParabolic_H1H_C0V {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (u₀ : W1p volume Ω 2)
    {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hh : MemLp h 2 (volume.restrict (Ioo 0 T))) :
    ∃ (u : ℝ → W1p volume Ω 2)
      (u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))),
      IsLinearNeumannParabolicSolution Ω T κ u₀ h u u' ∧
      (∀ t ∈ Icc 0 T,
        κ * (∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2) + (1 / 2) * ‖W1p.gradient (u t)‖ ^ 2 =
          (1 / 2) * ‖W1p.gradient u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪h s, u' s⟫_ℝ) ∧
      ∀ (v : ℝ → W1p volume Ω 2)
        (v' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))),
        IsLinearNeumannParabolicSolution Ω T κ u₀ h v v' →
          EqOn v u (Icc 0 T) ∧ v' =ᵐ[volume.restrict (Ioo 0 T)] u' := by
  obtain ⟨u, u', hsol, henergy⟩ :=
    exists_linearNeumannParabolic_H1H_C0V hN hΩ hT hκ u₀ hh
  exact ⟨u, u', hsol, henergy, fun v v' hv ↦
    eqOn_and_ae_eq_of_isLinearNeumannParabolicSolution hT.le hκ hv hsol⟩

end SpectralExistence

end TauCeti.PDE
