/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Measure-Preserving Characteristic Flows of Incompressible Carathéodory Vector Fields

This module develops the global characteristic flow diffeomorphism theory and Liouville measure
preservation theorem for weakly divergence-free $L^1$-Carathéodory–Lipschitz velocity fields on
finite-dimensional real inner product spaces:

1. **Incompressible $L^1$-Carathéodory–Lipschitz vector fields**:
   `TauCeti.PDE.IsIncompressibleCaratheodoryOn` combines `ODE.IsCaratheodoryLipschitzOn` with
   almost-everywhere distributional divergence-freeness `IsSolenoidalOn volume ⊤ (v t)`.
2. **Global bi-Lipschitz flow bijection and semigroup cocycle**:
   `IsIncompressibleCaratheodoryOn.flowEquiv` constructs the characteristic flow `Φ_t : E ≃ E` at
   each `t ∈ [a, b]` by pairing forward and backward Carathéodory trajectories, establishing
   forward/backward integral equations, joint continuity on `Icc a b × E`, two-time semigroup
   composition, and $L^1$-Grönwall bi-Lipschitz and Fréchet derivative bounds.
3. **Liouville Measure Preservation Theorem**:
   `IsIncompressibleCaratheodoryOn.measurePreserving_flowEquiv` and
   `IsIncompressibleCaratheodoryOn.measurePreserving_flowEquiv_symm` prove that `Φ_t` and `Φ_t⁻¹`
   preserve Lebesgue measure via spatial radial bump mollification, the linear Carathéodory
   variational ODE for `D Φ_{t,n}(x)`, Jacobi's trace-determinant formula, the Jacobian change of
   variables, and Riesz–Markov–Kakutani weak-star convergence on `C_c(E, ℝ)`.
4. **Planar Couette shear and radial dilation witnesses**:
   explicit non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `TauCeti.PDE.IsIncompressibleCaratheodoryOn`, `TauCeti.PDE.isIncompressibleCaratheodoryOn_def`,
  `TauCeti.PDE.isIncompressibleCaratheodoryOn_iff`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.toCaratheodory`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.ae_isSolenoidalOn`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.le`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.mono`.
* `TauCeti.PDE.IsIncompressibleCaratheodoryOn.flowEquiv`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.flowEquiv_apply`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.flowEquiv_apply_mono`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.flowEquiv_symm_apply`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.flowEquiv_initial`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.flowEquiv_mono_right`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.flowEquiv_eq_add_intervalIntegral`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.flowEquiv_symm_eq_sub_intervalIntegral`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.flowEquiv_comp`.
* `TauCeti.PDE.IsIncompressibleCaratheodoryOn.lipschitzWith_flowEquiv`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.lipschitzWith_flowEquiv_symm`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.norm_fderiv_flowEquiv_add_symm_le`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.continuous_uncurry_flowEquiv`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.continuousOn_forwardSol_prod`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.continuous_uncurry_flowEquiv_symm`.
* `TauCeti.PDE.IsIncompressibleCaratheodoryOn.measurePreserving_flowEquiv`,
  `TauCeti.PDE.IsIncompressibleCaratheodoryOn.measurePreserving_flowEquiv_symm`.
* `TauCeti.PDE.isIncompressibleCaratheodoryOn_planarShear`,
  `TauCeti.PDE.flowEquiv_planarShear_apply`,
  `TauCeti.PDE.flowEquiv_planarShear_apply_zero`,
  `TauCeti.PDE.flowEquiv_planarShear_apply_one`,
  `TauCeti.PDE.not_isIncompressibleCaratheodoryOn_radialId`,
  `TauCeti.PDE.not_measurePreserving_radialExpFlow`.

## References

* Zachary Radke, *Sharp Global Well-Posedness for the Logarithmically Regularized 2D Euler
  Equations*, arXiv:2610.18775 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
  Pointwise Topology

/-! ### Incompressible $L^1$-Carathéodory–Lipschitz vector fields -/

section Predicate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A time-dependent vector field `v : ℝ → E → E` is **incompressible $L^1$-Carathéodory–Lipschitz**
on `[a, b]` with Lipschitz weight `L : ℝ → ℝ` if `v` is $L^1$-Carathéodory–Lipschitz on `[a, b]`
with weight `L` and `v t` is weakly divergence-free on `E` (with respect to Lebesgue measure) for
almost every `t ∈ [a, b]`. -/
def IsIncompressibleCaratheodoryOn (v : ℝ → E → E) (a b : ℝ) (L : ℝ → ℝ) : Prop :=
  ODE.IsCaratheodoryLipschitzOn v a b L ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), IsSolenoidalOn volume ⊤ (v t)

/-- Definitional unfolding of `TauCeti.PDE.IsIncompressibleCaratheodoryOn`. -/
theorem isIncompressibleCaratheodoryOn_def (v : ℝ → E → E) (a b : ℝ) (L : ℝ → ℝ) :
    IsIncompressibleCaratheodoryOn v a b L =
      (ODE.IsCaratheodoryLipschitzOn v a b L ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), IsSolenoidalOn volume ⊤ (v t)) := by rfl

/-- Characterization of `TauCeti.PDE.IsIncompressibleCaratheodoryOn` as Carathéodory–Lipschitz
regularity paired with almost-everywhere weak incompressibility. -/
@[simp, grind =]
theorem isIncompressibleCaratheodoryOn_iff {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ} :
    IsIncompressibleCaratheodoryOn v a b L ↔
      ODE.IsCaratheodoryLipschitzOn v a b L ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), IsSolenoidalOn volume ⊤ (v t) := by rfl

section Accessors

variable {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}

/-- Underlying `ODE.IsCaratheodoryLipschitzOn` property of an incompressible Carathéodory field. -/
theorem IsIncompressibleCaratheodoryOn.toCaratheodory
    (hv : IsIncompressibleCaratheodoryOn v a b L) :
    ODE.IsCaratheodoryLipschitzOn v a b L := hv.1

/-- Almost-everywhere weak divergence-freeness of `v t` on `E`. -/
theorem IsIncompressibleCaratheodoryOn.ae_isSolenoidalOn
    (hv : IsIncompressibleCaratheodoryOn v a b L) :
    ∀ᵐ t ∂volume.restrict (Icc a b), IsSolenoidalOn volume ⊤ (v t) := hv.2

/-- Interval order `a ≤ b` for an incompressible Carathéodory vector field on `[a, b]`. -/
theorem IsIncompressibleCaratheodoryOn.le (hv : IsIncompressibleCaratheodoryOn v a b L) :
    a ≤ b := hv.1.le

private lemma isCaratheodoryLipschitzOn_mono {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F → F} {a b a' b' : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f a b k) (hab' : a' ≤ b')
    (hsub : Icc a' b' ⊆ Icc a b) :
    ODE.IsCaratheodoryLipschitzOn f a' b' k := by
  rw [ODE.isCaratheodoryLipschitzOn_iff] at hf ⊢
  exact ⟨hab', hf.2.1.mono_set hsub, ae_restrict_of_ae_restrict_of_subset hsub hf.2.2.1,
    fun x ↦ (hf.2.2.2.1 x).mono_set hsub, hf.2.2.2.2.1.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hf.2.2.2.2.2⟩

/-- Restriction of `IsIncompressibleCaratheodoryOn` to any subinterval `[a', b'] ⊆ [a, b]`. -/
theorem IsIncompressibleCaratheodoryOn.mono {a' b' : ℝ}
    (hv : IsIncompressibleCaratheodoryOn v a b L) (hab' : a' ≤ b')
    (hsub : Icc a' b' ⊆ Icc a b) :
    IsIncompressibleCaratheodoryOn v a' b' L :=
  ⟨isCaratheodoryLipschitzOn_mono hv.toCaratheodory hab' hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hv.ae_isSolenoidalOn⟩

end Accessors

end Predicate

/-! ### Carathéodory flow bijection, joint continuity, semigroup law, and bi-Lipschitz bounds -/

section FlowEquiv

section GeneralCaratheodoryHelpers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : ℝ → F → F} {a b : ℝ} {k : ℝ → ℝ}

private lemma forwardSol_mono_eq {a' b' : ℝ} (hf : ODE.IsCaratheodoryLipschitzOn f a b k)
    (hab' : a' ≤ b') (hsub : Icc a' b' ⊆ Icc a b) (x : F) {s : ℝ} (hs : s ∈ Icc a' b') :
    (isCaratheodoryLipschitzOn_mono hf hab' hsub).forwardSol (hf.forwardSol x a') s =
      hf.forwardSol x s := by
  let hf' := isCaratheodoryLipschitzOn_mono hf hab' hsub
  have ha' : a' ∈ Icc a b := hsub (left_mem_Icc.mpr hab')
  have hint : IntegrableOn (fun τ ↦ f τ (hf.forwardSol x τ)) (Icc a b) :=
    hf.integrableOn_comp (hf.continuousOn_forwardSol x)
  have hsol : ∀ τ ∈ Icc a' b',
      hf.forwardSol x τ = hf.forwardSol x a' + ∫ r in a'..τ, f r (hf.forwardSol x r) := by
    intro τ hτ
    have hτb : τ ∈ Icc a b := hsub hτ
    have h1 := hf.forwardSol_eq_add_intervalIntegral x τ hτb
    have h2 := hf.forwardSol_eq_add_intervalIntegral x a' ha'
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ha'.1).mpr
        (hint.mono_set (Icc_subset_Icc_right ha'.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (hint.mono_set (Icc_subset_Icc ha'.1 hτb.2)))
    rw [h1, h2, ← hadj]; abel
  exact (hf'.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((hf.continuousOn_forwardSol x).mono hsub) hsol hs).symm

private lemma backwardSol_forwardSol_cancel (hf : ODE.IsCaratheodoryLipschitzOn f a b k)
    (x : F) :
    hf.backwardSol (hf.forwardSol x b) a = x := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hf.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hf.le
  have hint : IntegrableOn (fun τ ↦ f τ (hf.forwardSol x τ)) (Icc a b) :=
    hf.integrableOn_comp (hf.continuousOn_forwardSol x)
  have hsol : ∀ s ∈ Icc a b,
      hf.forwardSol x s = hf.forwardSol x b - ∫ τ in s..b, f τ (hf.forwardSol x τ) := by
    intro s hs
    have h1 := hf.forwardSol_eq_add_intervalIntegral x s hs
    have h2 := hf.forwardSol_eq_add_intervalIntegral x b hb
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hint.mono_set (Icc_subset_Icc_right hs.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
        (hint.mono_set (Icc_subset_Icc_left hs.1)))
    rw [h2, ← hadj, h1]; abel
  have heq := hf.eqOn_backwardSol_of_eq_sub_intervalIntegral (hf.continuousOn_forwardSol x) hsol ha
  simpa only [hf.forwardSol_initial] using heq.symm

private lemma forwardSol_backwardSol_cancel (hf : ODE.IsCaratheodoryLipschitzOn f a b k)
    (y : F) :
    hf.forwardSol (hf.backwardSol y a) b = y := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hf.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hf.le
  have hint : IntegrableOn (fun τ ↦ f τ (hf.backwardSol y τ)) (Icc a b) :=
    hf.integrableOn_comp (hf.continuousOn_backwardSol y)
  have hsol : ∀ s ∈ Icc a b,
      hf.backwardSol y s = hf.backwardSol y a + ∫ τ in a..s, f τ (hf.backwardSol y τ) := by
    intro s hs
    have h1 := hf.backwardSol_eq_sub_intervalIntegral y s hs
    have h2 := hf.backwardSol_eq_sub_intervalIntegral y a ha
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hint.mono_set (Icc_subset_Icc_right hs.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
        (hint.mono_set (Icc_subset_Icc_left hs.1)))
    rw [h2, ← hadj, h1]; abel
  have heq := hf.eqOn_forwardSol_of_eq_add_intervalIntegral (hf.continuousOn_backwardSol y) hsol hb
  simpa only [hf.backwardSol_terminal] using heq.symm

private def caratheodoryFlowEquiv (hf : ODE.IsCaratheodoryLipschitzOn f a b k)
    {t : ℝ} (ht : t ∈ Icc a b) : F ≃ F where
  toFun x := (isCaratheodoryLipschitzOn_mono hf ht.1 (Icc_subset_Icc_right ht.2)).forwardSol x t
  invFun y := (isCaratheodoryLipschitzOn_mono hf ht.1 (Icc_subset_Icc_right ht.2)).backwardSol y a
  left_inv x := backwardSol_forwardSol_cancel
    (isCaratheodoryLipschitzOn_mono hf ht.1 (Icc_subset_Icc_right ht.2)) x
  right_inv y := forwardSol_backwardSol_cancel
    (isCaratheodoryLipschitzOn_mono hf ht.1 (Icc_subset_Icc_right ht.2)) y

private lemma caratheodoryFlowEquiv_apply (hf : ODE.IsCaratheodoryLipschitzOn f a b k)
    {t : ℝ} (ht : t ∈ Icc a b) (x : F) :
    caratheodoryFlowEquiv hf ht x = hf.forwardSol x t := by
  simpa only [caratheodoryFlowEquiv, Equiv.coe_fn_mk, hf.forwardSol_initial] using
    forwardSol_mono_eq hf ht.1 (Icc_subset_Icc_right ht.2) x ⟨ht.1, le_rfl⟩

private lemma lipschitzWith_caratheodoryFlowEquiv (hf : ODE.IsCaratheodoryLipschitzOn f a b k)
    {t : ℝ} (ht : t ∈ Icc a b) :
    LipschitzWith (Real.exp (∫ s in a..t, k s)).toNNReal (caratheodoryFlowEquiv hf ht) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_nonneg _),
    caratheodoryFlowEquiv_apply, caratheodoryFlowEquiv_apply]
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf
    (hf.continuousOn_forwardSol x₁) (hf.continuousOn_forwardSol x₂)
    (hf.integrableOn_comp (hf.continuousOn_forwardSol x₂))
    (fun r hr ↦ by rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral x₁ r hr)
    (fun r hr ↦ by rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral x₂ r hr)
    t ht
  simpa only [hf.forwardSol_initial, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero, mul_comm] using hbound

private lemma lipschitzWith_caratheodoryFlowEquiv_symm (hf : ODE.IsCaratheodoryLipschitzOn f a b k)
    {t : ℝ} (ht : t ∈ Icc a b) :
    LipschitzWith (Real.exp (∫ s in a..t, k s)).toNNReal (caratheodoryFlowEquiv hf ht).symm := by
  let hf' := isCaratheodoryLipschitzOn_mono hf ht.1 (Icc_subset_Icc_right ht.2)
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_nonneg _)]
  change ‖hf'.backwardSol y₁ a - hf'.backwardSol y₂ a‖ ≤ _
  have hbound := ODE.norm_sub_le_of_eq_sub_intervalIntegral hf'
    (hf'.continuousOn_backwardSol y₁) (hf'.continuousOn_backwardSol y₂)
    (hf'.integrableOn_comp (hf'.continuousOn_backwardSol y₂))
    (fun r hr ↦ by
      rw [hf'.backwardSol_terminal]; exact hf'.backwardSol_eq_sub_intervalIntegral y₁ r hr)
    (fun r hr ↦ by
      rw [hf'.backwardSol_terminal]; exact hf'.backwardSol_eq_sub_intervalIntegral y₂ r hr)
    a ⟨le_rfl, ht.1⟩
  simpa only [hf'.backwardSol_terminal, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero, mul_comm] using hbound

end GeneralCaratheodoryHelpers

private lemma integral_bound_le_of_mem_Icc {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F → F} {a b : ℝ} {k : ℝ → ℝ} (hf : ODE.IsCaratheodoryLipschitzOn f a b k)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (∫ s in a..t, k s) ≤ ∫ s in a..b, k s :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hf.ae_nonneg)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hf.le).mpr hf.integrableOn_bound)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}

/-- The **Carathéodory flow bijection** `Φ_t : E ≃ E` from initial time `a` to time `t ∈ [a, b]`
generated by an incompressible $L^1$-Carathéodory–Lipschitz velocity field `v`. Its forward map
evaluates `(hv.mono ...).toCaratheodory.forwardSol x t`, and its inverse evaluates
`(hv.mono ...).toCaratheodory.backwardSol y a`. -/
def IsIncompressibleCaratheodoryOn.flowEquiv
    (hv : IsIncompressibleCaratheodoryOn v a b L) {t : ℝ} (ht : t ∈ Icc a b) : E ≃ E where
  toFun x := (hv.mono ht.1 (Icc_subset_Icc_right ht.2)).toCaratheodory.forwardSol x t
  invFun y := (hv.mono ht.1 (Icc_subset_Icc_right ht.2)).toCaratheodory.backwardSol y a
  left_inv x := backwardSol_forwardSol_cancel
    (hv.mono ht.1 (Icc_subset_Icc_right ht.2)).toCaratheodory x
  right_inv y := forwardSol_backwardSol_cancel
    (hv.mono ht.1 (Icc_subset_Icc_right ht.2)).toCaratheodory y

/-- Evaluation of `hv.flowEquiv ht` agrees with the global forward Carathéodory trajectory
`hv.toCaratheodory.forwardSol x t`. -/
@[simp, grind =]
theorem IsIncompressibleCaratheodoryOn.flowEquiv_apply
    (hv : IsIncompressibleCaratheodoryOn v a b L) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    hv.flowEquiv ht x = hv.toCaratheodory.forwardSol x t :=
  caratheodoryFlowEquiv_apply hv.toCaratheodory ht x

/-- Evaluation of `hv.flowEquiv ht` as the restricted forward Carathéodory solution on `[a, t]`. -/
theorem IsIncompressibleCaratheodoryOn.flowEquiv_apply_mono
    (hv : IsIncompressibleCaratheodoryOn v a b L) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    hv.flowEquiv ht x =
      (hv.mono ht.1 (Icc_subset_Icc_right ht.2)).toCaratheodory.forwardSol x t := by rfl

/-- Evaluation of `(hv.flowEquiv ht).symm` as the backward Carathéodory solution from `(t, y)` to
time `a`. -/
@[simp, grind =]
theorem IsIncompressibleCaratheodoryOn.flowEquiv_symm_apply
    (hv : IsIncompressibleCaratheodoryOn v a b L) {t : ℝ} (ht : t ∈ Icc a b) (y : E) :
    (hv.flowEquiv ht).symm y =
      (hv.mono ht.1 (Icc_subset_Icc_right ht.2)).toCaratheodory.backwardSol y a := by rfl

/-- At initial time `t = a`, the Carathéodory flow bijection is `Equiv.refl E`. -/
@[simp]
theorem IsIncompressibleCaratheodoryOn.flowEquiv_initial
    (hv : IsIncompressibleCaratheodoryOn v a b L) :
    hv.flowEquiv (left_mem_Icc.mpr hv.le) = Equiv.refl E := by
  ext x
  simp

/-- Subinterval invariance of `flowEquiv`: restricting `hv` to `[a, b']` (`t ∈ [a, b']`, `b' ≤ b`)
yields the identical flow bijection at time `t`. -/
theorem IsIncompressibleCaratheodoryOn.flowEquiv_mono_right
    (hv : IsIncompressibleCaratheodoryOn v a b L) {b' t : ℝ} (ht : t ∈ Icc a b') (hb' : b' ≤ b) :
    (hv.mono (ht.1.trans ht.2) (Icc_subset_Icc_right hb')).flowEquiv ht =
      hv.flowEquiv ⟨ht.1, ht.2.trans hb'⟩ := by
  refine Equiv.ext fun x ↦ ?_
  rw [(hv.mono (ht.1.trans ht.2) (Icc_subset_Icc_right hb')).flowEquiv_apply ht x,
    hv.flowEquiv_apply ⟨ht.1, ht.2.trans hb'⟩ x]
  simpa only [hv.toCaratheodory.forwardSol_initial] using
    forwardSol_mono_eq hv.toCaratheodory (ht.1.trans ht.2) (Icc_subset_Icc_right hb') x ht

/-- Forward integral equation satisfied by `t ↦ hv.flowEquiv ht x` on `[a, b]`. -/
theorem IsIncompressibleCaratheodoryOn.flowEquiv_eq_add_intervalIntegral
    (hv : IsIncompressibleCaratheodoryOn v a b L) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    hv.flowEquiv ht x = x + ∫ s in a..t, v s (hv.toCaratheodory.forwardSol x s) := by
  rw [hv.flowEquiv_apply ht x]
  exact hv.toCaratheodory.forwardSol_eq_add_intervalIntegral x t ht

/-- Backward integral equation satisfied by `(hv.flowEquiv ht).symm y`. -/
theorem IsIncompressibleCaratheodoryOn.flowEquiv_symm_eq_sub_intervalIntegral
    (hv : IsIncompressibleCaratheodoryOn v a b L) {t : ℝ} (ht : t ∈ Icc a b) (y : E) :
    (hv.flowEquiv ht).symm y =
      y - ∫ s in a..t, v s
        ((hv.mono ht.1 (Icc_subset_Icc_right ht.2)).toCaratheodory.backwardSol y s) :=
  (hv.mono ht.1 (Icc_subset_Icc_right ht.2)).toCaratheodory.backwardSol_eq_sub_intervalIntegral
    y a ⟨le_rfl, ht.1⟩

/-- **Semigroup / cocycle composition law** for `IsIncompressibleCaratheodoryOn.flowEquiv`: for
`a ≤ s ≤ t ≤ b`, flowing from `a` to `s` and then from `s` to `t` equals flowing from `a` to `t`. -/
theorem IsIncompressibleCaratheodoryOn.flowEquiv_comp
    (hv : IsIncompressibleCaratheodoryOn v a b L) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    (hv.flowEquiv ⟨has, hst.trans htb⟩).trans
        ((hv.mono (hst.trans htb) (Icc_subset_Icc_left has)).flowEquiv ⟨hst, htb⟩) =
      hv.flowEquiv ⟨has.trans hst, htb⟩ := by
  refine Equiv.ext fun x ↦ ?_
  rw [Equiv.trans_apply,
    (hv.mono (hst.trans htb) (Icc_subset_Icc_left has)).flowEquiv_apply ⟨hst, htb⟩,
    hv.flowEquiv_apply ⟨has, hst.trans htb⟩ x,
    hv.flowEquiv_apply ⟨has.trans hst, htb⟩ x]
  exact forwardSol_mono_eq hv.toCaratheodory (hst.trans htb) (Icc_subset_Icc_left has) x ⟨hst, htb⟩

/-- Forward $L^1$-Grönwall Lipschitz bound for `hv.flowEquiv ht`. -/
theorem IsIncompressibleCaratheodoryOn.lipschitzWith_flowEquiv
    (hv : IsIncompressibleCaratheodoryOn v a b L) {t : ℝ} (ht : t ∈ Icc a b) :
    LipschitzWith (Real.exp (∫ s in a..t, L s)).toNNReal (hv.flowEquiv ht) :=
  lipschitzWith_caratheodoryFlowEquiv hv.toCaratheodory ht

/-- Backward $L^1$-Grönwall Lipschitz bound for `(hv.flowEquiv ht).symm`. -/
theorem IsIncompressibleCaratheodoryOn.lipschitzWith_flowEquiv_symm
    (hv : IsIncompressibleCaratheodoryOn v a b L) {t : ℝ} (ht : t ∈ Icc a b) :
    LipschitzWith (Real.exp (∫ s in a..t, L s)).toNNReal (hv.flowEquiv ht).symm :=
  lipschitzWith_caratheodoryFlowEquiv_symm hv.toCaratheodory ht

/-- Pointwise operator-norm bound `‖D Φ_t(x)‖ + ‖D Ψ_t(x)‖ ≤ 2 * exp (∫_a^t L(s) ds)` on the
Fréchet derivatives of the forward and backward Carathéodory flows at every `x : E`. -/
theorem IsIncompressibleCaratheodoryOn.norm_fderiv_flowEquiv_add_symm_le
    (hv : IsIncompressibleCaratheodoryOn v a b L) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    ‖fderiv ℝ (hv.flowEquiv ht) x‖ + ‖fderiv ℝ (hv.flowEquiv ht).symm x‖ ≤
      2 * Real.exp (∫ s in a..t, L s) := by
  have h1 : ‖fderiv ℝ (hv.flowEquiv ht) x‖ ≤ Real.exp (∫ s in a..t, L s) := by
    simpa only [Real.coe_toNNReal _ (Real.exp_nonneg _)] using
      norm_fderiv_le_of_lipschitz ℝ (hv.lipschitzWith_flowEquiv ht) (x₀ := x)
  have h2 : ‖fderiv ℝ (hv.flowEquiv ht).symm x‖ ≤ Real.exp (∫ s in a..t, L s) := by
    simpa only [Real.coe_toNNReal _ (Real.exp_nonneg _)] using
      norm_fderiv_le_of_lipschitz ℝ (hv.lipschitzWith_flowEquiv_symm ht) (x₀ := x)
  linarith

/-- Joint continuity of the forward Carathéodory flow `(t, x) ↦ hv.flowEquiv ht x` on
`Icc a b × E`. -/
theorem IsIncompressibleCaratheodoryOn.continuous_uncurry_flowEquiv
    (hv : IsIncompressibleCaratheodoryOn v a b L) :
    Continuous (fun p : Icc a b × E ↦ hv.flowEquiv p.1.property p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨t₀, ht₀⟩, x₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  set M : ℝ := Real.exp (∫ s in a..b, L s)
  have hM_pos : 0 < M := Real.exp_pos _
  have hcont_t : ContinuousAt (fun t : Icc a b ↦ hv.toCaratheodory.forwardSol x₀ t.val) ⟨t₀, ht₀⟩ :=
    ((hv.toCaratheodory.continuousOn_forwardSol x₀).comp_continuous
      continuous_subtypeVal Subtype.prop).continuousAt
  obtain ⟨δ₁, hδ₁, hclose_t⟩ := Metric.continuousAt_iff.mp hcont_t (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / (2 * M)), lt_min hδ₁ (div_pos hε (by positivity)), ?_⟩
  rintro ⟨⟨t, ht⟩, x⟩ hdist
  rw [Prod.dist_eq] at hdist
  have hdt : dist (⟨t, ht⟩ : Icc a b) ⟨t₀, ht₀⟩ < δ₁ :=
    (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdx : dist x x₀ < ε / (2 * M) :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hlip_t : dist (hv.flowEquiv ht x) (hv.flowEquiv ht x₀) < M * (ε / (2 * M)) := by
    calc dist (hv.flowEquiv ht x) (hv.flowEquiv ht x₀)
        ≤ (Real.exp (∫ s in a..t, L s)).toNNReal * dist x x₀ :=
          (hv.lipschitzWith_flowEquiv ht).dist_le_mul x x₀
      _ = Real.exp (∫ s in a..t, L s) * dist x x₀ := by
          rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
      _ ≤ M * dist x x₀ := mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (integral_bound_le_of_mem_Icc hv.toCaratheodory ht)) dist_nonneg
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hdx hM_pos
  calc dist (hv.flowEquiv ht x) (hv.flowEquiv ht₀ x₀)
      ≤ dist (hv.flowEquiv ht x) (hv.flowEquiv ht x₀) +
          dist (hv.flowEquiv ht x₀) (hv.flowEquiv ht₀ x₀) := dist_triangle _ _ _
    _ < M * (ε / (2 * M)) + ε / 2 := by
        refine add_lt_add hlip_t ?_
        simpa only [flowEquiv_apply] using hclose_t hdt
    _ = ε := by field_simp [hM_pos.ne']; ring

/-- Joint continuity on `Icc a b ×ˢ univ` of the extended forward Carathéodory trajectory
`(t, x) ↦ hv.toCaratheodory.forwardSol x t`. -/
theorem IsIncompressibleCaratheodoryOn.continuousOn_forwardSol_prod
    (hv : IsIncompressibleCaratheodoryOn v a b L) :
    ContinuousOn (fun p : ℝ × E ↦ hv.toCaratheodory.forwardSol p.2 p.1) (Icc a b ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let g : ↑(Icc a b ×ˢ (univ : Set E)) → Icc a b × E :=
    fun q ↦ (⟨q.val.1, q.property.1⟩, q.val.2)
  have hg : Continuous g :=
    ((continuous_fst.comp continuous_subtypeVal).subtype_mk fun q ↦ q.property.1).prodMk
      (continuous_snd.comp continuous_subtypeVal)
  exact (hv.continuous_uncurry_flowEquiv.comp hg).congr fun q ↦ hv.flowEquiv_apply q.property.1
      q.val.2

/-- Joint continuity of the backward (inverse) Carathéodory flow `(t, y) ↦ (hv.flowEquiv ht).symm y`
on `Icc a b × E`. -/
theorem IsIncompressibleCaratheodoryOn.continuous_uncurry_flowEquiv_symm
    (hv : IsIncompressibleCaratheodoryOn v a b L) :
    Continuous (fun p : Icc a b × E ↦ (hv.flowEquiv p.1.property).symm p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨t₀, ht₀⟩, y₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  set M : ℝ := Real.exp (∫ s in a..b, L s)
  have hM_pos : 0 < M := Real.exp_pos _
  set x₀ : E := (hv.flowEquiv ht₀).symm y₀
  have hx₀_t₀ : hv.toCaratheodory.forwardSol x₀ t₀ = y₀ := by
    rw [← hv.flowEquiv_apply ht₀ x₀]; exact (hv.flowEquiv ht₀).apply_symm_apply y₀
  have hcont_t : ContinuousAt (fun t : Icc a b ↦ hv.toCaratheodory.forwardSol x₀ t.val) ⟨t₀, ht₀⟩ :=
    ((hv.toCaratheodory.continuousOn_forwardSol x₀).comp_continuous
      continuous_subtypeVal Subtype.prop).continuousAt
  obtain ⟨δ₁, hδ₁, hclose_t⟩ := Metric.continuousAt_iff.mp hcont_t (ε / (2 * M))
    (div_pos hε (by positivity))
  refine ⟨min δ₁ (ε / (2 * M)), lt_min hδ₁ (div_pos hε (by positivity)), ?_⟩
  rintro ⟨⟨t, ht⟩, y⟩ hdist
  rw [Prod.dist_eq] at hdist
  have hdt : dist (⟨t, ht⟩ : Icc a b) ⟨t₀, ht₀⟩ < δ₁ :=
    (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdy : dist y y₀ < ε / (2 * M) :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hlip_symm : ∀ z₁ z₂ : E,
      dist ((hv.flowEquiv ht).symm z₁) ((hv.flowEquiv ht).symm z₂) ≤ M * dist z₁ z₂ := by
    intro z₁ z₂
    calc dist ((hv.flowEquiv ht).symm z₁) ((hv.flowEquiv ht).symm z₂)
        ≤ (Real.exp (∫ s in a..t, L s)).toNNReal * dist z₁ z₂ :=
          (hv.lipschitzWith_flowEquiv_symm ht).dist_le_mul z₁ z₂
      _ = Real.exp (∫ s in a..t, L s) * dist z₁ z₂ := by
          rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
      _ ≤ M * dist z₁ z₂ := mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (integral_bound_le_of_mem_Icc hv.toCaratheodory ht)) dist_nonneg
  have hx₀_id : (hv.flowEquiv ht).symm (hv.flowEquiv ht x₀) = x₀ :=
    (hv.flowEquiv ht).symm_apply_apply x₀
  have hdist_x₀ : dist ((hv.flowEquiv ht).symm y₀) x₀ < M * (ε / (2 * M)) := by
    calc dist ((hv.flowEquiv ht).symm y₀) x₀
        = dist ((hv.flowEquiv ht).symm y₀) ((hv.flowEquiv ht).symm (hv.flowEquiv ht x₀)) := by
            rw [hx₀_id]
      _ ≤ M * dist y₀ (hv.flowEquiv ht x₀) := hlip_symm y₀ (hv.flowEquiv ht x₀)
      _ = M * dist (hv.toCaratheodory.forwardSol x₀ t) (hv.toCaratheodory.forwardSol x₀ t₀) := by
            rw [dist_comm, hv.flowEquiv_apply ht x₀, hx₀_t₀]
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left (hclose_t hdt) hM_pos
  calc dist ((hv.flowEquiv ht).symm y) x₀
      ≤ dist ((hv.flowEquiv ht).symm y) ((hv.flowEquiv ht).symm y₀) +
          dist ((hv.flowEquiv ht).symm y₀) x₀ := dist_triangle _ _ _
    _ < M * (ε / (2 * M)) + M * (ε / (2 * M)) :=
        add_lt_add ((hlip_symm y y₀).trans_lt (mul_lt_mul_of_pos_left hdy hM_pos)) hdist_x₀
    _ = ε := by field_simp [hM_pos.ne']; ring

end FlowEquiv

/-! ### Liouville measure preservation via mollification and the variational ODE -/

section LiouvilleMeasurePreservation

section SpatialMollification

private def mollifierBump {X : Type*} [Zero X] (n : ℕ) : ContDiffBump (0 : X) :=
  ContDiffBump.shrinking (c := (0 : X)) one_pos n

private lemma rOut_mollifierBump {X : Type*} [Zero X] (n : ℕ) :
    (mollifierBump (X := X) n).rOut = ((n : ℝ) + 1)⁻¹ := by
  simp [mollifierBump, one_div]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def mollifyField (n : ℕ) (w : E → E) : E → E :=
  (mollifierBump (X := E) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w

private lemma contDiff_mollifyField (n : ℕ) {w : E → E} (hw : LocallyIntegrable w volume) :
    ContDiff ℝ ∞ (mollifyField n w) :=
  (mollifierBump (X := E) n).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (mollifierBump (X := E) n).contDiff_normed hw

private lemma lipschitz_and_linear_growth_of_norm_sub_le {F : Type*} [NormedAddCommGroup F]
    {w : F → F} {K : ℝ} (hK0 : 0 ≤ K) (hlip : ∀ x y : F, ‖w x - w y‖ ≤ K * ‖x - y‖) :
    LipschitzWith K.toNNReal w ∧ Continuous w ∧ ∀ x : F, ‖w x‖ ≤ ‖w 0‖ + K * ‖x‖ := by
  have hL : LipschitzWith K.toNNReal w := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK0]; exact hlip x y
  refine ⟨hL, hL.continuous, fun x ↦ ?_⟩
  calc ‖w x‖ = ‖w 0 + (w x - w 0)‖ := by abel_nf
    _ ≤ ‖w 0‖ + ‖w x - w 0‖ := norm_add_le _ _
    _ ≤ ‖w 0‖ + K * ‖x - 0‖ := by gcongr; exact hlip x 0
    _ = ‖w 0‖ + K * ‖x‖ := by rw [sub_zero]

private lemma norm_mollifyField_sub_le (n : ℕ) {w : E → E} {K : ℝ} (hK0 : 0 ≤ K)
    (hlip : ∀ x y : E, ‖w x - w y‖ ≤ K * ‖x - y‖) (x : E) :
    ‖mollifyField n w x - w x‖ ≤ ((n : ℝ) + 1)⁻¹ * K := by
  obtain ⟨_, hw_cont, _⟩ := lipschitz_and_linear_growth_of_norm_sub_le hK0 hlip
  rw [← dist_eq_norm]
  refine (mollifierBump (X := E) n).dist_normed_convolution_le hw_cont.aestronglyMeasurable
    fun y hy ↦ ?_
  rw [mem_ball, dist_eq_norm, rOut_mollifierBump] at hy
  rw [dist_eq_norm]
  exact (hlip y x).trans (mul_comm K _ ▸ mul_le_mul_of_nonneg_left hy.le hK0)

private lemma norm_fderiv_mollifyField_le (n : ℕ) {w : E → E} {K : ℝ} (hK0 : 0 ≤ K)
    (hlip : ∀ x y : E, ‖w x - w y‖ ≤ K * ‖x - y‖) (x : E) :
    ‖fderiv ℝ (mollifyField n w) x‖ ≤ K := by
  obtain ⟨hwL, _, _⟩ := lipschitz_and_linear_growth_of_norm_sub_le hK0 hlip
  have hmL : LipschitzWith K.toNNReal (mollifyField n w) :=
    hwL.normed_convolution (mollifierBump (X := E) n)
  simpa only [Real.coe_toNNReal _ hK0] using norm_fderiv_le_of_lipschitz ℝ hmL (x₀ := x)

variable (E) in
private def mollifierSecondBound (n : ℕ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ *
    ∫ z : E, ‖fderiv ℝ (fderiv ℝ ((mollifierBump (X := E) n).normed volume)) z‖

private lemma mollifierSecondBound_nonneg (n : ℕ) : 0 ≤ mollifierSecondBound E n :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)

private lemma norm_fderiv_fderiv_mollifyField_le (n : ℕ) {w : E → E} {K : ℝ} (hK0 : 0 ≤ K)
    (hlip : ∀ x y : E, ‖w x - w y‖ ≤ K * ‖x - y‖) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (mollifyField n w)) x‖ ≤ mollifierSecondBound E n * K := by
  set ρ : E → ℝ := (mollifierBump (X := E) n).normed volume
  have hρc : HasCompactSupport ρ := (mollifierBump (X := E) n).hasCompactSupport_normed
  have hρ_cd : ContDiff ℝ ∞ ρ := (mollifierBump (X := E) n).contDiff_normed
  have hρ2 : ContDiff ℝ 2 ρ := hρ_cd.of_le (by simp)
  obtain ⟨_, hw_cont, _⟩ := lipschitz_and_linear_growth_of_norm_sub_le hK0 hlip
  have hw_loc : LocallyIntegrable w volume := hw_cont.locallyIntegrable
  have hH_int : Integrable (fun z : E ↦ ‖fderiv ℝ (fderiv ℝ ρ) z‖) volume :=
    ((hρ2.fderiv_right (m := 1) le_rfl).continuous_fderiv
      one_ne_zero).norm.integrable_of_hasCompactSupport ((hρc.fderiv ℝ).fderiv ℝ).norm
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mollifierSecondBound_nonneg (E := E) n) hK0) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (mollifierSecondBound_nonneg (E := E) n) hK0) (norm_nonneg u))
    fun d ↦ ?_
  have happly : fderiv ℝ (fderiv ℝ (mollifyField n w)) x u d =
      fderiv ℝ (fun y ↦ fderiv ℝ (mollifyField n w) y d) x u := by
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (mollifyField n w)) x :=
      ((contDiff_mollifyField n hw_loc).fderiv_right (m := 1) (by simp)).differentiable
        one_ne_zero x
    have hclm := (ContinuousLinearMap.apply ℝ E d).hasFDerivAt.comp x hd2.hasFDerivAt
    exact (congrArg (fun T : E →L[ℝ] E ↦ T u) hclm.fderiv).symm
  rw [happly]
  let g_u : E → ℝ := fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ ρ y d) z u
  have hg_cont : Continuous g_u := by
    have h1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ ρ y d) :=
      (hρ2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    exact (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg_supp : Function.support g_u ⊆ closedBall 0 ((mollifierBump (X := E) n).rOut) := by
    intro z hz
    by_contra hz_not
    have h1 : z ∉ tsupport (fderiv ℝ ρ) := fun hmem ↦
      hz_not ((tsupport_fderiv_subset ℝ).trans
        (mollifierBump (X := E) n).tsupport_normed_eq.subset hmem)
    have h2 : z ∉ tsupport (fun y ↦ fderiv ℝ ρ y d) := fun hmem ↦
      h1 (closure_minimal (fun y hy ↦ subset_tsupport _ (by
        simp only [Function.mem_support] at hy ⊢
        intro h0; exact hy (by rw [h0]; rfl))) (isClosed_tsupport _) hmem)
    have h3 : fderiv ℝ (fun y ↦ fderiv ℝ ρ y d) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hmem ↦ h2 (tsupport_fderiv_subset ℝ hmem))
    exact hz (by simp [g_u, h3])
  have hg_cs : HasCompactSupport g_u :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hg_supp
  have hg_int : Integrable g_u volume := hg_cont.integrable_of_hasCompactSupport hg_cs
  have hg_zero : ∫ z : E, g_u z = 0 := by
    let φ_d : E → ℝ := fun y ↦ fderiv ℝ ρ y d
    have hφ_cd : ContDiff ℝ 1 φ_d := (hρ2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    have hφ_cs : HasCompactSupport φ_d :=
      (hρc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℝ ↦ A d) (zero_apply d)
    have hconv0 := hφ_cs.fderiv_convolution_right_apply (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℝ) (locallyIntegrable_const (1 : ℝ)) hφ_cd 0 u
    have hconst : ((fun _ : E ↦ (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ_d) =
        fun _ ↦ ∫ z, φ_d z := by
      ext z
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, one_smul]
      exact integral_sub_left_eq_self φ_d volume z
    rw [hconst, fderiv_const_apply, zero_apply] at hconv0
    have hneg : ∫ t : E, g_u (-t) = 0 := by
      simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, one_smul, zero_sub,
        g_u, φ_d] using hconv0.symm
    rwa [← integral_neg_eq_self g_u volume]
  have hconv2 : fderiv ℝ (fun y ↦ fderiv ℝ (mollifyField n w) y d) x u =
      ∫ z : E, g_u z • (w (x - z) - w x) := by
    have hflip : mollifyField n w =
        w ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ := by
      rw [mollifyField, convolution_flip]
    have hstep : fderiv ℝ (fun y ↦ fderiv ℝ (mollifyField n w) y d) x u =
        (w ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] g_u) x := by
      rw [hflip]
      exact hρc.fderiv_fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip
        hw_loc hρ2 x u d
    rw [hstep, convolution_flip, convolution_def]
    have hi1 : Integrable (fun z : E ↦ g_u z • w (x - z)) volume :=
      (hg_cs.convolutionExists_left_of_continuous_right (ContinuousLinearMap.lsmul ℝ ℝ)
        hg_int.locallyIntegrable hw_cont x).integrable
    have hi2 : Integrable (fun z : E ↦ g_u z • w x) volume := hg_int.smul_const (w x)
    have hsub_zero : ∫ z : E, g_u z • w x = 0 := by
      rw [integral_smul_const, hg_zero, zero_smul]
    simp_rw [smul_sub]
    rw [integral_sub hi1 hi2, hsub_zero, sub_zero]
    rfl
  rw [hconv2]
  have hnorm_gu : ∀ z : E, |g_u z| ≤ ‖fderiv ℝ (fderiv ℝ ρ) z‖ * ‖u‖ * ‖d‖ := fun z ↦ by
    have hd_ρ : DifferentiableAt ℝ (fderiv ℝ ρ) z :=
      (hρ2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero z
    have hclm := (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp z hd_ρ.hasFDerivAt
    have heq : g_u z = fderiv ℝ (fderiv ℝ ρ) z u d :=
      congrArg (fun T : E →L[ℝ] ℝ ↦ T u) hclm.fderiv
    rw [heq, ← Real.norm_eq_abs]
    exact ((fderiv ℝ (fderiv ℝ ρ) z u).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ ρ) z).le_opNorm u) (norm_nonneg d))
  set r_n : ℝ := ((n : ℝ) + 1)⁻¹
  have hr_pos : 0 < r_n := by positivity
  refine (norm_integral_le_of_norm_le
    (hH_int.mul_const (r_n * K * ‖u‖ * ‖d‖)) (Eventually.of_forall fun z ↦ ?_)).trans ?_
  · by_cases hz : z ∈ Function.support g_u
    · have hz_ball : ‖z‖ ≤ r_n := by
        simpa only [mem_closedBall_zero_iff, rOut_mollifierBump] using hg_supp hz
      rw [norm_smul, Real.norm_eq_abs]
      have hw_diff : ‖w (x - z) - w x‖ ≤ K * r_n := by
        calc ‖w (x - z) - w x‖ ≤ K * ‖(x - z) - x‖ := hlip (x - z) x
          _ = K * ‖z‖ := by rw [sub_sub_cancel_left, norm_neg]
          _ ≤ K * r_n := mul_le_mul_of_nonneg_left hz_ball hK0
      calc |g_u z| * ‖w (x - z) - w x‖
          ≤ (‖fderiv ℝ (fderiv ℝ ρ) z‖ * ‖u‖ * ‖d‖) * (K * r_n) :=
            mul_le_mul (hnorm_gu z) hw_diff (norm_nonneg _) (by positivity)
        _ = ‖fderiv ℝ (fderiv ℝ ρ) z‖ * (r_n * K * ‖u‖ * ‖d‖) := by ring
    · simp only [Function.mem_support, not_not] at hz
      rw [hz, zero_smul, norm_zero]
      exact mul_nonneg (norm_nonneg _) (by positivity)
  · rw [integral_mul_const]
    exact le_of_eq (by simp only [mollifierSecondBound, ρ, r_n]; ring)

private lemma norm_mollifyField_taylor_le (n : ℕ) {w : E → E} {K : ℝ} (hK0 : 0 ≤ K)
    (hlip : ∀ x y : E, ‖w x - w y‖ ≤ K * ‖x - y‖) (y d : E) :
    ‖mollifyField n w (y + d) - mollifyField n w y - fderiv ℝ (mollifyField n w) y d‖ ≤
      (mollifierSecondBound E n * K) * ‖d‖ ^ 2 := by
  obtain ⟨_, hw_cont, _⟩ := lipschitz_and_linear_growth_of_norm_sub_le hK0 hlip
  have hm_cd : ContDiff ℝ ∞ (mollifyField n w) := contDiff_mollifyField n hw_cont.locallyIntegrable
  have hm_diff : Differentiable ℝ (mollifyField n w) := hm_cd.differentiable (by simp)
  have hm_fderiv_diff : Differentiable ℝ (fderiv ℝ (mollifyField n w)) :=
    (hm_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hbnd : ∀ z ∈ closedBall y ‖d‖,
      ‖fderiv ℝ (mollifyField n w) z - fderiv ℝ (mollifyField n w) y‖ ≤
        (mollifierSecondBound E n * K) * ‖d‖ := by
    intro z hz
    have hseg : ‖fderiv ℝ (mollifyField n w) z - fderiv ℝ (mollifyField n w) y‖ ≤
        (mollifierSecondBound E n * K) * ‖z - y‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun u _ ↦ hm_fderiv_diff u)
        (fun u _ ↦ norm_fderiv_fderiv_mollifyField_le n hK0 hlip u) trivial trivial
    have hzd : ‖z - y‖ ≤ ‖d‖ := by rwa [← dist_eq_norm, ← mem_closedBall]
    exact hseg.trans (mul_le_mul_of_nonneg_left hzd
      (mul_nonneg (mollifierSecondBound_nonneg (E := E) n) hK0))
  have hyd : y + d ∈ closedBall y ‖d‖ := by simp [mem_closedBall, dist_eq_norm]
  have hmvt := (convex_closedBall y ‖d‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ hm_diff z) hbnd (mem_closedBall_self (norm_nonneg d)) hyd
  simpa only [add_sub_cancel_left, sq, mul_assoc] using hmvt

private lemma pointwiseDiv_mollifyField_eq_zero (n : ℕ) {w : E → E}
    (hdiv : IsSolenoidalOn volume ⊤ w) (x : E) :
    pointwiseDiv (mollifyField n w) x = 0 := by
  set ρ : E → ℝ := (mollifierBump (X := E) n).normed volume
  have hρc : HasCompactSupport ρ := (mollifierBump (X := E) n).hasCompactSupport_normed
  have hρ_cd : ContDiff ℝ ∞ ρ := (mollifierBump (X := E) n).contDiff_normed
  have hρ1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by simp)
  have hw_loc : LocallyIntegrable w volume :=
    locallyIntegrableOn_univ.mp (isSolenoidalOn_iff.mp hdiv).1
  set ψ : E → ℝ := fun y ↦ ρ (x - y)
  have hψ_cd : ContDiff ℝ ∞ ψ := hρ_cd.comp (contDiff_const.sub contDiff_id)
  have hψ_supp : tsupport ψ ⊆ closedBall x (mollifierBump (X := E) n).rOut := by
    refine closure_minimal (fun y hy ↦ ?_) (isCompact_closedBall _ _).isClosed
    have hxy : x - y ∈ Function.support ρ := hy
    rw [(mollifierBump (X := E) n).support_normed_eq, mem_ball, dist_zero_right] at hxy
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact hxy.le
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (subset_tsupport ψ |>.trans hψ_supp)
  let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ, hψ_cd, hψ_cs, subset_univ _⟩
  have horth : ∫ y : E, ⟪∇ ψ y, w y⟫_ℝ = 0 := by
    have h0 := (isSolenoidalOn_iff.mp hdiv).2 φ
    exact (integral_congr_ae (Eventually.of_forall fun y ↦ real_inner_comm _ _)).trans h0
  have hgrad_ψ : ∀ y d : E, fderiv ℝ ρ (x - y) d = -⟪∇ ψ y, d⟫_ℝ := fun y d ↦ by
    have hdρ : HasFDerivAt ρ (fderiv ℝ ρ (x - y)) (x - y) :=
      (hρ_cd.differentiable (by simp) (x - y)).hasFDerivAt
    have hdψ : HasFDerivAt ψ (-(fderiv ℝ ρ (x - y))) y := by
      have hsub : HasFDerivAt (fun z : E ↦ x - z) (-(ContinuousLinearMap.id ℝ E)) y := by
        simpa only [zero_sub, id_eq] using (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
      simpa only [ψ, Function.comp_def, ContinuousLinearMap.comp_neg,
        ContinuousLinearMap.comp_id] using hdρ.comp y hsub
    rw [inner_gradient_left, hdψ.fderiv, neg_apply, neg_neg]
  set b := stdOrthonormalBasis ℝ E
  rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ b]
  have hint_i : ∀ i, Integrable (fun y : E ↦ fderiv ℝ ρ (x - y) (b i) • w y) volume := fun i ↦ by
    have hce := (hρc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℝ ↦ A (b i))
      (zero_apply (b i))
      |>.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hw_loc
        ((hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const) x
    simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply] using hce.integrable
  have hi_each : ∀ i, Integrable (fun y : E ↦ ⟪b i, w y⟫_ℝ * ⟪∇ ψ y, b i⟫_ℝ) volume := fun i ↦
    (((innerSL ℝ (b i)).integrable_comp (hint_i i)).neg).congr
      (Eventually.of_forall fun y ↦ by
        simp only [Pi.neg_apply, innerSL_apply_apply, real_inner_smul_right, hgrad_ψ y (b i)]
        ring)
  have hterm : ∀ i, ⟪b i, (fderiv ℝ (mollifyField n w) x : E →ₗ[ℝ] E) (b i)⟫_ℝ =
      -∫ y : E, ⟪b i, w y⟫_ℝ * ⟪∇ ψ y, b i⟫_ℝ := fun i ↦ by
    have hflip : mollifyField n w =
        w ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ := by
      rw [mollifyField, convolution_flip]
    have hconv : fderiv ℝ (mollifyField n w) x (b i) =
        ∫ y : E, fderiv ℝ ρ (x - y) (b i) • w y := by
      rw [hflip]
      simpa only [convolution_def, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.lsmul_apply] using
        hρc.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip hw_loc hρ1 x (b i)
    rw [ContinuousLinearMap.coe_coe, hconv, ← innerSL_apply_apply ℝ,
      ← (innerSL ℝ (b i)).integral_comp_comm (hint_i i), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [innerSL_apply_apply, real_inner_smul_right, hgrad_ψ y (b i)]
    ring
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hi_each i, neg_eq_zero]
  have hsum : ∀ y : E, (∑ i, ⟪b i, w y⟫_ℝ * ⟪∇ ψ y, b i⟫_ℝ) = ⟪∇ ψ y, w y⟫_ℝ := fun y ↦ by
    conv_rhs => rw [← b.sum_repr (w y), inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [b.repr_apply_apply, real_inner_smul_right, real_inner_comm (w y)]
  exact (integral_congr_ae (Eventually.of_forall hsum)).trans horth

end SpatialMollification

section MollifiedFlowAndLiouville

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma isCaratheodoryLipschitzOn_mollifyField {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}
    (hv : ODE.IsCaratheodoryLipschitzOn v a b L) (n : ℕ) :
    ODE.IsCaratheodoryLipschitzOn (fun s x ↦ mollifyField n (v s) x) a b L := by
  set μI := volume.restrict (Icc a b)
  set ρ : E → ℝ := (mollifierBump (X := E) n).normed volume
  have hρc : HasCompactSupport ρ := (mollifierBump (X := E) n).hasCompactSupport_normed
  have hρ_cd : ContDiff ℝ ∞ ρ := (mollifierBump (X := E) n).contDiff_normed
  have hρ_int : Integrable ρ volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρc
  have hmeas : ∀ x : E, AEStronglyMeasurable (fun s ↦ mollifyField n (v s) x) μI := fun x ↦ by
    have hsm : StronglyMeasurable (fun z : E ↦ x - z) :=
      (continuous_const.sub continuous_id).stronglyMeasurable
    set R : ℝ := ‖x‖ + (mollifierBump (X := E) n).rOut
    have hR0 : 0 ≤ R := add_nonneg (norm_nonneg x) (mollifierBump (X := E) n).rOut_pos.le
    let sf := hsm.approxBounded R
    have hsf_meas : ∀ m, AEStronglyMeasurable
        (fun s ↦ ∑ y ∈ (sf m).range, (∫ z in sf m ⁻¹' {y}, ρ z) • v s y) μI := fun m ↦ by
      have hm := Finset.aestronglyMeasurable_sum (sf m).range fun y _ ↦
        (hv.aestronglyMeasurable y).const_smul (∫ z in sf m ⁻¹' {y}, ρ z)
      exact hm.congr (Eventually.of_forall fun s ↦ by simp [Finset.sum_apply])
    refine aestronglyMeasurable_of_tendsto_ae atTop hsf_meas ?_
    filter_upwards [hv.ae_nonneg, hv.ae_lipschitz] with s hL0 hlip
    obtain ⟨_, hv_cont, hv_lin⟩ := lipschitz_and_linear_growth_of_norm_sub_le hL0 hlip
    have hsf_eq : ∀ m, (∑ y ∈ (sf m).range, (∫ z in sf m ⁻¹' {y}, ρ z) • v s y) =
        ∫ z : E, ρ z • v s (sf m z) := fun m ↦ by
      have hpart : ∀ z : E, ρ z • v s (sf m z) =
          ∑ y ∈ (sf m).range, (sf m ⁻¹' {y}).indicator (fun z' ↦ ρ z' • v s y) z := fun z ↦ by
        classical
        simp only [Set.indicator, mem_preimage, mem_singleton_iff]
        exact (Finset.sum_ite_eq_of_mem (sf m).range (sf m z) (fun y ↦ ρ z • v s y)
          (SimpleFunc.mem_range_self (sf m) z)).symm
      have hi_ind : ∀ y ∈ (sf m).range,
          Integrable ((sf m ⁻¹' {y}).indicator (fun z' ↦ ρ z' • v s y)) volume :=
        fun y _ ↦ (hρ_int.smul_const (v s y)).indicator ((sf m).measurableSet_fiber y)
      rw [integral_congr_ae (Eventually.of_forall hpart), integral_finsetSum _ hi_ind]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [integral_indicator ((sf m).measurableSet_fiber y), integral_smul_const]
    simp_rw [hsf_eq, mollifyField, convolution_def, ContinuousLinearMap.lsmul_apply]
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ |ρ z| * (‖v s 0‖ + L s * R))
      (fun m ↦ hρ_cd.continuous.aestronglyMeasurable.smul
        (hv_cont.comp_aestronglyMeasurable (sf m).aestronglyMeasurable))
      (hρ_int.norm.mul_const _)
      (fun m ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun z ↦ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((hv_lin _).trans (add_le_add_right
          (mul_le_mul_of_nonneg_left (hsm.norm_approxBounded_le hR0 m z) hL0) _)) (abs_nonneg _)
    · by_cases hz : ρ z = 0
      · change Tendsto (fun m ↦ ρ z • v s (sf m z)) atTop (𝓝 (ρ z • v s (x - z)))
        simp [hz]
      · have hz_ball : ‖z‖ ≤ (mollifierBump (X := E) n).rOut := by
          have hmem : z ∈ Function.support ρ := hz
          rw [(mollifierBump (X := E) n).support_normed_eq, mem_ball, dist_zero_right] at hmem
          exact hmem.le
        have hxz : ‖x - z‖ ≤ R := (norm_sub_le x z).trans (add_le_add_right hz_ball ‖x‖)
        exact ((hv_cont.tendsto _).comp (hsm.tendsto_approxBounded_of_norm_le hxz)).const_smul (ρ z)
  have hint0 : IntegrableOn (fun s ↦ mollifyField n (v s) 0) (Icc a b) := by
    refine Integrable.mono' (hv.integrableOn_zero.norm.add
        (hv.integrableOn_bound.mul_const ((n : ℝ) + 1)⁻¹)) (hmeas 0) ?_
    filter_upwards [hv.ae_nonneg, hv.ae_lipschitz] with s hL0 hlip
    calc ‖mollifyField n (v s) 0‖
        ≤ ‖v s 0‖ + ‖mollifyField n (v s) 0 - v s 0‖ := norm_le_insert' _ _
      _ ≤ ‖v s 0‖ + L s * ((n : ℝ) + 1)⁻¹ := by
          gcongr
          rw [mul_comm]
          exact norm_mollifyField_sub_le n hL0 hlip 0
  refine ⟨hv.le, hv.integrableOn_bound, hv.ae_nonneg, hmeas, hint0, ?_⟩
  filter_upwards [hv.ae_nonneg, hv.ae_lipschitz] with s hL0 hlip x y
  obtain ⟨_, hv_cont, _⟩ := lipschitz_and_linear_growth_of_norm_sub_le hL0 hlip
  have hm_diff : Differentiable ℝ (mollifyField n (v s)) :=
    (contDiff_mollifyField n hv_cont.locallyIntegrable).differentiable (by simp)
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hm_diff z)
    (fun z _ ↦ norm_fderiv_mollifyField_le n hL0 hlip z) trivial trivial

private lemma aestronglyMeasurable_fderiv_mollifyField {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}
    (hv : ODE.IsCaratheodoryLipschitzOn v a b L) (n : ℕ) {γ : ℝ → E}
    (hγ : ContinuousOn γ (Icc a b)) :
    AEStronglyMeasurable (fun s ↦ fderiv ℝ (mollifyField n (v s)) (γ s))
      (volume.restrict (Icc a b)) := by
  let hv_n := isCaratheodoryLipschitzOn_mollifyField hv n
  set bE := stdOrthonormalBasis ℝ E
  let dq (m : ℕ) (s : ℝ) (i : Fin (Module.finrank ℝ E)) : E :=
    ((m : ℝ) + 1) •
      (mollifyField n (v s) (γ s + ((m : ℝ) + 1)⁻¹ • bE i) - mollifyField n (v s) (γ s))
  let approxCLM (m : ℕ) (s : ℝ) : E →L[ℝ] E :=
    ∑ i, (innerSL ℝ (bE i)).smulRight (dq m s i)
  have hdq_meas : ∀ m, AEStronglyMeasurable (approxCLM m) (volume.restrict (Icc a b)) := fun m ↦ by
    have hm := Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      (f := fun i s ↦ (innerSL ℝ (bE i)).smulRight (dq m s i)) fun i _ ↦ by
        have h1 : AEStronglyMeasurable
            (fun s ↦ mollifyField n (v s) (γ s + ((m : ℝ) + 1)⁻¹ • bE i))
            (volume.restrict (Icc a b)) :=
          (hv_n.integrableOn_comp (hγ.add
            (continuousOn_const (c := ((m : ℝ) + 1)⁻¹ • bE i)))).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun s ↦ mollifyField n (v s) (γ s))
            (volume.restrict (Icc a b)) :=
          (hv_n.integrableOn_comp hγ).aestronglyMeasurable
        exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (innerSL ℝ (bE i))).continuous
          |>.comp_aestronglyMeasurable ((h1.sub h2).const_smul ((m : ℝ) + 1))
    exact hm.congr (Eventually.of_forall fun s ↦ by simp [approxCLM, Finset.sum_apply])
  refine aestronglyMeasurable_of_tendsto_ae atTop hdq_meas ?_
  filter_upwards [hv.ae_nonneg, hv.ae_lipschitz] with s hL0 hlip
  obtain ⟨_, hv_cont, _⟩ := lipschitz_and_linear_growth_of_norm_sub_le hL0 hlip
  set T := fderiv ℝ (mollifyField n (v s)) (γ s)
  have hT_eq : (∑ i, (innerSL ℝ (bE i)).smulRight (T (bE i))) = T := by
    ext u
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    conv_rhs => rw [← bE.sum_repr u, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bE.repr_apply_apply, map_smul]
  rw [← hT_eq]
  refine tendsto_finsetSum _ fun i _ ↦
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (innerSL ℝ (bE i))).continuous.tendsto _).comp ?_
  have hd : HasFDerivAt (mollifyField n (v s)) T (γ s + (0 : ℝ) • bE i) := by
    simpa only [zero_smul, add_zero] using
      ((contDiff_mollifyField n hv_cont.locallyIntegrable).differentiable
        (by simp) (γ s)).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ ↦ γ s + r • bE i) (bE i) 0 := by
    simpa only [one_smul, zero_add, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (bE i)).const_add (γ s)
  have hderiv : HasDerivAt (fun r : ℝ ↦ mollifyField n (v s) (γ s + r • bE i)) (T (bE i)) 0 :=
    hd.comp_hasDerivAt 0 hline
  have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun m ↦ inv_ne_zero (by positivity))
  simpa only [dq, slope_def_module, zero_smul, zero_add, add_zero, sub_zero, inv_inv,
    Function.comp_def] using hderiv.tendsto_slope_zero.comp hinv

section JacobiDetConstancy

open scoped Matrix.Norms.Operator

private lemma det_eq_one_of_variational_ode
    {v : ℝ → E → E} {a t : ℝ} (hat : a ≤ t) {n : ℕ} {γ : ℝ → E}
    {D J_curve : ℝ → E →L[ℝ] E}
    (hJ_init : J_curve a = ContinuousLinearMap.id ℝ E)
    (hJ_ac : AbsolutelyContinuousOnInterval J_curve a t)
    (hJ_deriv : ∀ᵐ s ∂volume.restrict (Icc a t), HasDerivAt J_curve ((D s).comp (J_curve s)) s)
    (hD_def : ∀ s, D s = fderiv ℝ (mollifyField n (v s)) (γ s))
    (hdiv_sub : ∀ᵐ s ∂volume.restrict (Icc a t), IsSolenoidalOn volume ⊤ (v s)) :
    LinearMap.det (J_curve t : E →ₗ[ℝ] E) = 1 := by
  set dE := Module.finrank ℝ E
  set bE := stdOrthonormalBasis ℝ E
  let toMatL : (E →L[ℝ] E) →ₗ[ℝ] Matrix (Fin dE) (Fin dE) ℝ :=
    (LinearMap.toMatrix bE.toBasis bE.toBasis).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  let toMat : (E →L[ℝ] E) →L[ℝ] Matrix (Fin dE) (Fin dE) ℝ :=
    ⟨toMatL, toMatL.continuous_of_finiteDimensional⟩
  let X_mat : ℝ → Matrix (Fin dE) (Fin dE) ℝ := fun s ↦ toMat (J_curve s)
  let A_mat : ℝ → Matrix (Fin dE) (Fin dE) ℝ := fun s ↦ toMat (D s)
  have hX_ac : AbsolutelyContinuousOnInterval X_mat a t :=
    hJ_ac.comp_of_contDiffAt fun _ _ ↦ toMat.contDiff.contDiffAt
  have hdet_ac : AbsolutelyContinuousOnInterval (fun s ↦ (X_mat s).det) a t :=
    hX_ac.comp_of_contDiffAt fun _ _ ↦ Matrix.contDiff_det.contDiffAt
  have hdet_deriv : ∀ᵐ s ∂volume.restrict (Icc a t),
      HasDerivAt (fun τ ↦ (X_mat τ).det) 0 s := by
    filter_upwards [hJ_deriv, hdiv_sub] with s hsJ hs_div
    have hsX : HasDerivAt X_mat (A_mat s * X_mat s) s := by
      have hcomp : toMat ((D s).comp (J_curve s)) = A_mat s * X_mat s :=
        LinearMap.toMatrix_comp bE.toBasis bE.toBasis bE.toBasis (D s : E →ₗ[ℝ] E)
          (J_curve s : E →ₗ[ℝ] E)
      have hstep : HasDerivAt X_mat (toMat ((D s).comp (J_curve s))) s :=
        toMat.hasFDerivAt.comp_hasDerivAt s hsJ
      rwa [hcomp] at hstep
    have htr : (A_mat s).trace = 0 := by
      have h1 : (A_mat s).trace = LinearMap.trace ℝ E (D s : E →ₗ[ℝ] E) :=
        (LinearMap.trace_eq_matrix_trace ℝ bE.toBasis (D s : E →ₗ[ℝ] E)).symm
      rw [h1, hD_def s, ← pointwiseDiv_apply]
      exact pointwiseDiv_mollifyField_eq_zero n hs_div (γ s)
    simpa only [htr, zero_mul] using Matrix.hasDerivAt_det_of_mul_left hsX
  have hdet_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hat (integrableOn_zero (μ := volume))).mp ⟨hdet_ac, hdet_deriv⟩ t ⟨hat, le_rfl⟩
  have hXa : (X_mat a).det = 1 := by
    change (LinearMap.toMatrix bE.toBasis bE.toBasis (J_curve a : E →ₗ[ℝ] E)).det = 1
    rw [hJ_init, ContinuousLinearMap.coe_id, LinearMap.toMatrix_id, Matrix.det_one]
  rw [← LinearMap.det_toMatrix bE.toBasis]
  change (X_mat t).det = 1
  simpa only [hXa, intervalIntegral.integral_zero, add_zero] using hdet_eq

end JacobiDetConstancy

private lemma exists_hasFDerivAt_and_det_eq_one_mollifiedFlow
    {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}
    (hv : IsIncompressibleCaratheodoryOn v a b L) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    ∃ J : E →L[ℝ] E,
      HasFDerivAt (caratheodoryFlowEquiv (isCaratheodoryLipschitzOn_mollifyField
        hv.toCaratheodory n) ht) J x ∧
      LinearMap.det (J : E →ₗ[ℝ] E) = 1 := by
  let v_n : ℝ → E → E := fun s y ↦ mollifyField n (v s) y
  let hv_sub := (hv.mono ht.1 (Icc_subset_Icc_right ht.2)).toCaratheodory
  let hv_n_full := isCaratheodoryLipschitzOn_mollifyField hv.toCaratheodory n
  let hv_n : ODE.IsCaratheodoryLipschitzOn v_n a t L :=
    isCaratheodoryLipschitzOn_mono hv_n_full ht.1 (Icc_subset_Icc_right ht.2)
  let γ : ℝ → E := hv_n.forwardSol x
  have hγ_cont : ContinuousOn γ (Icc a t) := hv_n.continuousOn_forwardSol x
  let D : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ (v_n s) (γ s)
  have hD_meas : AEStronglyMeasurable D (volume.restrict (Icc a t)) :=
    aestronglyMeasurable_fderiv_mollifyField hv_sub n hγ_cont
  have hD_le : ∀ᵐ s ∂volume.restrict (Icc a t), ‖D s‖ ≤ L s := by
    filter_upwards [hv_sub.ae_nonneg, hv_sub.ae_lipschitz] with s hL0 hlip
    exact norm_fderiv_mollifyField_le n hL0 hlip (γ s)
  let A_op : ℝ → (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := fun s ↦ ContinuousLinearMap.compL ℝ E E E (D s)
  have hA_meas : AEStronglyMeasurable A_op (volume.restrict (Icc a t)) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous.comp_aestronglyMeasurable hD_meas
  have hA_le : ∀ᵐ s ∂volume.restrict (Icc a t), ‖A_op s‖ ≤ L s := by
    filter_upwards [hD_le] with s hs
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (D s)).trans hs) fun T ↦ ?_
    exact ((D s).opNorm_comp_le T).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg T))
  have hA_int : IntegrableOn (fun s ↦ ‖A_op s‖) (Icc a t) :=
    Integrable.mono' hv_sub.integrableOn_bound hA_meas.norm
      (hA_le.mono fun s hs ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le hs)
  have hlin0 := ODE.isCaratheodoryLipschitzOn_linear ht.1 hA_meas hA_int
    (integrableOn_zero (μ := volume))
  have hlin : ODE.IsCaratheodoryLipschitzOn (fun s (T : E →L[ℝ] E) ↦ (D s).comp T) a t
      (fun s ↦ ‖A_op s‖) := by
    simpa only [A_op, ContinuousLinearMap.compL_apply, add_zero] using hlin0
  let J_curve : ℝ → E →L[ℝ] E := hlin.forwardSol (ContinuousLinearMap.id ℝ E)
  refine ⟨J_curve t, ?_, det_eq_one_of_variational_ode ht.1
    (hlin.forwardSol_initial _) (hlin.absolutelyContinuousOnInterval_forwardSol _)
    (hlin.ae_hasDerivAt_forwardSol _) (fun _ ↦ rfl)
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2)
      hv.ae_isSolenoidalOn)⟩
  -- Fréchet differentiability of the mollified flow at time `t`
  have hflow_eq : ∀ y : E, caratheodoryFlowEquiv hv_n_full ht y = hv_n.forwardSol y t :=
    fun _ ↦ rfl
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set M : ℝ := Real.exp (∫ s in a..t, L s)
  have hL_iv : IntervalIntegrable L volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hv_sub.integrableOn_bound
  set C_L : ℝ := ∫ s in a..t, L s
  have hCL_nonneg : 0 ≤ C_L :=
    intervalIntegral.integral_nonneg_of_ae_restrict ht.1 hv_sub.ae_nonneg
  set K_n : ℝ := mollifierSecondBound E n * C_L * M ^ 3
  have hK_nonneg : 0 ≤ K_n := mul_nonneg
    (mul_nonneg (mollifierSecondBound_nonneg (E := E) n) hCL_nonneg)
    (pow_nonneg (Real.exp_nonneg _) 3)
  have hbound_h : ∀ d : E,
      ‖caratheodoryFlowEquiv hv_n_full ht (x + d) -
        caratheodoryFlowEquiv hv_n_full ht x - J_curve t d‖ ≤ K_n * ‖d‖ ^ 2 := fun d ↦ by
    rw [hflow_eq (x + d), hflow_eq x]
    let γ_d : ℝ → E := hv_n.forwardSol (x + d)
    let δ : ℝ → E := fun s ↦ γ_d s - γ s - J_curve s d
    have hδ_cont : ContinuousOn δ (Icc a t) :=
      ((hv_n.continuousOn_forwardSol (x + d)).sub hγ_cont).sub
        ((ContinuousLinearMap.apply ℝ E d).continuous.comp_continuousOn
          (hlin.continuousOn_forwardSol _))
    have hΔ_le : ∀ s ∈ Icc a t, ‖γ_d s - γ s‖ ≤ M * ‖d‖ := fun s hs ↦ by
      have hlip_s := (lipschitzWith_caratheodoryFlowEquiv hv_n hs).dist_le_mul (x + d) x
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
        Real.coe_toNNReal _ (Real.exp_nonneg _), caratheodoryFlowEquiv_apply,
        caratheodoryFlowEquiv_apply] at hlip_s
      exact hlip_s.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (integral_bound_le_of_mem_Icc hv_n hs)) (norm_nonneg d))
    have hint_d : IntegrableOn (fun τ ↦ v_n τ (γ_d τ)) (Icc a t) :=
      hv_n.integrableOn_comp (hv_n.continuousOn_forwardSol (x + d))
    have hint_x : IntegrableOn (fun τ ↦ v_n τ (γ τ)) (Icc a t) :=
      hv_n.integrableOn_comp hγ_cont
    have hint_J : IntegrableOn (fun τ ↦ D τ (J_curve τ d)) (Icc a t) :=
      (ContinuousLinearMap.apply ℝ E d).integrable_comp
        (hlin.integrableOn_comp (hlin.continuousOn_forwardSol _))
    have hL_δ_int : IntegrableOn (fun τ ↦ L τ * ‖δ τ‖) (Icc a t) := by
      obtain ⟨B_δ, hB_δ⟩ := isCompact_Icc.exists_bound_of_continuousOn hδ_cont.norm
      refine (hv_sub.integrableOn_bound.norm.mul_const (max B_δ 0)).mono'
        (hv_sub.integrableOn_bound.aestronglyMeasurable.mul
          (hδ_cont.norm.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hB_δ τ hτ).trans (le_max_left B_δ 0)) (norm_nonneg _)
    have hδ_int_eq : ∀ s ∈ Icc a t,
        δ s = ∫ τ in a..s, (v_n τ (γ_d τ) - v_n τ (γ τ) - D τ (J_curve τ d)) := fun s hs ↦ by
      have hsub_at : Icc a s ⊆ Icc a t := Icc_subset_Icc_right hs.2
      have hi_d : IntervalIntegrable (fun τ ↦ v_n τ (γ_d τ)) volume a s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hint_d.mono_set hsub_at)
      have hi_x : IntervalIntegrable (fun τ ↦ v_n τ (γ τ)) volume a s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hint_x.mono_set hsub_at)
      have hi_J : IntervalIntegrable (fun τ ↦ D τ (J_curve τ d)) volume a s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hint_J.mono_set hsub_at)
      have hJ_s : J_curve s d = d + ∫ τ in a..s, D τ (J_curve τ d) := by
        have h1 := congrArg (fun T : E →L[ℝ] E ↦ T d)
          (hlin.forwardSol_eq_add_intervalIntegral (ContinuousLinearMap.id ℝ E) s hs)
        have hi_lin : IntervalIntegrable (fun τ ↦ (D τ).comp (J_curve τ)) volume a s :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            ((hlin.integrableOn_comp (hlin.continuousOn_forwardSol _)).mono_set hsub_at)
        have hcomm := (ContinuousLinearMap.apply ℝ E d).intervalIntegral_comp_comm hi_lin
        simpa only [add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] using
          h1.trans (congrArg (d + ·) hcomm.symm)
      have h1 : γ_d s = (x + d) + ∫ τ in a..s, v_n τ (γ_d τ) :=
        hv_n.forwardSol_eq_add_intervalIntegral (x + d) s hs
      have h2 : γ s = x + ∫ τ in a..s, v_n τ (γ τ) :=
        hv_n.forwardSol_eq_add_intervalIntegral x s hs
      change γ_d s - γ s - J_curve s d = _
      rw [h1, h2, hJ_s,
        show ((x + d) + ∫ τ in a..s, v_n τ (γ_d τ)) - (x + ∫ τ in a..s, v_n τ (γ τ)) -
            (d + ∫ τ in a..s, D τ (J_curve τ d)) =
          ((∫ τ in a..s, v_n τ (γ_d τ)) - ∫ τ in a..s, v_n τ (γ τ)) -
            ∫ τ in a..s, D τ (J_curve τ d) by abel,
        ← intervalIntegral.integral_sub hi_d hi_x,
        ← intervalIntegral.integral_sub (hi_d.sub hi_x) hi_J]
    set C_rem : ℝ := mollifierSecondBound E n * (M * ‖d‖) ^ 2 * C_L
    have hδ_gron : ∀ s ∈ Icc a t,
        ‖δ s‖ ≤ C_rem + ∫ τ in a..s, L τ * ‖δ τ‖ := fun s hs ↦ by
      have hsub_at : Icc a s ⊆ Icc a t := Icc_subset_Icc_right hs.2
      rw [hδ_int_eq s hs]
      have hi1 : IntervalIntegrable (fun τ ↦ L τ * ‖δ τ‖) volume a s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hL_δ_int.mono_set hsub_at)
      have hi2 : IntervalIntegrable
          (fun τ ↦ mollifierSecondBound E n * (M * ‖d‖) ^ 2 * L τ) volume a s :=
        (hL_iv.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le ht.1]; exact hsub_at)).const_mul _
      have hi_rhs : IntervalIntegrable
          (fun τ ↦ L τ * ‖δ τ‖ + mollifierSecondBound E n * L τ * (M * ‖d‖) ^ 2) volume a s :=
        hi1.add (hi2.congr fun τ _ ↦ by ring)
      have hae_le : ∀ᵐ τ ∂volume, τ ∈ Ioc a s →
          ‖v_n τ (γ_d τ) - v_n τ (γ τ) - D τ (J_curve τ d)‖ ≤
            L τ * ‖δ τ‖ + mollifierSecondBound E n * L τ * (M * ‖d‖) ^ 2 := by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv_sub.ae_nonneg,
          (ae_restrict_iff' measurableSet_Icc).mp hv_sub.ae_lipschitz] with τ hL0 hlip hτ
        have hτ_at : τ ∈ Icc a t := ⟨hτ.1.le, hτ.2.trans hs.2⟩
        have hsplit : v_n τ (γ_d τ) - v_n τ (γ τ) - D τ (J_curve τ d) =
            D τ (δ τ) + (v_n τ (γ τ + (γ_d τ - γ τ)) - v_n τ (γ τ) - D τ (γ_d τ - γ τ)) := by
          simp only [δ, map_sub, add_sub_cancel]
          abel
        rw [hsplit]
        have h1 : ‖D τ (δ τ)‖ ≤ L τ * ‖δ τ‖ :=
          ((D τ).le_opNorm (δ τ)).trans (mul_le_mul_of_nonneg_right
            (norm_fderiv_mollifyField_le n (hL0 hτ_at) (hlip hτ_at) (γ τ)) (norm_nonneg _))
        have h2 : ‖v_n τ (γ τ + (γ_d τ - γ τ)) - v_n τ (γ τ) - D τ (γ_d τ - γ τ)‖ ≤
            mollifierSecondBound E n * L τ * (M * ‖d‖) ^ 2 := by
          refine (norm_mollifyField_taylor_le n (hL0 hτ_at) (hlip hτ_at)
            (γ τ) (γ_d τ - γ τ)).trans ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hΔ_le τ hτ_at) 2)
            (mul_nonneg (mollifierSecondBound_nonneg (E := E) n) (hL0 hτ_at))
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      refine (intervalIntegral.norm_integral_le_of_norm_le hs.1 hae_le hi_rhs).trans ?_
      have hrew : (∫ τ in a..s, (L τ * ‖δ τ‖ +
          mollifierSecondBound E n * L τ * (M * ‖d‖) ^ 2)) =
          (∫ τ in a..s, L τ * ‖δ τ‖) +
          (mollifierSecondBound E n * (M * ‖d‖) ^ 2) * ∫ τ in a..s, L τ := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
        exact intervalIntegral.integral_congr fun τ _ ↦ by ring
      rw [hrew, add_comm]
      have hmono : (∫ τ in a..s, L τ) ≤ C_L :=
        intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hv_sub.ae_nonneg) hL_iv
      have hrem : (mollifierSecondBound E n * (M * ‖d‖) ^ 2) * (∫ τ in a..s, L τ) ≤ C_rem :=
        mul_le_mul_of_nonneg_left hmono
          (mul_nonneg (mollifierSecondBound_nonneg (E := E) n) (sq_nonneg _))
      linarith
    have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hδ_cont.norm
      hv_sub.integrableOn_bound hv_sub.ae_nonneg hδ_gron t ⟨ht.1, le_rfl⟩
    exact hres.trans (le_of_eq (by simp only [C_rem, K_n, M, C_L]; ring))
  have hbigO : (fun d : E ↦ caratheodoryFlowEquiv hv_n_full ht (x + d) -
      caratheodoryFlowEquiv hv_n_full ht x - J_curve t d) =O[𝓝 0] fun d : E ↦ ‖d‖ ^ 2 :=
    Asymptotics.IsBigO.of_bound K_n (Eventually.of_forall fun d ↦ by
      simpa only [Real.norm_of_nonneg (sq_nonneg ‖d‖)] using hbound_h d)
  exact hbigO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (by omega))

private lemma measurePreserving_mollifiedFlow {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}
    (hv : IsIncompressibleCaratheodoryOn v a b L) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    MeasurePreserving
      (caratheodoryFlowEquiv (isCaratheodoryLipschitzOn_mollifyField hv.toCaratheodory n) ht)
      volume volume := by
  let hv_n := isCaratheodoryLipschitzOn_mollifyField hv.toCaratheodory n
  set Φ_n := caratheodoryFlowEquiv hv_n ht
  have hΦ_meas : Measurable Φ_n :=
    (lipschitzWith_caratheodoryFlowEquiv hv_n ht).continuous.measurable
  choose J hJ_deriv hJ_det using exists_hasFDerivAt_and_det_eq_one_mollifiedFlow hv n ht
  have hjac := map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure E))
    (s := univ) nullMeasurableSet_univ (f := Φ_n) (f' := J)
    (fun x _ ↦ (hJ_deriv x).hasFDerivWithinAt) Φ_n.injective.injOn
  have hdens : (fun x : E ↦ ENNReal.ofReal |LinearMap.det (J x : E →ₗ[ℝ] E)|) = 1 := by
    ext x; rw [Pi.one_apply, hJ_det x, abs_one, ENNReal.ofReal_one]
  rw [Measure.restrict_univ, hdens, withDensity_one, image_univ_of_surjective Φ_n.surjective,
    Measure.restrict_univ] at hjac
  exact ⟨hΦ_meas, hjac⟩

/-- **Liouville Measure Preservation Theorem** ( (b)).
For any incompressible $L^1$-Carathéodory–Lipschitz velocity field `v` on `[a, b]` and every
`t ∈ [a, b]`, the Carathéodory characteristic flow `hv.flowEquiv ht` preserves Lebesgue measure
on `E`. -/
theorem IsIncompressibleCaratheodoryOn.measurePreserving_flowEquiv
    {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}
    (hv : IsIncompressibleCaratheodoryOn v a b L) {t : ℝ} (ht : t ∈ Icc a b) :
    MeasurePreserving (hv.flowEquiv ht) volume volume := by
  set Φ := hv.flowEquiv ht
  let Φ_homeo : E ≃ₜ E :=
    { toEquiv := Φ
      continuous_toFun := (hv.lipschitzWith_flowEquiv ht).continuous
      continuous_invFun := (hv.lipschitzWith_flowEquiv_symm ht).continuous }
  refine ⟨Φ_homeo.continuous.measurable, ?_⟩
  have hreg_map : (Measure.map Φ (volume : Measure E)).Regular :=
    Measure.Regular.map Φ_homeo
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
  have hmap_g := integral_map (μ := (volume : Measure E)) (φ := Φ)
    (hv.lipschitzWith_flowEquiv ht).continuous.aemeasurable (f := fun y ↦ g y)
    g.continuous.aestronglyMeasurable
  rw [hmap_g]
  let hv_sub := (hv.mono ht.1 (Icc_subset_Icc_right ht.2)).toCaratheodory
  let hv_n_seq (n : ℕ) := isCaratheodoryLipschitzOn_mollifyField hv.toCaratheodory n
  let Φ_n (n : ℕ) : E ≃ E := caratheodoryFlowEquiv (hv_n_seq n) ht
  set C_L : ℝ := ∫ s in a..t, L s
  set M : ℝ := Real.exp C_L
  have hCL_nonneg : 0 ≤ C_L :=
    intervalIntegral.integral_nonneg_of_ae_restrict ht.1 hv_sub.ae_nonneg
  have hL_iv : IntervalIntegrable L volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hv_sub.integrableOn_bound
  -- Uniform forward convergence `‖Φ_n n x - Φ x‖ ≤ (n + 1)⁻¹ * C_L * M`
  have hfwd_err : ∀ (n : ℕ) (x : E),
      ‖Φ_n n x - Φ x‖ ≤ ((n : ℝ) + 1)⁻¹ * C_L * M := fun n x ↦ by
    let hv_n_t := isCaratheodoryLipschitzOn_mono (hv_n_seq n) ht.1 (Icc_subset_Icc_right ht.2)
    change ‖hv_n_t.forwardSol x t - hv_sub.forwardSol x t‖ ≤ _
    have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral hv_n_t
      (hv_n_t.continuousOn_forwardSol x) (hv_sub.continuousOn_forwardSol x)
      (hv_sub.integrableOn_comp (hv_sub.continuousOn_forwardSol x))
      (fun r hr ↦ by
        rw [hv_n_t.forwardSol_initial]; exact hv_n_t.forwardSol_eq_add_intervalIntegral x r hr)
      (fun r hr ↦ by
        rw [hv_sub.forwardSol_initial]; exact hv_sub.forwardSol_eq_add_intervalIntegral x r hr)
      t ⟨ht.1, le_rfl⟩
    rw [hv_n_t.forwardSol_initial, hv_sub.forwardSol_initial, sub_self, norm_zero, zero_add] at hbnd
    refine hbnd.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    have hae : ∀ᵐ s ∂volume.restrict (Icc a t),
        ‖mollifyField n (v s) (hv_sub.forwardSol x s) - v s (hv_sub.forwardSol x s)‖ ≤
          ((n : ℝ) + 1)⁻¹ * L s := by
      filter_upwards [hv_sub.ae_nonneg, hv_sub.ae_lipschitz] with s hL0 hlip
      exact norm_mollifyField_sub_le n hL0 hlip _
    have hi_diff : IntervalIntegrable
        (fun s ↦ ‖mollifyField n (v s) (hv_sub.forwardSol x s) - v s (hv_sub.forwardSol x s)‖)
        volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((hv_n_t.integrableOn_comp (hv_sub.continuousOn_forwardSol x)).sub
          (hv_sub.integrableOn_comp (hv_sub.continuousOn_forwardSol x))).norm)
    simpa only [intervalIntegral.integral_const_mul] using
      intervalIntegral.integral_mono_ae_restrict ht.1 hi_diff (hL_iv.const_mul _) hae
  -- Uniform backward bound `‖(Φ_n n).symm y - Φ.symm y‖ ≤ C_L * M`
  have hbwd_err : ∀ (n : ℕ) (y : E),
      ‖(Φ_n n).symm y - Φ.symm y‖ ≤ C_L * M := fun n y ↦ by
    let hv_n_t := isCaratheodoryLipschitzOn_mono (hv_n_seq n) ht.1 (Icc_subset_Icc_right ht.2)
    change ‖hv_n_t.backwardSol y a - hv_sub.backwardSol y a‖ ≤ _
    have hbnd := ODE.norm_sub_le_of_eq_sub_intervalIntegral hv_n_t
      (hv_n_t.continuousOn_backwardSol y) (hv_sub.continuousOn_backwardSol y)
      (hv_sub.integrableOn_comp (hv_sub.continuousOn_backwardSol y))
      (fun r hr ↦ by
        rw [hv_n_t.backwardSol_terminal]; exact hv_n_t.backwardSol_eq_sub_intervalIntegral y r hr)
      (fun r hr ↦ by
        rw [hv_sub.backwardSol_terminal]; exact hv_sub.backwardSol_eq_sub_intervalIntegral y r hr)
      a ⟨le_rfl, ht.1⟩
    rw [hv_n_t.backwardSol_terminal, hv_sub.backwardSol_terminal, sub_self, norm_zero,
      zero_add] at hbnd
    refine hbnd.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    have hae : ∀ᵐ s ∂volume.restrict (Icc a t),
        ‖mollifyField n (v s) (hv_sub.backwardSol y s) - v s (hv_sub.backwardSol y s)‖ ≤ L s := by
      filter_upwards [hv_sub.ae_nonneg, hv_sub.ae_lipschitz] with s hL0 hlip
      have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact (norm_mollifyField_sub_le n hL0 hlip _).trans
        ((mul_le_mul_of_nonneg_right h1 hL0).trans_eq (one_mul _))
    have hi_diff : IntervalIntegrable
        (fun s ↦ ‖mollifyField n (v s) (hv_sub.backwardSol y s) - v s (hv_sub.backwardSol y s)‖)
        volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((hv_n_t.integrableOn_comp (hv_sub.continuousOn_backwardSol y)).sub
          (hv_sub.integrableOn_comp (hv_sub.continuousOn_backwardSol y))).norm)
    exact intervalIntegral.integral_mono_ae_restrict ht.1 hi_diff hL_iv hae
  -- Uniform compact support of `x ↦ g (Φ_n n x)`
  obtain ⟨R_g, hR_g⟩ := g.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
  set R_all : ℝ := ‖Φ.symm 0‖ + M * max R_g 0 + C_L * M
  obtain ⟨B_g, hB_g⟩ := g.hasCompactSupport.exists_bound_of_continuous g.continuous
  have hB0 : 0 ≤ B_g := (norm_nonneg (g 0)).trans (hB_g 0)
  have hsupp_n : ∀ (n : ℕ) (x : E), g (Φ_n n x) ≠ 0 → x ∈ closedBall (0 : E) R_all :=
    fun n x hgx ↦ by
      have hy_ball : Φ_n n x ∈ closedBall (0 : E) R_g := hR_g (subset_tsupport _ hgx)
      rw [mem_closedBall_zero_iff] at hy_ball ⊢
      have hx_eq : x = (Φ_n n).symm (Φ_n n x) := ((Φ_n n).symm_apply_apply x).symm
      have hsymm_lip : ‖Φ.symm (Φ_n n x) - Φ.symm 0‖ ≤ M * ‖Φ_n n x‖ := by
        simpa only [Φ, C_L, M, dist_eq_norm, sub_zero,
          Real.coe_toNNReal _ (Real.exp_nonneg _)] using
          (hv.lipschitzWith_flowEquiv_symm ht).dist_le_mul (Φ_n n x) 0
      calc ‖x‖ = ‖(Φ_n n).symm (Φ_n n x)‖ := congrArg norm hx_eq
        _ ≤ ‖Φ.symm (Φ_n n x)‖ + ‖(Φ_n n).symm (Φ_n n x) - Φ.symm (Φ_n n x)‖ :=
            norm_le_insert' _ _
        _ ≤ (‖Φ.symm 0‖ + ‖Φ.symm (Φ_n n x) - Φ.symm 0‖) + C_L * M :=
            add_le_add (norm_le_insert' _ _) (hbwd_err n (Φ_n n x))
        _ ≤ (‖Φ.symm 0‖ + M * ‖Φ_n n x‖) + C_L * M := by gcongr
        _ ≤ ‖Φ.symm 0‖ + M * max R_g 0 + C_L * M := by
            gcongr; exact hy_ball.trans (le_max_left R_g 0)
  have hint_n_eq : ∀ n : ℕ, ∫ x : E, g (Φ_n n x) = ∫ x : E, g x := fun n ↦ by
    have hmp := measurePreserving_mollifiedFlow hv n ht
    have hm := integral_map (μ := (volume : Measure E)) (φ := Φ_n n)
      hmp.measurable.aemeasurable (f := fun y ↦ g y) g.continuous.aestronglyMeasurable
    rw [← hm, hmp.map_eq]
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ x : E, g (Φ_n n x)) atTop
      (𝓝 (∫ x : E, g (Φ x))) := by
    let dom : E → ℝ := (closedBall (0 : E) R_all).indicator fun _ ↦ B_g
    have hdom_int : Integrable dom volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine tendsto_integral_of_dominated_convergence dom
      (fun n ↦ (g.continuous.comp (lipschitzWith_caratheodoryFlowEquiv (hv_n_seq n)
        ht).continuous).aestronglyMeasurable)
      hdom_int (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · by_cases hgx : g (Φ_n n x) = 0
      · rw [hgx, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ hB0) x
      · dsimp only [dom]
        rw [indicator_of_mem (hsupp_n n x hgx)]
        exact hB_g (Φ_n n x)
    · refine (g.continuous.tendsto (Φ x)).comp (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hfwd_err n x) ?_
      simpa only [zero_mul, Function.comp_def] using
        ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const C_L).mul_const M
  exact tendsto_nhds_unique (htend_int.congr hint_n_eq) tendsto_const_nhds

/-- **Inverse Liouville Measure Preservation.** The inverse Carathéodory characteristic flow
`(hv.flowEquiv ht).symm` also preserves Lebesgue measure on `E`. -/
theorem IsIncompressibleCaratheodoryOn.measurePreserving_flowEquiv_symm
    {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}
    (hv : IsIncompressibleCaratheodoryOn v a b L) {t : ℝ} (ht : t ∈ Icc a b) :
    MeasurePreserving (hv.flowEquiv ht).symm volume volume := by
  let e : E ≃ᵐ E :=
    { toEquiv := hv.flowEquiv ht
      measurable_toFun := (hv.lipschitzWith_flowEquiv ht).continuous.measurable
      measurable_invFun := (hv.lipschitzWith_flowEquiv_symm ht).continuous.measurable }
  exact MeasurePreserving.symm e (hv.measurePreserving_flowEquiv ht)

end MollifiedFlowAndLiouville

end LiouvilleMeasurePreservation

/-! ### Non-vacuity and sharpness witnesses on $\mathbb{R}^2$ -/

section PlanarWitnesses

/-- **Non-vacuity witness ( (a))**: the planar Couette
shear velocity `(t, (x₀, x₁)) ↦ (x₁, 0)` on `ℝ² = EuclideanSpace ℝ (Fin 2)` satisfies
`IsIncompressibleCaratheodoryOn` on `[0, T]` (for every `0 ≤ T`) with constant Lipschitz weight
`L(t) = 1`. -/
theorem isIncompressibleCaratheodoryOn_planarShear {T : ℝ} (hT : 0 ≤ T) :
    IsIncompressibleCaratheodoryOn
      (fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ planarShearVelocity id x)
      0 T (fun _ ↦ (1 : ℝ)) := by
  refine ⟨⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ zero_le_one,
    fun x ↦ aestronglyMeasurable_const,
    by
      have h0 : planarShearVelocity id (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
        simp [planarShearVelocity_def]
      simpa only [h0] using integrableOn_zero (μ := volume),
    Eventually.of_forall fun _ x y ↦ ?_⟩,
    Eventually.of_forall fun _ ↦ isSolenoidalOn_planarShearVelocity contDiff_id ⊤⟩
  dsimp only
  rw [one_mul, planarShearVelocity_def, planarShearVelocity_def, id_eq, id_eq, ← sub_smul,
    norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, ← PiLp.sub_apply]
  exact PiLp.norm_apply_le (x - y) 1

/-- Explicit affine Couette shear formula for `flowEquiv` of `planarShearVelocity id` on `[0, T]`:
`(x₀, x₁) ↦ x + (t * x₁) • e₀ = (x₀ + t * x₁, x₁)`. -/
theorem flowEquiv_planarShear_apply {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (isIncompressibleCaratheodoryOn_planarShear hT).flowEquiv ht x =
      x + (t * x 1) • EuclideanSpace.single 0 (1 : ℝ) := by
  let hv := isIncompressibleCaratheodoryOn_planarShear hT
  rw [hv.flowEquiv_apply ht x]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ x + (s * x 1) • EuclideanSpace.single 0 (1 : ℝ)
  have hγ_cont : ContinuousOn γ (Icc 0 T) :=
    continuousOn_const.add
      ((continuousOn_id.mul continuousOn_const).smul continuousOn_const)
  have hsol : ∀ s ∈ Icc 0 T,
      γ s = x + ∫ τ in (0 : ℝ)..s, planarShearVelocity id (γ τ) := fun s _ ↦ by
    have h1 : ∀ τ : ℝ, planarShearVelocity id (γ τ) =
        x 1 • EuclideanSpace.single 0 (1 : ℝ) := fun τ ↦ by
      simp [γ, planarShearVelocity_def]
    simp_rw [h1]
    rw [intervalIntegral.integral_const, sub_zero, smul_smul]
  exact (hv.toCaratheodory.eqOn_forwardSol_of_eq_add_intervalIntegral hγ_cont hsol ht).symm

/-- First coordinate of the planar Couette shear flow: `x₀ + t * x₁`. -/
theorem flowEquiv_planarShear_apply_zero {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (isIncompressibleCaratheodoryOn_planarShear hT).flowEquiv ht x 0 = x 0 + t * x 1 := by
  rw [flowEquiv_planarShear_apply hT ht x]
  simp

/-- Second coordinate of the planar Couette shear flow: `x₁`. -/
theorem flowEquiv_planarShear_apply_one {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (isIncompressibleCaratheodoryOn_planarShear hT).flowEquiv ht x 1 = x 1 := by
  rw [flowEquiv_planarShear_apply hT ht x]
  simp

/-- **Divergence-free sharpness witness ( (b))**: the
smooth globally Lipschitz radial dilation velocity `(t, x) ↦ x` on `ℝ²` fails
`IsIncompressibleCaratheodoryOn` on every nontrivial interval `[a, b]` (`a < b`) and for every
weight `L`. -/
theorem not_isIncompressibleCaratheodoryOn_radialId {a b : ℝ} (hab : a < b) (L : ℝ → ℝ) :
    ¬ IsIncompressibleCaratheodoryOn
      (fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ x) a b L := by
  intro hv
  have hne : volume.restrict (Icc a b) ≠ 0 := by
    intro hzero
    have hpos : (0 : ℝ≥0∞) < volume (Icc a b) := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have heq : volume (Icc a b) = 0 := by
      simpa only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] using
        congrArg (fun μ : Measure ℝ ↦ μ (Icc a b)) hzero
    exact hpos.ne' heq
  have : NeZero (volume.restrict (Icc a b)) := ⟨hne⟩
  obtain ⟨t, ht⟩ := hv.ae_isSolenoidalOn.exists
  exact not_isSolenoidalOn_id_euclideanFinTwo (Ω := ⊤) univ_nonempty ht

/-- **Liouville sharpness witness ( (b))**: the
characteristic flow `x ↦ Real.exp t • x` of the radial velocity `v(t, x) = x` on `ℝ²` fails to
preserve Lebesgue measure whenever `t ≠ 0`. -/
theorem not_measurePreserving_radialExpFlow {t : ℝ} (ht : t ≠ 0) :
    ¬ MeasurePreserving
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp t • x) volume volume := by
  intro hmp
  let B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  have hB_pos : (volume : Measure (EuclideanSpace ℝ (Fin 2))) B ≠ 0 :=
    (measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
  have hB_top : (volume : Measure (EuclideanSpace ℝ (Fin 2))) B ≠ (⊤ : ℝ≥0∞) :=
    measure_closedBall_lt_top.ne
  have hpre := hmp.measure_preimage (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (ε := 1)).nullMeasurableSet
  rw [Measure.addHaar_preimage_smul volume (Real.exp_ne_zero t) B] at hpre
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos (Real.exp_pos t) 2))] at hpre
  have hmul : ENNReal.ofReal ((Real.exp t ^ 2)⁻¹) * volume B = 1 * volume B := by
    rw [one_mul]; exact hpre
  have hof : ENNReal.ofReal ((Real.exp t ^ 2)⁻¹) = 1 :=
    (ENNReal.mul_left_inj hB_pos hB_top).mp hmul
  have hexp_inv : (Real.exp t ^ 2)⁻¹ = 1 := by
    have h1 := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at h1
  have hexp_sq : Real.exp (2 * t) = Real.exp 0 := by
    have hsq : Real.exp t ^ 2 = 1 := inv_eq_one.mp hexp_inv
    rw [Real.exp_zero]
    rwa [sq, ← Real.exp_add, ← two_mul] at hsq
  have h2t : 2 * t = 0 := Real.exp_injective hexp_sq
  exact ht (mul_eq_zero.mp h2t |>.resolve_left two_ne_zero)

end PlanarWitnesses

end TauCeti.PDE

end
