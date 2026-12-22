module

public import PaperLib.Analysis.Semigroups.RapidStabilization.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Slemrod–Komornik Weighted Gramian and Full-Space Rapid Stabilization

This module establishes the Slemrod–Komornik weighted observability Gramian `slemrodGramian`,
coercivity and invertibility (`slemrodGramianEquiv`), the exact commutator Lyapunov identity, and
full-space rapid exponential stabilization (`rapid_exponential_stabilization`) at every prescribed
decay rate `λ > 0`, building on `PaperLib.Analysis.Semigroups.RapidStabilization.Basic`.

## Main declarations

* `Semigroups.slemrodGramian`, `Semigroups.slemrodGramianEquiv`, `Semigroups.slemrodFeedback`:
  weighted observability Gramian, coercivity/invertibility, and explicit Slemrod–Komornik feedback
  `K = -B† D⁻¹`.
* `Semigroups.mem_domain_slemrodGramianEquiv_symm`, `Semigroups.slemrodGramian_generator_symm_eq`,
  `Semigroups.two_mul_re_inner_generator_slemrodGramianEquiv_symm`: domain invariance and exact
  Lyapunov commutator identities.
* `Semigroups.rapid_exponential_stabilization`: rapid exponential stabilization theorem at
  arbitrary decay rate `λ > 0`.

## References

* Francisco J. Vielma-Leal, Ademir Pastor, *Exact Controllability and Stabilization for Linear
  Dispersive PDE’s on the Two-Dimensional Torus*, arXiv:2210.09130 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Semigroups

open TauCeti.Semigroups
open Semigroups.RapidStabilization

/-! ### 5. Slemrod–Komornik Weighted Gramian & Rapid Exponential Stabilization -/

section SlemrodGramian

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma continuous_slemrodIntegrand (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (lam : ℝ) (φ : H) :
    Continuous (fun τ : ℝ ↦
      Real.exp (-2 * lam * τ) •
        unitaryCLM U hU (-τ) (B (B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)))) := by
  have h1 : Continuous (fun τ : ℝ ↦ (unitaryCLM U hU (-τ)).adjoint φ) := by
    have heq : (fun τ : ℝ ↦ (unitaryCLM U hU (-τ)).adjoint φ) = fun τ ↦ unitaryCLM U hU τ φ :=
      funext fun τ ↦ by rw [adjoint_unitaryCLM U, neg_neg]
    rw [heq]
    exact continuous_unitaryCLM_apply U hU φ
  have h2 : Continuous (fun τ : ℝ ↦ B (B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ))) :=
    B.continuous.comp (B.adjoint.continuous.comp h1)
  have h3 : Continuous (fun τ : ℝ ↦
      unitaryCLM U hU (-τ) (B (B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)))) :=
    (continuous_uncurry_unitaryCLM U hU).comp (continuous_neg.prodMk h2)
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul h3

private lemma intervalIntegrable_slemrodIntegrand (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (lam a b : ℝ) (φ : H) :
    IntervalIntegrable (fun τ : ℝ ↦
      Real.exp (-2 * lam * τ) •
        unitaryCLM U hU (-τ) (B (B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)))) volume a b :=
  (continuous_slemrodIntegrand U hU B lam φ).intervalIntegrable a b

/-- Operator-norm bound on the Bochner integral defining `slemrodGramian`. -/
theorem norm_slemrodIntegrand_integral_le (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (T lam : ℝ) (φ : H) :
    ‖∫ τ in (0 : ℝ)..T, Real.exp (-2 * lam * τ) •
        unitaryCLM U hU (-τ) (B (B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)))‖ ≤
      (|T| * Real.exp (|2 * lam| * |T|) * ‖B‖ ^ 2) * ‖φ‖ := by
  have hbound : ∀ τ ∈ uIoc (0 : ℝ) T,
      ‖Real.exp (-2 * lam * τ) •
          unitaryCLM U hU (-τ) (B (B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)))‖ ≤
        Real.exp (|2 * lam| * |T|) * ‖B‖ ^ 2 * ‖φ‖ := fun τ hτ ↦ by
    have hτ' : τ ∈ uIcc (0 : ℝ) T := Ioc_subset_Icc_self hτ
    have hτ_abs : |τ| ≤ |T| := by
      rcases le_total 0 T with hT | hT
      · rw [uIcc_of_le hT] at hτ'
        rw [abs_of_nonneg hτ'.1, abs_of_nonneg hT]
        exact hτ'.2
      · rw [uIcc_of_ge hT] at hτ'
        rw [abs_of_nonpos hτ'.2, abs_of_nonpos hT]
        linarith [hτ'.1]
    have hexp_le : Real.exp (-2 * lam * τ) ≤ Real.exp (|2 * lam| * |T|) := by
      refine Real.exp_le_exp.mpr ?_
      calc -2 * lam * τ ≤ |(-2 * lam * τ)| := le_abs_self _
        _ = |2 * lam| * |τ| := by rw [show -2 * lam * τ = -(2 * lam * τ) by ring, abs_neg, abs_mul]
        _ ≤ |2 * lam| * |T| := mul_le_mul_of_nonneg_left hτ_abs (abs_nonneg _)
    have hnorm_op : ‖unitaryCLM U hU (-τ) (B (B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)))‖ ≤
        ‖B‖ ^ 2 * ‖φ‖ := by
      rw [norm_unitaryCLM_apply U, adjoint_unitaryCLM U, neg_neg]
      calc ‖B (B.adjoint (unitaryCLM U hU τ φ))‖
          ≤ ‖B‖ * ‖B.adjoint (unitaryCLM U hU τ φ)‖ := B.le_opNorm _
        _ ≤ ‖B‖ * (‖B.adjoint‖ * ‖unitaryCLM U hU τ φ‖) :=
            mul_le_mul_of_nonneg_left (B.adjoint.le_opNorm _) (norm_nonneg B)
        _ = ‖B‖ ^ 2 * ‖φ‖ := by
            rw [LinearIsometryEquiv.norm_map, norm_unitaryCLM_apply U]; ring
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc Real.exp (-2 * lam * τ) *
          ‖unitaryCLM U hU (-τ) (B (B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)))‖
        ≤ Real.exp (|2 * lam| * |T|) * (‖B‖ ^ 2 * ‖φ‖) :=
          mul_le_mul hexp_le hnorm_op (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (|2 * lam| * |T|) * ‖B‖ ^ 2 * ‖φ‖ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero] at hint
  exact hint.trans_eq (by ring)

/-- **Slemrod–Komornik weighted observability Gramian** on `H`:
`D_{T, λ} φ = ∫ τ in 0..T, exp(-2 λ τ) • U(-τ) (B (B† ((U(-τ))† φ)))`. -/
def slemrodGramian (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    (T lam : ℝ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ τ in (0 : ℝ)..T, Real.exp (-2 * lam * τ) •
        unitaryCLM U hU (-τ) (B (B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)))
      map_add' := fun φ₁ φ₂ ↦ by
        rw [← intervalIntegral.integral_add
          (intervalIntegrable_slemrodIntegrand U hU B lam 0 T φ₁)
          (intervalIntegrable_slemrodIntegrand U hU B lam 0 T φ₂)]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        simp only [map_add, smul_add]
      map_smul' := fun c φ ↦ by
        rw [RingHom.id_apply, ← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        simp only [map_smul, smul_comm c (Real.exp (-2 * lam * τ))] }
    (|T| * Real.exp (|2 * lam| * |T|) * ‖B‖ ^ 2)
    (norm_slemrodIntegrand_integral_le U hU B T lam)

/-- Equational unfolding of `slemrodGramian`. -/
theorem slemrodGramian_def (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    (T lam : ℝ) :
    ⇑(slemrodGramian U hU B T lam) = fun φ ↦ ∫ τ in (0 : ℝ)..T, Real.exp (-2 * lam * τ) •
      unitaryCLM U hU (-τ) (B (B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ))) := rfl

/-- Pointwise evaluation of `slemrodGramian`. -/
theorem slemrodGramian_apply (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    (T lam : ℝ) (φ : H) :
    slemrodGramian U hU B T lam φ = ∫ τ in (0 : ℝ)..T, Real.exp (-2 * lam * τ) •
      unitaryCLM U hU (-τ) (B (B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ))) := rfl

/-- Pointwise evaluation of `slemrodGramian` using `unitaryCLM U hU τ` inside `B†`. -/
theorem slemrodGramian_apply_eq (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    (T lam : ℝ) (φ : H) :
    slemrodGramian U hU B T lam φ = ∫ τ in (0 : ℝ)..T, Real.exp (-2 * lam * τ) •
      unitaryCLM U hU (-τ) (B (B.adjoint (unitaryCLM U hU τ φ))) := by
  rw [slemrodGramian_apply]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [adjoint_unitaryCLM U, neg_neg]

/-- Bilinear form identity for `slemrodGramian`. -/
theorem inner_slemrodGramian (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    (T lam : ℝ) (x y : H) :
    ⟪slemrodGramian U hU B T lam x, y⟫_ℂ =
      ∫ τ in (0 : ℝ)..T, (Real.exp (-2 * lam * τ) : ℂ) *
        ⟪B.adjoint ((unitaryCLM U hU (-τ)).adjoint x),
          B.adjoint ((unitaryCLM U hU (-τ)).adjoint y)⟫_ℂ := by
  have hint := intervalIntegrable_slemrodIntegrand U hU B lam 0 T x
  have hcomm := (innerSL ℂ y).intervalIntegral_comp_comm hint
  simp only [innerSL_apply_apply] at hcomm
  rw [slemrodGramian_apply, ← inner_conj_symm _ y, ← hcomm,
    ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, map_mul]
  change (starRingEnd ℂ) (Real.exp (-2 * lam * τ) : ℂ) * _ = _
  rw [Complex.conj_ofReal, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_right]

/-- Quadratic form identity for `slemrodGramian`. -/
theorem re_inner_slemrodGramian_self (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (T lam : ℝ) (φ : H) :
    RCLike.re ⟪slemrodGramian U hU B T lam φ, φ⟫_ℂ =
      ∫ τ in (0 : ℝ)..T, Real.exp (-2 * lam * τ) *
        ‖B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)‖ ^ 2 := by
  have hint_c : IntervalIntegrable (fun τ : ℝ ↦ (Real.exp (-2 * lam * τ) : ℂ) *
      ⟪B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ),
        B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)⟫_ℂ) volume 0 T := by
    have hcont : Continuous (fun τ : ℝ ↦ (Real.exp (-2 * lam * τ) : ℂ) *
        ⟪B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ),
          B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)⟫_ℂ) := by
      have h1 : Continuous (fun τ : ℝ ↦ B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)) := by
        have heq : (fun τ : ℝ ↦ B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)) =
            fun τ ↦ B.adjoint (unitaryCLM U hU τ φ) := funext fun τ ↦ by
          rw [adjoint_unitaryCLM U, neg_neg]
        rw [heq]
        exact B.adjoint.continuous.comp (continuous_unitaryCLM_apply U hU φ)
      exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul (h1.inner h1)
    exact hcont.intervalIntegrable 0 T
  rw [inner_slemrodGramian]
  have hcomm := RCLike.reCLM.intervalIntegral_comp_comm hint_c
  change RCLike.re _ = _
  rw [show RCLike.re (∫ τ in (0 : ℝ)..T, _) = RCLike.reCLM (∫ τ in (0 : ℝ)..T, _) from rfl,
    ← hcomm]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change (↑(Real.exp (-2 * lam * τ)) * ⟪_, _⟫_ℂ).re = _
  rw [Complex.re_ofReal_mul, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

/-- `slemrodGramian U hU B T lam` is self-adjoint (`⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ`). -/
theorem isSelfAdjoint_slemrodGramian (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (T lam : ℝ) : IsSelfAdjoint (slemrodGramian U hU B T lam) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪slemrodGramian U hU B T lam x, y⟫_ℂ = ⟪x, slemrodGramian U hU B T lam y⟫_ℂ
  rw [inner_slemrodGramian, ← inner_conj_symm x (slemrodGramian U hU B T lam y),
    inner_slemrodGramian, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- Inner-product symmetry `⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ` for `slemrodGramian`. -/
theorem inner_slemrodGramian_symm (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (T lam : ℝ) (x y : H) :
    ⟪slemrodGramian U hU B T lam x, y⟫_ℂ = ⟪x, slemrodGramian U hU B T lam y⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_slemrodGramian U hU B T lam)) x y

/-- Uniform coercivity of `slemrodGramian` under exact observability on `[0, T]` (`0 < T`,
`0 < lam`). -/
theorem coercive_slemrodGramian (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    {T δ lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) (φ : H) :
    Real.exp (-2 * lam * T) * δ ^ 2 * ‖φ‖ ^ 2 ≤
      RCLike.re ⟪slemrodGramian U hU B T lam φ, φ⟫_ℂ := by
  rw [re_inner_slemrodGramian_self]
  have hcont_obs : Continuous (fun τ : ℝ ↦ ‖B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)‖ ^ 2) := by
    have heq : (fun τ : ℝ ↦ ‖B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)‖ ^ 2) =
        fun τ ↦ ‖B.adjoint (unitaryCLM U hU τ φ)‖ ^ 2 := funext fun τ ↦ by
      rw [adjoint_unitaryCLM U, neg_neg]
    rw [heq]
    exact (B.adjoint.continuous.comp (continuous_unitaryCLM_apply U hU φ)).norm.pow 2
  have hint_left : IntervalIntegrable
      (fun τ : ℝ ↦ Real.exp (-2 * lam * T) *
        ‖B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)‖ ^ 2) volume 0 T :=
    (continuous_const.mul hcont_obs).intervalIntegrable 0 T
  have hint_right : IntervalIntegrable
      (fun τ : ℝ ↦ Real.exp (-2 * lam * τ) *
        ‖B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)‖ ^ 2) volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      hcont_obs).intervalIntegrable 0 T
  have hmono : ∫ τ in (0 : ℝ)..T, Real.exp (-2 * lam * T) *
        ‖B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)‖ ^ 2 ≤
      ∫ τ in (0 : ℝ)..T, Real.exp (-2 * lam * τ) *
        ‖B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hT.le hint_left hint_right fun τ hτ ↦ ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    nlinarith [hτ.2, hlam]
  have hpull : (∫ τ in (0 : ℝ)..T, Real.exp (-2 * lam * T) *
      ‖B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)‖ ^ 2) =
      Real.exp (-2 * lam * T) *
        ∫ τ in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)‖ ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  calc Real.exp (-2 * lam * T) * δ ^ 2 * ‖φ‖ ^ 2
      = Real.exp (-2 * lam * T) * (δ ^ 2 * ‖φ‖ ^ 2) := by ring
    _ ≤ Real.exp (-2 * lam * T) *
          ∫ τ in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hobs φ) (Real.exp_nonneg _)
    _ = ∫ τ in (0 : ℝ)..T, Real.exp (-2 * lam * T) *
          ‖B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)‖ ^ 2 := hpull.symm
    _ ≤ ∫ τ in (0 : ℝ)..T, Real.exp (-2 * lam * τ) *
          ‖B.adjoint ((unitaryCLM U hU (-τ)).adjoint φ)‖ ^ 2 := hmono

/-- Invertibility of `slemrodGramian` as a unit in `H →L[ℂ] H`. -/
theorem isUnit_slemrodGramian (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) :
    IsUnit (slemrodGramian U hU B T lam) :=
  ContinuousLinearMap.isUnit_of_coercive (slemrodGramian U hU B T lam)
    (by positivity : 0 < Real.exp (-2 * lam * T) * δ ^ 2)
    (coercive_slemrodGramian U hU B hT hlam hobs)

/-- Bounded complex-linear automorphism `H ≃L[ℂ] H` induced by the coercive Slemrod–Komornik
weighted Gramian `slemrodGramian U hU B T lam`. -/
def slemrodGramianEquiv (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.unitsEquiv ℂ H
    (isUnit_slemrodGramian U hU B hT hδ hlam hobs).unit

@[simp]
theorem slemrodGramianEquiv_apply (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) (φ : H) :
    slemrodGramianEquiv U hU B hT hδ hlam hobs φ = slemrodGramian U hU B T lam φ := rfl

@[simp]
theorem slemrodGramianEquiv_apply_symm (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) (x : H) :
    slemrodGramian U hU B T lam ((slemrodGramianEquiv U hU B hT hδ hlam hobs).symm x) = x :=
  (slemrodGramianEquiv U hU B hT hδ hlam hobs).apply_symm_apply x

@[simp]
theorem slemrodGramianEquiv_symm_apply_self (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) (x : H) :
    (slemrodGramianEquiv U hU B hT hδ hlam hobs).symm (slemrodGramian U hU B T lam x) = x :=
  (slemrodGramianEquiv U hU B hT hδ hlam hobs).symm_apply_apply x

/-- The inverse Slemrod–Komornik Gramian `(slemrodGramianEquiv ...).symm` is self-adjoint. -/
theorem isSelfAdjoint_slemrodGramianEquiv_symm (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) :
    IsSelfAdjoint
      ((slemrodGramianEquiv U hU B hT hδ hlam hobs).symm : H →L[ℂ] H) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  set Dinv := ((slemrodGramianEquiv U hU B hT hδ hlam hobs).symm : H →L[ℂ] H)
  change ⟪Dinv x, y⟫_ℂ = ⟪x, Dinv y⟫_ℂ
  have h1 : slemrodGramian U hU B T lam (Dinv x) = x :=
    slemrodGramianEquiv_apply_symm U hU B hT hδ hlam hobs x
  have h2 : slemrodGramian U hU B T lam (Dinv y) = y :=
    slemrodGramianEquiv_apply_symm U hU B hT hδ hlam hobs y
  calc ⟪Dinv x, y⟫_ℂ
      = ⟪Dinv x, slemrodGramian U hU B T lam (Dinv y)⟫_ℂ := by rw [h2]
    _ = ⟪slemrodGramian U hU B T lam (Dinv x), Dinv y⟫_ℂ :=
        (inner_slemrodGramian_symm U hU B T lam (Dinv x) (Dinv y)).symm
    _ = ⟪x, Dinv y⟫_ℂ := by rw [h1]

private lemma norm_sq_le_opNorm_mul_re_inner_selfAdjoint {B : H →L[ℂ] H}
    (hB_sa : IsSelfAdjoint B) (hB_nonneg : ∀ v : H, 0 ≤ (⟪v, B v⟫_ℂ).re)
    (hB_le : ∀ v : H, (⟪v, B v⟫_ℂ).re ≤ ‖B‖ * ‖v‖ ^ 2) (v : H) :
    ‖B v‖ ^ 2 ≤ ‖B‖ * (⟪v, B v⟫_ℂ).re := by
  have hsym : ∀ x y : H, ⟪y, B x⟫_ℂ = starRingEnd ℂ ⟪x, B y⟫_ℂ := fun x y ↦ by
    rw [inner_conj_symm]; exact (hB_sa.isSymmetric y x).symm
  have hcs : ∀ x y : H, ‖⟪x, B y⟫_ℂ‖ ^ 2 ≤ (⟪x, B x⟫_ℂ).re * (⟪y, B y⟫_ℂ).re := fun x y ↦ by
    by_cases hxy : ⟪x, B y⟫_ℂ = 0
    · rw [hxy, norm_zero, sq, mul_zero]; exact mul_nonneg (hB_nonneg x) (hB_nonneg y)
    · set c : ℂ := starRingEnd ℂ ⟪x, B y⟫_ℂ / (‖⟪x, B y⟫_ℂ‖ : ℂ)
      have hc_norm : ‖c‖ = 1 := by
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hxy)]
      have hquad : ∀ t : ℝ,
          0 ≤ (⟪y, B y⟫_ℂ).re * t ^ 2 + 2 * ‖⟪x, B y⟫_ℂ‖ * t + (⟪x, B x⟫_ℂ).re := fun t ↦ by
        have h0 := hB_nonneg (x + ((t : ℂ) * c) • y)
        have h1 : c * ⟪x, B y⟫_ℂ = (‖⟪x, B y⟫_ℂ‖ : ℂ) := by
          rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq,
            Complex.ofReal_mul,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hxy))]
        have h2 : starRingEnd ℂ c * c = (1 : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm, one_pow,
            Complex.ofReal_one]
        have h3 : (starRingEnd ℂ ((t : ℂ) * c) * ((t : ℂ) * c * ⟪y, B y⟫_ℂ)).re =
            t ^ 2 * (⟪y, B y⟫_ℂ).re := by
          rw [map_mul, Complex.conj_ofReal,
            show (t : ℂ) * starRingEnd ℂ c * ((t : ℂ) * c * ⟪y, B y⟫_ℂ) =
              (t : ℂ) * (t : ℂ) * (starRingEnd ℂ c * c) * ⟪y, B y⟫_ℂ by ring,
            h2, mul_one, ← sq, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        have h4 : ((t : ℂ) * c * ⟪x, B y⟫_ℂ).re = t * ‖⟪x, B y⟫_ℂ‖ := by
          rw [mul_assoc, h1, ← Complex.ofReal_mul, Complex.ofReal_re]
        have h5 : (starRingEnd ℂ ((t : ℂ) * c) * starRingEnd ℂ ⟪x, B y⟫_ℂ).re =
            t * ‖⟪x, B y⟫_ℂ‖ := by rw [← map_mul, Complex.conj_re, h4]
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
          inner_smul_right, inner_smul_left, inner_smul_right, hsym x y,
          Complex.add_re, Complex.add_re, Complex.add_re, h3, h4, h5] at h0
        linarith
      rcases (hB_nonneg y).eq_or_lt with hy0 | hypos
      · have hbad := hquad (-(⟪x, B x⟫_ℂ).re / (2 * ‖⟪x, B y⟫_ℂ‖) - 1)
        have hne : 2 * ‖⟪x, B y⟫_ℂ‖ ≠ 0 := by positivity [norm_pos_iff.mpr hxy]
        rw [← hy0, zero_mul, zero_add] at hbad
        have hsimp : 2 * ‖⟪x, B y⟫_ℂ‖ * (-(⟪x, B x⟫_ℂ).re / (2 * ‖⟪x, B y⟫_ℂ‖) - 1) +
            (⟪x, B x⟫_ℂ).re = -(2 * ‖⟪x, B y⟫_ℂ‖) := by field_simp; ring
        linarith [norm_pos_iff.mpr hxy]
      · have hmin := hquad (-‖⟪x, B y⟫_ℂ‖ / (⟪y, B y⟫_ℂ).re)
        have hcalc : (⟪y, B y⟫_ℂ).re * (-‖⟪x, B y⟫_ℂ‖ / (⟪y, B y⟫_ℂ).re) ^ 2 +
            2 * ‖⟪x, B y⟫_ℂ‖ * (-‖⟪x, B y⟫_ℂ‖ / (⟪y, B y⟫_ℂ).re) + (⟪x, B x⟫_ℂ).re =
            ((⟪x, B x⟫_ℂ).re * (⟪y, B y⟫_ℂ).re - ‖⟪x, B y⟫_ℂ‖ ^ 2) / (⟪y, B y⟫_ℂ).re := by
          field_simp [hypos.ne']; ring
        rw [hcalc, div_nonneg_iff] at hmin
        rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  by_cases hBv : B v = 0
  · rw [hBv, norm_zero, sq, mul_zero, inner_zero_right, Complex.zero_re, mul_zero]
  · have h1 := hcs (B v) v
    have hself : ⟪B v, B v⟫_ℂ = ((‖B v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← Complex.coe_algebraMap,
        ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (B v)]
    rw [hself, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      show (‖B v‖ ^ 2) ^ 2 = ‖B v‖ ^ 2 * ‖B v‖ ^ 2 by ring] at h1
    have hstep := h1.trans (mul_le_mul_of_nonneg_right (hB_le (B v)) (hB_nonneg v))
    nlinarith [pow_pos (norm_pos_iff.mpr hBv) 2]

/-- Lower quadratic bound `‖x‖² ≤ ‖D‖ * re ⟪D⁻¹ x, x⟫_ℂ` for the inverse Slemrod–Komornik
Gramian. -/
theorem norm_sq_le_opNorm_mul_re_inner_slemrodGramianEquiv_symm (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (B : E →L[ℂ] H) {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) (x : H) :
    ‖x‖ ^ 2 ≤ ‖slemrodGramian U hU B T lam‖ *
      RCLike.re ⟪(slemrodGramianEquiv U hU B hT hδ hlam hobs).symm x, x⟫_ℂ := by
  let D := slemrodGramian U hU B T lam
  let w := (slemrodGramianEquiv U hU B hT hδ hlam hobs).symm x
  have hDw : D w = x := slemrodGramianEquiv_apply_symm U hU B hT hδ hlam hobs x
  have hD_sa : IsSelfAdjoint D := isSelfAdjoint_slemrodGramian U hU B T lam
  have hD_nn : ∀ v : H, 0 ≤ (⟪v, D v⟫_ℂ).re := fun v ↦ by
    rw [← Complex.conj_re, inner_conj_symm, ← RCLike.re_eq_complex_re,
      re_inner_slemrodGramian_self]
    refine intervalIntegral.integral_nonneg hT.le fun τ _ ↦ ?_
    exact mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hD_le : ∀ v : H, (⟪v, D v⟫_ℂ).re ≤ ‖D‖ * ‖v‖ ^ 2 := fun v ↦ by
    calc (⟪v, D v⟫_ℂ).re ≤ ‖⟪v, D v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖D v‖ := norm_inner_le_norm v (D v)
      _ ≤ ‖v‖ * (‖D‖ * ‖v‖) := mul_le_mul_of_nonneg_left (D.le_opNorm v) (norm_nonneg v)
      _ = ‖D‖ * ‖v‖ ^ 2 := by ring
  have hcs := norm_sq_le_opNorm_mul_re_inner_selfAdjoint hD_sa hD_nn hD_le w
  change ‖x‖ ^ 2 ≤ ‖D‖ * RCLike.re ⟪w, x⟫_ℂ
  rwa [← hDw]

/-- Upper quadratic bound `re ⟪D⁻¹ x, x⟫_ℂ ≤ (exp(-2 λ T) * δ²)⁻¹ * ‖x‖²` for the inverse
Slemrod–Komornik Gramian. -/
theorem re_inner_slemrodGramianEquiv_symm_le (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) (x : H) :
    RCLike.re ⟪(slemrodGramianEquiv U hU B hT hδ hlam hobs).symm x, x⟫_ℂ ≤
      (Real.exp (-2 * lam * T) * δ ^ 2)⁻¹ * ‖x‖ ^ 2 := by
  let D := slemrodGramian U hU B T lam
  let w := (slemrodGramianEquiv U hU B hT hδ hlam hobs).symm x
  have hc_pos : 0 < Real.exp (-2 * lam * T) * δ ^ 2 := by positivity
  have hDw : D w = x := slemrodGramianEquiv_apply_symm U hU B hT hδ hlam hobs x
  have hcoer := coercive_slemrodGramian U hU B hT hlam hobs w
  change Real.exp (-2 * lam * T) * δ ^ 2 * ‖w‖ ^ 2 ≤ RCLike.re ⟪D w, w⟫_ℂ at hcoer
  rw [hDw] at hcoer
  have hre_symm : RCLike.re ⟪w, x⟫_ℂ = RCLike.re ⟪x, w⟫_ℂ := by
    change (⟪w, x⟫_ℂ).re = (⟪x, w⟫_ℂ).re
    rw [← Complex.conj_re ⟪w, x⟫_ℂ, inner_conj_symm]
  have hcs : RCLike.re ⟪w, x⟫_ℂ ≤ ‖w‖ * ‖x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm w x)
  have hnorm_w : (Real.exp (-2 * lam * T) * δ ^ 2) * ‖w‖ ≤ ‖x‖ := by
    rcases eq_or_ne w 0 with hw0 | hw_ne
    · simp only [hw0, norm_zero, mul_zero, norm_nonneg]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have h1 : (Real.exp (-2 * lam * T) * δ ^ 2) * ‖w‖ ^ 2 ≤ ‖x‖ * ‖w‖ :=
        hcoer.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm x w))
      exact (mul_le_mul_iff_left₀ hw_pos).mp (by nlinarith [h1])
  have hw_le : ‖w‖ ≤ (Real.exp (-2 * lam * T) * δ ^ 2)⁻¹ * ‖x‖ := by
    rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
    exact hnorm_w
  calc RCLike.re ⟪w, x⟫_ℂ ≤ ‖w‖ * ‖x‖ := hcs
    _ ≤ ((Real.exp (-2 * lam * T) * δ ^ 2)⁻¹ * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hw_le (norm_nonneg x)
    _ = (Real.exp (-2 * lam * T) * δ ^ 2)⁻¹ * ‖x‖ ^ 2 := by ring

/-- **Slemrod–Komornik feedback operator** `K_{T, λ} := -B† ∘ D_{T, λ}⁻¹ : H →L[ℂ] E`. -/
def slemrodFeedback (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) : H →L[ℂ] E :=
  -(B.adjoint.comp (slemrodGramianEquiv U hU B hT hδ hlam hobs).symm.toContinuousLinearMap)

/-- Equational unfolding of `slemrodFeedback`. -/
theorem slemrodFeedback_def (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) :
    slemrodFeedback U hU B hT hδ hlam hobs =
      -(B.adjoint.comp (slemrodGramianEquiv U hU B hT hδ hlam hobs).symm.toContinuousLinearMap) :=
  rfl

/-- Pointwise evaluation of `slemrodFeedback`. -/
@[simp, grind =]
theorem slemrodFeedback_apply (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (B : E →L[ℂ] H)
    {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2) (x : H) :
    slemrodFeedback U hU B hT hδ hlam hobs x =
      -B.adjoint ((slemrodGramianEquiv U hU B hT hδ hlam hobs).symm x) := rfl

/-- Exact shifted-integral conjugation formula
`U(-h) (D (U(h) w)) = exp(2 λ h) • ∫ σ in h..(T + h), exp(-2 λ σ) • U(-σ) (B (B† (U(σ) w)))`. -/
theorem unitaryCLM_neg_comp_slemrodGramian_comp (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (T lam h : ℝ) (w : H) :
    unitaryCLM U hU (-h) (slemrodGramian U hU B T lam (unitaryCLM U hU h w)) =
      Real.exp (2 * lam * h) • ∫ σ in h..(T + h), Real.exp (-2 * lam * σ) •
        unitaryCLM U hU (-σ) (B (B.adjoint (unitaryCLM U hU σ w))) := by
  rw [slemrodGramian_apply_eq]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-2 * lam * τ) •
      unitaryCLM U hU (-τ) (B (B.adjoint (unitaryCLM U hU τ (unitaryCLM U hU h w))))) volume
      0 T := by
    refine (continuous_slemrodIntegrand U hU B lam (unitaryCLM U hU h w)).congr ?_
      |>.intervalIntegrable 0 T
    intro τ
    rw [adjoint_unitaryCLM U, neg_neg]
  have hcomm := (unitaryCLM U hU (-h)).intervalIntegral_comp_comm hint
  rw [← hcomm]
  have hcomp : (∫ τ in (0 : ℝ)..T, unitaryCLM U hU (-h) (Real.exp (-2 * lam * τ) •
        unitaryCLM U hU (-τ) (B (B.adjoint (unitaryCLM U hU τ (unitaryCLM U hU h w)))))) =
      Real.exp (2 * lam * h) • ∫ τ in (0 : ℝ)..T, Real.exp (-2 * lam * (τ + h)) •
        unitaryCLM U hU (-(τ + h)) (B (B.adjoint (unitaryCLM U hU (τ + h) w))) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hexp_eq :
        Real.exp (-2 * lam * τ) = Real.exp (2 * lam * h) * Real.exp (-2 * lam * (τ + h)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_c : ((Real.exp (-2 * lam * τ) : ℝ) : ℂ) =
        ((Real.exp (2 * lam * h) : ℝ) : ℂ) * ((Real.exp (-2 * lam * (τ + h)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hexp_eq]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, smul_smul]
    change ((Real.exp (-2 * lam * τ) : ℝ) : ℂ) • _ = _
    rw [hexp_c, ← unitaryCLM_add_apply U hU, ← unitaryCLM_add_apply U hU,
      show -h + -τ = -(τ + h) by ring]
    rfl
  rw [hcomp]
  congr 1
  simpa only [zero_add] using intervalIntegral.integral_comp_add_right
    (fun σ ↦ Real.exp (-2 * lam * σ) •
      unitaryCLM U hU (-σ) (B (B.adjoint (unitaryCLM U hU σ w)))) h (a := 0) (b := T)

private lemma continuous_slemrodIntegrand_plain (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (lam : ℝ) (w : H) :
    Continuous (fun σ : ℝ ↦ Real.exp (-2 * lam * σ) •
      unitaryCLM U hU (-σ) (B (B.adjoint (unitaryCLM U hU σ w)))) := by
  refine (continuous_slemrodIntegrand U hU B lam w).congr fun σ ↦ ?_
  rw [adjoint_unitaryCLM U, neg_neg]

/-- Differentiability at `h = 0` of `h ↦ U(-h) (D (U(h) w))` for every `w : H`, with explicit
derivative `F'(w) = 2 λ D w + exp(-2 λ T) U(-T) B B† U(T) w - B B† w`. -/
theorem hasDerivAt_unitaryCLM_neg_slemrodGramian (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) (T lam : ℝ) (w : H) :
    HasDerivAt
      (fun h : ℝ ↦ unitaryCLM U hU (-h) (slemrodGramian U hU B T lam (unitaryCLM U hU h w)))
      ((2 * lam) • slemrodGramian U hU B T lam w +
        Real.exp (-2 * lam * T) •
          unitaryCLM U hU (-T) (B (B.adjoint (unitaryCLM U hU T w))) -
        B (B.adjoint w)) 0 := by
  let ψ : ℝ → H := fun σ ↦ Real.exp (-2 * lam * σ) •
    unitaryCLM U hU (-σ) (B (B.adjoint (unitaryCLM U hU σ w)))
  have hψ_cont : Continuous ψ := continuous_slemrodIntegrand_plain U hU B lam w
  let P : ℝ → H := fun r ↦ ∫ σ in (0 : ℝ)..r, ψ σ
  have hP_deriv : ∀ r : ℝ, HasDerivAt P (ψ r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right
      (hψ_cont.intervalIntegrable 0 r)
      (hψ_cont.stronglyMeasurableAtFilter _ _)
      hψ_cont.continuousAt
  have hdiff_deriv : HasDerivAt (fun h : ℝ ↦ P (T + h) - P h) (ψ T - ψ 0) 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ P (T + h)) (ψ T) 0 := by
      have hc : HasDerivAt (fun h : ℝ ↦ T + h) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add T
      have hP_T : HasDerivAt P (ψ T) (T + 0) := by simpa only [add_zero] using hP_deriv T
      simpa only [Function.comp_def, one_smul] using hP_T.scomp (0 : ℝ) hc
    exact h1.sub (hP_deriv 0)
  have hexp_deriv : HasDerivAt (fun h : ℝ ↦ Real.exp (2 * lam * h)) (2 * lam) 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ (2 * lam) * h) (2 * lam) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * lam)).congr_deriv (mul_one _)
    simpa only [mul_zero, Real.exp_zero, one_mul] using h1.exp
  have hprod := hexp_deriv.smul hdiff_deriv
  have h_eq : ∀ h : ℝ, Real.exp (2 * lam * h) • (P (T + h) - P h) =
      unitaryCLM U hU (-h) (slemrodGramian U hU B T lam (unitaryCLM U hU h w)) := fun h ↦ by
    rw [unitaryCLM_neg_comp_slemrodGramian_comp]
    congr 1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable (μ := volume) 0 h)
      (hψ_cont.intervalIntegrable (μ := volume) h (T + h))
    exact (eq_sub_of_add_eq' hsplit).symm
  have hprod' : HasDerivAt
      (fun h : ℝ ↦ unitaryCLM U hU (-h) (slemrodGramian U hU B T lam (unitaryCLM U hU h w)))
      (Real.exp (2 * lam * 0) • (ψ T - ψ 0) + (2 * lam) • (P (T + 0) - P 0)) 0 :=
    hprod.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ (h_eq h).symm)
  have hP_T0 : P (T + 0) - P 0 = slemrodGramian U hU B T lam w := by
    have hP0 : P 0 = 0 := intervalIntegral.integral_same
    rw [add_zero, hP0, sub_zero, slemrodGramian_apply_eq]
  have hψ0 : ψ 0 = B (B.adjoint w) := by simp [ψ]
  have hψT : ψ T = Real.exp (-2 * lam * T) •
      unitaryCLM U hU (-T) (B (B.adjoint (unitaryCLM U hU T w))) := rfl
  have hderiv_val : Real.exp (2 * lam * 0) • (ψ T - ψ 0) + (2 * lam) • (P (T + 0) - P 0) =
      (2 * lam) • slemrodGramian U hU B T lam w +
        Real.exp (-2 * lam * T) •
          unitaryCLM U hU (-T) (B (B.adjoint (unitaryCLM U hU T w))) -
        B (B.adjoint w) := by
    rw [hP_T0, hψ0, hψT, mul_zero, Real.exp_zero, one_smul]; abel
  rwa [hderiv_val] at hprod'

private lemma mem_domain_slemrodGramianEquiv_symm_aux (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (B : E →L[ℂ] H) {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2)
    {v : H} (hv : v ∈ U.domain) :
    let Dinv := (slemrodGramianEquiv U hU B hT hδ hlam hobs).symm
    let w := Dinv v
    w ∈ U.domain ∧
      Tendsto (fun h : ℝ ↦ (1 / h) • (U h w - w)) (𝓝[>] 0)
        (𝓝 (Dinv ((2 * lam) • v +
          Real.exp (-2 * lam * T) • unitaryCLM U hU (-T) (B (B.adjoint (unitaryCLM U hU T w))) -
          B (B.adjoint w) + U.generator ⟨v, by rw [U.generator_domain]; exact hv⟩))) := by
  set D := slemrodGramian U hU B T lam
  set Deq := slemrodGramianEquiv U hU B hT hδ hlam hobs
  set Dinv := Deq.symm
  set w := Dinv v
  have hDw : D w = v := slemrodGramianEquiv_apply_symm U hU B hT hδ hlam hobs v
  set Fw : H := (2 * lam) • v +
    Real.exp (-2 * lam * T) • unitaryCLM U hU (-T) (B (B.adjoint (unitaryCLM U hU T w))) -
    B (B.adjoint w)
  set Av : H := U.generator ⟨v, by rw [U.generator_domain]; exact hv⟩
  have hF_deriv : Tendsto (fun h : ℝ ↦ (1 / h) • (unitaryCLM U hU (-h) (D (U h w)) - v))
      (𝓝[>] (0 : ℝ)) (𝓝 Fw) := by
    have hd := hasDerivAt_unitaryCLM_neg_slemrodGramian U hU B T lam w
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hFw_eq : (2 * lam) • slemrodGramian U hU B T lam w +
        Real.exp (-2 * lam * T) •
          unitaryCLM U hU (-T) (B (B.adjoint (unitaryCLM U hU T w))) -
        B (B.adjoint w) = Fw := by
      dsimp only [Fw, D]; rw [hDw]
    rw [hFw_eq] at hd
    have hd' := hd.mono_left (nhdsWithin_mono _ fun z hz ↦ ne_of_gt (Set.mem_Ioi.mp hz))
    refine hd'.congr' (eventually_nhdsWithin_of_forall fun h _ ↦ ?_)
    simp only [slope_def_module, sub_zero, one_div]
    have h0 : unitaryCLM U hU (-0) (slemrodGramian U hU B T lam (unitaryCLM U hU 0 w)) = v := by
      rw [neg_zero, unitaryCLM_zero U, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply]; exact hDw
    change (h⁻¹) • (unitaryCLM U hU (-h) (slemrodGramian U hU B T lam (unitaryCLM U hU h w)) -
        unitaryCLM U hU (-0) (slemrodGramian U hU B T lam (unitaryCLM U hU 0 w))) =
      (h⁻¹) • (unitaryCLM U hU (-h) (D (U h w)) - v)
    rw [h0]; rfl
  have h_U_Fw : Tendsto (fun h : ℝ ↦ U h ((1 / h) • (unitaryCLM U hU (-h) (D (U h w)) - v)))
      (𝓝[>] (0 : ℝ)) (𝓝 Fw) := by
    have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [U.map_zero_apply] using U.tendsto_apply h0 hF_deriv
  have hAv : Tendsto (fun h : ℝ ↦ (1 / h) • (U h v - v)) (𝓝[>] (0 : ℝ)) (𝓝 Av) :=
    U.generator_tendsto ⟨v, hv⟩
  have hsum : Tendsto
      (fun h : ℝ ↦ U h ((1 / h) • (unitaryCLM U hU (-h) (D (U h w)) - v)) +
        (1 / h) • (U h v - v)) (𝓝[>] (0 : ℝ)) (𝓝 (Fw + Av)) :=
    h_U_Fw.add hAv
  have hsum_eq : ∀ h : ℝ, (1 / h) • (D (U h w) - v) =
      U h ((1 / h) • (unitaryCLM U hU (-h) (D (U h w)) - v)) + (1 / h) • (U h v - v) := fun h ↦ by
    have hUH : U h (unitaryCLM U hU (-h) (D (U h w))) = D (U h w) := by
      change U h (U (-h) (D (U h w))) = D (U h w); exact U.map_apply_map_neg_apply h _
    rw [map_smul, map_sub, hUH, smul_sub, smul_sub, smul_sub, sub_add_sub_cancel]
  have hD_quot : Tendsto (fun h : ℝ ↦ D ((1 / h) • (U h w - w))) (𝓝[>] (0 : ℝ)) (𝓝 (Fw + Av)) := by
    refine hsum.congr' (eventually_nhdsWithin_of_forall fun h _ ↦ ?_)
    have hsub : D (U h w) - v = D (U h w - w) := by rw [map_sub, hDw]
    have hlin : D ((1 / h) • (U h w - w)) = (1 / h) • D (U h w - w) :=
      D.map_smul_of_tower (1 / h) (U h w - w)
    change _ = D ((1 / h) • (U h w - w))
    rw [hlin, ← hsub, hsum_eq h]
  have h_quot : Tendsto (fun h : ℝ ↦ (1 / h) • (U h w - w)) (𝓝[>] (0 : ℝ))
      (𝓝 (Dinv (Fw + Av))) := by
    have hcont := (Dinv.continuous.tendsto (Fw + Av)).comp hD_quot
    refine hcont.congr' (eventually_nhdsWithin_of_forall fun h _ ↦ ?_)
    exact slemrodGramianEquiv_symm_apply_self U hU B hT hδ hlam hobs _
  have hw_dom : w ∈ U.domain := (U.mem_domain_iff_tendsto w).mpr ⟨Dinv (Fw + Av), h_quot⟩
  exact ⟨hw_dom, h_quot⟩

/-- Domain invariance under `D⁻¹`: if `v ∈ U.domain`, then `D⁻¹ v ∈ U.domain`. -/
theorem mem_domain_slemrodGramianEquiv_symm (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2)
    {v : H} (hv : v ∈ U.domain) :
    (slemrodGramianEquiv U hU B hT hδ hlam hobs).symm v ∈ U.domain :=
  (mem_domain_slemrodGramianEquiv_symm_aux U hU B hT hδ hlam hobs hv).1

/-- Operator Lyapunov commutator identity `D (A (D⁻¹ v)) - A v = F'(D⁻¹ v)` for `v ∈ U.domain`. -/
theorem slemrodGramian_generator_symm_eq (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2)
    {v : H} (hv : v ∈ U.domain) :
    let w := (slemrodGramianEquiv U hU B hT hδ hlam hobs).symm v
    slemrodGramian U hU B T lam
        (U.generator ⟨w, by
          rw [U.generator_domain]
          exact mem_domain_slemrodGramianEquiv_symm U hU B hT hδ hlam hobs hv⟩) -
      U.generator ⟨v, by rw [U.generator_domain]; exact hv⟩ =
      (2 * lam) • v +
        Real.exp (-2 * lam * T) •
          unitaryCLM U hU (-T) (B (B.adjoint (unitaryCLM U hU T w))) -
        B (B.adjoint w) := by
  have haux := mem_domain_slemrodGramianEquiv_symm_aux U hU B hT hδ hlam hobs hv
  have hAw := U.generator_eq_of_tendsto haux.1 haux.2
  have hD := congrArg (slemrodGramian U hU B T lam) hAw
  change slemrodGramian U hU B T lam (U.generator ⟨_, _⟩) =
      slemrodGramian U hU B T lam ((slemrodGramianEquiv U hU B hT hδ hlam hobs).symm _) at hD
  have hD1 : slemrodGramian U hU B T lam ((slemrodGramianEquiv U hU B hT hδ hlam hobs).symm
      ((2 * lam) • v + Real.exp (-2 * lam * T) • unitaryCLM U hU (-T) (B (B.adjoint
        (unitaryCLM U hU T ((slemrodGramianEquiv U hU B hT hδ hlam hobs).symm v)))) -
        B (B.adjoint ((slemrodGramianEquiv U hU B hT hδ hlam hobs).symm v)) +
        U.generator ⟨v, by rw [U.generator_domain]; exact hv⟩)) =
      (2 * lam) • v + Real.exp (-2 * lam * T) • unitaryCLM U hU (-T) (B (B.adjoint
        (unitaryCLM U hU T ((slemrodGramianEquiv U hU B hT hδ hlam hobs).symm v)))) -
        B (B.adjoint ((slemrodGramianEquiv U hU B hT hδ hlam hobs).symm v)) +
        U.generator ⟨v, by rw [U.generator_domain]; exact hv⟩ :=
    slemrodGramianEquiv_apply_symm U hU B hT hδ hlam hobs _
  rw [hD1] at hD
  exact sub_eq_iff_eq_add.mpr hD

/-- Scalar quadratic commutator identity for `v ∈ U.domain`:
`2 * re ⟪A v, D⁻¹ v⟫_ℂ = -2 λ re ⟪D⁻¹ v, v⟫_ℂ - exp(-2 λ T) ‖B† U(T) D⁻¹ v‖² + ‖B† D⁻¹ v‖²`. -/
theorem two_mul_re_inner_generator_slemrodGramianEquiv_symm (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (B : E →L[ℂ] H) {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hlam : 0 < lam)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2)
    {v : H} (hv : v ∈ U.domain) :
    let w := (slemrodGramianEquiv U hU B hT hδ hlam hobs).symm v
    2 * RCLike.re ⟪U.generator ⟨v, by rw [U.generator_domain]; exact hv⟩, w⟫_ℂ =
      -2 * lam * RCLike.re ⟪w, v⟫_ℂ -
        Real.exp (-2 * lam * T) * ‖B.adjoint (unitaryCLM U hU T w)‖ ^ 2 +
        ‖B.adjoint w‖ ^ 2 := by
  let D := slemrodGramian U hU B T lam
  let w := (slemrodGramianEquiv U hU B hT hδ hlam hobs).symm v
  have hw_dom : w ∈ U.domain := mem_domain_slemrodGramianEquiv_symm U hU B hT hδ hlam hobs hv
  have hAv_gen : v ∈ U.generator.domain := by rw [U.generator_domain]; exact hv
  have hAw_gen : w ∈ U.generator.domain := by rw [U.generator_domain]; exact hw_dom
  have hAv_c : v ∈ (U.complexGenerator hU).domain := by
    rw [U.complexGenerator_domain, U.mem_complexDomain_iff hU]; exact hv
  have hAw_c : w ∈ (U.complexGenerator hU).domain := by
    rw [U.complexGenerator_domain, U.mem_complexDomain_iff hU]; exact hw_dom
  have hcomm := slemrodGramian_generator_symm_eq U hU B hT hδ hlam hobs hv
  have hskew : RCLike.re ⟪U.generator ⟨w, hAw_gen⟩, v⟫_ℂ =
      -RCLike.re ⟪U.generator ⟨v, hAv_gen⟩, w⟫_ℂ := by
    have hc := hU.inner_complexGenerator_eq_neg ⟨w, hAw_c⟩ ⟨v, hAv_c⟩
    rw [U.complexGenerator_apply hU ⟨w, hAw_c⟩, U.complexGenerator_apply hU ⟨v, hAv_c⟩] at hc
    have hcre := congrArg RCLike.re hc
    rw [map_neg] at hcre
    have hsym : RCLike.re ⟪w, U.generator ⟨v, hAv_gen⟩⟫_ℂ =
        RCLike.re ⟪U.generator ⟨v, hAv_gen⟩, w⟫_ℂ := by
      change (⟪w, _⟫_ℂ).re = (⟪_, w⟫_ℂ).re
      rw [← Complex.conj_re, inner_conj_symm]
    linarith [hcre, hsym]
  have hlhs : RCLike.re ⟪D (U.generator ⟨w, hAw_gen⟩) - U.generator ⟨v, hAv_gen⟩, w⟫_ℂ =
      -2 * RCLike.re ⟪U.generator ⟨v, hAv_gen⟩, w⟫_ℂ := by
    rw [inner_sub_left, map_sub,
      show ⟪D (U.generator ⟨w, hAw_gen⟩), w⟫_ℂ = ⟪U.generator ⟨w, hAw_gen⟩, D w⟫_ℂ from
        inner_slemrodGramian_symm U hU B T lam _ w,
      show D w = v from slemrodGramianEquiv_apply_symm U hU B hT hδ hlam hobs v, hskew]
    ring
  have hrhs : RCLike.re ⟪(2 * lam) • v +
      Real.exp (-2 * lam * T) • unitaryCLM U hU (-T) (B (B.adjoint (unitaryCLM U hU T w))) -
      B (B.adjoint w), w⟫_ℂ =
      2 * lam * RCLike.re ⟪v, w⟫_ℂ +
        Real.exp (-2 * lam * T) * ‖B.adjoint (unitaryCLM U hU T w)‖ ^ 2 -
        ‖B.adjoint w‖ ^ 2 := by
    rw [inner_sub_left, inner_add_left, map_sub, map_add,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_left, inner_smul_left, RCLike.re_eq_complex_re]
    have hc1 : (starRingEnd ℂ ((2 * lam : ℝ) : ℂ) * ⟪v, w⟫_ℂ).re = 2 * lam * (⟪v, w⟫_ℂ).re := by
      rw [Complex.conj_ofReal, Complex.re_ofReal_mul]
    have hc2 : (starRingEnd ℂ ((Real.exp (-2 * lam * T) : ℝ) : ℂ) *
        ⟪unitaryCLM U hU (-T) (B (B.adjoint (unitaryCLM U hU T w))), w⟫_ℂ).re =
        Real.exp (-2 * lam * T) * ‖B.adjoint (unitaryCLM U hU T w)‖ ^ 2 := by
      rw [Complex.conj_ofReal, Complex.re_ofReal_mul, ← ContinuousLinearMap.adjoint_inner_right,
        adjoint_unitaryCLM U, neg_neg, ← ContinuousLinearMap.adjoint_inner_right,
        ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      rfl
    have hc3 : (⟪B (B.adjoint w), w⟫_ℂ).re = ‖B.adjoint w‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      rfl
    change ((starRingEnd ℂ ((2 * lam : ℝ) : ℂ) * ⟪v, w⟫_ℂ).re +
        (starRingEnd ℂ ((Real.exp (-2 * lam * T) : ℝ) : ℂ) *
          ⟪unitaryCLM U hU (-T) (B (B.adjoint (unitaryCLM U hU T w))), w⟫_ℂ).re) -
        (⟪B (B.adjoint w), w⟫_ℂ).re = _
    rw [hc1, hc2, hc3]
  have heq := congrArg (fun z : H ↦ RCLike.re ⟪z, w⟫_ℂ) hcomm
  rw [hlhs, hrhs] at heq
  have hsym_wv : RCLike.re ⟪v, w⟫_ℂ = RCLike.re ⟪w, v⟫_ℂ := by
    change (⟪v, w⟫_ℂ).re = (⟪w, v⟫_ℂ).re; rw [← Complex.conj_re, inner_conj_symm]
  rw [hsym_wv] at heq
  linarith [heq]

/-- **Slemrod–Komornik Rapid Exponential Stabilization Theorem.** Given exact observability of
`(U, B)` on `[0, T]` (`T > 0`, `δ > 0`), for every prescribed decay rate `lam > 0`, the explicit
Slemrod–Komornik feedback `K := slemrodFeedback U hU B hT hδ hlam hobs` generates a closed-loop
semigroup `S := closedLoopSemigroup U hU B K` satisfying `‖S.realOperator t u₀‖ ≤`
`M * exp (-lam * t) * ‖u₀‖`
for all `u₀ : H` and `t ≥ 0` (with `M > 0`). -/
theorem rapid_exponential_stabilization (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (B : E →L[ℂ] H) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hobs : ∀ φ : H, δ ^ 2 * ‖φ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖B.adjoint ((unitaryCLM U hU (-t)).adjoint φ)‖ ^ 2)
    {lam : ℝ} (hlam : 0 < lam) :
    let K := slemrodFeedback U hU B hT hδ hlam hobs
    ∃ M : ℝ, 0 < M ∧ ∀ u₀ : H, ∀ t : ℝ, 0 ≤ t →
      ‖(closedLoopSemigroup U hU B K).realOperator t u₀‖ ≤
        M * Real.exp (-lam * t) * ‖u₀‖ := by
  let D := slemrodGramian U hU B T lam
  let Deq := slemrodGramianEquiv U hU B hT hδ hlam hobs
  let Dinv : H →L[ℂ] H := Deq.symm.toContinuousLinearMap
  let K := slemrodFeedback U hU B hT hδ hlam hobs
  let S := closedLoopSemigroup U hU B K
  let c : ℝ := Real.exp (-2 * lam * T) * δ ^ 2
  have hc_pos : 0 < c := by positivity
  let M : ℝ := max 1 (Real.sqrt (‖D‖ * c⁻¹))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hM_sq : ‖D‖ * c⁻¹ ≤ M ^ 2 := by
    have hsqrt : Real.sqrt (‖D‖ * c⁻¹) ≤ M := le_max_right 1 _
    calc ‖D‖ * c⁻¹ = (Real.sqrt (‖D‖ * c⁻¹)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have h_dom_decay : ∀ v₀ ∈ U.domain, ∀ t : ℝ, 0 ≤ t →
      ‖S.realOperator t v₀‖ ≤ M * Real.exp (-lam * t) * ‖v₀‖ := by
    intro v₀ hv₀ t ht
    have hv₀_S : v₀ ∈ S.domain := by rw [closedLoopSemigroup_domain]; exact hv₀
    let v : ℝ → H := fun s ↦ S.realOperator s v₀
    let V : ℝ → ℝ := fun s ↦ RCLike.re ⟪Dinv (v s), v s⟫_ℂ
    have hv_mem : ∀ s : ℝ, v s ∈ U.domain := fun s ↦ by
      rw [← closedLoopSemigroup_domain U hU B K]
      exact S.realOperator_mem_domain hv₀_S
    have hv_deriv : ∀ s : ℝ, 0 < s →
        HasDerivAt v
          (U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ +
            B (K (v s))) s := fun s hs ↦ by
      have h_ici := S.realOperator_hasDerivWithinAt_Ici ⟨v₀, hv₀_S⟩ hs.le
      have hdom1 : v s ∈ S.generator.domain := by
        rw [S.generator_domain, closedLoopSemigroup_domain]; exact hv_mem s
      have h_at : HasDerivAt (fun r ↦ S.realOperator r v₀) (S.generator ⟨v s, hdom1⟩) s :=
        h_ici.hasDerivAt (Ici_mem_nhds hs)
      have hdom2 : v s ∈ ((((B.comp K).restrictScalars ℝ : H →L[ℝ] H) : H →ₗ[ℝ] H) +ᵥ
          U.toSemigroup.generator).domain := by
        rw [LinearPMap.vadd_domain, U.toSemigroup.generator_domain, ← U.domain_def]
        exact hv_mem s
      have hgen := LinearPMap.congr_fun (closedLoopSemigroup_generator U hU B K) hdom1 hdom2
      have hU_eq : U.toSemigroup.generator ⟨v s, by
          rw [U.toSemigroup.generator_domain, ← U.domain_def]; exact hv_mem s⟩ =
          U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ :=
        (LinearPMap.congr_fun U.generator_def _ _).symm
      have hsum_eq' : S.generator ⟨v s, hdom1⟩ =
          U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ + B (K (v s)) := by
        rw [hgen, LinearPMap.vadd_apply, hU_eq, add_comm]; rfl
      exact h_at.congr_deriv hsum_eq'
    have hV_cont : ContinuousOn V (Set.Ici 0) := by
      have hv_cont : ContinuousOn v (Set.Ici 0) := S.realOperator_continuousOn_Ici v₀
      have hD_cont : ContinuousOn (fun s ↦ Dinv (v s)) (Set.Ici 0) :=
        Dinv.continuous.comp_continuousOn hv_cont
      exact (RCLike.reCLM (K := ℂ)).continuous.comp_continuousOn (hD_cont.inner hv_cont)
    have hV_deriv : ∀ s : ℝ, 0 < s →
        HasDerivAt V (-2 * lam * V s - Real.exp (-2 * lam * T) *
          ‖B.adjoint (unitaryCLM U hU T (Deq.symm (v s)))‖ ^ 2 -
          ‖B.adjoint (Deq.symm (v s))‖ ^ 2) s := fun s hs ↦ by
      have hDinv_deriv : HasDerivAt (fun r ↦ Dinv (v r))
          (Dinv (U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ +
            B (K (v s)))) s :=
        ((Dinv.restrictScalars ℝ).hasFDerivAt (x := v s)).comp_hasDerivAt s (hv_deriv s hs)
      have h_inn : HasDerivAt (fun r ↦ ⟪Dinv (v r), v r⟫_ℂ)
          (⟪Dinv (v s), U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ +
            B (K (v s))⟫_ℂ +
          ⟪Dinv (U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ +
            B (K (v s))), v s⟫_ℂ) s :=
        hDinv_deriv.inner ℂ (hv_deriv s hs)
      have h_re := (RCLike.reCLM (K := ℂ)).hasFDerivAt.comp_hasDerivAt s h_inn
      have hDinv_sa := isSelfAdjoint_slemrodGramianEquiv_symm U hU B hT hδ hlam hobs
      have h_symm_d : ⟪Dinv (U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ +
            B (K (v s))), v s⟫_ℂ =
          ⟪U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ +
            B (K (v s)), Dinv (v s)⟫_ℂ :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hDinv_sa) _ (v s)
      have h_symm_re : RCLike.re ⟪Dinv (v s), U.generator ⟨v s, by
            rw [U.generator_domain]; exact hv_mem s⟩ + B (K (v s))⟫_ℂ =
          RCLike.re ⟪U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ +
            B (K (v s)), Dinv (v s)⟫_ℂ := by
        change (⟪Dinv (v s), _⟫_ℂ).re = (⟪_, Dinv (v s)⟫_ℂ).re
        rw [← Complex.conj_re, inner_conj_symm]
      have hBK : RCLike.re ⟪B (K (v s)), Dinv (v s)⟫_ℂ = -‖B.adjoint (Deq.symm (v s))‖ ^ 2 := by
        change (⟪B (-B.adjoint (Deq.symm (v s))), Dinv (v s)⟫_ℂ).re = _
        rw [map_neg, inner_neg_left, Complex.neg_re, ← ContinuousLinearMap.adjoint_inner_right]
        change -RCLike.re ⟪B.adjoint (Deq.symm (v s)), B.adjoint (Deq.symm (v s))⟫_ℂ = _
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      have hcomm_id := two_mul_re_inner_generator_slemrodGramianEquiv_symm U hU B hT hδ hlam hobs
        (hv_mem s)
      have hderiv_val : (RCLike.reCLM (K := ℂ))
          (⟪Dinv (v s), U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ +
            B (K (v s))⟫_ℂ +
          ⟪Dinv (U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ +
            B (K (v s))), v s⟫_ℂ) =
          -2 * lam * V s - Real.exp (-2 * lam * T) *
            ‖B.adjoint (unitaryCLM U hU T (Deq.symm (v s)))‖ ^ 2 -
            ‖B.adjoint (Deq.symm (v s))‖ ^ 2 := by
        have hre_add : (RCLike.reCLM (K := ℂ))
            (⟪Dinv (v s), U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ +
              B (K (v s))⟫_ℂ +
            ⟪Dinv (U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ +
              B (K (v s))), v s⟫_ℂ) =
            RCLike.re ⟪Dinv (v s), U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ +
              B (K (v s))⟫_ℂ +
            RCLike.re ⟪Dinv (U.generator ⟨v s, by rw [U.generator_domain]; exact hv_mem s⟩ +
              B (K (v s))), v s⟫_ℂ :=
          map_add (RCLike.reCLM (K := ℂ)) _ _
        rw [hre_add, h_symm_re, h_symm_d, ← two_mul, inner_add_left, map_add, mul_add, hBK]
        change 2 * RCLike.re ⟪U.generator ⟨v s, _⟩, Deq.symm (v s)⟫_ℂ +
            2 * (-‖B.adjoint (Deq.symm (v s))‖ ^ 2) = _
        rw [hcomm_id]
        change -2 * lam * V s - Real.exp (-2 * lam * T) *
            ‖B.adjoint (unitaryCLM U hU T (Deq.symm (v s)))‖ ^ 2 +
            ‖B.adjoint (Deq.symm (v s))‖ ^ 2 + 2 * (-‖B.adjoint (Deq.symm (v s))‖ ^ 2) = _
        ring
      exact (h_re.congr_deriv hderiv_val : HasDerivAt _ _ s)
    let g : ℝ → ℝ := fun s ↦ Real.exp (2 * lam * s) * V s
    have hg_cont : ContinuousOn g (Set.Ici 0) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hV_cont
    have hg_deriv : ∀ s ∈ interior (Set.Ici (0 : ℝ)), deriv g s ≤ 0 := fun s hs ↦ by
      rw [interior_Ici] at hs
      have hexp_s : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * lam * r))
          (Real.exp (2 * lam * s) * (2 * lam)) s := by
        have h1 : HasDerivAt (fun r : ℝ ↦ (2 * lam) * r) (2 * lam) s :=
          ((hasDerivAt_id s).const_mul (2 * lam)).congr_deriv (mul_one _)
        exact h1.exp
      have hg_at : HasDerivAt g
          (Real.exp (2 * lam * s) * (2 * lam) * V s + Real.exp (2 * lam * s) *
            (-2 * lam * V s - Real.exp (-2 * lam * T) *
              ‖B.adjoint (unitaryCLM U hU T (Deq.symm (v s)))‖ ^ 2 -
              ‖B.adjoint (Deq.symm (v s))‖ ^ 2)) s :=
        hexp_s.mul (hV_deriv s hs)
      rw [hg_at.deriv]
      have h_le : Real.exp (2 * lam * s) * (2 * lam) * V s + Real.exp (2 * lam * s) *
          (-2 * lam * V s - Real.exp (-2 * lam * T) *
            ‖B.adjoint (unitaryCLM U hU T (Deq.symm (v s)))‖ ^ 2 -
            ‖B.adjoint (Deq.symm (v s))‖ ^ 2) =
          -Real.exp (2 * lam * s) * (Real.exp (-2 * lam * T) *
            ‖B.adjoint (unitaryCLM U hU T (Deq.symm (v s)))‖ ^ 2 +
            ‖B.adjoint (Deq.symm (v s))‖ ^ 2) := by ring
      rw [h_le]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_nonneg _))
        (add_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    have hg_anti : AntitoneOn g (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_cont ?_ hg_deriv
      intro s hs
      rw [interior_Ici] at hs
      have hexp_s : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (2 * lam * r)) s :=
        ((differentiableAt_id).const_mul (2 * lam)).exp
      exact (hexp_s.mul (hV_deriv s hs).differentiableAt).differentiableWithinAt
    have hg_le : g t ≤ g 0 := hg_anti (mem_Ici.mpr le_rfl) ht ht
    have hV_le : V t ≤ Real.exp (-2 * lam * t) * V 0 := by
      have hg0 : g 0 = V 0 := by simp [g]
      have hgt : g t = Real.exp (2 * lam * t) * V t := rfl
      rw [hg0, hgt] at hg_le
      calc V t = Real.exp (-2 * lam * t) * (Real.exp (2 * lam * t) * V t) := by
            rw [← mul_assoc, ← Real.exp_add, show -2 * lam * t + 2 * lam * t = 0 by ring,
              Real.exp_zero, one_mul]
        _ ≤ Real.exp (-2 * lam * t) * V 0 := mul_le_mul_of_nonneg_left hg_le (Real.exp_nonneg _)
    have hlow := norm_sq_le_opNorm_mul_re_inner_slemrodGramianEquiv_symm U hU B hT hδ hlam hobs
      (v t)
    have hhigh := re_inner_slemrodGramianEquiv_symm_le U hU B hT hδ hlam hobs v₀
    have hv0_eq : v 0 = v₀ := S.realOperator_zero_apply v₀
    have hV0_le : V 0 ≤ c⁻¹ * ‖v₀‖ ^ 2 := by
      change RCLike.re ⟪Deq.symm (v 0), v 0⟫_ℂ ≤ c⁻¹ * ‖v₀‖ ^ 2
      rw [hv0_eq]
      exact hhigh
    have hsq_bound : ‖v t‖ ^ 2 ≤ (M * Real.exp (-lam * t) * ‖v₀‖) ^ 2 := by
      calc ‖v t‖ ^ 2 ≤ ‖D‖ * V t := hlow
        _ ≤ ‖D‖ * (Real.exp (-2 * lam * t) * V 0) :=
            mul_le_mul_of_nonneg_left hV_le (norm_nonneg D)
        _ ≤ ‖D‖ * (Real.exp (-2 * lam * t) * (c⁻¹ * ‖v₀‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV0_le (Real.exp_nonneg _))
              (norm_nonneg D)
        _ = (‖D‖ * c⁻¹) * (Real.exp (-lam * t) ^ 2 * ‖v₀‖ ^ 2) := by
            rw [← Real.exp_natCast_mul]; ring_nf
        _ ≤ M ^ 2 * (Real.exp (-lam * t) ^ 2 * ‖v₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hM_sq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = (M * Real.exp (-lam * t) * ‖v₀‖) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_bound
  refine ⟨M, hM_pos, fun u₀ t ht ↦ ?_⟩
  have hdense : Dense (U.domain : Set H) := by
    rw [U.domain_def]; exact U.toSemigroup.dense_domain
  have hclosed : IsClosed {x : H | ‖S.realOperator t x‖ ≤ M * Real.exp (-lam * t) * ‖x‖} :=
    isClosed_le ((S.realOperator t).continuous.norm) (continuous_const.mul continuous_norm)
  exact (hdense.closure_eq ▸ hclosed.closure_subset_iff.mpr
    (fun x hx ↦ h_dom_decay x hx t ht) : Set.univ ⊆ _) (Set.mem_univ u₀)

end SlemrodGramian

end Semigroups
