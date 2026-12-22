/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup

import TauCeti.Analysis.Convex.LogConcave
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Killed Heat Semigroup on Measurable Sets and Prékopa–Leindler Log-Concavity

Formalizes the killed heat step operator `F_Ω(τ) = R_Ω ∘ P_τ ∘ E_Ω` on `L²(Ω)` for measurable
sets `Ω` in a finite-dimensional real inner product space `E`, identifies the powers
`F_Ω(τ)^n 1_Ω` with the iterated killed heat kernel `k_Ω^(n)`, and proves Prékopa–Leindler
log-concavity of `⟪1_Ω, F_Ω(τ)^n 1_Ω⟫_ℝ` by induction on `n` under standard Lean axioms.

## Main declarations

* `Spectral.extendByZeroL2`, `Spectral.restrictL2`: zero-extension `L²(Ω) → L²(E)` and restriction
  `L²(E) → L²(Ω)`, adjoint to one another with `restrictL2 Ω ∘ extendByZeroL2 hΩ = id`.
* `Spectral.isSelfAdjoint_heatSemigroup_realOperator`,
  `Spectral.heatSemigroup_realOperator_nonneg`, `Spectral.heatSemigroup_realOperator_le_one`:
  self-adjointness and Loewner bounds `0 ≤ P_τ ≤ 1` for the Euclidean heat semigroup on `L²(E)`.
* `Spectral.killedHeatOp`, `Spectral.isSelfAdjoint_killedHeatOp`,
  `Spectral.killedHeatOp_nonneg`, `Spectral.killedHeatOp_le_one`,
  `Spectral.norm_killedHeatOp_le_one`: the killed heat step `F_Ω(τ)` on `L²(Ω)` and its operator
  bounds `0 ≤ F_Ω(τ) ≤ 1`, `‖F_Ω(τ)‖ ≤ 1`.
* `Spectral.oneLp`, `Spectral.iteratedHeatKernelOn`, `Spectral.killedHeatOp_pow_oneLp_ae_eq`,
  `Spectral.inner_oneLp_killedHeatOp_pow_oneLp`: indicator function `1_Ω ∈ L²(Ω)` and the
  iterated killed heat kernel representation of `F_Ω(τ)^n 1_Ω` and `⟪1_Ω, F_Ω(τ)^n 1_Ω⟫_ℝ`.
* `Spectral.iteratedHeatKernelOn_prekopaLeindler_pointwise`,
  `Spectral.inner_oneLp_killedHeatOp_pow_oneLp_prekopaLeindler`,
  `Spectral.inner_oneLp_killedHeatOp_pow_oneLp_prekopaLeindler_smul_add`: Prékopa–Leindler
  log-concavity for `k_Ω^(n)` and `⟪1_Ω, F_Ω(τ)^n 1_Ω⟫_ℝ`.

## References

* Trí Minh Lê, Khai-Hoan Nguyen-Dang, *Impossibility of a nontrivial Brunn--Minkowski inequality
  for higher Dirichlet eigenvalue*, arXiv:2607.04418 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Spectral

open Filter _root_.MeasureTheory Real Set TauCeti TauCeti.Semigroups
open scoped Convolution ENNReal InnerProductSpace NNReal Pointwise

/-! ### Extension by Zero and Restriction on `L²` -/

section ExtendRestrict

variable {E : Type*} [MeasureSpace E]

/-- Zero-extension of `L²(Ω)` into `L²(E)` as a continuous linear map. -/
def extendByZeroL2 {Ω : Set E} (hΩ : MeasurableSet Ω) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top
    (by rw [Measure.restrict_univ, one_smul])).comp
    (extendByZeroLpₗᵢ ℝ volume hΩ.nullMeasurableSet (Set.subset_univ Ω)).toContinuousLinearMap

/-- Restriction of `L²(E)` to `L²(Ω)` as a continuous linear map. -/
def restrictL2 (Ω : Set E) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top
    (by rw [one_smul]; exact Measure.restrict_le_self)

/-- Almost-everywhere values of `extendByZeroL2 hΩ f` equal the indicator `Ω.indicator f`. -/
theorem coeFn_extendByZeroL2 {Ω : Set E} (hΩ : MeasurableSet Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    (extendByZeroL2 hΩ f : E → ℝ) =ᵐ[volume] Ω.indicator (f : E → ℝ) := by
  have h1 : (extendByZeroL2 hΩ f : E → ℝ) =ᵐ[volume]
      ((extendByZeroLpₗᵢ ℝ volume hΩ.nullMeasurableSet (Set.subset_univ Ω) f :
        Lp ℝ 2 (volume.restrict Set.univ)) : E → ℝ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _
  exact h1.trans ((coeFn_extendByZeroLpₗᵢ ℝ hΩ.nullMeasurableSet (Set.subset_univ Ω) f).filter_mono
    (le_of_eq (congrArg ae Measure.restrict_univ.symm)))

/-- Almost-everywhere values of `restrictL2 Ω g` agree with `g` on `Ω`. -/
theorem coeFn_restrictL2 (Ω : Set E) (g : Lp ℝ 2 (volume : Measure E)) :
    (restrictL2 Ω g : E → ℝ) =ᵐ[volume.restrict Ω] (g : E → ℝ) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ g

/-- Zero-extension is an `L²` isometry. -/
theorem norm_extendByZeroL2 {Ω : Set E} (hΩ : MeasurableSet Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    ‖extendByZeroL2 hΩ f‖ = ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_extendByZeroL2 hΩ f),
    eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet, ← Lp.norm_def]

/-- Restriction to `Ω` is an `L²` contraction. -/
theorem norm_restrictL2_le (Ω : Set E) (g : Lp ℝ 2 (volume : Measure E)) :
    ‖restrictL2 Ω g‖ ≤ ‖g‖ := by
  have hnorm : ‖restrictL2 (E := E) Ω‖ ≤ 1 := by
    refine (Lp.norm_LpToLpOfMeasureLeSMul_le ENNReal.one_ne_top _).trans_eq ?_
    simp
  exact ((restrictL2 Ω).le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg g) hnorm)

/-- Restricting the zero-extension of `f ∈ L²(Ω)` back to `Ω` recovers `f`. -/
@[simp]
theorem restrictL2_extendByZeroL2 {Ω : Set E} (hΩ : MeasurableSet Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    restrictL2 Ω (extendByZeroL2 hΩ f) = f := by
  refine Lp.ext ?_
  exact ((coeFn_restrictL2 Ω _).trans
    (ae_restrict_of_ae (coeFn_extendByZeroL2 hΩ f))).trans
    (indicator_ae_eq_restrict hΩ.nullMeasurableSet)

/-- Zero-extension and restriction are Hilbert adjoints on `L²`. -/
theorem inner_extendByZeroL2_eq_inner_restrictL2 {Ω : Set E} (hΩ : MeasurableSet Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) (g : Lp ℝ 2 (volume : Measure E)) :
    ⟪extendByZeroL2 hΩ f, g⟫_ℝ = ⟪f, restrictL2 Ω g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ x, ⟪(extendByZeroL2 hΩ f : E → ℝ) x, g x⟫_ℝ =
      ∫ x, Ω.indicator (fun y ↦ ⟪f y, g y⟫_ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_extendByZeroL2 hΩ f] with x hx
    by_cases hxΩ : x ∈ Ω <;> simp [hx, hxΩ]
  have h2 : ∫ x in Ω, ⟪f x, g x⟫_ℝ =
      ∫ x in Ω, ⟪f x, (restrictL2 Ω g : E → ℝ) x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_restrictL2 Ω g] with x hx
    rw [hx]
  rw [h1, integral_indicator hΩ, h2]

end ExtendRestrict

/-! ### Heat Semigroup Operator Properties and Killed Heat Step -/

section HeatAndKilledOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integrable_heatKernel_convolution_inner {τ : ℝ} (hτ : 0 < τ)
    (f g : Lp ℝ 2 (volume : Measure E)) :
    Integrable (fun p : E × E ↦ heatKernel τ p.2 * f (p.1 - p.2) * g p.1)
      (volume.prod volume) := by
  have hk := integrable_heatKernel (E := E) hτ
  have hmeas : AEStronglyMeasurable
      (fun p : E × E ↦ heatKernel τ p.2 * f (p.1 - p.2) * g p.1) (volume.prod volume) := by
    have hconv := hk.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ)
      (Lp.aestronglyMeasurable f)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hconv
    exact hconv.mul
      ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hf2 : Integrable (fun x : E ↦ (f x) ^ 2) volume := by
    simpa [sq] using L2.integrable_inner (𝕜 := ℝ) f f
  have hg2 : Integrable (fun x : E ↦ (g x) ^ 2) volume := by
    simpa [sq] using L2.integrable_inner (𝕜 := ℝ) g g
  have hbound_pt (z x : E) :
      ‖heatKernel τ z * f (x - z) * g x‖ ≤
        heatKernel τ z * ((f (x - z) ^ 2 + g x ^ 2) / 2) := by
    have hk0 : 0 ≤ heatKernel τ z := (heatKernel_pos hτ z).le
    rw [mul_assoc, norm_mul, norm_of_nonneg hk0]
    refine mul_le_mul_of_nonneg_left ?_ hk0
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f (x - z)| - |g x|), sq_abs (f (x - z)), sq_abs (g x)]
  refine (integrable_prod_iff' hmeas).2 ⟨Eventually.of_forall fun z ↦ ?_, ?_⟩
  · have hdom : Integrable (fun x ↦ heatKernel τ z * ((f (x - z) ^ 2 + g x ^ 2) / 2)) volume :=
      (((hf2.comp_sub_right z).add hg2).div_const 2).const_mul _
    have hsm : AEStronglyMeasurable (fun x ↦ heatKernel τ z * f (x - z) * g x) volume :=
      (aestronglyMeasurable_const.mul
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume z).quasiMeasurePreserving)).mul
        (Lp.aestronglyMeasurable g)
    exact hdom.mono' hsm (Eventually.of_forall (hbound_pt z))
  · refine (hk.mul_const (((∫ x, f x ^ 2) + ∫ x, g x ^ 2) / 2)).mono'
      hmeas.prod_swap.norm.integral_prod_right' (Eventually.of_forall fun z ↦ ?_)
    have hint_norm : 0 ≤ ∫ x, ‖heatKernel τ z * f (x - z) * g x‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hint_norm]
    have hdom : Integrable (fun x ↦ heatKernel τ z * ((f (x - z) ^ 2 + g x ^ 2) / 2)) volume :=
      (((hf2.comp_sub_right z).add hg2).div_const 2).const_mul _
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom
      (Eventually.of_forall (hbound_pt z))).trans_eq ?_
    simp only [integral_const_mul, integral_div]
    rw [integral_add (hf2.comp_sub_right z) hg2,
      integral_sub_right_eq_self (μ := (volume : Measure E)) (fun x ↦ f x ^ 2) z]

private theorem inner_heatSemigroup_realOperator_pos {τ : ℝ} (hτ : 0 < τ)
    (f g : Lp ℝ 2 (volume : Measure E)) :
    ⟪(heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ f, g⟫_ℝ =
      ∫ z, ∫ y, heatKernel τ z * f y * g (y + z) := by
  have ht : τ.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hτ).ne'
  have hcoe : (τ.toNNReal : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  have hae : ((heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ f :
      E → ℝ) =ᵐ[volume] heatKernel τ ⋆ (f : E → ℝ) := by
    rw [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    simpa only [hcoe] using heatSemigroup_ae_eq_convolution_coeFn (E := E) (F := ℝ) (p := 2)
      (by norm_num) ht f
  have h1 : ⟪(heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ f, g⟫_ℝ =
      ∫ x, ∫ z, heatKernel τ z * f (x - z) * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm, convolution_def, ← integral_mul_const]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [h1, integral_integral_swap (integrable_heatKernel_convolution_inner hτ f g)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [← integral_add_right_eq_self (fun x ↦ heatKernel τ z * f (x - z) * g x) z]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [add_sub_cancel_right]

/-- The Euclidean heat semigroup operator `P_τ` on `L²(E)` is self-adjoint for every `τ : ℝ`. -/
theorem isSelfAdjoint_heatSemigroup_realOperator (τ : ℝ) :
    IsSelfAdjoint ((heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ) := by
  by_cases hτ : 0 < τ
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro f g
    simp only [ContinuousLinearMap.coe_coe]
    rw [inner_heatSemigroup_realOperator_pos hτ f g, real_inner_comm,
      inner_heatSemigroup_realOperator_pos hτ g f,
      ← integral_neg_eq_self (fun z ↦ ∫ y, heatKernel τ z * g y * f (y + z))]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← integral_add_right_eq_self (fun y ↦ heatKernel τ (-z) * g y * f (y + -z)) z]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [heatKernel_neg, add_assoc, add_neg_cancel, add_zero]
    ring
  · rw [StronglyContinuousSemigroup.realOperator_of_nonpos _ (not_lt.1 hτ)]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y ↦ rfl

/-- The Euclidean heat semigroup operator `P_τ` on `L²(E)` is positive semidefinite. -/
theorem heatSemigroup_realOperator_nonneg (τ : ℝ) :
    0 ≤ (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_heatSemigroup_realOperator τ, fun f ↦ ?_⟩
  by_cases hτ : 0 < τ
  · have hhalf : 0 ≤ τ / 2 := by positivity
    have hsplit : (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ =
        ((heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator (τ / 2)).comp
          ((heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator (τ / 2)) := by
      rw [← StronglyContinuousSemigroup.realOperator_add _ (τ / 2) (τ / 2) hhalf hhalf,
        add_halves]
    have hsym : ∀ u v,
        ⟪(heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator (τ / 2) u,
          v⟫_ℝ =
        ⟪u, (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator (τ / 2)
          v⟫_ℝ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
        (isSelfAdjoint_heatSemigroup_realOperator (E := E) (τ / 2))
    rw [hsplit, ContinuousLinearMap.comp_apply, hsym _ f]
    exact real_inner_self_nonneg
  · rw [StronglyContinuousSemigroup.realOperator_of_nonpos _ (not_lt.1 hτ),
      ContinuousLinearMap.id_apply]
    exact real_inner_self_nonneg

/-- The Euclidean heat semigroup operator `P_τ` on `L²(E)` satisfies `P_τ ≤ 1`. -/
theorem heatSemigroup_realOperator_le_one (τ : ℝ) :
    (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  refine ⟨ContinuousLinearMap.isPositive_one.isSelfAdjoint.sub
      (isSelfAdjoint_heatSemigroup_realOperator τ), fun f ↦ ?_⟩
  rw [sub_apply, one_apply_eq_self, inner_sub_left, sub_nonneg, real_inner_self_eq_norm_sq]
  have hnorm : ‖(heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ f‖ ≤
      ‖f‖ :=
    ((heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ |>.le_opNorm f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (ContractionSemigroup.contracting_real _ τ))
  calc ⟪(heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ f, f⟫_ℝ
      ≤ ‖(heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ f‖ * ‖f‖ :=
        real_inner_le_norm _ _
    _ ≤ ‖f‖ * ‖f‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg f)
    _ = ‖f‖ ^ 2 := (sq _).symm

/-- The killed heat step operator `F_Ω(τ) = R_Ω ∘ P_τ ∘ E_Ω` on `L²(Ω)`. -/
def killedHeatOp {Ω : Set E} (hΩ : MeasurableSet Ω) (τ : ℝ) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  restrictL2 Ω ∘L (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ ∘L
    extendByZeroL2 hΩ

/-- Defining composition formula for `killedHeatOp`. -/
theorem killedHeatOp_def {Ω : Set E} (hΩ : MeasurableSet Ω) (τ : ℝ) :
    killedHeatOp hΩ τ =
      restrictL2 Ω ∘L (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ ∘L
        extendByZeroL2 hΩ := by
  rfl

/-- For `τ ≤ 0`, the killed heat step operator reduces to the identity on `L²(Ω)`. -/
theorem killedHeatOp_nonpos {Ω : Set E} (hΩ : MeasurableSet Ω) {τ : ℝ} (hτ : τ ≤ 0) :
    killedHeatOp hΩ τ = 1 := by
  ext f
  rw [killedHeatOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    StronglyContinuousSemigroup.realOperator_of_nonpos _ hτ, ContinuousLinearMap.id_apply,
    restrictL2_extendByZeroL2, one_apply_eq_self]

/-- The killed heat step operator `F_Ω(τ)` on `L²(Ω)` is self-adjoint. -/
theorem isSelfAdjoint_killedHeatOp {Ω : Set E} (hΩ : MeasurableSet Ω) (τ : ℝ) :
    IsSelfAdjoint (killedHeatOp hΩ τ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  have hsym : ∀ u v,
      ⟪(heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ u, v⟫_ℝ =
        ⟪u, (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ v⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_heatSemigroup_realOperator (E := E) τ)
  change ⟪killedHeatOp hΩ τ f, g⟫_ℝ = ⟪f, killedHeatOp hΩ τ g⟫_ℝ
  rw [killedHeatOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, real_inner_comm,
    ← inner_extendByZeroL2_eq_inner_restrictL2 hΩ g, real_inner_comm, hsym,
    inner_extendByZeroL2_eq_inner_restrictL2 hΩ f]

/-- The killed heat step operator `F_Ω(τ)` satisfies `0 ≤ F_Ω(τ)`. -/
theorem killedHeatOp_nonneg {Ω : Set E} (hΩ : MeasurableSet Ω) (τ : ℝ) :
    0 ≤ killedHeatOp hΩ τ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_killedHeatOp hΩ τ, fun f ↦ ?_⟩
  have hP := ((ContinuousLinearMap.isPositive_iff' _).1
    (ContinuousLinearMap.nonneg_iff_isPositive.1
      (heatSemigroup_realOperator_nonneg (E := E) τ))).2
  rw [killedHeatOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    real_inner_comm, ← inner_extendByZeroL2_eq_inner_restrictL2 hΩ f, real_inner_comm]
  exact hP (extendByZeroL2 hΩ f)

/-- The killed heat step operator `F_Ω(τ)` satisfies `F_Ω(τ) ≤ 1`. -/
theorem killedHeatOp_le_one {Ω : Set E} (hΩ : MeasurableSet Ω) (τ : ℝ) :
    killedHeatOp hΩ τ ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  refine ⟨ContinuousLinearMap.isPositive_one.isSelfAdjoint.sub (isSelfAdjoint_killedHeatOp hΩ τ),
    fun f ↦ ?_⟩
  have hP := ((ContinuousLinearMap.isPositive_iff' _).1
    (ContinuousLinearMap.le_def.1 (heatSemigroup_realOperator_le_one (E := E) τ))).2
  have hsub := hP (extendByZeroL2 hΩ f)
  rw [sub_apply, one_apply_eq_self, inner_sub_left, sub_nonneg,
    real_inner_self_eq_norm_sq, norm_extendByZeroL2, ← real_inner_self_eq_norm_sq] at hsub
  rw [killedHeatOp_def, sub_apply, one_apply_eq_self,
    inner_sub_left, sub_nonneg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    real_inner_comm, ← inner_extendByZeroL2_eq_inner_restrictL2 hΩ f, real_inner_comm]
  exact hsub

/-- The killed heat step operator `F_Ω(τ)` is a contraction: `‖F_Ω(τ)‖ ≤ 1`. -/
theorem norm_killedHeatOp_le_one {Ω : Set E} (hΩ : MeasurableSet Ω) (τ : ℝ) :
    ‖killedHeatOp hΩ τ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [killedHeatOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, one_mul]
  refine (norm_restrictL2_le Ω _).trans ?_
  have hP : ‖(heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ
      (extendByZeroL2 hΩ f)‖ ≤ ‖extendByZeroL2 hΩ f‖ :=
    ((heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ |>.le_opNorm
      (extendByZeroL2 hΩ f)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ContractionSemigroup.contracting_real _ τ))
  exact hP.trans_eq (norm_extendByZeroL2 hΩ f)

end HeatAndKilledOp

/-! ### Indicator `1_Ω`, Iterated Heat Kernel, and Prékopa–Leindler Induction -/

section IndicatorL2

variable {E : Type*} [MeasureSpace E]

/-- The constant function `1` on a finite-volume set `Ω`, as an element of `L²(Ω)`. -/
def oneLp {Ω : Set E} (hΩ : volume Ω < ∞) : Lp ℝ 2 (volume.restrict Ω) :=
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ.ne
  (memLp_const (1 : ℝ)).toLp _

/-- Almost-everywhere values of `oneLp hΩ` equal `1` on `Ω`. -/
theorem coeFn_oneLp {Ω : Set E} (hΩ : volume Ω < ∞) :
    (oneLp hΩ : E → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℝ) :=
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ.ne
  MemLp.coeFn_toLp (memLp_const (1 : ℝ))

/-- The `L²(Ω)` inner product against `oneLp hΩ` equals the set integral over `Ω`. -/
theorem inner_oneLp_eq_integral {Ω : Set E} (hΩ : volume Ω < ∞)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪oneLp hΩ, f⟫_ℝ = ∫ x in Ω, f x := by
  rw [L2.inner_def]
  refine integral_congr_ae ((coeFn_oneLp hΩ).mono fun x hx ↦ ?_)
  simp [hx]

end IndicatorL2

section IteratedKernelAndPrekopaLeindler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `n`-th iterated killed heat kernel `k_Ω^(n)` on `Ω` at step size `τ`. -/
def iteratedHeatKernelOn (Ω : Set E) (τ : ℝ) : ℕ → E → ℝ
  | 0 => Ω.indicator fun _ ↦ 1
  | n + 1 => Ω.indicator fun z ↦ ∫ y, heatKernel τ (z - y) * iteratedHeatKernelOn Ω τ n y

/-- Step `0` of `iteratedHeatKernelOn` is the indicator of `Ω`. -/
theorem iteratedHeatKernelOn_zero (Ω : Set E) (τ : ℝ) :
    iteratedHeatKernelOn Ω τ 0 = Ω.indicator fun _ ↦ (1 : ℝ) := by
  rfl

/-- Step `n + 1` of `iteratedHeatKernelOn` convolves `k_Ω^(n)` with `K_τ` and restricts to `Ω`. -/
theorem iteratedHeatKernelOn_succ (Ω : Set E) (τ : ℝ) (n : ℕ) :
    iteratedHeatKernelOn Ω τ (n + 1) =
      Ω.indicator fun z ↦ ∫ y, heatKernel τ (z - y) * iteratedHeatKernelOn Ω τ n y := by
  rfl

/-- The iterated killed heat kernel vanishes outside `Ω`. -/
theorem iteratedHeatKernelOn_eq_zero_of_notMem {Ω : Set E} {τ : ℝ} {n : ℕ} {x : E}
    (hx : x ∉ Ω) :
    iteratedHeatKernelOn Ω τ n x = 0 := by
  cases n
  · exact Set.indicator_of_notMem hx _
  · exact Set.indicator_of_notMem hx _

/-- The iterated killed heat kernel is pointwise nonnegative for `τ > 0`. -/
theorem iteratedHeatKernelOn_nonneg {Ω : Set E} {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (x : E) :
    0 ≤ iteratedHeatKernelOn Ω τ n x := by
  induction n generalizing x with
  | zero => exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  | succ n ih =>
    exact Set.indicator_nonneg
      (fun z _ ↦ integral_nonneg fun y ↦ mul_nonneg (heatKernel_pos hτ _).le (ih y)) x

private theorem iteratedHeatKernelOn_measurable_and_le_one {Ω : Set E} {τ : ℝ} (hτ : 0 < τ)
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) :
    ∀ n : ℕ, Measurable (iteratedHeatKernelOn Ω τ n) ∧
      ∀ x : E, iteratedHeatKernelOn Ω τ n x ≤ 1 := by
  intro n
  induction n with
  | zero =>
    refine ⟨measurable_const.indicator hΩ, fun x ↦ ?_⟩
    by_cases hx : x ∈ Ω <;> simp [iteratedHeatKernelOn_zero, hx]
  | succ n ih =>
    rcases ih with ⟨ih_meas, ih_le⟩
    have hk_int : Integrable (iteratedHeatKernelOn Ω τ n) volume := by
      have hind_int : Integrable (Ω.indicator fun _ ↦ (1 : ℝ)) volume :=
        (integrable_indicator_iff hΩ).2 (integrableOn_const hΩ_fin.ne)
      refine hind_int.mono' ih_meas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (iteratedHeatKernelOn_nonneg hτ n y)]
      by_cases hy : y ∈ Ω
      · simpa [hy] using ih_le y
      · simp [iteratedHeatKernelOn_eq_zero_of_notMem hy, hy]
    set C : ℝ := (4 * π * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    have hcont : Continuous fun z : E ↦
        ∫ y, heatKernel τ (z - y) * iteratedHeatKernelOn Ω τ n y := by
      refine continuous_of_dominated (bound := fun y ↦ C * iteratedHeatKernelOn Ω τ n y)
        (fun z ↦ ?_) (fun z ↦ ?_) (hk_int.const_mul C) (Eventually.of_forall fun y ↦ ?_)
      · exact (((contDiff_heatKernel (k := ⊤) τ).continuous.measurable.comp
          (measurable_const.sub measurable_id)).mul ih_meas).aestronglyMeasurable
      · filter_upwards with y
        have hk0 : 0 ≤ heatKernel τ (z - y) := (heatKernel_pos hτ _).le
        have hkn0 : 0 ≤ iteratedHeatKernelOn Ω τ n y := iteratedHeatKernelOn_nonneg hτ n y
        rw [Real.norm_of_nonneg (mul_nonneg hk0 hkn0)]
        exact mul_le_mul_of_nonneg_right (heatKernel_le hτ (z - y)) hkn0
      · exact ((contDiff_heatKernel (k := ⊤) τ).continuous.comp
          (continuous_id.sub continuous_const)).mul continuous_const
    refine ⟨hcont.measurable.indicator hΩ, fun x ↦ ?_⟩
    by_cases hx : x ∈ Ω
    · rw [iteratedHeatKernelOn_succ, Set.indicator_of_mem hx]
      have hker : Integrable (fun y ↦ heatKernel τ (x - y)) volume :=
        (integrable_heatKernel hτ).comp_sub_left x
      have hint_prod : Integrable (fun y ↦ heatKernel τ (x - y) * iteratedHeatKernelOn Ω τ n y)
          volume := by
        refine (hk_int.const_mul C).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
        · exact (((contDiff_heatKernel (k := ⊤) τ).continuous.measurable.comp
            (measurable_const.sub measurable_id)).mul ih_meas).aestronglyMeasurable
        · have hk0 : 0 ≤ heatKernel τ (x - y) := (heatKernel_pos hτ _).le
          have hkn0 : 0 ≤ iteratedHeatKernelOn Ω τ n y := iteratedHeatKernelOn_nonneg hτ n y
          rw [Real.norm_of_nonneg (mul_nonneg hk0 hkn0)]
          exact mul_le_mul_of_nonneg_right (heatKernel_le hτ (x - y)) hkn0
      refine (integral_mono hint_prod hker fun y ↦ ?_).trans_eq ?_
      · exact mul_le_of_le_one_right (heatKernel_pos hτ _).le (ih_le y)
      · rw [integral_sub_left_eq_self (heatKernel τ) volume x, integral_heatKernel hτ]
    · rw [iteratedHeatKernelOn_eq_zero_of_notMem hx]
      exact zero_le_one

/-- For `τ > 0` and measurable finite-volume `Ω`, the iterated killed heat kernel is
bounded above by `1`. -/
theorem iteratedHeatKernelOn_le_one {Ω : Set E} {τ : ℝ} (hτ : 0 < τ) (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω < ∞) (n : ℕ) (x : E) :
    iteratedHeatKernelOn Ω τ n x ≤ 1 :=
  (iteratedHeatKernelOn_measurable_and_le_one hτ hΩ hΩ_fin n).2 x

/-- For `τ > 0` and measurable finite-volume `Ω`, `iteratedHeatKernelOn Ω τ n` is
measurable. -/
theorem measurable_iteratedHeatKernelOn {Ω : Set E} {τ : ℝ} (hτ : 0 < τ) (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω < ∞) (n : ℕ) :
    Measurable (iteratedHeatKernelOn Ω τ n) :=
  (iteratedHeatKernelOn_measurable_and_le_one hτ hΩ hΩ_fin n).1

private theorem memLp_iteratedHeatKernelOn {Ω : Set E} {τ : ℝ} (hτ : 0 < τ)
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) (n : ℕ) :
    MemLp (iteratedHeatKernelOn Ω τ n) 2 volume := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ_fin.ne
  have hind : MemLp (Ω.indicator fun _ ↦ (1 : ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 (memLp_const (1 : ℝ))
  refine hind.mono' (measurable_iteratedHeatKernelOn hτ hΩ hΩ_fin n).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (iteratedHeatKernelOn_nonneg hτ n x)]
  by_cases hx : x ∈ Ω
  · simpa [hx] using iteratedHeatKernelOn_le_one hτ hΩ hΩ_fin n x
  · simp [iteratedHeatKernelOn_eq_zero_of_notMem hx, hx]

private theorem integrable_iteratedHeatKernelOn {Ω : Set E} {τ : ℝ} (hτ : 0 < τ)
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) (n : ℕ) :
    Integrable (iteratedHeatKernelOn Ω τ n) volume := by
  have hind : Integrable (Ω.indicator fun _ ↦ (1 : ℝ)) volume :=
    (integrable_indicator_iff hΩ).2 (integrableOn_const hΩ_fin.ne)
  refine hind.mono' (measurable_iteratedHeatKernelOn hτ hΩ hΩ_fin n).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (iteratedHeatKernelOn_nonneg hτ n x)]
  by_cases hx : x ∈ Ω
  · simpa [hx] using iteratedHeatKernelOn_le_one hτ hΩ hΩ_fin n x
  · simp [iteratedHeatKernelOn_eq_zero_of_notMem hx, hx]

private theorem integrable_heatKernel_mul_iteratedHeatKernelOn {Ω : Set E} {τ : ℝ} (hτ : 0 < τ)
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) (n : ℕ) (z : E) :
    Integrable (fun y ↦ heatKernel τ (z - y) * iteratedHeatKernelOn Ω τ n y) volume := by
  have hker : Integrable (fun y ↦ heatKernel τ (z - y)) volume :=
    (integrable_heatKernel hτ).comp_sub_left z
  have hm : AEStronglyMeasurable
      (fun y ↦ heatKernel τ (z - y) * iteratedHeatKernelOn Ω τ n y) volume :=
    (((contDiff_heatKernel (k := ⊤) τ).continuous.measurable.comp
      (measurable_const.sub measurable_id)).mul
      (measurable_iteratedHeatKernelOn hτ hΩ hΩ_fin n)).aestronglyMeasurable
  refine hker.mono' hm (Eventually.of_forall fun y ↦ ?_)
  have hk0 : 0 ≤ heatKernel τ (z - y) := (heatKernel_pos hτ _).le
  have hkn0 : 0 ≤ iteratedHeatKernelOn Ω τ n y := iteratedHeatKernelOn_nonneg hτ n y
  rw [Real.norm_of_nonneg (mul_nonneg hk0 hkn0)]
  exact mul_le_of_le_one_right hk0 (iteratedHeatKernelOn_le_one hτ hΩ hΩ_fin n y)

/-- The `n`-th iterate `F_Ω(τ)^n 1_Ω` is represented almost everywhere on `Ω` by
`iteratedHeatKernelOn Ω τ n`. -/
theorem killedHeatOp_pow_oneLp_ae_eq {Ω : Set E} {τ : ℝ} (hτ : 0 < τ)
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) (n : ℕ) :
    ((killedHeatOp hΩ τ ^ n) (oneLp hΩ_fin) : E → ℝ) =ᵐ[volume.restrict Ω]
      iteratedHeatKernelOn Ω τ n := by
  induction n with
  | zero =>
    rw [pow_zero, one_apply_eq_self, iteratedHeatKernelOn_zero]
    exact (coeFn_oneLp hΩ_fin).trans (indicator_ae_eq_restrict hΩ.nullMeasurableSet).symm
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, killedHeatOp_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    set u := (killedHeatOp hΩ τ ^ n) (oneLp hΩ_fin)
    set k := iteratedHeatKernelOn Ω τ n
    have hmem : MemLp k 2 volume := memLp_iteratedHeatKernelOn hτ hΩ hΩ_fin n
    have hu_ext : extendByZeroL2 hΩ u = hmem.toLp k := by
      refine Lp.ext ?_
      have h1 : (extendByZeroL2 hΩ u : E → ℝ) =ᵐ[volume] Ω.indicator (u : E → ℝ) :=
        coeFn_extendByZeroL2 hΩ u
      have h2 : Ω.indicator (u : E → ℝ) =ᵐ[volume] Ω.indicator k :=
        (ae_eq_restrict_iff_indicator_ae_eq hΩ).mp ih
      have h3 : Ω.indicator k = k :=
        Set.indicator_eq_self.2 fun x hx ↦ by
          by_contra hxΩ
          exact hx (iteratedHeatKernelOn_eq_zero_of_notMem hxΩ)
      exact (h1.trans h2).trans (h3.symm ▸ (MemLp.coeFn_toLp hmem).symm)
    have ht : τ.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hτ).ne'
    have hcoe : (τ.toNNReal : ℝ) = τ := Real.coe_toNNReal τ hτ.le
    have hconv : ((heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator τ
        (extendByZeroL2 hΩ u) : E → ℝ) =ᵐ[volume] heatKernel τ ⋆ k := by
      rw [hu_ext, StronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply]
      simpa only [hcoe] using heatSemigroup_ae_eq_convolution (E := E) (F := ℝ) (p := 2)
        (by norm_num) ht hmem
    have hres := (coeFn_restrictL2 Ω _).trans (ae_restrict_of_ae hconv)
    refine hres.trans ?_
    have hpt : (heatKernel τ ⋆ k) = fun z ↦ ∫ y, heatKernel τ (z - y) * k y := by
      ext z
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub_left_eq_self (fun w ↦ heatKernel τ w * k (z - w)) volume z]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [sub_sub_cancel]
    rw [hpt, iteratedHeatKernelOn_succ]
    exact (indicator_ae_eq_restrict hΩ.nullMeasurableSet).symm

/-- For `τ > 0`, `⟪1_Ω, F_Ω(τ)^n 1_Ω⟫_ℝ` equals the integral of `k_Ω^(n)` over `Ω`. -/
theorem inner_oneLp_killedHeatOp_pow_oneLp {Ω : Set E} {τ : ℝ} (hτ : 0 < τ)
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω < ∞) (n : ℕ) :
    ⟪oneLp hΩ_fin, (killedHeatOp hΩ τ ^ n) (oneLp hΩ_fin)⟫_ℝ =
      ∫ x in Ω, iteratedHeatKernelOn Ω τ n x := by
  rw [inner_oneLp_eq_integral]
  exact integral_congr_ae (killedHeatOp_pow_oneLp_ae_eq hτ hΩ hΩ_fin n)

/-- The quadratic form `⟪1_Ω, F_Ω(τ)^n 1_Ω⟫_ℝ` is nonnegative for every `τ : ℝ` and `n : ℕ`. -/
theorem inner_oneLp_killedHeatOp_pow_oneLp_nonneg {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω < ∞) (τ : ℝ) (n : ℕ) :
    0 ≤ ⟪oneLp hΩ_fin, (killedHeatOp hΩ τ ^ n) (oneLp hΩ_fin)⟫_ℝ := by
  by_cases hτ : 0 < τ
  · rw [inner_oneLp_killedHeatOp_pow_oneLp hτ hΩ hΩ_fin n]
    exact setIntegral_nonneg hΩ fun x _ ↦ iteratedHeatKernelOn_nonneg hτ n x
  · rw [killedHeatOp_nonpos hΩ (not_lt.1 hτ), one_pow, one_apply_eq_self]
    exact real_inner_self_nonneg

/-- Pointwise Prékopa–Leindler log-concavity of the iterated killed heat kernel `k_Ω^(n)` under
Minkowski convex combinations `(1 - θ) • Ω₀ + θ • Ω₁ ⊆ Ωθ` for `θ ∈ (0, 1)`. -/
theorem iteratedHeatKernelOn_prekopaLeindler_pointwise {Ω₀ Ω₁ Ωθ : Set E} {τ θ : ℝ}
    (hτ : 0 < τ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (h₀ : MeasurableSet Ω₀) (h₁ : MeasurableSet Ω₁) (hθm : MeasurableSet Ωθ)
    (h₀_fin : volume Ω₀ < ∞) (h₁_fin : volume Ω₁ < ∞) (hθ_fin : volume Ωθ < ∞)
    (hsub : (1 - θ) • Ω₀ + θ • Ω₁ ⊆ Ωθ) (n : ℕ) (x y : E) :
    (ENNReal.ofReal (iteratedHeatKernelOn Ω₀ τ n x)) ^ (1 - θ) *
      (ENNReal.ofReal (iteratedHeatKernelOn Ω₁ τ n y)) ^ θ ≤
      ENNReal.ofReal (iteratedHeatKernelOn Ωθ τ n ((1 - θ) • x + θ • y)) := by
  have hθ₀ : 0 < θ := hθ.1
  have hθ₁ : θ < 1 := hθ.2
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
  have hlcK : TauCeti.LogConcave fun p : E ↦ ENNReal.ofReal (heatKernel τ p) := by
    set c : ℝ := (4 * π * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    have hfun : (fun p : E ↦ ENNReal.ofReal (heatKernel τ p)) =
        (fun _ : E ↦ ENNReal.ofReal c) *
          fun p : E ↦ ENNReal.ofReal (Real.exp (-(4 * τ)⁻¹ * ‖p‖ ^ 2)) := by
      ext p
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), heatKernel_apply]
      congr 2
      ring_nf
    rw [hfun]
    exact (logConcave_const _).mul (logConcave_ofReal_exp_neg_mul_sq_norm (by positivity))
  induction n generalizing x y with
  | zero =>
    by_cases hx : x ∈ Ω₀
    · by_cases hy : y ∈ Ω₁
      · have hz : (1 - θ) • x + θ • y ∈ Ωθ :=
          hsub (Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy))
        simp [iteratedHeatKernelOn_zero, hx, hy, hz]
      · simp [iteratedHeatKernelOn_zero, hy, ENNReal.zero_rpow_of_pos hθ₀]
    · simp [iteratedHeatKernelOn_zero, hx, ENNReal.zero_rpow_of_pos h1θ]
  | succ n ih =>
    by_cases hx : x ∈ Ω₀
    · by_cases hy : y ∈ Ω₁
      · set z := (1 - θ) • x + θ • y
        have hz : z ∈ Ωθ :=
          hsub (Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy))
        rw [iteratedHeatKernelOn_succ, Set.indicator_of_mem hx,
          iteratedHeatKernelOn_succ, Set.indicator_of_mem hy,
          iteratedHeatKernelOn_succ, Set.indicator_of_mem hz]
        have hint₀ := integrable_heatKernel_mul_iteratedHeatKernelOn hτ h₀ h₀_fin n x
        have hint₁ := integrable_heatKernel_mul_iteratedHeatKernelOn hτ h₁ h₁_fin n y
        have hintθ := integrable_heatKernel_mul_iteratedHeatKernelOn hτ hθm hθ_fin n z
        rw [ofReal_integral_eq_lintegral_ofReal hint₀
            (Eventually.of_forall fun u ↦
              mul_nonneg (heatKernel_pos hτ _).le (iteratedHeatKernelOn_nonneg hτ n u)),
          ofReal_integral_eq_lintegral_ofReal hint₁
            (Eventually.of_forall fun v ↦
              mul_nonneg (heatKernel_pos hτ _).le (iteratedHeatKernelOn_nonneg hτ n v)),
          ofReal_integral_eq_lintegral_ofReal hintθ
            (Eventually.of_forall fun w ↦
              mul_nonneg (heatKernel_pos hτ _).le (iteratedHeatKernelOn_nonneg hτ n w))]
        have hm (Ω' : Set E) (hΩ' : MeasurableSet Ω') (hΩ'_fin : volume Ω' < ∞) (w : E) :
            Measurable fun u ↦
              ENNReal.ofReal (heatKernel τ (w - u) * iteratedHeatKernelOn Ω' τ n u) :=
          ENNReal.continuous_ofReal.measurable.comp
            (((contDiff_heatKernel (k := ⊤) τ).continuous.measurable.comp
              (measurable_const.sub measurable_id)).mul
              (measurable_iteratedHeatKernelOn hτ hΩ' hΩ'_fin n))
        have hPL := (Measure.hasPrekopaLeindler_def _ _).1
          (TauCeti.hasPrekopaLeindler_volume E hθ₀.le hθ₁.le)
          (hm Ω₀ h₀ h₀_fin x) (hm Ω₁ h₁ h₁_fin y) (hm Ωθ hθm hθ_fin z) fun u v ↦ by
            rw [ENNReal.ofReal_mul (heatKernel_pos hτ _).le,
              ENNReal.ofReal_mul (heatKernel_pos hτ _).le,
              ENNReal.ofReal_mul (heatKernel_pos hτ _).le,
              ENNReal.mul_rpow_of_nonneg _ _ h1θ.le,
              ENNReal.mul_rpow_of_nonneg _ _ hθ₀.le]
            have hker_le :
                (ENNReal.ofReal (heatKernel τ (x - u))) ^ (1 - θ) *
                  (ENNReal.ofReal (heatKernel τ (y - v))) ^ θ ≤
                  ENNReal.ofReal (heatKernel τ (z - ((1 - θ) • u + θ • v))) := by
              have hlin : z - ((1 - θ) • u + θ • v) = (1 - θ) • (x - u) + θ • (y - v) := by
                simp only [z]
                module
              rw [hlin]
              exact hlcK.rpow_mul_rpow_le h1θ.le hθ₀.le (sub_add_cancel 1 θ)
            calc (ENNReal.ofReal (heatKernel τ (x - u))) ^ (1 - θ) *
                  (ENNReal.ofReal (iteratedHeatKernelOn Ω₀ τ n u)) ^ (1 - θ) *
                  ((ENNReal.ofReal (heatKernel τ (y - v))) ^ θ *
                    (ENNReal.ofReal (iteratedHeatKernelOn Ω₁ τ n v)) ^ θ)
                = ((ENNReal.ofReal (heatKernel τ (x - u))) ^ (1 - θ) *
                    (ENNReal.ofReal (heatKernel τ (y - v))) ^ θ) *
                    ((ENNReal.ofReal (iteratedHeatKernelOn Ω₀ τ n u)) ^ (1 - θ) *
                      (ENNReal.ofReal (iteratedHeatKernelOn Ω₁ τ n v)) ^ θ) := by ring
              _ ≤ ENNReal.ofReal (heatKernel τ (z - ((1 - θ) • u + θ • v))) *
                    ENNReal.ofReal (iteratedHeatKernelOn Ωθ τ n ((1 - θ) • u + θ • v)) :=
                  mul_le_mul' hker_le (ih u v)
        simpa only [ENNReal.rpow_eq_pow] using hPL
      · rw [iteratedHeatKernelOn_eq_zero_of_notMem hy, ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_pos hθ₀, mul_zero]
        exact _root_.zero_le
    · rw [iteratedHeatKernelOn_eq_zero_of_notMem hx, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos h1θ, zero_mul]
      exact _root_.zero_le

/-- Prékopa–Leindler log-concavity of `⟪1_Ω, F_Ω(τ)^n 1_Ω⟫_ℝ` for Minkowski combinations
`(1 - θ) • Ω₀ + θ • Ω₁ ⊆ Ωθ` with `θ ∈ (0, 1)`. -/
theorem inner_oneLp_killedHeatOp_pow_oneLp_prekopaLeindler {Ω₀ Ω₁ Ωθ : Set E} {τ θ : ℝ}
    (hτ : 0 < τ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (h₀ : MeasurableSet Ω₀) (h₁ : MeasurableSet Ω₁) (hθm : MeasurableSet Ωθ)
    (h₀_fin : volume Ω₀ < ∞) (h₁_fin : volume Ω₁ < ∞) (hθ_fin : volume Ωθ < ∞)
    (hsub : (1 - θ) • Ω₀ + θ • Ω₁ ⊆ Ωθ) (n : ℕ) :
    ⟪oneLp h₀_fin, (killedHeatOp h₀ τ ^ n) (oneLp h₀_fin)⟫_ℝ ^ (1 - θ) *
      ⟪oneLp h₁_fin, (killedHeatOp h₁ τ ^ n) (oneLp h₁_fin)⟫_ℝ ^ θ ≤
      ⟪oneLp hθ_fin, (killedHeatOp hθm τ ^ n) (oneLp hθ_fin)⟫_ℝ := by
  have hθ₀ : 0 < θ := hθ.1
  have hθ₁ : θ < 1 := hθ.2
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
  have hI {Ω' : Set E} (hΩ' : MeasurableSet Ω') (hΩ'_fin : volume Ω' < ∞) :
      ⟪oneLp hΩ'_fin, (killedHeatOp hΩ' τ ^ n) (oneLp hΩ'_fin)⟫_ℝ =
        ∫ x, iteratedHeatKernelOn Ω' τ n x := by
    rw [inner_oneLp_killedHeatOp_pow_oneLp hτ hΩ' hΩ'_fin n,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        iteratedHeatKernelOn_eq_zero_of_notMem hx]
  have hnn₀ : 0 ≤ ⟪oneLp h₀_fin, (killedHeatOp h₀ τ ^ n) (oneLp h₀_fin)⟫_ℝ :=
    inner_oneLp_killedHeatOp_pow_oneLp_nonneg h₀ h₀_fin τ n
  have hnn₁ : 0 ≤ ⟪oneLp h₁_fin, (killedHeatOp h₁ τ ^ n) (oneLp h₁_fin)⟫_ℝ :=
    inner_oneLp_killedHeatOp_pow_oneLp_nonneg h₁ h₁_fin τ n
  have hnnθ : 0 ≤ ⟪oneLp hθ_fin, (killedHeatOp hθm τ ^ n) (oneLp hθ_fin)⟫_ℝ :=
    inner_oneLp_killedHeatOp_pow_oneLp_nonneg hθm hθ_fin τ n
  have hPL := (Measure.hasPrekopaLeindler_def _ _).1
    (TauCeti.hasPrekopaLeindler_volume E hθ₀.le hθ₁.le)
    (ENNReal.continuous_ofReal.measurable.comp (measurable_iteratedHeatKernelOn hτ h₀ h₀_fin n))
    (ENNReal.continuous_ofReal.measurable.comp (measurable_iteratedHeatKernelOn hτ h₁ h₁_fin n))
    (ENNReal.continuous_ofReal.measurable.comp (measurable_iteratedHeatKernelOn hτ hθm hθ_fin n))
    fun x y ↦ by
      simpa only [ENNReal.rpow_eq_pow, Function.comp_apply] using
        iteratedHeatKernelOn_prekopaLeindler_pointwise hτ hθ h₀ h₁ hθm h₀_fin h₁_fin hθ_fin
          hsub n x y
  simp only [Function.comp_apply] at hPL
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_iteratedHeatKernelOn hτ h₀ h₀_fin n)
      (Eventually.of_forall (iteratedHeatKernelOn_nonneg hτ n)),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_iteratedHeatKernelOn hτ h₁ h₁_fin n)
      (Eventually.of_forall (iteratedHeatKernelOn_nonneg hτ n)),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_iteratedHeatKernelOn hτ hθm hθ_fin n)
      (Eventually.of_forall (iteratedHeatKernelOn_nonneg hτ n)),
    ← hI h₀ h₀_fin, ← hI h₁ h₁_fin, ← hI hθm hθ_fin,
    ENNReal.ofReal_rpow_of_nonneg hnn₀ h1θ.le,
    ENNReal.ofReal_rpow_of_nonneg hnn₁ hθ₀.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hnn₀ _)] at hPL
  exact (ENNReal.ofReal_le_ofReal_iff hnnθ).1 hPL

/-- Prékopa–Leindler log-concavity of `⟪1_Ω, F_Ω(τ)^n 1_Ω⟫_ℝ` for Minkowski combinations
`t • Ω₀ + (1 - t) • Ω₁ ⊆ Ωt` with `t ∈ (0, 1)`. -/
theorem inner_oneLp_killedHeatOp_pow_oneLp_prekopaLeindler_smul_add
    {Ω₀ Ω₁ Ωt : Set E} {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (h₀ : MeasurableSet Ω₀) (h₁ : MeasurableSet Ω₁) (htm : MeasurableSet Ωt)
    (h₀_fin : volume Ω₀ < ∞) (h₁_fin : volume Ω₁ < ∞) (ht_fin : volume Ωt < ∞)
    (hsub : t • Ω₀ + (1 - t) • Ω₁ ⊆ Ωt) (n : ℕ) :
    ⟪oneLp h₀_fin, (killedHeatOp h₀ τ ^ n) (oneLp h₀_fin)⟫_ℝ ^ t *
      ⟪oneLp h₁_fin, (killedHeatOp h₁ τ ^ n) (oneLp h₁_fin)⟫_ℝ ^ (1 - t) ≤
      ⟪oneLp ht_fin, (killedHeatOp htm τ ^ n) (oneLp ht_fin)⟫_ℝ := by
  have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.2 ht.2, sub_lt_self 1 ht.1⟩
  have hsub' : (1 - (1 - t)) • Ω₀ + (1 - t) • Ω₁ ⊆ Ωt := by
    simpa only [sub_sub_cancel] using hsub
  simpa only [sub_sub_cancel] using
    inner_oneLp_killedHeatOp_pow_oneLp_prekopaLeindler hτ ht' h₀ h₁ htm h₀_fin h₁_fin ht_fin
      hsub' n

end IteratedKernelAndPrekopaLeindler

end Spectral

end
