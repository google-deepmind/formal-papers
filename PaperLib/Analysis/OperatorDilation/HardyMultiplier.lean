/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.BrehmerDilation
public import PaperLib.Analysis.OperatorDilation.HardyMultidisk

import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Multipliers, Inner Functions, Beurling Quotient Modules, and Variable Splitting

This module develops the multiplier and Beurling-type module theory on the vector-valued Hardy
space `H²(𝔻^ι, E)` over an arbitrary index type `ι`:

1. **Bounded holomorphic functions, multipliers, and inner functions**: characterization of bounded
   operators intertwining all coordinate shifts as multiplication operators `M_Φ` by bounded
   Fréchet holomorphic functions `Φ : 𝔻^ι → E₁ →L[ℂ] E₂` with `‖Φ z‖ ≤ ‖M‖`, and of isometric
   intertwiners via inner functions.
2. **Submodules, quotient modules, and Beurling quotient modules**: duality between submodules and
   quotient modules, the Mandrekar / Dan–Guo / Sarkar–Wick / Olofsson characterization of Beurling
   quotient modules via double commutativity of the restricted shifts on `Qᗮ`, and the
   vector-valued Beurling–Lax–Halmos theorem for `[Subsingleton ι]`.
3. **Variable-splitting unitary equivalence and multiplier lifting**: for `e : ι ≃ ι₁ ⊕ ι₂`, the
   unitary equivalence `HardySpace ι E ≃ₗᵢ[ℂ] HardySpace ι₂ (HardySpace ι₁ E)`, its coordinate and
   adjoint shift intertwining formulas, and lifting of `ι₁`-multipliers and inner functions.

## Main declarations

* `HardyMultidisk.IsBoundedHolomorphic`, `HardyMultidisk.IsMultiplier`,
  `HardyMultidisk.IsInnerFunction`, `HardyMultidisk.evalAt_adjoint_apply`,
  `HardyMultidisk.norm_evalAt_adjoint`, `HardyMultidisk.norm_le_of_isMultiplier`,
  `HardyMultidisk.exists_isBoundedHolomorphic_isMultiplier_iff_intertwine`,
  `HardyMultidisk.exists_isInnerFunction_isMultiplier_iff_isometry_intertwine`.
* `HardyMultidisk.IsSubmodule`, `HardyMultidisk.IsQuotientModule`,
  `HardyMultidisk.isQuotientModule_iff_isSubmodule_orthogonal`,
  `HardyMultidisk.IsBeurlingQuotientModule`,
  `HardyMultidisk.isBeurlingQuotientModule_of_exists_inner`,
  `HardyMultidisk.isBeurlingQuotientModule_iff_isDoublyCommuting_orthogonal`,
  `HardyMultidisk.isBeurlingQuotientModule_of_subsingleton`.
* `HardyMultidisk.mapCoeffCLM`, `HardyMultidisk.mapCoeffEquiv`,
  `HardyMultidisk.splitMultiIndexEquiv`, `HardyMultidisk.splitVarEquiv`,
  `HardyMultidisk.restrictInlCLM`, `HardyMultidisk.liftInlCLM`,
  `HardyMultidisk.isMultiplier_liftInlCLM`, `HardyMultidisk.isInnerFunction_comp_restrictInlCLM`.
-/

public section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ENNReal

namespace HardyMultidisk

universe u v w

/-! ### Section 1: Bounded holomorphic functions, multipliers, and inner functions -/

section Multipliers

/-- A function `Φ : MultidiskAmbient ι → E₁ →L[ℂ] E₂` is **bounded holomorphic** on `multidisk ι`
if it is Fréchet differentiable on `multidisk ι` and uniformly bounded in operator norm there. -/
def IsBoundedHolomorphic {ι E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (Φ : MultidiskAmbient ι → E₁ →L[ℂ] E₂) : Prop :=
  DifferentiableOn ℂ Φ (multidisk ι) ∧ ∃ C : ℝ, ∀ z ∈ multidisk ι, ‖Φ z‖ ≤ C

theorem isBoundedHolomorphic_iff {ι E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {Φ : MultidiskAmbient ι → E₁ →L[ℂ] E₂} :
    IsBoundedHolomorphic Φ ↔
      DifferentiableOn ℂ Φ (multidisk ι) ∧ ∃ C : ℝ, ∀ z ∈ multidisk ι, ‖Φ z‖ ≤ C :=
  Iff.rfl

private lemma intertwine_monomialShift_of_coordShift {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {M : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂}
    (hint : ∀ i, M ∘L coordShift ι E₁ i = coordShift ι E₂ i ∘L M) (α : ι →₀ ℕ) :
    M ∘L monomialShift ι E₁ α = monomialShift ι E₂ α ∘L M := by
  induction α using Finsupp.induction_linear with
  | zero => exact ContinuousLinearMap.ext fun f ↦ by simp
  | add α₁ α₂ ih₁ ih₂ =>
    rw [monomialShift_add, monomialShift_add, ← comp_assoc, ih₁, comp_assoc, ih₂, ← comp_assoc]
  | single i n =>
    rw [monomialShift_single_pow, monomialShift_single_pow]
    induction n with
    | zero => exact ContinuousLinearMap.ext fun f ↦ by simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_def, mul_def, ← comp_assoc, hint i, comp_assoc, ih,
        ← comp_assoc]

variable {ι E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]

/-- A bounded operator `M : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂` is the **multiplication
operator** with symbol `Φ` if `evalAt z hz (M f) = Φ z (evalAt z hz f)` for all `z ∈ multidisk ι`
and `f : HardySpace ι E₁`. -/
def IsMultiplier (Φ : MultidiskAmbient ι → E₁ →L[ℂ] E₂)
    (M : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂) : Prop :=
  ∀ z (hz : z ∈ multidisk ι) (f : HardySpace ι E₁),
    evalAt z hz (M f) = Φ z (evalAt z hz f)

theorem isMultiplier_iff {Φ : MultidiskAmbient ι → E₁ →L[ℂ] E₂}
    {M : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂} :
    IsMultiplier Φ M ↔
      ∀ z (hz : z ∈ multidisk ι) (f : HardySpace ι E₁),
        evalAt z hz (M f) = Φ z (evalAt z hz f) :=
  Iff.rfl

/-- Two symbols defining the same multiplication operator agree on `multidisk ι`. -/
theorem IsMultiplier.eqOn_multidisk {Φ₁ Φ₂ : MultidiskAmbient ι → E₁ →L[ℂ] E₂}
    {M : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂}
    (h₁ : IsMultiplier Φ₁ M) (h₂ : IsMultiplier Φ₂ M) :
    Set.EqOn Φ₁ Φ₂ (multidisk ι) := fun z hz ↦
  ContinuousLinearMap.ext fun e ↦ by
    have he₁ := h₁ z hz (constVec ι e)
    have he₂ := h₂ z hz (constVec ι e)
    simp only [evalAt_constVec] at he₁ he₂
    exact he₁.symm.trans he₂

/-- Multiplication operators with symbols agreeing on `multidisk ι` coincide. -/
theorem IsMultiplier.eq_of_eqOn {Φ₁ Φ₂ : MultidiskAmbient ι → E₁ →L[ℂ] E₂}
    {M₁ M₂ : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂}
    (h₁ : IsMultiplier Φ₁ M₁) (h₂ : IsMultiplier Φ₂ M₂)
    (hΦ : Set.EqOn Φ₁ Φ₂ (multidisk ι)) : M₁ = M₂ :=
  ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <|
    eq_zero_of_forall_evalAt_eq_zero fun z hz ↦ by
      rw [map_sub, h₁ z hz f, h₂ z hz f, hΦ hz, sub_self]

/-- A function `Φ : MultidiskAmbient ι → E₁ →L[ℂ] E₂` is an **inner function** if it is bounded
holomorphic on `multidisk ι` and induces an isometric multiplication operator
`HardySpace ι E₁ →L[ℂ] HardySpace ι E₂`. -/
def IsInnerFunction (Φ : MultidiskAmbient ι → E₁ →L[ℂ] E₂) : Prop :=
  IsBoundedHolomorphic Φ ∧
    ∃ M : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂, Isometry M ∧ IsMultiplier Φ M

theorem isInnerFunction_iff {Φ : MultidiskAmbient ι → E₁ →L[ℂ] E₂} :
    IsInnerFunction Φ ↔
      IsBoundedHolomorphic Φ ∧
        ∃ M : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂, Isometry M ∧ IsMultiplier Φ M :=
  Iff.rfl

/-- Explicit Taylor-coefficient formula for the adjoint of point evaluation:
`((evalAt z hz)† e) α = star (monomialEval z α) • e`. -/
@[simp]
theorem evalAt_adjoint_apply (z : MultidiskAmbient ι) (hz : z ∈ multidisk ι)
    (e : E) (α : ι →₀ ℕ) :
    (((evalAt (E := E) z hz)†) e) α = star (monomialEval z α) • e := by
  refine ext_inner_left ℂ fun e' ↦ ?_
  rw [← inner_monomialVec_left, adjoint_inner_right, evalAt_monomialVec,
    inner_smul_left, inner_smul_right, RCLike.star_def]

/-- Norm identity for the adjoint of point evaluation:
`‖(evalAt z hz)† e‖ = √(∑' α, ‖monomialEval z α‖²) * ‖e‖`. -/
theorem norm_evalAt_adjoint (z : MultidiskAmbient ι) (hz : z ∈ multidisk ι) (e : E) :
    ‖((evalAt (E := E) z hz)†) e‖ =
      Real.sqrt (∑' α : ι →₀ ℕ, ‖monomialEval z α‖ ^ 2) * ‖e‖ := by
  have hhas : HasSum (fun α : ι →₀ ℕ ↦ ‖(((evalAt (E := E) z hz)†) e) α‖ ^ 2)
      (‖((evalAt (E := E) z hz)†) e‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) (((evalAt (E := E) z hz)†) e)
  have hsq : ‖((evalAt (E := E) z hz)†) e‖ ^ 2 =
      (Real.sqrt (∑' α : ι →₀ ℕ, ‖monomialEval z α‖ ^ 2) * ‖e‖) ^ 2 := by
    rw [← hhas.tsum_eq, mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
      ← tsum_mul_right]
    refine tsum_congr fun α ↦ ?_
    rw [evalAt_adjoint_apply, norm_smul, norm_star, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- The Szegő kernel diagonal sum `∑' α, ‖monomialEval z α‖²` is at least `1` on `multidisk ι`. -/
theorem one_le_tsum_norm_monomialEval_sq {z : MultidiskAmbient ι} (hz : z ∈ multidisk ι) :
    1 ≤ ∑' α : ι →₀ ℕ, ‖monomialEval z α‖ ^ 2 := by
  have h0 : (1 : ℝ) = ‖monomialEval z 0‖ ^ 2 := by simp
  rw [h0]
  exact (summable_norm_monomialEval_sq hz).le_tsum (0 : ι →₀ ℕ) fun _ _ ↦ sq_nonneg _

/-- Every multiplier symbol is bounded on `multidisk ι` by the operator norm of its multiplication
operator. -/
theorem norm_le_of_isMultiplier {Φ : MultidiskAmbient ι → E₁ →L[ℂ] E₂}
    {M : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂} (hM : IsMultiplier Φ M)
    {z : MultidiskAmbient ι} (hz : z ∈ multidisk ι) : ‖Φ z‖ ≤ ‖M‖ := by
  have hadj : M† ∘L (evalAt z hz)† = (evalAt z hz)† ∘L (Φ z)† := by
    rw [← adjoint_comp, show evalAt z hz ∘L M = Φ z ∘L evalAt z hz from
      ContinuousLinearMap.ext fun f ↦ hM z hz f, adjoint_comp]
  set C : ℝ := Real.sqrt (∑' α : ι →₀ ℕ, ‖monomialEval z α‖ ^ 2)
  have hC : 0 < C := Real.sqrt_pos.mpr
    (lt_of_lt_of_le zero_lt_one (one_le_tsum_norm_monomialEval_sq hz))
  have hnorm_adj : ‖(Φ z)†‖ ≤ ‖M‖ := opNorm_le_bound _ (norm_nonneg M) fun e ↦ by
    have h1 : C * ‖((Φ z)†) e‖ = ‖(M†) (((evalAt (E := E₂) z hz)†) e)‖ := by
      rw [← norm_evalAt_adjoint z hz (((Φ z)†) e)]
      exact congrArg norm (congrArg (fun A : E₂ →L[ℂ] HardySpace ι E₁ ↦ A e) hadj.symm)
    have h2 : ‖(M†) (((evalAt (E := E₂) z hz)†) e)‖ ≤ C * (‖M‖ * ‖e‖) := by
      calc ‖(M†) (((evalAt (E := E₂) z hz)†) e)‖
          ≤ ‖M†‖ * ‖((evalAt (E := E₂) z hz)†) e‖ := (M†).le_opNorm _
        _ = C * (‖M‖ * ‖e‖) := by
            rw [ContinuousLinearMap.adjoint.norm_map, norm_evalAt_adjoint]; ring
    exact le_of_mul_le_mul_left (h1.le.trans h2) hC
  simpa only [ContinuousLinearMap.adjoint.norm_map] using hnorm_adj

/-- **Intertwiner–multiplier correspondence.** A bounded operator
`M : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂` intertwines all coordinate shifts if and only if
`M` is the multiplication operator associated to a bounded Fréchet holomorphic function
`Φ : MultidiskAmbient ι → E₁ →L[ℂ] E₂` on `multidisk ι`. -/
theorem exists_isBoundedHolomorphic_isMultiplier_iff_intertwine
    (M : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂) :
    (∀ i, M ∘L coordShift ι E₁ i = coordShift ι E₂ i ∘L M) ↔
      ∃ Φ : MultidiskAmbient ι → E₁ →L[ℂ] E₂, IsBoundedHolomorphic Φ ∧ IsMultiplier Φ M := by
  constructor
  · intro hint
    let F : MultidiskAmbient ι → (HardySpace ι E₂ →L[ℂ] E₂) :=
      fun z ↦ @dite _ (z ∈ multidisk ι) (Classical.propDecidable _)
        (fun hz ↦ evalAt (E := E₂) z hz) (fun _ ↦ 0)
    let L : (HardySpace ι E₂ →L[ℂ] E₂) →L[ℂ] (E₁ →L[ℂ] E₂) :=
      (compL ℂ E₁ (HardySpace ι E₂) E₂).flip (M ∘L (constVecCLM ι E₁).toContinuousLinearMap)
    let Φ : MultidiskAmbient ι → E₁ →L[ℂ] E₂ := fun z ↦ L (F z)
    have hΦ_apply : ∀ z (hz : z ∈ multidisk ι) (e : E₁),
        Φ z e = evalAt z hz (M (constVec ι e)) := fun z hz e ↦ by
      simp only [Φ, F, L, dite_eq_left hz, flip_apply, compL_apply, comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, constVecCLM_apply]
    have hmult : IsMultiplier Φ M := fun z hz f ↦ by
      have hclm : evalAt z hz ∘L M = Φ z ∘L evalAt z hz :=
        ContinuousLinearMap.ext_on dense_span_monomialVec <| by
          rintro _ ⟨α, e, rfl⟩
          have hmono : monomialVec ι α e = monomialShift ι E₁ α (constVec ι e) := by
            rw [constVec_def, monomialShift_monomialVec, zero_add]
          have hshift : M (monomialShift ι E₁ α (constVec ι e)) =
              monomialShift ι E₂ α (M (constVec ι e)) :=
            congrArg (fun T : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂ ↦ T (constVec ι e))
              (intertwine_monomialShift_of_coordShift hint α)
          simp only [comp_apply]
          rw [hmono, hshift, evalAt_monomialShift, ← hΦ_apply z hz e,
            ← hmono, evalAt_monomialVec, map_smul]
      exact congrArg (fun T : HardySpace ι E₁ →L[ℂ] E₂ ↦ T f) hclm
    exact ⟨Φ, ⟨L.differentiable.comp_differentiableOn differentiableOn_evalAt, ‖M‖,
      fun _ hz ↦ norm_le_of_isMultiplier hmult hz⟩, hmult⟩
  · rintro ⟨Φ, -, hmult⟩ i
    exact ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <|
      eq_zero_of_forall_evalAt_eq_zero fun z hz ↦ by
        rw [map_sub, comp_apply, comp_apply, hmult z hz, evalAt_coordShift, evalAt_coordShift,
          hmult z hz, map_smul, sub_self]

/-- **Isometric intertwiner–inner function correspondence.** A bounded operator
`M : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂` is an isometry intertwining all coordinate shifts if
and only if `M` is the multiplication operator of an inner function. -/
theorem exists_isInnerFunction_isMultiplier_iff_isometry_intertwine
    (M : HardySpace ι E₁ →L[ℂ] HardySpace ι E₂) :
    (Isometry M ∧ ∀ i, M ∘L coordShift ι E₁ i = coordShift ι E₂ i ∘L M) ↔
      ∃ Φ : MultidiskAmbient ι → E₁ →L[ℂ] E₂, IsInnerFunction Φ ∧ IsMultiplier Φ M := by
  constructor
  · rintro ⟨hiso, hint⟩
    obtain ⟨Φ, hΦ, hmult⟩ := (exists_isBoundedHolomorphic_isMultiplier_iff_intertwine M).mp hint
    exact ⟨Φ, ⟨hΦ, M, hiso, hmult⟩, hmult⟩
  · rintro ⟨Φ, ⟨hΦ, M', hiso', hmult'⟩, hmult⟩
    exact ⟨(hmult.eq_of_eqOn hmult' (Set.eqOn_refl Φ (multidisk ι))) ▸ hiso',
      (exists_isBoundedHolomorphic_isMultiplier_iff_intertwine M).mpr ⟨Φ, hΦ, hmult⟩⟩

end Multipliers

/-! ### Section 2: Submodules, quotient modules, and Beurling quotient modules -/

section CoefficientMap

variable {ι E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]

private lemma memℓp_mapCoeff (T : E₁ →L[ℂ] E₂) (f : HardySpace ι E₁) :
    Memℓp (fun α : ι →₀ ℕ ↦ T (f α)) 2 :=
  memℓp_gen <| (((lp.memℓp f).summable (by norm_num)).mul_left (‖T‖ ^ 2)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun α ↦ by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (f α)) 2

/-- Coefficientwise application of a bounded linear operator `T : E₁ →L[ℂ] E₂` on
`HardySpace ι E₁ →L[ℂ] HardySpace ι E₂`. -/
noncomputable def mapCoeffCLM (ι : Type*) (T : E₁ →L[ℂ] E₂) :
    HardySpace ι E₁ →L[ℂ] HardySpace ι E₂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun α ↦ T (f α), memℓp_mapCoeff T f⟩
      map_add' := fun f g ↦ by ext α; exact map_add T (f α) (g α)
      map_smul' := fun c f ↦ by ext α; exact map_smul T c (f α) }
    ‖T‖ fun f ↦ by
      let out : HardySpace ι E₂ := ⟨fun α ↦ T (f α), memℓp_mapCoeff T f⟩
      have h1 : HasSum (fun α : ι →₀ ℕ ↦ ‖f α‖ ^ 2) (‖f‖ ^ 2) := by
        simpa using lp.hasSum_norm (p := 2) (by norm_num) f
      have h2 : HasSum (fun α : ι →₀ ℕ ↦ ‖T (f α)‖ ^ 2) (‖out‖ ^ 2) := by
        simpa [out] using lp.hasSum_norm (p := 2) (by norm_num) out
      have hsq : ‖out‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 := by
        rw [← h2.tsum_eq, mul_pow, ← h1.tsum_eq, ← tsum_mul_left]
        exact h2.summable.tsum_le_tsum
          (fun α ↦ by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (f α)) 2)
          (h1.summable.mul_left _)
      exact (sq_le_sq₀ (norm_nonneg out) (mul_nonneg (norm_nonneg T) (norm_nonneg f))).mp hsq

@[simp]
theorem mapCoeffCLM_apply_coe (T : E₁ →L[ℂ] E₂) (f : HardySpace ι E₁) (α : ι →₀ ℕ) :
    mapCoeffCLM ι T f α = T (f α) := by rfl

@[simp]
theorem mapCoeffCLM_monomialVec (T : E₁ →L[ℂ] E₂) (α : ι →₀ ℕ) (e : E₁) :
    mapCoeffCLM ι T (monomialVec ι α e) = monomialVec ι α (T e) := by
  ext β; simp only [mapCoeffCLM_apply_coe, monomialVec_apply]; split_ifs <;> simp

/-- Coefficientwise application of an isometry is an isometry on `HardySpace`. -/
theorem isometry_mapCoeffCLM {T : E₁ →L[ℂ] E₂} (hT : Isometry T) :
    Isometry (mapCoeffCLM ι T) :=
  AddMonoidHomClass.isometry_of_norm (mapCoeffCLM ι T) fun f ↦ by
    have h1 : HasSum (fun α : ι →₀ ℕ ↦ ‖f α‖ ^ 2) (‖f‖ ^ 2) := by
      simpa using lp.hasSum_norm (p := 2) (by norm_num) f
    have h2 : HasSum (fun α : ι →₀ ℕ ↦ ‖mapCoeffCLM ι T f α‖ ^ 2) (‖mapCoeffCLM ι T f‖ ^ 2) := by
      simpa using lp.hasSum_norm (p := 2) (by norm_num) (mapCoeffCLM ι T f)
    have hsq : ‖mapCoeffCLM ι T f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← h2.tsum_eq, ← h1.tsum_eq]
      exact tsum_congr fun α ↦ by rw [mapCoeffCLM_apply_coe, hT.norm_map_of_map_zero (map_zero T)]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `mapCoeffCLM ι T` intertwines every coordinate shift. -/
theorem mapCoeffCLM_comp_coordShift (T : E₁ →L[ℂ] E₂) (i : ι) :
    mapCoeffCLM ι T ∘L coordShift ι E₁ i = coordShift ι E₂ i ∘L mapCoeffCLM ι T := by
  ext f α; simp only [comp_apply, mapCoeffCLM_apply_coe, coordShift_apply_coe]; split_ifs <;> simp

/-- `mapCoeffCLM ι T` intertwines point evaluation `evalAt z hz`. -/
theorem evalAt_mapCoeffCLM [CompleteSpace E₁] [CompleteSpace E₂]
    (T : E₁ →L[ℂ] E₂) (z : MultidiskAmbient ι) (hz : z ∈ multidisk ι) (f : HardySpace ι E₁) :
    evalAt z hz (mapCoeffCLM ι T f) = T (evalAt z hz f) := by
  have hclm : evalAt z hz ∘L mapCoeffCLM ι T = T ∘L evalAt z hz :=
    ContinuousLinearMap.ext_on dense_span_monomialVec <| by rintro _ ⟨α, e, rfl⟩; simp
  exact congrArg (fun S : HardySpace ι E₁ →L[ℂ] E₂ ↦ S f) hclm

/-- Coefficientwise application of a unitary equivalence `E₁ ≃ₗᵢ[ℂ] E₂` induces a unitary
equivalence `HardySpace ι E₁ ≃ₗᵢ[ℂ] HardySpace ι E₂`. -/
noncomputable def mapCoeffEquiv (ι : Type*) (e : E₁ ≃ₗᵢ[ℂ] E₂) :
    HardySpace ι E₁ ≃ₗᵢ[ℂ] HardySpace ι E₂ where
  toFun := mapCoeffCLM ι (e : E₁ →L[ℂ] E₂)
  invFun := mapCoeffCLM ι (e.symm : E₂ →L[ℂ] E₁)
  left_inv f := by ext α; simp
  right_inv g := by ext α; simp
  map_add' f g := map_add _ f g
  map_smul' c f := map_smul _ c f
  norm_map' f := (isometry_mapCoeffCLM e.isometry).norm_map_of_map_zero (map_zero _) f

@[simp]
theorem mapCoeffEquiv_apply_coe (e : E₁ ≃ₗᵢ[ℂ] E₂) (f : HardySpace ι E₁) (α : ι →₀ ℕ) :
    mapCoeffEquiv ι e f α = e (f α) := by rfl

@[simp]
theorem mapCoeffEquiv_symm_apply_coe (e : E₁ ≃ₗᵢ[ℂ] E₂) (g : HardySpace ι E₂) (α : ι →₀ ℕ) :
    (mapCoeffEquiv ι e).symm g α = e.symm (g α) := by rfl

end CoefficientMap

section Modules

section SubmoduleDef

variable {ι : Type v} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A **submodule** of `HardySpace ι E` is a closed subspace invariant under every coordinate
shift `coordShift ι E i`. -/
def IsSubmodule (S : Submodule ℂ (HardySpace ι E)) : Prop :=
  IsClosed (S : Set (HardySpace ι E)) ∧ ∀ i, ∀ f ∈ S, coordShift ι E i f ∈ S

theorem isSubmodule_iff {S : Submodule ℂ (HardySpace ι E)} :
    IsSubmodule S ↔
      IsClosed (S : Set (HardySpace ι E)) ∧ ∀ i, ∀ f ∈ S, coordShift ι E i f ∈ S :=
  Iff.rfl

end SubmoduleDef

variable {ι : Type v} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A **quotient module** of `HardySpace ι E` is a closed subspace invariant under every backward
coordinate shift `(coordShift ι E i)†`. -/
def IsQuotientModule (Q : Submodule ℂ (HardySpace ι E)) : Prop :=
  IsClosed (Q : Set (HardySpace ι E)) ∧ ∀ i, ∀ f ∈ Q, ((coordShift ι E i)†) f ∈ Q

theorem isQuotientModule_iff {Q : Submodule ℂ (HardySpace ι E)} :
    IsQuotientModule Q ↔
      IsClosed (Q : Set (HardySpace ι E)) ∧ ∀ i, ∀ f ∈ Q, ((coordShift ι E i)†) f ∈ Q :=
  Iff.rfl

/-- A closed subspace `Q` is a quotient module if and only if `Qᗮ` is a submodule. -/
theorem isQuotientModule_iff_isSubmodule_orthogonal {Q : Submodule ℂ (HardySpace ι E)}
    (hQ : IsClosed (Q : Set (HardySpace ι E))) :
    IsQuotientModule Q ↔ IsSubmodule Qᗮ := by
  have : CompleteSpace Q := hQ.completeSpace_coe
  constructor
  · rintro ⟨-, hadj⟩
    refine ⟨Q.isClosed_orthogonal, fun i g hg ↦ ?_⟩
    rw [Submodule.mem_orthogonal] at hg ⊢
    intro f hf; rw [← adjoint_inner_left]; exact hg _ (hadj i f hf)
  · rintro ⟨-, hinv⟩
    refine ⟨hQ, fun i f hf ↦ ?_⟩
    rw [← Q.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro g hg; rw [adjoint_inner_right]
    exact (Submodule.mem_orthogonal' Q _).mp (hinv i g hg) f hf

/-- A closed subspace `S` is a submodule if and only if `Sᗮ` is a quotient module. -/
theorem isSubmodule_iff_isQuotientModule_orthogonal {S : Submodule ℂ (HardySpace ι E)}
    (hS : IsClosed (S : Set (HardySpace ι E))) :
    IsSubmodule S ↔ IsQuotientModule Sᗮ := by
  have : CompleteSpace S := hS.completeSpace_coe
  rw [isQuotientModule_iff_isSubmodule_orthogonal S.isClosed_orthogonal, S.orthogonal_orthogonal]

/-- A quotient module `Q` of `HardySpace ι E` is a **Beurling quotient module** if its orthogonal
complement `Qᗮ` is the range of an isometric multiplication operator `M_Φ` for a bounded
holomorphic function `Φ` on `multidisk ι`. -/
def IsBeurlingQuotientModule (Q : Submodule ℂ (HardySpace ι E)) : Prop :=
  IsQuotientModule Q ∧
    ∃ (E₁ : Type max u v) (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℂ E₁)
      (_ : CompleteSpace E₁) (Φ : MultidiskAmbient ι → E₁ →L[ℂ] E)
      (M : HardySpace ι E₁ →L[ℂ] HardySpace ι E),
      IsBoundedHolomorphic Φ ∧ Isometry M ∧ IsMultiplier Φ M ∧
        Qᗮ = LinearMap.range M.toLinearMap

theorem isBeurlingQuotientModule_iff {Q : Submodule ℂ (HardySpace ι E)} :
    IsBeurlingQuotientModule Q ↔
      IsQuotientModule Q ∧
        ∃ (E₁ : Type max u v) (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℂ E₁)
          (_ : CompleteSpace E₁) (Φ : MultidiskAmbient ι → E₁ →L[ℂ] E)
          (M : HardySpace ι E₁ →L[ℂ] HardySpace ι E),
          IsBoundedHolomorphic Φ ∧ Isometry M ∧ IsMultiplier Φ M ∧
            Qᗮ = LinearMap.range M.toLinearMap :=
  Iff.rfl

/-- Universe-polymorphic constructor for `IsBeurlingQuotientModule`: any isometric multiplier out
of a Hilbert space `E₁ : Type w` in an arbitrary universe with range `Qᗮ` witnesses that `Q` is a
Beurling quotient module. -/
theorem isBeurlingQuotientModule_of_exists_inner {E₁ : Type w} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [CompleteSpace E₁] {Q : Submodule ℂ (HardySpace ι E)}
    (hQ : IsQuotientModule Q) {Φ : MultidiskAmbient ι → E₁ →L[ℂ] E}
    {M : HardySpace ι E₁ →L[ℂ] HardySpace ι E} (hΦ : IsBoundedHolomorphic Φ)
    (hM : Isometry M) (hmult : IsMultiplier Φ M) (hrange : Qᗮ = LinearMap.range M.toLinearMap) :
    IsBeurlingQuotientModule Q := by
  let j : E₁ →ₗᵢ[ℂ] HardySpace ι E :=
    { toFun := fun e ↦ M (constVec ι e)
      map_add' := fun x y ↦ by
        rw [constVec_def, constVec_def, constVec_def, monomialVec_add, map_add]
      map_smul' := fun c x ↦ by
        rw [constVec_def, constVec_def, monomialVec_smul, map_smul]; rfl
      norm_map' := fun x ↦ by
        change ‖M (constVec ι x)‖ = ‖x‖
        rw [hM.norm_map_of_map_zero (map_zero M), norm_constVec] }
  let E₁' : Submodule ℂ (HardySpace ι E) := LinearMap.range j.toLinearMap
  have : CompleteSpace E₁' :=
    j.isometry.isUniformInducing.isComplete_range.isClosed.completeSpace_coe
  let e : E₁ ≃ₗᵢ[ℂ] E₁' :=
    { toFun := fun x ↦ ⟨j x, ⟨x, rfl⟩⟩
      invFun := fun y ↦ Classical.choose y.property
      left_inv := fun x ↦ j.injective (Classical.choose_spec (⟨x, rfl⟩ : j x ∈ E₁'))
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.property)
      map_add' := fun x y ↦ Subtype.ext (map_add j x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul j c x)
      norm_map' := fun x ↦ j.norm_map x }
  let U : HardySpace ι E₁' ≃ₗᵢ[ℂ] HardySpace ι E₁ := mapCoeffEquiv ι e.symm
  let Φ' : MultidiskAmbient ι → E₁' →L[ℂ] E := fun z ↦ Φ z ∘L (e.symm : E₁' →L[ℂ] E₁)
  let M' : HardySpace ι E₁' →L[ℂ] HardySpace ι E :=
    M ∘L (U : HardySpace ι E₁' →L[ℂ] HardySpace ι E₁)
  refine ⟨hQ, E₁', inferInstance, inferInstance, inferInstance, Φ', M', ?_, ?_, ?_, ?_⟩
  · let compR : (E₁ →L[ℂ] E) →L[ℂ] (E₁' →L[ℂ] E) :=
      (ContinuousLinearMap.compL ℂ E₁' E₁ E).flip e.symm.toLinearIsometry.toContinuousLinearMap
    refine ⟨compR.differentiable.comp_differentiableOn hΦ.1, ?_⟩
    obtain ⟨C, hC⟩ := hΦ.2
    have hne : ‖(e.symm : E₁' →L[ℂ] E₁)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by simp
    exact ⟨max C 0, fun z hz ↦ (opNorm_comp_le _ _).trans <| by
      simpa using mul_le_mul ((hC z hz).trans (le_max_left _ _)) hne (norm_nonneg _)
        (le_max_right _ _)⟩
  · exact hM.comp U.isometry
  · intro z hz f
    change evalAt z hz (M (mapCoeffCLM ι (e.symm : E₁' →L[ℂ] E₁) f)) =
      Φ z ((e.symm : E₁' →L[ℂ] E₁) (evalAt z hz f))
    rw [hmult z hz, evalAt_mapCoeffCLM]
  · rw [hrange]; ext g; simp only [LinearMap.mem_range, coe_coe, M', comp_apply]
    exact ⟨fun ⟨f, hf⟩ ↦ ⟨U.symm f, by simpa using hf⟩, fun ⟨f, hf⟩ ↦ ⟨U f, hf⟩⟩

private lemma finsupp_sum_tsub_single_lt {α : ι →₀ ℕ} {i : ι} (hi : 1 ≤ α i) :
    (α - Finsupp.single i 1).sum (fun _ n ↦ n) < α.sum (fun _ n ↦ n) := by
  have hsum : ((α - Finsupp.single i 1) + Finsupp.single i 1).sum (fun _ n ↦ n) =
      (α - Finsupp.single i 1).sum (fun _ n ↦ n) + (Finsupp.single i 1).sum (fun _ n ↦ n) :=
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi), Finsupp.sum_single_index rfl] at hsum
  omega

private noncomputable def wanderingMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : ι → H →L[ℂ] H} (hR_iso : ∀ i, Isometry (R i))
    (hdc : OperatorDilation.IsDoublyCommuting R) (Estar : Submodule ℂ H) (α : ι →₀ ℕ) :
    Estar →ₗᵢ[ℂ] H where
  toFun u := OperatorDilation.monomialOp R α (u : H)
  map_add' u v := by simp
  map_smul' c u := by simp
  norm_map' u := (OperatorDilation.isometry_monomialOp
    (OperatorDilation.isDoublyCommuting_iff.mp hdc).1 hR_iso α).norm_map_of_map_zero
    (map_zero _) (u : H)

private lemma wandering_orthogonalFamily {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : ι → H →L[ℂ] H}
    (hR_iso : ∀ i, Isometry (R i)) (hdc : OperatorDilation.IsDoublyCommuting R)
    (Estar : Submodule ℂ H) (hEstar : Estar = ⨅ i : ι, ((R i)†).ker) :
    OrthogonalFamily ℂ (fun _ : ι →₀ ℕ ↦ Estar) (wanderingMap hR_iso hdc Estar) := by
  classical
  obtain ⟨hR_comm, -⟩ := OperatorDilation.isDoublyCommuting_iff.mp hdc
  have hker : ∀ (u : Estar) (i : ι), ((R i)†) (u : H) = 0 := fun u i ↦
    LinearMap.mem_ker.mp
      ((Submodule.mem_iInf _).mp ((SetLike.ext_iff.mp hEstar u.val).mp u.property) i)
  have hV_orth_aux : ∀ {α β : ι →₀ ℕ}, α ⊓ β = 0 → β ≠ 0 → ∀ (u v : Estar),
      ⟪wanderingMap hR_iso hdc Estar α u, wanderingMap hR_iso hdc Estar β v⟫_ℂ = 0 := by
    intro α β hdisj hβne u v
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hβne
    have hβj : 1 ≤ β j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    have hβsplit : β = Finsupp.single j 1 + (β - Finsupp.single j 1) := by
      rw [add_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hβj)]
    have hαj : α j = 0 := by
      have h0 : (α ⊓ β) j = 0 := by rw [hdisj]; rfl
      simp only [Finsupp.inf_apply] at h0; omega
    have hdisj_j : Finsupp.single j 1 ⊓ α = 0 := by
      ext k; simp only [Finsupp.inf_apply, FunLike.coe_zero, Pi.zero_apply]
      by_cases hkj : k = j
      · subst hkj; simp [hαj]
      · rw [Finsupp.single_eq_of_ne hkj]; simp
    have hcomm_j : ((R j)†) (OperatorDilation.monomialOp R α u.val) =
        OperatorDilation.monomialOp R α (((R j)†) u.val) := by
      have hc : ((R j)†) ∘L OperatorDilation.monomialOp R α =
          OperatorDilation.monomialOp R α ∘L ((R j)†) := by
        simpa only [OperatorDilation.monomialOp_single_one] using
          OperatorDilation.monomialOp_comm_adjoint_of_disjoint hdc hdisj_j
      exact congrArg (fun A : H →L[ℂ] H ↦ A u.val) hc
    change ⟪OperatorDilation.monomialOp R α u.val, OperatorDilation.monomialOp R β v.val⟫_ℂ = 0
    rw [hβsplit, OperatorDilation.monomialOp_add hR_comm, OperatorDilation.monomialOp_single_one,
      comp_apply, ← adjoint_inner_left (R j), hcomm_j, hker u j, map_zero, inner_zero_left]
  intro α β hab u v
  set γ := α ⊓ β; set α' := α - γ; set β' := β - γ
  have hα : α = γ + α' := by ext i; simp [γ, α']
  have hβ : β = γ + β' := by ext i; simp [γ, β']
  have hdisj : α' ⊓ β' = 0 := by ext i; simp [γ, α', β']; omega
  have hγ_iso : (OperatorDilation.monomialOp R γ)† ∘L OperatorDilation.monomialOp R γ = 1 :=
    (isometry_iff_adjoint_comp_self _).mp (OperatorDilation.isometry_monomialOp hR_comm hR_iso γ)
  have hred : ⟪wanderingMap hR_iso hdc Estar α u, wanderingMap hR_iso hdc Estar β v⟫_ℂ =
      ⟪wanderingMap hR_iso hdc Estar α' u, wanderingMap hR_iso hdc Estar β' v⟫_ℂ := by
    change ⟪OperatorDilation.monomialOp R α u.val, OperatorDilation.monomialOp R β v.val⟫_ℂ = _
    rw [hα, hβ, OperatorDilation.monomialOp_add hR_comm, OperatorDilation.monomialOp_add hR_comm,
      comp_apply, comp_apply, ← adjoint_inner_left,
      show ((OperatorDilation.monomialOp R γ)†) (OperatorDilation.monomialOp R γ
        (OperatorDilation.monomialOp R α' u.val)) = OperatorDilation.monomialOp R α' u.val from
        congrArg (fun A : H →L[ℂ] H ↦ A (OperatorDilation.monomialOp R α' u.val)) hγ_iso]; rfl
  rw [hred]
  by_cases hβ' : β' = 0
  · have hα' : α' ≠ 0 := fun h0 ↦ hab (by rw [hα, hβ, h0, hβ'])
    rw [← inner_conj_symm, hV_orth_aux ((inf_comm (a := β') (b := α')).trans hdisj) hα' v u,
      map_zero]
  · exact hV_orth_aux hdisj hβ' u v

private lemma wandering_isometry_intertwine {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : ι → H →L[ℂ] H}
    (hR_iso : ∀ i, Isometry (R i)) (hdc : OperatorDilation.IsDoublyCommuting R)
    (Estar : Submodule ℂ H) [CompleteSpace Estar]
    (hEstar : Estar = ⨅ i : ι, ((R i)†).ker)
    (hV_orth : OrthogonalFamily ℂ (fun _ : ι →₀ ℕ ↦ Estar) (wanderingMap hR_iso hdc Estar)) :
    (∀ i, R i ∘L hV_orth.linearIsometry.toContinuousLinearMap =
      hV_orth.linearIsometry.toContinuousLinearMap ∘L coordShift ι Estar i) ∧
    (∀ i, (R i)† ∘L hV_orth.linearIsometry.toContinuousLinearMap =
      hV_orth.linearIsometry.toContinuousLinearMap ∘L (coordShift ι Estar i)†) := by
  classical
  obtain ⟨hR_comm, -⟩ := OperatorDilation.isDoublyCommuting_iff.mp hdc
  have hker : ∀ (u : Estar) (i : ι), ((R i)†) (u : H) = 0 := fun u i ↦
    LinearMap.mem_ker.mp
      ((Submodule.mem_iInf _).mp ((SetLike.ext_iff.mp hEstar u.val).mp u.property) i)
  have hM₀_mono : ∀ (α : ι →₀ ℕ) (u : Estar),
      hV_orth.linearIsometry (monomialVec ι α u) = OperatorDilation.monomialOp R α (u : H) :=
    fun α u ↦ by rw [monomialVec_def]; exact hV_orth.linearIsometry_apply_single u
  refine ⟨fun i ↦ ContinuousLinearMap.ext_on dense_span_monomialVec ?_,
    fun i ↦ ContinuousLinearMap.ext_on dense_span_monomialVec ?_⟩
  · rintro _ ⟨α, u, rfl⟩
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      coordShift_monomialVec, hM₀_mono]
    rw [add_comm α (Finsupp.single i 1), OperatorDilation.monomialOp_add hR_comm,
      OperatorDilation.monomialOp_single_one, comp_apply]
  · rintro _ ⟨α, u, rfl⟩
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      coordShift_adjoint_monomialVec, hM₀_mono]
    by_cases hαi : 1 ≤ α i
    · simp only [hαi, ↓reduceIte, hM₀_mono]
      have hα : α = Finsupp.single i 1 + (α - Finsupp.single i 1) := by
        rw [add_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hαi)]
      have hRi : (R i)† ∘L R i = 1 := (isometry_iff_adjoint_comp_self (R i)).mp (hR_iso i)
      have hstep : OperatorDilation.monomialOp R α u.val =
          R i (OperatorDilation.monomialOp R (α - Finsupp.single i 1) u.val) := by
        have := OperatorDilation.monomialOp_add hR_comm (Finsupp.single i 1)
          (α - Finsupp.single i 1)
        rw [← hα, OperatorDilation.monomialOp_single_one] at this
        exact congrArg (fun A : H →L[ℂ] H ↦ A u.val) this
      rw [hstep]
      exact congrArg (fun A : H →L[ℂ] H ↦
        A (OperatorDilation.monomialOp R (α - Finsupp.single i 1) u.val)) hRi
    · simp only [hαi, ↓reduceIte, map_zero]
      have hdisj : Finsupp.single i 1 ⊓ α = 0 := by
        ext k; simp only [Finsupp.inf_apply, FunLike.coe_zero, Pi.zero_apply]
        by_cases hki : k = i
        · subst hki; simp; omega
        · rw [Finsupp.single_eq_of_ne hki]; simp
      have hcomm_i : ((R i)†) ∘L OperatorDilation.monomialOp R α =
          OperatorDilation.monomialOp R α ∘L ((R i)†) := by
        simpa only [OperatorDilation.monomialOp_single_one] using
          OperatorDilation.monomialOp_comm_adjoint_of_disjoint hdc hdisj
      rw [show ((R i)†) (OperatorDilation.monomialOp R α u.val) =
          OperatorDilation.monomialOp R α (((R i)†) u.val) from
        congrArg (fun A : H →L[ℂ] H ↦ A u.val) hcomm_i, hker u i, map_zero]

omit [CompleteSpace E] in
private lemma eq_zero_of_doublyCommuting_trivial_wandering {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ιH : H →ₗᵢ[ℂ] HardySpace ι E)
    {T : ι → H →L[ℂ] H} (hT_int : ∀ i x, ιH (T i x) = coordShift ι E i (ιH x))
    (hT_dc : OperatorDilation.IsDoublyCommuting T)
    (hT_ker : ∀ x : H, (∀ i, ((T i)†) x = 0) → x = 0) (x₀ : H) : x₀ = 0 := by
  classical
  obtain ⟨hT_comm, -⟩ := OperatorDilation.isDoublyCommuting_iff.mp hT_dc
  have hT_iso : ∀ i, Isometry (T i) := fun i ↦
    AddMonoidHomClass.isometry_of_norm (T i) fun x ↦ by
      rw [← ιH.norm_map, hT_int i x, norm_coordShift_apply, ιH.norm_map]
  have hT_contr : ∀ i, ‖T i‖ ≤ 1 := fun i ↦ opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, (hT_iso i).norm_map_of_map_zero (map_zero _)]
  have hT_brehmer := OperatorDilation.IsBrehmerPositive.of_isDoublyCommuting hT_contr hT_dc
  obtain ⟨P, -, hPlim, -, -⟩ := exists_sotLimit_of_antitone_bddBelow
    (IsSelfAdjoint.zero (R := H →L[ℂ] H)) (hT_brehmer.antitone hT_comm)
    (OperatorDilation.isBrehmerPositive_iff.mp hT_brehmer)
  have hP_zero : ∀ x : H, P x = 0 := fun x ↦ hT_ker (P x) fun i ↦ by
    have hTi : (T i)† ∘L T i = 1 := (isometry_iff_adjoint_comp_self (T i)).mp (hT_iso i)
    have hQi_idem : (1 - T i ∘L (T i)†) ∘L (1 - T i ∘L (T i)†) = 1 - T i ∘L (T i)† :=
      ContinuousLinearMap.ext fun y ↦ by
        simp only [comp_apply, sub_apply, one_apply_eq_self, map_sub]
        have hcomp : ((T i)†) (T i (((T i)†) y)) = ((T i)†) y :=
          congrArg (fun A : H →L[ℂ] H ↦ A (((T i)†) y)) hTi
        rw [hcomp, sub_self, sub_zero]
    have hfix : ∀ᶠ F : Finset ι in atTop,
        (1 - T i ∘L (T i)†) (OperatorDilation.brehmerDefect T F x) =
          OperatorDilation.brehmerDefect T F x := by
      filter_upwards [Filter.eventually_ge_atTop ({i} : Finset ι)] with F hF
      have hFeq : F = insert i (F.erase i) :=
        (Finset.insert_erase (hF (Finset.mem_singleton_self i))).symm
      conv_lhs => rw [hFeq]
      conv_rhs => rw [hFeq]
      rw [OperatorDilation.brehmerDefect_insert_of_isDoublyCommuting hT_dc
        (Finset.notMem_erase i F)]
      exact congrArg (fun A : H →L[ℂ] H ↦ A (OperatorDilation.brehmerDefect T (F.erase i) x))
        hQi_idem
    have hlim_fix : (1 - T i ∘L (T i)†) (P x) = P x :=
      tendsto_nhds_unique ((((1 - T i ∘L (T i)†).continuous.tendsto _).comp (hPlim x)).congr' hfix)
        (hPlim x)
    have hTT : T i (((T i)†) (P x)) = 0 := by
      simp only [sub_apply, one_apply_eq_self, comp_apply, sub_eq_self] at hlim_fix
      exact hlim_fix
    exact (hT_iso i).injective (hTT.trans (map_zero _).symm)
  by_contra hx₀
  have hex : ∃ d : ℕ, ∃ (h : H) (β : ι →₀ ℕ), β.sum (fun _ n ↦ n) = d ∧ ιH h β ≠ 0 := by
    have hne' : ιH x₀ ≠ 0 := fun h0 ↦ hx₀ (ιH.injective (h0.trans (map_zero _).symm))
    obtain ⟨β, hβ⟩ : ∃ β, ιH x₀ β ≠ 0 := by
      by_contra hall; push Not at hall; exact hne' (by ext β; exact hall β)
    exact ⟨β.sum (fun _ n ↦ n), x₀, β, rfl, hβ⟩
  let d : ℕ := Nat.find hex
  obtain ⟨g, β, hβd, hgβ⟩ := Nat.find_spec hex
  have hmin : ∀ (h : H) (γ : ι →₀ ℕ), γ.sum (fun _ n ↦ n) < d → ιH h γ = 0 := fun h γ hlt ↦ by
    by_contra hne0; exact Nat.find_min hex hlt ⟨h, γ, rfl, hne0⟩
  have hQi_coeff : ∀ (i : ι) (h : H), ιH ((1 - T i ∘L (T i)†) h) β = ιH h β := fun i h ↦ by
    rw [sub_apply, one_apply_eq_self, comp_apply, map_sub, hT_int i, FunLike.coe_sub, Pi.sub_apply,
      coordShift_apply_coe]
    by_cases hbi : 1 ≤ β i
    · rw [ite_eq_left hbi, hmin (((T i)†) h) (β - Finsupp.single i 1)
        (lt_of_lt_of_eq (finsupp_sum_tsub_single_lt hbi) hβd), sub_zero]
    · rw [ite_eq_right hbi, sub_zero]
  have hPF_coeff : ∀ F : Finset ι,
      ιH (OperatorDilation.brehmerDefect T F g) β = ιH g β := fun F ↦ by
    induction F using Finset.induction with
    | empty => simp
    | insert i F hi ih =>
      rw [OperatorDilation.brehmerDefect_insert_of_isDoublyCommuting hT_dc hi, comp_apply,
        hQi_coeff i, ih]
  have htend0 : Tendsto (fun F : Finset ι ↦ ‖ιH (OperatorDilation.brehmerDefect T F g) β‖)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun F ↦ (lp.norm_apply_le_norm (by norm_num)
        (ιH (OperatorDilation.brehmerDefect T F g)) β).trans_eq (ιH.norm_map _))
      (by simpa [hP_zero g] using (hPlim g).norm)
  have hconst : Tendsto (fun _ : Finset ι ↦ ‖ιH g β‖) atTop (𝓝 0) :=
    htend0.congr fun F ↦ by rw [hPF_coeff F]
  exact hgβ (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst))

omit [CompleteSpace E] in
private lemma exists_wandering_isometry_of_doublyCommuting {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ιH : H →ₗᵢ[ℂ] HardySpace ι E)
    {R : ι → H →L[ℂ] H} (hιH : ∀ i x, ιH (R i x) = coordShift ι E i (ιH x))
    (hdc : OperatorDilation.IsDoublyCommuting R) :
    ∃ (Estar : Submodule ℂ H) (_ : CompleteSpace Estar) (M₀ : HardySpace ι Estar →ₗᵢ[ℂ] H),
      (∀ i, R i ∘L M₀.toContinuousLinearMap = M₀.toContinuousLinearMap ∘L coordShift ι Estar i) ∧
      Function.Surjective M₀ := by
  classical
  have hR_iso : ∀ i, Isometry (R i) := fun i ↦
    AddMonoidHomClass.isometry_of_norm (R i) fun x ↦ by
      rw [← ιH.norm_map, hιH, norm_coordShift_apply, ιH.norm_map]
  obtain ⟨hR_comm, hR_dc⟩ := OperatorDilation.isDoublyCommuting_iff.mp hdc
  let Estar : Submodule ℂ H := ⨅ i : ι, ((R i)†).ker
  have hEstar_comp : CompleteSpace Estar :=
    (by rw [Submodule.coe_iInf]; exact isClosed_iInter fun i ↦ ((R i)†).isClosed_ker :
      IsClosed (Estar : Set H)).completeSpace_coe
  have hV_orth := wandering_orthogonalFamily hR_iso hdc Estar rfl
  let M₀ : HardySpace ι Estar →ₗᵢ[ℂ] H := hV_orth.linearIsometry
  obtain ⟨hM₀_shift, hM₀_adj⟩ := wandering_isometry_intertwine hR_iso hdc Estar rfl hV_orth
  let S₀ : Submodule ℂ H := LinearMap.range M₀.toLinearMap
  have : CompleteSpace S₀ :=
    M₀.isometry.isUniformInducing.isComplete_range.isClosed.completeSpace_coe
  let S₁ : Submodule ℂ H := S₀ᗮ
  have hS₀_inv : ∀ i, ∀ x ∈ S₀, R i x ∈ S₀ := fun i _ ⟨f, hf⟩ ↦
    ⟨coordShift ι Estar i f, by
      rw [← hf]
      exact (congrArg (fun T : HardySpace ι Estar →L[ℂ] H ↦ T f) (hM₀_shift i)).symm⟩
  have hS₀_adj : ∀ i, ∀ x ∈ S₀, ((R i)†) x ∈ S₀ := fun i _ ⟨f, hf⟩ ↦
    ⟨((coordShift ι Estar i)†) f, by
      rw [← hf]
      exact (congrArg (fun T : HardySpace ι Estar →L[ℂ] H ↦ T f) (hM₀_adj i)).symm⟩
  have hS₁_inv : ∀ i, ∀ x ∈ S₁, R i x ∈ S₁ := fun i x hx ↦ by
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy; rw [← adjoint_inner_left]; exact hx _ (hS₀_adj i y hy)
  have hS₁_adj : ∀ i, ∀ x ∈ S₁, ((R i)†) x ∈ S₁ := fun i x hx ↦ by
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy; rw [adjoint_inner_right]; exact hx _ (hS₀_inv i y hy)
  let T : ι → S₁ →L[ℂ] S₁ := fun i ↦ (R i).restrict (hS₁_inv i)
  have hT_adj : ∀ i, (T i)† = ((R i)†).restrict (hS₁_adj i) := fun i ↦
    adjoint_restrict (hS₁_inv i) (hS₁_adj i)
  have hT_dc : OperatorDilation.IsDoublyCommuting T :=
    OperatorDilation.isDoublyCommuting_iff.mpr
      ⟨fun i j ↦ ContinuousLinearMap.ext fun x ↦ Subtype.ext <|
          congrArg (fun A : H →L[ℂ] H ↦ A x.val) (hR_comm i j),
       fun i j hij ↦ ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
          simp only [comp_apply, hT_adj, coe_restrict_apply]
          exact congrArg (fun A : H →L[ℂ] H ↦ A x.val) (hR_dc i j hij)⟩
  have hT_ker : ∀ x : S₁, (∀ i, ((T i)†) x = 0) → x = 0 := fun x hx ↦ by
    have hxE : x.val ∈ Estar := (Submodule.mem_iInf _).mpr fun i ↦
      LinearMap.mem_ker.mpr (by simpa [hT_adj i] using congrArg Subtype.val (hx i))
    have hxS₀ : x.val ∈ S₀ := ⟨constVec ι ⟨x.val, hxE⟩, by
      change hV_orth.linearIsometry (monomialVec ι 0 ⟨x.val, hxE⟩) = x.val
      rw [monomialVec_def, hV_orth.linearIsometry_apply_single]
      change OperatorDilation.monomialOp R 0 x.val = x.val
      rw [OperatorDilation.monomialOp_zero]; rfl⟩
    exact Subtype.ext
      (inner_self_eq_zero.mp ((Submodule.mem_orthogonal' S₀ _).mp x.property _ hxS₀))
  have hS₁_bot : S₁ = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦
    congrArg Subtype.val (eq_zero_of_doublyCommuting_trivial_wandering (ιH.comp S₁.subtypeₗᵢ)
      (fun i y ↦ hιH i y.val) hT_dc hT_ker ⟨x, hx⟩)
  have hS₀_top : S₀ = ⊤ := by
    rw [← S₀.orthogonal_orthogonal, show S₀ᗮ = S₁ from rfl, hS₁_bot,
      Submodule.bot_orthogonal_eq_top]
  exact ⟨Estar, hEstar_comp, M₀, hM₀_shift, fun y ↦
    (SetLike.ext_iff.mp hS₀_top y).mpr trivial⟩

private lemma submodule_eq_range_subtypeL_comp {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [SeminormedAddCommGroup W] [NormedSpace ℂ W]
    (S : Submodule ℂ W) (L : V →L[ℂ] S) (hL : Function.Surjective L) :
    S = LinearMap.range (S.subtypeL ∘L L).toLinearMap := by
  ext x; constructor
  · intro hx; obtain ⟨v, hv⟩ := hL ⟨x, hx⟩; exact ⟨v, congrArg Subtype.val hv⟩
  · rintro ⟨v, rfl⟩; exact (L v).property

/-- **Mandrekar / Dan–Guo / Sarkar–Wick / Olofsson characterization of Beurling quotient modules.**
A quotient module `Q` of `HardySpace ι E` is a Beurling quotient module if and only if the
restricted coordinate shifts `(coordShift ι E i).restrict (hS i)` on `Qᗮ` form a doubly commuting
family of isometries. -/
theorem isBeurlingQuotientModule_iff_isDoublyCommuting_orthogonal
    {Q : Submodule ℂ (HardySpace ι E)} (hQ : IsQuotientModule Q)
    (hS : ∀ i, ∀ f ∈ Qᗮ, coordShift ι E i f ∈ Qᗮ) :
    IsBeurlingQuotientModule Q ↔
      OperatorDilation.IsDoublyCommuting (fun i ↦ (coordShift ι E i).restrict (hS i)) := by
  let R : ι → Qᗮ →L[ℂ] Qᗮ := fun i ↦ (coordShift ι E i).restrict (hS i)
  constructor
  · rintro ⟨-, E₁, _, _, _, Φ, M, hΦ, hM, hmult, hrange⟩
    have hint := (exists_isBoundedHolomorphic_isMultiplier_iff_intertwine M).mpr ⟨Φ, hΦ, hmult⟩
    have hmem_range : ∀ f : HardySpace ι E₁, M f ∈ Qᗮ := fun f ↦ by
      rw [hrange]; exact LinearMap.mem_range_self M.toLinearMap f
    have hex_pre : ∀ y : Qᗮ, ∃ f : HardySpace ι E₁, M f = y.val := fun y ↦
      (SetLike.ext_iff.mp hrange y.val).mp y.property
    let U : HardySpace ι E₁ ≃ₗᵢ[ℂ] Qᗮ :=
      { toFun := fun f ↦ ⟨M f, hmem_range f⟩
        invFun := fun y ↦ Classical.choose (hex_pre y)
        left_inv := fun f ↦ hM.injective (Classical.choose_spec (hex_pre ⟨M f, hmem_range f⟩))
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (hex_pre y))
        map_add' := fun f g ↦ Subtype.ext (map_add M f g)
        map_smul' := fun c f ↦ Subtype.ext (map_smul M c f)
        norm_map' := fun f ↦ hM.norm_map_of_map_zero (map_zero M) f }
    have hconj : R = fun i ↦ U.conjStarAlgEquiv (coordShift ι E₁ i) := by
      funext i; refine ContinuousLinearMap.ext fun y ↦ Subtype.ext ?_
      change coordShift ι E i y.val = M (coordShift ι E₁ i (U.symm y))
      rw [show M (coordShift ι E₁ i (U.symm y)) = coordShift ι E i (M (U.symm y)) from
        congrArg (fun A : HardySpace ι E₁ →L[ℂ] HardySpace ι E ↦ A (U.symm y)) (hint i)]
      exact congrArg (coordShift ι E i) (congrArg Subtype.val (U.apply_symm_apply y)).symm
    change OperatorDilation.IsDoublyCommuting R
    rw [hconj]
    exact OperatorDilation.IsDoublyCommuting.conj U (OperatorDilation.isDoublyCommuting_iff.mpr
      ⟨fun i j ↦ coordShift_comm i j, fun i j hij ↦ coordShift_doublyCommuting hij⟩)
  · intro hdc
    obtain ⟨Estar, _, M₀, hM₀_shift, hM₀_surj⟩ :=
      exists_wandering_isometry_of_doublyCommuting Qᗮ.subtypeₗᵢ (fun _ _ ↦ rfl) hdc
    have hM_iso : Isometry (Qᗮ.subtypeL ∘L M₀.toContinuousLinearMap) :=
      (AddMonoidHomClass.isometry_of_norm Qᗮ.subtypeL fun _ ↦ rfl).comp M₀.isometry
    have hM_int : ∀ i,
        (Qᗮ.subtypeL ∘L M₀.toContinuousLinearMap) ∘L coordShift ι Estar i =
          coordShift ι E i ∘L (Qᗮ.subtypeL ∘L M₀.toContinuousLinearMap) := fun i ↦
      ContinuousLinearMap.ext fun f ↦
        (congrArg (fun A : HardySpace ι Estar →L[ℂ] Qᗮ ↦ (A f : HardySpace ι E))
          (hM₀_shift i)).symm
    obtain ⟨Φ, hΦ, hmult⟩ := (exists_isBoundedHolomorphic_isMultiplier_iff_intertwine _).mp hM_int
    exact ⟨hQ, Estar, inferInstance, inferInstance, inferInstance, Φ,
      Qᗮ.subtypeL ∘L M₀.toContinuousLinearMap, hΦ, hM_iso, hmult,
      submodule_eq_range_subtypeL_comp Qᗮ M₀.toContinuousLinearMap hM₀_surj⟩

/-- **Vector-valued Beurling–Lax–Halmos theorem.** When the index set `ι` has at most one
variable (`[Subsingleton ι]`), every quotient module of `HardySpace ι E` is a Beurling quotient
module. -/
theorem isBeurlingQuotientModule_of_subsingleton [Subsingleton ι]
    {Q : Submodule ℂ (HardySpace ι E)} (hQ : IsQuotientModule Q) :
    IsBeurlingQuotientModule Q := by
  have hS := (isQuotientModule_iff_isSubmodule_orthogonal hQ.1).mp hQ
  refine (isBeurlingQuotientModule_iff_isDoublyCommuting_orthogonal hQ hS.2).mpr
    (OperatorDilation.isDoublyCommuting_iff.mpr ⟨?_, ?_⟩)
  · intro i j; rw [Subsingleton.elim i j]
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij

/-- The zero subspace `⊥` is always a Beurling quotient module. -/
theorem isBeurlingQuotientModule_bot :
    IsBeurlingQuotientModule (⊥ : Submodule ℂ (HardySpace ι E)) := by
  have hQ : IsQuotientModule (⊥ : Submodule ℂ (HardySpace ι E)) :=
    ⟨isClosed_singleton, fun _ _ hf ↦ by obtain rfl : _ = 0 := hf; simp⟩
  exact isBeurlingQuotientModule_of_exists_inner hQ
    (Φ := fun _ ↦ ContinuousLinearMap.id ℂ E)
    (M := ContinuousLinearMap.id ℂ (HardySpace ι E))
    ⟨differentiableOn_const _, 1, fun _ _ ↦ norm_id_le⟩
    isometry_id (fun _ _ _ ↦ rfl) (by simp)

end Modules

/-! ### Section 3: Variable-splitting unitary equivalence and partial-variable multipliers -/

section VariableSplitting

variable {ι ι₁ ι₂ : Type*}

/-- Canonical bijection `(ι →₀ ℕ) ≃ (ι₁ →₀ ℕ) × (ι₂ →₀ ℕ)` induced by `e : ι ≃ ι₁ ⊕ ι₂`. -/
noncomputable def splitMultiIndexEquiv (e : ι ≃ ι₁ ⊕ ι₂) :
    (ι →₀ ℕ) ≃ (ι₁ →₀ ℕ) × (ι₂ →₀ ℕ) :=
  (Finsupp.equivCongrLeft e).trans Finsupp.sumFinsuppEquivProdFinsupp

@[simp]
theorem splitMultiIndexEquiv_apply_fst (e : ι ≃ ι₁ ⊕ ι₂) (α : ι →₀ ℕ) (i₁ : ι₁) :
    (splitMultiIndexEquiv e α).1 i₁ = α (e.symm (Sum.inl i₁)) := by
  rw [splitMultiIndexEquiv, Equiv.trans_apply, Finsupp.fst_sumFinsuppEquivProdFinsupp,
    Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]

@[simp]
theorem splitMultiIndexEquiv_apply_snd (e : ι ≃ ι₁ ⊕ ι₂) (α : ι →₀ ℕ) (i₂ : ι₂) :
    (splitMultiIndexEquiv e α).2 i₂ = α (e.symm (Sum.inr i₂)) := by
  rw [splitMultiIndexEquiv, Equiv.trans_apply, Finsupp.snd_sumFinsuppEquivProdFinsupp,
    Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]

@[simp]
theorem splitMultiIndexEquiv_symm_apply_inl (e : ι ≃ ι₁ ⊕ ι₂)
    (α₁ : ι₁ →₀ ℕ) (α₂ : ι₂ →₀ ℕ) (i₁ : ι₁) :
    (splitMultiIndexEquiv e).symm (α₁, α₂) (e.symm (Sum.inl i₁)) = α₁ i₁ := by
  rw [splitMultiIndexEquiv, Equiv.symm_trans_apply, Finsupp.equivCongrLeft_symm,
    Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_inl]

@[simp]
theorem splitMultiIndexEquiv_symm_apply_inr (e : ι ≃ ι₁ ⊕ ι₂)
    (α₁ : ι₁ →₀ ℕ) (α₂ : ι₂ →₀ ℕ) (i₂ : ι₂) :
    (splitMultiIndexEquiv e).symm (α₁, α₂) (e.symm (Sum.inr i₂)) = α₂ i₂ := by
  rw [splitMultiIndexEquiv, Equiv.symm_trans_apply, Finsupp.equivCongrLeft_symm,
    Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

private lemma splitMultiIndexEquiv_symm_ext (e : ι ≃ ι₁ ⊕ ι₂) {α β : ι →₀ ℕ}
    (h1 : ∀ i₁, α (e.symm (Sum.inl i₁)) = β (e.symm (Sum.inl i₁)))
    (h2 : ∀ i₂, α (e.symm (Sum.inr i₂)) = β (e.symm (Sum.inr i₂))) : α = β := by
  ext i; rcases h : e i with i₁ | i₂
  · have hi : i = e.symm (Sum.inl i₁) := by rw [← h, Equiv.symm_apply_apply]
    subst hi; exact h1 i₁
  · have hi : i = e.symm (Sum.inr i₂) := by rw [← h, Equiv.symm_apply_apply]
    subst hi; exact h2 i₂

private lemma splitMultiIndexEquiv_symm_add (e : ι ≃ ι₁ ⊕ ι₂)
    (α₁ β₁ : ι₁ →₀ ℕ) (α₂ β₂ : ι₂ →₀ ℕ) :
    (splitMultiIndexEquiv e).symm (α₁ + β₁, α₂ + β₂) =
      (splitMultiIndexEquiv e).symm (α₁, α₂) + (splitMultiIndexEquiv e).symm (β₁, β₂) :=
  splitMultiIndexEquiv_symm_ext e (fun _ ↦ by simp) (fun _ ↦ by simp)

private lemma splitMultiIndexEquiv_symm_tsub (e : ι ≃ ι₁ ⊕ ι₂)
    (α₁ β₁ : ι₁ →₀ ℕ) (α₂ β₂ : ι₂ →₀ ℕ) :
    (splitMultiIndexEquiv e).symm (α₁ - β₁, α₂ - β₂) =
      (splitMultiIndexEquiv e).symm (α₁, α₂) - (splitMultiIndexEquiv e).symm (β₁, β₂) :=
  splitMultiIndexEquiv_symm_ext e (fun _ ↦ by simp) (fun _ ↦ by simp)

private lemma splitMultiIndexEquiv_symm_single_inl (e : ι ≃ ι₁ ⊕ ι₂) (i₁ : ι₁) (n : ℕ) :
    (splitMultiIndexEquiv e).symm (Finsupp.single i₁ n, 0) =
      Finsupp.single (e.symm (Sum.inl i₁)) n :=
  splitMultiIndexEquiv_symm_ext e
    (fun j₁ ↦ by
      rw [splitMultiIndexEquiv_symm_apply_inl]
      by_cases h : j₁ = i₁
      · subst h; simp
      · rw [Finsupp.single_eq_of_ne h,
          Finsupp.single_eq_of_ne (fun h' ↦ h (Sum.inl.inj (e.symm.injective h')))])
    (fun j₂ ↦ by
      rw [splitMultiIndexEquiv_symm_apply_inr, FunLike.coe_zero, Pi.zero_apply,
        Finsupp.single_eq_of_ne (fun h' ↦ Sum.inr_ne_inl (e.symm.injective h'))])

private lemma splitMultiIndexEquiv_symm_single_inr (e : ι ≃ ι₁ ⊕ ι₂) (i₂ : ι₂) (n : ℕ) :
    (splitMultiIndexEquiv e).symm (0, Finsupp.single i₂ n) =
      Finsupp.single (e.symm (Sum.inr i₂)) n :=
  splitMultiIndexEquiv_symm_ext e
    (fun j₁ ↦ by
      rw [splitMultiIndexEquiv_symm_apply_inl, FunLike.coe_zero, Pi.zero_apply,
        Finsupp.single_eq_of_ne (fun h' ↦ Sum.inl_ne_inr (e.symm.injective h'))])
    (fun j₂ ↦ by
      rw [splitMultiIndexEquiv_symm_apply_inr]
      by_cases h : j₂ = i₂
      · subst h; simp
      · rw [Finsupp.single_eq_of_ne h,
          Finsupp.single_eq_of_ne (fun h' ↦ h (Sum.inr.inj (e.symm.injective h')))])

section SplitEquiv

private lemma memℓp_splitVar_inner {E : Type*} [NormedAddCommGroup E] (e : ι ≃ ι₁ ⊕ ι₂)
    (f : HardySpace ι E) (α₂ : ι₂ →₀ ℕ) :
    Memℓp (fun α₁ : ι₁ →₀ ℕ ↦ f ((splitMultiIndexEquiv e).symm (α₁, α₂))) 2 :=
  memℓp_gen <| ((lp.memℓp f).summable (by norm_num)).comp_injective fun _ _ h ↦
    congrArg Prod.fst ((splitMultiIndexEquiv e).symm.injective h)

private lemma memℓp_splitVar_outer {E : Type*} [NormedAddCommGroup E] (e : ι ≃ ι₁ ⊕ ι₂)
    (f : HardySpace ι E) :
    Memℓp (fun α₂ : ι₂ →₀ ℕ ↦
      (⟨fun α₁ ↦ f ((splitMultiIndexEquiv e).symm (α₁, α₂)),
        memℓp_splitVar_inner e f α₂⟩ : HardySpace ι₁ E)) 2 := by
  let q : (ι₂ →₀ ℕ) × (ι₁ →₀ ℕ) ≃ (ι →₀ ℕ) :=
    (Equiv.prodComm _ _).trans (splitMultiIndexEquiv e).symm
  have hf : Summable (fun p : (ι₂ →₀ ℕ) × (ι₁ →₀ ℕ) ↦ ‖f (q p)‖ ^ 2) :=
    (by simpa using (lp.memℓp f).summable (by norm_num) : Summable fun α ↦ ‖f α‖ ^ 2).comp_injective
      q.injective
  refine memℓp_gen <| (((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mp hf).2).congr fun α₂ ↦ ?_
  have hsq : ∑' α₁ : ι₁ →₀ ℕ, ‖f (q (α₂, α₁))‖ ^ 2 =
      ‖(⟨fun α₁ ↦ f ((splitMultiIndexEquiv e).symm (α₁, α₂)),
        memℓp_splitVar_inner e f α₂⟩ : HardySpace ι₁ E)‖ ^ 2 := by
    simpa [q] using (lp.hasSum_norm (p := 2) (by norm_num)
      (⟨fun α₁ ↦ f ((splitMultiIndexEquiv e).symm (α₁, α₂)),
        memℓp_splitVar_inner e f α₂⟩ : HardySpace ι₁ E)).tsum_eq
  simpa using hsq

private lemma memℓp_splitVar_symm {E : Type*} [NormedAddCommGroup E] (e : ι ≃ ι₁ ⊕ ι₂)
    (g : HardySpace ι₂ (HardySpace ι₁ E)) :
    Memℓp (fun α : ι →₀ ℕ ↦ g (splitMultiIndexEquiv e α).2 (splitMultiIndexEquiv e α).1) 2 := by
  let q : (ι₂ →₀ ℕ) × (ι₁ →₀ ℕ) ≃ (ι →₀ ℕ) :=
    (Equiv.prodComm _ _).trans (splitMultiIndexEquiv e).symm
  have hinner : ∀ α₂ : ι₂ →₀ ℕ, Summable (fun α₁ : ι₁ →₀ ℕ ↦ ‖g α₂ α₁‖ ^ 2) := fun α₂ ↦ by
    simpa using (lp.memℓp (g α₂)).summable (by norm_num)
  have houter : Summable (fun α₂ : ι₂ →₀ ℕ ↦ ∑' α₁ : ι₁ →₀ ℕ, ‖g α₂ α₁‖ ^ 2) :=
    (by simpa using (lp.memℓp g).summable (by norm_num) : Summable fun α₂ ↦ ‖g α₂‖ ^ 2).congr
      fun α₂ ↦ (show ∑' α₁, ‖g α₂ α₁‖ ^ 2 = ‖g α₂‖ ^ 2 by
        simpa using (lp.hasSum_norm (p := 2) (by norm_num) (g α₂)).tsum_eq).symm
  have hprod : Summable (fun p : (ι₂ →₀ ℕ) × (ι₁ →₀ ℕ) ↦ ‖g p.1 p.2‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨hinner, houter⟩
  refine memℓp_gen ?_
  have hcomp : Summable (fun α : ι →₀ ℕ ↦ ‖g (q.symm α).1 (q.symm α).2‖ ^ 2) :=
    hprod.comp_injective q.symm.injective
  simpa [q] using hcomp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Variable-splitting unitary equivalence.** Given `e : ι ≃ ι₁ ⊕ ι₂`, identifies
`HardySpace ι E` unitarily with `HardySpace ι₂ (HardySpace ι₁ E)`. -/
noncomputable def splitVarEquiv (e : ι ≃ ι₁ ⊕ ι₂) :
    HardySpace ι E ≃ₗᵢ[ℂ] HardySpace ι₂ (HardySpace ι₁ E) where
  toFun f := ⟨fun α₂ ↦ ⟨fun α₁ ↦ f ((splitMultiIndexEquiv e).symm (α₁, α₂)),
    memℓp_splitVar_inner e f α₂⟩, memℓp_splitVar_outer e f⟩
  invFun g := ⟨fun α ↦ g (splitMultiIndexEquiv e α).2 (splitMultiIndexEquiv e α).1,
    memℓp_splitVar_symm e g⟩
  left_inv f := by ext α; simp
  right_inv g := by ext α₂ α₁; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let q : (ι₂ →₀ ℕ) × (ι₁ →₀ ℕ) ≃ (ι →₀ ℕ) :=
      (Equiv.prodComm _ _).trans (splitMultiIndexEquiv e).symm
    let out : HardySpace ι₂ (HardySpace ι₁ E) :=
      ⟨fun α₂ ↦ ⟨fun α₁ ↦ f ((splitMultiIndexEquiv e).symm (α₁, α₂)),
        memℓp_splitVar_inner e f α₂⟩, memℓp_splitVar_outer e f⟩
    have hf : HasSum (fun α : ι →₀ ℕ ↦ ‖f α‖ ^ 2) (‖f‖ ^ 2) := by
      simpa using lp.hasSum_norm (p := 2) (by norm_num) f
    have hout : HasSum (fun α₂ : ι₂ →₀ ℕ ↦ ‖out α₂‖ ^ 2) (‖out‖ ^ 2) := by
      simpa using lp.hasSum_norm (p := 2) (by norm_num) out
    have hprod : Summable (fun p : (ι₂ →₀ ℕ) × (ι₁ →₀ ℕ) ↦ ‖f (q p)‖ ^ 2) :=
      hf.summable.comp_injective q.injective
    have hsq : ‖out‖ ^ 2 = ‖f‖ ^ 2 := by
      calc ‖out‖ ^ 2 = ∑' α₂ : ι₂ →₀ ℕ, ‖out α₂‖ ^ 2 := hout.tsum_eq.symm
        _ = ∑' α₂ : ι₂ →₀ ℕ, ∑' α₁ : ι₁ →₀ ℕ, ‖f (q (α₂, α₁))‖ ^ 2 :=
            tsum_congr fun α₂ ↦ by
              simpa [out, q] using (lp.hasSum_norm (p := 2) (by norm_num) (out α₂)).tsum_eq.symm
        _ = ∑' p : (ι₂ →₀ ℕ) × (ι₁ →₀ ℕ), ‖f (q p)‖ ^ 2 :=
            (hprod.tsum_prod' (fun α₂ ↦ hprod.comp_injective fun _ _ h ↦ by simpa using h)).symm
        _ = ∑' α : ι →₀ ℕ, ‖f α‖ ^ 2 := Equiv.tsum_eq q (fun α ↦ ‖f α‖ ^ 2)
        _ = ‖f‖ ^ 2 := hf.tsum_eq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem splitVarEquiv_apply_coe (e : ι ≃ ι₁ ⊕ ι₂) (f : HardySpace ι E)
    (α₂ : ι₂ →₀ ℕ) (α₁ : ι₁ →₀ ℕ) :
    splitVarEquiv e f α₂ α₁ = f ((splitMultiIndexEquiv e).symm (α₁, α₂)) := by rfl

@[simp]
theorem splitVarEquiv_symm_apply_coe (e : ι ≃ ι₁ ⊕ ι₂)
    (g : HardySpace ι₂ (HardySpace ι₁ E)) (α : ι →₀ ℕ) :
    (splitVarEquiv e).symm g α =
      g (splitMultiIndexEquiv e α).2 (splitMultiIndexEquiv e α).1 := by rfl

@[simp]
theorem splitVarEquiv_monomialVec (e : ι ≃ ι₁ ⊕ ι₂) (α : ι →₀ ℕ) (e₀ : E) :
    splitVarEquiv e (monomialVec ι α e₀) =
      monomialVec ι₂ (splitMultiIndexEquiv e α).2
        (monomialVec ι₁ (splitMultiIndexEquiv e α).1 e₀) := by
  ext α₂ α₁; simp only [splitVarEquiv_apply_coe, monomialVec_apply]
  have hiff : (splitMultiIndexEquiv e).symm (α₁, α₂) = α ↔
      α₂ = (splitMultiIndexEquiv e α).2 ∧ α₁ = (splitMultiIndexEquiv e α).1 := by
    rw [Equiv.symm_apply_eq, Prod.ext_iff, and_comm]
  by_cases h2 : α₂ = (splitMultiIndexEquiv e α).2
  · by_cases h1 : α₁ = (splitMultiIndexEquiv e α).1
    · rw [ite_eq_left (hiff.mpr ⟨h2, h1⟩), ite_eq_left h2, monomialVec_apply, ite_eq_left h1]
    · rw [ite_eq_right (fun h ↦ h1 (hiff.mp h).2), ite_eq_left h2, monomialVec_apply,
        ite_eq_right h1]
  · rw [ite_eq_right (fun h ↦ h2 (hiff.mp h).1), ite_eq_right h2]; rfl

/-- `splitVarEquiv e` intertwines `coordShift` in the `ι₂`-variables with the outer coordinate
shift on `HardySpace ι₂ (HardySpace ι₁ E)`. -/
theorem splitVarEquiv_coordShift_inr (e : ι ≃ ι₁ ⊕ ι₂) (i₂ : ι₂) (f : HardySpace ι E) :
    splitVarEquiv e (coordShift ι E (e.symm (Sum.inr i₂)) f) =
      coordShift ι₂ (HardySpace ι₁ E) i₂ (splitVarEquiv e f) := by
  ext α₂ α₁; simp only [splitVarEquiv_apply_coe, coordShift_apply_coe,
    splitMultiIndexEquiv_symm_apply_inr]
  by_cases h : 1 ≤ α₂ i₂
  · rw [ite_eq_left h, ite_eq_left h, splitVarEquiv_apply_coe,
      ← splitMultiIndexEquiv_symm_single_inr e i₂ 1, ← splitMultiIndexEquiv_symm_tsub, tsub_zero]
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- `splitVarEquiv e` intertwines backward shifts in the `ι₂`-variables with the outer backward
shift on `HardySpace ι₂ (HardySpace ι₁ E)`. -/
theorem splitVarEquiv_coordShift_adjoint_inr [CompleteSpace E] (e : ι ≃ ι₁ ⊕ ι₂)
    (i₂ : ι₂) (f : HardySpace ι E) :
    splitVarEquiv e (((coordShift ι E (e.symm (Sum.inr i₂)))†) f) =
      ((coordShift ι₂ (HardySpace ι₁ E) i₂)†) (splitVarEquiv e f) := by
  ext α₂ α₁; simp only [splitVarEquiv_apply_coe, coordShift_adjoint_apply_coe,
    ← splitMultiIndexEquiv_symm_single_inr e i₂ 1, ← splitMultiIndexEquiv_symm_add, add_zero]

/-- `splitVarEquiv e` intertwines `coordShift` in the `ι₁`-variables with coefficientwise
coordinate shift on `HardySpace ι₁ E`. -/
theorem splitVarEquiv_coordShift_inl (e : ι ≃ ι₁ ⊕ ι₂) (i₁ : ι₁) (f : HardySpace ι E)
    (α₂ : ι₂ →₀ ℕ) :
    splitVarEquiv e (coordShift ι E (e.symm (Sum.inl i₁)) f) α₂ =
      coordShift ι₁ E i₁ (splitVarEquiv e f α₂) := by
  ext α₁; simp only [splitVarEquiv_apply_coe, coordShift_apply_coe,
    splitMultiIndexEquiv_symm_apply_inl]
  by_cases h : 1 ≤ α₁ i₁
  · rw [ite_eq_left h, ite_eq_left h, ← splitMultiIndexEquiv_symm_single_inl e i₁ 1,
      ← splitMultiIndexEquiv_symm_tsub, tsub_zero]
  · rw [ite_eq_right h, ite_eq_right h]

/-- `splitVarEquiv e` intertwines backward shifts in the `ι₁`-variables with coefficientwise
backward shift on `HardySpace ι₁ E`. -/
theorem splitVarEquiv_coordShift_adjoint_inl [CompleteSpace E] (e : ι ≃ ι₁ ⊕ ι₂)
    (i₁ : ι₁) (f : HardySpace ι E) (α₂ : ι₂ →₀ ℕ) :
    splitVarEquiv e (((coordShift ι E (e.symm (Sum.inl i₁)))†) f) α₂ =
      ((coordShift ι₁ E i₁)†) (splitVarEquiv e f α₂) := by
  ext α₁; simp only [splitVarEquiv_apply_coe, coordShift_adjoint_apply_coe,
    ← splitMultiIndexEquiv_symm_single_inl e i₁ 1, ← splitMultiIndexEquiv_symm_add, add_zero]

end SplitEquiv

section LiftInl

private noncomputable def restrictCoordCLM {κ : Type*} (g : κ → ι) (hg : Function.Injective g) :
    MultidiskAmbient ι →L[ℂ] MultidiskAmbient κ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ⟨fun k ↦ z (g k), by
        change Memℓp (fun k ↦ z (g k)) 2
        have hinj : Set.InjOn g Set.univ := fun _ _ _ _ h ↦ hg h
        convert (lp.memℓp z).indicator_comp hinj using 1; ext k; simp [Set.indicator]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun z ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
        (g := g) (fun _ _ _ _ h ↦ hg h) fun k ↦ by
          change z (g k) = Set.univ.indicator (⇑z ∘ g) k; simp [Set.indicator]

/-- Coordinate restriction `MultidiskAmbient ι →L[ℂ] MultidiskAmbient ι₁` along
`e : ι ≃ ι₁ ⊕ ι₂`. -/
noncomputable def restrictInlCLM (e : ι ≃ ι₁ ⊕ ι₂) :
    MultidiskAmbient ι →L[ℂ] MultidiskAmbient ι₁ :=
  restrictCoordCLM (fun i₁ ↦ e.symm (Sum.inl i₁)) fun _ _ h ↦ Sum.inl.inj (e.symm.injective h)

@[simp]
theorem restrictInlCLM_apply (e : ι ≃ ι₁ ⊕ ι₂) (z : MultidiskAmbient ι) (i₁ : ι₁) :
    restrictInlCLM e z i₁ = z (e.symm (Sum.inl i₁)) := by rfl

/-- `restrictInlCLM e` maps `multidisk ι` into `multidisk ι₁`. -/
theorem restrictInlCLM_mem_multidisk (e : ι ≃ ι₁ ⊕ ι₂) {z : MultidiskAmbient ι}
    (hz : z ∈ multidisk ι) : restrictInlCLM e z ∈ multidisk ι₁ := fun i₁ ↦
  hz (e.symm (Sum.inl i₁))

/-- Coordinate restriction `MultidiskAmbient ι →L[ℂ] MultidiskAmbient ι₂` along
`e : ι ≃ ι₁ ⊕ ι₂`. -/
noncomputable def restrictInrCLM (e : ι ≃ ι₁ ⊕ ι₂) :
    MultidiskAmbient ι →L[ℂ] MultidiskAmbient ι₂ :=
  restrictCoordCLM (fun i₂ ↦ e.symm (Sum.inr i₂)) fun _ _ h ↦ Sum.inr.inj (e.symm.injective h)

@[simp]
theorem restrictInrCLM_apply (e : ι ≃ ι₁ ⊕ ι₂) (z : MultidiskAmbient ι) (i₂ : ι₂) :
    restrictInrCLM e z i₂ = z (e.symm (Sum.inr i₂)) := by rfl

private lemma monomialEval_split (e : ι ≃ ι₁ ⊕ ι₂) (z : MultidiskAmbient ι) (α : ι →₀ ℕ) :
    monomialEval z α =
      monomialEval (restrictInlCLM e z) (splitMultiIndexEquiv e α).1 *
        monomialEval (restrictInrCLM e z) (splitMultiIndexEquiv e α).2 := by
  classical
  have h1 : monomialEval (restrictInlCLM e z) (splitMultiIndexEquiv e α).1 =
      ∏ i₁ ∈ (splitMultiIndexEquiv e α).1.support,
        (z (e.symm (Sum.inl i₁))) ^ (α (e.symm (Sum.inl i₁))) := by
    rw [monomialEval_def]; exact Finset.prod_congr rfl fun _ _ ↦ by simp
  have h2 : monomialEval (restrictInrCLM e z) (splitMultiIndexEquiv e α).2 =
      ∏ i₂ ∈ (splitMultiIndexEquiv e α).2.support,
        (z (e.symm (Sum.inr i₂))) ^ (α (e.symm (Sum.inr i₂))) := by
    rw [monomialEval_def]; exact Finset.prod_congr rfl fun _ _ ↦ by simp
  let s₁ : Finset ι := (splitMultiIndexEquiv e α).1.support.image (fun i₁ ↦ e.symm (Sum.inl i₁))
  let s₂ : Finset ι := (splitMultiIndexEquiv e α).2.support.image (fun i₂ ↦ e.symm (Sum.inr i₂))
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
    rcases Finset.mem_image.mp hi₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨_, _, h⟩
    exact Sum.inr_ne_inl (e.symm.injective h)
  have hunion : α.support = s₁ ∪ s₂ := by
    ext i; simp only [Finset.mem_union, s₁, s₂, Finset.mem_image, Finsupp.mem_support_iff]
    constructor
    · intro hi; rcases h : e i with i₁ | i₂
      · left; exact ⟨i₁, by simpa [← h] using hi, by rw [← h, Equiv.symm_apply_apply]⟩
      · right; exact ⟨i₂, by simpa [← h] using hi, by rw [← h, Equiv.symm_apply_apply]⟩
    · rintro (⟨_, hi₁, rfl⟩ | ⟨_, hi₂, rfl⟩) <;> simpa using ‹_›
  rw [monomialEval_def, hunion, Finset.prod_union hdisj, h1, h2]
  congr 1
  · exact Finset.prod_image fun _ _ _ _ h ↦ Sum.inl.inj (e.symm.injective h)
  · exact Finset.prod_image fun _ _ _ _ h ↦ Sum.inr.inj (e.symm.injective h)

/-- Composing a bounded holomorphic function on `multidisk ι₁` with `restrictInlCLM e` produces a
bounded holomorphic function on `multidisk ι`. -/
theorem isBoundedHolomorphic_comp_restrictInlCLM {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (e : ι ≃ ι₁ ⊕ ι₂) {Φ₀ : MultidiskAmbient ι₁ → E₁ →L[ℂ] E₂}
    (hΦ₀ : IsBoundedHolomorphic Φ₀) :
    IsBoundedHolomorphic (fun z ↦ Φ₀ (restrictInlCLM e z)) :=
  ⟨hΦ₀.1.comp (restrictInlCLM e).differentiable.differentiableOn
      fun _ hz ↦ restrictInlCLM_mem_multidisk e hz,
   hΦ₀.2.imp fun _ hC _ hz ↦ hC _ (restrictInlCLM_mem_multidisk e hz)⟩

section LiftInlBasic

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]

/-- Lift an operator `M₀ : HardySpace ι₁ E₁ →L[ℂ] HardySpace ι₁ E₂` to
`HardySpace ι E₁ →L[ℂ] HardySpace ι E₂` along `e : ι ≃ ι₁ ⊕ ι₂` by acting coefficientwise on the
`ι₁`-slices of `splitVarEquiv e`. -/
noncomputable def liftInlCLM (e : ι ≃ ι₁ ⊕ ι₂)
    (M₀ : HardySpace ι₁ E₁ →L[ℂ] HardySpace ι₁ E₂) :
    HardySpace ι E₁ →L[ℂ] HardySpace ι E₂ :=
  (splitVarEquiv (E := E₂) e).symm.toLinearIsometry.toContinuousLinearMap ∘L
    mapCoeffCLM ι₂ M₀ ∘L
    (splitVarEquiv (E := E₁) e).toLinearIsometry.toContinuousLinearMap

theorem liftInlCLM_def (e : ι ≃ ι₁ ⊕ ι₂) (M₀ : HardySpace ι₁ E₁ →L[ℂ] HardySpace ι₁ E₂)
    (f : HardySpace ι E₁) :
    liftInlCLM e M₀ f = (splitVarEquiv e).symm (mapCoeffCLM ι₂ M₀ (splitVarEquiv e f)) := by rfl

/-- Lifting an isometry along `splitVarEquiv e` produces an isometry. -/
theorem isometry_liftInlCLM (e : ι ≃ ι₁ ⊕ ι₂) {M₀ : HardySpace ι₁ E₁ →L[ℂ] HardySpace ι₁ E₂}
    (hM₀ : Isometry M₀) : Isometry (liftInlCLM e M₀) :=
  ((splitVarEquiv (E := E₂) e).symm.isometry.comp (isometry_mapCoeffCLM hM₀)).comp
    (splitVarEquiv (E := E₁) e).isometry

/-- If `M₀` intertwines all `ι₁`-coordinate shifts, then `liftInlCLM e M₀` intertwines all
`ι`-coordinate shifts. -/
theorem liftInlCLM_intertwine (e : ι ≃ ι₁ ⊕ ι₂) {M₀ : HardySpace ι₁ E₁ →L[ℂ] HardySpace ι₁ E₂}
    (hint : ∀ i₁, M₀ ∘L coordShift ι₁ E₁ i₁ = coordShift ι₁ E₂ i₁ ∘L M₀) (i : ι) :
    liftInlCLM e M₀ ∘L coordShift ι E₁ i = coordShift ι E₂ i ∘L liftInlCLM e M₀ := by
  refine ContinuousLinearMap.ext fun f ↦ (splitVarEquiv (E := E₂) e).injective ?_
  simp only [comp_apply, liftInlCLM_def, LinearIsometryEquiv.apply_symm_apply]
  rcases h : e i with i₁ | i₂
  · have hi : i = e.symm (Sum.inl i₁) := by rw [← h, Equiv.symm_apply_apply]
    subst hi; refine lp.ext (funext fun α₂ ↦ ?_)
    simp only [mapCoeffCLM_apply_coe, splitVarEquiv_coordShift_inl,
      LinearIsometryEquiv.apply_symm_apply]
    exact congrArg (fun T : HardySpace ι₁ E₁ →L[ℂ] HardySpace ι₁ E₂ ↦ T (splitVarEquiv e f α₂))
      (hint i₁)
  · have hi : i = e.symm (Sum.inr i₂) := by rw [← h, Equiv.symm_apply_apply]
    subst hi
    rw [splitVarEquiv_coordShift_inr, splitVarEquiv_coordShift_inr,
      LinearIsometryEquiv.apply_symm_apply]
    exact congrArg (fun T : HardySpace ι₂ (HardySpace ι₁ E₁) →L[ℂ]
      HardySpace ι₂ (HardySpace ι₁ E₂) ↦ T (splitVarEquiv e f))
      (mapCoeffCLM_comp_coordShift M₀ i₂)

end LiftInlBasic

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]

private lemma evalAt_splitVarEquiv_symm_monomialVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (e : ι ≃ ι₁ ⊕ ι₂) (z : MultidiskAmbient ι)
    (hz : z ∈ multidisk ι) (α₂ : ι₂ →₀ ℕ) (g : HardySpace ι₁ E) :
    evalAt z hz ((splitVarEquiv e).symm (monomialVec ι₂ α₂ g)) =
      monomialEval (restrictInrCLM e z) α₂ •
        evalAt (restrictInlCLM e z) (restrictInlCLM_mem_multidisk e hz) g := by
  let L : HardySpace ι₁ E →L[ℂ] HardySpace ι E :=
    (splitVarEquiv (E := E) e).symm.toLinearIsometry.toContinuousLinearMap ∘L
      LinearMap.mkContinuous
        { toFun := fun h ↦ monomialVec ι₂ α₂ h
          map_add' := monomialVec_add α₂
          map_smul' := monomialVec_smul α₂ }
        1 (fun h ↦ by simp)
  have hclm : evalAt z hz ∘L L =
      monomialEval (restrictInrCLM e z) α₂ •
        evalAt (restrictInlCLM e z) (restrictInlCLM_mem_multidisk e hz) :=
    ContinuousLinearMap.ext_on dense_span_monomialVec <| by
      rintro _ ⟨α₁, e₀, rfl⟩
      have harg : (splitVarEquiv e).symm (monomialVec ι₂ α₂ (monomialVec ι₁ α₁ e₀)) =
          monomialVec ι ((splitMultiIndexEquiv e).symm (α₁, α₂)) e₀ :=
        (splitVarEquiv e).injective <| by
          rw [LinearIsometryEquiv.apply_symm_apply, splitVarEquiv_monomialVec,
            Equiv.apply_symm_apply]
      change evalAt z hz ((splitVarEquiv e).symm (monomialVec ι₂ α₂ (monomialVec ι₁ α₁ e₀))) =
        monomialEval (restrictInrCLM e z) α₂ •
          evalAt (restrictInlCLM e z) (restrictInlCLM_mem_multidisk e hz) (monomialVec ι₁ α₁ e₀)
      rw [harg, evalAt_monomialVec, evalAt_monomialVec, monomialEval_split e z,
        Equiv.apply_symm_apply, mul_comm, mul_smul]
  exact congrArg (fun T : HardySpace ι₁ E →L[ℂ] E ↦ T g) hclm

/-- Lifting a multiplier `M₀` with symbol `Φ₀` yields a multiplier with symbol
`z ↦ Φ₀ (restrictInlCLM e z)`. -/
theorem isMultiplier_liftInlCLM (e : ι ≃ ι₁ ⊕ ι₂) {Φ₀ : MultidiskAmbient ι₁ → E₁ →L[ℂ] E₂}
    {M₀ : HardySpace ι₁ E₁ →L[ℂ] HardySpace ι₁ E₂} (hM₀ : IsMultiplier Φ₀ M₀) :
    IsMultiplier (fun z ↦ Φ₀ (restrictInlCLM e z)) (liftInlCLM e M₀) := fun z hz f ↦ by
  have hclm : evalAt z hz ∘L liftInlCLM e M₀ = Φ₀ (restrictInlCLM e z) ∘L evalAt z hz :=
    ContinuousLinearMap.ext_on dense_span_monomialVec <| by
      rintro _ ⟨α, e₁, rfl⟩
      rw [comp_apply, comp_apply, liftInlCLM_def, splitVarEquiv_monomialVec,
        mapCoeffCLM_monomialVec, evalAt_splitVarEquiv_symm_monomialVec,
        hM₀ _ (restrictInlCLM_mem_multidisk e hz), evalAt_monomialVec, evalAt_monomialVec,
        monomialEval_split e z, mul_comm, mul_smul, map_smul, map_smul, map_smul]
  exact congrArg (fun T : HardySpace ι E₁ →L[ℂ] E₂ ↦ T f) hclm

/-- Composing an inner function on `multidisk ι₁` with `restrictInlCLM e` produces an inner
function on `multidisk ι`. -/
theorem isInnerFunction_comp_restrictInlCLM (e : ι ≃ ι₁ ⊕ ι₂)
    {Φ₀ : MultidiskAmbient ι₁ → E₁ →L[ℂ] E₂} (hΦ₀ : IsInnerFunction Φ₀) :
    IsInnerFunction (fun z ↦ Φ₀ (restrictInlCLM e z)) := by
  obtain ⟨hbh, M₀, hiso, hmult⟩ := hΦ₀
  exact ⟨isBoundedHolomorphic_comp_restrictInlCLM e hbh, liftInlCLM e M₀,
    isometry_liftInlCLM e hiso, isMultiplier_liftInlCLM e hmult⟩

end LiftInl

end VariableSplitting

/-! ### Section 4: Non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete positive witness on the nontrivial bidisk Hardy space `HardySpace (Fin 2) ℂ`:
there exists a Beurling quotient module (namely `⊥`). -/
theorem exists_isBeurlingQuotientModule_witness :
    ∃ Q : Submodule ℂ (HardySpace (Fin 2) ℂ), IsBeurlingQuotientModule Q :=
  ⟨⊥, isBeurlingQuotientModule_bot⟩

private def degLeOneSubmodule : Submodule ℂ (HardySpace (Fin 2) ℂ) where
  carrier := {f | ∀ γ : Fin 2 →₀ ℕ, 2 ≤ γ 0 + γ 1 → f γ = 0}
  add_mem' hf hg γ hγ := by simp [hf γ hγ, hg γ hγ]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hf γ hγ := by simp [hf γ hγ]

private lemma degLeOneSubmodule_isQuotientModule : IsQuotientModule degLeOneSubmodule := by
  refine ⟨?_, fun i f hf γ hγ ↦ ?_⟩
  · have heq : (degLeOneSubmodule : Set (HardySpace (Fin 2) ℂ)) =
        ⋂ (γ : Fin 2 →₀ ℕ) (_ : 2 ≤ γ 0 + γ 1),
          (lp.evalCLM ℂ (fun _ : Fin 2 →₀ ℕ ↦ ℂ) 2 γ) ⁻¹' {(0 : ℂ)} := by
      ext f
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      rfl
    rw [heq]
    exact isClosed_iInter fun γ ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (lp.evalCLM ℂ (fun _ : Fin 2 →₀ ℕ ↦ ℂ) 2 γ).continuous
  · rw [coordShift_adjoint_apply_coe]
    refine hf _ ?_
    simp only [add_apply]
    omega

private lemma not_doublyCommuting_of_witness {ι : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : ι → H →L[ℂ] H} {i j : ι} (hij : i ≠ j)
    {x y : H} (hperp : ∀ w : H, ⟪x, R j w⟫_ℂ = 0) (hne : ⟪R i x, R j y⟫_ℂ ≠ 0) :
    ¬ OperatorDilation.IsDoublyCommuting R := by
  intro hdc
  have hRjx : ((R j)†) x = 0 :=
    ext_inner_right ℂ fun w ↦ by rw [adjoint_inner_left, inner_zero_left, hperp w]
  have heq := congrArg (fun A : H →L[ℂ] H ↦ ⟪A x, y⟫_ℂ)
    ((OperatorDilation.isDoublyCommuting_iff.mp hdc).2 i j hij)
  simp only [comp_apply, hRjx, map_zero, inner_zero_left, adjoint_inner_left] at heq
  exact hne heq

private lemma not_beurling_of_monomial_witness {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Q : Submodule ℂ (HardySpace ι E)}
    (hQ : IsQuotientModule Q) {i j : ι} (hij : i ≠ j) {e : E} (he : e ≠ 0)
    (h1 : monomialVec ι (Finsupp.single i 1) e ∈ Q)
    (hα : monomialVec ι (Finsupp.single i 1 + Finsupp.single j 1) e ∈ Qᗮ)
    (hβ : monomialVec ι (Finsupp.single i 2) e ∈ Qᗮ) :
    ¬ IsBeurlingQuotientModule Q := by
  intro hB
  have hS := (isQuotientModule_iff_isSubmodule_orthogonal hQ.1).mp hQ
  have hdc := (isBeurlingQuotientModule_iff_isDoublyCommuting_orthogonal hQ hS.2).mp hB
  let α : ι →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
  let β : ι →₀ ℕ := Finsupp.single i 2
  refine not_doublyCommuting_of_witness hij
    (x := (⟨monomialVec ι α e, hα⟩ : Qᗮ)) (y := (⟨monomialVec ι β e, hβ⟩ : Qᗮ))
    (fun w ↦ ?_) ?_ hdc
  · rw [Submodule.coe_inner, coe_restrict_apply]
    change ⟪monomialVec ι α e, coordShift ι E j w.val⟫_ℂ = 0
    have hαj : 1 ≤ α j := by simp [α]
    have hsub : α - Finsupp.single j 1 = Finsupp.single i 1 := by
      simp [α, add_tsub_cancel_right]
    rw [inner_monomialVec_left, coordShift_apply_coe, ite_eq_left hαj, hsub,
      ← inner_monomialVec_left]
    exact (Submodule.mem_orthogonal Q _).mp w.property _ h1
  · rw [Submodule.coe_inner, coe_restrict_apply, coe_restrict_apply]
    change ⟪coordShift ι E i (monomialVec ι α e), coordShift ι E j (monomialVec ι β e)⟫_ℂ ≠ 0
    have hidx : α + Finsupp.single i 1 = β + Finsupp.single j 1 := by
      simp only [α, β, add_right_comm, ← Finsupp.single_add]
    rw [coordShift_monomialVec, coordShift_monomialVec, hidx, inner_monomialVec_right,
      monomialVec_apply_self]
    exact fun h ↦ he (inner_self_eq_zero.mp h)

/-- Concrete negative witness on the nontrivial bidisk Hardy space `HardySpace (Fin 2) ℂ`:
the 3-dimensional subspace of polynomials of total degree at most `1` is a quotient module that
is not a Beurling quotient module. -/
theorem exists_isQuotientModule_not_beurling_witness :
    ∃ Q : Submodule ℂ (HardySpace (Fin 2) ℂ),
      IsQuotientModule Q ∧ ¬ IsBeurlingQuotientModule Q := by
  have hmem_orth : ∀ γ : Fin 2 →₀ ℕ, 2 ≤ γ 0 + γ 1 →
      monomialVec (Fin 2) γ (1 : ℂ) ∈ degLeOneSubmoduleᗮ := fun γ hγ ↦
    (Submodule.mem_orthogonal degLeOneSubmodule _).mpr fun f hf ↦ by
      rw [inner_monomialVec_right, hf γ hγ, inner_zero_left]
  refine ⟨degLeOneSubmodule, degLeOneSubmodule_isQuotientModule,
    not_beurling_of_monomial_witness degLeOneSubmodule_isQuotientModule Fin.zero_ne_one
      (one_ne_zero : (1 : ℂ) ≠ 0)
      (fun γ hγ ↦ monomialVec_apply_ne (fun h ↦ by subst h; simp at hγ) 1)
      (hmem_orth _ (by simp)) (hmem_orth _ (by simp))⟩

end NonVacuityWitnesses

end HardyMultidisk
