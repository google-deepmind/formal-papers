module

public import PaperLib.NumericalAnalysis.Approximation.NaturalCubicSpline.Regularity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Continuous-Linear Spline Operators, Uniform Bounds, and Bochner Commutation

Continuous-linear operator structure on $C([a, b], \mathbb{R})$, uniform supremum-norm bounds,
Bochner expectation commutation, and $L^2(\Omega, P)$ supremum-derivative estimates for uniform
natural cubic splines (`NumericalAnalysis.naturalCubicSpline`), proved under standard Lean axioms:

1. **Continuous-linear evaluation and restriction operators** (`naturalCubicSplineEvalCLM`,
   `naturalCubicSplineDerivEvalCLM`, `naturalCubicSplineSecondDerivEvalCLM`,
   `naturalCubicSplineCLM`, `naturalCubicSplineDerivCLM`, `naturalCubicSplineSecondDerivCLM`) and
   uniform operator-norm bounds on `[a, b]` (`exists_bound_naturalCubicSpline_Icc`,
   `exists_bound_naturalCubicSplineDeriv_Icc`, `exists_bound_naturalCubicSplineSecondDeriv_Icc`).
2. **Bochner expectation commutation and $L^2$ supremum-derivative bounds**
   (`integrable_naturalCubicSpline`, `naturalCubicSpline_integral_comm`,
   `integrable_naturalCubicSplineDeriv`, `naturalCubicSplineDeriv_integral_comm`,
   `integrable_naturalCubicSplineSecondDeriv`, `naturalCubicSplineSecondDeriv_integral_comm`,
   `integrable_sup_naturalCubicSplineDeriv_sq`, `integral_sup_naturalCubicSplineDeriv_sq_le`).
3. **Norm, commutation, and integrability witnesses** (`norm_naturalCubicSplineCLM_const`,
   `one_le_norm_naturalCubicSplineCLM`, `inv_sub_le_norm_naturalCubicSplineDerivCLM`,
   `naturalCubicSpline_integral_comm_witness_bool`,
   `not_integrable_naturalCubicSpline_const_count`).

## Main declarations

* `NumericalAnalysis.naturalCubicSplineEvalCLM`,
  `NumericalAnalysis.naturalCubicSplineDerivEvalCLM`,
  `NumericalAnalysis.naturalCubicSplineSecondDerivEvalCLM`.
* `NumericalAnalysis.naturalCubicSplineCLM`, `NumericalAnalysis.naturalCubicSplineDerivCLM`,
  `NumericalAnalysis.naturalCubicSplineSecondDerivCLM`,
  `NumericalAnalysis.exists_bound_naturalCubicSpline_Icc`,
  `NumericalAnalysis.exists_bound_naturalCubicSplineDeriv_Icc`,
  `NumericalAnalysis.exists_bound_naturalCubicSplineSecondDeriv_Icc`.
* `NumericalAnalysis.integrable_naturalCubicSpline`,
  `NumericalAnalysis.naturalCubicSpline_integral_comm`,
  `NumericalAnalysis.integrable_naturalCubicSplineDeriv`,
  `NumericalAnalysis.naturalCubicSplineDeriv_integral_comm`,
  `NumericalAnalysis.integrable_naturalCubicSplineSecondDeriv`,
  `NumericalAnalysis.naturalCubicSplineSecondDeriv_integral_comm`,
  `NumericalAnalysis.integrable_sup_naturalCubicSplineDeriv_sq`,
  `NumericalAnalysis.integral_sup_naturalCubicSplineDeriv_sq_le`.
* `NumericalAnalysis.norm_naturalCubicSplineCLM_const`,
  `NumericalAnalysis.one_le_norm_naturalCubicSplineCLM`,
  `NumericalAnalysis.inv_sub_le_norm_naturalCubicSplineDerivCLM`,
  `NumericalAnalysis.naturalCubicSpline_integral_comm_witness_bool`,
  `NumericalAnalysis.not_integrable_naturalCubicSpline_const_count`.

## References

* Sundar Ganesh, Fabio Nobile, *Gradient-based optimisation of the conditional-value-at-risk
  using the multi-level Monte Carlo method*, arXiv:2210.03485 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open MeasureTheory

namespace NumericalAnalysis

/-! ### 1. Continuous-Linear Operators and Uniform Bounds -/

section ContinuousLinearOperators

private lemma linearMap_pi_eq_sum {m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (ℝ → ℝ))
    (y : Fin m → ℝ) (t : ℝ) :
    L y t = ∑ r : Fin m, y r * L (Pi.single r 1) t := by
  have hy : y = ∑ r : Fin m, y r • Pi.single (M := fun _ ↦ ℝ) r (1 : ℝ) := pi_eq_sum_univ' y
  calc
    L y t = L (∑ r : Fin m, y r • Pi.single (M := fun _ ↦ ℝ) r (1 : ℝ)) t := by rw [← hy]
    _ = (∑ r : Fin m, y r • L (Pi.single r 1)) t := by simp only [map_sum, map_smul]
    _ = ∑ r : Fin m, y r * L (Pi.single r 1) t := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Pointwise evaluation of `NumericalAnalysis.naturalCubicSpline` at `t : ℝ` as a continuous
linear functional on `Fin (n + 2) → ℝ`. -/
noncomputable def naturalCubicSplineEvalCLM (a b : ℝ) (n : ℕ) (t : ℝ) :
    (Fin (n + 2) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ naturalCubicSpline a b n y t
      map_add' := fun _ _ ↦ by simp only [map_add, Pi.add_apply]
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }

/-- Evaluation of `NumericalAnalysis.naturalCubicSplineEvalCLM`. -/
@[simp, grind =]
theorem naturalCubicSplineEvalCLM_apply (a b : ℝ) (n : ℕ) (t : ℝ) (y : Fin (n + 2) → ℝ) :
    naturalCubicSplineEvalCLM a b n t y = naturalCubicSpline a b n y t := by rfl

/-- Pointwise evaluation of `NumericalAnalysis.naturalCubicSplineDeriv` at `t : ℝ` as a
continuous linear functional on `Fin (n + 2) → ℝ`. -/
noncomputable def naturalCubicSplineDerivEvalCLM (a b : ℝ) (n : ℕ) (t : ℝ) :
    (Fin (n + 2) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ naturalCubicSplineDeriv a b n y t
      map_add' := fun _ _ ↦ by simp only [map_add, Pi.add_apply]
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }

/-- Evaluation of `NumericalAnalysis.naturalCubicSplineDerivEvalCLM`. -/
@[simp, grind =]
theorem naturalCubicSplineDerivEvalCLM_apply (a b : ℝ) (n : ℕ) (t : ℝ) (y : Fin (n + 2) → ℝ) :
    naturalCubicSplineDerivEvalCLM a b n t y = naturalCubicSplineDeriv a b n y t := by rfl

/-- Pointwise evaluation of `NumericalAnalysis.naturalCubicSplineSecondDeriv` at `t : ℝ` as a
continuous linear functional on `Fin (n + 2) → ℝ`. -/
noncomputable def naturalCubicSplineSecondDerivEvalCLM (a b : ℝ) (n : ℕ) (t : ℝ) :
    (Fin (n + 2) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ naturalCubicSplineSecondDeriv a b n y t
      map_add' := fun _ _ ↦ by simp only [map_add, Pi.add_apply]
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }

/-- Evaluation of `NumericalAnalysis.naturalCubicSplineSecondDerivEvalCLM`. -/
@[simp, grind =]
theorem naturalCubicSplineSecondDerivEvalCLM_apply (a b : ℝ) (n : ℕ) (t : ℝ)
    (y : Fin (n + 2) → ℝ) :
    naturalCubicSplineSecondDerivEvalCLM a b n t y =
      naturalCubicSplineSecondDeriv a b n y t := by rfl

/-- Restriction of `NumericalAnalysis.naturalCubicSpline` to `[a, b]` as a continuous linear
operator `(Fin (n + 2) → ℝ) →L[ℝ] C(Set.Icc a b, ℝ)`. -/
noncomputable def naturalCubicSplineCLM (a b : ℝ) (n : ℕ) (hab : a < b) :
    (Fin (n + 2) → ℝ) →L[ℝ] C(Set.Icc a b, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ ⟨fun t ↦ naturalCubicSpline a b n y t.val,
        (continuous_naturalCubicSpline hab n y).comp continuous_subtypeVal⟩
      map_add' := fun _ _ ↦ by
        ext; simp only [FunLike.coe_add, Pi.add_apply, ContinuousMap.coe_mk, map_add]
      map_smul' := fun _ _ ↦ by
        ext; simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousMap.coe_mk, map_smul,
          RingHom.id_apply] }

/-- Pointwise evaluation of `NumericalAnalysis.naturalCubicSplineCLM` on `Set.Icc a b`. -/
@[simp, grind =]
theorem naturalCubicSplineCLM_apply (a b : ℝ) (n : ℕ) (hab : a < b)
    (y : Fin (n + 2) → ℝ) (t : Set.Icc a b) :
    naturalCubicSplineCLM a b n hab y t = naturalCubicSpline a b n y t.val := by rfl

/-- Restriction of `NumericalAnalysis.naturalCubicSplineDeriv` to `[a, b]` as a continuous
linear operator `(Fin (n + 2) → ℝ) →L[ℝ] C(Set.Icc a b, ℝ)`. -/
noncomputable def naturalCubicSplineDerivCLM (a b : ℝ) (n : ℕ) (hab : a < b) :
    (Fin (n + 2) → ℝ) →L[ℝ] C(Set.Icc a b, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ ⟨fun t ↦ naturalCubicSplineDeriv a b n y t.val,
        (continuous_naturalCubicSplineDeriv hab n y).comp continuous_subtypeVal⟩
      map_add' := fun _ _ ↦ by
        ext; simp only [FunLike.coe_add, Pi.add_apply, ContinuousMap.coe_mk, map_add]
      map_smul' := fun _ _ ↦ by
        ext; simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousMap.coe_mk, map_smul,
          RingHom.id_apply] }

/-- Pointwise evaluation of `NumericalAnalysis.naturalCubicSplineDerivCLM` on `Set.Icc a b`. -/
@[simp, grind =]
theorem naturalCubicSplineDerivCLM_apply (a b : ℝ) (n : ℕ) (hab : a < b)
    (y : Fin (n + 2) → ℝ) (t : Set.Icc a b) :
    naturalCubicSplineDerivCLM a b n hab y t = naturalCubicSplineDeriv a b n y t.val := by rfl

/-- Restriction of `NumericalAnalysis.naturalCubicSplineSecondDeriv` to `[a, b]` as a continuous
linear operator `(Fin (n + 2) → ℝ) →L[ℝ] C(Set.Icc a b, ℝ)`. -/
noncomputable def naturalCubicSplineSecondDerivCLM (a b : ℝ) (n : ℕ) (hab : a < b) :
    (Fin (n + 2) → ℝ) →L[ℝ] C(Set.Icc a b, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ ⟨fun t ↦ naturalCubicSplineSecondDeriv a b n y t.val,
        (continuous_naturalCubicSplineSecondDeriv hab n y).comp continuous_subtypeVal⟩
      map_add' := fun _ _ ↦ by
        ext; simp only [FunLike.coe_add, Pi.add_apply, ContinuousMap.coe_mk, map_add]
      map_smul' := fun _ _ ↦ by
        ext; simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousMap.coe_mk, map_smul,
          RingHom.id_apply] }

/-- Pointwise evaluation of `NumericalAnalysis.naturalCubicSplineSecondDerivCLM` on
`Set.Icc a b`. -/
@[simp, grind =]
theorem naturalCubicSplineSecondDerivCLM_apply (a b : ℝ) (n : ℕ) (hab : a < b)
    (y : Fin (n + 2) → ℝ) (t : Set.Icc a b) :
    naturalCubicSplineSecondDerivCLM a b n hab y t =
      naturalCubicSplineSecondDeriv a b n y t.val := by rfl

private lemma exists_bound_Icc_of_clm {a b : ℝ} {n : ℕ}
    (L : (Fin (n + 2) → ℝ) →L[ℝ] C(Set.Icc a b, ℝ)) :
    ∃ C ≥ 0, ∀ (y : Fin (n + 2) → ℝ) (t : ℝ) (ht : t ∈ Set.Icc a b), |L y ⟨t, ht⟩| ≤ C * ‖y‖ :=
  ⟨‖L‖, norm_nonneg L, fun y t ht ↦
    (ContinuousMap.norm_coe_le_norm (L y) ⟨t, ht⟩).trans (L.le_opNorm y)⟩

/-- Uniform operator bound for `NumericalAnalysis.naturalCubicSpline` on `[a, b]` when `a < b`. -/
theorem exists_bound_naturalCubicSpline_Icc {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ C ≥ 0, ∀ (y : Fin (n + 2) → ℝ) (t : ℝ), t ∈ Set.Icc a b →
      |naturalCubicSpline a b n y t| ≤ C * ‖y‖ :=
  exists_bound_Icc_of_clm (naturalCubicSplineCLM a b n hab)

/-- Uniform operator bound for `NumericalAnalysis.naturalCubicSplineDeriv` on `[a, b]` when
`a < b`. -/
theorem exists_bound_naturalCubicSplineDeriv_Icc {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ C ≥ 0, ∀ (y : Fin (n + 2) → ℝ) (t : ℝ), t ∈ Set.Icc a b →
      |naturalCubicSplineDeriv a b n y t| ≤ C * ‖y‖ :=
  exists_bound_Icc_of_clm (naturalCubicSplineDerivCLM a b n hab)

/-- Uniform operator bound for `NumericalAnalysis.naturalCubicSplineSecondDeriv` on `[a, b]`
when `a < b`. -/
theorem exists_bound_naturalCubicSplineSecondDeriv_Icc {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ C ≥ 0, ∀ (y : Fin (n + 2) → ℝ) (t : ℝ), t ∈ Set.Icc a b →
      |naturalCubicSplineSecondDeriv a b n y t| ≤ C * ‖y‖ :=
  exists_bound_Icc_of_clm (naturalCubicSplineSecondDerivCLM a b n hab)

end ContinuousLinearOperators

/-! ### 2. Bochner Expectation Commutation and $L^2$ Supremum Bounds -/

section BochnerCommutation

private lemma integrable_linearMap_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (ℝ → ℝ)) {Y : Ω → Fin m → ℝ}
    (hY : ∀ r, Integrable (fun ω ↦ Y ω r) P) (θ : ℝ) :
    Integrable (fun ω ↦ L (Y ω) θ) P := by
  have hfun : (fun ω ↦ L (Y ω) θ) = fun ω ↦ ∑ r : Fin m, Y ω r * L (Pi.single r 1) θ :=
    funext fun ω ↦ linearMap_pi_eq_sum L (Y ω) θ
  rw [hfun]; exact integrable_finsetSum Finset.univ fun r _ ↦ (hY r).mul_const _

private lemma integral_linearMap_pi_comm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (ℝ → ℝ)) {Y : Ω → Fin m → ℝ}
    (hY : ∀ r, Integrable (fun ω ↦ Y ω r) P) (θ : ℝ) :
    ∫ ω, L (Y ω) θ ∂P = L (fun r ↦ ∫ ω, Y ω r ∂P) θ := by
  have hfun : (fun ω ↦ L (Y ω) θ) = fun ω ↦ ∑ r : Fin m, Y ω r * L (Pi.single r 1) θ :=
    funext fun ω ↦ linearMap_pi_eq_sum L (Y ω) θ
  rw [hfun, integral_finsetSum Finset.univ fun r _ ↦ (hY r).mul_const _,
    linearMap_pi_eq_sum L (fun r ↦ ∫ ω, Y ω r ∂P) θ]
  exact Finset.sum_congr rfl fun r _ ↦ integral_mul_const _ _

/-- Coordinatewise `P`-integrability implies `P`-integrability of
`ω ↦ naturalCubicSpline a b n (Y ω) θ`. -/
theorem integrable_naturalCubicSpline {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (a b : ℝ) (n : ℕ) {Y : Ω → Fin (n + 2) → ℝ} (hY : ∀ r, Integrable (fun ω ↦ Y ω r) P)
    (θ : ℝ) : Integrable (fun ω ↦ naturalCubicSpline a b n (Y ω) θ) P :=
  integrable_linearMap_pi (naturalCubicSpline a b n) hY θ

/-- Bochner expectation commutes with `NumericalAnalysis.naturalCubicSpline`. -/
theorem naturalCubicSpline_integral_comm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (a b : ℝ) (n : ℕ) {Y : Ω → Fin (n + 2) → ℝ} (hY : ∀ r, Integrable (fun ω ↦ Y ω r) P)
    (θ : ℝ) :
    ∫ ω, naturalCubicSpline a b n (Y ω) θ ∂P =
      naturalCubicSpline a b n (fun r ↦ ∫ ω, Y ω r ∂P) θ :=
  integral_linearMap_pi_comm (naturalCubicSpline a b n) hY θ

/-- Coordinatewise `P`-integrability implies `P`-integrability of
`ω ↦ naturalCubicSplineDeriv a b n (Y ω) θ`. -/
theorem integrable_naturalCubicSplineDeriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (a b : ℝ) (n : ℕ) {Y : Ω → Fin (n + 2) → ℝ} (hY : ∀ r, Integrable (fun ω ↦ Y ω r) P)
    (θ : ℝ) : Integrable (fun ω ↦ naturalCubicSplineDeriv a b n (Y ω) θ) P :=
  integrable_linearMap_pi (naturalCubicSplineDeriv a b n) hY θ

/-- Bochner expectation commutes with `NumericalAnalysis.naturalCubicSplineDeriv`. -/
theorem naturalCubicSplineDeriv_integral_comm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (a b : ℝ) (n : ℕ) {Y : Ω → Fin (n + 2) → ℝ} (hY : ∀ r, Integrable (fun ω ↦ Y ω r) P)
    (θ : ℝ) :
    ∫ ω, naturalCubicSplineDeriv a b n (Y ω) θ ∂P =
      naturalCubicSplineDeriv a b n (fun r ↦ ∫ ω, Y ω r ∂P) θ :=
  integral_linearMap_pi_comm (naturalCubicSplineDeriv a b n) hY θ

/-- Coordinatewise `P`-integrability implies `P`-integrability of
`ω ↦ naturalCubicSplineSecondDeriv a b n (Y ω) θ`. -/
theorem integrable_naturalCubicSplineSecondDeriv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (a b : ℝ) (n : ℕ) {Y : Ω → Fin (n + 2) → ℝ}
    (hY : ∀ r, Integrable (fun ω ↦ Y ω r) P) (θ : ℝ) :
    Integrable (fun ω ↦ naturalCubicSplineSecondDeriv a b n (Y ω) θ) P :=
  integrable_linearMap_pi (naturalCubicSplineSecondDeriv a b n) hY θ

/-- Bochner expectation commutes with `NumericalAnalysis.naturalCubicSplineSecondDeriv`. -/
theorem naturalCubicSplineSecondDeriv_integral_comm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (a b : ℝ) (n : ℕ) {Y : Ω → Fin (n + 2) → ℝ}
    (hY : ∀ r, Integrable (fun ω ↦ Y ω r) P) (θ : ℝ) :
    ∫ ω, naturalCubicSplineSecondDeriv a b n (Y ω) θ ∂P =
      naturalCubicSplineSecondDeriv a b n (fun r ↦ ∫ ω, Y ω r ∂P) θ :=
  integral_linearMap_pi_comm (naturalCubicSplineSecondDeriv a b n) hY θ

private lemma sSup_abs_naturalCubicSplineDeriv_eq_norm {a b : ℝ} (hab : a < b) (n : ℕ)
    (y : Fin (n + 2) → ℝ) :
    sSup ((fun θ ↦ |naturalCubicSplineDeriv a b n y θ|) '' Set.Icc a b) =
      ‖naturalCubicSplineDerivCLM a b n hab y‖ := by
  have hne : ((fun θ ↦ |naturalCubicSplineDeriv a b n y θ|) '' Set.Icc a b).Nonempty :=
    ⟨|naturalCubicSplineDeriv a b n y a|, a, ⟨le_rfl, hab.le⟩, rfl⟩
  have hnn : 0 ≤ sSup ((fun θ ↦ |naturalCubicSplineDeriv a b n y θ|) '' Set.Icc a b) :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  refine le_antisymm ?_ ?_
  · refine csSup_le hne fun z ⟨θ, hθ, hz⟩ ↦ hz ▸ ?_
    exact ContinuousMap.norm_coe_le_norm (naturalCubicSplineDerivCLM a b n hab y) ⟨θ, hθ⟩
  · refine (ContinuousMap.norm_le (naturalCubicSplineDerivCLM a b n hab y) hnn).mpr
      fun ⟨θ, hθ⟩ ↦ ?_
    exact le_csSup (isCompact_Icc.image (continuous_naturalCubicSplineDeriv hab n y).abs).bddAbove
      ⟨θ, hθ, rfl⟩

private lemma pi_norm_sq_le_sum_sq {m : ℕ} (y : Fin m → ℝ) :
    ‖y‖ ^ 2 ≤ ∑ r : Fin m, (y r) ^ 2 := by
  have hle : ‖y‖ ≤ Real.sqrt (∑ r : Fin m, (y r) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun r ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ r))
  calc
    ‖y‖ ^ 2 ≤ (Real.sqrt (∑ r : Fin m, (y r) ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ∑ r : Fin m, (y r) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (y j))

private lemma sSup_abs_deriv_sq_le {a b : ℝ} (hab : a < b) (n : ℕ) (y : Fin (n + 2) → ℝ) :
    (sSup ((fun θ ↦ |naturalCubicSplineDeriv a b n y θ|) '' Set.Icc a b)) ^ 2 ≤
      ‖naturalCubicSplineDerivCLM a b n hab‖ ^ 2 * ∑ r : Fin (n + 2), (y r) ^ 2 := by
  rw [sSup_abs_naturalCubicSplineDeriv_eq_norm hab n y]
  have hnorm := (naturalCubicSplineDerivCLM a b n hab).le_opNorm y
  calc
    ‖naturalCubicSplineDerivCLM a b n hab y‖ ^ 2
        ≤ (‖naturalCubicSplineDerivCLM a b n hab‖ * ‖y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ‖naturalCubicSplineDerivCLM a b n hab‖ ^ 2 * ‖y‖ ^ 2 := by ring
    _ ≤ ‖naturalCubicSplineDerivCLM a b n hab‖ ^ 2 * ∑ r : Fin (n + 2), (y r) ^ 2 :=
      mul_le_mul_of_nonneg_left (pi_norm_sq_le_sum_sq y) (sq_nonneg _)

/-- When `a < b` and each coordinate of `Y` lies in `L²(Ω, P)`, the squared uniform derivative norm
`ω ↦ (sSup ((fun θ ↦ |naturalCubicSplineDeriv a b n (Y ω) θ|) '' Set.Icc a b)) ^ 2` is
`P`-integrable. -/
theorem integrable_sup_naturalCubicSplineDeriv_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b : ℝ} (hab : a < b) (n : ℕ) {Y : Ω → Fin (n + 2) → ℝ}
    (hY : ∀ r, MemLp (fun ω ↦ Y ω r) 2 P) :
    Integrable (fun ω ↦
      (sSup ((fun θ ↦ |naturalCubicSplineDeriv a b n (Y ω) θ|) '' Set.Icc a b)) ^ 2) P := by
  have hY_meas : AEStronglyMeasurable Y P := (MemLp.of_eval hY).aestronglyMeasurable
  have hF_cont : Continuous (fun y : Fin (n + 2) → ℝ ↦
      (sSup ((fun θ ↦ |naturalCubicSplineDeriv a b n y θ|) '' Set.Icc a b)) ^ 2) := by
    simp_rw [sSup_abs_naturalCubicSplineDeriv_eq_norm hab n]
    exact (continuous_norm.comp (naturalCubicSplineDerivCLM a b n hab).continuous).pow 2
  have hsq_int : ∀ r, Integrable (fun ω ↦ (Y ω r) ^ 2) P := fun r ↦
    (memLp_two_iff_integrable_sq (hY r).aestronglyMeasurable).mp (hY r)
  have hdom : Integrable (fun ω ↦ ‖naturalCubicSplineDerivCLM a b n hab‖ ^ 2 *
      ∑ r : Fin (n + 2), (Y ω r) ^ 2) P :=
    (integrable_finsetSum Finset.univ fun r _ ↦ hsq_int r).const_mul _
  refine hdom.mono' (hF_cont.comp_aestronglyMeasurable hY_meas) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sSup_abs_deriv_sq_le hab n (Y ω)

/-- Uniform $L^2(\Omega, P)$ supremum-derivative estimate for `a < b`: there exists `C ≥ 0`
(depending only on `a, b, n`) such that for every measure space `(Ω, P)` and every `Y` with
coordinates in `L²(Ω, P)`,
`∫ ω, (sSup ((fun θ ↦ |naturalCubicSplineDeriv a b n (Y ω) θ|) '' Set.Icc a b)) ^ 2 ∂P ≤
  C ^ 2 * ∑ r, ∫ ω, (Y ω r) ^ 2 ∂P`. -/
theorem integral_sup_naturalCubicSplineDeriv_sq_le {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → Fin (n + 2) → ℝ),
      (∀ r, MemLp (fun ω ↦ Y ω r) 2 P) →
      ∫ ω, (sSup ((fun θ ↦ |naturalCubicSplineDeriv a b n (Y ω) θ|) '' Set.Icc a b)) ^ 2 ∂P ≤
        C ^ 2 * ∑ r : Fin (n + 2), ∫ ω, (Y ω r) ^ 2 ∂P := by
  refine ⟨‖naturalCubicSplineDerivCLM a b n hab‖,
    norm_nonneg (naturalCubicSplineDerivCLM a b n hab), fun P Y hY ↦ ?_⟩
  have hsq_int : ∀ r, Integrable (fun ω ↦ (Y ω r) ^ 2) P := fun r ↦
    (memLp_two_iff_integrable_sq (hY r).aestronglyMeasurable).mp (hY r)
  have hdom : Integrable (fun ω ↦ ‖naturalCubicSplineDerivCLM a b n hab‖ ^ 2 *
      ∑ r : Fin (n + 2), (Y ω r) ^ 2) P :=
    (integrable_finsetSum Finset.univ fun r _ ↦ hsq_int r).const_mul _
  calc
    ∫ ω, (sSup ((fun θ ↦ |naturalCubicSplineDeriv a b n (Y ω) θ|) '' Set.Icc a b)) ^ 2 ∂P
        ≤ ∫ ω, ‖naturalCubicSplineDerivCLM a b n hab‖ ^ 2 *
            ∑ r : Fin (n + 2), (Y ω r) ^ 2 ∂P :=
          integral_mono (integrable_sup_naturalCubicSplineDeriv_sq hab n hY) hdom
            fun ω ↦ sSup_abs_deriv_sq_le hab n (Y ω)
    _ = ‖naturalCubicSplineDerivCLM a b n hab‖ ^ 2 *
          ∫ ω, ∑ r : Fin (n + 2), (Y ω r) ^ 2 ∂P := integral_const_mul _ _
    _ = ‖naturalCubicSplineDerivCLM a b n hab‖ ^ 2 *
          ∑ r : Fin (n + 2), ∫ ω, (Y ω r) ^ 2 ∂P := by
        rw [integral_finsetSum Finset.univ fun r _ ↦ hsq_int r]

end BochnerCommutation

/-! ### 3. Operator-Norm, Bochner Commutation, and Integrability Witnesses -/

section OperatorAndBochnerWitnesses

/-- Exact supremum norm of `NumericalAnalysis.naturalCubicSplineCLM` on constant nodal vectors:
`‖naturalCubicSplineCLM a b n hab (fun _ ↦ c)‖ = |c|`. -/
@[simp]
theorem norm_naturalCubicSplineCLM_const {a b : ℝ} (hab : a < b) (n : ℕ) (c : ℝ) :
    ‖naturalCubicSplineCLM a b n hab (fun _ ↦ c)‖ = |c| := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (abs_nonneg c)).mpr fun t ↦ ?_
    simp [naturalCubicSpline_const hab, Real.norm_eq_abs]
  · simpa [naturalCubicSpline_const hab, Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (naturalCubicSplineCLM a b n hab (fun _ ↦ c))
        ⟨a, le_rfl, hab.le⟩

/-- Operator-norm lower bound: `1 ≤ ‖naturalCubicSplineCLM a b n hab‖` whenever `a < b`. -/
theorem one_le_norm_naturalCubicSplineCLM {a b : ℝ} (hab : a < b) (n : ℕ) :
    1 ≤ ‖naturalCubicSplineCLM a b n hab‖ := by
  let y : Fin (n + 2) → ℝ := fun _ ↦ 1
  have hy : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [y]
  have h1 : (1 : ℝ) = ‖naturalCubicSplineCLM a b n hab y‖ := by
    simp [y]
  calc
    (1 : ℝ) = ‖naturalCubicSplineCLM a b n hab y‖ := h1
    _ ≤ ‖naturalCubicSplineCLM a b n hab‖ * ‖y‖ :=
      (naturalCubicSplineCLM a b n hab).le_opNorm y
    _ ≤ ‖naturalCubicSplineCLM a b n hab‖ * 1 :=
      mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ = ‖naturalCubicSplineCLM a b n hab‖ := mul_one _

/-- Sharpness and positivity witness for the derivative operator norm:
`(b - a)⁻¹ ≤ ‖naturalCubicSplineDerivCLM a b n hab‖` and
`0 < ‖naturalCubicSplineDerivCLM a b n hab‖` whenever `a < b`. -/
theorem inv_sub_le_norm_naturalCubicSplineDerivCLM {a b : ℝ} (hab : a < b) (n : ℕ) :
    (b - a)⁻¹ ≤ ‖naturalCubicSplineDerivCLM a b n hab‖ ∧
      0 < ‖naturalCubicSplineDerivCLM a b n hab‖ := by
  let y : Fin (n + 2) → ℝ := fun r ↦ -a + 1 * equidistantNode a b n r
  have hba : 0 < b - a := sub_pos.mpr hab
  have hy_norm : ‖y‖ ≤ b - a := by
    refine (pi_norm_le_iff_of_nonneg hba.le).mpr fun r ↦ ?_
    have hmem := equidistantNode_mem_Icc hab.le n r
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [y]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have heval : 1 ≤ ‖naturalCubicSplineDerivCLM a b n hab y‖ := by
    have hpt := ContinuousMap.norm_coe_le_norm (naturalCubicSplineDerivCLM a b n hab y)
      ⟨a, le_rfl, hab.le⟩
    rw [naturalCubicSplineDerivCLM_apply, Real.norm_eq_abs] at hpt
    dsimp only [y] at hpt
    rw [naturalCubicSplineDeriv_affine hab n (-a) 1 a, abs_one] at hpt
    exact hpt
  have hmul : 1 ≤ ‖naturalCubicSplineDerivCLM a b n hab‖ * (b - a) :=
    heval.trans <| ((naturalCubicSplineDerivCLM a b n hab).le_opNorm y).trans <|
      mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
  have hle : (b - a)⁻¹ ≤ ‖naturalCubicSplineDerivCLM a b n hab‖ := by
    rw [inv_eq_one_div, div_le_iff₀ hba]; exact hmul
  exact ⟨hle, (inv_pos.mpr hba).trans_le hle⟩

/-- Non-degenerate Bochner commutation witness on the two-atom measure space `(Bool, Measure.count)`
combining the `n = 1` bump `![0, 1, 0]` and affine vector `![0, 1, 2]` on `[0, 2]`: both sides of
`naturalCubicSpline_integral_comm` at `θ = 1 / 2` evaluate to `19 / 16`. -/
theorem naturalCubicSpline_integral_comm_witness_bool :
    let Y : Bool → Fin 3 → ℝ := fun ω ↦ if ω then ![0, 1, 2] else ![0, 1, 0]
    (∀ r, Integrable (fun ω ↦ Y ω r) (Measure.count : Measure Bool)) ∧
      ∫ ω, naturalCubicSpline 0 2 1 (Y ω) (1 / 2) ∂(Measure.count : Measure Bool) =
        naturalCubicSpline 0 2 1
          (fun r ↦ ∫ ω, Y ω r ∂(Measure.count : Measure Bool)) (1 / 2) ∧
      ∫ ω, naturalCubicSpline 0 2 1 (Y ω) (1 / 2) ∂(Measure.count : Measure Bool) = 19 / 16 := by
  intro Y
  have hY : ∀ r : Fin 3, Integrable (fun ω ↦ Y ω r) (Measure.count : Measure Bool) :=
    fun _ ↦ Integrable.of_finite
  refine ⟨hY, naturalCubicSpline_integral_comm 0 2 1 hY (1 / 2), ?_⟩
  rw [integral_fintype (integrable_naturalCubicSpline 0 2 1 hY (1 / 2))]
  suffices naturalCubicSpline 0 2 1 ![0, 1, 2] (1 / 2) +
      naturalCubicSpline 0 2 1 ![0, 1, 0] (1 / 2) = 19 / 16 by simpa [Y]
  rw [(naturalCubicSpline_witness_fin3_affine (1 / 2)).2,
    naturalCubicSpline_witness_fin3_bump_half.2.2.2]
  norm_num

/-- Negative witness for `NumericalAnalysis.integrable_naturalCubicSpline`: on `(ℕ, Measure.count)`,
constant nonzero nodal data `fun _ ↦ 1` on `[0, 1]` yields a constant nonzero spline value at
`θ = 1 / 2` that is not integrable over infinite counting measure on `ℕ`. -/
theorem not_integrable_naturalCubicSpline_const_count :
    ¬ Integrable (fun _ : ℕ ↦ naturalCubicSpline 0 1 0 (fun _ ↦ (1 : ℝ)) (1 / 2))
      (Measure.count : Measure ℕ) := by
  have hab : (0 : ℝ) < 1 := by norm_num
  simp only [naturalCubicSpline_const hab]
  rw [integrable_const_iff_isFiniteMeasure one_ne_zero]
  intro hfin
  have hlt : (Measure.count : Measure ℕ) Set.univ < ⊤ := measure_lt_top _ _
  simp [Measure.count_univ] at hlt

end OperatorAndBochnerWitnesses

end NumericalAnalysis
