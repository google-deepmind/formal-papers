module

public import PaperLib.MeasureTheory.Measure.FortetMourier
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.Completion

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Completion and Operator Exponential on Fortet–Mourier Measure Spaces

Develops the Banach space completion `MeasureTheory.FortetMourierCompletion X` of
`MeasureTheory.FortetMourierMeasure X`, continuous linear extensions of bounded operators and
bounded-Lipschitz functionals to the completion, Banach closed-graph total-variation boundedness for
Fortet–Mourier bounded linear operators (`MeasureTheory.FortetMourierMeasure.toRadonCLM`), and the
norm-continuous operator exponential group `MeasureTheory.FortetMourierMeasure.opExp` preserving the
measure space `MeasureTheory.FortetMourierMeasure X`, all proved under standard Lean axioms.

## Main declarations

- `MeasureTheory.FortetMourierCompletion`: uniform Banach completion of `FortetMourierMeasure X`.
- `MeasureTheory.FortetMourierMeasure.toCompletionₗᵢ`: isometric linear embedding (with
  `MeasureTheory.FortetMourierMeasure.toCompletionₗᵢ_def`).
- `MeasureTheory.FortetMourierMeasure.evalBLCompletionCLM`,
  `MeasureTheory.FortetMourierMeasure.extendCLM`: unique continuous linear extensions to completion.
- `MeasureTheory.FortetMourierMeasure.toRadonCLM`: total-variation boundedness of Fortet–Mourier
  continuous linear operators via Banach's Closed Graph Theorem.
- `MeasureTheory.FortetMourierMeasure.opExp`: operator exponential semigroup `exp (t B)` acting on
  `FortetMourierMeasure X`, with norm, total-variation, joint continuity, series convergence,
  semigroup, commutation, and differentiation API.

## References

* Sander C. Hille, Rainey Lyons, Adrian Muntean, *Invariance properties of the solution operator
  for measure-valued semilinear transport equations*, arXiv:2501.18026 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

universe u

namespace MeasureTheory

/-- Banach space completion of `FortetMourierMeasure X`. -/
abbrev FortetMourierCompletion (X : Type u)
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] : Type u :=
  UniformSpace.Completion (FortetMourierMeasure X)

namespace FortetMourierMeasure

section MetricBorel

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Canonical linear isometric embedding of `FortetMourierMeasure X` into its completion. -/
@[expose] def toCompletionₗᵢ : FortetMourierMeasure X →ₗᵢ[ℝ] FortetMourierCompletion X :=
  UniformSpace.Completion.toComplₗᵢ

theorem toCompletionₗᵢ_def :
    (toCompletionₗᵢ (X := X)) = UniformSpace.Completion.toComplₗᵢ := rfl

theorem toCompletionₗᵢ_apply (μ : FortetMourierMeasure X) :
    μ.toCompletionₗᵢ = (μ : FortetMourierCompletion X) := rfl

private theorem denseRange_toCompletion :
    DenseRange (toCompletionₗᵢ (X := X)).toContinuousLinearMap :=
  UniformSpace.Completion.denseRange_coe

private theorem isUniformInducing_toCompletion :
    IsUniformInducing (toCompletionₗᵢ (X := X)).toContinuousLinearMap :=
  UniformSpace.Completion.isUniformInducing_coe _

/-- Unique continuous linear extension of `evalBLCLM f` to `FortetMourierCompletion X`. -/
@[expose] def evalBLCompletionCLM (f : BoundedLipschitzMap X ℝ) :
    FortetMourierCompletion X →L[ℝ] ℝ :=
  (evalBLCLM f).extend (toCompletionₗᵢ.toContinuousLinearMap)

theorem evalBLCompletionCLM_def (f : BoundedLipschitzMap X ℝ) :
    evalBLCompletionCLM f = (evalBLCLM f).extend (toCompletionₗᵢ.toContinuousLinearMap) := rfl

@[simp, grind =]
theorem evalBLCompletionCLM_toCompletionₗᵢ (f : BoundedLipschitzMap X ℝ)
    (μ : FortetMourierMeasure X) :
    evalBLCompletionCLM f (toCompletionₗᵢ μ) = μ.integral f := by
  rw [evalBLCompletionCLM_def]
  exact ContinuousLinearMap.extend_eq (evalBLCLM f)
    denseRange_toCompletion isUniformInducing_toCompletion μ

theorem opNorm_evalBLCompletionCLM_le (f : BoundedLipschitzMap X ℝ) :
    ‖evalBLCompletionCLM f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
  refine UniformSpace.Completion.induction_on x
    (isClosed_le ((evalBLCompletionCLM f).continuous.abs) (continuous_const.mul continuous_norm))
    fun μ ↦ ?_
  change |evalBLCompletionCLM f (toCompletionₗᵢ μ)| ≤ ‖f‖ * ‖toCompletionₗᵢ μ‖
  rw [evalBLCompletionCLM_toCompletionₗᵢ, toCompletionₗᵢ.norm_map, mul_comm]
  exact abs_integral_boundedLipschitz_le μ f

/-- Unique continuous linear extension of an endomorphism `T` of `FortetMourierMeasure X` to
`FortetMourierCompletion X`. -/
@[expose] def extendCLM (T : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) :
    FortetMourierCompletion X →L[ℝ] FortetMourierCompletion X :=
  ((toCompletionₗᵢ.toContinuousLinearMap).comp T).extend toCompletionₗᵢ.toContinuousLinearMap

theorem extendCLM_def (T : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) :
    extendCLM T =
      ((toCompletionₗᵢ.toContinuousLinearMap).comp T).extend
        toCompletionₗᵢ.toContinuousLinearMap := rfl

@[simp, grind =]
theorem extendCLM_toCompletionₗᵢ (T : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    (μ : FortetMourierMeasure X) :
    extendCLM T (toCompletionₗᵢ μ) = toCompletionₗᵢ (T μ) := by
  rw [extendCLM_def]
  exact ContinuousLinearMap.extend_eq
    ((toCompletionₗᵢ.toContinuousLinearMap).comp T)
    denseRange_toCompletion isUniformInducing_toCompletion μ

theorem opNorm_extendCLM_le (T : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) :
    ‖extendCLM T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
  refine UniformSpace.Completion.induction_on x
    (isClosed_le ((extendCLM T).continuous.norm) (continuous_const.mul continuous_norm))
    fun μ ↦ ?_
  change ‖extendCLM T (toCompletionₗᵢ μ)‖ ≤ ‖T‖ * ‖toCompletionₗᵢ μ‖
  rw [extendCLM_toCompletionₗᵢ, toCompletionₗᵢ.norm_map, toCompletionₗᵢ.norm_map]
  exact T.le_opNorm μ

theorem extendCLM_comp (T₁ T₂ : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) :
    extendCLM (T₁.comp T₂) = (extendCLM T₁).comp (extendCLM T₂) := by
  refine ContinuousLinearMap.extend_unique _ denseRange_toCompletion isUniformInducing_toCompletion
    ((extendCLM T₁).comp (extendCLM T₂)) ?_
  ext μ
  change extendCLM T₁ (extendCLM T₂ (toCompletionₗᵢ μ)) = toCompletionₗᵢ (T₁ (T₂ μ))
  rw [extendCLM_toCompletionₗᵢ, extendCLM_toCompletionₗᵢ]

theorem extendCLM_smul (c : ℝ) (T : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) :
    extendCLM (c • T) = c • extendCLM T := by
  refine ContinuousLinearMap.extend_unique _ denseRange_toCompletion isUniformInducing_toCompletion
    (c • extendCLM T) ?_
  ext μ
  change c • extendCLM T (toCompletionₗᵢ μ) = toCompletionₗᵢ (c • T μ)
  rw [extendCLM_toCompletionₗᵢ, _root_.map_smul]

theorem extendCLM_neg (T : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) :
    extendCLM (-T) = -extendCLM T := by
  simpa using extendCLM_smul (-1 : ℝ) T

@[simp]
theorem extendCLM_id :
    extendCLM (ContinuousLinearMap.id ℝ (FortetMourierMeasure X)) =
      ContinuousLinearMap.id ℝ (FortetMourierCompletion X) := by
  refine ContinuousLinearMap.extend_unique _ denseRange_toCompletion isUniformInducing_toCompletion
    (ContinuousLinearMap.id ℝ _) ?_
  ext μ
  rfl

/-- By Banach's Closed Graph Theorem, every Fortet–Mourier continuous linear operator `B` on
`FortetMourierMeasure X` automatically induces a total-variation bounded linear operator on the
Banach space `RadonSignedMeasure X`. -/
@[expose] def toRadonCLM (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) :
    RadonSignedMeasure X →L[ℝ] RadonSignedMeasure X :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g := { toFun := fun μ ↦ (B (ofRadonSignedMeasure μ)).toRadonSignedMeasure
            map_add' := fun μ ν ↦ by simp [ofRadonSignedMeasure_add]
            map_smul' := fun c μ ↦ by simp [ofRadonSignedMeasure_smul] })
    fun u x y hux huy ↦ by
      have hu_fm : Tendsto (fun n ↦ ofRadonSignedMeasure (u n)) atTop
          (𝓝 (ofRadonSignedMeasure x)) :=
        ofRadonCLM.continuous.tendsto x |>.comp hux
      have hBu_fm : Tendsto (fun n ↦ B (ofRadonSignedMeasure (u n))) atTop
          (𝓝 (B (ofRadonSignedMeasure x))) :=
        B.continuous.tendsto _ |>.comp hu_fm
      have hy_fm :
          Tendsto (fun n ↦
            ofRadonSignedMeasure ((B (ofRadonSignedMeasure (u n))).toRadonSignedMeasure))
            atTop (𝓝 (ofRadonSignedMeasure y)) :=
        ofRadonCLM.continuous.tendsto y |>.comp huy
      simp_rw [ofRadonSignedMeasure_toRadonSignedMeasure] at hy_fm
      have heq_fm : ofRadonSignedMeasure y = B (ofRadonSignedMeasure x) :=
        tendsto_nhds_unique hy_fm hBu_fm
      have heq := congrArg toRadonSignedMeasure heq_fm
      simpa using heq

@[simp, grind =]
theorem toRadonCLM_apply (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    (μ : RadonSignedMeasure X) :
    toRadonCLM B μ = (B (ofRadonSignedMeasure μ)).toRadonSignedMeasure := rfl

private theorem toRadonCLM_pow_apply (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    (t : ℝ) (n : ℕ) (μ : FortetMourierMeasure X) :
    ofRadonSignedMeasure (((t • toRadonCLM B) ^ n) μ.toRadonSignedMeasure) = ((t • B) ^ n) μ := by
  induction n generalizing μ with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      toRadonCLM_apply, ofRadonSignedMeasure_smul, ofRadonSignedMeasure_toRadonSignedMeasure,
      ih μ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      _root_.smul_apply]

private theorem extendCLM_pow_apply (T : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    (n : ℕ) (μ : FortetMourierMeasure X) :
    ((extendCLM T) ^ n) (toCompletionₗᵢ μ) = toCompletionₗᵢ ((T ^ n) μ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      extendCLM_toCompletionₗᵢ, pow_succ', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]

private theorem opExp_bridge (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    (t : ℝ) (μ : FortetMourierMeasure X) :
    toCompletionₗᵢ (ofRadonSignedMeasure
        (NormedSpace.exp (t • toRadonCLM B) μ.toRadonSignedMeasure)) =
      NormedSpace.exp (t • extendCLM B) (toCompletionₗᵢ μ) := by
  have hsumR : Summable fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • (t • toRadonCLM B) ^ n :=
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • toRadonCLM B)).congr fun n ↦ rfl
  have hsumC : Summable fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • (t • extendCLM B) ^ n :=
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • extendCLM B)).congr fun n ↦ rfl
  have hexpR : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • (t • toRadonCLM B) ^ n)
      (NormedSpace.exp (t • toRadonCLM B)) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact hsumR.hasSum
  have hexpC : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • (t • extendCLM B) ^ n)
      (NormedSpace.exp (t • extendCLM B)) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact hsumC.hasSum
  let evR : (RadonSignedMeasure X →L[ℝ] RadonSignedMeasure X) →L[ℝ] RadonSignedMeasure X :=
    ContinuousLinearMap.apply ℝ (RadonSignedMeasure X) μ.toRadonSignedMeasure
  let evC : (FortetMourierCompletion X →L[ℝ] FortetMourierCompletion X) →L[ℝ]
      FortetMourierCompletion X :=
    ContinuousLinearMap.apply ℝ (FortetMourierCompletion X) (toCompletionₗᵢ μ)
  let L : RadonSignedMeasure X →L[ℝ] FortetMourierCompletion X :=
    (toCompletionₗᵢ.toContinuousLinearMap).comp ofRadonCLM
  have hL_sum : L (NormedSpace.exp (t • toRadonCLM B) μ.toRadonSignedMeasure) =
      ∑' n : ℕ, L ((((Nat.factorial n : ℝ)⁻¹) • (t • toRadonCLM B) ^ n)
        μ.toRadonSignedMeasure) :=
    ((hexpR.map evR evR.continuous).map L L.continuous).tsum_eq.symm
  have hC_sum : NormedSpace.exp (t • extendCLM B) (toCompletionₗᵢ μ) =
      ∑' n : ℕ, (((Nat.factorial n : ℝ)⁻¹) • (t • extendCLM B) ^ n) (toCompletionₗᵢ μ) :=
    (hexpC.map evC evC.continuous).tsum_eq.symm
  rw [show toCompletionₗᵢ (ofRadonSignedMeasure
      (NormedSpace.exp (t • toRadonCLM B) μ.toRadonSignedMeasure)) =
      L (NormedSpace.exp (t • toRadonCLM B) μ.toRadonSignedMeasure) from rfl, hL_sum, hC_sum]
  refine tsum_congr fun n ↦ ?_
  change toCompletionₗᵢ (ofRadonSignedMeasure
      (((Nat.factorial n : ℝ)⁻¹) • ((t • toRadonCLM B) ^ n) μ.toRadonSignedMeasure)) =
    ((Nat.factorial n : ℝ)⁻¹) • ((t • extendCLM B) ^ n) (toCompletionₗᵢ μ)
  rw [ofRadonSignedMeasure_smul, _root_.map_smul, toRadonCLM_pow_apply, ← extendCLM_smul,
    extendCLM_pow_apply]

/-- Operator exponential `exp (t B)` on `FortetMourierMeasure X`, preserving both the signed-measure
space `FortetMourierMeasure X` (via Banach's Closed Graph Theorem) and Fortet–Mourier norm
continuity (via extension to `FortetMourierCompletion X`). -/
@[expose] def opExp (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) (t : ℝ) :
    FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X :=
  LinearMap.mkContinuous
    { toFun := fun μ ↦
        ofRadonSignedMeasure (NormedSpace.exp (t • toRadonCLM B) μ.toRadonSignedMeasure)
      map_add' := fun μ ν ↦ by
        rw [toRadonSignedMeasure_add, _root_.map_add, ofRadonSignedMeasure_add]
      map_smul' := fun c μ ↦ by
        rw [toRadonSignedMeasure_smul, _root_.map_smul, ofRadonSignedMeasure_smul]; rfl }
    ‖NormedSpace.exp (t • extendCLM B)‖
    fun μ ↦ by
      change ‖ofRadonSignedMeasure
        (NormedSpace.exp (t • toRadonCLM B) μ.toRadonSignedMeasure)‖ ≤
          ‖NormedSpace.exp (t • extendCLM B)‖ * ‖μ‖
      rw [← toCompletionₗᵢ.norm_map, opExp_bridge B t μ, ← toCompletionₗᵢ.norm_map]
      exact ContinuousLinearMap.le_opNorm _ _

theorem opExp_apply (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) (t : ℝ)
    (μ : FortetMourierMeasure X) :
    opExp B t μ =
      ofRadonSignedMeasure (NormedSpace.exp (t • toRadonCLM B) μ.toRadonSignedMeasure) := rfl

@[simp, grind =]
theorem toCompletionₗᵢ_opExp (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    (t : ℝ) (μ : FortetMourierMeasure X) :
    toCompletionₗᵢ (opExp B t μ) = NormedSpace.exp (t • extendCLM B) (toCompletionₗᵢ μ) :=
  opExp_bridge B t μ

@[simp, grind =]
theorem toRadonSignedMeasure_opExp (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    (t : ℝ) (μ : FortetMourierMeasure X) :
    (opExp B t μ).toRadonSignedMeasure =
      NormedSpace.exp (t • toRadonCLM B) μ.toRadonSignedMeasure := by
  simp [opExp_apply]

theorem opNorm_opExp_le (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) (t : ℝ) :
    ‖opExp B t‖ ≤ Real.exp (|t| * ‖B‖) := by
  refine (LinearMap.mkContinuous_norm_le _
    (norm_nonneg (NormedSpace.exp (t • extendCLM B))) _).trans ?_
  calc ‖NormedSpace.exp (t • extendCLM B)‖
      ≤ Real.exp (‖extendCLM B‖ * ‖t‖) :=
        TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le (extendCLM B) t
    _ = Real.exp (|t| * ‖extendCLM B‖) := by rw [Real.norm_eq_abs, mul_comm]
    _ ≤ Real.exp (|t| * ‖B‖) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (opNorm_extendCLM_le B) (abs_nonneg t))

theorem tvNorm_opExp_le (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) (t : ℝ)
    (μ : FortetMourierMeasure X) :
    (opExp B t μ).tvNorm ≤ Real.exp (|t| * ‖toRadonCLM B‖) * μ.tvNorm := by
  rw [← norm_toRadonSignedMeasure, toRadonSignedMeasure_opExp]
  calc ‖NormedSpace.exp (t • toRadonCLM B) μ.toRadonSignedMeasure‖
      ≤ ‖NormedSpace.exp (t • toRadonCLM B)‖ * ‖μ.toRadonSignedMeasure‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.exp (‖toRadonCLM B‖ * ‖t‖) * μ.tvNorm :=
        mul_le_mul_of_nonneg_right
          (TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le (toRadonCLM B) t)
          μ.tvNorm_nonneg
    _ = Real.exp (|t| * ‖toRadonCLM B‖) * μ.tvNorm := by
      rw [Real.norm_eq_abs, mul_comm ‖toRadonCLM B‖ |t|, mul_comm _ μ.tvNorm]

@[simp]
theorem opExp_zero (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) :
    opExp B 0 = ContinuousLinearMap.id ℝ (FortetMourierMeasure X) := by
  ext1 μ
  simp [opExp_apply]

theorem opExp_add (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) (s t : ℝ) :
    opExp B (s + t) = (opExp B s).comp (opExp B t) := by
  ext1 μ
  simp only [opExp_apply, ContinuousLinearMap.comp_apply]
  congr 1
  rw [NormedSpace.exp_add_smul (toRadonCLM B) s t, toRadonSignedMeasure_ofRadonSignedMeasure]
  rfl

theorem opExp_neg_op (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) (t : ℝ) :
    opExp (-B) t = opExp B (-t) := by
  ext1 μ
  apply toCompletionₗᵢ.injective
  rw [toCompletionₗᵢ_opExp, toCompletionₗᵢ_opExp, extendCLM_neg, smul_neg, neg_smul]

theorem opExp_commute_op (B T : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    (hcomm : T.comp B = B.comp T) (t : ℝ) :
    T.comp (opExp B t) = (opExp B t).comp T := by
  ext1 μ
  apply toCompletionₗᵢ.injective
  simp only [ContinuousLinearMap.comp_apply]
  rw [← extendCLM_toCompletionₗᵢ, toCompletionₗᵢ_opExp, toCompletionₗᵢ_opExp,
    ← extendCLM_toCompletionₗᵢ]
  have hTB : Commute (extendCLM T) (t • extendCLM B) := by
    refine Commute.smul_right ?_ t
    change (extendCLM T).comp (extendCLM B) = (extendCLM B).comp (extendCLM T)
    rw [← extendCLM_comp, ← extendCLM_comp, hcomm]
  have hexp_comm := hTB.exp_right
  change extendCLM T (NormedSpace.exp (t • extendCLM B) (toCompletionₗᵢ μ)) =
    NormedSpace.exp (t • extendCLM B) (extendCLM T (toCompletionₗᵢ μ))
  exact DFunLike.congr_fun hexp_comm (toCompletionₗᵢ μ)

@[simp]
theorem opExp_smul_id (c t : ℝ) (μ : FortetMourierMeasure X) :
    opExp (c • ContinuousLinearMap.id ℝ (FortetMourierMeasure X)) t μ =
      Real.exp (t * c) • μ := by
  apply toCompletionₗᵢ.injective
  rw [toCompletionₗᵢ_opExp, _root_.map_smul, toCompletionₗᵢ_apply]
  have hid : extendCLM (c • ContinuousLinearMap.id ℝ (FortetMourierMeasure X)) =
      c • ContinuousLinearMap.id ℝ (FortetMourierCompletion X) := by
    rw [extendCLM_smul, extendCLM_id]
  rw [hid, smul_smul]
  have hone : (1 : FortetMourierCompletion X →L[ℝ] FortetMourierCompletion X) =
      ContinuousLinearMap.id ℝ (FortetMourierCompletion X) := rfl
  rw [← hone, NormedSpace.exp_real_smul_one]
  rfl

theorem hasDerivAt_opExp (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    (μ : FortetMourierMeasure X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ opExp B s μ) (B (opExp B t μ)) t := by
  have hC : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • extendCLM B))
      (extendCLM B * NormedSpace.exp (t • extendCLM B)) t :=
    hasDerivAt_exp_smul_const' (extendCLM B) t
  have hcomp : HasDerivAt (fun s : ℝ ↦ toCompletionₗᵢ (opExp B s μ))
      (toCompletionₗᵢ (B (opExp B t μ))) t := by
    have hclm := hC.clm_apply (hasDerivAt_const t (toCompletionₗᵢ μ))
    have heq_f : (fun s : ℝ ↦ toCompletionₗᵢ (opExp B s μ)) =
        fun s : ℝ ↦ NormedSpace.exp (s • extendCLM B) (toCompletionₗᵢ μ) :=
      funext fun s ↦ toCompletionₗᵢ_opExp B s μ
    have heq_d : toCompletionₗᵢ (B (opExp B t μ)) =
        extendCLM B (NormedSpace.exp (t • extendCLM B) (toCompletionₗᵢ μ)) := by
      rw [← extendCLM_toCompletionₗᵢ, toCompletionₗᵢ_opExp]
    rw [heq_f, heq_d]
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.map_zero, add_zero] using hclm
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hcomp ⊢
  intro c hc
  filter_upwards [hcomp hc] with s hs
  simpa only [← toCompletionₗᵢ.norm_map, _root_.map_sub, _root_.map_smul] using hs

theorem hasDerivAt_opExp_symm (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    (μ : FortetMourierMeasure X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ opExp B s μ) (opExp B t (B μ)) t := by
  have hcomm := opExp_commute_op B B rfl t
  have heq : B (opExp B t μ) = opExp B t (B μ) := DFunLike.congr_fun hcomm μ
  exact heq ▸ hasDerivAt_opExp B μ t

theorem continuous_opExp_apply (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    (μ : FortetMourierMeasure X) :
    Continuous fun t : ℝ ↦ opExp B t μ :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_opExp B μ t).continuousAt

theorem continuous_opExp_uncurry (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) :
    Continuous fun p : ℝ × FortetMourierMeasure X ↦ opExp B p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, μ⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont : ContinuousAt (fun s : ℝ ↦ opExp B s μ) t := (continuous_opExp_apply B μ).continuousAt
  obtain ⟨δt, hδt, ht_ball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let M : ℝ := Real.exp ((|t| + 1) * ‖B‖)
  have hM : 0 < M := Real.exp_pos _
  refine ⟨min (min δt 1) (ε / (2 * M)), by positivity, ?_⟩
  rintro ⟨s, ν⟩ hs
  rw [Prod.dist_eq, max_lt_iff] at hs
  have hs_t : dist s t < δt := hs.1.trans_le (min_le_of_left_le (min_le_left _ _))
  have hs_1 : |s - t| < 1 := by
    simpa [Real.dist_eq] using hs.1.trans_le (min_le_of_left_le (min_le_right _ _))
  have hν_μ : dist ν μ < ε / (2 * M) := hs.2.trans_le (min_le_right _ _)
  have hs_abs : |s| ≤ |t| + 1 := by
    have : |s| - |t| ≤ |s - t| := abs_sub_abs_le_abs_sub s t
    linarith
  have hnorm_s : ‖opExp B s‖ ≤ M :=
    (opNorm_opExp_le B s).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hs_abs (norm_nonneg B)))
  have htri : dist (opExp B s ν) (opExp B t μ) ≤
      ‖opExp B s (ν - μ)‖ + dist (opExp B s μ) (opExp B t μ) := by
    refine (dist_triangle _ (opExp B s μ) _).trans_eq ?_
    rw [dist_eq_norm, ← ContinuousLinearMap.map_sub]
  have hop : ‖opExp B s (ν - μ)‖ < M * (ε / (2 * M)) := by
    calc ‖opExp B s (ν - μ)‖
        ≤ ‖opExp B s‖ * ‖ν - μ‖ := (opExp B s).le_opNorm _
      _ ≤ M * ‖ν - μ‖ := mul_le_mul_of_nonneg_right hnorm_s (norm_nonneg _)
      _ < M * (ε / (2 * M)) := by
          refine mul_lt_mul_of_pos_left ?_ hM
          simpa [dist_eq_norm] using hν_μ
  have hfin : M * (ε / (2 * M)) + ε / 2 = ε := by
    field_simp [hM.ne']
    ring
  linarith [ht_ball hs_t]

theorem tendsto_partialSum_opExp (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    (t : ℝ) (μ : FortetMourierMeasure X) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • ((t • B) ^ k) μ)
      atTop (𝓝 (opExp B t μ)) := by
  have hexp : HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (t • extendCLM B) ^ k)
      (NormedSpace.exp (t • extendCLM B)) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hsum : Summable fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (t • extendCLM B) ^ k :=
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • extendCLM B)).congr fun k ↦ rfl
    exact hsum.hasSum
  let ev : (FortetMourierCompletion X →L[ℝ] FortetMourierCompletion X) →L[ℝ]
      FortetMourierCompletion X :=
    ContinuousLinearMap.apply ℝ (FortetMourierCompletion X) (toCompletionₗᵢ μ)
  have htend : Tendsto
      (fun n : ℕ ↦
        (toCompletionₗᵢ (X := X)).toContinuousLinearMap
          (∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • ((t • B) ^ k) μ))
      atTop (𝓝 ((toCompletionₗᵢ (X := X)).toContinuousLinearMap (opExp B t μ))) := by
    have hlim := (hexp.map ev ev.continuous).tendsto_sum_nat
    change Tendsto _ atTop (𝓝 (toCompletionₗᵢ (opExp B t μ)))
    rw [toCompletionₗᵢ_opExp]
    refine hlim.congr fun n ↦ ?_
    simp only [_root_.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((Nat.factorial k : ℝ)⁻¹) • ((t • extendCLM B) ^ k) (toCompletionₗᵢ μ) =
      toCompletionₗᵢ (((Nat.factorial k : ℝ)⁻¹) • ((t • B) ^ k) μ)
    rw [← extendCLM_smul, extendCLM_pow_apply, ← _root_.map_smul]
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h := hN n hn
  rwa [dist_eq_norm, ← ContinuousLinearMap.map_sub, LinearIsometry.coe_toContinuousLinearMap,
    toCompletionₗᵢ.norm_map, ← dist_eq_norm] at h

end MetricBorel

end FortetMourierMeasure

end MeasureTheory
