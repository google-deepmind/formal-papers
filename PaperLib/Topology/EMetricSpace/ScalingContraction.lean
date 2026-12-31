module

public import PaperLib.Topology.EMetricSpace.WeightedFunctionSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Topology.EMetricSpace.DiazMargolis

/-!
# Cădariu–Radu Scaling Contractions and Generalized Hyers–Ulam Stability

This module develops `(scalingMap σ μ g) x = μ⁻¹ • g (σ x)` on `WeightedFunctionSpace w X`, its
Lipschitz/contraction properties under `w (σ x) ≤ L * ‖μ‖ * w x`, the Cădariu–Radu scaling
fixed-point theorem (`L < 1`, including `L = 0` via component restriction) with real-gauge and
additive Hyers–Ulam–Rassias stability consequences, and Diaz–Margolis branch witnesses on `ℝ`.

## Main declarations

- `WeightedFunctionSpace.scalingMap`, `WeightedFunctionSpace.iterate_scalingMap_apply`,
  `WeightedFunctionSpace.isFixedPt_scalingMap_iff`: scaling operator, iterates, and fixed points.
- `WeightedFunctionSpace.lipschitzWith_scalingMap`,
  `WeightedFunctionSpace.contractingWith_scalingMap`,
  `WeightedFunctionSpace.contractingWith_restrict_scalingMap`,
  `WeightedFunctionSpace.not_lipschitzWith_zero_scalingMap_const_zero`: contractions and sharpness.
- `WeightedFunctionSpace.scalingFixedPoint`,
  `WeightedFunctionSpace.exists_scaling_fixedPoint_of_norm_sub_le`,
  `WeightedFunctionSpace.exists_scaling_fixedPoint_of_norm_sub_le_real`: Cădariu–Radu theorems.
- `WeightedFunctionSpace.additiveStabilityHom`,
  `WeightedFunctionSpace.exists_addMonoidHom_of_norm_add_sub_le`,
  `WeightedFunctionSpace.existsUnique_addMonoidHom_of_norm_add_sub_le`,
  `WeightedFunctionSpace.exists_addMonoidHom_hyers`,
  `WeightedFunctionSpace.exists_addMonoidHom_rassias`: additive Hyers–Ulam–Rassias stability and
  classical Hyers and Rassias specializations.
- `WeightedFunctionSpace.delayedScalingMap`,
  `WeightedFunctionSpace.tendsto_iterate_delayedScalingMap_sq`,
  `WeightedFunctionSpace.scalingFixedPoint_sq_add_id`: Diaz–Margolis branch witnesses on `ℝ`.
-/

@[expose] public section

open Filter Function Set
open scoped NNReal ENNReal Topology

namespace WeightedFunctionSpace

section ScalingMap

/-- The Cădariu–Radu scaling operator `(scalingMap σ μ g) x = μ⁻¹ • g (σ x)`. -/
def scalingMap {V : Type*} {w : V → ℝ≥0} {F X : Type*} [Inv F] [SMul F X]
    (σ : V → V) (μ : F) (g : WeightedFunctionSpace w X) : WeightedFunctionSpace w X :=
  ofFun (fun x ↦ μ⁻¹ • g (σ x))

/-- Definitional unfolding of `WeightedFunctionSpace.scalingMap`. -/
theorem scalingMap_def {V : Type*} {w : V → ℝ≥0} {F X : Type*} [Inv F] [SMul F X]
    (σ : V → V) (μ : F) (g : WeightedFunctionSpace w X) :
    scalingMap (w := w) σ μ g = ofFun (fun x ↦ μ⁻¹ • g (σ x)) := rfl

/-- Pointwise evaluation of `WeightedFunctionSpace.scalingMap`. -/
@[simp, grind =] theorem scalingMap_apply {V : Type*} {w : V → ℝ≥0} {F X : Type*} [Inv F] [SMul F X]
    (σ : V → V) (μ : F) (g : WeightedFunctionSpace w X) (x : V) :
    scalingMap (w := w) σ μ g x = μ⁻¹ • g (σ x) := rfl

/-- Iterate evaluation formula `((scalingMap σ μ)^[n] g) x = (μ⁻¹) ^ n • g (σ^[n] x)`. -/
theorem iterate_scalingMap_apply {V : Type*} {w : V → ℝ≥0} {F X : Type*}
    [Monoid F] [Inv F] [MulAction F X] (σ : V → V) (μ : F) (n : ℕ)
    (g : WeightedFunctionSpace w X) (x : V) :
    ((scalingMap (w := w) σ μ)^[n] g) x = (μ⁻¹) ^ n • g (σ^[n] x) := by
  induction n generalizing x with
  | zero => rw [iterate_zero, id_eq, pow_zero, one_smul, iterate_zero, id_eq]
  | succ n ih =>
    rw [iterate_succ_apply', scalingMap_apply, ih (σ x), ← mul_smul, ← pow_succ',
      iterate_succ_apply]

/-- Fixed points of `scalingMap σ μ` (`μ ≠ 0`) are the maps with `g (σ x) = μ • g x`. -/
theorem isFixedPt_scalingMap_iff {V : Type*} {w : V → ℝ≥0} {F X : Type*}
    [GroupWithZero F] [MulAction F X] {σ : V → V} {μ : F} (hμ : μ ≠ 0)
    {g : WeightedFunctionSpace w X} :
    IsFixedPt (scalingMap (w := w) σ μ) g ↔ ∀ x : V, g (σ x) = μ • g x := by
  refine ⟨fun hg x ↦ ?_, fun hg ↦ DFunLike.ext _ _ fun x ↦ ?_⟩
  · have hx := DFunLike.congr_fun hg x; simp only [scalingMap_apply] at hx
    rw [← hx, smul_inv_smul₀ hμ]
  · simp only [scalingMap_apply, hg x, inv_smul_smul₀ hμ]

end ScalingMap

section SeminormedAddCommGroup
variable {V F X : Type*} {w : V → ℝ≥0} [NormedField F] [SeminormedAddCommGroup X] [NormedSpace F X]

/-- Finite-distance contraction bound `edist (scalingMap σ μ g) (scalingMap σ μ h) ≤ L * edist g h`.
-/
theorem edist_scalingMap_le_of_ne_top {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0}
    (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ))
    {g h : WeightedFunctionSpace w X} (hgh : edist g h ≠ ⊤) :
    edist (scalingMap (w := w) σ μ g) (scalingMap (w := w) σ μ h) ≤ (L : ℝ≥0∞) * edist g h := by
  let C : ℝ≥0 := (edist g h).toNNReal
  have hC := edist_le_coe_iff_norm.mp (ENNReal.coe_toNNReal hgh).ge
  have hle : edist (scalingMap (w := w) σ μ g) (scalingMap (w := w) σ μ h) ≤
      ((L * C : ℝ≥0) : ℝ≥0∞) := edist_le_coe_iff_norm.mpr fun x ↦ calc
    ‖scalingMap (w := w) σ μ g x - scalingMap (w := w) σ μ h x‖
        = ‖μ‖⁻¹ * ‖g (σ x) - h (σ x)‖ := by
          rw [scalingMap_apply, scalingMap_apply, ← smul_sub, norm_smul, norm_inv]
    _ ≤ ‖μ‖⁻¹ * ((C : ℝ) * ((L : ℝ) * ‖μ‖ * (w x : ℝ))) := by
          gcongr; exact (hC (σ x)).trans (mul_le_mul_of_nonneg_left (hw x) (NNReal.coe_nonneg C))
    _ = ((L * C : ℝ≥0) : ℝ) * (w x : ℝ) := by
          rw [show ‖μ‖⁻¹ * ((C : ℝ) * ((L : ℝ) * ‖μ‖ * (w x : ℝ))) =
            (‖μ‖⁻¹ * ‖μ‖) * ((L : ℝ) * (C : ℝ) * (w x : ℝ)) by ring,
            inv_mul_cancel₀ (norm_pos_iff.mpr hμ).ne', one_mul, NNReal.coe_mul]
  rwa [ENNReal.coe_mul, ENNReal.coe_toNNReal hgh] at hle

/-- Global `LipschitzWith L` property of `scalingMap` when `0 < L` and `μ ≠ 0`. -/
theorem lipschitzWith_scalingMap {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0} (hL₀ : 0 < L)
    (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ)) :
    LipschitzWith L (scalingMap (w := w) (X := X) σ μ) := fun g h ↦ by
  by_cases hgh : edist g h = ⊤
  · rw [hgh, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hL₀.ne')]; exact le_top
  · exact edist_scalingMap_le_of_ne_top hμ hw hgh

end SeminormedAddCommGroup

section ZeroConstantWitness

/-- Sharpness of `0 < L` for global Lipschitzness: `σ = 0`, `μ = 1` satisfies
`absWeight (σ x) ≤ 0 * ‖1‖ * absWeight x`, yet `scalingMap (fun _ ↦ 0) 1` is not `0`-Lipschitz. -/
theorem not_lipschitzWith_zero_scalingMap_const_zero :
    ¬ LipschitzWith 0 (scalingMap (w := absWeight) (X := ℝ) (fun _ : ℝ ↦ (0 : ℝ)) (1 : ℝ)) := by
  intro hLip
  have hle := hLip (ofFun (w := absWeight) (fun _ : ℝ ↦ (1 : ℝ))) 0
  rw [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at hle
  have hval := DFunLike.congr_fun (eq_of_edist_eq_zero hle) 0
  simp only [scalingMap_apply, coe_ofFun, zero_apply, inv_one, one_smul] at hval
  exact one_ne_zero hval

end ZeroConstantWitness

section NormedAddCommGroup
variable {V F X : Type*} {w : V → ℝ≥0} [NormedField F] [NormedAddCommGroup X] [NormedSpace F X]

/-- Global `ContractingWith L` property of `scalingMap` when `0 < L < 1` and `μ ≠ 0`. -/
theorem contractingWith_scalingMap {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0} (hL₀ : 0 < L)
    (hL₁ : L < 1) (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ)) :
    ContractingWith L (scalingMap (w := w) (X := X) σ μ) :=
  ⟨hL₁, lipschitzWith_scalingMap hμ hL₀ hw⟩

/-- Global `ContractingWith L` property of `scalingMap` for all `L < 1` when `∀ x, w (σ x) ≠ 0`. -/
theorem contractingWith_scalingMap_of_ne_zero {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0}
    (hL₁ : L < 1) (hw_pos : ∀ x : V, w (σ x) ≠ 0)
    (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ)) :
    ContractingWith L (scalingMap (w := w) (X := X) σ μ) := by
  by_cases hL₀ : 0 < L
  · exact contractingWith_scalingMap hμ hL₀ hL₁ hw
  · refine ⟨hL₁, fun g h ↦ ?_⟩
    have hg_eq : g = h := by
      ext x; have hx := hw x
      rw [nonpos_iff_eq_zero.mp (not_lt.mp hL₀), NNReal.coe_zero, zero_mul, zero_mul] at hx
      linarith [NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hw_pos x))]
    simp [hg_eq]

/-- Forward invariance of `{g | edist f₀ g < ⊤}` under `scalingMap σ μ` for all `L : ℝ≥0`. -/
theorem mapsTo_edist_lt_top_scalingMap {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0}
    (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ))
    {f₀ : WeightedFunctionSpace w X} (hf₀ : edist f₀ (scalingMap (w := w) σ μ f₀) ≠ ⊤) :
    MapsTo (scalingMap (w := w) σ μ) {g : WeightedFunctionSpace w X | edist f₀ g < ⊤}
      {g : WeightedFunctionSpace w X | edist f₀ g < ⊤} := fun g hg ↦
  (edist_triangle f₀ (scalingMap (w := w) σ μ f₀) (scalingMap (w := w) σ μ g)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hf₀.lt_top, (edist_scalingMap_le_of_ne_top hμ hw hg.ne).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hg)⟩)

/-- Restricting `scalingMap σ μ` to `{g | edist f₀ g < ⊤}` yields an `L`-contraction (`L < 1`). -/
theorem contractingWith_restrict_scalingMap {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0} (hL : L < 1)
    (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ))
    {f₀ : WeightedFunctionSpace w X} (hf₀ : edist f₀ (scalingMap (w := w) σ μ f₀) ≠ ⊤) :
    ContractingWith L ((mapsTo_edist_lt_top_scalingMap hμ hw hf₀).restrict (scalingMap (w := w) σ μ)
      {g : WeightedFunctionSpace w X | edist f₀ g < ⊤}
      {g : WeightedFunctionSpace w X | edist f₀ g < ⊤}) := by
  refine ⟨hL, fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ edist_scalingMap_le_of_ne_top hμ hw ?_⟩
  refine ne_of_lt ((edist_triangle g₁ f₀ g₂).trans_lt ?_)
  rw [edist_comm g₁ f₀]; exact ENNReal.add_lt_top.mpr ⟨hg₁, hg₂⟩

private lemma edist_ofFun_scalingMap_le {σ : V → V} {μ : F} {f : V → X} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : V, ‖μ⁻¹ • f (σ x) - f x‖ ≤ C * (w x : ℝ)) :
    edist (ofFun (w := w) f) (scalingMap (w := w) σ μ (ofFun f)) ≤ (Real.toNNReal C : ℝ≥0∞) := by
  rw [edist_comm, edist_le_coe_iff_norm]; intro x
  rw [scalingMap_apply, coe_ofFun, Real.coe_toNNReal C hC]; exact hf x

private lemma edist_ofFun_scalingMap_ne_top {σ : V → V} {μ : F} {f : V → X} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : V, ‖μ⁻¹ • f (σ x) - f x‖ ≤ C * (w x : ℝ)) :
    edist (ofFun (w := w) f) (scalingMap (w := w) σ μ (ofFun f)) ≠ ⊤ :=
  ((edist_ofFun_scalingMap_le hC hf).trans_lt ENNReal.coe_lt_top).ne

section CompleteSpace
variable [CompleteSpace X]

/-- Unique `μ`-homogeneous limit `T : V → X` at finite `w`-weighted distance from `f`. -/
noncomputable def scalingFixedPoint {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0} (hL : L < 1)
    (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ)) {f : V → X} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x : V, ‖μ⁻¹ • f (σ x) - f x‖ ≤ C * (w x : ℝ)) : V → X :=
  ⇑(ContractingWith.efixedPoint' (scalingMap (w := w) σ μ)
    (isComplete_edist_lt_top (ofFun (w := w) f))
    (mapsTo_edist_lt_top_scalingMap hμ hw (by exact edist_ofFun_scalingMap_ne_top hC hf))
    (contractingWith_restrict_scalingMap hμ hL hw (by exact edist_ofFun_scalingMap_ne_top hC hf))
    (ofFun (w := w) f) (by simp) (by exact edist_ofFun_scalingMap_ne_top hC hf))

/-- Definitional unfolding of `WeightedFunctionSpace.scalingFixedPoint`. -/
theorem scalingFixedPoint_def {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0} (hL : L < 1)
    (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ)) {f : V → X} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x : V, ‖μ⁻¹ • f (σ x) - f x‖ ≤ C * (w x : ℝ)) :
    scalingFixedPoint hμ hL hw hC hf = ⇑(ContractingWith.efixedPoint' (scalingMap (w := w) σ μ)
      (isComplete_edist_lt_top (ofFun (w := w) f))
      (mapsTo_edist_lt_top_scalingMap hμ hw (by exact edist_ofFun_scalingMap_ne_top hC hf))
      (contractingWith_restrict_scalingMap hμ hL hw (by exact edist_ofFun_scalingMap_ne_top hC hf))
      (ofFun (w := w) f) (by simp) (by exact edist_ofFun_scalingMap_ne_top hC hf)) := rfl

private lemma ofFun_scalingFixedPoint_spec {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0} (hL : L < 1)
    (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ)) {f : V → X} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : V, ‖μ⁻¹ • f (σ x) - f x‖ ≤ C * (w x : ℝ)) :
    IsFixedPt (scalingMap (w := w) σ μ) (ofFun (w := w) (scalingFixedPoint hμ hL hw hC hf)) ∧
      Tendsto (fun n ↦ (scalingMap (w := w) σ μ)^[n] (ofFun (w := w) f)) atTop
        (𝓝 (ofFun (w := w) (scalingFixedPoint hμ hL hw hC hf))) ∧
      edist (ofFun (w := w) f) (ofFun (w := w) (scalingFixedPoint hμ hL hw hC hf)) ≤
        edist (ofFun (w := w) f) (scalingMap (w := w) σ μ (ofFun (w := w) f)) /
          (1 - (L : ℝ≥0∞)) := by
  have hne := edist_ofFun_scalingMap_ne_top hC hf
  have hmaps := mapsTo_edist_lt_top_scalingMap hμ hw hne
  have hcontr := contractingWith_restrict_scalingMap hμ hL hw hne
  rw [scalingFixedPoint_def, ofFun_coe]
  exact ⟨ContractingWith.efixedPoint_isFixedPt' (isComplete_edist_lt_top _) hmaps hcontr (by simp)
      hne, ContractingWith.tendsto_iterate_efixedPoint' (isComplete_edist_lt_top _) hmaps hcontr
      (by simp) hne, ContractingWith.edist_efixedPoint_le' (isComplete_edist_lt_top _) hmaps hcontr
      (by simp) hne⟩

/-- Exact `μ`-homogeneity `(scalingFixedPoint ...) (σ x) = μ • (scalingFixedPoint ...) x`. -/
theorem scalingFixedPoint_comp {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0} (hL : L < 1)
    (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ)) {f : V → X} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x : V, ‖μ⁻¹ • f (σ x) - f x‖ ≤ C * (w x : ℝ)) (x : V) :
    scalingFixedPoint hμ hL hw hC hf (σ x) = μ • scalingFixedPoint hμ hL hw hC hf x :=
  (isFixedPt_scalingMap_iff hμ).mp (ofFun_scalingFixedPoint_spec hμ hL hw hC hf).1 x

/-- Pointwise limit `(μ⁻¹) ^ n • f (σ^[n] x) → scalingFixedPoint ... x` as `n → ∞`. -/
theorem tendsto_scalingFixedPoint {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0} (hL : L < 1)
    (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ)) {f : V → X} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x : V, ‖μ⁻¹ • f (σ x) - f x‖ ≤ C * (w x : ℝ)) (x : V) :
    Tendsto (fun n ↦ (μ⁻¹) ^ n • f (σ^[n] x)) atTop (𝓝 (scalingFixedPoint hμ hL hw hC hf x)) :=
  (tendsto_apply (ofFun_scalingFixedPoint_spec hμ hL hw hC hf).2.1 x).congr fun n ↦ by
    simpa only [coe_ofFun] using iterate_scalingMap_apply σ μ n (ofFun (w := w) f) x

/-- Pointwise stability bound `‖f x - scalingFixedPoint ... x‖ ≤ C / (1 - L) * w x`. -/
theorem norm_sub_scalingFixedPoint_le {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0} (hL : L < 1)
    (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ)) {f : V → X} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x : V, ‖μ⁻¹ • f (σ x) - f x‖ ≤ C * (w x : ℝ)) (x : V) :
    ‖f x - scalingFixedPoint hμ hL hw hC hf x‖ ≤ C / (1 - (L : ℝ)) * (w x : ℝ) := by
  have hbound : edist (ofFun (w := w) f) (ofFun (w := w) (scalingFixedPoint hμ hL hw hC hf)) ≤
      ((Real.toNNReal C / (1 - L) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (tsub_pos_iff_lt.mpr hL).ne', ENNReal.coe_sub, ENNReal.coe_one]
    exact (ofFun_scalingFixedPoint_spec hμ hL hw hC hf).2.2.trans
      (ENNReal.div_le_div_right (edist_ofFun_scalingMap_le hC hf) _)
  have hpt := edist_le_coe_iff_norm.mp hbound x
  rwa [coe_ofFun, coe_ofFun, NNReal.coe_div, Real.coe_toNNReal C hC, NNReal.coe_sub hL.le,
    NNReal.coe_one] at hpt

/-- Uniqueness of `scalingFixedPoint` among `μ`-homogeneous maps within finite `w`-distance. -/
theorem scalingFixedPoint_unique {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0} (hL : L < 1)
    (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ)) {f : V → X} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x : V, ‖μ⁻¹ • f (σ x) - f x‖ ≤ C * (w x : ℝ)) {T' : V → X}
    (hT'_comp : ∀ x : V, T' (σ x) = μ • T' x)
    (hT'_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : V, ‖f x - T' x‖ ≤ M * (w x : ℝ)) :
    T' = scalingFixedPoint hμ hL hw hC hf := by
  let T₀ : WeightedFunctionSpace w X := ofFun (w := w) (scalingFixedPoint hμ hL hw hC hf)
  let g' : WeightedFunctionSpace w X := ofFun (w := w) T'
  have hT₀_lt : edist (ofFun (w := w) f) T₀ < ⊤ := edist_lt_top_iff_norm.mpr
    ⟨C / (1 - (L : ℝ)), div_nonneg hC (sub_pos.mpr (NNReal.coe_lt_one.mpr hL)).le,
      norm_sub_scalingFixedPoint_le hμ hL hw hC hf⟩
  have hdist_ne : edist g' T₀ ≠ ⊤ := by
    refine ne_of_lt ((edist_triangle g' (ofFun (w := w) f) T₀).trans_lt ?_)
    rw [edist_comm g' (ofFun (w := w) f)]
    exact ENNReal.add_lt_top.mpr ⟨edist_lt_top_iff_norm.mpr hT'_bound, hT₀_lt⟩
  have hg'_fix : IsFixedPt (scalingMap (w := w) σ μ) g' :=
    (isFixedPt_scalingMap_iff hμ).mpr hT'_comp
  have hT₀_fix : IsFixedPt (scalingMap (w := w) σ μ) T₀ :=
    (ofFun_scalingFixedPoint_spec hμ hL hw hC hf).1
  -- Work in the finite-distance component: the restriction contracts even for L = 0.
  have hstep := edist_ofFun_scalingMap_ne_top hC hf
  let S : Set (WeightedFunctionSpace w X) := {g | edist (ofFun (w := w) f) g < ⊤}
  let J : S → S := (mapsTo_edist_lt_top_scalingMap hμ hw hstep).restrict
    (scalingMap (w := w) σ μ) S S
  let gS : S := ⟨g', edist_lt_top_iff_norm.mpr hT'_bound⟩
  let TS : S := ⟨T₀, hT₀_lt⟩
  have hJ : ContractingWith L J := contractingWith_restrict_scalingMap hμ hL hw hstep
  have hgS : IsFixedPt J gS := Subtype.ext hg'_fix.eq
  have hTS : IsFixedPt J TS := Subtype.ext hT₀_fix.eq
  have heq : gS = TS :=
    (hJ.eq_or_edist_eq_top_of_fixedPoints hgS hTS).resolve_right hdist_ne
  exact funext (DFunLike.congr_fun (congrArg Subtype.val heq))

/-- **General Cădariu–Radu scaling fixed-point theorem** (`ℝ≥0`-valued weight `w`). -/
theorem exists_scaling_fixedPoint_of_norm_sub_le {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0}
    (hL : L < 1) (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ)) {f : V → X}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x : V, ‖μ⁻¹ • f (σ x) - f x‖ ≤ C * (w x : ℝ)) :
    ∃ T : V → X, (∀ x : V, T (σ x) = μ • T x) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ x : V, ‖f x - T x‖ ≤ M * (w x : ℝ)) ∧
      (∀ x : V, Tendsto (fun n ↦ (μ⁻¹) ^ n • f (σ^[n] x)) atTop (𝓝 (T x))) ∧
      (∀ x : V, ‖f x - T x‖ ≤ C / (1 - (L : ℝ)) * (w x : ℝ)) ∧
      ∀ T' : V → X, (∀ x : V, T' (σ x) = μ • T' x) →
        (∃ M : ℝ, 0 ≤ M ∧ ∀ x : V, ‖f x - T' x‖ ≤ M * (w x : ℝ)) → T' = T :=
  ⟨scalingFixedPoint hμ hL hw hC hf, scalingFixedPoint_comp hμ hL hw hC hf,
    ⟨C / (1 - (L : ℝ)), div_nonneg hC (sub_pos.mpr (NNReal.coe_lt_one.mpr hL)).le,
      norm_sub_scalingFixedPoint_le hμ hL hw hC hf⟩,
    tendsto_scalingFixedPoint hμ hL hw hC hf, norm_sub_scalingFixedPoint_le hμ hL hw hC hf,
    fun _ hcomp hbd ↦ scalingFixedPoint_unique hμ hL hw hC hf hcomp hbd⟩

/-- `ExistsUnique` formulation of the Cădariu–Radu scaling fixed-point theorem on `V → X`. -/
theorem existsUnique_scaling_of_norm_sub_le {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ≥0}
    (hL : L < 1) (hw : ∀ x : V, (w (σ x) : ℝ) ≤ (L : ℝ) * ‖μ‖ * (w x : ℝ)) {f : V → X}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x : V, ‖μ⁻¹ • f (σ x) - f x‖ ≤ C * (w x : ℝ)) :
    ∃! T : V → X, (∀ x : V, T (σ x) = μ • T x) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x : V, ‖f x - T x‖ ≤ M * (w x : ℝ) := by
  obtain ⟨T, hcomp, hbd, -, -, huniq⟩ := exists_scaling_fixedPoint_of_norm_sub_le hμ hL hw hC hf
  exact ⟨T, ⟨hcomp, hbd⟩, fun T' ⟨hc, hb⟩ ↦ huniq T' hc hb⟩

/-- Real-valued gauge formulation of the Cădariu–Radu scaling fixed-point theorem. -/
theorem exists_scaling_fixedPoint_of_norm_sub_le_real {φ : V → ℝ} (hφ : ∀ x : V, 0 ≤ φ x)
    {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hw : ∀ x : V, φ (σ x) ≤ L * ‖μ‖ * φ x) {f : V → X} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : V, ‖μ⁻¹ • f (σ x) - f x‖ ≤ C * φ x) :
    ∃ T : V → X, (∀ x : V, T (σ x) = μ • T x) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ x : V, ‖f x - T x‖ ≤ M * φ x) ∧
      (∀ x : V, Tendsto (fun n ↦ (μ⁻¹) ^ n • f (σ^[n] x)) atTop (𝓝 (T x))) ∧
      (∀ x : V, ‖f x - T x‖ ≤ C / (1 - L) * φ x) ∧
      ∀ T' : V → X, (∀ x : V, T' (σ x) = μ • T' x) →
        (∃ M : ℝ, 0 ≤ M ∧ ∀ x : V, ‖f x - T' x‖ ≤ M * φ x) → T' = T := by
  let w' : V → ℝ≥0 := fun x ↦ Real.toNNReal (φ x)
  have hL'_coe : (Real.toNNReal L : ℝ) = L := Real.coe_toNNReal L hL₀
  have hL'_lt : Real.toNNReal L < 1 := by
    rw [← NNReal.coe_lt_coe, hL'_coe, NNReal.coe_one]; exact hL₁
  have hw'_coe : ∀ x : V, (w' x : ℝ) = φ x := fun x ↦ Real.coe_toNNReal _ (hφ x)
  obtain ⟨T, hcomp, hbd, hlim, herr, huniq⟩ :=
    exists_scaling_fixedPoint_of_norm_sub_le (w := w') (σ := σ) hμ hL'_lt
      (fun x ↦ by rw [hw'_coe, hw'_coe, hL'_coe]; exact hw x) (f := f) hC
      (fun x ↦ by rw [hw'_coe]; exact hf x)
  simp only [hw'_coe, hL'_coe] at hbd herr huniq; exact ⟨T, hcomp, hbd, hlim, herr, huniq⟩

/-- `ExistsUnique` real-valued gauge formulation of the Cădariu–Radu scaling theorem. -/
theorem existsUnique_scaling_of_norm_sub_le_real {φ : V → ℝ} (hφ : ∀ x : V, 0 ≤ φ x)
    {σ : V → V} {μ : F} (hμ : μ ≠ 0) {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hw : ∀ x : V, φ (σ x) ≤ L * ‖μ‖ * φ x) {f : V → X} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : V, ‖μ⁻¹ • f (σ x) - f x‖ ≤ C * φ x) :
    ∃! T : V → X, (∀ x : V, T (σ x) = μ • T x) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x : V, ‖f x - T x‖ ≤ M * φ x := by
  obtain ⟨T, hcomp, hbd, -, -, huniq⟩ :=
    exists_scaling_fixedPoint_of_norm_sub_le_real hφ hμ hL₀ hL₁ hw hC hf
  exact ⟨T, ⟨hcomp, hbd⟩, fun T' ⟨hc, hb⟩ ↦ huniq T' hc hb⟩

end CompleteSpace
end NormedAddCommGroup

section AdditiveStability
variable {V X : Type*} [AddCommMonoid V] [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma iterate_two_nsmul (n : ℕ) (x : V) : (fun y : V ↦ 2 • y)^[n] x = (2 ^ n) • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, show 2 ^ (n + 1) = 2 * 2 ^ n by ring, mul_smul]

private lemma diag_gauge_two_nsmul {L : ℝ} (hL₀ : 0 ≤ L) {φ : V → V → ℝ}
    (hφ : ∀ x y : V, 0 ≤ φ x y) (hφ₂ : ∀ x y : V, φ (2 • x) (2 • y) ≤ 2 * L * φ x y) (x : V) :
    (Real.toNNReal (φ (2 • x) (2 • x)) : ℝ) ≤
      (Real.toNNReal L : ℝ) * ‖(2 : ℝ)‖ * (Real.toNNReal (φ x x) : ℝ) := by
  rw [Real.coe_toNNReal _ (hφ _ _), Real.coe_toNNReal L hL₀, Real.coe_toNNReal _ (hφ x x),
    Real.norm_ofNat]; linarith [hφ₂ x x]

private lemma norm_half_two_nsmul_sub_le {φ : V → V → ℝ} (hφ : ∀ x y : V, 0 ≤ φ x y)
    {f : V → X} (hf : ∀ x y : V, ‖f (x + y) - (f x + f y)‖ ≤ φ x y) (x : V) :
    ‖(2 : ℝ)⁻¹ • f (2 • x) - f x‖ ≤ (1 / 2 : ℝ) * (Real.toNNReal (φ x x) : ℝ) := by
  rw [show (2 : ℝ)⁻¹ • f (2 • x) - f x = (2 : ℝ)⁻¹ • (f (x + x) - (f x + f x)) by
      rw [two_nsmul, smul_sub, ← two_smul ℝ (f x), inv_smul_smul₀ two_ne_zero],
    norm_smul, Real.coe_toNNReal _ (hφ x x), show ‖(2 : ℝ)⁻¹‖ = (1 / 2 : ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_left (hf x x) (by positivity)

private lemma gauge_pow_two_nsmul_le {L : ℝ} (hL₀ : 0 ≤ L) {φ : V → V → ℝ}
    (hφ₂ : ∀ x y : V, φ (2 • x) (2 • y) ≤ 2 * L * φ x y) (n : ℕ) (x y : V) :
    φ ((2 ^ n) • x) ((2 ^ n) • y) ≤ (2 * L) ^ n * φ x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring, mul_smul, mul_smul, pow_succ', mul_assoc]
    exact (hφ₂ _ _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

private lemma toNNReal_lt_one {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1) : Real.toNNReal L < 1 := by
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal L hL₀, NNReal.coe_one]; exact hL₁

section CompleteSpace
variable [CompleteSpace X]

/-- Canonical bundled additive homomorphism `V →+ X` approximating `f : V → X`. -/
noncomputable def additiveStabilityHom {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1) {φ : V → V → ℝ}
    (hφ : ∀ x y : V, 0 ≤ φ x y) (hφ₂ : ∀ x y : V, φ (2 • x) (2 • y) ≤ 2 * L * φ x y)
    {f : V → X} (hf : ∀ x y : V, ‖f (x + y) - (f x + f y)‖ ≤ φ x y) : V →+ X where
  toFun := scalingFixedPoint (w := fun x ↦ Real.toNNReal (φ x x)) (σ := fun x ↦ 2 • x)
    (μ := (2 : ℝ)) two_ne_zero (L := Real.toNNReal L) (by exact toNNReal_lt_one hL₀ hL₁)
    (by exact diag_gauge_two_nsmul hL₀ hφ hφ₂) (f := f) (C := (1 / 2 : ℝ)) (by positivity)
    (by exact norm_half_two_nsmul_sub_le hφ hf)
  map_zero' := by
    have h0 := scalingFixedPoint_comp (w := fun x ↦ Real.toNNReal (φ x x)) (σ := fun x ↦ 2 • x)
      (μ := (2 : ℝ)) two_ne_zero (L := Real.toNNReal L) (toNNReal_lt_one hL₀ hL₁)
      (diag_gauge_two_nsmul hL₀ hφ hφ₂) (f := f) (C := (1 / 2 : ℝ)) (by positivity)
      (norm_half_two_nsmul_sub_le hφ hf) 0
    rw [nsmul_zero, two_smul] at h0; exact add_left_cancel (h0.symm.trans (add_zero _).symm)
  map_add' x y := by
    let T₀ := scalingFixedPoint (w := fun z ↦ Real.toNNReal (φ z z)) (σ := fun z ↦ 2 • z)
      (μ := (2 : ℝ)) two_ne_zero (toNNReal_lt_one hL₀ hL₁) (diag_gauge_two_nsmul hL₀ hφ hφ₂)
      (f := f) (C := (1 / 2 : ℝ)) (by positivity) (norm_half_two_nsmul_sub_le hφ hf)
    have hlim : ∀ z : V, Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n • f ((2 ^ n) • z)) atTop (𝓝 (T₀ z)) :=
      fun z ↦ (tendsto_scalingFixedPoint two_ne_zero (toNNReal_lt_one hL₀ hL₁)
        (diag_gauge_two_nsmul hL₀ hφ hφ₂) (by positivity)
        (norm_half_two_nsmul_sub_le hφ hf) z).congr fun n ↦ by rw [iterate_two_nsmul]
    have hstep : ∀ n : ℕ, ‖(2 : ℝ)⁻¹ ^ n • f ((2 ^ n) • (x + y)) -
        ((2 : ℝ)⁻¹ ^ n • f ((2 ^ n) • x) + (2 : ℝ)⁻¹ ^ n • f ((2 ^ n) • y))‖ ≤ L ^ n * φ x y :=
      fun n ↦ by
        rw [show (2 : ℝ)⁻¹ ^ n • f ((2 ^ n) • (x + y)) -
            ((2 : ℝ)⁻¹ ^ n • f ((2 ^ n) • x) + (2 : ℝ)⁻¹ ^ n • f ((2 ^ n) • y)) =
            (2 : ℝ)⁻¹ ^ n • (f ((2 ^ n) • x + (2 ^ n) • y) - (f ((2 ^ n) • x) + f ((2 ^ n) • y)))
            by rw [smul_add (2 ^ n) x y, smul_sub, smul_add],
          norm_smul, norm_pow, norm_inv, Real.norm_ofNat]
        exact (mul_le_mul_of_nonneg_left ((hf _ _).trans (gauge_pow_two_nsmul_le hL₀ hφ₂ n x y))
          (by positivity)).trans_eq
          (by rw [← mul_assoc, ← mul_pow, show (2 : ℝ)⁻¹ * (2 * L) = L by ring])
    have hle := le_of_tendsto_of_tendsto (((hlim (x + y)).sub ((hlim x).add (hlim y))).norm)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hL₀ hL₁).mul_const (φ x y))
      (Eventually.of_forall hstep)
    rw [zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Definitional unfolding of `WeightedFunctionSpace.additiveStabilityHom`. -/
theorem additiveStabilityHom_def {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1) {φ : V → V → ℝ}
    (hφ : ∀ x y : V, 0 ≤ φ x y) (hφ₂ : ∀ x y : V, φ (2 • x) (2 • y) ≤ 2 * L * φ x y)
    {f : V → X} (hf : ∀ x y : V, ‖f (x + y) - (f x + f y)‖ ≤ φ x y) :
    ⇑(additiveStabilityHom hL₀ hL₁ hφ hφ₂ hf) =
      scalingFixedPoint (w := fun x ↦ Real.toNNReal (φ x x)) (σ := fun x ↦ 2 • x)
        (μ := (2 : ℝ)) two_ne_zero (L := Real.toNNReal L) (by exact toNNReal_lt_one hL₀ hL₁)
        (by exact diag_gauge_two_nsmul hL₀ hφ hφ₂) (f := f) (C := (1 / 2 : ℝ)) (by positivity)
        (by exact norm_half_two_nsmul_sub_le hφ hf) := rfl

/-- Pointwise evaluation of `WeightedFunctionSpace.additiveStabilityHom`. -/
@[simp, grind =] theorem additiveStabilityHom_apply {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    {φ : V → V → ℝ} (hφ : ∀ x y : V, 0 ≤ φ x y)
    (hφ₂ : ∀ x y : V, φ (2 • x) (2 • y) ≤ 2 * L * φ x y)
    {f : V → X} (hf : ∀ x y : V, ‖f (x + y) - (f x + f y)‖ ≤ φ x y) (x : V) :
    additiveStabilityHom hL₀ hL₁ hφ hφ₂ hf x =
      scalingFixedPoint (w := fun z ↦ Real.toNNReal (φ z z)) (σ := fun z ↦ 2 • z)
        (μ := (2 : ℝ)) two_ne_zero (L := Real.toNNReal L) (by exact toNNReal_lt_one hL₀ hL₁)
        (by exact diag_gauge_two_nsmul hL₀ hφ hφ₂) (f := f) (C := (1 / 2 : ℝ)) (by positivity)
        (by exact norm_half_two_nsmul_sub_le hφ hf) x := rfl

/-- Pointwise dyadic limit `2⁻¹ ^ n • f ((2 ^ n) • x) → additiveStabilityHom ... x` as `n → ∞`. -/
theorem tendsto_additiveStabilityHom {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1) {φ : V → V → ℝ}
    (hφ : ∀ x y : V, 0 ≤ φ x y) (hφ₂ : ∀ x y : V, φ (2 • x) (2 • y) ≤ 2 * L * φ x y)
    {f : V → X} (hf : ∀ x y : V, ‖f (x + y) - (f x + f y)‖ ≤ φ x y) (x : V) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n • f ((2 ^ n) • x)) atTop
      (𝓝 (additiveStabilityHom hL₀ hL₁ hφ hφ₂ hf x)) := by
  rw [additiveStabilityHom_apply]
  exact (tendsto_scalingFixedPoint two_ne_zero _ (diag_gauge_two_nsmul hL₀ hφ hφ₂)
    (by positivity) (norm_half_two_nsmul_sub_le hφ hf) x).congr fun n ↦ by rw [iterate_two_nsmul]

/-- Pointwise error bound `‖f x - additiveStabilityHom ... x‖ ≤ 1 / (2 * (1 - L)) * φ x x`. -/
theorem norm_sub_additiveStabilityHom_le {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1) {φ : V → V → ℝ}
    (hφ : ∀ x y : V, 0 ≤ φ x y) (hφ₂ : ∀ x y : V, φ (2 • x) (2 • y) ≤ 2 * L * φ x y)
    {f : V → X} (hf : ∀ x y : V, ‖f (x + y) - (f x + f y)‖ ≤ φ x y) (x : V) :
    ‖f x - additiveStabilityHom hL₀ hL₁ hφ hφ₂ hf x‖ ≤ 1 / (2 * (1 - L)) * φ x x := by
  rw [additiveStabilityHom_apply]
  exact (norm_sub_scalingFixedPoint_le _ _ _ _ _ x).trans_eq
    (by rw [Real.coe_toNNReal L hL₀, Real.coe_toNNReal _ (hφ x x), div_div])

/-- Uniqueness of `additiveStabilityHom` among `T' : V →+ X` within finite diagonal `φ`-distance. -/
theorem additiveStabilityHom_unique {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1) {φ : V → V → ℝ}
    (hφ : ∀ x y : V, 0 ≤ φ x y) (hφ₂ : ∀ x y : V, φ (2 • x) (2 • y) ≤ 2 * L * φ x y)
    {f : V → X} (hf : ∀ x y : V, ‖f (x + y) - (f x + f y)‖ ≤ φ x y)
    {T' : V →+ X} (hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : V, ‖f x - T' x‖ ≤ M * φ x x) :
    T' = additiveStabilityHom hL₀ hL₁ hφ hφ₂ hf := by
  apply DFunLike.coe_injective; rw [additiveStabilityHom_def]
  obtain ⟨M, hM, hM_bd⟩ := hbd
  exact scalingFixedPoint_unique two_ne_zero _ (diag_gauge_two_nsmul hL₀ hφ hφ₂) (by positivity)
    (norm_half_two_nsmul_sub_le hφ hf) (fun x ↦ by rw [two_nsmul, map_add, ← two_smul ℝ (T' x)])
    ⟨M, hM, fun x ↦ by rw [Real.coe_toNNReal _ (hφ x x)]; exact hM_bd x⟩

/-- **Generalized Hyers–Ulam–Rassias stability of additive mappings** (`V →+ X`). -/
theorem exists_addMonoidHom_of_norm_add_sub_le {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1) {φ : V → V → ℝ}
    (hφ : ∀ x y : V, 0 ≤ φ x y) (hφ₂ : ∀ x y : V, φ (2 • x) (2 • y) ≤ 2 * L * φ x y)
    {f : V → X} (hf : ∀ x y : V, ‖f (x + y) - (f x + f y)‖ ≤ φ x y) :
    ∃ T : V →+ X, (∃ M : ℝ, 0 ≤ M ∧ ∀ x : V, ‖f x - T x‖ ≤ M * φ x x) ∧
      (∀ x : V, Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n • f ((2 ^ n) • x)) atTop (𝓝 (T x))) ∧
      (∀ x : V, ‖f x - T x‖ ≤ 1 / (2 * (1 - L)) * φ x x) ∧
      ∀ T' : V →+ X, (∃ M : ℝ, 0 ≤ M ∧ ∀ x : V, ‖f x - T' x‖ ≤ M * φ x x) → T' = T :=
  ⟨additiveStabilityHom hL₀ hL₁ hφ hφ₂ hf,
    ⟨1 / (2 * (1 - L)), div_nonneg zero_le_one (mul_nonneg zero_le_two (by linarith)),
      norm_sub_additiveStabilityHom_le hL₀ hL₁ hφ hφ₂ hf⟩,
    tendsto_additiveStabilityHom hL₀ hL₁ hφ hφ₂ hf,
    norm_sub_additiveStabilityHom_le hL₀ hL₁ hφ hφ₂ hf,
    fun _ hbd ↦ additiveStabilityHom_unique hL₀ hL₁ hφ hφ₂ hf hbd⟩

/-- `ExistsUnique` formulation of generalized Hyers–Ulam–Rassias additive stability. -/
theorem existsUnique_addMonoidHom_of_norm_add_sub_le {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    {φ : V → V → ℝ} (hφ : ∀ x y : V, 0 ≤ φ x y)
    (hφ₂ : ∀ x y : V, φ (2 • x) (2 • y) ≤ 2 * L * φ x y)
    {f : V → X} (hf : ∀ x y : V, ‖f (x + y) - (f x + f y)‖ ≤ φ x y) :
    ∃! T : V →+ X, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : V, ‖f x - T x‖ ≤ M * φ x x := by
  obtain ⟨T, hbd, -, -, huniq⟩ := exists_addMonoidHom_of_norm_add_sub_le hL₀ hL₁ hφ hφ₂ hf
  exact ⟨T, hbd, huniq⟩

/-- **Classical Hyers stability theorem**: every `ε`-additive map `f : V → X` (`0 ≤ ε`) into a real
Banach space is within uniform distance `ε` of a unique additive homomorphism `T : V →+ X` among
homomorphisms at bounded distance from `f`. -/
theorem exists_addMonoidHom_hyers {ε : ℝ} (hε : 0 ≤ ε) {f : V → X}
    (hf : ∀ x y : V, ‖f (x + y) - (f x + f y)‖ ≤ ε) :
    ∃ T : V →+ X,
      (∀ x : V, Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n • f ((2 ^ n) • x)) atTop (𝓝 (T x))) ∧
      (∀ x : V, ‖f x - T x‖ ≤ ε) ∧
      ∀ T' : V →+ X, (∃ B : ℝ, ∀ x : V, ‖f x - T' x‖ ≤ B) → T' = T := by
  obtain ⟨T, -, hlim, herr, -⟩ := exists_addMonoidHom_of_norm_add_sub_le (L := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (φ := fun _ _ ↦ ε) (fun _ _ ↦ hε) (fun _ _ ↦ by linarith) hf
  have herr' : ∀ x : V, ‖f x - T x‖ ≤ ε := fun x ↦ (herr x).trans_eq (by ring)
  refine ⟨T, hlim, herr', fun T' ⟨B, hB⟩ ↦ DFunLike.ext _ _ fun x ↦ ?_⟩
  have hhom : ∀ (G : V →+ X) (n : ℕ), (2 : ℝ) ^ n • G x = G ((2 ^ n) • x) := by
    intro G n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, ih, two_smul, ← map_add, ← two_nsmul, ← mul_smul,
        show 2 * 2 ^ n = 2 ^ (n + 1) by ring]
  have hstep : ∀ n : ℕ, ‖T' x - T x‖ ≤ (2 : ℝ)⁻¹ ^ n * (max B 0 + ε) := fun n ↦ by
    have hpow : ‖(2 : ℝ) ^ n • (T' x - T x)‖ ≤ max B 0 + ε := by
      rw [smul_sub, hhom T' n, hhom T n, show T' ((2 ^ n) • x) - T ((2 ^ n) • x) =
        (f ((2 ^ n) • x) - T ((2 ^ n) • x)) - (f ((2 ^ n) • x) - T' ((2 ^ n) • x)) by abel]
      exact (norm_sub_le _ _).trans
        (by linarith [herr' ((2 ^ n) • x), hB ((2 ^ n) • x), le_max_left B 0])
    rw [norm_smul, norm_pow, Real.norm_ofNat] at hpow
    exact ((le_div_iff₀' (by positivity)).mpr hpow).trans_eq (by rw [div_eq_inv_mul, inv_pow])
  have hzero := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (max B 0 + ε))
    (Eventually.of_forall hstep)
  rw [zero_mul] at hzero
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- **Classical Rassias stability theorem** (`0 ≤ p < 1`): if `‖f (x + y) - (f x + f y)‖ ≤
ε * (‖x‖ ^ p + ‖y‖ ^ p)` on a real seminormed space `W`, there exists a unique additive
homomorphism `T : W →+ X` within `O(ε * ‖x‖ ^ p)` of `f`, satisfying Rassias's sharp bound
`‖f x - T x‖ ≤ (2 * ε / (2 - 2 ^ p)) * ‖x‖ ^ p`. -/
theorem exists_addMonoidHom_rassias {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {ε : ℝ} (hε : 0 ≤ ε) {p : ℝ≥0} (hp : p < 1) {f : W → X}
    (hf : ∀ x y : W, ‖f (x + y) - (f x + f y)‖ ≤ ε * (‖x‖ ^ (p : ℝ) + ‖y‖ ^ (p : ℝ))) :
    ∃ T : W →+ X,
      (∀ x : W, Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n • f ((2 ^ n) • x)) atTop (𝓝 (T x))) ∧
      (∀ x : W, ‖f x - T x‖ ≤ 2 * ε / (2 - (2 : ℝ) ^ (p : ℝ)) * ‖x‖ ^ (p : ℝ)) ∧
      ∀ T' : W →+ X,
        (∃ M : ℝ, 0 ≤ M ∧ ∀ x : W, ‖f x - T' x‖ ≤ M * (ε * (‖x‖ ^ (p : ℝ) + ‖x‖ ^ (p : ℝ)))) →
          T' = T := by
  have hp_lt : (p : ℝ) < 1 := by exact_mod_cast hp
  have hL₀ : 0 ≤ (2 : ℝ) ^ ((p : ℝ) - 1) := Real.rpow_nonneg zero_le_two _
  have hL₁ : (2 : ℝ) ^ ((p : ℝ) - 1) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_neg.mpr hp_lt)
  have h2pow : 2 * (2 : ℝ) ^ ((p : ℝ) - 1) = (2 : ℝ) ^ (p : ℝ) := by
    calc
      2 * (2 : ℝ) ^ ((p : ℝ) - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((p : ℝ) - 1) := by
        rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + ((p : ℝ) - 1)) := (Real.rpow_add two_pos 1 ((p : ℝ) - 1)).symm
      _ = (2 : ℝ) ^ (p : ℝ) := by ring_nf
  have hnorm₂ : ∀ z : W, ‖(2 : ℕ) • z‖ ^ (p : ℝ) = (2 : ℝ) ^ (p : ℝ) * ‖z‖ ^ (p : ℝ) := fun z ↦ by
    rw [two_nsmul, ← two_smul ℝ z, norm_smul, Real.norm_ofNat,
      Real.mul_rpow zero_le_two (norm_nonneg z)]
  obtain ⟨T, -, hlim, herr, huniq⟩ := exists_addMonoidHom_of_norm_add_sub_le hL₀ hL₁
    (φ := fun x y : W ↦ ε * (‖x‖ ^ (p : ℝ) + ‖y‖ ^ (p : ℝ)))
    (fun x y ↦ mul_nonneg hε (add_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
      (Real.rpow_nonneg (norm_nonneg y) _)))
    (fun x y ↦ by
      rw [hnorm₂ x, hnorm₂ y, h2pow]
      exact le_of_eq (by ring))
    hf
  refine ⟨T, hlim, fun x ↦ (herr x).trans_eq ?_, huniq⟩
  have hden : 2 * (1 - (2 : ℝ) ^ ((p : ℝ) - 1)) = 2 - (2 : ℝ) ^ (p : ℝ) := by linarith
  rw [hden]; ring

end CompleteSpace
end AdditiveStability

section BranchWitnesses

private lemma edist_linear_eq {a b : ℝ} {c : ℝ≥0} (hc : |a - b| = c) :
    edist (ofFun (w := absWeight) (fun x : ℝ ↦ a * x))
      (ofFun (w := absWeight) (fun x : ℝ ↦ b * x)) = (c : ℝ≥0∞) := by
  refine le_antisymm (edist_le_coe_iff_norm.mpr fun x ↦ ?_) (le_sInf ?_)
  · rw [coe_ofFun, coe_ofFun, Real.norm_eq_abs, show a * x - b * x = (a - b) * x by ring,
      abs_mul, hc, coe_absWeight]
  · rintro _ ⟨C, rfl, hC⟩; rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simpa only [coe_ofFun, Real.dist_eq, mul_one, hc, coe_absWeight, abs_one] using hC 1

/-- `scalingMap id (2 : ℝ)` on `WeightedFunctionSpace absWeight ℝ` is `ContractingWith (1 / 2)`. -/
theorem contractingWith_half_scalingMap :
    ContractingWith (1 / 2 : ℝ≥0) (scalingMap (w := absWeight) (X := ℝ) id (2 : ℝ)) :=
  contractingWith_scalingMap (by norm_num) (by norm_num) (by norm_num) fun _ ↦ by simp

/-- **First branch**: under `scalingMap id (2 : ℝ)`, `x ↦ x ^ 2` has infinite step distances. -/
theorem edist_iterate_half_scalingMap_sq_eq_top (n : ℕ) :
    edist ((scalingMap (w := absWeight) (X := ℝ) id (2 : ℝ))^[n]
        (ofFun (w := absWeight) (fun x : ℝ ↦ x ^ 2)))
      ((scalingMap (w := absWeight) (X := ℝ) id (2 : ℝ))^[n + 1]
        (ofFun (w := absWeight) (fun x : ℝ ↦ x ^ 2))) = ⊤ := by
  rw [edist_eq_top_iff]; intro C
  let x₀ : ℝ := (2 : ℝ) ^ (n + 1) * ((C : ℝ) + 1)
  have hC : 0 ≤ (C : ℝ) := NNReal.coe_nonneg C
  have hx_pos : 0 < x₀ := mul_pos (by positivity) (by linarith)
  have hdiff :
      ((2 : ℝ)⁻¹ ^ n * x₀ ^ 2) - ((2 : ℝ)⁻¹ ^ (n + 1) * x₀ ^ 2) = ((C : ℝ) + 1) * x₀ := by
    have hcancel : (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [show (2 : ℝ)⁻¹ ^ n * x₀ ^ 2 - (2 : ℝ)⁻¹ ^ (n + 1) * x₀ ^ 2 =
      (((2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ) ^ (n + 1)) * ((C : ℝ) + 1)) * x₀ by
      dsimp [x₀]; rw [pow_succ']; ring, hcancel, one_mul]
  exact ⟨x₀, by simp only [iterate_scalingMap_apply, Function.iterate_id, id_eq, coe_ofFun,
    smul_eq_mul, Real.dist_eq, hdiff, abs_of_pos (mul_pos (by linarith) hx_pos :
      0 < ((C : ℝ) + 1) * x₀), coe_absWeight, abs_of_pos hx_pos]; nlinarith⟩

/-- **Second branch (initial step)**: `edist id (scalingMap id 2 id) = 1 / 2`. -/
theorem edist_id_half_scalingMap :
    edist (ofFun (w := absWeight) id)
      (scalingMap (w := absWeight) (X := ℝ) id (2 : ℝ) (ofFun (w := absWeight) id)) =
      (1 / 2 : ℝ≥0∞) := by
  rw [show scalingMap (w := absWeight) (X := ℝ) id (2 : ℝ) (ofFun id) =
      ofFun (fun x : ℝ ↦ (2 : ℝ)⁻¹ * x) from DFunLike.ext _ _ fun _ ↦ rfl,
    show ofFun (w := absWeight) (id : ℝ → ℝ) = ofFun (fun x : ℝ ↦ 1 * x) from
      DFunLike.ext _ _ fun x ↦ (one_mul x).symm,
    show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by simp]
  exact edist_linear_eq (by norm_num)

/-- **Second branch (convergence)**: Picard iterates of `id` under `scalingMap id 2` tend to `0`. -/
theorem tendsto_iterate_half_scalingMap_id :
    Tendsto (fun n ↦ (scalingMap (w := absWeight) (X := ℝ) id (2 : ℝ))^[n]
        (ofFun (w := absWeight) id)) atTop (𝓝 (0 : WeightedFunctionSpace absWeight ℝ)) := by
  have hx : edist (ofFun (w := absWeight) id)
      (scalingMap (w := absWeight) (X := ℝ) id (2 : ℝ) (ofFun (w := absWeight) id)) ≠ ⊤ := by
    rw [edist_id_half_scalingMap]; simp
  have h0_lt : edist (ofFun (w := absWeight) id) (0 : WeightedFunctionSpace absWeight ℝ) < ⊤ :=
    (edist_le_coe_iff_norm (C := 1)).mpr (fun x ↦ by simp) |>.trans_lt ENNReal.coe_lt_top
  rw [contractingWith_half_scalingMap.eq_efixedPoint_of_edist_lt_top_of_isFixedPt hx h0_lt
    ((isFixedPt_scalingMap_iff (by norm_num)).mpr fun _ ↦ by simp)]
  exact contractingWith_half_scalingMap.tendsto_iterate_efixedPoint hx

/-- Delayed-finiteness contraction `(delayedScalingMap g) x = (1 / 2) * g 1 * x`. -/
noncomputable def delayedScalingMap (g : WeightedFunctionSpace absWeight ℝ) :
    WeightedFunctionSpace absWeight ℝ := ofFun (fun x ↦ (1 / 2 : ℝ) * g 1 * x)

/-- Definitional unfolding of `WeightedFunctionSpace.delayedScalingMap`. -/
theorem delayedScalingMap_def (g : WeightedFunctionSpace absWeight ℝ) :
    delayedScalingMap g = ofFun (fun x ↦ (1 / 2 : ℝ) * g 1 * x) := rfl

/-- Pointwise evaluation of `WeightedFunctionSpace.delayedScalingMap`. -/
@[simp, grind =] theorem delayedScalingMap_apply (g : WeightedFunctionSpace absWeight ℝ) (x : ℝ) :
    delayedScalingMap g x = (1 / 2 : ℝ) * g 1 * x := rfl

/-- `delayedScalingMap` is a global `(1 / 2)`-contraction on `WeightedFunctionSpace absWeight ℝ`. -/
theorem contractingWith_delayedScalingMap : ContractingWith (1 / 2 : ℝ≥0) delayedScalingMap := by
  refine ⟨by norm_num, fun g h ↦ ?_⟩
  by_cases hgh : edist g h = ⊤
  · rw [hgh, ENNReal.mul_top (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0)]; exact le_top
  · let C : ℝ≥0 := (edist g h).toNNReal
    have hC1 : |g 1 - h 1| ≤ (C : ℝ) := by
      simpa only [Real.norm_eq_abs, coe_absWeight, abs_one, mul_one] using
        edist_le_coe_iff_norm.mp (ENNReal.coe_toNNReal hgh).ge 1
    have hle : edist (delayedScalingMap g) (delayedScalingMap h) ≤
        (((1 / 2 : ℝ≥0) * C : ℝ≥0) : ℝ≥0∞) := edist_le_coe_iff_norm.mpr fun x ↦ calc
      ‖delayedScalingMap g x - delayedScalingMap h x‖ = (1 / 2 : ℝ) * |g 1 - h 1| * |x| := by
        rw [delayedScalingMap_apply, delayedScalingMap_apply, Real.norm_eq_abs,
          show (1 / 2 : ℝ) * g 1 * x - (1 / 2 : ℝ) * h 1 * x =
            (1 / 2 : ℝ) * (g 1 - h 1) * x by ring, abs_mul, abs_mul]; norm_num
      _ ≤ (1 / 2 : ℝ) * (C : ℝ) * |x| := by gcongr
      _ = (((1 / 2 : ℝ≥0) * C : ℝ≥0) : ℝ) * (absWeight x : ℝ) := by simp [NNReal.coe_mul]
    rwa [ENNReal.coe_mul, ENNReal.coe_toNNReal hgh] at hle

/-- At step `n = 0`, `delayedScalingMap` has infinite step distance on `g(x) = x ^ 2`. -/
theorem edist_delayedScalingMap_zero_eq_top :
    edist (delayedScalingMap^[0] (ofFun (w := absWeight) (fun x : ℝ ↦ x ^ 2)))
      (delayedScalingMap^[1] (ofFun (w := absWeight) (fun x : ℝ ↦ x ^ 2))) = ⊤ := by
  rw [edist_eq_top_iff]; intro C; refine ⟨(C : ℝ) + 2, ?_⟩
  have hC : 0 ≤ (C : ℝ) := NNReal.coe_nonneg C
  simp only [Function.iterate_zero, id_eq, Function.iterate_one, coe_ofFun, delayedScalingMap_apply,
    one_pow, mul_one, Real.dist_eq, coe_absWeight, abs_of_pos (by linarith : 0 < (C : ℝ) + 2),
    abs_of_nonneg (by nlinarith : 0 ≤ ((C : ℝ) + 2) ^ 2 - (1 / 2 : ℝ) * ((C : ℝ) + 2))]
  nlinarith

/-- At step `n = 1`, `delayedScalingMap` has finite step distance `1 / 4` on `g(x) = x ^ 2`. -/
theorem edist_delayedScalingMap_one_eq_quarter :
    edist (delayedScalingMap^[1] (ofFun (w := absWeight) (fun x : ℝ ↦ x ^ 2)))
      (delayedScalingMap^[2] (ofFun (w := absWeight) (fun x : ℝ ↦ x ^ 2))) = (1 / 4 : ℝ≥0∞) := by
  have hit1 : delayedScalingMap^[1] (ofFun (w := absWeight) (fun x : ℝ ↦ x ^ 2)) =
      ofFun (w := absWeight) (fun x : ℝ ↦ (1 / 2 : ℝ) * x) := DFunLike.ext _ _ fun _ ↦ by simp
  have hit2 : delayedScalingMap^[2] (ofFun (w := absWeight) (fun x : ℝ ↦ x ^ 2)) =
      ofFun (w := absWeight) (fun x : ℝ ↦ (1 / 4 : ℝ) * x) := by
    rw [iterate_succ_apply' delayedScalingMap 1, hit1]
    exact DFunLike.ext _ _ fun x ↦ by simp only [delayedScalingMap_apply, coe_ofFun]; ring
  rw [hit1, hit2, show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by simp]
  exact edist_linear_eq (by norm_num)

/-- Despite `edist (J^[0] g₁) (J^[1] g₁) = ⊤`, `delayedScalingMap^[n] (x ↦ x ^ 2)` tends to `0`. -/
theorem tendsto_iterate_delayedScalingMap_sq :
    Tendsto (fun n ↦ delayedScalingMap^[n] (ofFun (w := absWeight) (fun x : ℝ ↦ x ^ 2)))
      atTop (𝓝 (0 : WeightedFunctionSpace absWeight ℝ)) := by
  let g₁ := ofFun (w := absWeight) (fun x : ℝ ↦ x ^ 2)
  have hfin : ∃ m : ℕ, edist (delayedScalingMap^[m] g₁) (delayedScalingMap^[m + 1] g₁) ≠ ⊤ :=
    ⟨1, by rw [edist_delayedScalingMap_one_eq_quarter]; norm_num⟩
  have hdist : edist (delayedScalingMap^[ContractingWith.diazMargolisIndex
      delayedScalingMap g₁ hfin] g₁) 0 < ⊤ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ContractingWith.diazMargolisIndex_pos hfin).ne'
    rw [hk, iterate_succ_apply' delayedScalingMap k g₁]
    refine (edist_le_coe_iff_norm (C := ‖(1 / 2 : ℝ) * (delayedScalingMap^[k] g₁) 1‖₊)).mpr
      (fun x ↦ ?_) |>.trans_lt ENNReal.coe_lt_top
    rw [delayedScalingMap_apply, zero_apply, sub_zero, Real.norm_eq_abs, abs_mul, coe_nnNorm,
      Real.norm_eq_abs, coe_absWeight]
  rw [contractingWith_delayedScalingMap.eq_diazMargolisFixedPoint_of_isFixedPt hfin hdist
    (DFunLike.ext _ _ fun x ↦ by simp [zero_apply])]
  exact contractingWith_delayedScalingMap.tendsto_iterate_diazMargolisFixedPoint hfin

private lemma sq_add_id_gauge_bound (x : ℝ) :
    (absWeight (2 * x) : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖(4 : ℝ)‖ * (absWeight x : ℝ) := by
  simp [abs_mul]; norm_num

private lemma sq_add_id_step_bound (x : ℝ) :
    ‖(4 : ℝ)⁻¹ • ((2 * x) ^ 2 + 2 * x) - (x ^ 2 + x)‖ ≤ (1 / 2 : ℝ) * (absWeight x : ℝ) := by
  rw [smul_eq_mul, show (4 : ℝ)⁻¹ * ((2 * x) ^ 2 + 2 * x) - (x ^ 2 + x) =
    -(1 / 2 : ℝ) * x by ring, Real.norm_eq_abs, abs_mul, coe_absWeight]; norm_num

/-- For `σ(x) = 2 * x`, `μ = 4`, `f(x) = x ^ 2 + x`, `scalingFixedPoint` recovers `x ↦ x ^ 2`. -/
theorem scalingFixedPoint_sq_add_id :
    scalingFixedPoint (w := absWeight) (σ := fun x : ℝ ↦ 2 * x) (μ := (4 : ℝ)) (by norm_num)
      (L := (1 / 2 : ℝ≥0)) (by norm_num) (by exact sq_add_id_gauge_bound)
      (f := fun x : ℝ ↦ x ^ 2 + x) (C := (1 / 2 : ℝ)) (by norm_num)
      (by exact sq_add_id_step_bound) = fun x : ℝ ↦ x ^ 2 :=
  (scalingFixedPoint_unique _ _ _ _ _ (fun x ↦ by simp only [smul_eq_mul]; ring)
    ⟨1, zero_le_one, fun x ↦ by simp⟩).symm

/-- Sharpness of `C / (1 - L) * w x` on `f(x) = x ^ 2 + x`: exact equality holds for every `x`. -/
theorem norm_sub_scalingFixedPoint_sq_add_id (x : ℝ) :
    ‖(x ^ 2 + x) - scalingFixedPoint (w := absWeight) (σ := fun y : ℝ ↦ 2 * y) (μ := (4 : ℝ))
      (by norm_num) (L := (1 / 2 : ℝ≥0)) (by norm_num) (by exact sq_add_id_gauge_bound)
      (f := fun y : ℝ ↦ y ^ 2 + y) (C := (1 / 2 : ℝ)) (by norm_num)
      (by exact sq_add_id_step_bound) x‖ =
      (1 / 2 : ℝ) / (1 - ((1 / 2 : ℝ≥0) : ℝ)) * (absWeight x : ℝ) := by
  rw [scalingFixedPoint_sq_add_id]
  simp only [add_sub_cancel_left, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, coe_absWeight]; ring

end BranchWitnesses
end WeightedFunctionSpace
