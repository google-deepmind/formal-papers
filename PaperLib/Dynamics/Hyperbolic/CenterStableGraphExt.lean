module

public import PaperLib.Dynamics.Hyperbolic.LocalInvariantManifold
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Dynamics.Hyperbolic.ShiftedDichotomy
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Global and Local Center-Stable Lipschitz Graph Transform

This module constructs global and local invariant center-stable Lipschitz graphs for small
Lipschitz perturbations of split linear maps `(A_cs, A_u)` on `Es × Eu` satisfying `‖A_cs‖ ≤ α`,
`‖A_u⁻¹‖ ≤ β⁻¹`, `0 ≤ α < β`, and `1 < β` (without requiring `α < 1`, thereby accommodating
center-stable directions alongside hyperbolic unstable directions):

1. **Graph transform operator**: `Dynamics.centerStableGraphFun` solves the implicit fixed-point
   equation `τ̃ x = A_u⁻¹ (τ (A_cs x + N₁(x, τ̃ x)) - N₂(x, τ̃ x))` via Banach contraction in `Eu`,
   preserving the `γ`-Lipschitz class `Dynamics.boundedUnstableGraphSet Eu Es γ`
   (`Dynamics.centerStableHadamardTransform`).
2. **Contraction & global forward-orbit characterization**:
   `Dynamics.contractingWith_centerStableHadamardTransform` proves `(β - (1 + γ) * ε)⁻¹`-contraction
   in the sup norm, yielding a unique fixed point `Dynamics.centerStableHadamardFixedPt` whose
   graph `Dynamics.stableLipGraph τ_*` is forward-invariant and captures every forward orbit with
   bounded `Eu`-component (`Dynamics.mem_stableLipGraph_fixedPt_of_bdd_orbit`).
3. **Local center-stable graph theorem**: combining `Dynamics.exists_centerStable_adapted_spaces`
   with `Dynamics.radialCutoffBcf` yields
   `Dynamics.exists_localCenterStableGraph_of_hasStrictFDerivAt_exp` around any fixed point `p`
   where `DF(p) = exp (1 • A)` and `A` has a complex characteristic polynomial root with `0 < z.re`.

## Main declarations

- `Dynamics.centerStableGraphFun`,
  `Dynamics.centerStableGraphFun_eq`, `Dynamics.apply_centerStableGraphFun`,
  `Dynamics.norm_centerStableGraphFun_le`, `Dynamics.lipschitzWith_centerStableGraphFun`.
- `Dynamics.centerStableHadamardTransform`, `Dynamics.centerStableHadamardTransform_def`,
  `Dynamics.centerStableHadamardTransform_apply`,
  `Dynamics.norm_centerStableHadamardTransform_sub_le`,
  `Dynamics.contractingWith_centerStableHadamardTransform`.
- `Dynamics.centerStableHadamardFixedPt`, `Dynamics.centerStableHadamardFixedPt_def`,
  `Dynamics.blockPerturbedMap_mem_stableLipGraph_fixedPt`,
  `Dynamics.mem_stableLipGraph_fixedPt_of_bdd_orbit`,
  `Dynamics.centerStableHadamardFixedPt_zero_of_map_zero`.
- `Dynamics.exists_localCenterStableGraph_of_hasStrictFDerivAt_exp`.

Every declaration in this module uses only standard Lean axioms.

## References

* Nikita Karagodin, Yury Polyanskiy, Philippe Rigollet, *Clustering in Causal Attention
  Masking*, arXiv:2411.04990 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Set Function Filter Topology Metric Polynomial
open scoped NNReal BoundedContinuousFunction

section CenterStableGraphTransform

section StepFixedPoint

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
  (Acs : Es →L[ℝ] Es) (Au : Eu ≃L[ℝ] Eu) (N : (Es × Eu) →ᵇ (Es × Eu))
  {α β : ℝ} {ε γ : ℝ≥0}
  (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹) (hN : LipschitzWith ε ⇑N)
  (hβ : 0 < β) (hεβ : (1 + (γ : ℝ)) * (ε : ℝ) < β)

private noncomputable def centerStableStepMap (τ : Es → Eu) (x : Es) (y : Eu) : Eu :=
  Au.symm (τ (Acs x + (N (x, y)).1) - (N (x, y)).2)

include hAu hN hβ hεβ in
omit [CompleteSpace Eu] in
private lemma contractingWith_centerStableStepMap
    (τ : boundedUnstableGraphSet Eu Es γ) (x : Es) :
    ContractingWith ⟨β⁻¹ * ((1 + (γ : ℝ)) * (ε : ℝ)), by positivity⟩
      (centerStableStepMap Acs Au N τ.val x) := by
  have hK_lt : β⁻¹ * ((1 + (γ : ℝ)) * (ε : ℝ)) < 1 := by
    rw [inv_mul_lt_iff₀ hβ, mul_one]
    exact hεβ
  refine ⟨NNReal.coe_lt_coe.mp hK_lt, lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  dsimp only [centerStableStepMap]
  rw [← map_sub]
  have hdist_xy : dist (x, y₁) (x, y₂) = ‖y₁ - y₂‖ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
  have hN1 : ‖(N (x, y₁)).1 - (N (x, y₂)).1‖ ≤ (ε : ℝ) * ‖y₁ - y₂‖ :=
    (norm_fst_le (N (x, y₁) - N (x, y₂))).trans
      ((dist_eq_norm (N (x, y₁)) _ ▸ hN.dist_le_mul (x, y₁) (x, y₂)).trans_eq (by rw [hdist_xy]))
  have hN2 : ‖(N (x, y₁)).2 - (N (x, y₂)).2‖ ≤ (ε : ℝ) * ‖y₁ - y₂‖ :=
    (norm_snd_le (N (x, y₁) - N (x, y₂))).trans
      ((dist_eq_norm (N (x, y₁)) _ ▸ hN.dist_le_mul (x, y₁) (x, y₂)).trans_eq (by rw [hdist_xy]))
  have hx' : ‖(Acs x + (N (x, y₁)).1) - (Acs x + (N (x, y₂)).1)‖ ≤ (ε : ℝ) * ‖y₁ - y₂‖ := by
    simpa only [add_sub_add_left_eq_sub] using hN1
  have hτ_le : ‖τ.val (Acs x + (N (x, y₁)).1) - τ.val (Acs x + (N (x, y₂)).1)‖ ≤
      (γ : ℝ) * ((ε : ℝ) * ‖y₁ - y₂‖) := by
    have h1 : ‖τ.val (Acs x + (N (x, y₁)).1) - τ.val (Acs x + (N (x, y₂)).1)‖ ≤
        (γ : ℝ) * ‖(Acs x + (N (x, y₁)).1) - (Acs x + (N (x, y₂)).1)‖ := by
      simpa only [dist_eq_norm] using τ.property.dist_le_mul _ _
    exact h1.trans (mul_le_mul_of_nonneg_left hx' γ.coe_nonneg)
  have hdiff :
      ‖(τ.val (Acs x + (N (x, y₁)).1) - (N (x, y₁)).2) -
        (τ.val (Acs x + (N (x, y₂)).1) - (N (x, y₂)).2)‖ ≤
        ((1 + (γ : ℝ)) * (ε : ℝ)) * ‖y₁ - y₂‖ := by
    have hsplit :
        (τ.val (Acs x + (N (x, y₁)).1) - (N (x, y₁)).2) -
          (τ.val (Acs x + (N (x, y₂)).1) - (N (x, y₂)).2) =
          (τ.val (Acs x + (N (x, y₁)).1) - τ.val (Acs x + (N (x, y₂)).1)) -
            ((N (x, y₁)).2 - (N (x, y₂)).2) := by abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith)
  exact ((Au.symm : Eu →L[ℝ] Eu).le_opNorm _).trans
    ((mul_le_mul hAu hdiff (norm_nonneg _) (inv_nonneg.mpr hβ.le)).trans_eq
      (mul_assoc _ _ _).symm)

include hAu hN hβ hεβ in
/-- Pointwise fixed-point map `τ̃ : Es → Eu` solving
`τ̃ x = A_u⁻¹ (τ (A_cs x + N₁(x, τ̃ x)) - N₂(x, τ̃ x))`. -/
noncomputable def centerStableGraphFun (τ : boundedUnstableGraphSet Eu Es γ) (x : Es) : Eu :=
  (contractingWith_centerStableStepMap Acs Au N hAu hN hβ hεβ τ x).fixedPoint
    (centerStableStepMap Acs Au N τ.val x)

/-- Fixed-point equation satisfied by `Dynamics.centerStableGraphFun`. -/
theorem centerStableGraphFun_eq (τ : boundedUnstableGraphSet Eu Es γ) (x : Es) :
    centerStableGraphFun Acs Au N hAu hN hβ hεβ τ x =
      Au.symm (τ.val (Acs x + (N (x, centerStableGraphFun Acs Au N hAu hN hβ hεβ τ x)).1) -
        (N (x, centerStableGraphFun Acs Au N hAu hN hβ hεβ τ x)).2) :=
  (contractingWith_centerStableStepMap Acs Au N hAu hN hβ hεβ τ x).fixedPoint_isFixedPt.symm

/-- Graph-invariance relation for `Dynamics.centerStableGraphFun`:
`A_u (τ̃ x) + N₂(x, τ̃ x) = τ(A_cs x + N₁(x, τ̃ x))`. -/
theorem apply_centerStableGraphFun (τ : boundedUnstableGraphSet Eu Es γ) (x : Es) :
    Au (centerStableGraphFun Acs Au N hAu hN hβ hεβ τ x) +
      (N (x, centerStableGraphFun Acs Au N hAu hN hβ hεβ τ x)).2 =
      τ.val (Acs x + (N (x, centerStableGraphFun Acs Au N hAu hN hβ hεβ τ x)).1) := by
  have hfp := congr_arg Au (centerStableGraphFun_eq Acs Au N hAu hN hβ hεβ τ x)
  rw [Au.apply_symm_apply] at hfp
  exact (eq_add_of_sub_eq hfp.symm).symm

/-- Uniform sup-norm bound on `Dynamics.centerStableGraphFun`. -/
theorem norm_centerStableGraphFun_le (τ : boundedUnstableGraphSet Eu Es γ) (x : Es) :
    ‖centerStableGraphFun Acs Au N hAu hN hβ hεβ τ x‖ ≤ β⁻¹ * (‖τ.val‖ + ‖N‖) := by
  rw [centerStableGraphFun_eq]
  refine ((Au.symm : Eu →L[ℝ] Eu).le_opNorm _).trans (mul_le_mul hAu ?_ (norm_nonneg _)
    (inv_nonneg.mpr hβ.le))
  exact (norm_sub_le _ _).trans (add_le_add (τ.val.norm_coe_le_norm _)
    ((norm_snd_le _).trans (N.norm_coe_le_norm _)))

/-- `Dynamics.centerStableGraphFun` preserves the `γ`-Lipschitz constant when `γ ≤ 1` and
`γ * α + (1 + γ) * ε ≤ γ * β`. -/
theorem lipschitzWith_centerStableGraphFun {α : ℝ} (hAcs : ‖Acs‖ ≤ α) (hγ1 : (γ : ℝ) ≤ 1)
    (hcone : (γ : ℝ) * α + (1 + (γ : ℝ)) * (ε : ℝ) ≤ (γ : ℝ) * β)
    (τ : boundedUnstableGraphSet Eu Es γ) :
    LipschitzWith γ (centerStableGraphFun Acs Au N hAu hN hβ hεβ τ) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x₁ x₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  set y₁ : Eu := centerStableGraphFun Acs Au N hAu hN hβ hεβ τ x₁
  set y₂ : Eu := centerStableGraphFun Acs Au N hAu hN hβ hεβ τ x₂
  have h1 : Au y₁ + (N (x₁, y₁)).2 = τ.val (Acs x₁ + (N (x₁, y₁)).1) :=
    apply_centerStableGraphFun Acs Au N hAu hN hβ hεβ τ x₁
  have h2 : Au y₂ + (N (x₂, y₂)).2 = τ.val (Acs x₂ + (N (x₂, y₂)).1) :=
    apply_centerStableGraphFun Acs Au N hAu hN hβ hεβ τ x₂
  have hAu_eq : Au (y₁ - y₂) =
      (τ.val (Acs x₁ + (N (x₁, y₁)).1) - τ.val (Acs x₂ + (N (x₂, y₂)).1)) -
        ((N (x₁, y₁)).2 - (N (x₂, y₂)).2) := by
    rw [map_sub, ← h1, ← h2]
    abel
  have hdist : dist (x₁, y₁) (x₂, y₂) = max ‖x₁ - x₂‖ ‖y₁ - y₂‖ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  have hN1 : ‖(N (x₁, y₁)).1 - (N (x₂, y₂)).1‖ ≤ (ε : ℝ) * max ‖x₁ - x₂‖ ‖y₁ - y₂‖ :=
    (norm_fst_le (N (x₁, y₁) - N (x₂, y₂))).trans
      ((dist_eq_norm (N (x₁, y₁)) _ ▸ hN.dist_le_mul (x₁, y₁) (x₂, y₂)).trans_eq (by rw [hdist]))
  have hN2 : ‖(N (x₁, y₁)).2 - (N (x₂, y₂)).2‖ ≤ (ε : ℝ) * max ‖x₁ - x₂‖ ‖y₁ - y₂‖ :=
    (norm_snd_le (N (x₁, y₁) - N (x₂, y₂))).trans
      ((dist_eq_norm (N (x₁, y₁)) _ ▸ hN.dist_le_mul (x₁, y₁) (x₂, y₂)).trans_eq (by rw [hdist]))
  have hAcs_le : ‖Acs (x₁ - x₂)‖ ≤ α * ‖x₁ - x₂‖ :=
    (Acs.le_opNorm (x₁ - x₂)).trans (mul_le_mul_of_nonneg_right hAcs (norm_nonneg _))
  have hx' : ‖(Acs x₁ + (N (x₁, y₁)).1) - (Acs x₂ + (N (x₂, y₂)).1)‖ ≤
      α * ‖x₁ - x₂‖ + (ε : ℝ) * max ‖x₁ - x₂‖ ‖y₁ - y₂‖ := by
    have hsplit : (Acs x₁ + (N (x₁, y₁)).1) - (Acs x₂ + (N (x₂, y₂)).1) =
        Acs (x₁ - x₂) + ((N (x₁, y₁)).1 - (N (x₂, y₂)).1) := by
      rw [map_sub]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hAcs_le hN1)
  have hτ_le : ‖τ.val (Acs x₁ + (N (x₁, y₁)).1) - τ.val (Acs x₂ + (N (x₂, y₂)).1)‖ ≤
      (γ : ℝ) * (α * ‖x₁ - x₂‖ + (ε : ℝ) * max ‖x₁ - x₂‖ ‖y₁ - y₂‖) := by
    have hle : ‖τ.val (Acs x₁ + (N (x₁, y₁)).1) - τ.val (Acs x₂ + (N (x₂, y₂)).1)‖ ≤
        (γ : ℝ) * ‖(Acs x₁ + (N (x₁, y₁)).1) - (Acs x₂ + (N (x₂, y₂)).1)‖ := by
      simpa only [dist_eq_norm] using τ.property.dist_le_mul _ _
    exact hle.trans (mul_le_mul_of_nonneg_left hx' γ.coe_nonneg)
  have hβ_le : β * ‖y₁ - y₂‖ ≤
      (γ : ℝ) * α * ‖x₁ - x₂‖ + (1 + (γ : ℝ)) * (ε : ℝ) * max ‖x₁ - x₂‖ ‖y₁ - y₂‖ := by
    calc
      β * ‖y₁ - y₂‖ ≤ ‖Au (y₁ - y₂)‖ := mul_norm_le_apply_of_norm_symm_le hβ hAu (y₁ - y₂)
      _ ≤ ‖τ.val (Acs x₁ + (N (x₁, y₁)).1) - τ.val (Acs x₂ + (N (x₂, y₂)).1)‖ +
            ‖(N (x₁, y₁)).2 - (N (x₂, y₂)).2‖ := by
          rw [hAu_eq]; exact norm_sub_le _ _
      _ ≤ (γ : ℝ) * (α * ‖x₁ - x₂‖ + (ε : ℝ) * max ‖x₁ - x₂‖ ‖y₁ - y₂‖) +
            (ε : ℝ) * max ‖x₁ - x₂‖ ‖y₁ - y₂‖ := add_le_add hτ_le hN2
      _ = (γ : ℝ) * α * ‖x₁ - x₂‖ + (1 + (γ : ℝ)) * (ε : ℝ) * max ‖x₁ - x₂‖ ‖y₁ - y₂‖ := by ring
  rcases le_total ‖y₁ - y₂‖ ‖x₁ - x₂‖ with hle | hle
  · rw [max_eq_left hle] at hβ_le
    have hmul : β * ‖y₁ - y₂‖ ≤ β * ((γ : ℝ) * ‖x₁ - x₂‖) := by
      calc
        β * ‖y₁ - y₂‖ ≤ ((γ : ℝ) * α + (1 + (γ : ℝ)) * (ε : ℝ)) * ‖x₁ - x₂‖ := by
          linarith
        _ ≤ ((γ : ℝ) * β) * ‖x₁ - x₂‖ :=
          mul_le_mul_of_nonneg_right hcone (norm_nonneg _)
        _ = β * ((γ : ℝ) * ‖x₁ - x₂‖) := by ring
    exact le_of_mul_le_mul_left hmul hβ
  · rw [max_eq_right hle] at hβ_le
    have hμ_pos : 0 < β - (1 + (γ : ℝ)) * (ε : ℝ) := sub_pos.mpr hεβ
    have hγα_le : (γ : ℝ) * α ≤ (γ : ℝ) * (β - (1 + (γ : ℝ)) * (ε : ℝ)) := by
      have h1 : (γ : ℝ) * ((1 + (γ : ℝ)) * (ε : ℝ)) ≤ 1 * ((1 + (γ : ℝ)) * (ε : ℝ)) :=
        mul_le_mul_of_nonneg_right hγ1 (by positivity)
      linarith
    have hmul : (β - (1 + (γ : ℝ)) * (ε : ℝ)) * ‖y₁ - y₂‖ ≤
        (β - (1 + (γ : ℝ)) * (ε : ℝ)) * ((γ : ℝ) * ‖x₁ - x₂‖) := by
      calc
        (β - (1 + (γ : ℝ)) * (ε : ℝ)) * ‖y₁ - y₂‖ ≤ ((γ : ℝ) * α) * ‖x₁ - x₂‖ := by linarith
        _ ≤ ((γ : ℝ) * (β - (1 + (γ : ℝ)) * (ε : ℝ))) * ‖x₁ - x₂‖ :=
          mul_le_mul_of_nonneg_right hγα_le (norm_nonneg _)
        _ = (β - (1 + (γ : ℝ)) * (ε : ℝ)) * ((γ : ℝ) * ‖x₁ - x₂‖) := by ring
    exact le_of_mul_le_mul_left hmul hμ_pos

end StepFixedPoint

section GraphTransformOperator

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
  (Acs : Es →L[ℝ] Es) (Au : Eu ≃L[ℝ] Eu) (N : (Es × Eu) →ᵇ (Es × Eu))
  {α β : ℝ} {ε γ : ℝ≥0}
  (hAcs : ‖Acs‖ ≤ α) (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹) (hN : LipschitzWith ε ⇑N)
  (hγ1 : (γ : ℝ) ≤ 1) (hβ : 0 < β) (hεβ : (1 + (γ : ℝ)) * (ε : ℝ) < β)
  (hcone : (γ : ℝ) * α + (1 + (γ : ℝ)) * (ε : ℝ) ≤ (γ : ℝ) * β)

include hAcs hAu hN hγ1 hβ hεβ hcone

/-- The center-stable Hadamard graph transform on `Dynamics.boundedUnstableGraphSet Eu Es γ`. -/
@[expose] noncomputable def centerStableHadamardTransform
    (τ : boundedUnstableGraphSet Eu Es γ) : boundedUnstableGraphSet Eu Es γ :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (centerStableGraphFun Acs Au N hAu hN hβ hεβ τ)
      (lipschitzWith_centerStableGraphFun Acs Au N hAu hN hβ hεβ hAcs hγ1 hcone τ).continuous
      (β⁻¹ * (‖τ.val‖ + ‖N‖))
      (norm_centerStableGraphFun_le Acs Au N hAu hN hβ hεβ τ),
    lipschitzWith_centerStableGraphFun Acs Au N hAu hN hβ hεβ hAcs hγ1 hcone τ⟩

/-- Definitional expansion of `Dynamics.centerStableHadamardTransform`. -/
lemma centerStableHadamardTransform_def (τ : boundedUnstableGraphSet Eu Es γ) :
    centerStableHadamardTransform Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone τ =
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup
          (centerStableGraphFun Acs Au N hAu hN hβ hεβ τ)
          (lipschitzWith_centerStableGraphFun Acs Au N hAu hN hβ hεβ hAcs hγ1 hcone τ).continuous
          (β⁻¹ * (‖τ.val‖ + ‖N‖))
          (norm_centerStableGraphFun_le Acs Au N hAu hN hβ hεβ τ),
        lipschitzWith_centerStableGraphFun Acs Au N hAu hN hβ hεβ hAcs hγ1 hcone τ⟩ := rfl

@[simp, grind =]
lemma centerStableHadamardTransform_apply (τ : boundedUnstableGraphSet Eu Es γ) (x : Es) :
    (centerStableHadamardTransform Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone τ).val x =
      centerStableGraphFun Acs Au N hAu hN hβ hεβ τ x := rfl

/-- Sup-norm contraction estimate for `Dynamics.centerStableHadamardTransform`. -/
theorem norm_centerStableHadamardTransform_sub_le
    (τ₁ τ₂ : boundedUnstableGraphSet Eu Es γ) :
    ‖(centerStableHadamardTransform Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone τ₁ : Es →ᵇ Eu) -
        (centerStableHadamardTransform Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone τ₂ : Es →ᵇ Eu)‖ ≤
      (β - (1 + (γ : ℝ)) * (ε : ℝ))⁻¹ * ‖(τ₁ : Es →ᵇ Eu) - (τ₂ : Es →ᵇ Eu)‖ := by
  have hμ_pos : 0 < β - (1 + (γ : ℝ)) * (ε : ℝ) := sub_pos.mpr hεβ
  refine BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun x ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, centerStableHadamardTransform_apply,
    centerStableHadamardTransform_apply]
  set y₁ : Eu := centerStableGraphFun Acs Au N hAu hN hβ hεβ τ₁ x
  set y₂ : Eu := centerStableGraphFun Acs Au N hAu hN hβ hεβ τ₂ x
  have h1 : Au y₁ + (N (x, y₁)).2 = τ₁.val (Acs x + (N (x, y₁)).1) :=
    apply_centerStableGraphFun Acs Au N hAu hN hβ hεβ τ₁ x
  have h2 : Au y₂ + (N (x, y₂)).2 = τ₂.val (Acs x + (N (x, y₂)).1) :=
    apply_centerStableGraphFun Acs Au N hAu hN hβ hεβ τ₂ x
  have hAu_eq : Au (y₁ - y₂) =
      (τ₁.val (Acs x + (N (x, y₁)).1) - τ₁.val (Acs x + (N (x, y₂)).1)) +
        (τ₁.val (Acs x + (N (x, y₂)).1) - τ₂.val (Acs x + (N (x, y₂)).1)) -
        ((N (x, y₁)).2 - (N (x, y₂)).2) := by
    rw [map_sub, ← h1, ← h2]
    abel
  have hdist_xy : dist (x, y₁) (x, y₂) = ‖y₁ - y₂‖ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
  have hN1 : ‖(N (x, y₁)).1 - (N (x, y₂)).1‖ ≤ (ε : ℝ) * ‖y₁ - y₂‖ :=
    (norm_fst_le (N (x, y₁) - N (x, y₂))).trans
      ((dist_eq_norm (N (x, y₁)) _ ▸ hN.dist_le_mul (x, y₁) (x, y₂)).trans_eq (by rw [hdist_xy]))
  have hN2 : ‖(N (x, y₁)).2 - (N (x, y₂)).2‖ ≤ (ε : ℝ) * ‖y₁ - y₂‖ :=
    (norm_snd_le (N (x, y₁) - N (x, y₂))).trans
      ((dist_eq_norm (N (x, y₁)) _ ▸ hN.dist_le_mul (x, y₁) (x, y₂)).trans_eq (by rw [hdist_xy]))
  have hτ₁_le : ‖τ₁.val (Acs x + (N (x, y₁)).1) - τ₁.val (Acs x + (N (x, y₂)).1)‖ ≤
      (γ : ℝ) * ((ε : ℝ) * ‖y₁ - y₂‖) := by
    have hle : ‖τ₁.val (Acs x + (N (x, y₁)).1) - τ₁.val (Acs x + (N (x, y₂)).1)‖ ≤
        (γ : ℝ) * ‖(Acs x + (N (x, y₁)).1) - (Acs x + (N (x, y₂)).1)‖ := by
      simpa only [dist_eq_norm] using τ₁.property.dist_le_mul _ _
    have hx' : ‖(Acs x + (N (x, y₁)).1) - (Acs x + (N (x, y₂)).1)‖ ≤ (ε : ℝ) * ‖y₁ - y₂‖ := by
      simpa only [add_sub_add_left_eq_sub] using hN1
    exact hle.trans (mul_le_mul_of_nonneg_left hx' γ.coe_nonneg)
  have hτ₁₂_le : ‖τ₁.val (Acs x + (N (x, y₂)).1) - τ₂.val (Acs x + (N (x, y₂)).1)‖ ≤
      ‖(τ₁ : Es →ᵇ Eu) - (τ₂ : Es →ᵇ Eu)‖ :=
    (τ₁.val - τ₂.val).norm_coe_le_norm (Acs x + (N (x, y₂)).1)
  have hβ_le : β * ‖y₁ - y₂‖ ≤
      (1 + (γ : ℝ)) * (ε : ℝ) * ‖y₁ - y₂‖ + ‖(τ₁ : Es →ᵇ Eu) - (τ₂ : Es →ᵇ Eu)‖ := by
    calc
      β * ‖y₁ - y₂‖ ≤ ‖Au (y₁ - y₂)‖ := mul_norm_le_apply_of_norm_symm_le hβ hAu (y₁ - y₂)
      _ ≤ ‖τ₁.val (Acs x + (N (x, y₁)).1) - τ₁.val (Acs x + (N (x, y₂)).1)‖ +
            ‖τ₁.val (Acs x + (N (x, y₂)).1) - τ₂.val (Acs x + (N (x, y₂)).1)‖ +
            ‖(N (x, y₁)).2 - (N (x, y₂)).2‖ := by
          rw [hAu_eq]
          exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (γ : ℝ) * ((ε : ℝ) * ‖y₁ - y₂‖) + ‖(τ₁ : Es →ᵇ Eu) - (τ₂ : Es →ᵇ Eu)‖ +
            (ε : ℝ) * ‖y₁ - y₂‖ := add_le_add (add_le_add hτ₁_le hτ₁₂_le) hN2
      _ = (1 + (γ : ℝ)) * (ε : ℝ) * ‖y₁ - y₂‖ + ‖(τ₁ : Es →ᵇ Eu) - (τ₂ : Es →ᵇ Eu)‖ := by ring
  have hsub_le : (β - (1 + (γ : ℝ)) * (ε : ℝ)) * ‖y₁ - y₂‖ ≤
      ‖(τ₁ : Es →ᵇ Eu) - (τ₂ : Es →ᵇ Eu)‖ := by linarith
  exact (le_inv_mul_iff₀ hμ_pos).mpr hsub_le

/-- `Dynamics.centerStableHadamardTransform` is a `(β - (1 + γ) * ε)⁻¹`-contraction on
`Dynamics.boundedUnstableGraphSet Eu Es γ` whenever `1 < β - (1 + γ) * ε`. -/
theorem contractingWith_centerStableHadamardTransform
    (hμ : 1 < β - (1 + (γ : ℝ)) * (ε : ℝ)) :
    ContractingWith (Real.toNNReal ((β - (1 + (γ : ℝ)) * (ε : ℝ))⁻¹))
      (centerStableHadamardTransform Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone) := by
  have hμ_pos : 0 < β - (1 + (γ : ℝ)) * (ε : ℝ) := zero_lt_one.trans hμ
  have hK_lt : (Real.toNNReal ((β - (1 + (γ : ℝ)) * (ε : ℝ))⁻¹) : ℝ) < 1 := by
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hμ_pos.le)]
    exact inv_lt_one_of_one_lt₀ hμ
  refine ⟨NNReal.coe_lt_coe.mp hK_lt, lipschitzWith_iff_dist_le_mul.mpr fun τ₁ τ₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hμ_pos.le)]
  change dist (centerStableHadamardTransform Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone τ₁ : Es →ᵇ Eu)
      (centerStableHadamardTransform Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone τ₂ : Es →ᵇ Eu) ≤
    (β - (1 + (γ : ℝ)) * (ε : ℝ))⁻¹ * dist (τ₁ : Es →ᵇ Eu) (τ₂ : Es →ᵇ Eu)
  simpa only [dist_eq_norm] using
    norm_centerStableHadamardTransform_sub_le Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone τ₁ τ₂

end GraphTransformOperator

section CenterStableFixedPoint

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
  (Acs : Es →L[ℝ] Es) (Au : Eu ≃L[ℝ] Eu) (N : (Es × Eu) →ᵇ (Es × Eu))
  {α β : ℝ} {ε γ : ℝ≥0}
  (hAcs : ‖Acs‖ ≤ α) (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹) (hN : LipschitzWith ε ⇑N)
  (hγ1 : (γ : ℝ) ≤ 1) (hβ : 0 < β) (hεβ : (1 + (γ : ℝ)) * (ε : ℝ) < β)
  (hcone : (γ : ℝ) * α + (1 + (γ : ℝ)) * (ε : ℝ) ≤ (γ : ℝ) * β)
  (hμ : 1 < β - (1 + (γ : ℝ)) * (ε : ℝ))

include hAcs hAu hN hγ1 hβ hεβ hcone hμ

/-- Unique fixed point `τ_* ∈ boundedUnstableGraphSet Eu Es γ` of
`Dynamics.centerStableHadamardTransform`. -/
@[expose] noncomputable def centerStableHadamardFixedPt : Es →ᵇ Eu :=
  ((contractingWith_centerStableHadamardTransform
    Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ).fixedPoint
    (centerStableHadamardTransform Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone)).val

/-- Definitional expansion of `Dynamics.centerStableHadamardFixedPt`. -/
lemma centerStableHadamardFixedPt_def :
    centerStableHadamardFixedPt Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ =
      ((contractingWith_centerStableHadamardTransform
        Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ).fixedPoint
        (centerStableHadamardTransform Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone)).val := rfl

lemma centerStableHadamardFixedPt_mem :
    centerStableHadamardFixedPt Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ ∈
      boundedUnstableGraphSet Eu Es γ :=
  ((contractingWith_centerStableHadamardTransform
    Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ).fixedPoint
    (centerStableHadamardTransform Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone)).property

@[simp]
lemma centerStableHadamardTransform_fixedPt :
    centerStableHadamardTransform Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone
      ⟨centerStableHadamardFixedPt Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ,
        centerStableHadamardFixedPt_mem Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ⟩ =
      ⟨centerStableHadamardFixedPt Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ,
        centerStableHadamardFixedPt_mem Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ⟩ :=
  (contractingWith_centerStableHadamardTransform
    Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ).fixedPoint_isFixedPt

/-- Forward invariance of `stableLipGraph τ_*` under `blockPerturbedMap Acs Au (⇑N)`. -/
theorem blockPerturbedMap_mem_stableLipGraph_fixedPt (x : Es) :
    blockPerturbedMap Acs Au ⇑N
      (x, centerStableHadamardFixedPt Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ x) ∈
      stableLipGraph ⇑(centerStableHadamardFixedPt Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ) := by
  let τ_sub : boundedUnstableGraphSet Eu Es γ :=
    ⟨centerStableHadamardFixedPt Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ,
      centerStableHadamardFixedPt_mem Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ⟩
  have hfp_x : τ_sub.val x = centerStableGraphFun Acs Au N hAu hN hβ hεβ τ_sub x := by
    have hfp := congr_arg (fun s : boundedUnstableGraphSet Eu Es γ ↦ s.val x)
      (centerStableHadamardTransform_fixedPt Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ)
    exact hfp.symm
  have hrel := apply_centerStableGraphFun Acs Au N hAu hN hβ hεβ τ_sub x
  rw [← hfp_x] at hrel
  rw [mem_stableLipGraph_iff, blockPerturbedMap_apply]
  exact hrel

/-- **Global forward-orbit characterization of the center-stable graph**: every forward orbit
`u : ℕ → Es × Eu` of `blockPerturbedMap Acs Au (⇑N)` whose `Eu`-component is bounded stays on
`stableLipGraph τ_*` for all `n : ℕ`. -/
theorem mem_stableLipGraph_fixedPt_of_bdd_orbit {u : ℕ → Es × Eu} {B : ℝ}
    (hbdd : ∀ n : ℕ, ‖(u n).2‖ ≤ B)
    (horbit : ∀ n : ℕ, blockPerturbedMap Acs Au ⇑N (u n) = u (n + 1)) (n : ℕ) :
    u n ∈ stableLipGraph
      ⇑(centerStableHadamardFixedPt Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ) := by
  let τ : Es →ᵇ Eu := centerStableHadamardFixedPt Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ
  have hτ_lip : LipschitzWith γ ⇑τ :=
    centerStableHadamardFixedPt_mem Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ
  have hinv : ∀ x : Es, blockPerturbedMap Acs Au ⇑N (x, τ x) ∈ stableLipGraph ⇑τ :=
    blockPerturbedMap_mem_stableLipGraph_fixedPt Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ
  let μ_rate : ℝ := β - (1 + (γ : ℝ)) * (ε : ℝ)
  have hμ_pos : 0 < μ_rate := zero_lt_one.trans hμ
  have hstep : ∀ k : ℕ, μ_rate * ‖(u k).2 - τ (u k).1‖ ≤ ‖(u (k + 1)).2 - τ (u (k + 1)).1‖ := by
    intro k
    have hk_eq := horbit k
    have hx_next : (u (k + 1)).1 = Acs (u k).1 + (N (u k)).1 := by
      simpa only [blockPerturbedMap_apply] using (congr_arg Prod.fst hk_eq).symm
    have hy_next : (u (k + 1)).2 = Au (u k).2 + (N (u k)).2 := by
      simpa only [blockPerturbedMap_apply] using (congr_arg Prod.snd hk_eq).symm
    have hτ_eq : Au (τ (u k).1) + (N ((u k).1, τ (u k).1)).2 =
        τ (Acs (u k).1 + (N ((u k).1, τ (u k).1)).1) := by
      simpa only [mem_stableLipGraph_iff, blockPerturbedMap_apply] using hinv (u k).1
    have hAu_eq : Au ((u k).2 - τ (u k).1) =
        ((u (k + 1)).2 - τ (u (k + 1)).1) +
          (τ (u (k + 1)).1 - τ (Acs (u k).1 + (N ((u k).1, τ (u k).1)).1)) -
          ((N (u k)).2 - (N ((u k).1, τ (u k).1)).2) := by
      rw [map_sub, hy_next, ← hτ_eq]
      abel
    have hdist_u : dist (u k) ((u k).1, τ (u k).1) = ‖(u k).2 - τ (u k).1‖ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
    have hN1 : ‖(N (u k)).1 - (N ((u k).1, τ (u k).1)).1‖ ≤ (ε : ℝ) * ‖(u k).2 - τ (u k).1‖ :=
      (norm_fst_le (N (u k) - N ((u k).1, τ (u k).1))).trans
        ((dist_eq_norm (N (u k)) _ ▸ hN.dist_le_mul (u k) ((u k).1, τ (u k).1)).trans_eq
          (by rw [hdist_u]))
    have hN2 : ‖(N (u k)).2 - (N ((u k).1, τ (u k).1)).2‖ ≤ (ε : ℝ) * ‖(u k).2 - τ (u k).1‖ :=
      (norm_snd_le (N (u k) - N ((u k).1, τ (u k).1))).trans
        ((dist_eq_norm (N (u k)) _ ▸ hN.dist_le_mul (u k) ((u k).1, τ (u k).1)).trans_eq
          (by rw [hdist_u]))
    have hτ_diff :
        ‖τ (u (k + 1)).1 - τ (Acs (u k).1 + (N ((u k).1, τ (u k).1)).1)‖ ≤
          (γ : ℝ) * ((ε : ℝ) * ‖(u k).2 - τ (u k).1‖) := by
      have hle : ‖τ (u (k + 1)).1 - τ (Acs (u k).1 + (N ((u k).1, τ (u k).1)).1)‖ ≤
          (γ : ℝ) * ‖(u (k + 1)).1 - (Acs (u k).1 + (N ((u k).1, τ (u k).1)).1)‖ := by
        simpa only [dist_eq_norm] using hτ_lip.dist_le_mul _ _
      have hx' : ‖(u (k + 1)).1 - (Acs (u k).1 + (N ((u k).1, τ (u k).1)).1)‖ ≤
          (ε : ℝ) * ‖(u k).2 - τ (u k).1‖ := by
        rw [hx_next, add_sub_add_left_eq_sub]
        exact hN1
      exact hle.trans (mul_le_mul_of_nonneg_left hx' γ.coe_nonneg)
    have hβ_le : β * ‖(u k).2 - τ (u k).1‖ ≤
        ‖(u (k + 1)).2 - τ (u (k + 1)).1‖ + (1 + (γ : ℝ)) * (ε : ℝ) * ‖(u k).2 - τ (u k).1‖ := by
      calc
        β * ‖(u k).2 - τ (u k).1‖ ≤ ‖Au ((u k).2 - τ (u k).1)‖ :=
          mul_norm_le_apply_of_norm_symm_le hβ hAu ((u k).2 - τ (u k).1)
        _ ≤ ‖(u (k + 1)).2 - τ (u (k + 1)).1‖ +
              ‖τ (u (k + 1)).1 - τ (Acs (u k).1 + (N ((u k).1, τ (u k).1)).1)‖ +
              ‖(N (u k)).2 - (N ((u k).1, τ (u k).1)).2‖ := by
            rw [hAu_eq]
            exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖(u (k + 1)).2 - τ (u (k + 1)).1‖ + (γ : ℝ) * ((ε : ℝ) * ‖(u k).2 - τ (u k).1‖) +
              (ε : ℝ) * ‖(u k).2 - τ (u k).1‖ := add_le_add (add_le_add le_rfl hτ_diff) hN2
        _ = ‖(u (k + 1)).2 - τ (u (k + 1)).1‖ +
              (1 + (γ : ℝ)) * (ε : ℝ) * ‖(u k).2 - τ (u k).1‖ := by ring
    dsimp only [μ_rate]
    linarith
  let M : ℝ := max (B + ‖τ‖) 0
  have hiter : ∀ m : ℕ, ‖(u n).2 - τ (u n).1‖ ≤ (μ_rate⁻¹) ^ m * M := by
    intro m
    have h_ind : ∀ j : ℕ, ‖(u n).2 - τ (u n).1‖ ≤
        (μ_rate⁻¹) ^ j * ‖(u (n + j)).2 - τ (u (n + j)).1‖ := by
      intro j
      induction j with
      | zero => simp
      | succ l ihl =>
        have hstep_l := (le_inv_mul_iff₀ hμ_pos).mpr (hstep (n + l))
        calc
          ‖(u n).2 - τ (u n).1‖ ≤ (μ_rate⁻¹) ^ l * ‖(u (n + l)).2 - τ (u (n + l)).1‖ := ihl
          _ ≤ (μ_rate⁻¹) ^ l * (μ_rate⁻¹ * ‖(u (n + l + 1)).2 - τ (u (n + l + 1)).1‖) :=
              mul_le_mul_of_nonneg_left hstep_l (pow_nonneg (inv_nonneg.mpr hμ_pos.le) l)
          _ = (μ_rate⁻¹) ^ (l + 1) * ‖(u (n + (l + 1))).2 - τ (u (n + (l + 1))).1‖ := by
              rw [pow_succ, mul_assoc, Nat.add_assoc]
    exact (h_ind m).trans (mul_le_mul_of_nonneg_left
      (((norm_sub_le _ _).trans (add_le_add (hbdd _) (τ.norm_coe_le_norm _))).trans
        (le_max_left _ _))
      (pow_nonneg (inv_nonneg.mpr hμ_pos.le) m))
  have htend : Filter.Tendsto (fun m : ℕ ↦ (μ_rate⁻¹) ^ m * M) Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hμ_pos.le)
        (inv_lt_one_of_one_lt₀ hμ)).mul_const M
  have hle0 : ‖(u n).2 - τ (u n).1‖ ≤ 0 :=
    ge_of_tendsto' htend hiter
  rw [mem_stableLipGraph_iff]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- Origin-fixing of `Dynamics.centerStableHadamardFixedPt`: if `N (0, 0) = (0, 0)`, then
`τ_* 0 = 0`. -/
theorem centerStableHadamardFixedPt_zero_of_map_zero (hN0 : N (0, 0) = (0, 0)) :
    centerStableHadamardFixedPt Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ 0 = 0 := by
  have horbit : ∀ n : ℕ, blockPerturbedMap Acs Au ⇑N ((0 : Es × Eu)) = (0 : Es × Eu) := fun _ ↦ by
    rw [blockPerturbedMap_apply, show (0 : Es × Eu) = (0, 0) from rfl, hN0]
    ext <;> simp
  have hmem := mem_stableLipGraph_fixedPt_of_bdd_orbit Acs Au N hAcs hAu hN hγ1 hβ hεβ hcone hμ
    (u := fun _ ↦ (0 : Es × Eu)) (B := 0) (fun _ ↦ by simp) horbit 0
  rw [mem_stableLipGraph_iff] at hmem
  exact hmem.symm

end CenterStableFixedPoint

section LocalCenterStableGraph

private lemma approximates_zero_on_closedBall' {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {N : E → F}
    (hN : HasStrictFDerivAt N (0 : E →L[ℝ] F) 0) {η : ℝ≥0} (hη : 0 < η) :
    ∃ r > 0, LipschitzOnWith η N (closedBall 0 r) := by
  obtain ⟨s, hs_nhds, hs_app⟩ := hN.approximates_deriv_on_nhds (Or.inr hη)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  refine ⟨r₁ / 2, half_pos hr₁, ?_⟩
  have hsub : closedBall (0 : E) (r₁ / 2) ⊆ s :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hr₁_sub
  simpa using (hs_app.mono_set hsub).lipschitzOnWith

private lemma hasStrictFDerivAt_conj_zero' {E Es Eu : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
    {F : E → E} {p : E} (Φ : (Es × Eu) ≃L[ℝ] E) {A : (Es × Eu) →L[ℝ] (Es × Eu)}
    (hFp : F p = p)
    (hFD : HasStrictFDerivAt F
      ((Φ : (Es × Eu) →L[ℝ] E).comp (A.comp (Φ.symm : E →L[ℝ] Es × Eu))) p) :
    HasStrictFDerivAt (fun z : Es × Eu ↦ Φ.symm (F (p + Φ z) - p)) A (0 : Es × Eu) := by
  have h1 : HasStrictFDerivAt (fun z : Es × Eu ↦ p + (Φ : (Es × Eu) →L[ℝ] E) z)
      (Φ : (Es × Eu) →L[ℝ] E) (0 : Es × Eu) :=
    (Φ : (Es × Eu) →L[ℝ] E).hasStrictFDerivAt.const_add p
  have hFD' : HasStrictFDerivAt F
      ((Φ : (Es × Eu) →L[ℝ] E).comp (A.comp (Φ.symm : E →L[ℝ] Es × Eu))) (p + Φ 0) := by
    simpa only [map_zero, add_zero] using hFD
  have h2 : HasStrictFDerivAt (fun w : E ↦ (Φ.symm : E →L[ℝ] Es × Eu) (w - p))
      (Φ.symm : E →L[ℝ] Es × Eu) (F (p + Φ 0)) := by
    have hpt : F (p + Φ 0) = p := by simp [hFp]
    rw [hpt]
    exact (Φ.symm : E →L[ℝ] Es × Eu).hasStrictFDerivAt.comp p ((hasStrictFDerivAt_id p).sub_const p)
  have hcomp := h2.comp (0 : Es × Eu) (hFD'.comp (0 : Es × Eu) h1)
  have hlin : ((Φ.symm : E →L[ℝ] Es × Eu).comp
      (((Φ : (Es × Eu) →L[ℝ] E).comp (A.comp (Φ.symm : E →L[ℝ] Es × Eu))).comp
        (Φ : (Es × Eu) →L[ℝ] E))) = A := by
    ext x <;> simp
  rw [← hlin]
  exact hcomp

private lemma exists_localCenterStableGraph_of_split_aux
    {E Es Eu : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
    {F : E → E} {p : E} (Φ : (Es × Eu) ≃L[ℝ] E) {Acs : Es →L[ℝ] Es} {Au : Eu ≃L[ℝ] Eu}
    {α β : ℝ} (hFp : F p = p)
    (hFD : HasStrictFDerivAt F
      ((Φ : (Es × Eu) →L[ℝ] E).comp
        ((Acs.prodMap (Au : Eu →L[ℝ] Eu)).comp (Φ.symm : E →L[ℝ] Es × Eu))) p)
    (hαβ : α < β) (hβ1 : 1 < β)
    (hAcs : ‖Acs‖ ≤ α) (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹) :
    ∃ (r : ℝ) (τ : Es → Eu),
      0 < r ∧ τ 0 = 0 ∧ (∃ K : ℝ≥0, LipschitzWith K τ) ∧
        (∀ u : ℕ → E, (∀ n, u n ∈ closedBall p r) → (∀ n, F (u n) = u (n + 1)) →
          ∀ n, Φ.symm (u n - p) ∈ stableLipGraph τ) := by
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ1
  let F₀ : Es × Eu → Es × Eu := fun z ↦ Φ.symm (F (p + Φ z) - p)
  have hF₀0 : F₀ 0 = 0 := by simp [F₀, hFp]
  have hF₀D : HasStrictFDerivAt F₀ (Acs.prodMap (Au : Eu →L[ℝ] Eu)) (0 : Es × Eu) :=
    hasStrictFDerivAt_conj_zero' Φ hFp hFD
  let N₀ : Es × Eu → Es × Eu := F₀ - ⇑(Acs.prodMap (Au : Eu →L[ℝ] Eu))
  have hN₀0 : N₀ 0 = 0 := by
    change F₀ 0 - (Acs (0 : Es), Au (0 : Eu)) = 0
    simp [hF₀0]
  have hN₀D : HasStrictFDerivAt N₀ (0 : (Es × Eu) →L[ℝ] (Es × Eu)) 0 := by
    simpa only [sub_self] using hF₀D.sub (Acs.prodMap (Au : Eu →L[ℝ] Eu)).hasStrictFDerivAt
  let η₀_real : ℝ := min (min (β / 8) ((β - α) / 8)) ((β - 1) / 8)
  have hη₀_pos : 0 < η₀_real := by
    refine lt_min (lt_min ?_ ?_) ?_ <;> linarith
  let η₀ : ℝ≥0 := ⟨η₀_real, hη₀_pos.le⟩
  have hη₀_nn : (0 : ℝ≥0) < η₀ := NNReal.coe_lt_coe.mp hη₀_pos
  obtain ⟨r₁, hr₁_pos, hN₀_lip⟩ := approximates_zero_on_closedBall' hN₀D hη₀_nn
  let Nb : (Es × Eu) →ᵇ (Es × Eu) := radialCutoffBcf N₀ r₁ hr₁_pos.le hN₀0 hN₀_lip
  let ε₀ : ℝ≥0 := 2 * η₀
  have hNb_lip : LipschitzWith ε₀ ⇑Nb := lipschitzWith_radialCutoffBcf N₀ r₁ hr₁_pos.le hN₀0 hN₀_lip
  have hε₀_coe : (ε₀ : ℝ) = 2 * η₀_real := by
    rw [NNReal.coe_mul, NNReal.coe_two]; rfl
  have h2ε₀_le1 : 2 * (ε₀ : ℝ) ≤ β / 2 := by
    have hle : η₀_real ≤ β / 8 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have h2ε₀_le2 : 2 * (ε₀ : ℝ) ≤ (β - α) / 2 := by
    have hle : η₀_real ≤ (β - α) / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h2ε₀_le3 : 2 * (ε₀ : ℝ) ≤ (β - 1) / 2 := by
    have hle : η₀_real ≤ (β - 1) / 8 := min_le_right _ _
    linarith
  have hεβ : (1 + ((1 : ℝ≥0) : ℝ)) * (ε₀ : ℝ) < β := by
    simp only [NNReal.coe_one]; linarith
  have hcone : ((1 : ℝ≥0) : ℝ) * α + (1 + ((1 : ℝ≥0) : ℝ)) * (ε₀ : ℝ) ≤
      ((1 : ℝ≥0) : ℝ) * β := by
    simp only [NNReal.coe_one]; linarith
  have hμ : 1 < β - (1 + ((1 : ℝ≥0) : ℝ)) * (ε₀ : ℝ) := by
    simp only [NNReal.coe_one]; linarith
  let τ_bcf : Es →ᵇ Eu :=
    centerStableHadamardFixedPt Acs Au Nb hAcs hAu hNb_lip (by norm_num) hβ_pos hεβ hcone hμ
  have hNb0 : Nb (0, 0) = (0, 0) := radialCutoffBcf_zero N₀ r₁ hr₁_pos.le hN₀0 hN₀_lip
  have hτ0 : τ_bcf 0 = 0 :=
    centerStableHadamardFixedPt_zero_of_map_zero Acs Au Nb hAcs hAu hNb_lip (by norm_num)
      hβ_pos hεβ hcone hμ hNb0
  have hτ_lip : LipschitzWith 1 ⇑τ_bcf :=
    centerStableHadamardFixedPt_mem Acs Au Nb hAcs hAu hNb_lip (by norm_num) hβ_pos hεβ hcone hμ
  let C_Φ : ℝ := max ‖(Φ.symm : E →L[ℝ] Es × Eu)‖ 1
  have hC_pos : 0 < C_Φ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r : ℝ := r₁ / C_Φ
  have hr_pos : 0 < r := div_pos hr₁_pos hC_pos
  refine ⟨r, ⇑τ_bcf, hr_pos, hτ0, ⟨1, hτ_lip⟩, fun u hu_ball hu_step n ↦ ?_⟩
  let v : ℕ → Es × Eu := fun k ↦ Φ.symm (u k - p)
  have hv_ball : ∀ k : ℕ, ‖v k‖ ≤ r₁ := fun k ↦ by
    have hk : ‖u k - p‖ ≤ r := by simpa only [dist_eq_norm] using mem_closedBall.mp (hu_ball k)
    calc
      ‖Φ.symm (u k - p)‖ ≤ ‖(Φ.symm : E →L[ℝ] Es × Eu)‖ * ‖u k - p‖ :=
        (Φ.symm : E →L[ℝ] Es × Eu).le_opNorm _
      _ ≤ C_Φ * r := mul_le_mul (le_max_left _ _) hk (norm_nonneg _) hC_pos.le
      _ = r₁ := mul_div_cancel₀ r₁ hC_pos.ne'
  have hv_bdd : ∀ k : ℕ, ‖(v k).2‖ ≤ r₁ := fun k ↦ (norm_snd_le (v k)).trans (hv_ball k)
  have hv_orbit : ∀ k : ℕ, blockPerturbedMap Acs Au ⇑Nb (v k) = v (k + 1) := fun k ↦ by
    have hcut : Nb (v k) = N₀ (v k) :=
      radialCutoffBcf_eq_self N₀ r₁ hr₁_pos.le hN₀0 hN₀_lip (hv_ball k)
    have hF_eq : F₀ (v k) = v (k + 1) := by
      dsimp only [F₀, v]
      rw [Φ.apply_symm_apply, add_sub_cancel, hu_step k]
    rw [blockPerturbedMap_apply, hcut]
    ext <;> simp [N₀, Pi.sub_apply, hF_eq]
  exact mem_stableLipGraph_fixedPt_of_bdd_orbit Acs Au Nb hAcs hAu hNb_lip (by norm_num)
    hβ_pos hεβ hcone hμ hv_bdd hv_orbit n

universe u

private lemma exists_localCenterStableGraph_of_conj_aux
    {E Es Eu : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
    {F : E → E} {A : E →L[ℝ] E} {p : E} (Φ : (Es × Eu) ≃L[ℝ] E)
    (Acs : Es →L[ℝ] Es) (Au : Eu ≃L[ℝ] Eu) {α β : ℝ}
    (hFp : F p = p) (hFD : HasStrictFDerivAt F (NormedSpace.exp ((1 : ℝ) • A)) p)
    (hαβ : α < β) (hβ1 : 1 < β)
    (hAcs : ‖Acs‖ ≤ α) (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹)
    (hconj : ∀ z : Es × Eu, NormedSpace.exp ((1 : ℝ) • A) (Φ z) = Φ (Acs z.1, Au z.2)) :
    ∃ (r : ℝ) (τ : Es → Eu),
      0 < r ∧ τ 0 = 0 ∧ (∃ K : ℝ≥0, LipschitzWith K τ) ∧
        (∀ u : ℕ → E, (∀ n, u n ∈ closedBall p r) → (∀ n, F (u n) = u (n + 1)) →
          ∀ n, Φ.symm (u n - p) ∈ stableLipGraph τ) := by
  have hexp_conj : NormedSpace.exp ((1 : ℝ) • A) =
      (Φ : (Es × Eu) →L[ℝ] E).comp
        ((Acs.prodMap (Au : Eu →L[ℝ] Eu)).comp (Φ.symm : E →L[ℝ] Es × Eu)) := by
    ext v
    have hv := hconj (Φ.symm v)
    rw [Φ.apply_symm_apply] at hv
    exact hv
  exact exists_localCenterStableGraph_of_split_aux Φ hFp (hexp_conj ▸ hFD)
    hαβ hβ1 hAcs hAu

/-- **Local center-stable invariant Lipschitz graph theorem**: for any map `F : E → E` on a
finite-dimensional real normed space fixing `p` with
`HasStrictFDerivAt F (NormedSpace.exp (1 • A)) p` where `A` has a complex charpoly root `z` with
`0 < z.re`, there exist `r > 0`, finite-dimensional spaces `Es, Eu` (`Nontrivial Eu`), a
topological linear isomorphism `Φ : (Es × Eu) ≃L[ℝ] E`, and a Lipschitz map `τ : Es → Eu`
(`τ 0 = 0`) such that every forward orbit `u : ℕ → E` staying in `closedBall p r` satisfies
`Φ.symm (u n - p) ∈ Dynamics.stableLipGraph τ` for all `n` (in particular
`Φ.symm (u 0 - p) ∈ Dynamics.stableLipGraph τ`). -/
theorem exists_localCenterStableGraph_of_hasStrictFDerivAt_exp
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {A : E →L[ℝ] E} {p : E}
    (hFp : F p = p)
    (hFD : HasStrictFDerivAt F (NormedSpace.exp ((1 : ℝ) • A)) p)
    (hpos : ∃ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ∃ (Es Eu : Type u) (_ : NormedAddCommGroup Es) (_ : NormedSpace ℝ Es)
      (_ : CompleteSpace Es) (_ : FiniteDimensional ℝ Es)
      (_ : NormedAddCommGroup Eu) (_ : NormedSpace ℝ Eu)
      (_ : CompleteSpace Eu) (_ : FiniteDimensional ℝ Eu) (_ : Nontrivial Eu)
      (r : ℝ) (Φ : (Es × Eu) ≃L[ℝ] E) (τ : Es → Eu),
      0 < r ∧ τ 0 = 0 ∧ (∃ K : ℝ≥0, LipschitzWith K τ) ∧
        (∀ u : ℕ → E, (∀ n, u n ∈ closedBall p r) → (∀ n, F (u n) = u (n + 1)) →
          ∀ n, Φ.symm (u n - p) ∈ stableLipGraph τ) := by
  obtain ⟨Es, Eu, instNACGs, instNSs, hCs, hFDs, instNACGu, instNSu, hCu, hFDu, hEu_nontriv,
    Φ, Acs, Au, α, β, _hα_nonneg, hαβ, hβ1, hAcs, hAu, hconj⟩ :=
    exists_centerStable_adapted_spaces A hpos
  obtain ⟨r, τ, hr, hτ0, hτ_lip, horbit⟩ :=
    @exists_localCenterStableGraph_of_conj_aux E Es Eu _ _ instNACGs instNSs
      instNACGu instNSu hCu F A p Φ Acs Au α β
      hFp hFD hαβ hβ1 hAcs hAu hconj
  exact ⟨Es, Eu, instNACGs, instNSs, hCs, hFDs, instNACGu, instNSu, hCu, hFDu, hEu_nontriv,
    r, Φ, τ, hr, hτ0, hτ_lip, horbit⟩

end LocalCenterStableGraph

end CenterStableGraphTransform

end Dynamics
