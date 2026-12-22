/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.PSeries
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# Weighted Bochner Sequence Space Isometries, Density, and Duality

This module extends the positively weighted sequence space `SequenceSpace.WeightedLp p w hw B`
(`ℓ^p_w(ι, B)`) with weighted scalar norm-profile maps, coordinate-scaling linear isometric
equivalences onto unweighted Bochner spaces `lp (fun _ : ι ↦ B) p`, unconditional coordinate
series expansions, contractive inclusions and density across exponents `1 ≤ p ≤ q ≤ ∞`, and
weighted scalar and Bochner Hölder duality `(ℓ^q_w(ι, B))* ≃ₗᵢ[𝕜] ℓ^p_{w⁻¹}(ι, B*)` for `q ≠ ∞`.

## Main declarations

* `SequenceSpace.WeightedLp.memℓp_weighted`, `SequenceSpace.WeightedLp.toNormLp`,
  `SequenceSpace.WeightedLp.toUnitNormLp`, `SequenceSpace.WeightedLp.sum_rpow_le_norm_rpow`,
  `SequenceSpace.WeightedLp.norm_le_of_forall_sum_le`,
  `SequenceSpace.WeightedLp.uniformContinuous_coe`: 1-Lipschitz weighted norm profiles, partial-sum
  bounds, and uniform coordinate continuity.
* `SequenceSpace.WeightedLp.linearIsometryEquiv`,
  `SequenceSpace.WeightedLp.rclikeLinearIsometryEquiv`: coordinate-scaling isometric equivalences
  `WeightedLp p w hw B ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ B) p`.
* `SequenceSpace.WeightedLp.norm_sum_single`,
  `SequenceSpace.WeightedLp.ofMemℓp_finsupp_sum_single`,
  `SequenceSpace.WeightedLp.hasSum_single`: finite-sum norm identity, finite-support decomposition,
  and unconditional coordinate series for `p ≠ ∞`.
* `SequenceSpace.WeightedLp.inclusionCLM`,
  `SequenceSpace.WeightedLp.denseRange_inclusionCLM_of_le`,
  `SequenceSpace.WeightedLp.denseRange_inclusionCLM_one`,
  `SequenceSpace.WeightedLp.dense_span_single`, `SequenceSpace.WeightedLp.dense_finSupport`:
  contractive embeddings across exponents `p ≤ q` and density for `p ≠ ∞`.
* `SequenceSpace.WeightedLp.dualPairing`, `SequenceSpace.WeightedLp.dualEquiv`,
  `SequenceSpace.WeightedLp.bochnerDualPairing`, `SequenceSpace.WeightedLp.bochnerDualEquiv`:
  weighted Hölder pairings and isometric continuous duals in both scalar and Bochner settings.
* `SequenceSpace.WeightedLp.polyWeight_witness_nontrivial_and_norm_single`,
  `SequenceSpace.WeightedLp.polyWeight_strict_inclusion_one_two`,
  `SequenceSpace.WeightedLp.polyWeight_not_hasSum_single_top`: concrete polynomial-weight
  separation and sharpness witnesses.

## References

* Lukas Köhldorfer, Peter Balazs, *Wiener pairs of Banach algebras of operator-valued matrices*,
  arXiv:2407.16416 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal BigOperators

namespace SequenceSpace

namespace WeightedLp

/-! ### 1. Weighted Norm Profiles, Partial-Sum Bounds, and Coordinate Continuity -/

section NormProfile

variable {p : ℝ≥0∞} {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}
  {B : Type*} [NormedAddCommGroup B]

/-- Coercion of `WeightedLp.ofMemℓp f hf` equals `f`. -/
@[simp, grind =]
theorem coe_ofMemℓp (f : ι → B) (hf : Memℓp (fun i ↦ w i * ‖f i‖) p) :
    ⇑(ofMemℓp (hw := hw) f hf) = f := by
  ext i; exact ofMemℓp_apply f hf i

/-- On an empty index type, every element of `WeightedLp p w hw B` is zero. -/
theorem eq_zero' [IsEmpty ι] (f : WeightedLp p w hw B) : f = 0 :=
  ext fun i ↦ isEmptyElim i

/-- The weighted coordinate-norm profile `i ↦ w i * ‖f i‖` viewed in `lp (fun _ : ι ↦ ℝ) p`. -/
def toNormLp (f : WeightedLp p w hw B) : lp (fun _ : ι ↦ ℝ) p :=
  lp.toNorm f.toLp

@[simp, grind =]
theorem toNormLp_apply (f : WeightedLp p w hw B) (i : ι) :
    toNormLp f i = w i * ‖f i‖ := by
  rw [toNormLp]
  exact ScaledNorm.norm_def (f.toLp i)

/-- The `ℓ^p` norm of `toNormLp f` equals `‖f‖`. -/
theorem norm_toNormLp (f : WeightedLp p w hw B) : ‖toNormLp f‖ = ‖f‖ := by
  rw [toNormLp]
  exact lp.norm_toNorm

/-- Every `f : WeightedLp p w hw B` has weighted coordinate norms in `Memℓp · p`. -/
theorem memℓp_weighted (f : WeightedLp p w hw B) :
    Memℓp (fun i ↦ w i * ‖f i‖) p := by
  have h := lp.memℓp (toNormLp f)
  rwa [show (⇑(toNormLp f) : ι → ℝ) = fun i ↦ w i * ‖f i‖ from funext (toNormLp_apply f)] at h

/-- Norm of `0 : WeightedLp p w hw B` for arbitrary `p : ℝ≥0∞`. -/
@[simp]
theorem norm_zero' : ‖(0 : WeightedLp p w hw B)‖ = 0 := by
  have h : toNormLp (0 : WeightedLp p w hw B) = 0 := lp.ext <| funext fun i ↦ by
    simp [toNormLp_apply]
  rw [← norm_toNormLp, h, lp.norm_zero]

/-- Norm of `-f` in `WeightedLp p w hw B` for arbitrary `p : ℝ≥0∞`. -/
@[simp]
theorem norm_neg' (f : WeightedLp p w hw B) : ‖-f‖ = ‖f‖ := by
  have h : toNormLp (-f) = toNormLp f := lp.ext <| funext fun i ↦ by
    simp [toNormLp_apply]
  rw [← norm_toNormLp, ← norm_toNormLp, h]

/-- A weighted sequence has norm zero iff it is zero, for every `p : ℝ≥0∞`. -/
theorem norm_eq_zero_iff {f : WeightedLp p w hw B} : ‖f‖ = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact norm_zero'⟩
  rw [← norm_toNormLp, lp.norm_eq_zero_iff] at h
  ext i
  have hi : w i * ‖f i‖ = 0 := by
    simpa only [toNormLp_apply, FunLike.coe_zero, Pi.zero_apply] using
      congrFun (congrArg (⇑) h) i
  exact norm_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hw i).ne')

/-- The `p.toReal`-th power of `‖f‖` equals `∑' i, (w i * ‖f i‖) ^ p.toReal` when `0 < p.toReal`. -/
theorem norm_rpow_eq_tsum (hp : 0 < p.toReal) (f : WeightedLp p w hw B) :
    ‖f‖ ^ p.toReal = ∑' i, (w i * ‖f i‖) ^ p.toReal :=
  (hasSum_mul_norm_rpow hp f).tsum_eq.symm

/-- When `ι` is nonempty, `‖f‖` for `f : WeightedLp ∞ w hw B` is the least upper bound of
`{w i * ‖f i‖ : i : ι}`. -/
theorem isLUB_norm [Nonempty ι] (f : WeightedLp ∞ w hw B) :
    IsLUB (Set.range fun i ↦ w i * ‖f i‖) ‖f‖ := by
  rw [← norm_toNormLp]
  have hfun : (fun i ↦ w i * ‖f i‖) = fun i ↦ ‖toNormLp f i‖ := by
    ext i
    rw [toNormLp_apply, Real.norm_of_nonneg (mul_nonneg (hw i).le (norm_nonneg _))]
  rw [hfun]
  exact lp.isLUB_norm (toNormLp f)

/-- Finite partial-sum bound `∑ i ∈ s, (w i * ‖f i‖) ^ p.toReal ≤ ‖f‖ ^ p.toReal`. -/
theorem sum_rpow_le_norm_rpow (hp : 0 < p.toReal) (f : WeightedLp p w hw B) (s : Finset ι) :
    ∑ i ∈ s, (w i * ‖f i‖) ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
  have hle := lp.sum_rpow_le_norm_rpow hp (toNormLp f) s
  rw [norm_toNormLp] at hle
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).le.trans hle
  rw [toNormLp_apply, Real.norm_of_nonneg (mul_nonneg (hw i).le (norm_nonneg _))]

/-- Upper bound for `‖f‖` in `WeightedLp p w hw B` from finite partial-sum bounds. -/
theorem norm_le_of_forall_sum_le (hp : 0 < p.toReal) {C : ℝ} (hC : 0 ≤ C)
    {f : WeightedLp p w hw B}
    (hf : ∀ s : Finset ι, ∑ i ∈ s, (w i * ‖f i‖) ^ p.toReal ≤ C ^ p.toReal) : ‖f‖ ≤ C := by
  rw [← norm_toNormLp]
  refine lp.norm_le_of_forall_sum_le hp hC fun s ↦ ?_
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le (hf s)
  rw [toNormLp_apply, Real.norm_of_nonneg (mul_nonneg (hw i).le (norm_nonneg _))]

/-- The weighted norm profile `i ↦ w i * ‖f i‖` viewed in unit-weighted
`WeightedLp p (fun _ ↦ 1) _ ℝ`. -/
def toUnitNormLp (f : WeightedLp p w hw B) :
    WeightedLp p (fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ℝ :=
  ofMemℓp (fun i ↦ w i * ‖f i‖) (by
    simpa only [one_mul, Real.norm_of_nonneg (mul_nonneg (hw _).le (norm_nonneg _))] using
      f.memℓp_weighted)

@[simp, grind =]
theorem toUnitNormLp_apply (f : WeightedLp p w hw B) (i : ι) :
    toUnitNormLp f i = w i * ‖f i‖ := by
  rw [toUnitNormLp, ofMemℓp_apply]

/-- `toUnitNormLp` preserves the norm. -/
theorem norm_toUnitNormLp (f : WeightedLp p w hw B) : ‖toUnitNormLp f‖ = ‖f‖ := by
  rw [← norm_toNormLp, ← norm_toNormLp f]
  congr 1
  refine lp.ext <| funext fun i ↦ ?_
  rw [toNormLp_apply, toUnitNormLp_apply, toNormLp_apply, one_mul,
    Real.norm_of_nonneg (mul_nonneg (hw i).le (norm_nonneg _))]

variable [Fact (1 ≤ p)]

/-- `toNormLp` is 1-Lipschitz on `WeightedLp p w hw B`. -/
theorem lipschitzWith_one_toNormLp :
    LipschitzWith 1 (toNormLp : WeightedLp p w hw B → lp (fun _ : ι ↦ ℝ) p) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [← norm_toNormLp (f - g)]
  refine lp.norm_mono hp fun i ↦ ?_
  simp only [FunLike.coe_sub, Pi.sub_apply, toNormLp_apply, sub_apply, Real.norm_eq_abs, ← mul_sub,
    abs_mul, abs_of_pos (hw i), abs_norm]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (f i) (g i)) (hw i).le

/-- `toNormLp` is continuous on `WeightedLp p w hw B`. -/
theorem continuous_toNormLp :
    Continuous (toNormLp : WeightedLp p w hw B → lp (fun _ : ι ↦ ℝ) p) :=
  lipschitzWith_one_toNormLp.continuous

/-- `toUnitNormLp` is 1-Lipschitz on `WeightedLp p w hw B`. -/
theorem lipschitzWith_one_toUnitNormLp :
    LipschitzWith 1 (toUnitNormLp : WeightedLp p w hw B →
      WeightedLp p (fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [← norm_toNormLp (toUnitNormLp f - toUnitNormLp g), ← norm_toNormLp (f - g)]
  refine lp.norm_mono hp fun i ↦ ?_
  simp only [toNormLp_apply, sub_apply, toUnitNormLp_apply, one_mul, Real.norm_eq_abs,
    abs_abs, ← mul_sub, abs_mul, abs_of_pos (hw i), abs_norm]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (f i) (g i)) (hw i).le

/-- `toUnitNormLp` is continuous on `WeightedLp p w hw B`. -/
theorem continuous_toUnitNormLp :
    Continuous (toUnitNormLp : WeightedLp p w hw B →
      WeightedLp p (fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ℝ) :=
  lipschitzWith_one_toUnitNormLp.continuous

/-- The coordinate coercion `WeightedLp p w hw B → (ι → B)` is uniformly continuous. -/
theorem uniformContinuous_coe :
    UniformContinuous (fun f : WeightedLp p w hw B ↦ (f : ι → B)) := by
  refine uniformContinuous_pi.2 fun i ↦ ?_
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let K : ℝ≥0 := ⟨(w i)⁻¹, by positivity [hw i]⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun f g ↦ ?_).uniformContinuous
  change dist (f i) (g i) ≤ (w i)⁻¹ * dist f g
  rw [dist_eq_norm, dist_eq_norm, ← sub_apply, inv_mul_eq_div]
  exact norm_apply_le_div hp (f - g) i

end NormProfile

/-! ### 2. Coordinate-Scaling Isometric Equivalences onto Unweighted Bochner `lp` -/

section LinearIsometry

variable {ι : Type*}

/-- Characterization of weighted `ℓ^p` membership via real-scaled vectors `w i • f i`. -/
theorem memℓp_smul_iff {p : ℝ≥0∞} {w : ι → ℝ} (hw : ∀ i, 0 < w i) {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ι → B} :
    Memℓp (fun i ↦ w i • f i) p ↔ Memℓp (fun i ↦ w i * ‖f i‖) p := by
  have hnorm : (fun i ↦ ‖w i • f i‖) = fun i ↦ ‖w i * ‖f i‖‖ := by
    ext i
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hw i),
      abs_of_nonneg (mul_nonneg (hw i).le (norm_nonneg _))]
  rw [← memℓp_norm_iff, hnorm, memℓp_norm_iff]

/-- Canonical `𝕜`-linear isometric equivalence `WeightedLp p w hw B ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ B) p`
given by `(e f) i = w i • f i` and `(e.symm g) i = (w i)⁻¹ • g i`. -/
def linearIsometryEquiv (𝕜 : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (B : Type*) [NormedAddCommGroup B] [NormedField 𝕜] [NormedSpace 𝕜 B] [NormedSpace ℝ B]
    [SMulCommClass ℝ 𝕜 B] :
    WeightedLp p w hw B ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ B) p where
  toFun f := ⟨fun i ↦ w i • f i, (memℓp_smul_iff hw).mpr f.memℓp_weighted⟩
  invFun g := ofMemℓp (fun i ↦ (w i)⁻¹ • g i) (by
    have hfun : (fun i ↦ w i * ‖(w i)⁻¹ • g i‖) = fun i ↦ ‖g i‖ := by
      ext i
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw i)), ← mul_assoc,
        mul_inv_cancel₀ (hw i).ne', one_mul]
    rw [hfun]
    exact (lp.memℓp g).norm)
  left_inv f := ext fun i ↦ by
    rw [ofMemℓp_apply]
    exact inv_smul_smul₀ (hw i).ne' (f i)
  right_inv g := lp.ext <| funext fun i ↦ by
    change w i • ofMemℓp (hw := hw) _ _ i = g i
    rw [ofMemℓp_apply]
    exact smul_inv_smul₀ (hw i).ne' (g i)
  map_add' f g := lp.ext <| funext fun i ↦ by
    simp only [lp.coe_mk, add_apply, FunLike.coe_add, Pi.add_apply, smul_add]
  map_smul' c f := lp.ext <| funext fun i ↦ by
    simp only [lp.coe_mk, smul_apply, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply,
      smul_comm (w i) c]
  norm_map' f := by
    change ‖(⟨fun i ↦ w i • f i, _⟩ : lp (fun _ : ι ↦ B) p)‖ = ‖f‖
    rw [← lp.norm_toNorm, ← norm_toNormLp]
    congr 1
    refine lp.ext <| funext fun i ↦ ?_
    dsimp [lp.toNorm]
    rw [toNormLp_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (hw i)]

@[simp, grind =]
theorem linearIsometryEquiv_apply (𝕜 : Type*) {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ι → ℝ}
    {hw : ∀ i, 0 < w i} {B : Type*} [NormedAddCommGroup B] [NormedField 𝕜] [NormedSpace 𝕜 B]
    [NormedSpace ℝ B] [SMulCommClass ℝ 𝕜 B] (f : WeightedLp p w hw B) (i : ι) :
    linearIsometryEquiv 𝕜 p w hw B f i = w i • f i := by
  rw [linearIsometryEquiv]; rfl

@[simp, grind =]
theorem linearIsometryEquiv_symm_apply (𝕜 : Type*) {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ι → ℝ}
    {hw : ∀ i, 0 < w i} {B : Type*} [NormedAddCommGroup B] [NormedField 𝕜] [NormedSpace 𝕜 B]
    [NormedSpace ℝ B] [SMulCommClass ℝ 𝕜 B] (g : lp (fun _ : ι ↦ B) p) (i : ι) :
    (linearIsometryEquiv 𝕜 p w hw B).symm g i = (w i)⁻¹ • g i := by
  rw [linearIsometryEquiv]; rfl

/-- Canonical `𝕜`-linear isometric equivalence `WeightedLp p w hw B ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ B) p`
over any `RCLike` scalar field `𝕜` (without requiring a separate `[NormedSpace ℝ B]` instance). -/
def rclikeLinearIsometryEquiv (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : Type*) [NormedAddCommGroup B] [NormedSpace 𝕜 B] :
    WeightedLp p w hw B ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ B) p where
  toFun f := ⟨fun i ↦ ((w i : ℝ) : 𝕜) • f i, by
    change Memℓp (fun i ↦ ((w i : ℝ) : 𝕜) • f i) p
    have hnorm : (fun i ↦ ‖((w i : ℝ) : 𝕜) • f i‖) = fun i ↦ ‖w i * ‖f i‖‖ := by
      ext i
      rw [norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs, abs_of_pos (hw i),
        abs_of_nonneg (mul_nonneg (hw i).le (norm_nonneg _))]
    rw [← memℓp_norm_iff, hnorm, memℓp_norm_iff]
    exact f.memℓp_weighted⟩
  invFun g := ofMemℓp (fun i ↦ ((w i : ℝ) : 𝕜)⁻¹ • g i) (by
    have hfun : (fun i ↦ w i * ‖((w i : ℝ) : 𝕜)⁻¹ • g i‖) = fun i ↦ ‖g i‖ := by
      ext i
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hw i), ← mul_assoc,
        mul_inv_cancel₀ (hw i).ne', one_mul]
    rw [hfun]
    exact (lp.memℓp g).norm)
  left_inv f := ext fun i ↦ by
    rw [ofMemℓp_apply]
    exact inv_smul_smul₀ (RCLike.ofReal_ne_zero.mpr (hw i).ne') (f i)
  right_inv g := lp.ext <| funext fun i ↦ by
    change ((w i : ℝ) : 𝕜) • ofMemℓp (hw := hw) _ _ i = g i
    rw [ofMemℓp_apply]
    exact smul_inv_smul₀ (RCLike.ofReal_ne_zero.mpr (hw i).ne') (g i)
  map_add' f g := lp.ext <| funext fun i ↦ by
    simp only [lp.coe_mk, add_apply, FunLike.coe_add, Pi.add_apply, smul_add]
  map_smul' c f := lp.ext <| funext fun i ↦ by
    simp only [lp.coe_mk, smul_apply, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply,
      smul_smul, mul_comm]
  norm_map' f := by
    change ‖(⟨fun i ↦ ((w i : ℝ) : 𝕜) • f i, _⟩ : lp (fun _ : ι ↦ B) p)‖ = ‖f‖
    rw [← lp.norm_toNorm, ← norm_toNormLp]
    congr 1
    refine lp.ext <| funext fun i ↦ ?_
    dsimp [lp.toNorm]
    rw [toNormLp_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos (hw i)]

@[simp, grind =]
theorem rclikeLinearIsometryEquiv_apply (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : ι → ℝ} {hw : ∀ i, 0 < w i} {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (f : WeightedLp p w hw B) (i : ι) :
    rclikeLinearIsometryEquiv 𝕜 p w hw B f i = ((w i : ℝ) : 𝕜) • f i := by
  rw [rclikeLinearIsometryEquiv]; rfl

@[simp, grind =]
theorem rclikeLinearIsometryEquiv_symm_apply (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : ι → ℝ} {hw : ∀ i, 0 < w i} {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (g : lp (fun _ : ι ↦ B) p) (i : ι) :
    (rclikeLinearIsometryEquiv 𝕜 p w hw B).symm g i = ((w i : ℝ) : 𝕜)⁻¹ • g i := by
  rw [rclikeLinearIsometryEquiv]; rfl

end LinearIsometry

/-! ### 3. Coordinate Vector Algebra and Unconditional Series Expansion -/

section SingleSeries

variable {p : ℝ≥0∞} {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}
  {B : Type*} [NormedAddCommGroup B] [DecidableEq ι]

@[norm_cast]
theorem coe_single (i : ι) (b : B) :
    ⇑(single p i b : WeightedLp p w hw B) = Pi.single i b := by
  ext j; exact single_apply i b j

@[simp]
theorem single_zero (i : ι) : (single p i (0 : B) : WeightedLp p w hw B) = 0 :=
  ext fun j ↦ by simp [single_apply]

@[simp]
theorem single_add (i : ι) (a b : B) :
    (single p i (a + b) : WeightedLp p w hw B) = single p i a + single p i b :=
  ext fun j ↦ by simp only [single_apply, add_apply, Pi.single_add, Pi.add_apply]

@[simp]
theorem single_neg (i : ι) (b : B) :
    (single p i (-b) : WeightedLp p w hw B) = -single p i b :=
  ext fun j ↦ by simp only [single_apply, neg_apply, Pi.single_neg, Pi.neg_apply]

@[simp]
theorem single_sub (i : ι) (a b : B) :
    (single p i (a - b) : WeightedLp p w hw B) = single p i a - single p i b :=
  ext fun j ↦ by simp only [single_apply, sub_apply, Pi.single_sub, Pi.sub_apply]

@[simp]
theorem single_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 B]
    (i : ι) (c : 𝕜) (b : B) :
    (single p i (c • b) : WeightedLp p w hw B) = c • single p i b :=
  ext fun j ↦ by simp only [single_apply, smul_apply, Pi.single_smul, Pi.smul_apply]

/-- Finite-sum norm formula for coordinate vectors in `WeightedLp p w hw B` when `0 < p.toReal`. -/
theorem norm_sum_single (hp : 0 < p.toReal) (f : ι → B) (s : Finset ι) :
    ‖∑ i ∈ s, (single p i (f i) : WeightedLp p w hw B)‖ ^ p.toReal =
      ∑ i ∈ s, (w i * ‖f i‖) ^ p.toReal := by
  have h : toNormLp (∑ i ∈ s, (single p i (f i) : WeightedLp p w hw B)) =
      ∑ i ∈ s, lp.single p i (w i * ‖f i‖) := by
    refine lp.ext <| funext fun j ↦ ?_
    rw [toNormLp_apply, sum_apply, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [single_apply, lp.single_apply, Pi.single_apply, Finset.sum_ite_eq]
    split_ifs <;> simp
  rw [← norm_toNormLp, h, lp.norm_sum_single hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (hw i).le (norm_nonneg _))]

/-- Decomposition of a finitely supported sequence in `WeightedLp` as a finite sum of `single`s. -/
theorem ofMemℓp_finsupp_sum_single (f : ι →₀ B) (hf : Memℓp (fun i ↦ w i * ‖f i‖) p) :
    (ofMemℓp (hw := hw) (⇑f) hf : WeightedLp p w hw B) =
      ∑ i ∈ f.support, single p i (f i) := by
  ext j
  rw [ofMemℓp_apply, sum_apply]
  simp_rw [single_apply, Pi.single_apply, Finset.sum_ite_eq]
  by_cases hj : j ∈ f.support
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, Finsupp.notMem_support_iff.mp hj]

/-- Unconditional coordinate expansion in `WeightedLp p w hw B` for `1 ≤ p < ∞`. -/
theorem hasSum_single [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : WeightedLp p w hw B) :
    HasSum (fun i ↦ single p i (f i)) f := by
  have hsum := lp.hasSum_single hp (toNormLp f)
  rw [HasSum, Metric.tendsto_nhds] at hsum ⊢
  intro ε hε
  refine (hsum ε hε).mono fun s hs ↦ ?_
  rw [dist_eq_norm, ← norm_toNormLp]
  have hdiff : toNormLp ((∑ i ∈ s, single p i (f i)) - f) =
      toNormLp f - ∑ i ∈ s, lp.single p i (toNormLp f i) := by
    refine lp.ext <| funext fun j ↦ ?_
    rw [toNormLp_apply, sub_apply, sum_apply, FunLike.coe_sub, FunLike.coe_sum,
      Pi.sub_apply, Finset.sum_apply, toNormLp_apply]
    simp_rw [single_apply, lp.single_apply, Pi.single_apply, Finset.sum_ite_eq]
    by_cases hj : j ∈ s <;> simp [hj]
  rw [hdiff, ← dist_eq_norm, dist_comm]
  exact hs

end SingleSeries

/-! ### 4. Contractive Exponent Inclusions and Density -/

section InclusionAndDensity

variable {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i} {B : Type*} [NormedAddCommGroup B]
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Contractive continuous linear inclusion `WeightedLp p w hw B →L[𝕜] WeightedLp q w hw B`
for `p ≤ q`. -/
def inclusionCLM (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 B] (hpq : p ≤ q) :
    WeightedLp p w hw B →L[𝕜] WeightedLp q w hw B :=
  LinearMap.mkContinuous
    { toFun f := ofMemℓp (⇑f) (f.memℓp_weighted.of_exponent_ge hpq)
      map_add' _ _ := ext fun _ ↦ rfl
      map_smul' _ _ := ext fun _ ↦ rfl }
    1
    fun f ↦ by
      rw [one_mul]
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      rw [← norm_toNormLp, ← norm_toNormLp f]
      exact lp.norm_le_norm_of_exponent_le hp0 hpq fun i ↦ by simp [toNormLp_apply]

@[simp, grind =]
theorem inclusionCLM_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 B] (hpq : p ≤ q)
    (f : WeightedLp p w hw B) (i : ι) :
    inclusionCLM 𝕜 hpq f i = f i := by
  rw [inclusionCLM]; rfl

/-- Pointwise norm bound `‖inclusionCLM 𝕜 hpq f‖ ≤ ‖f‖`. -/
theorem norm_inclusionCLM_apply_le (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 B]
    (hpq : p ≤ q) (f : WeightedLp p w hw B) :
    ‖inclusionCLM 𝕜 hpq f‖ ≤ ‖f‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [← norm_toNormLp (inclusionCLM 𝕜 hpq f), ← norm_toNormLp f]
  exact lp.norm_le_norm_of_exponent_le hp0 hpq fun i ↦ by
    simp [toNormLp_apply, inclusionCLM_apply]

/-- Operator norm bound `‖inclusionCLM 𝕜 hpq‖ ≤ 1`. -/
theorem norm_inclusionCLM_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 B]
    (hpq : p ≤ q) :
    ‖(inclusionCLM 𝕜 hpq : WeightedLp p w hw B →L[𝕜] WeightedLp q w hw B)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_inclusionCLM_apply_le 𝕜 hpq f).trans_eq (one_mul ‖f‖).symm

/-- `inclusionCLM 𝕜 hpq` is injective. -/
theorem inclusionCLM_injective (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 B] (hpq : p ≤ q) :
    Function.Injective (inclusionCLM 𝕜 hpq : WeightedLp p w hw B →L[𝕜] WeightedLp q w hw B) :=
  fun _ _ h ↦ ext fun i ↦ by simpa [inclusionCLM_apply] using DFunLike.congr_fun h i

/-- Functoriality of `inclusionCLM` under `p ≤ q ≤ r`. -/
theorem inclusionCLM_comp (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 B] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hqr : q ≤ r) :
    (inclusionCLM 𝕜 hqr : WeightedLp q w hw B →L[𝕜] WeightedLp r w hw B).comp
        (inclusionCLM 𝕜 hpq : WeightedLp p w hw B →L[𝕜] WeightedLp q w hw B) =
      inclusionCLM 𝕜 (hpq.trans hqr) :=
  ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, inclusionCLM_apply]

/-- Density of `WeightedLp q w hw B` inside `WeightedLp p w hw B` whenever `1 ≤ q ≤ p < ∞`. -/
theorem denseRange_inclusionCLM_of_le (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 B]
    (hp : p ≠ ∞) (hqp : q ≤ p) :
    DenseRange (inclusionCLM 𝕜 hqp : WeightedLp q w hw B →L[𝕜] WeightedLp p w hw B) := by
  classical
  intro f
  refine mem_closure_of_tendsto (hasSum_single hp f) (Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ i ∈ s, single q i (f i), ext fun j ↦ ?_⟩
  simp only [inclusionCLM_apply, sum_apply, single_apply]

/-- Density of `WeightedLp 1 w hw B` inside `WeightedLp p w hw B` when `1 ≤ p < ∞`. -/
theorem denseRange_inclusionCLM_one (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 B]
    (hp : p ≠ ∞) :
    DenseRange (inclusionCLM 𝕜 (Fact.out : (1 : ℝ≥0∞) ≤ p) :
      WeightedLp 1 w hw B →L[𝕜] WeightedLp p w hw B) :=
  denseRange_inclusionCLM_of_le 𝕜 hp Fact.out

/-- Density of the `𝕜`-linear span of coordinate vectors `single p i b` in `WeightedLp p w hw B`
when `p ≠ ∞`. -/
theorem dense_span_single (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 B] [DecidableEq ι]
    (hp : p ≠ ∞) :
    Dense (Submodule.span 𝕜
      (⋃ i : ι, Set.range (single p (w := w) (hw := hw) (X := B) i)) :
        Set (WeightedLp p w hw B)) := by
  intro f
  refine mem_closure_of_tendsto (hasSum_single hp f) (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span (Set.mem_iUnion.2 ⟨i, f i, rfl⟩)

/-- Density of finitely supported sequences in `WeightedLp p w hw B` when `p ≠ ∞`. -/
theorem dense_finSupport (hp : p ≠ ∞) :
    Dense {f : WeightedLp p w hw B | Set.Finite {i | f i ≠ 0}} := by
  classical
  intro f
  refine mem_closure_of_tendsto (hasSum_single hp f) (Eventually.of_forall fun s ↦ ?_)
  refine s.finite_toSet.subset fun j hj ↦ ?_
  simp only [Set.mem_ofPred_eq, ne_eq, sum_apply, single_apply, Pi.single_apply,
    Finset.sum_ite_eq] at hj
  by_contra hjs
  exact hj (ite_eq_right_iff.mpr fun h ↦ absurd h hjs)

end InclusionAndDensity

/-! ### 5. Weighted Scalar and Bochner Hölder Pairing and Continuous Duals -/

private def precompDualEquiv {𝕜 : Type*} [RCLike 𝕜] {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂] (e : E₁ ≃ₗᵢ[𝕜] E₂) :
    StrongDual 𝕜 E₂ ≃ₗᵢ[𝕜] StrongDual 𝕜 E₁ where
  toFun f := f.comp e.toLinearIsometry.toContinuousLinearMap
  invFun g := g.comp e.symm.toLinearIsometry.toContinuousLinearMap
  left_inv f := ContinuousLinearMap.ext fun _ ↦ by simp
  right_inv g := ContinuousLinearMap.ext fun _ ↦ by simp
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
      simpa [e.norm_map x] using f.le_opNorm (e x)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have h := (f.comp e.toLinearIsometry.toContinuousLinearMap).le_opNorm (e.symm y)
      simpa [e.symm.norm_map y] using h

private lemma exists_le_one_apply_eq {𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] (ψ : StrongDual 𝕜 B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : B, ‖v‖ ≤ 1 ∧ ψ v = ((max (‖ψ‖ - δ) 0 : ℝ) : 𝕜) := by
  set r : ℝ := max (‖ψ‖ - δ) 0
  have hr_nn : 0 ≤ r := le_max_right _ _
  rcases hr_nn.eq_or_lt with hr0 | hr_pos
  · exact ⟨0, by simp, by simp [← hr0]⟩
  · have hsub_pos : 0 < ‖ψ‖ - δ := by
      by_contra! hle
      exact hr_pos.ne' (max_eq_right hle)
    have hr_lt : r < ‖ψ‖ := by
      have hr_eq : r = ‖ψ‖ - δ := max_eq_left hsub_pos.le
      linarith
    have hnot : ¬ ∀ u : B, ‖ψ u‖ ≤ r * ‖u‖ := fun hle ↦
      hr_lt.not_ge (ContinuousLinearMap.opNorm_le_bound ψ hr_nn hle)
    push Not at hnot
    obtain ⟨u, hu⟩ := hnot
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp only [map_zero, norm_zero, mul_zero] at hu
      exact lt_irrefl 0 hu
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let u₁ : B := ((‖u‖⁻¹ : ℝ) : 𝕜) • u
    have hu₁_norm : ‖u₁‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hunorm),
        inv_mul_cancel₀ hunorm.ne']
    have hψu₁_gt : r < ‖ψ u₁‖ := by
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hunorm)]
      exact (lt_inv_mul_iff₀ hunorm).mpr (by simpa [mul_comm] using hu)
    have hψu₁_pos : 0 < ‖ψ u₁‖ := hr_pos.trans hψu₁_gt
    have hψu₁_ne : ψ u₁ ≠ 0 := norm_ne_zero_iff.mp hψu₁_pos.ne'
    refine ⟨(((r : ℝ) : 𝕜) * (ψ u₁)⁻¹) • u₁, ?_, ?_⟩
    · rw [norm_smul, hu₁_norm, mul_one, norm_mul, RCLike.norm_ofReal, abs_of_pos hr_pos,
        norm_inv, ← div_eq_mul_inv]
      exact div_le_one_of_le₀ hψu₁_gt.le hψu₁_pos.le
    · rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hψu₁_ne, mul_one]

private lemma tendsto_finset_sum_real {α : Type*} (s : Finset α) {f : α → ℕ → ℝ} {l : α → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma lpBochnerCoord_sum_rpow_le {ι 𝕜 B : Type*} [DecidableEq ι] [RCLike 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (φ : StrongDual 𝕜 (lp (fun _ : ι ↦ B) q)) (s : Finset ι) :
    ∑ i ∈ s, ‖φ.comp (lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ B) q i)‖ ^ p.toReal ≤
      ‖φ‖ ^ p.toReal := by
  let a : ι → StrongDual 𝕜 B :=
    fun i ↦ φ.comp (lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ B) q i)
  have h1p : 1 < p := lt_of_le_of_ne Fact.out fun h ↦ by
    have hinv := hpq.inv_add_inv_eq_one
    rw [← h, inv_one] at hinv
    rcases eq_or_ne q⁻¹ 0 with hq0 | hq0
    · exact hq (ENNReal.inv_eq_zero.mp hq0)
    · have hgt : (1 : ℝ≥0∞) < 1 + q⁻¹ := by
        simpa using ENNReal.add_lt_add_left ENNReal.one_ne_top (pos_iff_ne_zero.mpr hq0)
      exact hgt.ne' hinv
  have h1q : 1 < q := lt_of_le_of_ne Fact.out fun h ↦ by
    have hinv := hpq.inv_add_inv_eq_one
    rw [← h, inv_one, add_comm] at hinv
    rcases eq_or_ne p⁻¹ 0 with hp0 | hp0
    · exact hp (ENNReal.inv_eq_zero.mp hp0)
    · have hgt : (1 : ℝ≥0∞) < 1 + p⁻¹ := by
        simpa using ENNReal.add_lt_add_left ENNReal.one_ne_top (pos_iff_ne_zero.mpr hp0)
      exact hgt.ne' hinv
  have hp_real : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 h1p
  have hq_real : 1 < q.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq).2 h1q
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real
  have hq_pos : 0 < q.toReal := zero_lt_one.trans hq_real
  have hconj : p.toReal.HolderConjugate q.toReal := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_real, ?_⟩
    have hinv := hpq.inv_add_inv_eq_one
    have hto := congrArg ENNReal.toReal hinv
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (zero_lt_one.trans h1p).ne')
      (ENNReal.inv_ne_top.mpr (zero_lt_one.trans h1q).ne'), ENNReal.toReal_inv,
      ENNReal.toReal_inv, ENNReal.toReal_one] at hto
  have hstep {δ : ℝ} (hδ : 0 < δ) :
      ∑ i ∈ s, (max (‖a i‖ - δ) 0) ^ p.toReal ≤ ‖φ‖ ^ p.toReal := by
    set r : ι → ℝ := fun i ↦ max (‖a i‖ - δ) 0
    have hr_nn (i : ι) : 0 ≤ r i := le_max_right _ _
    choose v hv_norm hv_eq using fun i : ι ↦ exists_le_one_apply_eq (a i) hδ
    let wv : lp (fun _ : ι ↦ B) q :=
      ∑ i ∈ s, lp.single q i ((((r i ^ (p.toReal - 1)) : ℝ) : 𝕜) • v i)
    have hφw : φ wv = ((∑ i ∈ s, r i ^ p.toReal : ℝ) : 𝕜) := by
      simp only [wv, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsingle : φ (lp.single q i ((((r i ^ (p.toReal - 1)) : ℝ) : 𝕜) • v i)) =
          (((r i ^ (p.toReal - 1)) : ℝ) : 𝕜) * a i (v i) := by
        change a i ((((r i ^ (p.toReal - 1)) : ℝ) : 𝕜) • v i) = _
        rw [map_smul, smul_eq_mul]
      rw [hsingle, hv_eq i, ← RCLike.ofReal_mul]
      change (((r i ^ (p.toReal - 1) * r i) : ℝ) : 𝕜) = ((r i ^ p.toReal : ℝ) : 𝕜)
      congr 1
      rcases (hr_nn i).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (sub_pos.mpr hp_real).ne', zero_mul, Real.zero_rpow hp_pos.ne']
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    set S : ℝ := ∑ i ∈ s, r i ^ p.toReal
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hr_nn i) _
    have hw_norm_q : ‖wv‖ ^ q.toReal ≤ S := by
      rw [lp.norm_sum_single hq_pos]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoef_nn : 0 ≤ r i ^ (p.toReal - 1) := Real.rpow_nonneg (hr_nn i) _
      have hvi : ‖((((r i ^ (p.toReal - 1)) : ℝ) : 𝕜) • v i)‖ ≤ r i ^ (p.toReal - 1) := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hcoef_nn]
        exact mul_le_of_le_one_right hcoef_nn (hv_norm i)
      refine (Real.rpow_le_rpow (norm_nonneg _) hvi hq_pos.le).trans_eq ?_
      rw [← Real.rpow_mul (hr_nn i), hconj.sub_one_mul_conj]
    have hw_norm : ‖wv‖ ≤ S ^ (1 / q.toReal) := by
      calc ‖wv‖ = (‖wv‖ ^ q.toReal) ^ (1 / q.toReal) := by
            rw [← Real.rpow_mul (lp.norm_nonneg' wv), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
        _ ≤ S ^ (1 / q.toReal) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (lp.norm_nonneg' wv) _) hw_norm_q
              (one_div_nonneg.mpr hq_pos.le)
    have hS_le : S ≤ ‖φ‖ * S ^ (1 / q.toReal) := by
      calc S = ‖((S : ℝ) : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg hS_nn]
        _ = ‖φ wv‖ := by rw [hφw]
        _ ≤ ‖φ‖ * ‖wv‖ := φ.le_opNorm wv
        _ ≤ ‖φ‖ * S ^ (1 / q.toReal) := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg φ)
    rcases hS_nn.eq_or_lt with hS0 | hS_pos
    · rw [← hS0]; exact Real.rpow_nonneg (norm_nonneg φ) _
    · have hpow_pos : 0 < S ^ (1 / q.toReal) := Real.rpow_pos_of_pos hS_pos _
      have hdiv : S / S ^ (1 / q.toReal) ≤ ‖φ‖ := (div_le_iff₀ hpow_pos).mpr hS_le
      have hexp : S / S ^ (1 / q.toReal) = S ^ (1 / p.toReal) := by
        have hsub := (Real.rpow_sub hS_pos 1 (1 / q.toReal)).symm
        rw [Real.rpow_one] at hsub
        rw [hsub]
        congr 1
        rw [one_div, one_div]
        linarith [hconj.inv_add_inv_eq_one]
      rw [hexp] at hdiv
      calc S = (S ^ (1 / p.toReal)) ^ p.toReal := by
            rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ ‖φ‖ ^ p.toReal :=
            Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) hdiv hp_pos.le
  have htend : Tendsto (fun n : ℕ ↦ ∑ i ∈ s, (max (‖a i‖ - ((n : ℝ) + 1)⁻¹) 0) ^ p.toReal)
      atTop (𝓝 (∑ i ∈ s, ‖a i‖ ^ p.toReal)) := by
    refine tendsto_finset_sum_real s fun i _ ↦ ?_
    have h1 : Tendsto (fun n : ℕ ↦ ‖a i‖ - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (‖a i‖ - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at h1
    have h2 : Tendsto (fun n : ℕ ↦ max (‖a i‖ - ((n : ℝ) + 1)⁻¹) 0) atTop
        (𝓝 (max ‖a i‖ 0)) := h1.max tendsto_const_nhds
    rw [max_eq_left (norm_nonneg (a i))] at h2
    exact (Real.continuous_rpow_const hp_pos.le).tendsto ‖a i‖ |>.comp h2
  exact le_of_tendsto htend (Eventually.of_forall fun n ↦ hstep (by positivity))

private lemma lpBochnerCoord_memℓp {ι 𝕜 B : Type*} [DecidableEq ι] [RCLike 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hq : q ≠ ∞) (φ : StrongDual 𝕜 (lp (fun _ : ι ↦ B) q)) :
    Memℓp (fun i : ι ↦ φ.comp (lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ B) q i)) p := by
  rcases eq_or_ne p ∞ with rfl | hp
  · refine memℓp_infty ⟨‖φ‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun b ↦ ?_
    have hle := φ.le_opNorm (lp.single q i b)
    rwa [lp.norm_single (zero_lt_one.trans_le Fact.out)] at hle
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    refine (memℓp_gen_iff hp_pos).mpr ?_
    exact summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      fun s ↦ lpBochnerCoord_sum_rpow_le hp hq φ s

private lemma lpBochnerCoord_norm_le {ι 𝕜 B : Type*} [DecidableEq ι] [RCLike 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hq : q ≠ ∞) (φ : StrongDual 𝕜 (lp (fun _ : ι ↦ B) q)) :
    ‖(⟨fun i : ι ↦ φ.comp (lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ B) q i),
      lpBochnerCoord_memℓp hq φ⟩ : lp (fun _ : ι ↦ StrongDual 𝕜 B) p)‖ ≤ ‖φ‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · refine lp.norm_le_of_forall_le (norm_nonneg φ) fun i ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun b ↦ ?_
    have hle := φ.le_opNorm (lp.single q i b)
    rwa [lp.norm_single (zero_lt_one.trans_le Fact.out)] at hle
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    exact lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg φ)
      fun s ↦ lpBochnerCoord_sum_rpow_le hp hq φ s

private def lpBochnerPairing (ι 𝕜 B : Type*) [RCLike 𝕜] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    lp (fun _ : ι ↦ StrongDual 𝕜 B) p →L[𝕜] lp (fun _ : ι ↦ B) q →L[𝕜] 𝕜 :=
  lp.dualPairing (𝕜 := 𝕜) p q (fun _ : ι ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 B))
    (K := 1) fun _ ↦ by
      simpa only [NNReal.coe_one] using ContinuousLinearMap.norm_id_le

private lemma lpBochnerPairing_apply {ι 𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (a : lp (fun _ : ι ↦ StrongDual 𝕜 B) p) (x : lp (fun _ : ι ↦ B) q) :
    lpBochnerPairing ι 𝕜 B p q a x = ∑' i, a i (x i) := by
  rw [lpBochnerPairing, lp.dualPairing_apply]
  rfl

private lemma lpBochnerPairing_single {ι 𝕜 B : Type*} [DecidableEq ι] [RCLike 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (a : lp (fun _ : ι ↦ StrongDual 𝕜 B) p) (i : ι) (b : B) :
    lpBochnerPairing ι 𝕜 B p q a (lp.single q i b) = a i b := by
  rw [lpBochnerPairing_apply]
  refine (tsum_eq_single i fun j hj ↦ ?_).trans ?_
  · simp [lp.single_apply, Pi.single_eq_of_ne hj]
  · simp [lp.single_apply]

private def lpBochnerCoord {ι 𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hq : q ≠ ∞)
    (φ : StrongDual 𝕜 (lp (fun _ : ι ↦ B) q)) : lp (fun _ : ι ↦ StrongDual 𝕜 B) p :=
  let _ : DecidableEq ι := Classical.decEq ι
  ⟨fun i ↦ φ.comp (lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ B) q i),
    lpBochnerCoord_memℓp hq φ⟩

private lemma lpBochnerDual_left_inv {ι 𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hq : q ≠ ∞) (a : lp (fun _ : ι ↦ StrongDual 𝕜 B) p) :
    lpBochnerCoord (p := p) hq (lpBochnerPairing ι 𝕜 B p q a) = a := by
  classical
  refine lp.ext <| funext fun i ↦ ContinuousLinearMap.ext fun b ↦ ?_
  have h : (lpBochnerCoord (p := p) hq (lpBochnerPairing ι 𝕜 B p q a)) i b =
      lpBochnerPairing ι 𝕜 B p q a (lp.single q i b) := by
    dsimp [lpBochnerCoord]
  exact h.trans (lpBochnerPairing_single a i b)

private lemma lpBochnerDual_right_inv {ι 𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hq : q ≠ ∞) (φ : StrongDual 𝕜 (lp (fun _ : ι ↦ B) q)) :
    lpBochnerPairing ι 𝕜 B p q (lpBochnerCoord (p := p) hq φ) = φ := by
  classical
  refine ContinuousLinearMap.ext fun x ↦ ?_
  let ψ := lpBochnerPairing ι 𝕜 B p q (lpBochnerCoord (p := p) hq φ)
  have hx := lp.hasSum_single hq x
  have hψ : HasSum (fun i ↦ ψ (lp.single q i (x i))) (ψ x) := hx.map ψ ψ.continuous
  have hφ : HasSum (fun i ↦ φ (lp.single q i (x i))) (φ x) := hx.map φ φ.continuous
  have hterm : ∀ i, φ (lp.single q i (x i)) = ψ (lp.single q i (x i)) := fun i ↦ by
    symm
    refine (lpBochnerPairing_single (lpBochnerCoord (p := p) hq φ) i (x i)).trans ?_
    dsimp [lpBochnerCoord]
  exact (hψ.congr_fun hterm).unique hφ

private lemma lpBochnerDual_norm_map {ι 𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hq : q ≠ ∞) (a : lp (fun _ : ι ↦ StrongDual 𝕜 B) p) :
    ‖lpBochnerPairing ι 𝕜 B p q a‖ = ‖a‖ := by
  refine le_antisymm ?_ ?_
  · have hP : ‖lpBochnerPairing ι 𝕜 B p q‖ ≤ 1 := by
      rw [lpBochnerPairing]
      simpa only [NNReal.coe_one] using lp.norm_dualPairing (p := p) (q := q)
        (fun _ : ι ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 B)) (K := 1) fun _ ↦ by
          simpa only [NNReal.coe_one] using ContinuousLinearMap.norm_id_le
    exact ((lpBochnerPairing ι 𝕜 B p q).le_opNorm a).trans
      ((mul_le_mul_of_nonneg_right hP (norm_nonneg a)).trans_eq (one_mul ‖a‖))
  · let _ : DecidableEq ι := Classical.decEq ι
    have hbd := lpBochnerCoord_norm_le (p := p) hq (lpBochnerPairing ι 𝕜 B p q a)
    change ‖lpBochnerCoord (p := p) hq (lpBochnerPairing ι 𝕜 B p q a)‖ ≤
      ‖lpBochnerPairing ι 𝕜 B p q a‖ at hbd
    rwa [lpBochnerDual_left_inv hq a] at hbd

private def lpBochnerDualEquiv (ι 𝕜 B : Type*) [RCLike 𝕜] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hq : q ≠ ∞) :
    lp (fun _ : ι ↦ StrongDual 𝕜 B) p ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp (fun _ : ι ↦ B) q) where
  toFun := lpBochnerPairing ι 𝕜 B p q
  invFun := lpBochnerCoord hq
  left_inv := lpBochnerDual_left_inv hq
  right_inv := lpBochnerDual_right_inv hq
  map_add' := map_add (lpBochnerPairing ι 𝕜 B p q)
  map_smul' := map_smul (lpBochnerPairing ι 𝕜 B p q)
  norm_map' := lpBochnerDual_norm_map hq

private lemma lpBochnerDualEquiv_apply {ι 𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hq : q ≠ ∞) (a : lp (fun _ : ι ↦ StrongDual 𝕜 B) p) (x : lp (fun _ : ι ↦ B) q) :
    lpBochnerDualEquiv ι 𝕜 B p q hq a x = ∑' i, a i (x i) := by
  change lpBochnerPairing ι 𝕜 B p q a x = ∑' i, a i (x i)
  exact lpBochnerPairing_apply a x

section DualDefs

variable {ι : Type*}

/-- Continuous bilinear Hölder pairing
`WeightedLp p w⁻¹ hw_inv 𝕜 →L[𝕜] WeightedLp q w hw 𝕜 →L[𝕜] 𝕜` sending `(a, x)` to
`∑' i, a i * x i`. -/
def dualPairing (𝕜 : Type*) [RCLike 𝕜] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hw_inv : ∀ i, 0 < (w i)⁻¹ := fun i ↦ inv_pos.mpr (hw i)) :
    WeightedLp p (fun i ↦ (w i)⁻¹) hw_inv 𝕜 →L[𝕜] WeightedLp q w hw 𝕜 →L[𝕜] 𝕜 :=
  have hmul : ∀ _ : ι, ‖ContinuousLinearMap.mul 𝕜 𝕜‖ ≤ ((1 : ℝ≥0) : ℝ) := fun _ ↦ by
    simpa only [NNReal.coe_one] using ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜
  let P : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) q →L[𝕜] 𝕜 :=
    lp.dualPairing (𝕜 := 𝕜) p q (fun _ ↦ ContinuousLinearMap.mul 𝕜 𝕜) hmul
  let ep := (rclikeLinearIsometryEquiv 𝕜 p (fun i ↦ (w i)⁻¹) hw_inv 𝕜
    ).toLinearIsometry.toContinuousLinearMap
  let eq := (rclikeLinearIsometryEquiv 𝕜 q w hw 𝕜).toLinearIsometry.toContinuousLinearMap
  ((P.comp ep).flip.comp eq).flip

/-- Isometric identification
`WeightedLp p w⁻¹ hw_inv 𝕜 ≃ₗᵢ[𝕜] StrongDual 𝕜 (WeightedLp q w hw 𝕜)` for Hölder conjugate
exponents `p, q` with `q ≠ ∞`. -/
def dualEquiv (𝕜 : Type*) [RCLike 𝕜] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hq : q ≠ ∞)
    (hw_inv : ∀ i, 0 < (w i)⁻¹ := fun i ↦ inv_pos.mpr (hw i)) :
    WeightedLp p (fun i ↦ (w i)⁻¹) hw_inv 𝕜 ≃ₗᵢ[𝕜] StrongDual 𝕜 (WeightedLp q w hw 𝕜) :=
  ((rclikeLinearIsometryEquiv 𝕜 p (fun i ↦ (w i)⁻¹) hw_inv 𝕜).trans
    (lp.dualEquiv 𝕜 ι p q hq)).trans
    (precompDualEquiv (rclikeLinearIsometryEquiv 𝕜 q w hw 𝕜))

/-- Continuous bilinear Bochner Hölder pairing
`WeightedLp p w⁻¹ hw_inv (StrongDual 𝕜 B) →L[𝕜] WeightedLp q w hw B →L[𝕜] 𝕜`
sending `(a, x)` to `∑' i, a i (x i)`. -/
def bochnerDualPairing (𝕜 : Type*) [RCLike 𝕜] (B : Type*) [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hw_inv : ∀ i, 0 < (w i)⁻¹ := fun i ↦ inv_pos.mpr (hw i)) :
    WeightedLp p (fun i ↦ (w i)⁻¹) hw_inv (StrongDual 𝕜 B) →L[𝕜]
      WeightedLp q w hw B →L[𝕜] 𝕜 :=
  have hid : ∀ _ : ι, ‖ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 B)‖ ≤ ((1 : ℝ≥0) : ℝ) := fun _ ↦ by
    simpa only [NNReal.coe_one] using ContinuousLinearMap.norm_id_le
  let P : lp (fun _ : ι ↦ StrongDual 𝕜 B) p →L[𝕜] lp (fun _ : ι ↦ B) q →L[𝕜] 𝕜 :=
    lp.dualPairing (𝕜 := 𝕜) p q (fun _ ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 B)) hid
  let ep := (rclikeLinearIsometryEquiv 𝕜 p (fun i ↦ (w i)⁻¹) hw_inv
    (StrongDual 𝕜 B)).toLinearIsometry.toContinuousLinearMap
  let eq := (rclikeLinearIsometryEquiv 𝕜 q w hw B).toLinearIsometry.toContinuousLinearMap
  ((P.comp ep).flip.comp eq).flip

/-- Isometric Bochner duality
`WeightedLp p w⁻¹ hw_inv (StrongDual 𝕜 B) ≃ₗᵢ[𝕜] StrongDual 𝕜 (WeightedLp q w hw B)`
for Hölder conjugate exponents `p, q` with `q ≠ ∞` over an `RCLike` field `𝕜`. -/
def bochnerDualEquiv (𝕜 : Type*) [RCLike 𝕜] (B : Type*) [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hq : q ≠ ∞)
    (hw_inv : ∀ i, 0 < (w i)⁻¹ := fun i ↦ inv_pos.mpr (hw i)) :
    WeightedLp p (fun i ↦ (w i)⁻¹) hw_inv (StrongDual 𝕜 B) ≃ₗᵢ[𝕜]
      StrongDual 𝕜 (WeightedLp q w hw B) :=
  ((rclikeLinearIsometryEquiv 𝕜 p (fun i ↦ (w i)⁻¹) hw_inv (StrongDual 𝕜 B)).trans
    (lpBochnerDualEquiv ι 𝕜 B p q hq)).trans
    (precompDualEquiv (rclikeLinearIsometryEquiv 𝕜 q w hw B))

end DualDefs

section Dual

variable {ι : Type*} {𝕜 : Type*} [RCLike 𝕜] {w : ι → ℝ} {hw : ∀ i, 0 < w i}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- Summability of `a i * x i` for Hölder conjugate exponents `p, q` and dual weights
`w⁻¹` and `w`. -/
theorem summable_mul {hw_inv : ∀ i, 0 < (w i)⁻¹}
    (a : WeightedLp p (fun i ↦ (w i)⁻¹) hw_inv 𝕜) (x : WeightedLp q w hw 𝕜) :
    Summable fun i ↦ a i * x i := by
  let ep := rclikeLinearIsometryEquiv 𝕜 p (fun i ↦ (w i)⁻¹) hw_inv 𝕜
  let eq := rclikeLinearIsometryEquiv 𝕜 q w hw 𝕜
  have hmul : ∀ _ : ι, ‖ContinuousLinearMap.mul 𝕜 𝕜‖ ≤ ((1 : ℝ≥0) : ℝ) := fun _ ↦ by
    simpa only [NNReal.coe_one] using ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜
  let z : lp (fun _ : ι ↦ 𝕜) 1 :=
    lp.holder (r := 1) (fun _ ↦ ContinuousLinearMap.mul 𝕜 𝕜) hmul (ep a) (eq x)
  have hs : Summable fun i ↦ ‖ep a i * eq x i‖ := by
    simpa [z, lp.holder] using (lp.memℓp z).summable (by simp)
  refine Summable.of_norm (hs.congr fun i ↦ ?_)
  simp only [ep, eq, rclikeLinearIsometryEquiv_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
    abs_of_pos (hw i), abs_of_pos (hw_inv i)]
  field_simp [(hw i).ne']

/-- Explicit series formula for `dualPairing`. -/
theorem dualPairing_apply {hw_inv : ∀ i, 0 < (w i)⁻¹}
    (a : WeightedLp p (fun i ↦ (w i)⁻¹) hw_inv 𝕜) (x : WeightedLp q w hw 𝕜) :
    dualPairing 𝕜 p q w hw hw_inv a x = ∑' i, a i * x i := by
  rw [dualPairing]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [lp.dualPairing_apply]
  refine tsum_congr fun i ↦ ?_
  simp only [ContinuousLinearMap.mul_apply', rclikeLinearIsometryEquiv_apply, smul_eq_mul]
  have hmul : (((w i)⁻¹ : ℝ) : 𝕜) * ((w i : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_mul, inv_mul_cancel₀ (hw i).ne', RCLike.ofReal_one]
  calc (((w i)⁻¹ : ℝ) : 𝕜) * a i * (((w i : ℝ) : 𝕜) * x i)
      = ((((w i)⁻¹ : ℝ) : 𝕜) * ((w i : ℝ) : 𝕜)) * (a i * x i) := by ring
    _ = a i * x i := by rw [hmul, one_mul]

/-- Weighted Hölder inequality: `‖dualPairing 𝕜 p q w hw hw_inv a x‖ ≤ ‖a‖ * ‖x‖`. -/
theorem norm_dualPairing_apply_le {hw_inv : ∀ i, 0 < (w i)⁻¹}
    (a : WeightedLp p (fun i ↦ (w i)⁻¹) hw_inv 𝕜) (x : WeightedLp q w hw 𝕜) :
    ‖dualPairing 𝕜 p q w hw hw_inv a x‖ ≤ ‖a‖ * ‖x‖ := by
  have hmul : ∀ _ : ι, ‖ContinuousLinearMap.mul 𝕜 𝕜‖ ≤ ((1 : ℝ≥0) : ℝ) := fun _ ↦ by
    simpa only [NNReal.coe_one] using ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜
  let P : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) q →L[𝕜] 𝕜 :=
    lp.dualPairing (𝕜 := 𝕜) p q (fun _ ↦ ContinuousLinearMap.mul 𝕜 𝕜) hmul
  let ep := rclikeLinearIsometryEquiv 𝕜 p (fun i ↦ (w i)⁻¹) hw_inv 𝕜
  let eq := rclikeLinearIsometryEquiv 𝕜 q w hw 𝕜
  have heq : dualPairing 𝕜 p q w hw hw_inv a x = P (ep a) (eq x) := by
    rw [dualPairing]
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      P, ep, eq]
  have hP : ‖P‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using lp.norm_dualPairing (p := p) (q := q)
      (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) hmul
  rw [heq]
  calc ‖P (ep a) (eq x)‖ ≤ ‖P (ep a)‖ * ‖eq x‖ := (P (ep a)).le_opNorm (eq x)
    _ ≤ (‖P‖ * ‖ep a‖) * ‖eq x‖ :=
        mul_le_mul_of_nonneg_right (P.le_opNorm (ep a)) (norm_nonneg _)
    _ ≤ (1 * ‖ep a‖) * ‖eq x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (norm_nonneg _)) (norm_nonneg _)
    _ = ‖a‖ * ‖x‖ := by rw [one_mul, ep.norm_map a, eq.norm_map x]

/-- Operator norm bound `‖dualPairing 𝕜 p q w hw hw_inv‖ ≤ 1`. -/
theorem norm_dualPairing_le {hw_inv : ∀ i, 0 < (w i)⁻¹} :
    ‖dualPairing 𝕜 p q w hw hw_inv‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x ↦
    norm_dualPairing_apply_le a x

/-- Series formula for `dualEquiv`. -/
theorem dualEquiv_apply (hq : q ≠ ∞) {hw_inv : ∀ i, 0 < (w i)⁻¹}
    (a : WeightedLp p (fun i ↦ (w i)⁻¹) hw_inv 𝕜) (x : WeightedLp q w hw 𝕜) :
    dualEquiv 𝕜 p q w hw hq hw_inv a x = ∑' i, a i * x i := by
  rw [dualEquiv]
  simp only [LinearIsometryEquiv.trans_apply, precompDualEquiv, LinearIsometryEquiv.coe_mk,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [lp.dualEquiv_apply]
  refine tsum_congr fun i ↦ ?_
  simp only [rclikeLinearIsometryEquiv_apply, smul_eq_mul]
  have hmul : (((w i)⁻¹ : ℝ) : 𝕜) * ((w i : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_mul, inv_mul_cancel₀ (hw i).ne', RCLike.ofReal_one]
  calc (((w i)⁻¹ : ℝ) : 𝕜) * a i * (((w i : ℝ) : 𝕜) * x i)
      = ((((w i)⁻¹ : ℝ) : 𝕜) * ((w i : ℝ) : 𝕜)) * (a i * x i) := by ring
    _ = a i * x i := by rw [hmul, one_mul]

@[simp]
theorem dualEquiv_apply_single [DecidableEq ι] (hq : q ≠ ∞) {hw_inv : ∀ i, 0 < (w i)⁻¹}
    (a : WeightedLp p (fun i ↦ (w i)⁻¹) hw_inv 𝕜) (i : ι) (z : 𝕜) :
    dualEquiv 𝕜 p q w hw hq hw_inv a (single q i z) = a i * z := by
  rw [dualEquiv_apply]
  refine (tsum_eq_single i fun j hj ↦ ?_).trans (by simp)
  simp [single_apply_ne i z hj]

@[simp]
theorem dualEquiv_symm_apply [DecidableEq ι] (hq : q ≠ ∞) {hw_inv : ∀ i, 0 < (w i)⁻¹}
    (f : StrongDual 𝕜 (WeightedLp q w hw 𝕜)) (i : ι) :
    (dualEquiv 𝕜 p q w hw hq hw_inv).symm f i = f (single q i 1) := by
  have h := congrArg (fun g : StrongDual 𝕜 (WeightedLp q w hw 𝕜) ↦ g (single q i 1))
    ((dualEquiv 𝕜 p q w hw hq hw_inv).apply_symm_apply f)
  rwa [dualEquiv_apply_single (p := p), mul_one] at h

/-- Explicit series formula for `bochnerDualPairing`. -/
theorem bochnerDualPairing_apply {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    {hw_inv : ∀ i, 0 < (w i)⁻¹}
    (a : WeightedLp p (fun i ↦ (w i)⁻¹) hw_inv (StrongDual 𝕜 B))
    (x : WeightedLp q w hw B) :
    bochnerDualPairing 𝕜 B p q w hw hw_inv a x = ∑' i, a i (x i) := by
  rw [bochnerDualPairing]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [lp.dualPairing_apply]
  refine tsum_congr fun i ↦ ?_
  simp only [ContinuousLinearMap.id_apply, rclikeLinearIsometryEquiv_apply,
    _root_.smul_apply, map_smul, smul_eq_mul]
  rw [← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ (hw i).ne', RCLike.ofReal_one, one_mul]

/-- Series formula for `bochnerDualEquiv`. -/
theorem bochnerDualEquiv_apply {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (hq : q ≠ ∞) {hw_inv : ∀ i, 0 < (w i)⁻¹}
    (a : WeightedLp p (fun i ↦ (w i)⁻¹) hw_inv (StrongDual 𝕜 B))
    (x : WeightedLp q w hw B) :
    bochnerDualEquiv 𝕜 B p q w hw hq hw_inv a x = ∑' i, a i (x i) := by
  rw [bochnerDualEquiv]
  simp only [LinearIsometryEquiv.trans_apply, precompDualEquiv, LinearIsometryEquiv.coe_mk,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [lpBochnerDualEquiv_apply]
  refine tsum_congr fun i ↦ ?_
  simp only [rclikeLinearIsometryEquiv_apply, _root_.smul_apply, map_smul, smul_eq_mul]
  rw [← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ (hw i).ne', RCLike.ofReal_one, one_mul]

@[simp]
theorem bochnerDualEquiv_apply_single {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [DecidableEq ι] (hq : q ≠ ∞) {hw_inv : ∀ i, 0 < (w i)⁻¹}
    (a : WeightedLp p (fun i ↦ (w i)⁻¹) hw_inv (StrongDual 𝕜 B)) (i : ι) (b : B) :
    bochnerDualEquiv 𝕜 B p q w hw hq hw_inv a (single q i b) = a i b := by
  rw [bochnerDualEquiv_apply]
  refine (tsum_eq_single i fun j hj ↦ ?_).trans (by simp)
  simp [single_apply_ne i b hj]

@[simp]
theorem bochnerDualEquiv_symm_apply_apply {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [DecidableEq ι] (hq : q ≠ ∞) {hw_inv : ∀ i, 0 < (w i)⁻¹}
    (φ : StrongDual 𝕜 (WeightedLp q w hw B)) (i : ι) (b : B) :
    (bochnerDualEquiv 𝕜 B p q w hw hq hw_inv).symm φ i b = φ (single q i b) := by
  have h := congrArg (fun g : StrongDual 𝕜 (WeightedLp q w hw B) ↦ g (single q i b))
    ((bochnerDualEquiv 𝕜 B p q w hw hq hw_inv).apply_symm_apply φ)
  rwa [bochnerDualEquiv_apply_single (p := p)] at h

end Dual

/-! ### 6. Concrete Polynomial-Weight Separation and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness**: `WeightedLp 2 (fun n : ℕ ↦ 1 + n) _ ℂ` is nontrivial and the
coordinate vector `single 2 1 (1 : ℂ)` has exact norm `2`. -/
theorem polyWeight_witness_nontrivial_and_norm_single :
    Nontrivial (WeightedLp 2 (fun n : ℕ ↦ 1 + (n : ℝ))
      (fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one n.cast_nonneg) ℂ) ∧
      ‖(single 2 1 (1 : ℂ) : WeightedLp 2 (fun n : ℕ ↦ 1 + (n : ℝ))
        (fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one n.cast_nonneg) ℂ)‖ = 2 := by
  refine ⟨⟨⟨single 2 1 (1 : ℂ), 0, fun h ↦ ?_⟩⟩, ?_⟩
  · have h1 := DFunLike.congr_fun h 1
    simp only [single_apply_self, zero_apply, one_ne_zero] at h1
  · rw [norm_single (by norm_num : (0 : ℝ≥0∞) < 2) 1 (1 : ℂ), norm_one, mul_one]
    norm_num

/-- **Strict inclusion witness**: for weight `w n = 1 + n`, the sequence
`g n = ((1 + (n : ℝ)) ^ 2 : ℂ)⁻¹` belongs to `WeightedLp 2 w _ ℂ` but is not in the range of
`inclusionCLM ℂ (1 ≤ 2)`. -/
theorem polyWeight_strict_inclusion_one_two :
    ∃ g : WeightedLp 2 (fun n : ℕ ↦ 1 + (n : ℝ))
        (fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one n.cast_nonneg) ℂ,
      g ∉ Set.range (inclusionCLM ℂ (by norm_num : (1 : ℝ≥0∞) ≤ 2) :
        WeightedLp 1 (fun n : ℕ ↦ 1 + (n : ℝ))
          (fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one n.cast_nonneg) ℂ →L[ℂ]
          WeightedLp 2 (fun n : ℕ ↦ 1 + (n : ℝ))
            (fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one n.cast_nonneg) ℂ) := by
  let w : ℕ → ℝ := fun n ↦ 1 + (n : ℝ)
  have hw : ∀ n : ℕ, 0 < w n := fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one n.cast_nonneg
  let seq : ℕ → ℂ := fun n ↦ (((1 + (n : ℝ)) ^ 2 : ℝ) : ℂ)⁻¹
  have hwt (n : ℕ) : w n * ‖seq n‖ = ((n : ℝ) + 1)⁻¹ := by
    have hpos : 0 < 1 + (n : ℝ) := hw n
    simp only [w, seq, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos hpos 2)]
    field_simp [hpos.ne']
    ring
  have hmem2 : Memℓp (fun n ↦ w n * ‖seq n‖) 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat]
    have hs : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
      have h2 := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
      rw [← summable_nat_add_iff 1] at h2
      refine h2.congr fun n ↦ ?_
      push_cast
      ring
    refine hs.congr fun n ↦ ?_
    rw [hwt n, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two, inv_pow]
  refine ⟨ofMemℓp (hw := hw) seq hmem2, ?_⟩
  rintro ⟨f, hf⟩
  have hf_eq (n : ℕ) : f n = seq n := by
    simpa [inclusionCLM_apply] using DFunLike.congr_fun hf n
  have hdiv : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
    refine (summable_mul_norm_one f).congr fun n ↦ ?_
    rw [hf_eq n, hwt n]
    push_cast
    rfl
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hdiv)

/-- **Sharpness of `p ≠ ∞` in `hasSum_single`**: for weight `w n = 1 + n`, the sequence
`f n = ((1 + (n : ℝ)) : ℂ)⁻¹` belongs to `WeightedLp ∞ w _ ℂ` with norm `1`, yet its coordinate
series `∑' n, single ∞ n (f n)` fails to converge to `f`. -/
theorem polyWeight_not_hasSum_single_top :
    ∃ f : WeightedLp ∞ (fun n : ℕ ↦ 1 + (n : ℝ))
        (fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one n.cast_nonneg) ℂ,
      ‖f‖ = 1 ∧ ¬ HasSum (fun n ↦ single ∞ n (f n)) f := by
  let w : ℕ → ℝ := fun n ↦ 1 + (n : ℝ)
  have hw : ∀ n : ℕ, 0 < w n := fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one n.cast_nonneg
  let seq : ℕ → ℂ := fun n ↦ ((1 + (n : ℝ) : ℝ) : ℂ)⁻¹
  have hwt (n : ℕ) : w n * ‖seq n‖ = 1 := by
    have hpos : 0 < 1 + (n : ℝ) := hw n
    simp only [w, seq, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact mul_inv_cancel₀ hpos.ne'
  let f : WeightedLp ∞ w hw ℂ :=
    ofForallMulLe seq (C := 1) fun n ↦ (hwt n).le
  refine ⟨f, ?_, fun hsum ↦ ?_⟩
  · refine le_antisymm (norm_le_of_forall_mul_le f zero_le_one fun n ↦ (hwt n).le) ?_
    have h0 := norm_mul_apply_le_norm ENNReal.top_ne_zero f 0
    simpa [f, hwt 0] using h0
  · obtain ⟨s, hs⟩ := ((Metric.tendsto_nhds.1 hsum) 1 one_pos).exists
    let m : ℕ := (s : Finset ℕ).sup id + 1
    have hm : m ∉ (s : Finset ℕ) := fun hms ↦ by
      have hle : m ≤ (s : Finset ℕ).sup id := Finset.le_sup (f := id) hms
      omega
    let g : WeightedLp ∞ w hw ℂ := ∑ i ∈ (s : Finset ℕ), single ∞ i (f i)
    have hge : 1 ≤ dist g f := by
      rw [dist_eq_norm]
      have hcoord := norm_mul_apply_le_norm ENNReal.top_ne_zero (g - f) m
      have hsub : (g - f) m = -f m := by
        rw [sub_apply]
        dsimp only [g]
        rw [sum_apply]
        simp_rw [single_apply, Pi.single_apply, Finset.sum_ite_eq]
        simp [hm]
      rw [hsub, _root_.norm_neg] at hcoord
      simpa [f, hwt m] using hcoord
    exact absurd hs (not_lt.mpr hge)

end Witnesses

end WeightedLp

end SequenceSpace
