/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicMollifier
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate.Localization
import TauCeti.Analysis.PDE.Parabolic.Holder.Operator
import TauCeti.Analysis.PDE.Parabolic.Holder.Trace
import TauCeti.Analysis.PDE.Parabolic.Holder.Two

/-!
# Odd Reflection and Constant-Coefficient Parabolic Slab Estimates

This module establishes two constant-coefficient parabolic `C^{2,α}` a priori estimates on an
arbitrary closed time slab `[t₀, t₁]` (`t₀ < t₁`), proved under standard Lean axioms:

1. **Odd-reflection half-space estimate** (`oddReflect_parabolic_estimate`): for a block-diagonal
   constant uniformly parabolic matrix `B` (`B_{p, n-1} = B_{n-1, q} = 0` for `p, q ≠ n-1`) and a
   half-space function `z` on `{y | 0 ≤ y_{n-1}} × [t₀, t₁]` vanishing at `t = t₀` and satisfying
   odd-reflection compatibility on `{y_{n-1} = 0}` (`z = ∂_t z = D_p z = D²_{pq} z = D²_{nn} z = 0`
   for `p, q ≠ n-1`), bounds `[D²z]_α + [∂_t z]_α` by
   `C(n, α, lam_B, Lam_B) * (1 + (t₁ - t₀)) * (M_L + H_L)`.
2. **Whole-space constant-coefficient estimate** (`constant_coeff_interior_estimate`): global
   constant-coefficient `C^{2,α}` estimate on `ℝⁿ × [t₀, t₁]` for zero initial data at `t = t₀`,
   with bound `C(n, α, lam, Lam) * (1 + (t₁ - t₀)) * (M_F + H_F)`.

## Main results

* `PaperLib.Analysis.NonlinearParabolicRegularity.oddReflect_parabolic_estimate`: half-space
  constant-coefficient parabolic `C^{2,α}` a priori estimate via odd reflection.
* `PaperLib.Analysis.NonlinearParabolicRegularity.constant_coeff_interior_estimate`: whole-space
  constant-coefficient parabolic `C^{2,α}` a priori estimate on an arbitrary slab `[t₀, t₁]`.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996.
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural′ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, Translations of Mathematical Monographs, Vol. 23, AMS, 1968.
* L. Simon, *Schauder estimates by scaling*, Calc. Var. Partial Differential Equations 5 (1997),
  391–407.
* S. Agmon, A. Douglis, and L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions. I*, Comm. Pure Appl. Math.
  12 (1959), 623–727.
-/

public section

noncomputable section

namespace PaperLib.Analysis.NonlinearParabolicRegularity

open Set Metric Function Filter Topology TauCeti TauCeti.PDE ParabolicSpaceTime
open scoped NNReal ContDiff BoundedContinuousFunction

section OddReflection

variable {n : ℕ}

/-! ### Section 1: Reflection across `{y_{n-1} = 0}` and slab Hölder constructors -/

private def reflLastLinear (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun i ↦ if i = lastIdx hn then -y i else y i
  map_add' x y := by ext i; dsimp; split_ifs <;> ring
  map_smul' c x := by ext i; dsimp; split_ifs <;> ring
  invFun y := WithLp.toLp 2 fun i ↦ if i = lastIdx hn then -y i else y i
  left_inv y := by ext i; dsimp; split_ifs <;> simp
  right_inv y := by ext i; dsimp; split_ifs <;> simp

private def reflLast (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  { reflLastLinear hn with
    norm_map' := fun y ↦ by
      have hsq : ‖reflLastLinear hn y‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [reflLastLinear]
        split_ifs <;> simp
      nlinarith [norm_nonneg (reflLastLinear hn y), norm_nonneg y] }

private lemma reflLast_apply (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reflLast hn y i = if i = lastIdx hn then -y i else y i := rfl

private lemma reflLast_reflLast (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    reflLast hn (reflLast hn y) = y := by
  ext i; simp only [reflLast_apply]; split_ifs <;> simp

private lemma reflLast_of_last_zero (hn : 0 < n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y (lastIdx hn) = 0) : reflLast hn y = y := by
  ext i; simp only [reflLast_apply]; split_ifs with h
  · subst h; simp [hy]
  · rfl

private lemma reflLast_single (hn : 0 < n) (i : Fin n) :
    reflLast hn (EuclideanSpace.single i 1) =
      if i = lastIdx hn then -EuclideanSpace.single i 1 else EuclideanSpace.single i 1 := by
  ext j
  by_cases hi : i = lastIdx hn
  · simp only [hi, ↓reduceIte, reflLast_apply, PiLp.neg_apply, PiLp.single_apply]
    split_ifs <;> simp_all
  · simp only [hi, ↓reduceIte, reflLast_apply, PiLp.single_apply]
    split_ifs <;> simp_all

private def reflIso0 : ℝ ≃ₗᵢ[ℝ] ℝ where
  toFun x := -x
  map_add' _ _ := by ring
  map_smul' _ _ := by simp
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  norm_map' := norm_neg

private lemma reflIso0_apply (x : ℝ) : reflIso0 x = -x := rfl

private def reflIso1Linear (hn : 0 < n) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) where
  toFun L := -(L.comp (reflLast hn).toContinuousLinearMap)
  map_add' L₁ L₂ := by ext v; simp; ring
  map_smul' c L := by ext v; simp
  invFun L := -(L.comp (reflLast hn).toContinuousLinearMap)
  left_inv L := by ext v; simp [reflLast_reflLast]
  right_inv L := by ext v; simp [reflLast_reflLast]

private def reflIso1 (hn : 0 < n) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  { reflIso1Linear hn with
    norm_map' := fun L ↦ by
      have hle : ∀ M : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ‖reflIso1Linear hn M‖ ≤ ‖M‖ := fun M ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v ↦ ?_
        calc ‖reflIso1Linear hn M v‖ = ‖M (reflLast hn v)‖ := by simp [reflIso1Linear]
          _ ≤ ‖M‖ * ‖reflLast hn v‖ := M.le_opNorm _
          _ = ‖M‖ * ‖v‖ := by rw [(reflLast hn).norm_map]
      have h1 := hle L
      have h2 := hle (reflIso1Linear hn L)
      have hinv : reflIso1Linear hn (reflIso1Linear hn L) = L := (reflIso1Linear hn).left_inv L
      rw [hinv] at h2
      exact le_antisymm h1 h2 }

private lemma reflIso1_apply (hn : 0 < n) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : reflIso1 hn L v = -L (reflLast hn v) := rfl

private def reflIso2Linear (hn : 0 < n) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) where
  toFun B := (reflIso1 hn).toContinuousLinearMap.comp (B.comp (reflLast hn).toContinuousLinearMap)
  map_add' B₁ B₂ := by ext v₁ v₂; simp [reflIso1_apply]
  map_smul' c B := by ext v₁ v₂; simp [reflIso1_apply]
  invFun B := (reflIso1 hn).toContinuousLinearMap.comp (B.comp (reflLast hn).toContinuousLinearMap)
  left_inv B := by ext v₁ v₂; simp [reflIso1_apply, reflLast_reflLast]
  right_inv B := by ext v₁ v₂; simp [reflIso1_apply, reflLast_reflLast]

private def reflIso2 (hn : 0 < n) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ≃ₗᵢ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  { reflIso2Linear hn with
    norm_map' := fun B ↦ by
      have hle : ∀ M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
          ‖reflIso2Linear hn M‖ ≤ ‖M‖ := fun M ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v ↦ ?_
        calc ‖reflIso2Linear hn M v‖ = ‖reflIso1 hn (M (reflLast hn v))‖ := rfl
          _ = ‖M (reflLast hn v)‖ := (reflIso1 hn).norm_map _
          _ ≤ ‖M‖ * ‖reflLast hn v‖ := M.le_opNorm _
          _ = ‖M‖ * ‖v‖ := by rw [(reflLast hn).norm_map]
      have h1 := hle B
      have h2 := hle (reflIso2Linear hn B)
      have hinv : reflIso2Linear hn (reflIso2Linear hn B) = B := (reflIso2Linear hn).left_inv B
      rw [hinv] at h2
      exact le_antisymm h1 h2 }

private lemma reflIso2_apply (hn : 0 < n)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    reflIso2 hn B v₁ v₂ = -B (reflLast hn v₁) (reflLast hn v₂) := rfl

private def reflectExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 0 < n) (T : E ≃ₗᵢ[ℝ] E) (g : EuclideanSpace ℝ (Fin n) → ℝ → E)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : E :=
  if 0 ≤ y (lastIdx hn) then g y t else T (g (reflLast hn y) t)

private lemma reflectExt_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 0 < n) (T : E ≃ₗᵢ[ℝ] E) (g : EuclideanSpace ℝ (Fin n) → ℝ → E)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 0 ≤ y (lastIdx hn)) (t : ℝ) :
    reflectExt hn T g y t = g y t := by simp [reflectExt, hy]

private lemma reflectExt_of_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 0 < n) (T : E ≃ₗᵢ[ℝ] E) (g : EuclideanSpace ℝ (Fin n) → ℝ → E)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y (lastIdx hn) < 0) (t : ℝ) :
    reflectExt hn T g y t = T (g (reflLast hn y) t) := by simp [reflectExt, not_le.mpr hy]

private lemma nonneg_of_halfSpace_sup {E : Type*} [NormedAddCommGroup E]
    (hn : 0 < n) {t₀ t₁ : ℝ} (ht : t₀ < t₁) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M : ℝ}
    (hbd : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁, ‖g y t‖ ≤ M) : 0 ≤ M :=
  (norm_nonneg (g 0 t₀)).trans (hbd 0 (by simp) t₀ (left_mem_Icc.mpr ht.le))

private lemma nonneg_of_halfSpace_holder {E : Type*} [NormedAddCommGroup E]
    (hn : 0 < n) {α : ℝ≥0} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {H : ℝ}
    (hhold : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ s₁ ∈ Icc t₀ t₁,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ s₂ ∈ Icc t₀ t₁,
        ‖g y₁ s₁ - g y₂ s₂‖ ≤ H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) : 0 ≤ H := by
  have hd : 0 < parabolicDist ((0 : EuclideanSpace ℝ (Fin n)), t₀) (0, t₁) := by
    rw [parabolicDist_def, sub_self, norm_zero, zero_add]
    exact Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr ht.ne))
  have hdα : 0 < parabolicDist ((0 : EuclideanSpace ℝ (Fin n)), t₀) (0, t₁) ^ (α : ℝ) :=
    Real.rpow_pos_of_pos hd _
  have hle := hhold 0 (by simp) t₀ (left_mem_Icc.mpr ht.le)
    0 (by simp) t₁ (right_mem_Icc.mpr ht.le)
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hle) hdα

private lemma nonneg_of_slab_sup {E : Type*} [NormedAddCommGroup E]
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M : ℝ}
    (hbd : ∀ y, ∀ t ∈ Icc t₀ t₁, ‖g y t‖ ≤ M) : 0 ≤ M :=
  (norm_nonneg (g 0 t₀)).trans (hbd 0 t₀ (left_mem_Icc.mpr ht.le))

private lemma nonneg_of_slab_holder {E : Type*} [NormedAddCommGroup E]
    {α : ℝ≥0} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {H : ℝ}
    (hhold : ∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
      ‖g y₁ s₁ - g y₂ s₂‖ ≤ H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) : 0 ≤ H := by
  have hd : 0 < parabolicDist ((0 : EuclideanSpace ℝ (Fin n)), t₀) (0, t₁) := by
    rw [parabolicDist_def, sub_self, norm_zero, zero_add]
    exact Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr ht.ne))
  have hdα : 0 < parabolicDist ((0 : EuclideanSpace ℝ (Fin n)), t₀) (0, t₁) ^ (α : ℝ) :=
    Real.rpow_pos_of_pos hd _
  have hle := hhold 0 t₀ (left_mem_Icc.mpr ht.le) 0 t₁ (right_mem_Icc.mpr ht.le)
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hle) hdα

private lemma reflectExt_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 0 < n) {α : ℝ≥0} {t₀ t₁ : ℝ} (T : E ≃ₗᵢ[ℝ] E)
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hH : 0 ≤ H)
    (hbd : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ s₁ ∈ Icc t₀ t₁,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ s₂ ∈ Icc t₀ t₁,
        ‖g y₁ s₁ - g y₂ s₂‖ ≤ H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ))
    (hcompat : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc t₀ t₁, T (g y t) = g y t) :
    (∀ y, ∀ t ∈ Icc t₀ t₁, ‖reflectExt hn T g y t‖ ≤ M) ∧
    (∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
      ‖reflectExt hn T g y₁ s₁ - reflectExt hn T g y₂ s₂‖ ≤
        2 * H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) := by
  have hR_dist : ∀ x₁ x₂ s₁ s₂,
      parabolicDist (reflLast hn x₁, s₁) (reflLast hn x₂, s₂) = parabolicDist (x₁, s₁) (x₂, s₂) :=
    fun x₁ x₂ s₁ s₂ ↦ by
      rw [parabolicDist_def, parabolicDist_def, ← map_sub, (reflLast hn).norm_map]
  have hR_pos : ∀ y, y (lastIdx hn) < 0 → 0 ≤ reflLast hn y (lastIdx hn) := fun y hy ↦ by
    simp only [reflLast_apply, ↓reduceIte]; linarith
  have hcross : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ s₁ ∈ Icc t₀ t₁,
      ∀ y₂, y₂ (lastIdx hn) < 0 → ∀ s₂ ∈ Icc t₀ t₁,
      ‖g y₁ s₁ - T (g (reflLast hn y₂) s₂)‖ ≤
        2 * H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := by
    intro y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂
    have hden : 0 < y₁ (lastIdx hn) - y₂ (lastIdx hn) := by linarith
    let θ : ℝ := y₁ (lastIdx hn) / (y₁ (lastIdx hn) - y₂ (lastIdx hn))
    have hθ0 : 0 ≤ θ := div_nonneg hy₁ hden.le
    have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
    let ym : EuclideanSpace ℝ (Fin n) := (1 - θ) • y₁ + θ • y₂
    have hym0 : ym (lastIdx hn) = 0 := by
      simp only [ym, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, θ]
      field_simp [hden.ne']; ring
    have hsub1 : y₁ - ym = θ • (y₁ - y₂) := by
      ext i; simp only [ym, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hsub2 : ym - y₂ = (1 - θ) • (y₁ - y₂) := by
      ext i; simp only [ym, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hd1 : parabolicDist (y₁, s₁) (ym, s₁) ≤ parabolicDist (y₁, s₁) (y₂, s₂) := by
      rw [parabolicDist_def, parabolicDist_def, sub_self, abs_zero, Real.sqrt_zero, add_zero,
        hsub1, norm_smul, Real.norm_of_nonneg hθ0]
      have h1 : θ * ‖y₁ - y₂‖ ≤ ‖y₁ - y₂‖ := mul_le_of_le_one_left (norm_nonneg _) hθ1
      linarith [Real.sqrt_nonneg |s₁ - s₂|]
    have hd2 : parabolicDist (reflLast hn ym, s₁) (reflLast hn y₂, s₂) ≤
        parabolicDist (y₁, s₁) (y₂, s₂) := by
      rw [hR_dist, parabolicDist_def, parabolicDist_def, hsub2, norm_smul,
        Real.norm_of_nonneg (by linarith)]
      have h2 : (1 - θ) * ‖y₁ - y₂‖ ≤ ‖y₁ - y₂‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      linarith
    have hTym : T (g (reflLast hn ym) s₁) = g ym s₁ := by
      rw [reflLast_of_last_zero hn hym0, hcompat ym hym0 s₁ hs₁]
    have hstep1 : ‖g y₁ s₁ - g ym s₁‖ ≤ H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) :=
      (hhold y₁ hy₁ s₁ hs₁ ym (by linarith) s₁ hs₁).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd1 (NNReal.coe_nonneg α)) hH)
    have hstep2 : ‖g ym s₁ - T (g (reflLast hn y₂) s₂)‖ ≤
        H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := by
      rw [← hTym, ← map_sub, T.norm_map]
      exact (hhold (reflLast hn ym) (by rw [reflLast_of_last_zero hn hym0, hym0]) s₁ hs₁
        (reflLast hn y₂) (hR_pos y₂ hy₂) s₂ hs₂).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd2 (NNReal.coe_nonneg α)) hH)
    calc ‖g y₁ s₁ - T (g (reflLast hn y₂) s₂)‖
        ≤ ‖g y₁ s₁ - g ym s₁‖ + ‖g ym s₁ - T (g (reflLast hn y₂) s₂)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) +
          H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := add_le_add hstep1 hstep2
      _ = 2 * H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := by ring
  refine ⟨fun y t ht ↦ ?_, fun y₁ s₁ hs₁ y₂ s₂ hs₂ ↦ ?_⟩
  · dsimp only [reflectExt]
    split_ifs with hy
    · exact hbd y hy t ht
    · rw [T.norm_map]; exact hbd (reflLast hn y) (hR_pos y (lt_of_not_ge hy)) t ht
  · dsimp only [reflectExt]
    by_cases h1 : 0 ≤ y₁ (lastIdx hn) <;> by_cases h2 : 0 ≤ y₂ (lastIdx hn)
    · simp only [h1, h2, ↓reduceIte]
      exact (hhold y₁ h1 s₁ hs₁ y₂ h2 s₂ hs₂).trans (by
        have := mul_nonneg hH (Real.rpow_nonneg (parabolicDist_nonneg (y₁, s₁) (y₂, s₂)) (α : ℝ))
        linarith)
    · simp only [h1, h2, ↓reduceIte]
      exact hcross y₁ h1 s₁ hs₁ y₂ (lt_of_not_ge h2) s₂ hs₂
    · simp only [h1, h2, ↓reduceIte]
      rw [norm_sub_rev, parabolicDist_comm]
      exact hcross y₂ h2 s₂ hs₂ y₁ (lt_of_not_ge h1) s₁ hs₁
    · simp only [h1, h2, ↓reduceIte, ← map_sub, T.norm_map]
      refine (hhold (reflLast hn y₁) (hR_pos y₁ (lt_of_not_ge h1)) s₁ hs₁
        (reflLast hn y₂) (hR_pos y₂ (lt_of_not_ge h2)) s₂ hs₂).trans ?_
      rw [hR_dist]
      have := mul_nonneg hH (Real.rpow_nonneg (parabolicDist_nonneg (y₁, s₁) (y₂, s₂)) (α : ℝ))
      linarith

private lemma slab_holderWith {E : Type*} [NormedAddCommGroup E] {α : ℝ≥0} {t₀ t₁ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {H : ℝ} (hH : 0 ≤ H)
    (hhold : ∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
      ‖g y₁ s₁ - g y₂ s₂‖ ≤ H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) :
    HolderWith H.toNNReal α
      (fun p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ ↦ g p.val.space p.val.time) := by
  intro p q
  rw [edist_dist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal H hH,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_mul hH]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_slab_eq_parabolicDist]
  exact hhold p.val.space p.val.time (mem_slab.mp p.property) q.val.space q.val.time
    (mem_slab.mp q.property)

private def mkSlabBCF {E : Type*} [NormedAddCommGroup E] {α : ℝ≥0} {t₀ t₁ : ℝ} (hα : 0 < α)
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hH : 0 ≤ H)
    (hbd : ∀ y, ∀ t ∈ Icc t₀ t₁, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
      ‖g y₁ s₁ - g y₂ s₂‖ ≤ H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) :
    slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ g p.val.space p.val.time)
    ((slab_holderWith hH hhold).continuous hα) M
    (fun p ↦ hbd p.val.space p.val.time (mem_slab.mp p.property))

private lemma mkSlabBCF_apply {E : Type*} [NormedAddCommGroup E] {α : ℝ≥0} {t₀ t₁ : ℝ} (hα : 0 < α)
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hH : 0 ≤ H)
    (hbd : ∀ y, ∀ t ∈ Icc t₀ t₁, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
      ‖g y₁ s₁ - g y₂ s₂‖ ≤ H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) :
    mkSlabBCF hα hH hbd hhold p = g p.val.space p.val.time := rfl

private def mkSlabHolder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}
    {t₀ t₁ : ℝ} (hα : 0 < α) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hH : 0 ≤ H)
    (hbd : ∀ y, ∀ t ∈ Icc t₀ t₁, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
      ‖g y₁ s₁ - g y₂ s₂‖ ≤ H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) E :=
  HolderSpace.ofBoundedContinuousFunction (mkSlabBCF hα hH hbd hhold)
    (by
      simpa only [mkSlabBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
        (slab_holderWith hH hhold).memHolder)

private lemma mkSlabHolder_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}
    {t₀ t₁ : ℝ} (hα : 0 < α) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hH : 0 ≤ H)
    (hbd : ∀ y, ∀ t ∈ Icc t₀ t₁, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
      ‖g y₁ s₁ - g y₂ s₂‖ ≤ H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) :
    mkSlabHolder hα hH hbd hhold p = g p.val.space p.val.time := by
  rw [mkSlabHolder, HolderSpace.ofBoundedContinuousFunction_apply, mkSlabBCF_apply]

private lemma norm_mkSlabHolder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}
    {t₀ t₁ : ℝ} (hα : 0 < α) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ}
    (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hbd : ∀ y, ∀ t ∈ Icc t₀ t₁, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
      ‖g y₁ s₁ - g y₂ s₂‖ ≤ H * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) :
    ‖mkSlabHolder hα hH hbd hhold‖ ≤ M + H := by
  rw [HolderSpace.norm_def, mkSlabHolder,
    HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
  have hsup : ‖mkSlabBCF hα hH hbd hhold‖ ≤ M := by
    refine (BoundedContinuousFunction.norm_le hM).2 fun p ↦ ?_
    rw [mkSlabBCF_apply]
    exact hbd p.val.space p.val.time (mem_slab.mp p.property)
  have hsemi : (nnHolderNorm α (mkSlabBCF hα hH hbd hhold : _ → _) : ℝ) ≤ H := by
    have hhw : HolderWith H.toNNReal α (mkSlabBCF hα hH hbd hhold : _ → _) :=
      slab_holderWith hH hhold
    exact (NNReal.coe_le_coe.mpr hhw.nnholderNorm_le).trans (by rw [Real.coe_toNNReal H hH])
  linarith

/-! ### Section 2: Odd-reflection estimate for block-diagonal constant operators -/

private lemma oddReflect_toParabolicC2HolderSpace (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {z dtz : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Dz : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {D2z : EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {M₀ M₁ M₂ M_t H₀ H₁ H₂ H_t : ℝ}
    (hz_init : ∀ y, 0 ≤ y (lastIdx hn) → z y t₀ = 0)
    (hz_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc t₀ t₁,
      z y t = 0 ∧ dtz y t = 0 ∧
      (∀ p, p ≠ lastIdx hn → Dz y t (EuclideanSpace.single p 1) = 0) ∧
      (∀ p q, (p ≠ lastIdx hn ∧ q ≠ lastIdx hn) ∨ (p = lastIdx hn ∧ q = lastIdx hn) →
        D2z y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = 0))
    (hDz_fd : ∀ y, 0 < y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁,
      HasFDerivAt (fun x ↦ z x t) (Dz y t) y)
    (hD2z_fd : ∀ y, 0 < y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁,
      HasFDerivAt (fun x ↦ Dz x t) (D2z y t) y)
    (hdt_fd : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt (z y) (dtz y t) (Icc t₀ t₁) t)
    (hsup₀ : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁, |z y t| ≤ M₀)
    (hsup₁ : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁, ‖Dz y t‖ ≤ M₁)
    (hsup₂ : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁, ‖D2z y t‖ ≤ M₂)
    (hsupt : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁, |dtz y t| ≤ M_t)
    (hhold₀ : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ s₁ ∈ Icc t₀ t₁,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ s₂ ∈ Icc t₀ t₁,
        |z y₁ s₁ - z y₂ s₂| ≤ H₀ * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ))
    (hhold₁ : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ s₁ ∈ Icc t₀ t₁,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ s₂ ∈ Icc t₀ t₁,
        ‖Dz y₁ s₁ - Dz y₂ s₂‖ ≤ H₁ * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ))
    (hhold₂ : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ s₁ ∈ Icc t₀ t₁,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ s₂ ∈ Icc t₀ t₁,
        ‖D2z y₁ s₁ - D2z y₂ s₂‖ ≤ H₂ * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ))
    (hholdt : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ s₁ ∈ Icc t₀ t₁,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ s₂ ∈ Icc t₀ t₁,
        |dtz y₁ s₁ - dtz y₂ s₂| ≤ H_t * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) :
    ∃ Z : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht,
      ParabolicC2HolderSpace.spatialTraceL ⟨t₀, left_mem_Icc.mpr ht.le⟩ Z = 0 ∧
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁,
        Z p = reflectExt hn reflIso0 z p.val.space p.val.time ∧
        ParabolicC2HolderSpace.spatialSecondFDerivL Z p =
          reflectExt hn (reflIso2 hn) D2z p.val.space p.val.time ∧
        ParabolicC2HolderSpace.timeDerivL Z p =
          reflectExt hn reflIso0 dtz p.val.space p.val.time) := by
  have hH₀ : 0 ≤ H₀ := nonneg_of_halfSpace_holder hn (α := α) ht (g := z)
    fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦ by
      simpa [Real.norm_eq_abs] using hhold₀ y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂
  have hH₁ : 0 ≤ H₁ := nonneg_of_halfSpace_holder hn ht hhold₁
  have hH₂ : 0 ≤ H₂ := nonneg_of_halfSpace_holder hn ht hhold₂
  have hHt : 0 ≤ H_t := nonneg_of_halfSpace_holder hn (α := α) ht (g := dtz)
    fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦ by
      simpa [Real.norm_eq_abs] using hholdt y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂
  have hcomp0 : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc t₀ t₁, reflIso0 (z y t) = z y t :=
    fun y hy t ht' ↦ by simp [reflIso0_apply, (hz_bdy y hy t ht').1]
  have hcomp_dt : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc t₀ t₁, reflIso0 (dtz y t) = dtz y t :=
    fun y hy t ht' ↦ by simp [reflIso0_apply, (hz_bdy y hy t ht').2.1]
  have hcomp1 : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc t₀ t₁, reflIso1 hn (Dz y t) = Dz y t := by
    intro y hy t ht'
    ext v
    have hv : v = ∑ p : Fin n, v p • EuclideanSpace.single p 1 := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    rw [reflIso1_apply, reflLast_single hn p]
    by_cases hp : p = lastIdx hn
    · simp [hp]
    · simp only [hp, ↓reduceIte, (hz_bdy y hy t ht').2.2.1 p hp, neg_zero]
  have hcomp2 : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc t₀ t₁,
      reflIso2 hn (D2z y t) = D2z y t := by
    intro y hy t ht'
    have hbasis : ∀ p q : Fin n,
        reflIso2 hn (D2z y t) (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
          D2z y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := fun p q ↦ by
      rw [reflIso2_apply, reflLast_single hn p, reflLast_single hn q]
      by_cases hp : p = lastIdx hn <;> by_cases hq : q = lastIdx hn
      · simp only [hp, hq, ↓reduceIte, map_neg, neg_apply, neg_neg]
        rw [(hz_bdy y hy t ht').2.2.2 (lastIdx hn) (lastIdx hn) (Or.inr ⟨rfl, rfl⟩), neg_zero]
      · simp [hp, hq]
      · simp [hp, hq]
      · simp only [hp, hq, ↓reduceIte]
        rw [(hz_bdy y hy t ht').2.2.2 p q (Or.inl ⟨hp, hq⟩), neg_zero]
    ext v₁ v₂
    have hv1 : v₁ = ∑ p : Fin n, v₁ p • EuclideanSpace.single p 1 := by
      ext j; simp [Pi.single_apply]
    have hv2 : v₂ = ∑ q : Fin n, v₂ q • EuclideanSpace.single q 1 := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hv1, hv2]
    conv_rhs => rw [hv1, hv2]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, hbasis]
  obtain ⟨hZ_bd, hZ_h⟩ := reflectExt_bounds hn reflIso0 hH₀
    (fun y hy t ht' ↦ by simpa [Real.norm_eq_abs] using hsup₀ y hy t ht')
    (fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦ by
      simpa [Real.norm_eq_abs] using hhold₀ y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂) hcomp0
  obtain ⟨hDZ_bd, hDZ_h⟩ := reflectExt_bounds hn (reflIso1 hn) hH₁ hsup₁ hhold₁ hcomp1
  obtain ⟨hD2Z_bd, hD2Z_h⟩ := reflectExt_bounds hn (reflIso2 hn) hH₂ hsup₂ hhold₂ hcomp2
  obtain ⟨hdtZ_bd, hdtZ_h⟩ := reflectExt_bounds hn reflIso0 hHt
    (fun y hy t ht' ↦ by simpa [Real.norm_eq_abs] using hsupt y hy t ht')
    (fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦ by
      simpa [Real.norm_eq_abs] using hholdt y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂) hcomp_dt
  let u_bcf := mkSlabBCF hα (by positivity) hZ_bd hZ_h
  let ux_bcf := mkSlabBCF hα (by positivity) hDZ_bd hDZ_h
  let uxx_hs := mkSlabHolder hα (by positivity) hD2Z_bd hD2Z_h
  let ut_hs := mkSlabHolder hα (by positivity) hdtZ_bd hdtZ_h
  have hcont_slice : ∀ {E : Type} [NormedAddCommGroup E]
      (f : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ →ᵇ E) (t : Icc t₀ t₁),
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ f (slabMk x t)) :=
    fun f t ↦ f.continuous.comp (by fun_prop)
  have hHop : IsOpen {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastIdx hn)} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx hn)).continuous
  have hHneg : IsOpen {x : EuclideanSpace ℝ (Fin n) | x (lastIdx hn) < 0} :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx hn)).continuous continuous_const
  have hil_eq : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = lastIdx hn :=
    Fin.ext (lastIdx_val hn).symm
  have hx_fd : ∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (fun y ↦ u_bcf (slabMk y t)) (ux_bcf (slabMk x t)) x := fun t x ↦ by
    refine hasFDerivAt_of_ne_last_continuous hn
      (hcont_slice u_bcf t) ((hcont_slice ux_bcf t).continuousAt) fun y hy ↦ ?_
    rw [hil_eq] at hy
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · have hev : (fun q ↦ u_bcf (slabMk q t)) =ᶠ[𝓝 y] fun q ↦ -z (reflLast hn q) t.val :=
        Filter.eventually_of_mem (hHneg.mem_nhds hneg) fun q hq ↦ by
          dsimp only [u_bcf]
          rw [mkSlabBCF_apply, space_slabMk, time_slabMk,
            reflectExt_of_neg hn reflIso0 z hq t.val, reflIso0_apply]
      have hRy_pos : 0 < reflLast hn y (lastIdx hn) := by
        simp only [reflLast_apply, ↓reduceIte]; linarith
      have hfd1 := ((hDz_fd (reflLast hn y) hRy_pos t.val t.property).comp y
        (reflLast hn).toContinuousLinearMap.hasFDerivAt).neg
      have hval : ux_bcf (slabMk y t) = -(Dz (reflLast hn y) t.val).comp
          (reflLast hn).toContinuousLinearMap := by
        dsimp only [ux_bcf]
        rw [mkSlabBCF_apply, space_slabMk, time_slabMk,
          reflectExt_of_neg hn (reflIso1 hn) Dz hneg t.val]
        rfl
      rw [hval]
      exact hfd1.congr_of_eventuallyEq hev
    · have hev : (fun q ↦ u_bcf (slabMk q t)) =ᶠ[𝓝 y] fun q ↦ z q t.val :=
        Filter.eventually_of_mem (hHop.mem_nhds hpos) fun q hq ↦ by
          dsimp only [u_bcf]
          rw [mkSlabBCF_apply, space_slabMk, time_slabMk,
            reflectExt_of_nonneg hn reflIso0 z (le_of_lt hq) t.val]
      have hval : ux_bcf (slabMk y t) = Dz y t.val := by
        dsimp only [ux_bcf]
        rw [mkSlabBCF_apply, space_slabMk, time_slabMk,
          reflectExt_of_nonneg hn (reflIso1 hn) Dz hpos.le t.val]
      rw [hval]
      exact (hDz_fd y hpos t.val t.property).congr_of_eventuallyEq hev
  have hxx_fd : ∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (fun y ↦ ux_bcf (slabMk y t)) (uxx_hs (slabMk x t)) x := fun t x ↦ by
    rw [← HolderSpace.coe_toBoundedContinuousFunction uxx_hs]
    refine hasFDerivAt_of_ne_last_continuous hn
      (hcont_slice ux_bcf t) ((hcont_slice uxx_hs.toBoundedContinuousFunction t).continuousAt)
      fun y hy ↦ by
        rw [hil_eq] at hy
        rw [HolderSpace.coe_toBoundedContinuousFunction]
        rcases lt_or_gt_of_ne hy with hneg | hpos
        · have hev : (fun q ↦ ux_bcf (slabMk q t)) =ᶠ[𝓝 y]
              fun q ↦ reflIso1 hn (Dz (reflLast hn q) t.val) :=
            Filter.eventually_of_mem (hHneg.mem_nhds hneg) fun q hq ↦ by
              dsimp only [ux_bcf]
              rw [mkSlabBCF_apply, space_slabMk, time_slabMk,
                reflectExt_of_neg hn (reflIso1 hn) Dz hq t.val]
          have hRy_pos : 0 < reflLast hn y (lastIdx hn) := by
            simp only [reflLast_apply, ↓reduceIte]; linarith
          have hfd1 := (reflIso1 hn).toContinuousLinearMap.hasFDerivAt.comp y
            ((hD2z_fd (reflLast hn y) hRy_pos t.val t.property).comp y
              (reflLast hn).toContinuousLinearMap.hasFDerivAt)
          have hval : uxx_hs (slabMk y t) =
              (reflIso1 hn).toContinuousLinearMap.comp
                ((D2z (reflLast hn y) t.val).comp (reflLast hn).toContinuousLinearMap) := by
            dsimp only [uxx_hs]
            rw [mkSlabHolder_apply, space_slabMk, time_slabMk,
              reflectExt_of_neg hn (reflIso2 hn) D2z hneg t.val]
            rfl
          rw [hval]
          exact hfd1.congr_of_eventuallyEq hev
        · have hev : (fun q ↦ ux_bcf (slabMk q t)) =ᶠ[𝓝 y] fun q ↦ Dz q t.val :=
            Filter.eventually_of_mem (hHop.mem_nhds hpos) fun q hq ↦ by
              dsimp only [ux_bcf]
              rw [mkSlabBCF_apply, space_slabMk, time_slabMk,
                reflectExt_of_nonneg hn (reflIso1 hn) Dz (le_of_lt hq) t.val]
          have hval : uxx_hs (slabMk y t) = D2z y t.val := by
            dsimp only [uxx_hs]
            rw [mkSlabHolder_apply, space_slabMk, time_slabMk,
              reflectExt_of_nonneg hn (reflIso2 hn) D2z hpos.le t.val]
          rw [hval]
          exact (hD2z_fd y hpos t.val t.property).congr_of_eventuallyEq hev
  have ht_fd : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : Icc t₀ t₁),
      HasDerivWithinAt (ParabolicC2HolderSpace.timeExtension ht.le u_bcf x)
        (ut_hs (slabMk x t)) (Icc t₀ t₁) t := fun x t ↦ by
    have hcongr : EqOn (ParabolicC2HolderSpace.timeExtension ht.le u_bcf x)
        (fun s ↦ reflectExt hn reflIso0 z x s) (Icc t₀ t₁) := fun s hs ↦ by
      rw [show s = (⟨s, hs⟩ : Icc t₀ t₁) from rfl,
        ParabolicC2HolderSpace.timeExtension_of_mem ht.le u_bcf x ⟨s, hs⟩]
      dsimp only [u_bcf]
      rw [mkSlabBCF_apply, space_slabMk, time_slabMk]
    have hraw : HasDerivWithinAt (fun s ↦ reflectExt hn reflIso0 z x s)
        (reflectExt hn reflIso0 dtz x t.val) (Icc t₀ t₁) t.val := by
      by_cases hx : 0 ≤ x (lastIdx hn)
      · simpa only [reflectExt, hx, ↓reduceIte] using hdt_fd x hx t.val t.property
      · have hRx : 0 ≤ reflLast hn x (lastIdx hn) := by
          simp only [reflLast_apply, ↓reduceIte]; linarith [lt_of_not_ge hx]
        simpa only [reflectExt, hx, ↓reduceIte, reflIso0_apply] using
          (hdt_fd (reflLast hn x) hRx t.val t.property).fun_neg
    have hut_val : ut_hs (slabMk x t) = reflectExt hn reflIso0 dtz x t.val := by
      dsimp only [ut_hs]; rw [mkSlabHolder_apply, space_slabMk, time_slabMk]
    rw [hut_val]
    exact hraw.congr hcongr (hcongr t.property)
  let Z : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht :=
    ParabolicC2HolderSpace.mk u_bcf ux_bcf uxx_hs ut_hs hx_fd hxx_fd ht_fd
  refine ⟨Z, ?_, fun p ↦ ?_⟩
  · apply CkHolderSpace.ext
    intro x
    rw [ParabolicC2HolderSpace.spatialTraceL_apply, CkHolderSpace.coe_zero, Pi.zero_apply]
    dsimp only [Z]
    rw [ParabolicC2HolderSpace.valueL_mk]
    dsimp only [u_bcf]
    rw [mkSlabBCF_apply, space_slabMk, time_slabMk]
    dsimp only [reflectExt]
    split_ifs with hx
    · exact hz_init x hx
    · rw [hz_init (reflLast hn x)
          (by simp only [reflLast_apply, ↓reduceIte]; linarith [lt_of_not_ge hx]),
        map_zero]
  · refine ⟨?_, ?_, ?_⟩
    · dsimp only [Z]; rw [ParabolicC2HolderSpace.valueL_mk]; rfl
    · dsimp only [Z]; rw [ParabolicC2HolderSpace.spatialSecondFDerivL_mk, mkSlabHolder_apply]
    · dsimp only [Z]; rw [ParabolicC2HolderSpace.timeDerivL_mk, mkSlabHolder_apply]

/-- **Odd-reflection Schauder estimate for block-diagonal constant operators.**
For any constant uniformly parabolic matrix `B` with `B_{p, n-1} = B_{n-1, q} = 0` (`p, q ≠ n-1`),
any closed time slab `[t₀, t₁]` (`t₀ < t₁`), and any half-space function `z` vanishing at `t = t₀`
and compatible with odd reflection on `{y_{n-1} = 0}`, `[D²z]_α + [∂_t z]_α` on `H_cl × [t₀, t₁]`
is bounded by `C_ref(n, α, lam_B, Lam_B) * (1 + (t₁ - t₀)) * (M_L + H_L)`. -/
theorem oddReflect_parabolic_estimate (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam_B Lam_B : ℝ} (hlamB : 0 < lam_B) :
    ∃ C_ref > 0,
      ∀ {t₀ t₁ : ℝ}, t₀ < t₁ →
        ∀ {B : Matrix (Fin n) (Fin n) ℝ}
          {z dtz : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
          {Dz : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
          {D2z : EuclideanSpace ℝ (Fin n) → ℝ →
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
          {M₀ M₁ M₂ M_t H₀ H₁ H₂ H_t M_L H_L : ℝ},
          (∀ ξ : EuclideanSpace ℝ (Fin n),
            lam_B * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ ∧ B.toQuadraticForm' ξ ≤ Lam_B * ‖ξ‖ ^ 2) →
          (∀ p, p ≠ lastIdx hn → B p (lastIdx hn) = 0) →
          (∀ q, q ≠ lastIdx hn → B (lastIdx hn) q = 0) →
          (∀ y, 0 ≤ y (lastIdx hn) → z y t₀ = 0) →
          (∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc t₀ t₁,
            z y t = 0 ∧ dtz y t = 0 ∧
            (∀ p, p ≠ lastIdx hn → Dz y t (EuclideanSpace.single p 1) = 0) ∧
            (∀ p q, (p ≠ lastIdx hn ∧ q ≠ lastIdx hn) ∨ (p = lastIdx hn ∧ q = lastIdx hn) →
              D2z y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = 0)) →
          (∀ y, 0 < y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁,
            HasFDerivAt (fun x ↦ z x t) (Dz y t) y) →
          (∀ y, 0 < y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁,
            HasFDerivAt (fun x ↦ Dz x t) (D2z y t) y) →
          (∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁,
            HasDerivWithinAt (z y) (dtz y t) (Icc t₀ t₁) t) →
          (∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁, |z y t| ≤ M₀) →
          (∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁, ‖Dz y t‖ ≤ M₁) →
          (∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁, ‖D2z y t‖ ≤ M₂) →
          (∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁, |dtz y t| ≤ M_t) →
          (∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ s₁ ∈ Icc t₀ t₁,
            ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ s₂ ∈ Icc t₀ t₁,
              |z y₁ s₁ - z y₂ s₂| ≤ H₀ * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) →
          (∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ s₁ ∈ Icc t₀ t₁,
            ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ s₂ ∈ Icc t₀ t₁,
              ‖Dz y₁ s₁ - Dz y₂ s₂‖ ≤ H₁ * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) →
          (∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ s₁ ∈ Icc t₀ t₁,
            ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ s₂ ∈ Icc t₀ t₁,
              ‖D2z y₁ s₁ - D2z y₂ s₂‖ ≤ H₂ * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) →
          (∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ s₁ ∈ Icc t₀ t₁,
            ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ s₂ ∈ Icc t₀ t₁,
              |dtz y₁ s₁ - dtz y₂ s₂| ≤ H_t * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) →
          let LBz : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
            dtz y t -
              ∑ p, ∑ q, B p q * D2z y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
          (∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc t₀ t₁, |LBz y t| ≤ M_L) →
          (∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ s₁ ∈ Icc t₀ t₁,
            ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ s₂ ∈ Icc t₀ t₁,
              |LBz y₁ s₁ - LBz y₂ s₂| ≤ H_L * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) →
          ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ s₁ ∈ Icc t₀ t₁,
            ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ s₂ ∈ Icc t₀ t₁,
              ‖D2z y₁ s₁ - D2z y₂ s₂‖ + |dtz y₁ s₁ - dtz y₂ s₂| ≤
                C_ref * (1 + (t₁ - t₀)) * (M_L + H_L) *
                  parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := by
  obtain ⟨C_gl, hCgl_nn, hgl⟩ :=
    PaperLib.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_const_slab
      (ι := Fin n)
      hα hα1 (Lam := Lam_B) hlamB
  refine ⟨2 * C_gl + 1, by positivity, ?_⟩
  intro t₀ t₁ ht B z dtz Dz D2z M₀ M₁ M₂ M_t H₀ H₁ H₂ H_t M_L H_L
    hB hB_off_r hB_off_l hz_init hz_bdy hDz_fd hD2z_fd hdt_fd
    hsup₀ hsup₁ hsup₂ hsupt hhold₀ hhold₁ hhold₂ hholdt LBz hLBz_sup hLBz_h
  have hML : 0 ≤ M_L := nonneg_of_halfSpace_sup hn ht (g := LBz) fun y hy t ht' ↦ by
    simpa [Real.norm_eq_abs] using hLBz_sup y hy t ht'
  have hHL : 0 ≤ H_L := nonneg_of_halfSpace_holder hn (α := α) ht (g := LBz)
    fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦ by
      simpa [Real.norm_eq_abs] using hLBz_h y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂
  obtain ⟨Z, hZ_tr, hZ_eq⟩ := oddReflect_toParabolicC2HolderSpace hn hα ht
    hz_init hz_bdy hDz_fd hD2z_fd hdt_fd hsup₀ hsup₁ hsup₂ hsupt hhold₀ hhold₁ hhold₂ hholdt
  have hLBz_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc t₀ t₁, LBz y t = 0 := by
    intro y hy t ht'
    have hzb := hz_bdy y hy t ht'
    dsimp only [LBz]
    rw [hzb.2.1, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hp : p = lastIdx hn <;> by_cases hq : q = lastIdx hn
    · rw [hzb.2.2.2 p q (Or.inr ⟨hp, hq⟩), mul_zero]
    · rw [hp, hB_off_l q hq, zero_mul]
    · rw [hq, hB_off_r p hp, zero_mul]
    · rw [hzb.2.2.2 p q (Or.inl ⟨hp, hq⟩), mul_zero]
  have hLZ_apply : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁,
      ParabolicC2HolderSpace.euclideanParabolicOperatorL hα1.le
        (fun i j ↦ HolderSpace.const (B i j)) 0 0 Z p =
        reflectExt hn reflIso0 LBz p.val.space p.val.time := by
    intro p
    rw [ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply]
    simp only [HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, (hZ_eq p).2.1, (hZ_eq p).2.2]
    dsimp only [reflectExt, LBz]
    split_ifs with hx
    · rfl
    · rw [reflIso0_apply, reflIso0_apply]
      have hsum : ∑ i : Fin n, ∑ j : Fin n,
          B i j * reflIso2 hn (D2z (reflLast hn p.val.space) p.val.time)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          -(∑ i : Fin n, ∑ j : Fin n,
            B i j * D2z (reflLast hn p.val.space) p.val.time
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [reflIso2_apply, reflLast_single hn i, reflLast_single hn j]
        by_cases hi : i = lastIdx hn <;> by_cases hj : j = lastIdx hn
        · simp [hi, hj]
        · simp [hi, hj, hB_off_l j hj]
        · simp [hi, hj, hB_off_r i hi]
        · simp [hi, hj]
      rw [hsum]; ring
  obtain ⟨hLZ_bd, hLZ_h⟩ := reflectExt_bounds hn reflIso0 hHL
    (fun y hy t ht' ↦ by simpa [Real.norm_eq_abs] using hLBz_sup y hy t ht')
    (fun y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂ ↦ by
      simpa [Real.norm_eq_abs] using hLBz_h y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂)
    (fun y hy t ht' ↦ by simp [reflIso0_apply, hLBz_bdy y hy t ht'])
  have hLZ_norm : ‖ParabolicC2HolderSpace.euclideanParabolicOperatorL hα1.le
      (fun i j ↦ HolderSpace.const (B i j)) 0 0 Z‖ ≤ M_L + 2 * H_L := by
    have heq : ParabolicC2HolderSpace.euclideanParabolicOperatorL hα1.le
        (fun i j ↦ HolderSpace.const (B i j)) 0 0 Z =
        mkSlabHolder hα (by positivity) hLZ_bd hLZ_h := by
      ext p; rw [hLZ_apply p, mkSlabHolder_apply]
    rw [heq]
    exact norm_mkSlabHolder_le hα hML (by positivity) hLZ_bd hLZ_h
  have hlen_pos : 0 < 1 + (t₁ - t₀) := by linarith
  have hZ_norm : ‖Z‖ ≤ 2 * C_gl * (1 + (t₁ - t₀)) * (M_L + H_L) := by
    have h1 := hgl ht B (fun ξ ↦ (hB ξ).1) (fun ξ ↦ (hB ξ).2) Z
    rw [hZ_tr, norm_zero, add_zero] at h1
    calc ‖Z‖ ≤ C_gl * (1 + (t₁ - t₀)) * (M_L + 2 * H_L) :=
          h1.trans (mul_le_mul_of_nonneg_left hLZ_norm (by positivity))
      _ ≤ C_gl * (1 + (t₁ - t₀)) * (2 * (M_L + H_L)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * C_gl * (1 + (t₁ - t₀)) * (M_L + H_L) := by ring
  intro y₁ hy₁ s₁ hs₁ y₂ hy₂ s₂ hs₂
  let p₁ : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ := slabMk y₁ ⟨s₁, hs₁⟩
  let p₂ : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ := slabMk y₂ ⟨s₂, hs₂⟩
  have h1 := holderSpace_norm_sub_le (ParabolicC2HolderSpace.spatialSecondFDerivL Z) p₁ p₂
  have h2 := holderSpace_norm_sub_le (ParabolicC2HolderSpace.timeDerivL Z) p₁ p₂
  rw [(hZ_eq p₁).2.1, (hZ_eq p₂).2.1, dist_slab_eq_parabolicDist] at h1
  rw [(hZ_eq p₁).2.2, (hZ_eq p₂).2.2, Real.norm_eq_abs, dist_slab_eq_parabolicDist] at h2
  have h1' : ‖D2z y₁ s₁ - D2z y₂ s₂‖ ≤
      ‖ParabolicC2HolderSpace.spatialSecondFDerivL Z‖ *
        parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := by
    simpa [p₁, p₂, reflectExt_of_nonneg hn (reflIso2 hn) D2z hy₁,
      reflectExt_of_nonneg hn (reflIso2 hn) D2z hy₂] using h1
  have h2' : |dtz y₁ s₁ - dtz y₂ s₂| ≤
      ‖ParabolicC2HolderSpace.timeDerivL Z‖ * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := by
    simpa [p₁, p₂, reflectExt_of_nonneg hn reflIso0 dtz hy₁,
      reflectExt_of_nonneg hn reflIso0 dtz hy₂] using h2
  have hsum := ParabolicC2HolderSpace.norm_spatialSecondFDerivL_add_norm_timeDerivL_le Z
  have hdα_nn : 0 ≤ parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) :=
    Real.rpow_nonneg (parabolicDist_nonneg _ _) _
  have hprod_nn : 0 ≤ (1 + (t₁ - t₀)) * (M_L + H_L) := by positivity
  calc ‖D2z y₁ s₁ - D2z y₂ s₂‖ + |dtz y₁ s₁ - dtz y₂ s₂|
      ≤ (‖ParabolicC2HolderSpace.spatialSecondFDerivL Z‖ +
          ‖ParabolicC2HolderSpace.timeDerivL Z‖) * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := by
        linarith
    _ ≤ ‖Z‖ * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := mul_le_mul_of_nonneg_right hsum hdα_nn
    _ ≤ (2 * C_gl + 1) * (1 + (t₁ - t₀)) * (M_L + H_L) *
          parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hdα_nn

/-! ### Section 3: Whole-space constant-coefficient parabolic Schauder estimate -/

/-- **Constant-coefficient whole-space parabolic `C^{2,α}` a priori estimate.**
For every constant uniformly parabolic matrix `A`, every closed time slab `[t₀, t₁]` (`t₀ < t₁`),
and every sufficiently regular function `w` on `ℝⁿ × [t₀, t₁]` vanishing at `t = t₀`, the
`α`-Hölder seminorms of `D²w` and `∂_t w` are bounded by
`C_int(n, α, lam, Lam) * (1 + (t₁ - t₀)) * (M_F + H_F)`. -/
theorem constant_coeff_interior_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C_int > 0,
      ∀ {t₀ t₁ : ℝ}, t₀ < t₁ →
        ∀ {A : Matrix (Fin n) (Fin n) ℝ}
          {w dtw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
          {Dw : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
          {D2w : EuclideanSpace ℝ (Fin n) → ℝ →
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
          {M₀ M₁ M₂ M_t H₀ H₁ H₂ H_t M_F H_F : ℝ},
          (∀ ξ : EuclideanSpace ℝ (Fin n),
            lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ ∧ A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
          (∀ y, w y t₀ = 0) →
          (∀ y, ∀ t ∈ Icc t₀ t₁, HasFDerivAt (fun x ↦ w x t) (Dw y t) y) →
          (∀ y, ∀ t ∈ Icc t₀ t₁, HasFDerivAt (fun x ↦ Dw x t) (D2w y t) y) →
          (∀ y, ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (w y) (dtw y t) (Icc t₀ t₁) t) →
          (∀ y, ∀ t ∈ Icc t₀ t₁, |w y t| ≤ M₀) →
          (∀ y, ∀ t ∈ Icc t₀ t₁, ‖Dw y t‖ ≤ M₁) →
          (∀ y, ∀ t ∈ Icc t₀ t₁, ‖D2w y t‖ ≤ M₂) →
          (∀ y, ∀ t ∈ Icc t₀ t₁, |dtw y t| ≤ M_t) →
          (∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
            |w y₁ s₁ - w y₂ s₂| ≤ H₀ * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) →
          (∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
            ‖Dw y₁ s₁ - Dw y₂ s₂‖ ≤ H₁ * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) →
          (∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
            ‖D2w y₁ s₁ - D2w y₂ s₂‖ ≤ H₂ * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) →
          (∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
            |dtw y₁ s₁ - dtw y₂ s₂| ≤ H_t * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) →
          let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
            dtw y t -
              ∑ i, ∑ j, A i j * D2w y t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
          (∀ y, ∀ t ∈ Icc t₀ t₁, |F y t| ≤ M_F) →
          (∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
            |F y₁ s₁ - F y₂ s₂| ≤ H_F * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ)) →
          ∀ y₁, ∀ s₁ ∈ Icc t₀ t₁, ∀ y₂, ∀ s₂ ∈ Icc t₀ t₁,
            ‖D2w y₁ s₁ - D2w y₂ s₂‖ + |dtw y₁ s₁ - dtw y₂ s₂| ≤
              C_int * (1 + (t₁ - t₀)) * (M_F + H_F) *
                parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := by
  obtain ⟨C_gl, hCgl_nn, hgl⟩ :=
    PaperLib.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_const_slab
      (ι := Fin n)
      hα hα1 (Lam := Lam) hlam
  refine ⟨C_gl + 1, by positivity, ?_⟩
  intro t₀ t₁ ht A w dtw Dw D2w M₀ M₁ M₂ M_t H₀ H₁ H₂ H_t M_F H_F
    hA hw_init hDw_fd hD2w_fd hdt_fd hsup₀ hsup₁ hsup₂ hsupt
    hhold₀ hhold₁ hhold₂ hholdt F hF_bd hF_h
  have hH₀ : 0 ≤ H₀ := nonneg_of_slab_holder (α := α) ht (g := w)
    fun y₁ s₁ hs₁ y₂ s₂ hs₂ ↦ by
      simpa [Real.norm_eq_abs] using hhold₀ y₁ s₁ hs₁ y₂ s₂ hs₂
  have hH₁ : 0 ≤ H₁ := nonneg_of_slab_holder ht hhold₁
  have hH₂ : 0 ≤ H₂ := nonneg_of_slab_holder ht hhold₂
  have hHt : 0 ≤ H_t := nonneg_of_slab_holder (α := α) ht (g := dtw)
    fun y₁ s₁ hs₁ y₂ s₂ hs₂ ↦ by
      simpa [Real.norm_eq_abs] using hholdt y₁ s₁ hs₁ y₂ s₂ hs₂
  have hMF : 0 ≤ M_F := nonneg_of_slab_sup ht (g := F) fun y t ht' ↦ by
    simpa [Real.norm_eq_abs] using hF_bd y t ht'
  have hHF : 0 ≤ H_F := nonneg_of_slab_holder (α := α) ht (g := F)
    fun y₁ s₁ hs₁ y₂ s₂ hs₂ ↦ by
      simpa [Real.norm_eq_abs] using hF_h y₁ s₁ hs₁ y₂ s₂ hs₂
  let u_bcf := mkSlabBCF (g := w) hα hH₀
    (fun y t ht' ↦ by simpa [Real.norm_eq_abs] using hsup₀ y t ht')
    (fun y₁ s₁ hs₁ y₂ s₂ hs₂ ↦ by simpa [Real.norm_eq_abs] using hhold₀ y₁ s₁ hs₁ y₂ s₂ hs₂)
  let ux_bcf := mkSlabBCF (g := Dw) hα hH₁ hsup₁ hhold₁
  let uxx_hs := mkSlabHolder (g := D2w) hα hH₂ hsup₂ hhold₂
  let ut_hs := mkSlabHolder (g := dtw) hα hHt
    (fun y t ht' ↦ by simpa [Real.norm_eq_abs] using hsupt y t ht')
    (fun y₁ s₁ hs₁ y₂ s₂ hs₂ ↦ by simpa [Real.norm_eq_abs] using hholdt y₁ s₁ hs₁ y₂ s₂ hs₂)
  let W_c2 : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht :=
    ParabolicC2HolderSpace.mk u_bcf ux_bcf uxx_hs ut_hs
      (fun t x ↦ by
        have h1 : (fun y ↦ u_bcf (slabMk y t)) = fun y ↦ w y t.val :=
          funext fun y ↦ by dsimp only [u_bcf]; rw [mkSlabBCF_apply, space_slabMk, time_slabMk]
        have h2 : ux_bcf (slabMk x t) = Dw x t.val := by
          dsimp only [ux_bcf]; rw [mkSlabBCF_apply, space_slabMk, time_slabMk]
        rw [h1, h2]; exact hDw_fd x t.val t.property)
      (fun t x ↦ by
        have h1 : (fun y ↦ ux_bcf (slabMk y t)) = fun y ↦ Dw y t.val :=
          funext fun y ↦ by dsimp only [ux_bcf]; rw [mkSlabBCF_apply, space_slabMk, time_slabMk]
        have h2 : uxx_hs (slabMk x t) = D2w x t.val := by
          dsimp only [uxx_hs]; rw [mkSlabHolder_apply, space_slabMk, time_slabMk]
        rw [h1, h2]; exact hD2w_fd x t.val t.property)
      (fun x t ↦ by
        have h2 : ut_hs (slabMk x t) = dtw x t.val := by
          dsimp only [ut_hs]; rw [mkSlabHolder_apply, space_slabMk, time_slabMk]
        rw [h2]
        exact (hdt_fd x t.val t.property).congr
          (fun s hs ↦ by
            rw [show s = (⟨s, hs⟩ : Icc t₀ t₁) from rfl,
              ParabolicC2HolderSpace.timeExtension_of_mem ht.le u_bcf x ⟨s, hs⟩]
            dsimp only [u_bcf]; rw [mkSlabBCF_apply, space_slabMk, time_slabMk])
          (by
            rw [ParabolicC2HolderSpace.timeExtension_of_mem ht.le u_bcf x t]
            dsimp only [u_bcf]; rw [mkSlabBCF_apply, space_slabMk, time_slabMk]))
  have htr : ParabolicC2HolderSpace.spatialTraceL ⟨t₀, left_mem_Icc.mpr ht.le⟩ W_c2 = 0 := by
    apply CkHolderSpace.ext; intro x
    rw [ParabolicC2HolderSpace.spatialTraceL_apply, CkHolderSpace.coe_zero, Pi.zero_apply]
    dsimp only [W_c2]
    rw [ParabolicC2HolderSpace.valueL_mk]
    dsimp only [u_bcf]
    rw [mkSlabBCF_apply, space_slabMk, time_slabMk]
    exact hw_init x
  have hF_hs : ParabolicC2HolderSpace.euclideanParabolicOperatorL hα1.le
      (fun i j ↦ HolderSpace.const (A i j)) 0 0 W_c2 =
      mkSlabHolder (g := F) hα hHF (fun y t ht' ↦ by simpa [Real.norm_eq_abs] using hF_bd y t ht')
        (fun y₁ s₁ hs₁ y₂ s₂ hs₂ ↦ by
          simpa [Real.norm_eq_abs] using hF_h y₁ s₁ hs₁ y₂ s₂ hs₂) := by
    ext p
    rw [ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply, mkSlabHolder_apply]
    dsimp only [W_c2]
    rw [ParabolicC2HolderSpace.timeDerivL_mk, ParabolicC2HolderSpace.spatialSecondFDerivL_mk]
    simp only [HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, ut_hs, uxx_hs, mkSlabHolder_apply, F]
  have hlen_pos : 0 < 1 + (t₁ - t₀) := by linarith
  have hW_norm : ‖W_c2‖ ≤ C_gl * (1 + (t₁ - t₀)) * (M_F + H_F) := by
    have h1 := hgl ht A (fun ξ ↦ (hA ξ).1) (fun ξ ↦ (hA ξ).2) W_c2
    rw [htr, norm_zero, add_zero, hF_hs] at h1
    have h3 := norm_mkSlabHolder_le (g := F) hα hMF hHF
      (fun y t ht' ↦ by simpa [Real.norm_eq_abs] using hF_bd y t ht')
      (fun y₁ s₁ hs₁ y₂ s₂ hs₂ ↦ by simpa [Real.norm_eq_abs] using hF_h y₁ s₁ hs₁ y₂ s₂ hs₂)
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  intro y₁ s₁ hs₁ y₂ s₂ hs₂
  let p₁ : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ := slabMk y₁ ⟨s₁, hs₁⟩
  let p₂ : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁ := slabMk y₂ ⟨s₂, hs₂⟩
  have h1 := holderSpace_norm_sub_le (ParabolicC2HolderSpace.spatialSecondFDerivL W_c2) p₁ p₂
  have h2 := holderSpace_norm_sub_le (ParabolicC2HolderSpace.timeDerivL W_c2) p₁ p₂
  rw [dist_slab_eq_parabolicDist] at h1 h2
  rw [Real.norm_eq_abs] at h2
  have hsum := ParabolicC2HolderSpace.norm_spatialSecondFDerivL_add_norm_timeDerivL_le W_c2
  have hdα_nn : 0 ≤ parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) :=
    Real.rpow_nonneg (parabolicDist_nonneg _ _) _
  have h1' : ‖D2w y₁ s₁ - D2w y₂ s₂‖ ≤
      ‖ParabolicC2HolderSpace.spatialSecondFDerivL W_c2‖ *
        parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := by
    simpa only [W_c2, ParabolicC2HolderSpace.spatialSecondFDerivL_mk, uxx_hs, mkSlabHolder_apply,
      p₁, p₂, space_slabMk, time_slabMk] using h1
  have h2' : |dtw y₁ s₁ - dtw y₂ s₂| ≤
      ‖ParabolicC2HolderSpace.timeDerivL W_c2‖ *
        parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := by
    simpa only [W_c2, ParabolicC2HolderSpace.timeDerivL_mk, ut_hs, mkSlabHolder_apply,
      p₁, p₂, space_slabMk, time_slabMk] using h2
  have hprod_nn : 0 ≤ (1 + (t₁ - t₀)) * (M_F + H_F) := by positivity
  calc ‖D2w y₁ s₁ - D2w y₂ s₂‖ + |dtw y₁ s₁ - dtw y₂ s₂|
      ≤ (‖ParabolicC2HolderSpace.spatialSecondFDerivL W_c2‖ +
          ‖ParabolicC2HolderSpace.timeDerivL W_c2‖) *
          parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := by linarith
    _ ≤ ‖W_c2‖ * parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) := mul_le_mul_of_nonneg_right hsum hdα_nn
    _ ≤ (C_gl + 1) * (1 + (t₁ - t₀)) * (M_F + H_F) *
          parabolicDist (y₁, s₁) (y₂, s₂) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hdα_nn

end OddReflection

end PaperLib.Analysis.NonlinearParabolicRegularity

end
