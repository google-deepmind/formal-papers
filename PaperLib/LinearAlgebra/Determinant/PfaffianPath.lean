/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.Matrix

import PaperLib.Analysis.Matrix.RealExponential
import PaperLib.LinearAlgebra.BilinearForm.SymplecticRadicalBasis
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Matching-Sum Pfaffians, Positive-Pfaffian Paths, and Block Symplectic Complements

Combinatorial, polynomial, topological, and block-symplectic theory for alternating matrices and
principal sub-Pfaffians on top of `PaperLib.LinearAlgebra.Determinant.Pfaffian`,
`PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal`,
`PaperLib.LinearAlgebra.BilinearForm.SymplecticRadicalBasis`, and
`PaperLib.Analysis.Matrix.RealExponential`.

## Main declarations

* **Matching-sum Pfaffians**: `PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian`,
  `PaperLib.Matrix.IsPfaffianPerm`, `PaperLib.Matrix.isPfaffianPerm_iff`,
  `PaperLib.Matrix.IsAlternating.pfaffian_eq_sum_isPfaffianPerm`,
  `PaperLib.Matrix.IsAlternating.principalSubPfaffian_eq_sum_isPfaffianPerm`.
* **Upper-ones alternating matrix & shift**: `PaperLib.Matrix.upperOnesAlt`,
  `PaperLib.Matrix.isAlternating_upperOnesAlt`, `PaperLib.Matrix.pfaffian_upperOnesAlt`,
  `PaperLib.Matrix.principalSubPfaffian_upperOnesAlt`,
  `PaperLib.Matrix.IsAlternating.exists_monic_polynomial_principalSubPfaffian_add_upperOnesAlt`,
  `PaperLib.Matrix.IsAlternating.exists_nat_pos_forall_principalSubPfaffian_add_upperOnesAlt`.
* **Split symplectic matrix & paths**: `PaperLib.Matrix.symplecticSplit`,
  `PaperLib.Matrix.isAlternating_symplecticSplit`,
  `PaperLib.Matrix.symplecticSplit_mul_symplecticSplit`,
  `PaperLib.Matrix.pfaffian_symplecticSplit`, `PaperLib.Matrix.det_symplecticSplit`,
  `PaperLib.Matrix.IsAlternating.exists_congr_symplecticBlockDiag_of_pfaffian_pos`,
  `PaperLib.Matrix.IsAlternating.exists_congr_symplecticSplit_of_pfaffian_pos`,
  `PaperLib.Matrix.isPathConnected_posPfaffian`,
  `PaperLib.Matrix.exists_continuous_path_symplecticSplit_factor`.
* **Block Schur complement & symplectic embeddings**: `PaperLib.Matrix.altSchurDual`,
  `PaperLib.Matrix.isAlternating_altSchurDual`, `PaperLib.Matrix.blockSymplecticJ`,
  `PaperLib.Matrix.blockSymplecticJPos`, `PaperLib.Matrix.blockSymplecticJPos_sub_transpose`,
  `PaperLib.Matrix.symplecticPrimalEmbed`, `PaperLib.Matrix.symplecticDualEmbed`,
  `PaperLib.Matrix.symplecticPrimalEmbed_transpose_mul_blockSymplecticJ_mul`,
  `PaperLib.Matrix.symplecticDualEmbed_transpose_mul_blockSymplecticJ_mul`,
  `PaperLib.Matrix.symplecticPrimalEmbed_transpose_mul_blockSymplecticJ_mul_symplecticDualEmbed`.
* **Baire independence**: `PaperLib.Matrix.linearIndependent_genericPrincipalSubPfaffian`,
  `PaperLib.Matrix.exists_isAlternating_pos_and_linearIndependent_subPfaffian`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Combinatorial Matching-Sum Pfaffian -/

section MatchingSum

/-- Agreement between `Matrix.IsAlternating.pfaffian` and the exterior-power `Matrix.pfaffian`
for every alternating `2m × 2m` matrix over a commutative ring. -/
theorem IsAlternating.pfaffian_eq_pfaffian {R : Type*} [CommRing R] {m : ℕ}
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hM : M.IsAlternating) :
    hM.pfaffian = M.pfaffian := by
  rw [hM.pfaffian_def, pfaffian_eq_of_isAlt hM.transpose_eq_neg hM.diag_eq_zero,
    LinearMap.IsAlt.pfaffian_eq_dividedPow_apply]
  have hω : hM.toAlternatingMap =
      (isAlt_toBilin'_of_isAlt hM.transpose_eq_neg hM.diag_eq_zero).toAlternatingMap := by
    ext v; simp [_root_.Matrix.IsAlternating.toAlternatingMap_apply,
      LinearMap.IsAlt.toAlternatingMap_apply, toBilin'_apply']
  rw [hω]; congr 1; funext i; exact (Pi.basisFun_apply R (Fin (2 * m)) i).symm

/-- A permutation `σ : Equiv.Perm (Fin (2 * m))` is a *Pfaffian matching permutation* if it orders
each consecutive pair `σ(2s) < σ(2s + 1)` and orders the leading elements of the `m` pairs strictly
increasingly: `σ(0) < σ(2) < ⋯ < σ(2m - 2)`. -/
@[expose] def IsPfaffianPerm {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : Prop :=
  (∀ s : Fin m, σ ⟨2 * s.val, by omega⟩ < σ ⟨2 * s.val + 1, by omega⟩) ∧
    (∀ s₁ s₂ : Fin m, s₁ < s₂ → σ ⟨2 * s₁.val, by omega⟩ < σ ⟨2 * s₂.val, by omega⟩)

/-- Characterization of `PaperLib.Matrix.IsPfaffianPerm`. -/
@[grind =]
theorem isPfaffianPerm_iff {m : ℕ} {σ : Equiv.Perm (Fin (2 * m))} :
    IsPfaffianPerm σ ↔
      (∀ s : Fin m, σ ⟨2 * s.val, by omega⟩ < σ ⟨2 * s.val + 1, by omega⟩) ∧
        (∀ s₁ s₂ : Fin m, s₁ < s₂ → σ ⟨2 * s₁.val, by omega⟩ < σ ⟨2 * s₂.val, by omega⟩) :=
  Iff.rfl

/-- Decidability instance for `PaperLib.Matrix.IsPfaffianPerm`. -/
instance instDecidablePredIsPfaffianPerm {m : ℕ} :
    DecidablePred (IsPfaffianPerm (m := m)) := fun σ ↦ by
  rw [isPfaffianPerm_iff]; infer_instance

/-- The identity permutation on `Fin (2 * m)` is a Pfaffian matching permutation. -/
theorem isPfaffianPerm_one (m : ℕ) : IsPfaffianPerm (1 : Equiv.Perm (Fin (2 * m))) :=
  ⟨fun s ↦ Fin.mk_lt_mk.mpr (by omega), fun _ _ h ↦ Fin.mk_lt_mk.mpr (by have := h; omega)⟩

private def succEmbEven (m : ℕ) : Fin (2 * m + 1) ↪ Fin (2 * (m + 1)) :=
  ⟨fun i ↦ Fin.cast (by omega) i.succ, fun _ _ h ↦
    Fin.succ_injective _ (Fin.ext (congrArg Fin.val h))⟩

private def shift2EmbEven (m : ℕ) : Fin (2 * m) ↪ Fin (2 * (m + 1)) :=
  ⟨fun j ↦ ⟨j.val + 2, by omega⟩, fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private lemma zero_notMem_range_succEmbEven (m : ℕ) :
    (0 : Fin (2 * (m + 1))) ∉ Set.range (succEmbEven m) := by
  rintro ⟨i, hi⟩; have : i.val + 1 = 0 := congrArg Fin.val hi; omega

private lemma lt_two_notMem_range_shift2EmbEven {m : ℕ} {x : Fin (2 * (m + 1))} (hx : x.val < 2) :
    x ∉ Set.range (shift2EmbEven m) := by
  rintro ⟨j, hj⟩; have : j.val + 2 = x.val := congrArg Fin.val hj; omega

private def pfaffianCombine {m : ℕ} (k : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m))) :
    Equiv.Perm (Fin (2 * (m + 1))) :=
  (k.cycleRange⁻¹ : Equiv.Perm _).viaFintypeEmbedding (succEmbEven m) *
    τ.viaFintypeEmbedding (shift2EmbEven m)

private lemma pfaffianCombine_zero {m : ℕ} (k : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m))) :
    pfaffianCombine k τ 0 = 0 := by
  rw [pfaffianCombine, Equiv.Perm.mul_apply,
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
      (lt_two_notMem_range_shift2EmbEven (by simp)),
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (zero_notMem_range_succEmbEven m)]

private lemma pfaffianCombine_one {m : ℕ} (k : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m))) :
    pfaffianCombine k τ ⟨1, by omega⟩ = Fin.cast (by omega) k.succ := by
  rw [pfaffianCombine, Equiv.Perm.mul_apply,
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
      (lt_two_notMem_range_shift2EmbEven (by simp)),
    show (⟨1, by omega⟩ : Fin (2 * (m + 1))) = succEmbEven m 0 from Fin.ext rfl,
    Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.Perm.inv_def, Fin.cycleRange_symm_zero]; rfl

private lemma pfaffianCombine_add_two {m : ℕ} (k : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m)))
    (j : Fin (2 * m)) :
    pfaffianCombine k τ ⟨j.val + 2, by omega⟩ = Fin.cast (by omega) (k.succAbove (τ j)).succ := by
  rw [pfaffianCombine, Equiv.Perm.mul_apply,
    show (⟨j.val + 2, by omega⟩ : Fin (2 * (m + 1))) = shift2EmbEven m j from rfl,
    Equiv.Perm.viaFintypeEmbedding_apply_image,
    show shift2EmbEven m (τ j) = succEmbEven m (τ j).succ from Fin.ext rfl,
    Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.Perm.inv_def, Fin.cycleRange_symm_succ]; rfl

private lemma sign_pfaffianCombine {m : ℕ} (k : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m))) :
    Equiv.Perm.sign (pfaffianCombine k τ) = (-1 : ℤˣ) ^ (k : ℕ) * Equiv.Perm.sign τ := by
  rw [pfaffianCombine, map_mul, Equiv.Perm.viaFintypeEmbedding_sign,
    Equiv.Perm.viaFintypeEmbedding_sign, Equiv.Perm.sign_inv, Fin.sign_cycleRange]

private lemma isPfaffianPerm_zero_eq {m : ℕ} {σ : Equiv.Perm (Fin (2 * (m + 1)))}
    (hσ : IsPfaffianPerm σ) : σ 0 = 0 := by
  by_contra h0; obtain ⟨x, hx⟩ := σ.surjective 0
  have hx0 : x.val ≠ 0 := fun h ↦ h0 ((show x = 0 from Fin.ext h) ▸ hx)
  have hlt : σ 0 < σ x := by
    by_cases hs : x.val / 2 = 0
    · rw [show x = ⟨1, by omega⟩ from Fin.ext (show x.val = 1 by omega)]; exact hσ.1 0
    · let s : Fin (m + 1) := ⟨x.val / 2, by omega⟩
      have h0s : σ 0 < σ ⟨2 * s.val, by omega⟩ :=
        hσ.2 0 s (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne hs))
      rcases Nat.mod_two_eq_zero_or_one x.val with hm | hm
      · rwa [show x = ⟨2 * s.val, by omega⟩ from Fin.ext (by dsimp [s]; omega)]
      · rw [show x = ⟨2 * s.val + 1, by omega⟩ from Fin.ext (by dsimp [s]; omega)]
        exact h0s.trans (hσ.1 s)
  rw [hx] at hlt; exact (Fin.zero_le (σ 0)).not_gt hlt

private lemma isPfaffianPerm_combine_iff {m : ℕ} (k : Fin (2 * m + 1))
    (τ : Equiv.Perm (Fin (2 * m))) : IsPfaffianPerm (pfaffianCombine k τ) ↔ IsPfaffianPerm τ := by
  let f : Fin (2 * m) → Fin (2 * (m + 1)) := fun j ↦ Fin.cast (by omega) (k.succAbove j).succ
  have hf : StrictMono f := fun a b hab ↦
    Fin.mk_lt_mk.mpr (Nat.add_lt_add_right ((Fin.strictMono_succAbove k) hab) 1)
  have hpair (s : Fin m) :
      pfaffianCombine k τ ⟨2 * s.succ.val, by omega⟩ = f (τ ⟨2 * s.val, by omega⟩) ∧
        pfaffianCombine k τ ⟨2 * s.succ.val + 1, by omega⟩ = f (τ ⟨2 * s.val + 1, by omega⟩) :=
    ⟨by rw [show (⟨2 * s.succ.val, by omega⟩ : Fin (2 * (m + 1))) =
        ⟨(⟨2 * s.val, by omega⟩ : Fin (2 * m)).val + 2, by omega⟩ from Fin.ext (by simp; omega),
        pfaffianCombine_add_two],
     by rw [show (⟨2 * s.succ.val + 1, by omega⟩ : Fin (2 * (m + 1))) =
        ⟨(⟨2 * s.val + 1, by omega⟩ : Fin (2 * m)).val + 2, by omega⟩ from Fin.ext (by simp; omega),
        pfaffianCombine_add_two]⟩
  refine ⟨fun h ↦ ⟨fun s ↦ hf.lt_iff_lt.mp (by rw [← (hpair s).1, ← (hpair s).2]; exact h.1 s.succ),
      fun s₁ s₂ hlt ↦ hf.lt_iff_lt.mp (by
        rw [← (hpair s₁).1, ← (hpair s₂).1]
        exact h.2 s₁.succ s₂.succ (Fin.succ_lt_succ_iff.mpr hlt))⟩,
    fun h ↦ ⟨fun s ↦ s.cases (by
        change pfaffianCombine k τ 0 < pfaffianCombine k τ ⟨1, by omega⟩
        rw [pfaffianCombine_zero, pfaffianCombine_one]
        exact Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by simp)))
      (fun s ↦ by rw [(hpair s).1, (hpair s).2]; exact hf (h.1 s)),
      fun s₁ s₂ hlt ↦ by
        cases s₁ using Fin.cases with
        | zero => cases s₂ using Fin.cases with
          | zero => exact (lt_irrefl _ hlt).elim
          | succ s₂ =>
            change pfaffianCombine k τ 0 < pfaffianCombine k τ ⟨2 * s₂.succ.val, by omega⟩
            rw [pfaffianCombine_zero, (hpair s₂).1]
            exact Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by simp [f]))
        | succ s₁ => cases s₂ using Fin.cases with
          | zero => exact (Fin.not_lt_zero _ hlt).elim
          | succ s₂ =>
            rw [(hpair s₁).1, (hpair s₂).1]; exact hf (h.2 s₁ s₂ (Fin.succ_lt_succ_iff.mp hlt))⟩⟩

private lemma pfaffianCombine_injective {m : ℕ} :
    Function.Injective (fun p : Fin (2 * m + 1) × Equiv.Perm (Fin (2 * m)) ↦
      pfaffianCombine p.1 p.2) := by
  rintro ⟨k₁, τ₁⟩ ⟨k₂, τ₂⟩ heq
  have h1 := congrFun (congrArg DFunLike.coe heq) ⟨1, by omega⟩
  rw [pfaffianCombine_one, pfaffianCombine_one] at h1
  obtain rfl : k₁ = k₂ := Fin.succ_injective _ (Fin.ext (congrArg Fin.val h1))
  refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
  have hj := congrFun (congrArg DFunLike.coe heq) ⟨j.val + 2, by omega⟩
  rw [pfaffianCombine_add_two, pfaffianCombine_add_two] at hj
  exact Fin.succAbove_right_injective (Fin.succ_injective _ (Fin.ext (congrArg Fin.val hj)))

private lemma exists_pfaffianCombine_of_isPfaffianPerm {m : ℕ}
    {σ : Equiv.Perm (Fin (2 * (m + 1)))} (hσ : IsPfaffianPerm σ) :
    ∃ (k : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m))),
      IsPfaffianPerm τ ∧ pfaffianCombine k τ = σ := by
  have h0 : σ 0 = 0 := isPfaffianPerm_zero_eq hσ
  have h1_pos : 0 < (σ ⟨1, by omega⟩).val := by
    have hne : σ ⟨1, by omega⟩ ≠ σ 0 :=
      fun h ↦ (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val (σ.injective h))
    rw [h0] at hne; exact Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
  let k : Fin (2 * m + 1) := ⟨(σ ⟨1, by omega⟩).val - 1, by have := (σ ⟨1, by omega⟩).isLt; omega⟩
  have hk_eq : σ ⟨1, by omega⟩ = succEmbEven m k := Fin.ext (show _ = _ - 1 + 1 by omega)
  let π := (k.cycleRange⁻¹ : Equiv.Perm _).viaFintypeEmbedding (succEmbEven m)
  let ρ : Equiv.Perm (Fin (2 * (m + 1))) := π⁻¹ * σ
  have hρ0 : ρ 0 = 0 := by
    rw [Equiv.Perm.mul_apply, h0]
    exact π.symm_apply_eq.mpr
      (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (zero_notMem_range_succEmbEven m)).symm
  have hρ1 : ρ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, hk_eq]
    refine π.symm_apply_eq.mpr ?_
    rw [show (⟨1, by omega⟩ : Fin (2 * (m + 1))) = succEmbEven m 0 from Fin.ext rfl,
      Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.Perm.inv_def, Fin.cycleRange_symm_zero]
  have hρ_ge2 (j : Fin (2 * m)) : 2 ≤ (ρ (shift2EmbEven m j)).val := by
    by_contra hlt
    have hval : (ρ (shift2EmbEven m j)).val = 0 ∨ (ρ (shift2EmbEven m j)).val = 1 := by omega
    rcases hval with hc | hc
    · have h := congrArg Fin.val
        (ρ.injective ((show ρ (shift2EmbEven m j) = 0 from Fin.ext hc).trans hρ0.symm))
      change j.val + 2 = 0 at h; omega
    · have h := congrArg Fin.val
        (ρ.injective ((show ρ (shift2EmbEven m j) = ⟨1, by omega⟩ from Fin.ext hc).trans hρ1.symm))
      change j.val + 2 = 1 at h; omega
  let fτ : Fin (2 * m) → Fin (2 * m) := fun j ↦
    ⟨(ρ (shift2EmbEven m j)).val - 2, by
      have := (ρ (shift2EmbEven m j)).isLt; have := hρ_ge2 j; omega⟩
  have hfτ_inj : Function.Injective fτ := fun a b hab ↦ by
    have hv := congrArg Fin.val hab; dsimp [fτ] at hv; have ha := hρ_ge2 a; have hb := hρ_ge2 b
    have h := congrArg Fin.val
      (ρ.injective (Fin.ext (by omega) : ρ (shift2EmbEven m a) = ρ (shift2EmbEven m b)))
    change a.val + 2 = b.val + 2 at h; exact Fin.ext (by omega)
  let τ : Equiv.Perm (Fin (2 * m)) :=
    Equiv.ofBijective fτ (Finite.injective_iff_bijective.mp hfτ_inj)
  have hlift : τ.viaFintypeEmbedding (shift2EmbEven m) = ρ := by
    ext x
    by_cases hx : x.val < 2
    · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
        (lt_two_notMem_range_shift2EmbEven hx)]
      rcases (show x.val = 0 ∨ x.val = 1 by omega) with hx0 | hx1
      · rw [show x = 0 from Fin.ext hx0, hρ0]
      · rw [show x = ⟨1, by omega⟩ from Fin.ext hx1, hρ1]
    · let j : Fin (2 * m) := ⟨x.val - 2, by omega⟩
      rw [show x = shift2EmbEven m j from Fin.ext (show x.val = (x.val - 2) + 2 by omega),
        Equiv.Perm.viaFintypeEmbedding_apply_image]
      have := hρ_ge2 j; change (fτ j).val + 2 = (ρ (shift2EmbEven m j)).val; dsimp [fτ]; omega
  have hcomb : pfaffianCombine k τ = σ := by
    change π * τ.viaFintypeEmbedding (shift2EmbEven m) = σ; rw [hlift, mul_inv_cancel_left]
  exact ⟨k, τ, (isPfaffianPerm_combine_iff k τ).mp (hcomb.symm ▸ hσ), hcomb⟩

/-- **Combinatorial matching-sum formula for the Pfaffian.** Over every commutative ring `R`, the
Pfaffian of any `2m × 2m` alternating matrix `M` equals the signed sum over all Pfaffian matching
permutations `σ` (`PaperLib.Matrix.IsPfaffianPerm σ`) of
`sign σ * ∏ s, M (σ (2s)) (σ (2s + 1))`. -/
theorem IsAlternating.pfaffian_eq_sum_isPfaffianPerm {R : Type*} [CommRing R] {m : ℕ}
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hM : M.IsAlternating) :
    hM.pfaffian =
      ∑ σ : Equiv.Perm (Fin (2 * m)) with IsPfaffianPerm σ,
        (Equiv.Perm.sign σ : R) *
          ∏ s : Fin m, M (σ ⟨2 * s.val, by omega⟩) (σ ⟨2 * s.val + 1, by omega⟩) := by
  induction m with
  | zero =>
    rw [hM.pfaffian_zero, show Finset.univ.filter (IsPfaffianPerm (m := 0)) = {1} by
      ext σ; obtain rfl : σ = 1 := Equiv.ext fun i ↦ Fin.elim0 i; simp [isPfaffianPerm_one]]
    simp
  | succ m ih =>
    rw [hM.pfaffian_succ]
    have hterm (k : Fin (2 * m + 1)) :
        (-1 : R) ^ (k : ℕ) * M 0 (Fin.cast (by omega) k.succ) *
            (hM.submatrix (fun j : Fin (2 * m) ↦
              Fin.cast (by omega) (k.succAbove j).succ)).pfaffian =
          ∑ τ : Equiv.Perm (Fin (2 * m)) with IsPfaffianPerm τ,
            (Equiv.Perm.sign (pfaffianCombine k τ) : R) *
              ∏ s : Fin (m + 1), M (pfaffianCombine k τ ⟨2 * s.val, by omega⟩)
                (pfaffianCombine k τ ⟨2 * s.val + 1, by omega⟩) := by
      rw [ih (hM.submatrix _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [sign_pfaffianCombine, Units.val_mul, Int.cast_mul, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one, Fin.prod_univ_succ,
        show pfaffianCombine k τ ⟨2 * (0 : Fin (m + 1)).val, by omega⟩ = 0 from
          pfaffianCombine_zero k τ,
        show pfaffianCombine k τ ⟨2 * (0 : Fin (m + 1)).val + 1, by omega⟩ =
          Fin.cast (by omega) k.succ from pfaffianCombine_one k τ]
      have hrest :
          ∏ s : Fin m, M (pfaffianCombine k τ ⟨2 * s.succ.val, by omega⟩)
              (pfaffianCombine k τ ⟨2 * s.succ.val + 1, by omega⟩) =
            ∏ s : Fin m,
              (M.submatrix (fun j : Fin (2 * m) ↦ Fin.cast (by omega) (k.succAbove j).succ)
                (fun j : Fin (2 * m) ↦ Fin.cast (by omega) (k.succAbove j).succ))
                (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩) :=
        Finset.prod_congr rfl fun s _ ↦ by
          rw [show (⟨2 * s.succ.val, by omega⟩ : Fin (2 * (m + 1))) =
                ⟨(⟨2 * s.val, by omega⟩ : Fin (2 * m)).val +
                    2, by omega⟩ from Fin.ext (by simp; omega),
              show (⟨2 * s.succ.val + 1, by omega⟩ : Fin (2 * (m + 1))) =
                ⟨(⟨2 * s.val + 1, by omega⟩ : Fin (2 * m)).val + 2, by omega⟩ from
                Fin.ext (by simp; omega),
              pfaffianCombine_add_two, pfaffianCombine_add_two, submatrix_apply]
      rw [hrest]; ring
    simp_rw [hterm]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun (p : Fin (2 * m + 1) × Equiv.Perm (Fin (2 * m))) _ ↦
        pfaffianCombine p.1 p.2) ?_ (fun _ _ _ _ h ↦ pfaffianCombine_injective h) ?_ (fun _ _ ↦ rfl)
    · rintro ⟨k, τ⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact (isPfaffianPerm_combine_iff k τ).mpr hp
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨k, τ, hτ, rfl⟩ := exists_pfaffianCombine_of_isPfaffianPerm hσ
      exact ⟨(k, τ), Finset.mem_product.mpr ⟨Finset.mem_univ k,
        Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩⟩, rfl⟩

/-- **Combinatorial matching-sum formula for principal sub-Pfaffians.** For any alternating `n × n`
matrix `M` over a commutative ring `R` and any even-cardinality subset `S : EvenFinset n`, the
principal sub-Pfaffian `M.principalSubPfaffian S` expands as the signed sum over Pfaffian matching
permutations of `Fin (2 * (S.1.card / 2))` evaluated along the increasing enumeration `S.orderEmb`.
-/
theorem IsAlternating.principalSubPfaffian_eq_sum_isPfaffianPerm {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : M.IsAlternating) (S : EvenFinset n) :
    M.principalSubPfaffian S =
      ∑ σ : Equiv.Perm (Fin (2 * (S.val.card / 2))) with IsPfaffianPerm σ,
        (Equiv.Perm.sign σ : R) *
          ∏ s : Fin (S.val.card / 2),
            M (S.orderEmb (σ ⟨2 * s.val, by omega⟩)) (S.orderEmb (σ ⟨2 * s.val +
                1, by omega⟩)) := by
  rw [principalSubPfaffian_def, ← IsAlternating.pfaffian_eq_pfaffian (hM.submatrix S.orderEmb),
    IsAlternating.pfaffian_eq_sum_isPfaffianPerm (hM.submatrix S.orderEmb)]; rfl

end MatchingSum

/-! ### 2. Upper-Ones Alternating Matrix and Positive-Pfaffian Shift -/

section UpperOnesAlt

/-- The `n × n` **upper-ones alternating matrix** `Z` over a ring `R`, with entries `1` strictly
above the diagonal, `-1` strictly below the diagonal, and `0` on the diagonal. -/
@[expose] def upperOnesAlt (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i < j then 1 else if j < i then -1 else 0

/-- Entrywise evaluation of `PaperLib.Matrix.upperOnesAlt`. -/
@[simp, grind =] theorem upperOnesAlt_apply (R : Type*) [Ring R] (n : ℕ) (i j : Fin n) :
    upperOnesAlt R n i j = if i < j then 1 else if j < i then -1 else 0 := rfl

/-- Strictly upper-triangular entries of `PaperLib.Matrix.upperOnesAlt` equal `1`. -/
theorem upperOnesAlt_apply_of_lt (R : Type*) [Ring R] {n : ℕ} {i j : Fin n} (hij : i < j) :
    upperOnesAlt R n i j = 1 := by simp [hij]

/-- Strictly lower-triangular entries of `PaperLib.Matrix.upperOnesAlt` equal `-1`. -/
theorem upperOnesAlt_apply_of_gt (R : Type*) [Ring R] {n : ℕ} {i j : Fin n} (hji : j < i) :
    upperOnesAlt R n i j = -1 := by simp [hji, hji.not_gt]

/-- Diagonal entries of `PaperLib.Matrix.upperOnesAlt` equal `0`. -/
theorem upperOnesAlt_apply_diag (R : Type*) [Ring R] {n : ℕ} (i : Fin n) :
    upperOnesAlt R n i i = 0 := by simp

/-- The upper-ones matrix `PaperLib.Matrix.upperOnesAlt R n` is alternating. -/
theorem isAlternating_upperOnesAlt (R : Type*) [Ring R] (n : ℕ) :
    (upperOnesAlt R n).IsAlternating :=
  isAlternating_iff.mpr
    ⟨by ext i j; rcases lt_trichotomy i j with hij | rfl | hji <;> simp_all [lt_asymm],
     fun i ↦ upperOnesAlt_apply_diag R i⟩

/-- Every strictly increasing principal submatrix of `PaperLib.Matrix.upperOnesAlt R n` is again
an upper-ones alternating matrix. -/
theorem upperOnesAlt_submatrix_of_strictMono (R : Type*) [Ring R] {k n : ℕ}
    {f : Fin k → Fin n} (hf : StrictMono f) :
    (upperOnesAlt R n).submatrix f f = upperOnesAlt R k := by
  ext i j; simp only [submatrix_apply, upperOnesAlt_apply, hf.lt_iff_lt]

private lemma sum_neg_one_pow_two_mul_add_one (R : Type*) [Ring R] (m : ℕ) :
    ∑ k : Fin (2 * m + 1), (-1 : R) ^ (k : ℕ) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show ∑ k : Fin (2 * (m + 1) + 1), (-1 : R) ^ (k : ℕ) =
        ∑ k : Fin ((2 * m + 1) + 2), (-1 : R) ^ (k : ℕ) from
      Equiv.sum_comp (finCongr (by omega)) (fun k : Fin ((2 * m + 1) + 2) ↦ (-1 : R) ^ (k : ℕ)),
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ _ (2 * m + 1), mul_neg, mul_one,
      add_assoc, add_neg_cancel, add_zero]

/-- **Pfaffian of the upper-ones alternating matrix**: for every commutative ring `R` and `m : ℕ`,
`Pf(upperOnesAlt R (2 * m)) = 1`. -/
@[simp] theorem pfaffian_upperOnesAlt (R : Type*) [CommRing R] (m : ℕ) :
    (isAlternating_upperOnesAlt R (2 * m)).pfaffian = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [(isAlternating_upperOnesAlt R (2 * (m + 1))).pfaffian_succ]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (sum_neg_one_pow_two_mul_add_one R m)
    have hf : StrictMono (fun j : Fin (2 * m) ↦
        (Fin.cast (by omega) (k.succAbove j).succ : Fin (2 * (m + 1)))) := fun a b hab ↦
      Fin.mk_lt_mk.mpr (Nat.add_lt_add_right ((Fin.strictMono_succAbove k) hab) 1)
    rw [upperOnesAlt_apply_of_lt R (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by simp))),
      (_root_.Matrix.IsAlternating.pfaffian_eq_of_eq _ (isAlternating_upperOnesAlt R (2 * m)) rfl
        fun a b ↦ congrFun (congrFun (upperOnesAlt_submatrix_of_strictMono R hf) a) b).trans ih,
      mul_one, mul_one]

/-- Every principal sub-Pfaffian of `PaperLib.Matrix.upperOnesAlt R n` equals `1`. -/
@[simp] theorem principalSubPfaffian_upperOnesAlt (R : Type*) [CommRing R] {n : ℕ}
    (S : EvenFinset n) : Matrix.principalSubPfaffian (upperOnesAlt R n) S = 1 := by
  rw [principalSubPfaffian_def, upperOnesAlt_submatrix_of_strictMono R S.orderEmb.strictMono,
    ← IsAlternating.pfaffian_eq_pfaffian (isAlternating_upperOnesAlt R (2 * (S.val.card / 2))),
    pfaffian_upperOnesAlt]

private lemma coeff_prod_X_add_C {R : Type*} [CommRing R] :
    ∀ {l : ℕ} (a : Fin l → R),
      (∏ s : Fin l, (Polynomial.C (a s) + Polynomial.X)).coeff l = 1 ∧
        ∀ k, l < k → (∏ s : Fin l, (Polynomial.C (a s) + Polynomial.X)).coeff k = 0
  | 0, _ => ⟨by simp, fun k hk ↦ by simp [Polynomial.coeff_one, hk.ne']⟩
  | l + 1, a => by
    rw [Fin.prod_univ_succ]
    obtain ⟨hql, hqgt⟩ := coeff_prod_X_add_C (fun s : Fin l ↦ a s.succ)
    refine ⟨by rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      hqgt (l + 1) (Nat.lt_succ_self l), mul_zero, zero_add, hql], fun k hk ↦ ?_⟩
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      hqgt k (Nat.lt_of_succ_lt hk), mul_zero, zero_add]
    cases k with
    | zero => omega
    | succ k => rw [Polynomial.coeff_X_mul]; exact hqgt k (Nat.succ_lt_succ_iff.mp hk)

/-- **Monic polynomial formula for shifted principal sub-Pfaffians.** Over any nontrivial
commutative ring `R`, for every alternating `n × n` matrix `A` and every even-cardinality subset
`S : EvenFinset n` of cardinality `2 * l`, there exists a monic polynomial `p : Polynomial R` of
`natDegree = l` such that `principalSubPfaffian (A + t • upperOnesAlt R n) S = p.eval t` for all
`t : R`. -/
theorem IsAlternating.exists_monic_polynomial_principalSubPfaffian_add_upperOnesAlt
    {R : Type*} [CommRing R] [Nontrivial R] {n l : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsAlternating) (S : EvenFinset n) (hcard : S.val.card = 2 * l) :
    ∃ p : Polynomial R, p.Monic ∧ p.natDegree = l ∧
      ∀ t : R, Matrix.principalSubPfaffian (A + t • upperOnesAlt R n) S = p.eval t := by
  let M : Matrix (Fin n) (Fin n) (Polynomial R) :=
    A.map Polynomial.C + (Polynomial.X : Polynomial R) • upperOnesAlt (Polynomial R) n
  have hM : M.IsAlternating := (hA.map Polynomial.C).add
    ((isAlternating_upperOnesAlt (Polynomial R) n).smul (Polynomial.X : Polynomial R))
  let p : Polynomial R := Matrix.principalSubPfaffian M S
  have hl : S.val.card / 2 = l := by omega
  have hp_eval (t : R) :
      Matrix.principalSubPfaffian (A + t • upperOnesAlt R n) S = p.eval t := by
    change _ = Polynomial.evalRingHom t (Matrix.principalSubPfaffian M S)
    rw [(Polynomial.evalRingHom t).map_principalSubPfaffian]
    congr 1; ext i j
    simp only [M, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom, upperOnesAlt_apply]; split_ifs <;> simp
  have hp_expand : p = ∑ σ : Equiv.Perm (Fin (2 * (S.val.card / 2))) with IsPfaffianPerm σ,
      (Equiv.Perm.sign σ : Polynomial R) * ∏ s : Fin (S.val.card / 2),
        (Polynomial.C (A (S.orderEmb (σ ⟨2 * s.val, by omega⟩))
          (S.orderEmb (σ ⟨2 * s.val + 1, by omega⟩))) + Polynomial.X) := by
    rw [show p = Matrix.principalSubPfaffian M S from rfl,
      IsAlternating.principalSubPfaffian_eq_sum_isPfaffianPerm hM]
    refine Finset.sum_congr rfl fun σ hσ ↦ congrArg _ (Finset.prod_congr rfl fun s _ ↦ ?_)
    simp [M, S.orderEmb.lt_iff_lt.mpr ((Finset.mem_filter.mp hσ).2.1 s)]
  have hsignC (σ : Equiv.Perm (Fin (2 * (S.val.card / 2)))) :
      (Equiv.Perm.sign σ : Polynomial R) = Polynomial.C (Equiv.Perm.sign σ : R) := by simp
  have hcoeff_gt : ∀ k, l < k → p.coeff k = 0 := fun k hk ↦ by
    change Polynomial.lcoeff R k p = 0; rw [hp_expand, map_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    change ((Equiv.Perm.sign σ : Polynomial R) * _).coeff k = 0
    rw [hsignC, Polynomial.coeff_C_mul, (coeff_prod_X_add_C _).2 k (by omega), mul_zero]
  have hcoeff_l : p.coeff l = 1 := by
    change Polynomial.lcoeff R l p = 1
    rw [hp_expand, map_sum, ← pfaffian_upperOnesAlt R (S.val.card / 2),
      IsAlternating.pfaffian_eq_sum_isPfaffianPerm
        (isAlternating_upperOnesAlt R (2 * (S.val.card / 2)))]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    change ((Equiv.Perm.sign σ : Polynomial R) * _).coeff l = _
    rw [hsignC, Polynomial.coeff_C_mul, ← hl, (coeff_prod_X_add_C _).1,
      Finset.prod_eq_one fun s _ ↦ upperOnesAlt_apply_of_lt R ((Finset.mem_filter.mp hσ).2.1 s)]
  have hdeg : p.natDegree = l :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_l]; exact one_ne_zero))
  exact ⟨p, by rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg, hcoeff_l], hdeg, hp_eval⟩

/-- **Positive-Pfaffian integer shift.** For every real `n × n` alternating matrix `A`, there
exists a positive integer `t` such that every principal sub-Pfaffian of
`A + (t : ℝ) • upperOnesAlt ℝ n` is strictly positive. -/
theorem IsAlternating.exists_nat_pos_forall_principalSubPfaffian_add_upperOnesAlt {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsAlternating) :
    ∃ t : ℕ, 0 < t ∧
      ∀ S : EvenFinset n, 0 < Matrix.principalSubPfaffian (A + (t : ℝ) • upperOnesAlt ℝ n) S := by
  have hS_bound : ∀ S : EvenFinset n, ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      0 < Matrix.principalSubPfaffian (A + (t : ℝ) • upperOnesAlt ℝ n) S := fun S ↦ by
    have hcard := (Nat.mul_div_cancel' (even_iff_two_dvd.mp S.property)).symm
    obtain ⟨p, hmonic, hdeg, heval⟩ :=
      IsAlternating.exists_monic_polynomial_principalSubPfaffian_add_upperOnesAlt hA S hcard
    by_cases hl : S.val.card / 2 = 0
    · exact ⟨0, fun t _ ↦ by
        rw [show S = EvenFinset.empty from Subtype.ext (Finset.card_eq_zero.mp (by omega)),
          principalSubPfaffian_empty]; exact zero_lt_one⟩
    · have htend := p.tendsto_atTop_of_leadingCoeff_nonneg
        (by rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]
            exact WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hl))
        (by rw [hmonic.leadingCoeff]; norm_num)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((htend.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (0 : ℝ))
      exact ⟨N, fun t ht ↦ by rw [heval (t : ℝ)]; exact hN t ht⟩
  choose N hN using hS_bound
  exact ⟨max 1 (Finset.univ.sup N), lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), fun S ↦
    hN S _ (le_trans (Finset.le_sup (f := N) (Finset.mem_univ S)) (le_max_right _ _))⟩

end UpperOnesAlt

/-! ### 3. Split Symplectic Matrix, Positive-Pfaffian Path-Connectedness, and Continuous Lift -/

section SymplecticSplitAndPaths

/-- The `2p × 2p` **split standard symplectic matrix** `J₀ = [[0, I_p], [-I_p, 0]]` over a ring
`R`. -/
@[expose] def symplecticSplit (R : Type*) [Ring R] (p : ℕ) :
    Matrix (Fin (2 * p)) (Fin (2 * p)) R :=
  Matrix.of fun i j ↦ if i.val + p = j.val then 1 else if j.val + p = i.val then -1 else 0

/-- Entrywise formula for `PaperLib.Matrix.symplecticSplit`. -/
@[simp, grind =] theorem symplecticSplit_apply (R : Type*) [Ring R] (p : ℕ) (i j : Fin (2 * p)) :
    symplecticSplit R p i j =
      if i.val + p = j.val then 1 else if j.val + p = i.val then -1 else 0 := rfl

/-- Upper-left `p × p` block of `PaperLib.Matrix.symplecticSplit` vanishes. -/
theorem symplecticSplit_apply_lt_lt (R : Type*) [Ring R] {p : ℕ} (a b : Fin p) :
    symplecticSplit R p ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = 0 := by
  simp only [symplecticSplit_apply]; split_ifs <;> first | rfl | omega

/-- Upper-right `p × p` block of `PaperLib.Matrix.symplecticSplit` is the identity. -/
theorem symplecticSplit_apply_lt_add (R : Type*) [Ring R] {p : ℕ} (a b : Fin p) :
    symplecticSplit R p ⟨a.val, by omega⟩ ⟨b.val + p, by omega⟩ = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp [symplecticSplit_apply]
  · have : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    simp only [symplecticSplit_apply, hab, ↓reduceIte]; split_ifs <;> first | rfl | omega

/-- Lower-left `p × p` block of `PaperLib.Matrix.symplecticSplit` is `-1`. -/
theorem symplecticSplit_apply_add_lt (R : Type*) [Ring R] {p : ℕ} (a b : Fin p) :
    symplecticSplit R p ⟨a.val + p, by omega⟩ ⟨b.val, by omega⟩ = if a = b then -1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp [symplecticSplit_apply, show ¬ (a.val + p + p = a.val) by omega]
  · have : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    simp only [symplecticSplit_apply, hab, ↓reduceIte]; split_ifs <;> first | rfl | omega

/-- Lower-right `p × p` block of `PaperLib.Matrix.symplecticSplit` vanishes. -/
theorem symplecticSplit_apply_add_add (R : Type*) [Ring R] {p : ℕ} (a b : Fin p) :
    symplecticSplit R p ⟨a.val + p, by omega⟩ ⟨b.val + p, by omega⟩ = 0 := by
  simp only [symplecticSplit_apply]; split_ifs <;> first | rfl | omega

/-- The split standard symplectic matrix `PaperLib.Matrix.symplecticSplit R p` is alternating. -/
theorem isAlternating_symplecticSplit (R : Type*) [Ring R] (p : ℕ) :
    (symplecticSplit R p).IsAlternating :=
  isAlternating_iff.mpr
    ⟨by ext i j; simp only [transpose_apply, Matrix.neg_apply, symplecticSplit_apply]
        split_ifs <;> first | simp | omega,
     fun i ↦ by simp only [symplecticSplit_apply]; split_ifs <;> first | rfl | omega⟩

/-- The split standard symplectic matrix satisfies `J₀ * J₀ = -1`. -/
@[simp] theorem symplecticSplit_mul_symplecticSplit (R : Type*) [Ring R] (p : ℕ) :
    symplecticSplit R p * symplecticSplit R p = -1 := by
  ext i j; have hiLt := i.isLt; have hjLt := j.isLt
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  let k₀ : Fin (2 * p) := if hi : i.val < p then ⟨i.val + p, by omega⟩ else ⟨i.val - p, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · by_cases hi : i.val < p <;> by_cases hij : i = j <;>
    · try (subst hij)
      try (have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h))
      simp only [symplecticSplit_apply, k₀, hi, ↓reduceDIte]
      split_ifs <;> first | omega | simp
  · intro k _ hk; have hne : k.val ≠ k₀.val := fun h ↦ hk (Fin.ext h)
    rw [show symplecticSplit R p i k = 0 by
      simp only [symplecticSplit_apply]
      by_cases hi : i.val < p <;> simp only [k₀, hi, ↓reduceDIte] at hne <;>
        split_ifs <;> first | rfl | omega, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ k₀)).elim

/-- **Pfaffian of the split standard symplectic matrix**:
`Pf(symplecticSplit R p) = (-1 : R) ^ (p * (p - 1) / 2)`. -/
@[simp] theorem pfaffian_symplecticSplit (R : Type*) [CommRing R] (p : ℕ) :
    (isAlternating_symplecticSplit R p).pfaffian = (-1 : R) ^ (p * (p - 1) / 2) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [(isAlternating_symplecticSplit R (p + 1)).pfaffian_succ]
    let k₀ : Fin (2 * p + 1) := ⟨p, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · have hsub : (symplecticSplit R (p + 1)).submatrix
          (fun j : Fin (2 * p) ↦ Fin.cast (by omega) (k₀.succAbove j).succ)
          (fun j : Fin (2 * p) ↦ Fin.cast (by omega) (k₀.succAbove j).succ) =
          symplecticSplit R p := by
        ext a b
        have hval (x : Fin (2 * p)) : (k₀.succAbove x : ℕ) =
            if x.val < p then x.val else x.val + 1 := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, k₀]; split_ifs <;> rfl
        simp only [submatrix_apply, symplecticSplit_apply, Fin.val_cast, Fin.val_succ, hval]
        split_ifs <;> first | rfl | omega
      have hpf := (_root_.Matrix.IsAlternating.pfaffian_eq_of_eq
        ((isAlternating_symplecticSplit R (p + 1)).submatrix _)
        (isAlternating_symplecticSplit R p) rfl fun a b ↦ congrFun (congrFun hsub a) b).trans ih
      rw [show symplecticSplit R (p + 1) 0 (Fin.cast (by omega) k₀.succ) = 1 by
          simp [symplecticSplit_apply, k₀], mul_one, hpf, ← pow_add]
      congr 1; change p + p * (p - 1) / 2 = (p + 1) * p / 2
      have hmul : 2 * p + p * (p - 1) = (p + 1) * p := by
        cases p with | zero => simp | succ q => simp only [Nat.add_sub_cancel]; ring
      have := (Nat.even_mul_pred_self p).two_dvd; omega
    · intro k _ hk; have hne : k.val ≠ p := fun h ↦ hk (Fin.ext h)
      rw [show symplecticSplit R (p + 1) 0 (Fin.cast (by omega) k.succ) = 0 by
        simp only [symplecticSplit_apply]; split_ifs <;> first | rfl | simp_all, mul_zero, zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ k₀)).elim

/-- **Determinant of the split standard symplectic matrix**: `det (symplecticSplit R p) = 1`. -/
@[simp] theorem det_symplecticSplit (R : Type*) [CommRing R] (p : ℕ) :
    (symplecticSplit R p).det = 1 := by
  rw [← (isAlternating_symplecticSplit R p).pfaffian_sq_eq_det, pfaffian_symplecticSplit,
    ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private def splitToBlockEquiv (p : ℕ) : Fin (2 * p) ≃ Fin (2 * p) where
  toFun i := if i.val % 2 = 0 then ⟨i.val / 2, by omega⟩ else ⟨i.val / 2 + p, by omega⟩
  invFun j := if h : j.val < p then ⟨2 * j.val, by omega⟩ else ⟨2 * (j.val - p) + 1, by omega⟩
  left_inv i := by have := i.isLt; dsimp only; split_ifs <;>
    first | exact Fin.ext (by dsimp only; omega) | (exfalso; dsimp only at *; omega)
  right_inv j := by have := j.isLt; dsimp only; split_ifs <;>
    first | exact Fin.ext (by dsimp only; omega) | (exfalso; dsimp only at *; omega)

private def splitToBlockMatrix (R : Type*) [CommRing R] (p : ℕ) :
    Matrix (Fin (2 * p)) (Fin (2 * p)) R :=
  (1 : Matrix (Fin (2 * p)) (Fin (2 * p)) R).submatrix id (splitToBlockEquiv p)

private lemma splitToBlockMatrix_congr (R : Type*) [CommRing R] (p : ℕ) :
    (splitToBlockMatrix R p)ᵀ * symplecticSplit R p * splitToBlockMatrix R p =
      symplecticBlockDiag p R := by
  rw [show (splitToBlockMatrix R p)ᵀ * symplecticSplit R p * splitToBlockMatrix R p =
      (symplecticSplit R p).submatrix (splitToBlockEquiv p) (splitToBlockEquiv p) by
    ext i j; simp only [Matrix.mul_apply, transpose_apply, splitToBlockMatrix, submatrix_apply,
      id_eq, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]]
  ext i j
  simp only [submatrix_apply, symplecticSplit_apply, symplecticBlockDiag_apply,
    splitToBlockEquiv, Equiv.coe_fn_mk]
  have hi2 := i.isLt; have hj2 := j.isLt
  rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj <;>
    simp only [hi, hj, ↓reduceIte, one_ne_zero, zero_ne_one, and_false, and_true, Fin.val_mk] <;>
    split_ifs <;> first | rfl | omega

private lemma det_splitToBlockMatrix (R : Type*) [CommRing R] (p : ℕ) :
    (splitToBlockMatrix R p).det = (-1 : R) ^ (p * (p - 1) / 2) := by
  have hZ : (splitToBlockMatrix ℤ p).det = (-1 : ℤ) ^ (p * (p - 1) / 2) := by
    have hpf := (isAlternating_symplecticSplit ℤ p).pfaffian_congr (splitToBlockMatrix ℤ p)
    rw [_root_.Matrix.IsAlternating.pfaffian_eq_of_eq _ (isAlternating_symplecticBlockDiag p ℤ) rfl
        fun i j ↦ congrFun (congrFun (splitToBlockMatrix_congr ℤ p) i) j,
      pfaffian_symplecticBlockDiag, pfaffian_symplecticSplit] at hpf
    have hmul := congrArg (· * (-1 : ℤ) ^ (p * (p - 1) / 2)) hpf.symm
    simp only [one_mul, mul_assoc, ← pow_add] at hmul
    rwa [show p * (p - 1) / 2 + p * (p - 1) / 2 = 2 * (p * (p - 1) / 2) by omega,
      pow_mul, neg_one_sq, one_pow, mul_one] at hmul
  have hdet := congrArg (Int.castRingHom R) hZ
  rw [RingHom.map_det, show (Int.castRingHom R).mapMatrix (splitToBlockMatrix ℤ p) =
    splitToBlockMatrix R p by ext i j; simp [splitToBlockMatrix, Matrix.one_apply]] at hdet
  simpa using hdet

private lemma det_eq_pfaffian_of_congr_symplecticBlockDiag {R : Type*} [CommRing R] {p : ℕ}
    {A P : Matrix (Fin (2 * p)) (Fin (2 * p)) R} (hA : A.IsAlternating)
    (hP : Pᵀ * symplecticBlockDiag p R * P = A) : P.det = hA.pfaffian := by
  have hpf := (isAlternating_symplecticBlockDiag p R).pfaffian_congr P
  rw [_root_.Matrix.IsAlternating.pfaffian_eq_of_eq _ hA rfl
      fun i j ↦ congrFun (congrFun hP i) j,
    pfaffian_symplecticBlockDiag, mul_one] at hpf; exact hpf.symm

/-- **Positive-Pfaffian congruence factorization onto `symplecticBlockDiag`.** Every real
`2p × 2p` alternating matrix `A` with strictly positive Pfaffian factors as
`Pᵀ * symplecticBlockDiag p ℝ * P` for some real matrix `P` with `0 < P.det`. -/
theorem IsAlternating.exists_congr_symplecticBlockDiag_of_pfaffian_pos {p : ℕ}
    {A : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ} (hA : A.IsAlternating) (hpos : 0 < hA.pfaffian) :
    ∃ P : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ,
      0 < P.det ∧ Pᵀ * symplecticBlockDiag p ℝ * P = A := by
  have hdet_ne : A.det ≠ 0 := by rw [← hA.pfaffian_sq_eq_det]; exact pow_ne_zero 2 hpos.ne'
  have huA : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_ne
  obtain ⟨k, d, hkd, S, huS, _, hd, hS⟩ :=
    _root_.Matrix.exists_isUnit_det_transpose_mul_self_eq_altNormalForm
      hA.diag_eq_zero hA.transpose_eq_neg
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv0 : A *ᵥ v = 0 := by simpa [mulVecLin_apply] using hv
    calc v = (1 : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) *ᵥ v := (one_mulVec v).symm
      _ = (A⁻¹ * A) *ᵥ v := by rw [nonsing_inv_mul _ huA]
      _ = A⁻¹ *ᵥ (A *ᵥ v) := by simp [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv0, mulVec_zero]
  obtain rfl : d = 0 := by simp [hd, hker]
  obtain rfl : k = p := by omega
  have hnf : (altNormalForm ℝ k 0).submatrix (finCongr hkd.symm) (finCongr hkd.symm) =
      symplecticBlockDiag k ℝ := by
    ext i j
    have hi := i.isLt; have hj := j.isLt
    simp only [submatrix_apply, altNormalForm_apply, symplecticBlockDiag_apply, finCongr_apply,
      Fin.val_cast]
    split_ifs <;> first | rfl | omega
  rw [hnf] at hS
  let P : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := S⁻¹
  have hP_eq : Pᵀ * symplecticBlockDiag k ℝ * P = A := by
    rw [← hS]
    have hL : Pᵀ * Sᵀ = 1 := by
      rw [← transpose_mul, mul_nonsing_inv S huS, transpose_one]
    calc Pᵀ * (Sᵀ * A * S) * P
        = (Pᵀ * Sᵀ) * A * (S * P) := by simp only [Matrix.mul_assoc]
      _ = 1 * A * 1 := by rw [hL, mul_nonsing_inv S huS]
      _ = A := by simp
  exact ⟨P, (det_eq_pfaffian_of_congr_symplecticBlockDiag hA hP_eq).symm ▸ hpos, hP_eq⟩

/-- **Positive-Pfaffian congruence factorization onto `symplecticSplit`.** Every real `2p × 2p`
alternating matrix `A` with strictly positive Pfaffian factors as
`Tᵀ * symplecticSplit ℝ p * T` for an invertible matrix `T` satisfying `|T.det| = hA.pfaffian` and
`0 < (-1) ^ (p * (p - 1) / 2) * T.det`. -/
theorem IsAlternating.exists_congr_symplecticSplit_of_pfaffian_pos {p : ℕ}
    {A : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ} (hA : A.IsAlternating) (hpos : 0 < hA.pfaffian) :
    ∃ T : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ,
      IsUnit T.det ∧ Tᵀ * symplecticSplit ℝ p * T = A ∧ |T.det| = hA.pfaffian ∧
        0 < (-1 : ℝ) ^ (p * (p - 1) / 2) * T.det := by
  obtain ⟨P, _, hP_eq⟩ := IsAlternating.exists_congr_symplecticBlockDiag_of_pfaffian_pos hA hpos
  let T := splitToBlockMatrix ℝ p * P
  have hT_det : T.det = (-1 : ℝ) ^ (p * (p - 1) / 2) * hA.pfaffian := by
    rw [det_mul, det_splitToBlockMatrix, det_eq_pfaffian_of_congr_symplecticBlockDiag hA hP_eq]
  refine ⟨T, by rw [isUnit_iff_ne_zero, hT_det]; exact mul_ne_zero (by simp) hpos.ne',
    by rw [← hP_eq, ← splitToBlockMatrix_congr ℝ p]; dsimp only [T]
       rw [transpose_mul]; simp only [Matrix.mul_assoc],
    by rw [hT_det, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos],
    by rw [hT_det, ← mul_assoc, ← pow_add,
      show p * (p - 1) / 2 + p * (p - 1) / 2 = 2 * (p * (p - 1) / 2) by omega,
      pow_mul, neg_one_sq, one_pow, one_mul]; exact hpos⟩

/-- **Path-connectedness of the positive-Pfaffian alternating locus.** For every `p : ℕ`, the set
of real `2p × 2p` alternating matrices with strictly positive Pfaffian is path-connected. -/
theorem isPathConnected_posPfaffian (p : ℕ) :
    IsPathConnected {A : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ |
      ∃ hA : A.IsAlternating, 0 < hA.pfaffian} := by
  let Φ : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ → Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ :=
    fun P ↦ Pᵀ * symplecticBlockDiag p ℝ * P
  have himg : Φ '' {P : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ | 0 < P.det} =
      {A : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ | ∃ hA : A.IsAlternating, 0 < hA.pfaffian} := by
    ext A; constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨(isAlternating_symplecticBlockDiag p ℝ).congr P, by
        rwa [(isAlternating_symplecticBlockDiag p ℝ).pfaffian_congr P,
          pfaffian_symplecticBlockDiag, mul_one]⟩
    · rintro ⟨hA, hpos⟩
      exact IsAlternating.exists_congr_symplecticBlockDiag_of_pfaffian_pos hA hpos
  rw [← himg]
  exact isPathConnected_posDet.image ((continuous_id.matrix_transpose.mul continuous_const).mul
    continuous_id)

/-- **Continuous invertible split symplectic path lift.** Given any two real `2p × 2p` alternating
matrices `A` and `B` with strictly positive Pfaffians, there exists a continuous path
`T : unitInterval → Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ` of invertible matrices such that
`(T r)ᵀ * symplecticSplit ℝ p * T r` joins `A` to `B` within the positive-Pfaffian locus
and satisfies `|(T r).det| = Pf((T r)ᵀ * symplecticSplit ℝ p * T r)` for every `r`. -/
theorem exists_continuous_path_symplecticSplit_factor {p : ℕ}
    {A B : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ} (hA : A.IsAlternating) (hB : B.IsAlternating)
    (hA_pos : 0 < hA.pfaffian) (hB_pos : 0 < hB.pfaffian) :
    ∃ T : unitInterval → Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ,
      Continuous T ∧ (∀ r : unitInterval, IsUnit (T r).det) ∧
      (T 0)ᵀ * symplecticSplit ℝ p * T 0 = A ∧
      (T 1)ᵀ * symplecticSplit ℝ p * T 1 = B ∧
      ∀ r : unitInterval,
        let γ := (T r)ᵀ * symplecticSplit ℝ p * T r
        ∃ hγ : γ.IsAlternating, 0 < hγ.pfaffian ∧ |(T r).det| = hγ.pfaffian := by
  obtain ⟨P₀, hP₀_det, hP₀_eq⟩ :=
    IsAlternating.exists_congr_symplecticBlockDiag_of_pfaffian_pos hA hA_pos
  obtain ⟨P₁, hP₁_det, hP₁_eq⟩ :=
    IsAlternating.exists_congr_symplecticBlockDiag_of_pfaffian_pos hB hB_pos
  obtain ⟨P, hP_mem⟩ := isPathConnected_posDet.joinedIn P₀ hP₀_det P₁ hP₁_det
  let Q := splitToBlockMatrix ℝ p
  let T : unitInterval → Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ := fun r ↦ Q * P r
  have hfactor (r : unitInterval) :
      (T r)ᵀ * symplecticSplit ℝ p * T r = (P r)ᵀ * symplecticBlockDiag p ℝ * P r := by
    rw [← splitToBlockMatrix_congr ℝ p]; dsimp only [T, Q]
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  refine ⟨T, continuous_const.mul P.continuous, fun r ↦ ?_,
    by rw [hfactor 0, P.source, hP₀_eq], by rw [hfactor 1, P.target, hP₁_eq], fun r ↦ ?_⟩
  · rw [isUnit_iff_ne_zero, show (T r).det = Q.det * (P r).det from det_mul Q (P r),
      det_splitToBlockMatrix]
    exact mul_ne_zero (by simp) (hP_mem r).ne'
  · dsimp only
    have hγ := (isAlternating_symplecticSplit ℝ p).congr (T r)
    have hpf := det_eq_pfaffian_of_congr_symplecticBlockDiag hγ (hfactor r).symm
    refine ⟨hγ, hpf ▸ hP_mem r, ?_⟩
    rw [← hpf, show (T r).det = Q.det * (P r).det from det_mul Q (P r), det_splitToBlockMatrix,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hP_mem r)]

end SymplecticSplitAndPaths

/-! ### 4. Block Alternating Schur Complement and Symplectic Embeddings -/

section BlockSchurAndSymplectic

/-- The **block alternating Schur dual** `M'` of a `2 × 2`-block matrix
`M = [[M₁₁, M₁₂], [M₂₁, M₂₂]]` over a commutative ring `R`, given by
`[[M₁₁⁻¹, -M₁₁⁻¹ * M₁₂], [M₂₁ * M₁₁⁻¹, M₂₂ - M₂₁ * M₁₁⁻¹ * M₁₂]]`. -/
@[expose] noncomputable def altSchurDual {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix (m ⊕ n) (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks M.toBlocks₁₁⁻¹ (-M.toBlocks₁₁⁻¹ * M.toBlocks₁₂)
    (M.toBlocks₂₁ * M.toBlocks₁₁⁻¹) (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂)

@[simp, grind =] theorem toBlocks₁₁_altSchurDual {m n R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (altSchurDual M).toBlocks₁₁ = M.toBlocks₁₁⁻¹ := rfl

@[simp, grind =] theorem toBlocks₁₂_altSchurDual {m n R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (altSchurDual M).toBlocks₁₂ = -M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ := rfl

@[simp, grind =] theorem toBlocks₂₁_altSchurDual {m n R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (altSchurDual M).toBlocks₂₁ = M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ := rfl

@[simp, grind =] theorem toBlocks₂₂_altSchurDual {m n R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (altSchurDual M).toBlocks₂₂ = M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ :=
  rfl

private lemma isAlternating_inv {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {A : Matrix m m R} (hA : A.IsAlternating) (hu : IsUnit A.det) : A⁻¹.IsAlternating := by
  have htr : A⁻¹ᵀ = -A⁻¹ := by
    have hmul : (-A⁻¹ᵀ) * A = 1 := by
      rw [Matrix.neg_mul, ← Matrix.mul_neg, ← hA.transpose_eq_neg, ← transpose_mul,
        mul_nonsing_inv A hu, transpose_one]
    rw [← neg_neg (A⁻¹ᵀ), show -A⁻¹ᵀ = A⁻¹ by
      rw [← Matrix.mul_one (-A⁻¹ᵀ), ← mul_nonsing_inv A hu, ← Matrix.mul_assoc, hmul,
        Matrix.one_mul]]
  rw [show A⁻¹ = -(A⁻¹ᵀ * A * A⁻¹) by
    rw [Matrix.mul_assoc, mul_nonsing_inv A hu, Matrix.mul_one, htr, neg_neg]]
  exact (hA.congr A⁻¹).neg

private lemma neg_transpose_toBlocks₂₁ {m n R : Type*} [Ring R]
    {M : Matrix (m ⊕ n) (m ⊕ n) R} (hM : M.IsAlternating) : -M.toBlocks₂₁ᵀ = M.toBlocks₁₂ := by
  ext i j
  simpa [toBlocks₂₁, toBlocks₁₂] using neg_eq_iff_eq_neg.mpr (hM.apply_symm (Sum.inl i) (Sum.inr j))

/-- **Preservation of alternating structure under block Schur duality.** Over every commutative
ring `R`, if `M : Matrix (m ⊕ n) (m ⊕ n) R` is alternating and `M.toBlocks₁₁` has unit determinant,
then `PaperLib.Matrix.altSchurDual M` is alternating. -/
theorem isAlternating_altSchurDual {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {M : Matrix (m ⊕ n) (m ⊕ n) R} (hM : M.IsAlternating) (hu : IsUnit M.toBlocks₁₁.det) :
    (altSchurDual M).IsAlternating := by
  have h11_inv : M.toBlocks₁₁⁻¹.IsAlternating := isAlternating_inv (hM.submatrix Sum.inl) hu
  have h21_tr : M.toBlocks₂₁ᵀ = -M.toBlocks₁₂ := by rw [← neg_transpose_toBlocks₂₁ hM, neg_neg]
  have h12_tr : M.toBlocks₁₂ᵀ = -M.toBlocks₂₁ := by
    rw [← neg_transpose_toBlocks₂₁ hM, transpose_neg, transpose_transpose]
  have hschur : (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂).IsAlternating := by
    rw [show M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ =
        M.toBlocks₂₂ + M.toBlocks₁₂ᵀ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ by
      rw [h12_tr, Matrix.neg_mul, Matrix.neg_mul, sub_eq_add_neg]]
    exact (hM.submatrix Sum.inr).add (h11_inv.congr M.toBlocks₁₂)
  refine isAlternating_iff.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [altSchurDual, fromBlocks_transpose, fromBlocks_neg, h11_inv.transpose_eq_neg,
      hschur.transpose_eq_neg]
    congr 1
    · rw [transpose_mul, h11_inv.transpose_eq_neg, h21_tr, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.neg_mul, neg_neg]
    · rw [transpose_mul, transpose_neg, h11_inv.transpose_eq_neg, h12_tr, neg_neg, Matrix.neg_mul]
  · cases x with | inl i => exact h11_inv.diag_eq_zero i | inr j => exact hschur.diag_eq_zero j

/-- Ambient `(2p + 2q) × (2p + 2q)` block split symplectic matrix
`J = diag(J₀, [[0, I_q], [-I_q, 0]])`. -/
@[expose] def blockSymplecticJ (R : Type*) [Ring R] (p q : ℕ) :
    Matrix (Fin (2 * p) ⊕ Fin q ⊕ Fin q) (Fin (2 * p) ⊕ Fin q ⊕ Fin q) R :=
  fromBlocks (symplecticSplit R p) 0 0 (fromBlocks 0 (1 : Matrix (Fin q) (Fin q) R) (-1) 0)

/-- Definitional unfolding of `PaperLib.Matrix.blockSymplecticJ`. -/
theorem blockSymplecticJ_def (R : Type*) [Ring R] (p q : ℕ) : blockSymplecticJ R p q =
    fromBlocks (symplecticSplit R p) 0 0 (fromBlocks 0 (1 : Matrix (Fin q) (Fin q) R) (-1) 0) :=
  rfl

/-- Positive upper-half matrix `J'` obtained by replacing the negative entries of
`PaperLib.Matrix.blockSymplecticJ R p q` by `0`. -/
@[expose] def blockSymplecticJPos (R : Type*) [Ring R] (p q : ℕ) :
    Matrix (Fin (2 * p) ⊕ Fin q ⊕ Fin q) (Fin (2 * p) ⊕ Fin q ⊕ Fin q) R :=
  fromBlocks (Matrix.of fun i j : Fin (2 * p) ↦ if i.val + p = j.val then (1 : R) else 0) 0 0
    (fromBlocks 0 (1 : Matrix (Fin q) (Fin q) R) 0 0)

/-- Definitional unfolding of `PaperLib.Matrix.blockSymplecticJPos`. -/
theorem blockSymplecticJPos_def (R : Type*) [Ring R] (p q : ℕ) : blockSymplecticJPos R p q =
    fromBlocks (Matrix.of fun i j : Fin (2 * p) ↦ if i.val + p = j.val then (1 : R) else 0) 0 0
      (fromBlocks 0 (1 : Matrix (Fin q) (Fin q) R) 0 0) := rfl

/-- Exact skew-symmetrization identity `J' - (J')ᵀ = J`. -/
theorem blockSymplecticJPos_sub_transpose (R : Type*) [Ring R] (p q : ℕ) :
    blockSymplecticJPos R p q - (blockSymplecticJPos R p q)ᵀ = blockSymplecticJ R p q := by
  rw [blockSymplecticJPos_def, blockSymplecticJ_def, sub_eq_add_neg, fromBlocks_transpose,
    fromBlocks_neg, fromBlocks_add]
  congr 1
  · ext i j; have hi := i.isLt
    simp only [Matrix.add_apply, Matrix.neg_apply, of_apply, transpose_apply, symplecticSplit_apply]
    split_ifs <;> first | omega | simp
  · simp
  · simp
  · rw [fromBlocks_transpose, fromBlocks_neg, fromBlocks_add]; simp

/-- Primal symplectic block embedding matrix `[[A₁₁, 0], [0, I_q], [A₂₁, A₂₂]]`. -/
@[expose] def symplecticPrimalEmbed {R : Type*} [Ring R] {p q : ℕ}
    (A₁₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) R) (A₂₁ : Matrix (Fin q) (Fin (2 * p)) R)
    (A₂₂ : Matrix (Fin q) (Fin q) R) :
    Matrix (Fin (2 * p) ⊕ Fin q ⊕ Fin q) (Fin (2 * p) ⊕ Fin q) R :=
  fromBlocks A₁₁ 0 (fromRows 0 A₂₁) (fromRows 1 A₂₂)

/-- Definitional unfolding of `PaperLib.Matrix.symplecticPrimalEmbed`. -/
theorem symplecticPrimalEmbed_def {R : Type*} [Ring R] {p q : ℕ}
    (A₁₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) R) (A₂₁ : Matrix (Fin q) (Fin (2 * p)) R)
    (A₂₂ : Matrix (Fin q) (Fin q) R) :
    symplecticPrimalEmbed A₁₁ A₂₁ A₂₂ = fromBlocks A₁₁ 0 (fromRows 0 A₂₁) (fromRows 1 A₂₂) := rfl

/-- Dual symplectic block embedding matrix
`[[-J₀ (A₁₁ᵀ)⁻¹, -J₀ (A₁₁ᵀ)⁻¹ A₂₁ᵀ], [0, I_q], [0, A₂₂ᵀ]]`. -/
@[expose] noncomputable def symplecticDualEmbed {R : Type*} [CommRing R] {p q : ℕ}
    (A₁₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) R) (A₂₁ : Matrix (Fin q) (Fin (2 * p)) R)
    (A₂₂ : Matrix (Fin q) (Fin q) R) :
    Matrix (Fin (2 * p) ⊕ Fin q ⊕ Fin q) (Fin (2 * p) ⊕ Fin q) R :=
  fromBlocks (-(symplecticSplit R p * A₁₁ᵀ⁻¹)) (-(symplecticSplit R p * A₁₁ᵀ⁻¹) * A₂₁ᵀ)
    0 (fromRows 1 A₂₂ᵀ)

/-- Definitional unfolding of `PaperLib.Matrix.symplecticDualEmbed`. -/
theorem symplecticDualEmbed_def {R : Type*} [CommRing R] {p q : ℕ}
    (A₁₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) R) (A₂₁ : Matrix (Fin q) (Fin (2 * p)) R)
    (A₂₂ : Matrix (Fin q) (Fin q) R) : symplecticDualEmbed A₁₁ A₂₁ A₂₂ =
      fromBlocks (-(symplecticSplit R p * A₁₁ᵀ⁻¹)) (-(symplecticSplit R p * A₁₁ᵀ⁻¹) * A₂₁ᵀ)
        0 (fromRows 1 A₂₂ᵀ) := rfl

private lemma fromBlocks_J₂₂_mul_fromRows {R : Type*} [Ring R] {q m : ℕ}
    (A B : Matrix (Fin q) (Fin m) R) :
    fromBlocks (0 : Matrix (Fin q) (Fin q) R) 1 (-1) 0 * fromRows A B = fromRows B (-A) := by
  ext (i | i) j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, fromRows_apply_inl, fromRows_apply_inr]

private lemma transpose_fromRows_mul_fromRows {R : Type*} [Ring R] {q m n : ℕ}
    (A B : Matrix (Fin q) (Fin m) R) (C D : Matrix (Fin q) (Fin n) R) :
    (fromRows A B)ᵀ * fromRows C D = Aᵀ * C + Bᵀ * D := by
  ext i j; simp [Matrix.mul_apply, fromRows_apply_inl, fromRows_apply_inr]

private lemma symplecticSplit_mul_neg_mul {R : Type*} [Ring R] {p : ℕ}
    (M : Matrix (Fin (2 * p)) (Fin (2 * p)) R) :
    symplecticSplit R p * (-(symplecticSplit R p * M)) = M := by
  simp only [Matrix.mul_neg, ← Matrix.mul_assoc, symplecticSplit_mul_symplecticSplit,
    neg_mul, Matrix.one_mul, neg_neg]

/-- **Primal symplectic Gram identity**:
`(symplecticPrimalEmbed A₁₁ A₂₁ A₂₂)ᵀ * blockSymplecticJ R p q * symplecticPrimalEmbed A₁₁ A₂₁ A₂₂`
equals `M` whenever `M` is alternating with `A₁₁ᵀ * J₀ * A₁₁ = M₁₁`, `A₂₁ = M₂₁`, and
`A₂₂ - A₂₂ᵀ = M₂₂`. -/
theorem symplecticPrimalEmbed_transpose_mul_blockSymplecticJ_mul {R : Type*} [CommRing R] {p q : ℕ}
    {M : Matrix (Fin (2 * p) ⊕ Fin q) (Fin (2 * p) ⊕ Fin q) R} (hM : M.IsAlternating)
    {A₁₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) R} {A₂₁ : Matrix (Fin q) (Fin (2 * p)) R}
    {A₂₂ : Matrix (Fin q) (Fin q) R} (hA₁₁ : A₁₁ᵀ * symplecticSplit R p * A₁₁ = M.toBlocks₁₁)
    (hA₂₁ : A₂₁ = M.toBlocks₂₁) (hA₂₂ : A₂₂ - A₂₂ᵀ = M.toBlocks₂₂) :
    (symplecticPrimalEmbed A₁₁ A₂₁ A₂₂)ᵀ * blockSymplecticJ R p q *
        symplecticPrimalEmbed A₁₁ A₂₁ A₂₂ = M := by
  rw [symplecticPrimalEmbed_def, blockSymplecticJ_def, Matrix.mul_assoc, fromBlocks_multiply,
    fromBlocks_transpose, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero,
    fromBlocks_J₂₂_mul_fromRows, transpose_fromRows_mul_fromRows, transpose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, neg_zero]
  rw [← Matrix.mul_assoc, hA₁₁, hA₂₁, neg_transpose_toBlocks₂₁ hM, ← sub_eq_add_neg, hA₂₂]
  exact fromBlocks_toBlocks M

/-- **Dual symplectic Gram identity**:
`(symplecticDualEmbed A₁₁ A₂₁ A₂₂)ᵀ * blockSymplecticJ R p q * symplecticDualEmbed A₁₁ A₂₁ A₂₂`
equals `-altSchurDual M` whenever `A₁₁` has unit determinant and `A₁₁ᵀ * J₀ * A₁₁ = M₁₁`,
`A₂₁ = M₂₁`, and `A₂₂ - A₂₂ᵀ = M₂₂`. -/
theorem symplecticDualEmbed_transpose_mul_blockSymplecticJ_mul {R : Type*} [CommRing R] {p q : ℕ}
    {M : Matrix (Fin (2 * p) ⊕ Fin q) (Fin (2 * p) ⊕ Fin q) R} (hM : M.IsAlternating)
    {A₁₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) R} {A₂₁ : Matrix (Fin q) (Fin (2 * p)) R}
    {A₂₂ : Matrix (Fin q) (Fin q) R} (hu : IsUnit A₁₁.det)
    (hA₁₁ : A₁₁ᵀ * symplecticSplit R p * A₁₁ = M.toBlocks₁₁)
    (hA₂₁ : A₂₁ = M.toBlocks₂₁) (hA₂₂ : A₂₂ - A₂₂ᵀ = M.toBlocks₂₂) :
    (symplecticDualEmbed A₁₁ A₂₁ A₂₂)ᵀ * blockSymplecticJ R p q *
        symplecticDualEmbed A₁₁ A₂₁ A₂₂ = -altSchurDual M := by
  let J₀ := symplecticSplit R p
  have hJ₀_tr : J₀ᵀ = -J₀ := (isAlternating_symplecticSplit R p).transpose_eq_neg
  have hu_tr : IsUnit A₁₁ᵀ.det := by rwa [det_transpose]
  have h12 : -A₂₁ᵀ = M.toBlocks₁₂ := by rw [hA₂₁, neg_transpose_toBlocks₂₁ hM]
  have hM₁₁_inv : M.toBlocks₁₁⁻¹ = -(A₁₁⁻¹ * J₀ * A₁₁ᵀ⁻¹) := by
    have hdet : IsUnit M.toBlocks₁₁.det := by
      rw [← hA₁₁, det_mul, det_mul, det_transpose, det_symplecticSplit, mul_one]; exact hu.mul hu
    have hmul : M.toBlocks₁₁ * (-(A₁₁⁻¹ * J₀ * A₁₁ᵀ⁻¹)) = 1 := by
      rw [← hA₁₁, Matrix.mul_neg]
      calc -(A₁₁ᵀ * J₀ * A₁₁ * (A₁₁⁻¹ * J₀ * A₁₁ᵀ⁻¹))
          = -(A₁₁ᵀ * J₀ * (A₁₁ * A₁₁⁻¹) * J₀ * A₁₁ᵀ⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [mul_nonsing_inv A₁₁ hu, Matrix.mul_one, Matrix.mul_assoc A₁₁ᵀ J₀,
              symplecticSplit_mul_symplecticSplit, Matrix.mul_neg, Matrix.mul_one, neg_mul,
              neg_neg, mul_nonsing_inv A₁₁ᵀ hu_tr]
    rw [← Matrix.mul_one M.toBlocks₁₁⁻¹, ← hmul, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet,
      Matrix.one_mul]
  let S₁₁ := -(J₀ * A₁₁ᵀ⁻¹)
  have hcore : S₁₁ᵀ * (J₀ * S₁₁) = -M.toBlocks₁₁⁻¹ := by
    have htr : S₁₁ᵀ = A₁₁⁻¹ * J₀ := by
      simp only [S₁₁, transpose_neg, transpose_mul, hJ₀_tr, transpose_nonsing_inv,
        transpose_transpose, Matrix.mul_neg, neg_neg]
    rw [htr, symplecticSplit_mul_neg_mul, hM₁₁_inv, neg_neg, Matrix.mul_assoc]
  rw [symplecticDualEmbed_def, blockSymplecticJ_def, altSchurDual, fromBlocks_neg, Matrix.mul_assoc,
    fromBlocks_multiply, fromBlocks_transpose, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero,
    fromBlocks_J₂₂_mul_fromRows, transpose_fromRows_mul_fromRows, transpose_one,
    transpose_transpose, Matrix.one_mul]
  change fromBlocks (S₁₁ᵀ * (J₀ * S₁₁)) (S₁₁ᵀ * (J₀ * (S₁₁ * A₂₁ᵀ)))
      ((S₁₁ * A₂₁ᵀ)ᵀ * (J₀ * S₁₁)) ((S₁₁ * A₂₁ᵀ)ᵀ * (J₀ * (S₁₁ * A₂₁ᵀ)) + (A₂₂ᵀ + A₂₂ * -1)) =
    fromBlocks (-M.toBlocks₁₁⁻¹) (-(-M.toBlocks₁₁⁻¹ * M.toBlocks₁₂))
      (-(M.toBlocks₂₁ * M.toBlocks₁₁⁻¹))
      (-(M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂))
  congr 1
  · rw [← Matrix.mul_assoc J₀, ← Matrix.mul_assoc, hcore, ← h12, Matrix.mul_neg, neg_neg]
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, hcore, hA₂₁, Matrix.mul_neg]
  · rw [transpose_mul, transpose_transpose, Matrix.mul_neg, Matrix.mul_one]
    calc A₂₁ * S₁₁ᵀ * (J₀ * (S₁₁ * A₂₁ᵀ)) + (A₂₂ᵀ + -A₂₂)
        = A₂₁ * (S₁₁ᵀ * (J₀ * S₁₁)) * A₂₁ᵀ - (A₂₂ - A₂₂ᵀ) := by
            simp only [Matrix.mul_assoc, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]
      _ = -(M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) := by
            rw [hcore, ← h12, hA₂₁, hA₂₂]
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, sub_eq_add_neg, neg_add_rev,
              add_comm]

/-- **Cross symplectic pairing identity**:
`(symplecticPrimalEmbed A₁₁ A₂₁ A₂₂)ᵀ * blockSymplecticJ R p q * symplecticDualEmbed A₁₁ A₂₁ A₂₂`
equals `fromBlocks 1 0 0 0`. -/
theorem symplecticPrimalEmbed_transpose_mul_blockSymplecticJ_mul_symplecticDualEmbed
    {R : Type*} [CommRing R] {p q : ℕ} {A₁₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) R}
    (A₂₁ : Matrix (Fin q) (Fin (2 * p)) R) (A₂₂ : Matrix (Fin q) (Fin q) R) (hu : IsUnit A₁₁.det) :
    (symplecticPrimalEmbed A₁₁ A₂₁ A₂₂)ᵀ * blockSymplecticJ R p q *
        symplecticDualEmbed A₁₁ A₂₁ A₂₂ =
      fromBlocks (1 : Matrix (Fin (2 * p)) (Fin (2 * p)) R) 0 0 0 := by
  have hu_tr : IsUnit A₁₁ᵀ.det := by rwa [det_transpose]
  rw [symplecticPrimalEmbed_def, symplecticDualEmbed_def, blockSymplecticJ_def, Matrix.mul_assoc,
    fromBlocks_multiply, fromBlocks_transpose, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero,
    fromBlocks_J₂₂_mul_fromRows, transpose_fromRows_mul_fromRows, transpose_one, Matrix.one_mul]
  congr 1
  · rw [symplecticSplit_mul_neg_mul, mul_nonsing_inv A₁₁ᵀ hu_tr]
  · rw [← Matrix.mul_assoc (symplecticSplit R p) _ A₂₁ᵀ, symplecticSplit_mul_neg_mul,
      ← Matrix.mul_assoc, mul_nonsing_inv A₁₁ᵀ hu_tr, Matrix.one_mul, Matrix.mul_neg,
      Matrix.mul_one, add_neg_cancel]
  · rw [Matrix.mul_neg, Matrix.mul_one, add_neg_cancel]

end BlockSchurAndSymplectic

/-! ### 5. Baire-Category Existence of All-Positive, `ℚ`-Linearly-Independent Sub-Pfaffians -/

section BaireLinearIndependence

private def restrictUpperOnes (R : Type*) [Ring R] {n : ℕ} (S : EvenFinset n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i ∈ S.val ∧ j ∈ S.val then if i < j then 1 else if j < i then -1 else 0 else 0

private lemma isAlternating_restrictUpperOnes (R : Type*) [Ring R] {n : ℕ} (S : EvenFinset n) :
    (restrictUpperOnes R S).IsAlternating := by
  refine isAlternating_iff.mpr ⟨?_, fun i ↦ by simp [restrictUpperOnes]⟩
  ext i j; simp only [transpose_apply, Matrix.neg_apply, restrictUpperOnes, of_apply]
  by_cases h : i ∈ S.val ∧ j ∈ S.val
  · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h]
    rcases lt_trichotomy i j with hij | rfl | hji <;> simp_all [lt_asymm]
  · rw [ite_eq_right (fun ⟨hj, hi⟩ ↦ h ⟨hi, hj⟩), ite_eq_right h, neg_zero]

private lemma principalSubPfaffian_restrictUpperOnes_self {R : Type*} [CommRing R] {n : ℕ}
    (S : EvenFinset n) : (restrictUpperOnes R S).principalSubPfaffian S = 1 := by
  rw [principalSubPfaffian_def, show (restrictUpperOnes R S).submatrix S.orderEmb S.orderEmb =
      upperOnesAlt R (2 * (S.val.card / 2)) by
      ext a b; simp [restrictUpperOnes, S.orderEmb_mem, S.orderEmb.lt_iff_lt],
    ← IsAlternating.pfaffian_eq_pfaffian (isAlternating_upperOnesAlt R (2 * (S.val.card / 2))),
    pfaffian_upperOnesAlt]

private lemma principalSubPfaffian_restrictUpperOnes_of_not_subset {R : Type*} [CommRing R] {n : ℕ}
    {S T : EvenFinset n} (hnot : ¬ T.val ⊆ S.val) :
    (restrictUpperOnes R S).principalSubPfaffian T = 0 := by
  obtain ⟨x, hxT, hxS⟩ := Finset.not_subset.mp hnot
  have hpos : 0 < T.val.card := Finset.card_pos.mpr ⟨x, hxT⟩
  obtain ⟨k, hk⟩ : ∃ k, T.val.card = 2 * (k + 1) := by
      obtain ⟨r, hr⟩ := T.property; exact ⟨r - 1, by omega⟩
  let emb : Fin (2 * (k + 1)) ↪o Fin n := T.val.orderEmbOfFin hk
  obtain ⟨p, hp⟩ : ∃ p : Fin (2 * (k + 1)), emb p = x := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hxT
  rw [principalSubPfaffian_eq_of_strictMono _ T emb.strictMono
    (fun r ↦ Finset.orderEmbOfFin_mem T.val hk r) hk]
  refine pfaffian_eq_zero_of_row_zero ((isAlternating_restrictUpperOnes R S).submatrix emb) p
    fun q ↦ by rw [submatrix_apply, hp, restrictUpperOnes, of_apply]; simp [hxS]

private lemma exists_restrictUpperOnes_eval_eq_coeff {R : Type*} [CommRing R] {n : ℕ}
    (c : EvenFinset n → R) (hne : c ≠ 0) :
    ∃ S₀ : EvenFinset n, c S₀ ≠ 0 ∧
      MvPolynomial.eval (strictUpperOfMatrix (restrictUpperOnes R S₀))
        (∑ S : EvenFinset n, c S • genericPrincipalSubPfaffian R n S) = c S₀ := by
  classical
  let supp := Finset.univ.filter fun S : EvenFinset n ↦ c S ≠ 0
  have hsupp : supp.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hne (funext fun S ↦ by_contra fun hS ↦
      Finset.notMem_empty S (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩))
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := Finset.exists_min_image supp (fun S ↦ S.val.card) hsupp
  refine ⟨S₀, (Finset.mem_filter.mp hS₀_mem).2, ?_⟩
  rw [map_sum, Finset.sum_eq_single S₀]
  · rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      eval_genericPrincipalSubPfaffian_strictUpperOfMatrix,
      principalSubPfaffian_restrictUpperOnes_self, mul_one]
  · intro T _ hTS₀
    by_cases hcT : c T = 0
    · rw [hcT, zero_smul, map_zero]
    · have hnot : ¬ T.val ⊆ S₀.val :=
        fun hsub ↦ hTS₀ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
        (hS₀_min T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hcT⟩))))
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        eval_genericPrincipalSubPfaffian_strictUpperOfMatrix,
        principalSubPfaffian_restrictUpperOnes_of_not_subset hnot, mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ S₀)).elim

/-- **Linear independence of generic principal sub-Pfaffians.** Over every commutative ring `R`, the
family `(genericPrincipalSubPfaffian R n S)_{S : EvenFinset n}` is `R`-linearly independent in
`MvPolynomial (StrictUpperIdx n) R`. -/
theorem linearIndependent_genericPrincipalSubPfaffian (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent R (genericPrincipalSubPfaffian R n) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne
  obtain ⟨S₀, hcS₀, heval⟩ :=
    exists_restrictUpperOnes_eval_eq_coeff c fun h ↦ hne fun S ↦ by rw [h]; rfl
  rw [hc, map_zero] at heval; exact hcS₀ heval.symm

private lemma dense_mvPolynomial_eval_ne_zero {σ : Type*}
    {P : MvPolynomial σ ℝ} (u₁ : σ → ℝ) (hP : MvPolynomial.eval u₁ P ≠ 0) :
    Dense {u : σ → ℝ | MvPolynomial.eval u P ≠ 0} := by
  intro u₀; rw [mem_closure_iff_nhds]; intro U hU
  let line : ℝ → (σ → ℝ) := fun t ↦ u₀ + t • (u₁ - u₀)
  let g : σ → Polynomial ℝ := fun e ↦
    Polynomial.C (u₀ e) + Polynomial.X * Polynomial.C (u₁ e - u₀ e)
  let q : Polynomial ℝ := MvPolynomial.aeval g P
  have hq_eval (t : ℝ) : q.eval t = MvPolynomial.eval (line t) P := by
    have hcomp : (Polynomial.aeval t).comp (MvPolynomial.aeval g) = MvPolynomial.aeval (line t) :=
      MvPolynomial.algHom_ext fun e ↦ by simp [g, line]
    simpa [q] using congrFun (congrArg DFunLike.coe hcomp) P
  have hq_ne : q ≠ 0 := fun h0 ↦ hP <| by
    have h1 := hq_eval 1
    rw [h0, Polynomial.eval_zero, show line 1 = u₁ by ext e; simp [line]] at h1; exact h1.symm
  have hcont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp <|
    (hcont.continuousAt (x := 0)).preimage_mem_nhds
      (by simpa [show line 0 = u₀ by ext e; simp [line]] using hU)
  have hfin : ({t : ℝ | q.eval t = 0}).Finite := (q.roots.toFinset.finite_toSet).subset fun t ht ↦
    by rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]; exact ht
  obtain ⟨t, ht_Ioo, ht_nroot⟩ := ((Set.Ioo_infinite hδ_pos).sdiff hfin).nonempty
  refine ⟨line t, hδ_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_Ioo.1]; exact ht_Ioo.2),
    by rw [Set.mem_ofPred_eq, ← hq_eval t]; exact ht_nroot⟩

/-- **Existence of an all-positive, `ℚ`-linearly-independent sub-Pfaffian alternating matrix.**
For every dimension `n : ℕ`, there exists a real `n × n` alternating matrix `ψ` whose principal
sub-Pfaffians are simultaneously strictly positive and `ℚ`-linearly independent. -/
theorem exists_isAlternating_pos_and_linearIndependent_subPfaffian (n : ℕ) :
    ∃ ψ : Matrix (Fin n) (Fin n) ℝ,
      ψ.IsAlternating ∧
      (∀ S : EvenFinset n, 0 < Matrix.principalSubPfaffian ψ S) ∧
      LinearIndependent ℚ (fun S : EvenFinset n ↦ Matrix.principalSubPfaffian ψ S) := by
  let U : Set (StrictUpperIdx n → ℝ) := ⋂ S : EvenFinset n,
    (fun u ↦ MvPolynomial.eval u (genericPrincipalSubPfaffian ℝ n S)) ⁻¹' Set.Ioi 0
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun S ↦
    isOpen_Ioi.preimage (MvPolynomial.continuous_eval (genericPrincipalSubPfaffian ℝ n S))
  have hU_nonempty : U.Nonempty := ⟨fun _ ↦ (1 : ℝ), Set.mem_iInter.mpr fun S ↦ by
    change 0 < MvPolynomial.eval (fun _ ↦ (1 : ℝ)) (genericPrincipalSubPfaffian ℝ n S)
    rw [eval_genericPrincipalSubPfaffian, show ofStrictUpper (fun _ : StrictUpperIdx n ↦ (1 : ℝ)) =
      upperOnesAlt ℝ n by ext i j; simp only [ofStrictUpper_apply, upperOnesAlt_apply]; rfl,
      principalSubPfaffian_upperOnesAlt]
    exact zero_lt_one⟩
  let Λ := {c : EvenFinset n → ℚ // c ≠ 0}
  let P : Λ → MvPolynomial (StrictUpperIdx n) ℝ :=
    fun c ↦ ∑ S : EvenFinset n, (c.val S : ℝ) • genericPrincipalSubPfaffian ℝ n S
  let V : Λ → Set (StrictUpperIdx n → ℝ) := fun c ↦ {u | MvPolynomial.eval u (P c) ≠ 0}
  have hV_open : ∀ c : Λ, IsOpen (V c) := fun c ↦
    isOpen_ne_fun (MvPolynomial.continuous_eval (P c)) continuous_const
  have hV_dense : ∀ c : Λ, Dense (V c) := fun c ↦ by
    obtain ⟨S₀, hcS₀, heval⟩ :=
        exists_restrictUpperOnes_eval_eq_coeff (fun S ↦ (c.val S : ℝ)) fun h ↦
      c.property (funext fun S ↦ Rat.cast_injective (α := ℝ) (by simpa using congrFun h S))
    exact dense_mvPolynomial_eval_ne_zero (strictUpperOfMatrix (restrictUpperOnes ℝ S₀))
      (heval.symm ▸ hcS₀)
  obtain ⟨u, hu_U, hu_inter⟩ :=
    (dense_iInter_of_isOpen hV_open hV_dense).inter_open_nonempty U hU_open hU_nonempty
  refine ⟨ofStrictUpper u, isAlternating_ofStrictUpper u,
    fun S ↦ by simpa [eval_genericPrincipalSubPfaffian] using Set.mem_iInter.mp hu_U S, ?_⟩
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne
  apply Set.mem_iInter.mp hu_inter ⟨c, fun h ↦ hne fun S ↦ by rw [h]; rfl⟩
  simp only [P, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    eval_genericPrincipalSubPfaffian]
  simpa [Rat.smul_def] using hc

end BaireLinearIndependence
end PaperLib.Matrix
