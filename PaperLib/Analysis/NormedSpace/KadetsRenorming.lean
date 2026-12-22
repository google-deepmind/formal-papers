/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.SubmultiplicativeRay
public import PaperLib.Analysis.NormedSpace.KadecKlee
public import TauCeti.Analysis.Normed.Module.BanachMazur

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Lovaglia's Convexity Functional and Kadets' Locally Uniformly Convex Renorming Theorem

This module formalizes definite equivalent seminorm spaces, Lovaglia's quadratic convexity
functional, permanence of local uniform convexity under finite suprema and `ℓ²`-perturbations of
seminorms, and Kadets' theorem (1959) that every separable real Banach space admits a
`(1 + ε)`-equivalent locally uniformly convex norm for every `ε > 0`.

## Main declarations

* `Seminorm.IsEquivalentToNorm`, `Seminorm.NormedSpace`,
  `Seminorm.NormedSpace.continuousLinearEquivOfBounds`, `Seminorm.NormedSpace.completeSpace`,
  `Seminorm.NormedSpace.separableSpace`: norm-equivalent seminorms and the induced normed space.
* `Seminorm.lovaglia`, `NormedSpace.lovaglia`: Lovaglia's quadratic convexity functional
  `Q_N(x, y) = 2 * N x ^ 2 + 2 * N y ^ 2 - N (x + y) ^ 2`.
* `Seminorm.sub_sq_le_lovaglia`, `Seminorm.lovaglia_nonneg`,
  `Seminorm.tendsto_apply_and_add_of_tendsto_lovaglia_zero`: nonnegativity and norm-convergence
  consequences of `Q_N(x, y_n) → 0`.
* `NormedSpace.strictConvexSpace_iff_lovaglia_eq_zero`,
  `NormedSpace.isLocallyUniformlyConvex_iff_tendsto_lovaglia_zero`,
  `Seminorm.isLocallyUniformlyConvex_normedSpace_iff`: characterizations of strict and local
  uniform convexity via Lovaglia's functional.
* `Seminorm.isLocallyUniformlyConvex_sup`, `Seminorm.isLocallyUniformlyConvex_sup'`: permanence of
  local uniform convexity under binary and nonempty finite suprema of equivalent seminorms.
* `Seminorm.l2Perturb`, `Seminorm.lovaglia_l2Perturb`,
  `Seminorm.isLocallyUniformlyConvex_l2Perturb_left`,
  `Seminorm.isLocallyUniformlyConvex_l2Perturb_right`,
  `Seminorm.isLocallyUniformlyConvex_l2Perturb_normSeminorm`: `ℓ²`-perturbation permanence.
* `NormedSpace.exists_seminorm_isLocallyUniformlyConvex_le_one_add`,
  `NormedSpace.exists_isLocallyUniformlyConvex_continuousLinearEquiv`,
  `NormedSpace.exists_seminorm_isLocallyUniformlyConvex_lp_one`: Kadets' separable locally
  uniformly convex `(1 + ε)`-renorming theorem, Banach–Mazur formulation, and `ℓ¹(ℕ; ℝ)` witness.

## References

* Rubén Medina, Andrés Quilis, *Non-uniformly continuous nearest point maps*, arXiv:2402.04747
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology ENNReal

/-! ### Section 1: Definite Equivalent Seminorm Spaces and Lovaglia's Functional -/

namespace Seminorm

section EquivalentToNorm
variable {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]

/-- A seminorm `N` on a real seminormed space `E` is *equivalent* to the ambient norm if there
exist positive constants `c` and `C` such that `c * ‖x‖ ≤ N x ≤ C * ‖x‖` for every `x : E`. -/
@[expose] def IsEquivalentToNorm (N : Seminorm ℝ E) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖

/-- Definitional unfolding of `Seminorm.IsEquivalentToNorm`. -/
theorem isEquivalentToNorm_def (N : Seminorm ℝ E) :
    N.IsEquivalentToNorm ↔
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖ := Iff.rfl

/-- Characterization of `Seminorm.IsEquivalentToNorm`. -/
theorem isEquivalentToNorm_iff (N : Seminorm ℝ E) :
    N.IsEquivalentToNorm ↔
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖ := Iff.rfl

end EquivalentToNorm

/-- The canonical ambient norm seminorm `normSeminorm ℝ E` is equivalent to the ambient norm. -/
theorem isEquivalentToNorm_normSeminorm (E : Type*) [SeminormedAddCommGroup E]
    [_root_.NormedSpace ℝ E] : (normSeminorm ℝ E).IsEquivalentToNorm :=
  ⟨1, 1, one_pos, one_pos, fun x ↦ by simp⟩

/-- Every seminorm bounded below by the norm of a real normed space is definite. -/
theorem IsDefinite.of_norm_le {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {N : Seminorm ℝ E} (h : ∀ x : E, ‖x‖ ≤ N x) : N.IsDefinite :=
  fun x hx ↦ norm_le_zero_iff.mp (hx ▸ h x)

/-- Every seminorm equivalent to the norm of a real normed space is definite. -/
theorem IsEquivalentToNorm.isDefinite {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    {N : Seminorm ℝ E} (hN : N.IsEquivalentToNorm) : N.IsDefinite := by
  obtain ⟨c, _, hc, _, hbounds⟩ := hN
  exact fun x hx ↦ norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right (hx ▸ (hbounds x).1) hc)

/-- Type wrapper equipping a real vector space `E` with the norm induced by a definite seminorm
`N : Seminorm ℝ E`. -/
@[ext]
structure NormedSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : Seminorm ℝ E) (hN : N.IsDefinite) where
  /-- Unwrap an element of `N.NormedSpace hN` back to the ambient vector space `E`. -/
  ofSeminorm : E

namespace NormedSpace

section AlgebraicAndNorm
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {N : Seminorm ℝ E} {hN : N.IsDefinite}

/-- Wrap an element of `E` into `N.NormedSpace hN`. -/
@[expose] def toSeminorm (N : Seminorm ℝ E) (hN : N.IsDefinite) (x : E) : N.NormedSpace hN := ⟨x⟩

lemma toSeminorm_def (N : Seminorm ℝ E) (hN : N.IsDefinite) (x : E) :
    toSeminorm N hN x = ⟨x⟩ := rfl

@[simp, grind =] lemma ofSeminorm_toSeminorm (x : E) : (toSeminorm N hN x).ofSeminorm = x := rfl

@[simp, grind =] lemma toSeminorm_ofSeminorm (x : N.NormedSpace hN) :
    toSeminorm N hN x.ofSeminorm = x := rfl

/-- Additive commutative group structure on `N.NormedSpace hN`. -/
instance instAddCommGroup : AddCommGroup (N.NormedSpace hN) where
  zero := ⟨0⟩; add x y := ⟨x.ofSeminorm + y.ofSeminorm⟩; neg x := ⟨-x.ofSeminorm⟩
  sub x y := ⟨x.ofSeminorm - y.ofSeminorm⟩
  nsmul n x := ⟨n • x.ofSeminorm⟩; zsmul n x := ⟨n • x.ofSeminorm⟩
  add_assoc x y z := NormedSpace.ext (add_assoc x.ofSeminorm y.ofSeminorm z.ofSeminorm)
  zero_add x := NormedSpace.ext (zero_add x.ofSeminorm)
  add_zero x := NormedSpace.ext (add_zero x.ofSeminorm)
  nsmul_zero x := NormedSpace.ext (zero_nsmul x.ofSeminorm)
  nsmul_succ n x := NormedSpace.ext (succ_nsmul x.ofSeminorm n)
  zsmul_zero' x := NormedSpace.ext (zero_zsmul x.ofSeminorm)
  zsmul_succ' n x := NormedSpace.ext (SubNegMonoid.zsmul_succ' n x.ofSeminorm)
  zsmul_neg' n x := NormedSpace.ext (SubNegMonoid.zsmul_neg' n x.ofSeminorm)
  sub_eq_add_neg x y := NormedSpace.ext (sub_eq_add_neg x.ofSeminorm y.ofSeminorm)
  neg_add_cancel x := NormedSpace.ext (neg_add_cancel x.ofSeminorm)
  add_comm x y := NormedSpace.ext (add_comm x.ofSeminorm y.ofSeminorm)

/-- Real vector space structure on `N.NormedSpace hN`. -/
instance instModule : Module ℝ (N.NormedSpace hN) where
  smul r x := ⟨r • x.ofSeminorm⟩
  one_smul x := NormedSpace.ext (one_smul ℝ x.ofSeminorm)
  mul_smul a b x := NormedSpace.ext (mul_smul a b x.ofSeminorm)
  smul_zero a := NormedSpace.ext (smul_zero a)
  smul_add a x y := NormedSpace.ext (smul_add a x.ofSeminorm y.ofSeminorm)
  add_smul a b x := NormedSpace.ext (add_smul a b x.ofSeminorm)
  zero_smul x := NormedSpace.ext (zero_smul ℝ x.ofSeminorm)

@[simp, grind =] lemma ofSeminorm_zero : (0 : N.NormedSpace hN).ofSeminorm = 0 := rfl

@[simp, grind =] lemma ofSeminorm_add (x y : N.NormedSpace hN) :
    (x + y).ofSeminorm = x.ofSeminorm + y.ofSeminorm := rfl

@[simp, grind =] lemma ofSeminorm_neg (x : N.NormedSpace hN) :
    (-x).ofSeminorm = -x.ofSeminorm := rfl

@[simp, grind =] lemma ofSeminorm_sub (x y : N.NormedSpace hN) :
    (x - y).ofSeminorm = x.ofSeminorm - y.ofSeminorm := rfl

@[simp, grind =] lemma ofSeminorm_smul (r : ℝ) (x : N.NormedSpace hN) :
    (r • x).ofSeminorm = r • x.ofSeminorm := rfl

@[simp, grind =] lemma toSeminorm_zero : toSeminorm N hN 0 = 0 := rfl

@[simp, grind =] lemma toSeminorm_add (x y : E) :
    toSeminorm N hN (x + y) = toSeminorm N hN x + toSeminorm N hN y := rfl

@[simp, grind =] lemma toSeminorm_neg (x : E) :
    toSeminorm N hN (-x) = -toSeminorm N hN x := rfl

@[simp, grind =] lemma toSeminorm_sub (x y : E) :
    toSeminorm N hN (x - y) = toSeminorm N hN x - toSeminorm N hN y := rfl

@[simp, grind =] lemma toSeminorm_smul (r : ℝ) (x : E) :
    toSeminorm N hN (r • x) = r • toSeminorm N hN x := rfl

/-- Canonical `ℝ`-linear equivalence `N.NormedSpace hN ≃ₗ[ℝ] E`. -/
@[expose] def linearEquiv (N : Seminorm ℝ E) (hN : N.IsDefinite) : N.NormedSpace hN ≃ₗ[ℝ] E where
  toFun := ofSeminorm; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := toSeminorm N hN; left_inv _ := rfl; right_inv _ := rfl

lemma linearEquiv_def (N : Seminorm ℝ E) (hN : N.IsDefinite) (x : N.NormedSpace hN) :
    linearEquiv N hN x = x.ofSeminorm := rfl

@[simp, grind =] lemma linearEquiv_apply (x : N.NormedSpace hN) :
    linearEquiv N hN x = x.ofSeminorm := rfl

@[simp, grind =] lemma linearEquiv_symm_apply (x : E) :
    (linearEquiv N hN).symm x = toSeminorm N hN x := rfl

/-- Norm on `N.NormedSpace hN` given by evaluating `N`. -/
noncomputable instance instNorm : Norm (N.NormedSpace hN) := ⟨fun x ↦ N x.ofSeminorm⟩

/-- The norm of `x : N.NormedSpace hN` is `N x.ofSeminorm`. -/
@[simp, grind =] theorem norm_eq_apply (x : N.NormedSpace hN) : ‖x‖ = N x.ofSeminorm := rfl

/-- The norm of `toSeminorm N hN x` is `N x`. -/
theorem norm_toSeminorm (x : E) : ‖toSeminorm N hN x‖ = N x := rfl

/-- `NormedAddCommGroup` structure on `N.NormedSpace hN` induced by the definite seminorm `N`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (N.NormedSpace hN) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun x ↦ apply_nonneg N x.ofSeminorm
      norm_eq_zero_iff := fun x ↦ by
        rw [norm_eq_apply, hN.eq_zero_iff]; exact ⟨NormedSpace.ext, congrArg ofSeminorm⟩
      norm_smul := fun r x ↦ map_smul_eq_mul N r x.ofSeminorm
      norm_triangle := fun x y ↦ map_add_le_add N x.ofSeminorm y.ofSeminorm }

/-- Real `NormedSpace` structure on `N.NormedSpace hN` induced by `N`. -/
noncomputable instance instNormedSpace : _root_.NormedSpace ℝ (N.NormedSpace hN) where
  norm_smul_le r x := (map_smul_eq_mul N r x.ofSeminorm).le

/-- Nontriviality transfers from `E` to `N.NormedSpace hN`. -/
instance instNontrivial [Nontrivial E] : Nontrivial (N.NormedSpace hN) :=
  (linearEquiv N hN).symm.injective.nontrivial

/-- Subsingleton structure transfers from `E` to `N.NormedSpace hN`. -/
instance instSubsingleton [Subsingleton E] : Subsingleton (N.NormedSpace hN) :=
  (linearEquiv N hN).injective.subsingleton

/-- Module finiteness over `ℝ` transfers from `E` to `N.NormedSpace hN`. -/
instance instModuleFinite [Module.Finite ℝ E] : Module.Finite ℝ (N.NormedSpace hN) :=
  Module.Finite.equiv (linearEquiv N hN).symm

/-- `N.NormedSpace hN` is finite-dimensional over `ℝ` if and only if `E` is. -/
theorem finiteDimensional_iff : FiniteDimensional ℝ (N.NormedSpace hN) ↔ FiniteDimensional ℝ E :=
  ⟨fun _ ↦ Module.Finite.equiv (linearEquiv N hN),
   fun _ ↦ Module.Finite.equiv (linearEquiv N hN).symm⟩

end AlgebraicAndNorm

section BoundsAndEquivalence
variable {E : Type*} [SeminormedAddCommGroup E] [_root_.NormedSpace ℝ E]

/-- Continuous `ℝ`-linear equivalence `E ≃L[ℝ] N.NormedSpace hN` constructed from explicit
two-sided norm bounds `c * ‖x‖ ≤ N x ≤ C * ‖x‖` with `0 < c`. -/
@[expose] noncomputable def continuousLinearEquivOfBounds (N : Seminorm ℝ E) (hN : N.IsDefinite)
    {c C : ℝ} (hc : 0 < c) (hbounds : ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) :
    E ≃L[ℝ] N.NormedSpace hN where
  toLinearEquiv := (linearEquiv N hN).symm
  continuous_toFun :=
    ((linearEquiv N hN).symm.toLinearMap.mkContinuous C fun x ↦ (hbounds x).2).continuous
  continuous_invFun :=
    ((linearEquiv N hN).toLinearMap.mkContinuous c⁻¹ fun y ↦ by
      calc ‖(linearEquiv N hN) y‖ = c⁻¹ * (c * ‖y.ofSeminorm‖) := by
            rw [linearEquiv_apply, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        _ ≤ c⁻¹ * ‖y‖ :=
            mul_le_mul_of_nonneg_left (hbounds y.ofSeminorm).1 (inv_nonneg.mpr hc.le)).continuous

lemma continuousLinearEquivOfBounds_def (N : Seminorm ℝ E) (hN : N.IsDefinite)
    {c C : ℝ} (hc : 0 < c) (hbounds : ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) (x : E) :
    continuousLinearEquivOfBounds N hN hc hbounds x = toSeminorm N hN x := rfl

@[simp, grind =] lemma continuousLinearEquivOfBounds_apply (N : Seminorm ℝ E) (hN : N.IsDefinite)
    {c C : ℝ} (hc : 0 < c) (hbounds : ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) (x : E) :
    continuousLinearEquivOfBounds N hN hc hbounds x = toSeminorm N hN x := rfl

@[simp, grind =] lemma continuousLinearEquivOfBounds_symm_apply (N : Seminorm ℝ E)
    (hN : N.IsDefinite) {c C : ℝ} (hc : 0 < c)
    (hbounds : ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) (y : N.NormedSpace hN) :
    (continuousLinearEquivOfBounds N hN hc hbounds).symm y = y.ofSeminorm := rfl

@[simp] lemma toLinearEquiv_continuousLinearEquivOfBounds (N : Seminorm ℝ E) (hN : N.IsDefinite)
    {c C : ℝ} (hc : 0 < c) (hbounds : ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) :
    (continuousLinearEquivOfBounds N hN hc hbounds).toLinearEquiv = (linearEquiv N hN).symm := rfl

/-- Upper operator-norm bound `‖T‖ ≤ C` for `continuousLinearEquivOfBounds`. -/
theorem norm_continuousLinearEquivOfBounds_le (N : Seminorm ℝ E) (hN : N.IsDefinite)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hbounds : ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) :
    ‖(continuousLinearEquivOfBounds N hN hc hbounds : E →L[ℝ] N.NormedSpace hN)‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ (hbounds x).2

/-- Inverse operator-norm bound `‖T⁻¹‖ ≤ c⁻¹` for `continuousLinearEquivOfBounds`. -/
theorem norm_symm_continuousLinearEquivOfBounds_le (N : Seminorm ℝ E) (hN : N.IsDefinite)
    {c C : ℝ} (hc : 0 < c) (hbounds : ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) :
    ‖((continuousLinearEquivOfBounds N hN hc hbounds).symm :
        N.NormedSpace hN →L[ℝ] E)‖ ≤ c⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y ↦ ?_
  calc ‖((continuousLinearEquivOfBounds N hN hc hbounds).symm : N.NormedSpace hN →L[ℝ] E) y‖
      = c⁻¹ * (c * ‖y.ofSeminorm‖) := by
        rw [ContinuousLinearEquiv.coe_coe, continuousLinearEquivOfBounds_symm_apply, ← mul_assoc,
          inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * ‖y‖ :=
        mul_le_mul_of_nonneg_left (hbounds y.ofSeminorm).1 (inv_nonneg.mpr hc.le)

/-- Distortion bound `‖T‖ * ‖T⁻¹‖ ≤ C / c` for `continuousLinearEquivOfBounds`. -/
theorem norm_mul_norm_symm_continuousLinearEquivOfBounds_le (N : Seminorm ℝ E) (hN : N.IsDefinite)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hbounds : ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) :
    ‖(continuousLinearEquivOfBounds N hN hc hbounds : E →L[ℝ] N.NormedSpace hN)‖ *
      ‖((continuousLinearEquivOfBounds N hN hc hbounds).symm :
          N.NormedSpace hN →L[ℝ] E)‖ ≤ C / c :=
  (mul_le_mul (norm_continuousLinearEquivOfBounds_le N hN hc hC hbounds)
    (norm_symm_continuousLinearEquivOfBounds_le N hN hc hbounds) (norm_nonneg _) hC).trans_eq
    (div_eq_mul_inv C c).symm

/-- Banach–Mazur distance bound `banachMazurDist ℝ E (N.NormedSpace hN) ≤ C / c` under two-sided
norm bounds `c * ‖x‖ ≤ N x ≤ C * ‖x‖`. -/
theorem banachMazurDist_le_of_bounds (N : Seminorm ℝ E) (hN : N.IsDefinite)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hbounds : ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) :
    TauCeti.banachMazurDist ℝ E (N.NormedSpace hN) ≤ C / c :=
  (TauCeti.banachMazurDist_le (continuousLinearEquivOfBounds N hN hc hbounds)).trans
    (norm_mul_norm_symm_continuousLinearEquivOfBounds_le N hN hc hC hbounds)

/-- Completeness transfers from `E` to `N.NormedSpace hN` whenever `N` is equivalent to the ambient
norm. -/
theorem completeSpace {N : Seminorm ℝ E} (hN : N.IsDefinite) (h_eq : N.IsEquivalentToNorm)
    [CompleteSpace E] : CompleteSpace (N.NormedSpace hN) := by
  obtain ⟨c, _, hc, _, hbounds⟩ := h_eq
  let T := continuousLinearEquivOfBounds N hN hc hbounds
  let e : E ≃ᵤ N.NormedSpace hN :=
    { toEquiv := T.toEquiv
      uniformContinuous_toFun := T.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := T.symm.toContinuousLinearMap.uniformContinuous }
  exact e.completeSpace_iff.mp inferInstance

/-- Separability transfers from `E` to `N.NormedSpace hN` whenever `N` is equivalent to the ambient
norm. -/
theorem separableSpace {N : Seminorm ℝ E} (hN : N.IsDefinite) (h_eq : N.IsEquivalentToNorm)
    [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (N.NormedSpace hN) := by
  obtain ⟨c, _, hc, _, hbounds⟩ := h_eq
  let T := continuousLinearEquivOfBounds N hN hc hbounds
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense E
  exact ⟨⟨T '' s, hs_cnt.image T, T.surjective.denseRange.dense_image T.continuous hs_dense⟩⟩

end BoundsAndEquivalence

/-- Canonical linear isometric equivalence between a real normed space `E` and
`(normSeminorm ℝ E).NormedSpace (isDefinite_normSeminorm ℝ E)`. -/
@[expose] noncomputable def linearIsometryEquivNormSeminorm (E : Type*) [NormedAddCommGroup E]
    [_root_.NormedSpace ℝ E] :
    E ≃ₗᵢ[ℝ] (normSeminorm ℝ E).NormedSpace (isDefinite_normSeminorm ℝ E) where
  toLinearEquiv := (linearEquiv (normSeminorm ℝ E) (isDefinite_normSeminorm ℝ E)).symm
  norm_map' _ := rfl

@[simp, grind =] lemma linearIsometryEquivNormSeminorm_apply {E : Type*} [NormedAddCommGroup E]
    [_root_.NormedSpace ℝ E] (x : E) :
    linearIsometryEquivNormSeminorm E x =
      toSeminorm (normSeminorm ℝ E) (isDefinite_normSeminorm ℝ E) x := rfl

@[simp, grind =] lemma linearIsometryEquivNormSeminorm_symm_apply {E : Type*}
    [NormedAddCommGroup E] [_root_.NormedSpace ℝ E]
    (y : (normSeminorm ℝ E).NormedSpace (isDefinite_normSeminorm ℝ E)) :
    (linearIsometryEquivNormSeminorm E).symm y = y.ofSeminorm := rfl

end NormedSpace

section LovagliaSeminorm
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Lovaglia's convexity functional** associated to a seminorm `N`:
`Q_N(x, y) = 2 * N x ^ 2 + 2 * N y ^ 2 - N (x + y) ^ 2`. -/
@[expose] noncomputable def lovaglia (N : Seminorm ℝ E) (x y : E) : ℝ :=
  2 * N x ^ 2 + 2 * N y ^ 2 - N (x + y) ^ 2

/-- Definitional unfolding of `Seminorm.lovaglia`. -/
theorem lovaglia_def (N : Seminorm ℝ E) (x y : E) :
    N.lovaglia x y = 2 * N x ^ 2 + 2 * N y ^ 2 - N (x + y) ^ 2 := rfl

@[simp, grind =] theorem lovaglia_zero_left (N : Seminorm ℝ E) (y : E) :
    N.lovaglia 0 y = N y ^ 2 := by rw [lovaglia_def, map_zero, zero_add]; ring

@[simp, grind =] theorem lovaglia_zero_right (N : Seminorm ℝ E) (x : E) :
    N.lovaglia x 0 = N x ^ 2 := by rw [lovaglia_def, map_zero, add_zero]; ring

@[simp, grind =] theorem lovaglia_self (N : Seminorm ℝ E) (x : E) : N.lovaglia x x = 0 := by
  rw [lovaglia_def, ← two_smul ℝ x, map_smul_eq_mul, Real.norm_ofNat]; ring

/-- Symmetry of Lovaglia's functional `Q_N(x, y) = Q_N(y, x)`. -/
theorem lovaglia_comm (N : Seminorm ℝ E) (x y : E) : N.lovaglia x y = N.lovaglia y x := by
  rw [lovaglia_def, lovaglia_def, add_comm x y]; ring

@[simp, grind =] theorem lovaglia_neg_neg (N : Seminorm ℝ E) (x y : E) :
    N.lovaglia (-x) (-y) = N.lovaglia x y := by
  rw [lovaglia_def, lovaglia_def, ← neg_add x y, map_neg_eq_map, map_neg_eq_map, map_neg_eq_map]

@[simp, grind =] theorem lovaglia_smul (N : Seminorm ℝ E) (r : ℝ) (x y : E) :
    N.lovaglia (r • x) (r • y) = r ^ 2 * N.lovaglia x y := by
  rw [lovaglia_def, lovaglia_def, ← smul_add, map_smul_eq_mul, map_smul_eq_mul, map_smul_eq_mul,
    Real.norm_eq_abs]
  calc 2 * (|r| * N x) ^ 2 + 2 * (|r| * N y) ^ 2 - (|r| * N (x + y)) ^ 2
      = |r| ^ 2 * (2 * N x ^ 2 + 2 * N y ^ 2 - N (x + y) ^ 2) := by ring
    _ = r ^ 2 * (2 * N x ^ 2 + 2 * N y ^ 2 - N (x + y) ^ 2) := by rw [sq_abs]

end LovagliaSeminorm

end Seminorm

namespace NormedSpace

section LovagliaNorm
variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Lovaglia's convexity functional** on a seminormed group `E`:
`Q(x, y) = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 - ‖x + y‖ ^ 2`. -/
@[expose] noncomputable def lovaglia (x y : E) : ℝ := 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 - ‖x + y‖ ^ 2

/-- Definitional unfolding of `NormedSpace.lovaglia`. -/
theorem lovaglia_def (x y : E) : lovaglia x y = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 - ‖x + y‖ ^ 2 := rfl

@[simp, grind =] theorem lovaglia_zero_left (y : E) : lovaglia 0 y = ‖y‖ ^ 2 := by
  rw [lovaglia_def, norm_zero, zero_add]; ring

@[simp, grind =] theorem lovaglia_zero_right (x : E) : lovaglia x 0 = ‖x‖ ^ 2 := by
  rw [lovaglia_def, norm_zero, add_zero]; ring

/-- Symmetry of Lovaglia's functional on a seminormed group. -/
theorem lovaglia_comm (x y : E) : lovaglia x y = lovaglia y x := by
  rw [lovaglia_def, lovaglia_def, add_comm x y]; ring

@[simp, grind =] theorem lovaglia_neg_neg (x y : E) : lovaglia (-x) (-y) = lovaglia x y := by
  rw [lovaglia_def, lovaglia_def, ← neg_add x y, norm_neg, norm_neg, norm_neg]

end LovagliaNorm

section LovagliaNormedSpace
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lovaglia's functional on `normSeminorm ℝ E` agrees with `NormedSpace.lovaglia`. -/
@[simp, grind =] theorem _root_.Seminorm.lovaglia_normSeminorm (x y : E) :
    (normSeminorm ℝ E).lovaglia x y = lovaglia x y := rfl

@[simp, grind =] theorem lovaglia_self (x : E) : lovaglia x x = 0 :=
  (normSeminorm ℝ E).lovaglia_self x

@[simp, grind =] theorem lovaglia_smul (r : ℝ) (x y : E) :
    lovaglia (r • x) (r • y) = r ^ 2 * lovaglia x y := (normSeminorm ℝ E).lovaglia_smul r x y

end LovagliaNormedSpace

/-- Lovaglia's functional on `N.NormedSpace hN` coincides with `N.lovaglia` on the underlying
vectors in `E`. -/
@[simp, grind =]
theorem _root_.Seminorm.NormedSpace.lovaglia_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : Seminorm ℝ E} {hN : N.IsDefinite} (x y : N.NormedSpace hN) :
    lovaglia x y = N.lovaglia x.ofSeminorm y.ofSeminorm := rfl

end NormedSpace

/-! ### Section 2: Lovaglia's Convexity Criteria and Permanence of Local Uniform Convexity -/

private lemma tendsto_and_add_of_quad_zero {E α : Type*} [Add E] {g : E → ℝ}
    (hnn : ∀ z, 0 ≤ g z) (hsub : ∀ x y, (g x - g y) ^ 2 ≤ 2 * g x ^ 2 + 2 * g y ^ 2 - g (x + y) ^ 2)
    {l : Filter α} {x : E} {y : α → E}
    (h : Tendsto (fun n ↦ 2 * g x ^ 2 + 2 * g (y n) ^ 2 - g (x + y n) ^ 2) l (𝓝 0)) :
    Tendsto (fun n ↦ g (y n)) l (𝓝 (g x)) ∧ Tendsto (fun n ↦ g (x + y n)) l (𝓝 (2 * g x)) := by
  have hsub_sq : Tendsto (fun n ↦ (g x - g (y n)) ^ 2) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ sq_nonneg _) (fun n ↦ hsub x (y n))
  have habs : Tendsto (fun n ↦ |g (y n) - g x|) l (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsub_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ by rw [Function.comp_apply, Real.sqrt_sq_eq_abs, abs_sub_comm]
  have hy : Tendsto (fun n ↦ g (y n)) l (𝓝 (g x)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  have hadd_sq : Tendsto (fun n ↦ g (x + y n) ^ 2) l (𝓝 ((2 * g x) ^ 2)) := by
    have hlin : Tendsto (fun n ↦ 2 * g x ^ 2 + 2 * g (y n) ^ 2 -
        (2 * g x ^ 2 + 2 * g (y n) ^ 2 - g (x + y n) ^ 2)) l
        (𝓝 (2 * g x ^ 2 + 2 * g x ^ 2 - 0)) :=
      ((tendsto_const_nhds (x := 2 * g x ^ 2)).add ((hy.pow 2).const_mul 2)).sub h
    have htarget : 2 * g x ^ 2 + 2 * g x ^ 2 - 0 = (2 * g x) ^ 2 := by ring
    rw [htarget] at hlin
    exact hlin.congr fun _ ↦ by ring
  have hadd : Tendsto (fun n ↦ g (x + y n)) l (𝓝 (2 * g x)) := by
    have hsqrt := (Real.continuous_sqrt.tendsto ((2 * g x) ^ 2)).comp hadd_sq
    rw [Real.sqrt_sq (mul_nonneg zero_le_two (hnn x))] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (hnn (x + y n))
  exact ⟨hy, hadd⟩

private lemma exists_strictMono_norm_ge_of_not_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} (h : ¬ Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0)) :
    ∃ (ε : ℝ) (φ : ℕ → ℕ), 0 < ε ∧ StrictMono φ ∧ ∀ k, ε ≤ ‖u (φ k)‖ := by
  rw [Metric.tendsto_atTop] at h; push Not at h
  obtain ⟨ε, hε, hex⟩ := h
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0))
    fun _ prev ↦ Classical.choose (hex (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex (φ k + 1))).1
  refine ⟨ε, φ, hε, hφ_mono, fun k ↦ ?_⟩
  cases k with
  | zero =>
    have hd := (Classical.choose_spec (hex 0)).2
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hd
  | succ k =>
    have hd := (Classical.choose_spec (hex (φ k + 1))).2
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hd

namespace Seminorm

section LovagliaInequalities
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For every seminorm `N` and all `x, y : E`, `(N x - N y) ^ 2 ≤ N.lovaglia x y`. -/
theorem sub_sq_le_lovaglia (N : Seminorm ℝ E) (x y : E) : (N x - N y) ^ 2 ≤ N.lovaglia x y := by
  have hsq := pow_le_pow_left₀ (apply_nonneg N (x + y)) (map_add_le_add N x y) 2
  rw [lovaglia_def]; linarith

/-- Lovaglia's convexity functional is nonnegative for every seminorm `N`. -/
theorem lovaglia_nonneg (N : Seminorm ℝ E) (x y : E) : 0 ≤ N.lovaglia x y :=
  (sq_nonneg (N x - N y)).trans (N.sub_sq_le_lovaglia x y)

/-- If `N.lovaglia x (y n) → 0` along a filter `l`, then `N (y n) → N x` and
`N (x + y n) → 2 * N x`. -/
theorem tendsto_apply_and_add_of_tendsto_lovaglia_zero {α : Type*} (N : Seminorm ℝ E)
    {l : Filter α} {x : E} {y : α → E} (h : Tendsto (fun n ↦ N.lovaglia x (y n)) l (𝓝 0)) :
    Tendsto (fun n ↦ N (y n)) l (𝓝 (N x)) ∧ Tendsto (fun n ↦ N (x + y n)) l (𝓝 (2 * N x)) :=
  tendsto_and_add_of_quad_zero (apply_nonneg N) N.sub_sq_le_lovaglia h

end LovagliaInequalities

end Seminorm

namespace NormedSpace

section LovagliaNormCriteria
variable {E : Type*} [SeminormedAddCommGroup E]

/-- On any seminormed group `E`, `(‖x‖ - ‖y‖) ^ 2 ≤ NormedSpace.lovaglia x y`. -/
theorem sub_sq_le_lovaglia (x y : E) : (‖x‖ - ‖y‖) ^ 2 ≤ lovaglia x y := by
  have hsq := pow_le_pow_left₀ (norm_nonneg (x + y)) (norm_add_le x y) 2
  rw [lovaglia_def]; linarith

/-- Nonnegativity of `NormedSpace.lovaglia` on any seminormed group. -/
theorem lovaglia_nonneg (x y : E) : 0 ≤ lovaglia x y :=
  (sq_nonneg (‖x‖ - ‖y‖)).trans (sub_sq_le_lovaglia x y)

/-- If `NormedSpace.lovaglia x (y n) → 0` along `l`, then `‖y n‖ → ‖x‖` and
`‖x + y n‖ → 2 * ‖x‖`. -/
theorem tendsto_norm_and_add_of_tendsto_lovaglia_zero {α : Type*} {l : Filter α}
    {x : E} {y : α → E} (h : Tendsto (fun n ↦ lovaglia x (y n)) l (𝓝 0)) :
    Tendsto (fun n ↦ ‖y n‖) l (𝓝 ‖x‖) ∧ Tendsto (fun n ↦ ‖x + y n‖) l (𝓝 (2 * ‖x‖)) :=
  tendsto_and_add_of_quad_zero norm_nonneg sub_sq_le_lovaglia h

end LovagliaNormCriteria

section ConvexityCharacterizations
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lovaglia's strict convexity criterion**: a real normed space `E` is strictly convex if and
only if `NormedSpace.lovaglia x y = 0` implies `x = y` for all `x, y : E`. -/
theorem strictConvexSpace_iff_lovaglia_eq_zero :
    StrictConvexSpace ℝ E ↔ ∀ x y : E, lovaglia x y = 0 → x = y := by
  constructor
  · intro hsc x y hq
    have hnorm_eq : ‖x‖ = ‖y‖ :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hq ▸ sub_sq_le_lovaglia x y) (sq_nonneg _)))
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [norm_zero, eq_comm, norm_eq_zero] at hnorm_eq; exact hnorm_eq.symm
    · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hadd_sq : ‖x + y‖ ^ 2 = (2 * ‖x‖) ^ 2 := by
        rw [lovaglia_def, ← hnorm_eq] at hq; linarith
      have hadd : ‖x + y‖ = 2 * ‖x‖ := by
        have h := congrArg Real.sqrt hadd_sq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h
      set u : E := ‖x‖⁻¹ • x; set v : E := ‖x‖⁻¹ • y
      have hu : ‖u‖ = 1 := by
        rw [norm_smul_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
      have hv : ‖v‖ = 1 := by
        rw [norm_smul_of_nonneg (inv_nonneg.mpr hr.le), ← hnorm_eq, inv_mul_cancel₀ hr.ne']
      have huv_eq : u = v := by
        by_contra huv
        have hball := (strictConvex_closedBall ℝ (0 : E) 1)
          (mem_closedBall_zero_iff.mpr hu.le) (mem_closedBall_zero_iff.mpr hv.le) huv
          (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by positivity) (by positivity) (by norm_num)
        rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hball
        have hmid : ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ = 1 := by
          dsimp only [u, v]
          rw [← smul_add, ← smul_add, norm_smul_of_nonneg (by positivity),
            norm_smul_of_nonneg (inv_nonneg.mpr hr.le), hadd, ← mul_assoc]
          field_simp [hr.ne']
        exact hball.ne hmid
      calc x = ‖x‖ • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        _ = ‖x‖ • v := by rw [huv_eq]
        _ = y := by dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · intro h
    refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hxy hadd ↦ hxy (h x y ?_)
    rw [lovaglia_def, hx, hy, hadd]; ring

/-- **Lovaglia's local uniform convexity criterion**: a real normed space `E` is locally uniformly
convex if and only if for every `x : E` and every sequence `y : ℕ → E`,
`NormedSpace.lovaglia x (y n) → 0` implies `‖x - y n‖ → 0`. -/
theorem isLocallyUniformlyConvex_iff_tendsto_lovaglia_zero :
    IsLocallyUniformlyConvex E ↔
      ∀ (x : E) (y : ℕ → E),
        Tendsto (fun n ↦ lovaglia x (y n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ ‖x - y n‖) atTop (𝓝 0) := by
  constructor
  · intro hluc x y hq
    obtain ⟨hy_norm, hadd⟩ := tendsto_norm_and_add_of_tendsto_lovaglia_zero hq
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [norm_zero] at hy_norm; simpa only [zero_sub, norm_neg] using hy_norm
    · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set u : E := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
      have hev_pos : ∀ᶠ n in atTop, 0 < ‖y n‖ := hy_norm.eventually (Ioi_mem_nhds hr)
      classical
      let v : ℕ → E := fun n ↦ if 0 < ‖y n‖ then ‖y n‖⁻¹ • y n else u
      have hv_norm (n : ℕ) : ‖v n‖ = 1 := by
        dsimp only [v]; split_ifs with hn
        · rw [norm_smul_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
        · exact hu_norm
      have hv_diff : Tendsto (fun n ↦ ‖‖x‖⁻¹ • y n - v n‖) atTop (𝓝 0) := by
        have hscalar : Tendsto (fun n ↦ |‖x‖⁻¹ * ‖y n‖ - 1|) atTop (𝓝 0) := by
          have hmul : Tendsto (fun n ↦ ‖x‖⁻¹ * ‖y n‖ - 1) atTop (𝓝 (‖x‖⁻¹ * ‖x‖ - 1)) :=
            (hy_norm.const_mul ‖x‖⁻¹).sub tendsto_const_nhds
          rw [inv_mul_cancel₀ hr.ne', sub_self] at hmul
          simpa only [abs_zero] using hmul.abs
        refine hscalar.congr' (hev_pos.mono fun n hn ↦ ?_)
        dsimp only [v]
        rw [ite_eq_left hn, ← sub_smul, norm_smul, Real.norm_eq_abs]
        calc |‖x‖⁻¹ * ‖y n‖ - 1|
            = |‖x‖⁻¹ * ‖y n‖ - ‖y n‖⁻¹ * ‖y n‖| := by rw [inv_mul_cancel₀ hn.ne']
          _ = |(‖x‖⁻¹ - ‖y n‖⁻¹) * ‖y n‖| := by rw [sub_mul]
          _ = |‖x‖⁻¹ - ‖y n‖⁻¹| * ‖y n‖ := by rw [abs_mul, abs_of_nonneg hn.le]
      have hscaled_add : Tendsto (fun n ↦ ‖u + ‖x‖⁻¹ • y n‖) atTop (𝓝 2) := by
        have hmul : Tendsto (fun n ↦ ‖x‖⁻¹ * ‖x + y n‖) atTop (𝓝 (‖x‖⁻¹ * (2 * ‖x‖))) :=
          hadd.const_mul ‖x‖⁻¹
        have htwo : ‖x‖⁻¹ * (2 * ‖x‖) = 2 := by field_simp [hr.ne']
        rw [htwo] at hmul
        exact hmul.congr fun _ ↦ by
          dsimp only [u]; rw [← smul_add, norm_smul_of_nonneg (inv_nonneg.mpr hr.le)]
      have hv_add : Tendsto (fun n ↦ ‖u + v n‖) atTop (𝓝 2) := by
        have hlow : Tendsto (fun n ↦ ‖u + ‖x‖⁻¹ • y n‖ - ‖‖x‖⁻¹ • y n - v n‖) atTop (𝓝 2) := by
          simpa only [sub_zero] using hscaled_add.sub hv_diff
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
          (fun n ↦ ?_) (fun n ↦ ?_)
        · have htri : ‖u + ‖x‖⁻¹ • y n‖ ≤ ‖u + v n‖ + ‖‖x‖⁻¹ • y n - v n‖ := by
            have heq : u + ‖x‖⁻¹ • y n = (u + v n) + (‖x‖⁻¹ • y n - v n) := by abel
            rw [heq]; exact norm_add_le _ _
          linarith
        · calc ‖u + v n‖ ≤ ‖u‖ + ‖v n‖ := norm_add_le u (v n)
            _ = 2 := by rw [hu_norm, hv_norm n]; norm_num
      have hv_tendsto := isLocallyUniformlyConvex_iff_tendsto.mp hluc u hu_norm v hv_norm hv_add
      have hsmul : Tendsto (fun n ↦ ‖y n‖ • v n) atTop (𝓝 (‖x‖ • u)) := hy_norm.smul hv_tendsto
      have hback : ‖x‖ • u = x := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [hback] at hsmul
      have hy_tendsto : Tendsto y atTop (𝓝 x) := hsmul.congr' (hev_pos.mono fun n hn ↦ by
        dsimp only [v]; rw [ite_eq_left hn, smul_smul, mul_inv_cancel₀ hn.ne', one_smul])
      simpa only [norm_sub_rev] using
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hy_tendsto)
  · intro h
    rw [isLocallyUniformlyConvex_iff_tendsto]
    intro x hx u hu hadd
    have hq : Tendsto (fun n ↦ lovaglia x (u n)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n ↦ 2 * (1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 - ‖x + u n‖ ^ 2)
          atTop (𝓝 (2 * 1 ^ 2 + 2 * 1 ^ 2 - 2 ^ 2)) := tendsto_const_nhds.sub (hadd.pow 2)
      have hzero : (2 : ℝ) * 1 ^ 2 + 2 * 1 ^ 2 - 2 ^ 2 = 0 := by norm_num
      rw [hzero] at hsq
      exact hsq.congr fun n ↦ by rw [lovaglia_def, hx, hu n]
    refine tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    simpa only [norm_sub_rev] using h x u hq

end ConvexityCharacterizations

end NormedSpace

namespace Seminorm

private lemma isLocallyUniformlyConvex_congr {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N₁ N₂ : Seminorm ℝ E} {h₁ : N₁.IsDefinite} {h₂ : N₂.IsDefinite} (h : N₁ = N₂) :
    _root_.NormedSpace.IsLocallyUniformlyConvex (N₁.NormedSpace h₁) ↔
      _root_.NormedSpace.IsLocallyUniformlyConvex (N₂.NormedSpace h₂) := by
  subst h; rfl

private lemma lovaglia_le_of_le_of_apply_add_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N M : Seminorm ℝ E} (hle : N ≤ M) {x y : E} (hadd : M (x + y) = N (x + y)) :
    N.lovaglia x y ≤ M.lovaglia x y := by
  rw [lovaglia_def, lovaglia_def, hadd]
  have hx := pow_le_pow_left₀ (apply_nonneg N x) (hle x) 2
  have hy := pow_le_pow_left₀ (apply_nonneg N y) (hle y) 2
  linarith

section SeminormConvexityAndPermanence
variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E]

/-- For a seminorm `N` equivalent to the ambient norm on `E`, `N.NormedSpace hN` is locally
uniformly convex if and only if `N.lovaglia x (y n) → 0` implies `‖x - y n‖ → 0` in `E`. -/
theorem isLocallyUniformlyConvex_normedSpace_iff {N : Seminorm ℝ E} (hN : N.IsDefinite)
    (h_eq : N.IsEquivalentToNorm) :
    _root_.NormedSpace.IsLocallyUniformlyConvex (N.NormedSpace hN) ↔
      ∀ (x : E) (y : ℕ → E),
        Tendsto (fun n ↦ N.lovaglia x (y n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ ‖x - y n‖) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, _, hbounds⟩ := h_eq
  rw [_root_.NormedSpace.isLocallyUniformlyConvex_iff_tendsto_lovaglia_zero]
  constructor
  · intro h x y hq
    have hN0 : Tendsto (fun n ↦ N (x - y n)) atTop (𝓝 0) := by
      simpa only [NormedSpace.norm_eq_apply, NormedSpace.ofSeminorm_sub,
        NormedSpace.ofSeminorm_toSeminorm] using
        h (NormedSpace.toSeminorm N hN x) (fun n ↦ NormedSpace.toSeminorm N hN (y n)) hq
    have hscaled : Tendsto (fun n ↦ c⁻¹ * N (x - y n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hN0.const_mul c⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    calc ‖x - y n‖ = c⁻¹ * (c * ‖x - y n‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * N (x - y n) :=
          mul_le_mul_of_nonneg_left (hbounds (x - y n)).1 (inv_nonneg.mpr hc.le)
  · intro h x y hq
    have h0 := h x.ofSeminorm (fun n ↦ (y n).ofSeminorm) hq
    have hscaled : Tendsto (fun n ↦ C * ‖x.ofSeminorm - (y n).ofSeminorm‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using h0.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    simpa only [NormedSpace.norm_eq_apply, NormedSpace.ofSeminorm_sub] using
      (hbounds (x.ofSeminorm - (y n).ofSeminorm)).2

/-- `(normSeminorm ℝ E).NormedSpace` is locally uniformly convex if and only if `E` is. -/
@[simp] theorem isLocallyUniformlyConvex_normSeminorm_iff :
    _root_.NormedSpace.IsLocallyUniformlyConvex
      ((normSeminorm ℝ E).NormedSpace (isDefinite_normSeminorm ℝ E)) ↔
      _root_.NormedSpace.IsLocallyUniformlyConvex E :=
  (NormedSpace.linearIsometryEquivNormSeminorm E).symm.isLocallyUniformlyConvex_iff

/-- Binary supremum of two norm-equivalent seminorms is norm-equivalent. -/
theorem IsEquivalentToNorm.sup {N₁ N₂ : Seminorm ℝ E}
    (h₁ : N₁.IsEquivalentToNorm) (h₂ : N₂.IsEquivalentToNorm) :
    (N₁ ⊔ N₂).IsEquivalentToNorm := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hb₁⟩ := h₁
  obtain ⟨_, C₂, _, _, hb₂⟩ := h₂
  refine ⟨c₁, max C₁ C₂, hc₁, lt_max_of_lt_left hC₁, fun x ↦ ⟨?_, ?_⟩⟩
  · exact (hb₁ x).1.trans (le_max_left (N₁ x) (N₂ x))
  · rw [sup_apply]
    exact max_le ((hb₁ x).2.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (norm_nonneg x)))
      ((hb₂ x).2.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (norm_nonneg x)))

/-- Nonempty finite supremum of norm-equivalent seminorms is norm-equivalent. -/
theorem IsEquivalentToNorm.sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {N : ι → Seminorm ℝ E} (h_eq : ∀ i ∈ s, (N i).IsEquivalentToNorm) :
    (s.sup' hs N).IsEquivalentToNorm := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.sup'_singleton] using h_eq i (Finset.mem_singleton_self i)
  | cons a t ha ht ih =>
    rw [Finset.sup'_cons ht]
    exact (h_eq a (Finset.mem_cons_self a t)).sup
      (ih fun i hi ↦ h_eq i (Finset.mem_cons_of_mem hi))

/-- **Binary supremum permanence of local uniform convexity**: if `N₁` and `N₂` are equivalent to
the ambient norm on `E` and both `N₁.NormedSpace` and `N₂.NormedSpace` are locally uniformly convex,
then `N₁ ⊔ N₂` is equivalent to the ambient norm and `(N₁ ⊔ N₂).NormedSpace` is locally uniformly
convex. -/
theorem isLocallyUniformlyConvex_sup {N₁ N₂ : Seminorm ℝ E}
    (h₁ : N₁.IsEquivalentToNorm) (h₂ : N₂.IsEquivalentToNorm)
    (hlur₁ : _root_.NormedSpace.IsLocallyUniformlyConvex (N₁.NormedSpace h₁.isDefinite))
    (hlur₂ : _root_.NormedSpace.IsLocallyUniformlyConvex (N₂.NormedSpace h₂.isDefinite)) :
    (N₁ ⊔ N₂).IsEquivalentToNorm ∧
      _root_.NormedSpace.IsLocallyUniformlyConvex
        ((N₁ ⊔ N₂).NormedSpace (h₁.sup h₂).isDefinite) := by
  refine ⟨h₁.sup h₂, (isLocallyUniformlyConvex_normedSpace_iff _ (h₁.sup h₂)).mpr fun x y hq ↦ ?_⟩
  by_contra hnot
  obtain ⟨ε, φ, hε, hφ_mono, hφ_ge⟩ := exists_strictMono_norm_ge_of_not_tendsto_zero hnot
  have hqφ : Tendsto (fun k ↦ (N₁ ⊔ N₂).lovaglia x (y (φ k))) atTop (𝓝 0) :=
    hq.comp hφ_mono.tendsto_atTop
  by_cases hinf : ∀ K : ℕ, ∃ k ≥ K, (N₁ ⊔ N₂) (x + y (φ k)) = N₁ (x + y (φ k))
  · let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hinf 0))
      fun _ prev ↦ Classical.choose (hinf (prev + 1))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hinf (ψ j + 1))).1
    have hψ_eq (j : ℕ) : (N₁ ⊔ N₂) (x + y (φ (ψ j))) = N₁ (x + y (φ (ψ j))) := by
      cases j with
      | zero => exact (Classical.choose_spec (hinf 0)).2
      | succ j => exact (Classical.choose_spec (hinf (ψ j + 1))).2
    have hq₁ : Tendsto (fun j ↦ N₁.lovaglia x (y (φ (ψ j)))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hqφ.comp hψ_mono.tendsto_atTop) (fun _ ↦ N₁.lovaglia_nonneg _ _)
        fun j ↦ lovaglia_le_of_le_of_apply_add_eq le_sup_left (hψ_eq j)
    have hconv := (isLocallyUniformlyConvex_normedSpace_iff h₁.isDefinite h₁).mp hlur₁
      x (fun j ↦ y (φ (ψ j))) hq₁
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hconv ε hε).exists
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hj
    exact hj.not_ge (hφ_ge (ψ j))
  · push Not at hinf
    obtain ⟨K, hK⟩ := hinf
    have heq₂ (j : ℕ) : (N₁ ⊔ N₂) (x + y (φ (j + K))) = N₂ (x + y (φ (j + K))) := by
      have hchoice : (N₁ ⊔ N₂) (x + y (φ (j + K))) = N₁ (x + y (φ (j + K))) ∨
          (N₁ ⊔ N₂) (x + y (φ (j + K))) = N₂ (x + y (φ (j + K))) := by
        rw [sup_apply]; exact max_choice _ _
      exact hchoice.resolve_left (hK (j + K) (Nat.le_add_left K j))
    have hq₂ : Tendsto (fun j ↦ N₂.lovaglia x (y (φ (j + K)))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_add_atTop_iff_nat K).mpr hqφ) (fun _ ↦ N₂.lovaglia_nonneg _ _)
        fun j ↦ lovaglia_le_of_le_of_apply_add_eq le_sup_right (heq₂ j)
    have hconv := (isLocallyUniformlyConvex_normedSpace_iff h₂.isDefinite h₂).mp hlur₂
      x (fun j ↦ y (φ (j + K))) hq₂
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hconv ε hε).exists
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hj
    exact hj.not_ge (hφ_ge (j + K))

/-- **Finite-supremum permanence of local uniform convexity**: for any nonempty `s : Finset ι` and
family `N : ι → Seminorm ℝ E` of norm-equivalent seminorms whose induced normed spaces are locally
uniformly convex, `s.sup' hs N` is norm-equivalent and `(s.sup' hs N).NormedSpace` is locally
uniformly convex. -/
theorem isLocallyUniformlyConvex_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {N : ι → Seminorm ℝ E} (h_eq : ∀ i ∈ s, (N i).IsEquivalentToNorm)
    (hlur : ∀ (i : ι) (hi : i ∈ s),
      _root_.NormedSpace.IsLocallyUniformlyConvex ((N i).NormedSpace (h_eq i hi).isDefinite)) :
    (s.sup' hs N).IsEquivalentToNorm ∧
      _root_.NormedSpace.IsLocallyUniformlyConvex
        ((s.sup' hs N).NormedSpace (IsEquivalentToNorm.sup' hs h_eq).isDefinite) := by
  refine ⟨IsEquivalentToNorm.sup' hs h_eq, ?_⟩
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    exact (isLocallyUniformlyConvex_congr (Finset.sup'_singleton (f := N))).mpr
      (hlur i (Finset.mem_singleton_self i))
  | cons a t ha ht ih =>
    have h_eq_t : ∀ i ∈ t, (N i).IsEquivalentToNorm :=
      fun i hi ↦ h_eq i (Finset.mem_cons_of_mem hi)
    have hlur_sup := (isLocallyUniformlyConvex_sup (h_eq a (Finset.mem_cons_self a t))
      (IsEquivalentToNorm.sup' ht h_eq_t) (hlur a (Finset.mem_cons_self a t))
      (ih h_eq_t fun i hi ↦ hlur i (Finset.mem_cons_of_mem hi))).2
    exact (isLocallyUniformlyConvex_congr (Finset.sup'_cons ht N)).mpr hlur_sup

end SeminormConvexityAndPermanence

section L2Perturbation
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Weighted `ℓ²`-perturbation of seminorms**: for seminorms `N₁, N₂ : Seminorm ℝ E` and weight
`η ≥ 0`, `N₁.l2Perturb N₂ η hη` is the seminorm `x ↦ √(N₁ x ^ 2 + η * N₂ x ^ 2)`. -/
@[expose]
noncomputable def l2Perturb (N₁ N₂ : Seminorm ℝ E) (η : ℝ) (hη : 0 ≤ η) : Seminorm ℝ E where
  toFun x := Real.sqrt (N₁ x ^ 2 + η * N₂ x ^ 2)
  map_zero' := by simp
  add_le' x y := by
    set a₁ := N₁ x; set b₁ := N₁ y; set a₂ := N₂ x; set b₂ := N₂ y
    have ha₁ : 0 ≤ a₁ := apply_nonneg N₁ x; have hb₁ : 0 ≤ b₁ := apply_nonneg N₁ y
    have ha₂ : 0 ≤ a₂ := apply_nonneg N₂ x; have hb₂ : 0 ≤ b₂ := apply_nonneg N₂ y
    have hsum₁ := pow_le_pow_left₀ (apply_nonneg N₁ (x + y)) (map_add_le_add N₁ x y) 2
    have hsum₂ := pow_le_pow_left₀ (apply_nonneg N₂ (x + y)) (map_add_le_add N₂ x y) 2
    have hcs : a₁ * b₁ + η * (a₂ * b₂) ≤
        Real.sqrt (a₁ ^ 2 + η * a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + η * b₂ ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hη (sq_nonneg (a₁ * b₂ - a₂ * b₁))])
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsqA := Real.sq_sqrt (by positivity : 0 ≤ a₁ ^ 2 + η * a₂ ^ 2)
    have hsqB := Real.sq_sqrt (by positivity : 0 ≤ b₁ ^ 2 + η * b₂ ^ 2)
    calc N₁ (x + y) ^ 2 + η * N₂ (x + y) ^ 2
        ≤ (a₁ + b₁) ^ 2 + η * (a₂ + b₂) ^ 2 :=
          add_le_add hsum₁ (mul_le_mul_of_nonneg_left hsum₂ hη)
      _ = (a₁ ^ 2 + η * a₂ ^ 2) + (b₁ ^ 2 + η * b₂ ^ 2) + 2 * (a₁ * b₁ + η * (a₂ * b₂)) := by ring
      _ ≤ Real.sqrt (a₁ ^ 2 + η * a₂ ^ 2) ^ 2 + Real.sqrt (b₁ ^ 2 + η * b₂ ^ 2) ^ 2 +
            2 * (Real.sqrt (a₁ ^ 2 + η * a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + η * b₂ ^ 2)) := by
          rw [hsqA, hsqB]; linarith
      _ = (Real.sqrt (a₁ ^ 2 + η * a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + η * b₂ ^ 2)) ^ 2 := by ring
  neg' x := by simp
  smul' r x := by
    change Real.sqrt (N₁ (r • x) ^ 2 + η * N₂ (r • x) ^ 2) =
      ‖r‖ • Real.sqrt (N₁ x ^ 2 + η * N₂ x ^ 2)
    rw [map_smul_eq_mul, map_smul_eq_mul, smul_eq_mul]
    have hfactor : (‖r‖ * N₁ x) ^ 2 + η * (‖r‖ * N₂ x) ^ 2 =
        ‖r‖ ^ 2 * (N₁ x ^ 2 + η * N₂ x ^ 2) := by ring
    rw [hfactor, Real.sqrt_mul (sq_nonneg ‖r‖), Real.sqrt_sq (norm_nonneg r)]

/-- Definitional unfolding of `Seminorm.l2Perturb`. -/
theorem l2Perturb_def (N₁ N₂ : Seminorm ℝ E) (η : ℝ) (hη : 0 ≤ η) (x : E) :
    N₁.l2Perturb N₂ η hη x = Real.sqrt (N₁ x ^ 2 + η * N₂ x ^ 2) := rfl

@[simp, grind =] theorem l2Perturb_apply (N₁ N₂ : Seminorm ℝ E) (η : ℝ) (hη : 0 ≤ η) (x : E) :
    N₁.l2Perturb N₂ η hη x = Real.sqrt (N₁ x ^ 2 + η * N₂ x ^ 2) := rfl

/-- Squaring `N₁.l2Perturb N₂ η hη x` recovers `N₁ x ^ 2 + η * N₂ x ^ 2`. -/
theorem l2Perturb_sq (N₁ N₂ : Seminorm ℝ E) (η : ℝ) (hη : 0 ≤ η) (x : E) :
    (N₁.l2Perturb N₂ η hη x) ^ 2 = N₁ x ^ 2 + η * N₂ x ^ 2 := Real.sq_sqrt (by positivity)

/-- Pointwise lower bound `N₁ x ≤ (N₁.l2Perturb N₂ η hη) x`. -/
theorem le_l2Perturb (N₁ N₂ : Seminorm ℝ E) (η : ℝ) (hη : 0 ≤ η) (x : E) :
    N₁ x ≤ N₁.l2Perturb N₂ η hη x := by
  rw [l2Perturb_apply]; exact Real.le_sqrt_of_sq_le (by linarith [mul_nonneg hη (sq_nonneg (N₂ x))])

/-- If `N₂ x ≤ N₁ x`, then `(N₁.l2Perturb N₂ η hη) x ≤ √(1 + η) * N₁ x`. -/
theorem l2Perturb_le_sqrt_mul_of_le {N₁ N₂ : Seminorm ℝ E} {η : ℝ} (hη : 0 ≤ η) {x : E}
    (hle : N₂ x ≤ N₁ x) : N₁.l2Perturb N₂ η hη x ≤ Real.sqrt (1 + η) * N₁ x := by
  rw [l2Perturb_apply]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg N₁ x), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsq := pow_le_pow_left₀ (apply_nonneg N₂ x) hle 2; nlinarith

/-- If `N₂ x ≤ N₁ x`, then `(N₁.l2Perturb N₂ η hη) x ≤ (1 + η) * N₁ x`. -/
theorem l2Perturb_le_one_add_mul_of_le {N₁ N₂ : Seminorm ℝ E} {η : ℝ} (hη : 0 ≤ η) {x : E}
    (hle : N₂ x ≤ N₁ x) : N₁.l2Perturb N₂ η hη x ≤ (1 + η) * N₁ x :=
  (l2Perturb_le_sqrt_mul_of_le hη hle).trans <|
    mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg η]⟩)
      (apply_nonneg N₁ x)

/-- **Quadratic additivity of Lovaglia's functional under `l2Perturb`**:
`(N₁.l2Perturb N₂ η hη).lovaglia x y = N₁.lovaglia x y + η * N₂.lovaglia x y`. -/
@[simp, grind =] theorem lovaglia_l2Perturb (N₁ N₂ : Seminorm ℝ E) (η : ℝ) (hη : 0 ≤ η) (x y : E) :
    (N₁.l2Perturb N₂ η hη).lovaglia x y = N₁.lovaglia x y + η * N₂.lovaglia x y := by
  rw [lovaglia_def, lovaglia_def, lovaglia_def, l2Perturb_sq, l2Perturb_sq, l2Perturb_sq]; ring

/-- Definiteness of `N₁` transfers to `N₁.l2Perturb N₂ η hη` for every `η ≥ 0`. -/
theorem IsDefinite.l2Perturb_left {N₁ : Seminorm ℝ E} (hN₁ : N₁.IsDefinite) (N₂ : Seminorm ℝ E)
    {η : ℝ} (hη : 0 ≤ η) : (N₁.l2Perturb N₂ η hη).IsDefinite := fun x hx ↦
  hN₁ x (le_antisymm ((le_l2Perturb N₁ N₂ η hη x).trans_eq hx) (apply_nonneg N₁ x))

end L2Perturbation

section L2PerturbationNormed
variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E]

/-- If `N₁` is equivalent to the ambient norm and `N₂` is bounded by a constant multiple of the
ambient norm, then `N₁.l2Perturb N₂ η hη` is equivalent to the ambient norm. -/
theorem IsEquivalentToNorm.l2Perturb_of_le_mul_norm {N₁ N₂ : Seminorm ℝ E}
    (hN₁ : N₁.IsEquivalentToNorm) (hN₂ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, N₂ x ≤ C * ‖x‖)
    {η : ℝ} (hη : 0 ≤ η) : (N₁.l2Perturb N₂ η hη).IsEquivalentToNorm := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hb₁⟩ := hN₁; obtain ⟨C₂, hC₂, hb₂⟩ := hN₂
  refine ⟨c₁, Real.sqrt (C₁ ^ 2 + η * C₂ ^ 2), hc₁, Real.sqrt_pos.mpr (by positivity),
    fun x ↦ ⟨(hb₁ x).1.trans (le_l2Perturb N₁ N₂ η hη x), ?_⟩⟩
  rw [l2Perturb_apply]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq₁ := pow_le_pow_left₀ (apply_nonneg N₁ x) (hb₁ x).2 2
  have hsq₂ := pow_le_pow_left₀ (apply_nonneg N₂ x) (hb₂ x) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith

/-- If `N₁` and `N₂` are both equivalent to the ambient norm, then `N₁.l2Perturb N₂ η hη` is
equivalent to the ambient norm. -/
theorem IsEquivalentToNorm.l2Perturb {N₁ N₂ : Seminorm ℝ E}
    (hN₁ : N₁.IsEquivalentToNorm) (hN₂ : N₂.IsEquivalentToNorm) {η : ℝ} (hη : 0 ≤ η) :
    (N₁.l2Perturb N₂ η hη).IsEquivalentToNorm := by
  obtain ⟨_, C₂, _, hC₂, hb₂⟩ := hN₂
  exact hN₁.l2Perturb_of_le_mul_norm ⟨C₂, hC₂.le, fun x ↦ (hb₂ x).2⟩ hη

/-- **Left `ℓ²`-perturbation permanence of local uniform convexity**: if `N₁` is equivalent to the
ambient norm with `N₁.NormedSpace` locally uniformly convex, `N₂` is bounded by a multiple of the
ambient norm, and `0 < η`, then `N₁.l2Perturb N₂ η hη.le` is equivalent to the ambient norm and its
induced normed space is locally uniformly convex. -/
theorem isLocallyUniformlyConvex_l2Perturb_left {N₁ N₂ : Seminorm ℝ E}
    (hN₁ : N₁.IsEquivalentToNorm) (hN₂ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, N₂ x ≤ C * ‖x‖)
    {η : ℝ} (hη : 0 < η)
    (hlur₁ : _root_.NormedSpace.IsLocallyUniformlyConvex (N₁.NormedSpace hN₁.isDefinite)) :
    (N₁.l2Perturb N₂ η hη.le).IsEquivalentToNorm ∧
      _root_.NormedSpace.IsLocallyUniformlyConvex
        ((N₁.l2Perturb N₂ η hη.le).NormedSpace (hN₁.isDefinite.l2Perturb_left N₂ hη.le)) := by
  have heq := hN₁.l2Perturb_of_le_mul_norm hN₂ hη.le
  refine ⟨heq, (isLocallyUniformlyConvex_normedSpace_iff _ heq).mpr fun x y hq ↦ ?_⟩
  have hq₁ : Tendsto (fun n ↦ N₁.lovaglia x (y n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq
      (fun n ↦ N₁.lovaglia_nonneg x (y n)) fun n ↦ by
        rw [lovaglia_l2Perturb]; linarith [mul_nonneg hη.le (N₂.lovaglia_nonneg x (y n))]
  exact (isLocallyUniformlyConvex_normedSpace_iff hN₁.isDefinite hN₁).mp hlur₁ x y hq₁

/-- **Right `ℓ²`-perturbation permanence of local uniform convexity**: if `N₁` and `N₂` are
equivalent to the ambient norm, `N₂.NormedSpace` is locally uniformly convex, and `0 < η`, then
`N₁.l2Perturb N₂ η hη.le` is equivalent to the ambient norm and its induced normed space is locally
uniformly convex. -/
theorem isLocallyUniformlyConvex_l2Perturb_right {N₁ N₂ : Seminorm ℝ E}
    (hN₁ : N₁.IsEquivalentToNorm) (hN₂ : N₂.IsEquivalentToNorm) {η : ℝ} (hη : 0 < η)
    (hlur₂ : _root_.NormedSpace.IsLocallyUniformlyConvex (N₂.NormedSpace hN₂.isDefinite)) :
    (N₁.l2Perturb N₂ η hη.le).IsEquivalentToNorm ∧
      _root_.NormedSpace.IsLocallyUniformlyConvex
        ((N₁.l2Perturb N₂ η hη.le).NormedSpace (hN₁.isDefinite.l2Perturb_left N₂ hη.le)) := by
  have heq := hN₁.l2Perturb hN₂ hη.le
  refine ⟨heq, (isLocallyUniformlyConvex_normedSpace_iff _ heq).mpr fun x y hq ↦ ?_⟩
  have hscaled : Tendsto (fun n ↦ η⁻¹ * (N₁.l2Perturb N₂ η hη.le).lovaglia x (y n)) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hq.const_mul η⁻¹
  have hq₂ : Tendsto (fun n ↦ N₂.lovaglia x (y n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled
      (fun n ↦ N₂.lovaglia_nonneg x (y n)) fun n ↦ by
        rw [lovaglia_l2Perturb]
        calc N₂.lovaglia x (y n) = η⁻¹ * (η * N₂.lovaglia x (y n)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]
          _ ≤ η⁻¹ * (N₁.lovaglia x (y n) + η * N₂.lovaglia x (y n)) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (N₁.lovaglia_nonneg x (y n)))
                (inv_nonneg.mpr hη.le)
  exact (isLocallyUniformlyConvex_normedSpace_iff hN₂.isDefinite hN₂).mp hlur₂ x y hq₂

/-- **`ℓ²`-perturbation by a locally uniformly convex ambient norm**: when `E` is locally uniformly
convex, `N₁` satisfies `‖x‖ ≤ N₁ x ≤ C * ‖x‖` (`0 < C`), and `0 < η`, the perturbation
`N₁.l2Perturb (normSeminorm ℝ E) η hη.le` satisfies `N₁ x ≤ N x ≤ (1 + η) * N₁ x`, is equivalent
to `‖·‖`, and makes `N.NormedSpace` locally uniformly convex. -/
theorem isLocallyUniformlyConvex_l2Perturb_normSeminorm
    [_root_.NormedSpace.IsLocallyUniformlyConvex E] {N₁ : Seminorm ℝ E} {C : ℝ} (hC : 0 < C)
    (hN₁ : ∀ x : E, ‖x‖ ≤ N₁ x ∧ N₁ x ≤ C * ‖x‖) {η : ℝ} (hη : 0 < η) :
    (∀ x : E, N₁ x ≤ N₁.l2Perturb (normSeminorm ℝ E) η hη.le x ∧
      N₁.l2Perturb (normSeminorm ℝ E) η hη.le x ≤ (1 + η) * N₁ x) ∧
    (N₁.l2Perturb (normSeminorm ℝ E) η hη.le).IsEquivalentToNorm ∧
    _root_.NormedSpace.IsLocallyUniformlyConvex
      ((N₁.l2Perturb (normSeminorm ℝ E) η hη.le).NormedSpace
        ((IsDefinite.of_norm_le fun x ↦ (hN₁ x).1).l2Perturb_left
          (normSeminorm ℝ E) hη.le)) := by
  have hN₁_eq : N₁.IsEquivalentToNorm :=
    ⟨1, C, one_pos, hC, fun x ↦ ⟨by simpa only [one_mul] using (hN₁ x).1, (hN₁ x).2⟩⟩
  have hright := isLocallyUniformlyConvex_l2Perturb_right hN₁_eq
    (isEquivalentToNorm_normSeminorm E) hη
    (isLocallyUniformlyConvex_normSeminorm_iff.mpr inferInstance)
  exact ⟨fun x ↦ ⟨le_l2Perturb N₁ (normSeminorm ℝ E) η hη.le x,
    l2Perturb_le_one_add_mul_of_le hη.le (hN₁ x).1⟩, hright.1, hright.2⟩

end L2PerturbationNormed

end Seminorm

/-! ### Section 3: Kadets' Separable Locally Uniformly Convex Renorming Theorem -/

namespace NormedSpace

section KadetsConstruction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def dualSupportAt (u : ℕ → E) (k : ℕ) : StrongDual ℝ E :=
  Classical.choose (exists_dual_vector'' ℝ (u k))

private lemma abs_dualSupportAt_le (u : ℕ → E) (k : ℕ) (x : E) : |dualSupportAt u k x| ≤ ‖x‖ := by
  have hnorm : ‖dualSupportAt u k‖ ≤ 1 := (Classical.choose_spec (exists_dual_vector'' ℝ (u k))).1
  calc |dualSupportAt u k x| = ‖dualSupportAt u k x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖dualSupportAt u k‖ * ‖x‖ := (dualSupportAt u k).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)
    _ = ‖x‖ := one_mul ‖x‖

private lemma eq_of_forall_dualSupportAt_eq {u : ℕ → E} (hu : DenseRange u) {x y : E}
    (h : ∀ k : ℕ, dualSupportAt u k x = dualSupportAt u k y) : x = y := by
  by_contra hne
  set w : E := x - y
  have hw_pos : 0 < ‖w‖ := norm_sub_pos_iff.mpr hne
  obtain ⟨_, ⟨k, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hu w) (‖w‖ / 3) (by positivity)
  rw [dist_eq_norm] at hdist
  have huk_gt : 2 / 3 * ‖w‖ < ‖u k‖ := by
    have htri : ‖w‖ ≤ ‖u k‖ + ‖w - u k‖ := by
      simpa only [add_sub_cancel] using norm_add_le (u k) (w - u k)
    linarith
  have hfk_w : dualSupportAt u k w = 0 := by dsimp only [w]; rw [map_sub, h k, sub_self]
  have hfk_uk : dualSupportAt u k (u k) < ‖w‖ / 3 := by
    have hsplit : u k = w + (u k - w) := by abel
    calc dualSupportAt u k (u k)
        = dualSupportAt u k w + dualSupportAt u k (u k - w) := by rw [← map_add, ← hsplit]
      _ ≤ |dualSupportAt u k (u k - w)| := by rw [hfk_w, zero_add]; exact le_abs_self _
      _ ≤ ‖u k - w‖ := abs_dualSupportAt_le u k (u k - w)
      _ = ‖w - u k‖ := norm_sub_rev (u k) w
      _ < ‖w‖ / 3 := hdist
  have hself : dualSupportAt u k (u k) = ‖u k‖ :=
    (Classical.choose_spec (exists_dual_vector'' ℝ (u k))).2
  linarith

private def prefixSpan (u : ℕ → E) (m : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (u '' (Finset.range m : Set ℕ))

private instance finiteDimensional_prefixSpan (u : ℕ → E) (m : ℕ) :
    FiniteDimensional ℝ (prefixSpan u m) :=
  FiniteDimensional.span_of_finite ℝ ((Finset.range m).finite_toSet.image u)

private noncomputable def quotDistSeminorm (u : ℕ → E) (m : ℕ) : Seminorm ℝ E :=
  (normSeminorm ℝ (E ⧸ prefixSpan u m)).comp (prefixSpan u m).mkQ

private lemma tendsto_quotDistSeminorm_zero {u : ℕ → E} (hu : DenseRange u) (x : E) :
    Tendsto (fun m ↦ quotDistSeminorm u m x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨k, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hu x) ε hε
  rw [dist_eq_norm] at hdist
  refine ⟨k + 1, fun m hm ↦ ?_⟩
  have hmem : u k ∈ prefixSpan u m :=
    Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_succ_le hm)), rfl⟩
  have hv0 : (prefixSpan u m).mkQ (u k) = 0 :=
    (Submodule.Quotient.mk_eq_zero (prefixSpan u m)).mpr hmem
  have hle : quotDistSeminorm u m x ≤ ‖x - u k‖ := by
    calc quotDistSeminorm u m x
        = ‖(prefixSpan u m).mkQ x - (prefixSpan u m).mkQ (u k)‖ := by rw [hv0, sub_zero]; rfl
      _ = ‖(prefixSpan u m).mkQ (x - u k)‖ := by rw [← map_sub]
      _ ≤ ‖x - u k‖ := Submodule.Quotient.norm_mk_le (prefixSpan u m) (x - u k)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (apply_nonneg (quotDistSeminorm u m) x)]
  exact hle.trans_lt hdist

private lemma exists_mem_prefixSpan_norm_sub_lt (u : ℕ → E) (m : ℕ) (x : E) {δ : ℝ}
    (hδ : quotDistSeminorm u m x < δ) : ∃ v : prefixSpan u m, ‖x - (v : E)‖ < δ := by
  obtain ⟨a, ha_eq, ha_norm⟩ :=
    Submodule.Quotient.norm_mk_lt ((prefixSpan u m).mkQ x) (sub_pos.mpr hδ)
  have hmem : x - a ∈ prefixSpan u m := by
    rw [← Submodule.ker_mkQ (prefixSpan u m), LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr ha_eq.symm
  refine ⟨⟨x - a, hmem⟩, ?_⟩
  change ‖a‖ < ‖(prefixSpan u m).mkQ x‖ + (δ - ‖(prefixSpan u m).mkQ x‖) at ha_norm
  rw [Subtype.coe_mk, sub_sub_cancel]; linarith

private noncomputable def kadetsTermSeminorm (u : ℕ → E) (m : ℕ) : Seminorm ℝ E :=
  (quotDistSeminorm u m).l2Perturb
    ((normSeminorm ℝ ℝ).comp (dualSupportAt u m).toLinearMap) 1 zero_le_one

private lemma kadetsTermSeminorm_sq_le (u : ℕ → E) (m : ℕ) (x : E) :
    (kadetsTermSeminorm u m x) ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
  rw [kadetsTermSeminorm, Seminorm.l2Perturb_sq, one_mul]
  have hdual : (((normSeminorm ℝ ℝ).comp (dualSupportAt u m).toLinearMap) x) ^ 2 =
      |dualSupportAt u m x| ^ 2 := rfl
  rw [hdual]
  have hquot : quotDistSeminorm u m x ≤ ‖x‖ :=
    Submodule.Quotient.norm_mk_le (prefixSpan u m) x
  have hd := pow_le_pow_left₀ (apply_nonneg (quotDistSeminorm u m) x) hquot 2
  have hf := pow_le_pow_left₀ (abs_nonneg _) (abs_dualSupportAt_le u m x) 2
  linarith

private lemma lovaglia_kadetsTermSeminorm (u : ℕ → E) (m : ℕ) (x y : E) :
    (kadetsTermSeminorm u m).lovaglia x y =
      (quotDistSeminorm u m).lovaglia x y + (dualSupportAt u m x - dualSupportAt u m y) ^ 2 := by
  rw [kadetsTermSeminorm, Seminorm.lovaglia_l2Perturb, one_mul,
    Seminorm.lovaglia_def ((normSeminorm ℝ ℝ).comp (dualSupportAt u m).toLinearMap)]
  have hsq (z : E) : (((normSeminorm ℝ ℝ).comp (dualSupportAt u m).toLinearMap) z) ^ 2 =
      (dualSupportAt u m z) ^ 2 := by
    change ‖dualSupportAt u m z‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs]
  rw [hsq x, hsq y, hsq (x + y), map_add]; ring

private noncomputable def kadetsPartialSeminorm (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c) :
    ℕ → Seminorm ℝ E
  | 0 => normSeminorm ℝ E
  | M + 1 =>
    (kadetsPartialSeminorm u c hc M).l2Perturb (kadetsTermSeminorm u M)
      (c * (1 / 2 : ℝ) ^ (M + 1)) (by positivity)

private lemma kadetsPartialSeminorm_sq (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c) (M : ℕ) (x : E) :
    (kadetsPartialSeminorm u c hc M x) ^ 2 =
      ‖x‖ ^ 2 +
        ∑ m ∈ Finset.range M, c * (1 / 2 : ℝ) ^ (m + 1) * (kadetsTermSeminorm u m x) ^ 2 := by
  induction M with
  | zero => simp [kadetsPartialSeminorm]
  | succ M ih =>
    rw [kadetsPartialSeminorm, Seminorm.l2Perturb_sq, ih, Finset.sum_range_succ, add_assoc]

private lemma kadetsSeries_term_le (u : ℕ → E) {c : ℝ} (hc : 0 ≤ c) (x : E) (m : ℕ) :
    c * (1 / 2 : ℝ) ^ (m + 1) * (kadetsTermSeminorm u m x) ^ 2 ≤
      (c * ‖x‖ ^ 2) * (1 / 2 : ℝ) ^ m := by
  calc c * (1 / 2 : ℝ) ^ (m + 1) * (kadetsTermSeminorm u m x) ^ 2
      ≤ c * (1 / 2 : ℝ) ^ (m + 1) * (2 * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (kadetsTermSeminorm_sq_le u m x) (by positivity)
    _ = (c * ‖x‖ ^ 2) * (1 / 2 : ℝ) ^ m := by rw [pow_succ]; ring

private lemma summable_kadetsSeries (u : ℕ → E) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    Summable (fun m : ℕ ↦ c * (1 / 2 : ℝ) ^ (m + 1) * (kadetsTermSeminorm u m x) ^ 2) :=
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left
    (c * ‖x‖ ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) (kadetsSeries_term_le u hc x)

private lemma tsum_kadetsSeries_le (u : ℕ → E) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    (∑' m : ℕ, c * (1 / 2 : ℝ) ^ (m + 1) * (kadetsTermSeminorm u m x) ^ 2) ≤ 2 * c * ‖x‖ ^ 2 := by
  have hgeom :=
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (c * ‖x‖ ^ 2)
  calc (∑' m : ℕ, c * (1 / 2 : ℝ) ^ (m + 1) * (kadetsTermSeminorm u m x) ^ 2)
      ≤ ∑' m : ℕ, (c * ‖x‖ ^ 2) * (1 / 2 : ℝ) ^ m :=
        (summable_kadetsSeries u hc x).tsum_le_tsum (kadetsSeries_term_le u hc x) hgeom
    _ = (c * ‖x‖ ^ 2) * (1 - (1 / 2 : ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 2 * c * ‖x‖ ^ 2 := by ring

private lemma tendsto_kadetsPartialSeminorm_sq (u : ℕ → E) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    Tendsto (fun M ↦ (kadetsPartialSeminorm u c hc M x) ^ 2) atTop
      (𝓝 (‖x‖ ^ 2 + ∑' m : ℕ, c * (1 / 2 : ℝ) ^ (m + 1) * (kadetsTermSeminorm u m x) ^ 2)) :=
  ((tendsto_const_nhds (x := ‖x‖ ^ 2)).add
    (summable_kadetsSeries u hc x).hasSum.tendsto_sum_nat).congr
    fun M ↦ (kadetsPartialSeminorm_sq u c hc M x).symm

private noncomputable def kadetsSeminorm (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c) : Seminorm ℝ E := by
  let f : E → ℝ := fun x ↦
    Real.sqrt (‖x‖ ^ 2 + ∑' m : ℕ, c * (1 / 2 : ℝ) ^ (m + 1) * (kadetsTermSeminorm u m x) ^ 2)
  have hlim (x : E) : Tendsto (fun M ↦ kadetsPartialSeminorm u c hc M x) atTop (𝓝 (f x)) :=
    ((Real.continuous_sqrt.tendsto _).comp (tendsto_kadetsPartialSeminorm_sq u hc x)).congr
      fun M ↦ Real.sqrt_sq (apply_nonneg (kadetsPartialSeminorm u c hc M) x)
  exact
    { toFun := f
      map_zero' := by dsimp only [f]; simp [kadetsTermSeminorm]
      add_le' := fun x y ↦
        le_of_tendsto_of_tendsto (hlim (x + y)) ((hlim x).add (hlim y))
          (Eventually.of_forall fun M ↦ map_add_le_add (kadetsPartialSeminorm u c hc M) x y)
      neg' := fun x ↦ tendsto_nhds_unique (hlim (-x)) <|
        (hlim x).congr fun M ↦ (map_neg_eq_map (kadetsPartialSeminorm u c hc M) x).symm
      smul' := fun r x ↦ tendsto_nhds_unique (hlim (r • x)) <|
        ((hlim x).const_mul ‖r‖).congr fun M ↦
          (map_smul_eq_mul (kadetsPartialSeminorm u c hc M) r x).symm }

private lemma norm_le_kadetsSeminorm (u : ℕ → E) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    ‖x‖ ≤ kadetsSeminorm u c hc x := by
  have hnn : 0 ≤ ∑' m : ℕ, c * (1 / 2 : ℝ) ^ (m + 1) * (kadetsTermSeminorm u m x) ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  change ‖x‖ ≤ Real.sqrt _; exact Real.le_sqrt_of_sq_le (by linarith)

private lemma kadetsSeminorm_le_sqrt_mul (u : ℕ → E) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    kadetsSeminorm u c hc x ≤ Real.sqrt (1 + 2 * c) * ‖x‖ := by
  change Real.sqrt _ ≤ Real.sqrt (1 + 2 * c) * ‖x‖
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith [tsum_kadetsSeries_le u hc x]

private lemma lovaglia_kadetsPartialSeminorm_le (u : ℕ → E) {c : ℝ} (hc : 0 ≤ c)
    (M : ℕ) (x y : E) :
    (kadetsPartialSeminorm u c hc M).lovaglia x y ≤ (kadetsSeminorm u c hc).lovaglia x y := by
  have hmono : Monotone (fun K ↦ (kadetsPartialSeminorm u c hc K).lovaglia x y) :=
    monotone_nat_of_le_succ fun K ↦ by
      rw [kadetsPartialSeminorm, Seminorm.lovaglia_l2Perturb]
      linarith [mul_nonneg (by positivity : 0 ≤ c * (1 / 2 : ℝ) ^ (K + 1))
        ((kadetsTermSeminorm u K).lovaglia_nonneg x y)]
  have hsq (z : E) : (kadetsSeminorm u c hc z) ^ 2 =
      ‖z‖ ^ 2 + ∑' m : ℕ, c * (1 / 2 : ℝ) ^ (m + 1) * (kadetsTermSeminorm u m z) ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg ‖z‖) (tsum_nonneg fun _ ↦ by positivity))
  have htend : Tendsto (fun K ↦ (kadetsPartialSeminorm u c hc K).lovaglia x y) atTop
      (𝓝 ((kadetsSeminorm u c hc).lovaglia x y)) := by
    have hlim := (((tendsto_kadetsPartialSeminorm_sq u hc x).const_mul 2).add
      ((tendsto_kadetsPartialSeminorm_sq u hc y).const_mul 2)).sub
      (tendsto_kadetsPartialSeminorm_sq u hc (x + y))
    rw [← hsq x, ← hsq y, ← hsq (x + y), ← Seminorm.lovaglia_def] at hlim
    exact hlim.congr fun _ ↦ (Seminorm.lovaglia_def _ x y).symm
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨M, fun K hK ↦ hmono hK⟩)

private lemma totallyBounded_range_of_tendsto_quotDist {u : ℕ → E} (hu : DenseRange u)
    {x : E} {y : ℕ → E} (hy_norm : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 ‖x‖))
    (hd : ∀ m : ℕ, Tendsto (fun n ↦ quotDistSeminorm u m (y n)) atTop
      (𝓝 (quotDistSeminorm u m x))) : TotallyBounded (Set.range y) := by
  rw [Metric.totallyBounded_iff]
  intro δ hδ
  obtain ⟨N_bdd, hN_bdd⟩ := eventually_atTop.mp
    (hy_norm.eventually (Iio_mem_nhds (lt_add_one ‖x‖)))
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp (tendsto_quotDistSeminorm_zero hu x)
    (δ / 3) (by positivity)).exists
  rw [Real.dist_0_eq_abs, abs_of_nonneg (apply_nonneg (quotDistSeminorm u m) x)] at hm
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp ((hd m).eventually (Iio_mem_nhds hm))
  set n₀ := max n₁ N_bdd
  have : ProperSpace (prefixSpan u m) := FiniteDimensional.proper ℝ (prefixSpan u m)
  set K : Set E := Subtype.val '' Metric.closedBall (0 : prefixSpan u m) (‖x‖ + 1 + δ / 3)
  have hK_tb : TotallyBounded K :=
    ((isCompact_closedBall (0 : prefixSpan u m) _).image continuous_subtypeVal).totallyBounded
  obtain ⟨t₁, ht₁_fin, ht₁_cov⟩ := Metric.totallyBounded_iff.mp hK_tb (δ / 3) (by positivity)
  refine ⟨t₁ ∪ y '' (Finset.range n₀ : Set ℕ),
    ht₁_fin.union ((Finset.range n₀).finite_toSet.image y), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n n₀ with hn | hn
  · exact Set.mem_iUnion₂.mpr ⟨y n, Set.mem_union_right t₁
      ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), rfl⟩, by simp [hδ]⟩
  · have hn_d : quotDistSeminorm u m (y n) < δ / 3 := hn₁ n ((le_max_left n₁ N_bdd).trans hn)
    have hn_b : ‖y n‖ < ‖x‖ + 1 := hN_bdd n ((le_max_right n₁ N_bdd).trans hn)
    obtain ⟨v, hv_dist⟩ := exists_mem_prefixSpan_norm_sub_lt u m (y n) hn_d
    have hv_mem : (v : E) ∈ K := by
      refine ⟨v, mem_closedBall_zero_iff.mpr ?_, rfl⟩
      change ‖(v : E)‖ ≤ ‖x‖ + 1 + δ / 3
      have htri : ‖(v : E)‖ ≤ ‖y n‖ + ‖y n - (v : E)‖ := by
        calc ‖(v : E)‖ = ‖y n - (y n - (v : E))‖ := by rw [sub_sub_cancel]
          _ ≤ ‖y n‖ + ‖y n - (v : E)‖ := norm_sub_le (y n) (y n - (v : E))
      linarith
    obtain ⟨z, hz_mem, hz_dist⟩ := Set.mem_iUnion₂.mp (ht₁_cov hv_mem)
    refine Set.mem_iUnion₂.mpr ⟨z, Set.mem_union_left _ hz_mem, ?_⟩
    rw [mem_ball] at hz_dist ⊢
    calc dist (y n) z ≤ dist (y n) (v : E) + dist (v : E) z := dist_triangle (y n) (v : E) z
      _ < δ / 3 + δ / 3 := by rw [dist_eq_norm]; linarith
      _ < δ := by linarith

end KadetsConstruction

/-- **Kadets' Separable Locally Uniformly Convex Renorming Theorem (1959)**: every separable real
Banach space `E` admits, for every `ε > 0`, a definite seminorm `N : Seminorm ℝ E` satisfying
`‖x‖ ≤ N x ≤ (1 + ε) * ‖x‖` for all `x : E` such that `N.NormedSpace` is a locally uniformly
convex separable real Banach space. -/
theorem exists_seminorm_isLocallyUniformlyConvex_le_one_add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Seminorm ℝ E) (hN : N.IsDefinite),
      (∀ x : E, ‖x‖ ≤ N x ∧ N x ≤ (1 + ε) * ‖x‖) ∧
      CompleteSpace (N.NormedSpace hN) ∧
      TopologicalSpace.SeparableSpace (N.NormedSpace hN) ∧
      IsLocallyUniformlyConvex (N.NormedSpace hN) := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  set c : ℝ := ε / 2
  have hc_pos : 0 < c := half_pos hε
  let N : Seminorm ℝ E := kadetsSeminorm u c hc_pos.le
  have hbounds (x : E) : ‖x‖ ≤ N x ∧ N x ≤ (1 + ε) * ‖x‖ := by
    refine ⟨norm_le_kadetsSeminorm u hc_pos.le x, ?_⟩
    refine (kadetsSeminorm_le_sqrt_mul u hc_pos.le x).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by dsimp only [c]; nlinarith [sq_nonneg ε]⟩
  have h_eq : N.IsEquivalentToNorm :=
    ⟨1, 1 + ε, one_pos, by linarith, fun x ↦ ⟨by simpa only [one_mul] using (hbounds x).1,
      (hbounds x).2⟩⟩
  have hN : N.IsDefinite := h_eq.isDefinite
  refine ⟨N, hN, hbounds, Seminorm.NormedSpace.completeSpace hN h_eq,
    Seminorm.NormedSpace.separableSpace hN h_eq, ?_⟩
  rw [Seminorm.isLocallyUniformlyConvex_normedSpace_iff hN h_eq]
  intro x y hq
  have hq_norm : Tendsto (fun n ↦ lovaglia x (y n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq
      (fun n ↦ lovaglia_nonneg x (y n)) fun n ↦ by
        simpa only [kadetsPartialSeminorm, Seminorm.lovaglia_normSeminorm] using
          lovaglia_kadetsPartialSeminorm_le u hc_pos.le 0 x (y n)
  have hy_norm := (tendsto_norm_and_add_of_tendsto_lovaglia_zero hq_norm).1
  have hterm (m : ℕ) :
      Tendsto (fun n ↦ (kadetsTermSeminorm u m).lovaglia x (y n)) atTop (𝓝 0) := by
    set w : ℝ := c * (1 / 2 : ℝ) ^ (m + 1)
    have hw : 0 < w := by positivity
    have hscaled : Tendsto (fun n ↦ w⁻¹ * N.lovaglia x (y n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hq.const_mul w⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled
      (fun n ↦ (kadetsTermSeminorm u m).lovaglia_nonneg x (y n)) fun n ↦ ?_
    have hstep : w * (kadetsTermSeminorm u m).lovaglia x (y n) ≤ N.lovaglia x (y n) := by
      have hle := lovaglia_kadetsPartialSeminorm_le u hc_pos.le (m + 1) x (y n)
      rw [kadetsPartialSeminorm, Seminorm.lovaglia_l2Perturb] at hle
      linarith [(kadetsPartialSeminorm u c hc_pos.le m).lovaglia_nonneg x (y n)]
    calc (kadetsTermSeminorm u m).lovaglia x (y n)
        = w⁻¹ * (w * (kadetsTermSeminorm u m).lovaglia x (y n)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
      _ ≤ w⁻¹ * N.lovaglia x (y n) := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hw.le)
  have hd (m : ℕ) :
      Tendsto (fun n ↦ quotDistSeminorm u m (y n)) atTop (𝓝 (quotDistSeminorm u m x)) := by
    have hqm : Tendsto (fun n ↦ (quotDistSeminorm u m).lovaglia x (y n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hterm m)
        (fun n ↦ (quotDistSeminorm u m).lovaglia_nonneg x (y n)) fun n ↦ by
          rw [lovaglia_kadetsTermSeminorm]
          linarith [sq_nonneg (dualSupportAt u m x - dualSupportAt u m (y n))]
    exact ((quotDistSeminorm u m).tendsto_apply_and_add_of_tendsto_lovaglia_zero hqm).1
  have hf (k : ℕ) :
      Tendsto (fun n ↦ dualSupportAt u k (y n)) atTop (𝓝 (dualSupportAt u k x)) := by
    have hsq : Tendsto (fun n ↦ (dualSupportAt u k x - dualSupportAt u k (y n)) ^ 2)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hterm k)
        (fun _ ↦ sq_nonneg _) fun n ↦ by
          rw [lovaglia_kadetsTermSeminorm]
          linarith [(quotDistSeminorm u k).lovaglia_nonneg x (y n)]
    have habs : Tendsto (fun n ↦ |dualSupportAt u k (y n) - dualSupportAt u k x|) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun _ ↦ by rw [Function.comp_apply, Real.sqrt_sq_eq_abs, abs_sub_comm]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  have hcomp : IsCompact (closure (Set.range y)) :=
    (totallyBounded_range_of_tendsto_quotDist hu hy_norm hd).closure.isCompact_of_isClosed
      isClosed_closure
  by_contra hnot
  obtain ⟨η, φ, hη, hφ_mono, hφ_ge⟩ := exists_strictMono_norm_ge_of_not_tendsto_zero hnot
  obtain ⟨z, _, ψ, hψ_mono, hz_lim⟩ :=
    hcomp.tendsto_subseq fun j ↦ subset_closure (Set.mem_range_self (φ j))
  have hzx : z = x := eq_of_forall_dualSupportAt_eq hu fun k ↦
    tendsto_nhds_unique (((dualSupportAt u k).continuous.tendsto z).comp hz_lim)
      ((hf k).comp (hφ_mono.comp hψ_mono).tendsto_atTop)
  rw [hzx] at hz_lim
  have hconv : Tendsto (fun j ↦ ‖x - y (φ (ψ j))‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, norm_sub_rev] using
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hz_lim)
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hconv η hη).exists
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hj
  exact hj.not_ge (hφ_ge (ψ j))

/-- **Continuous linear equivalence and Banach–Mazur formulation of Kadets' theorem**: for every
separable real Banach space `E` and `ε > 0`, there exist a definite seminorm `N : Seminorm ℝ E`
and a continuous linear equivalence `T : E ≃L[ℝ] N.NormedSpace hN` onto a locally uniformly convex
separable real Banach space such that `‖T‖ ≤ 1 + ε`, `‖T⁻¹‖ ≤ 1`, `‖T‖ * ‖T⁻¹‖ ≤ 1 + ε`, and
`TauCeti.banachMazurDist ℝ E (N.NormedSpace hN) ≤ 1 + ε`. -/
theorem exists_isLocallyUniformlyConvex_continuousLinearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Seminorm ℝ E) (hN : N.IsDefinite) (T : E ≃L[ℝ] N.NormedSpace hN),
      (∀ x : E, ‖x‖ ≤ N x ∧ N x ≤ (1 + ε) * ‖x‖) ∧
      CompleteSpace (N.NormedSpace hN) ∧
      TopologicalSpace.SeparableSpace (N.NormedSpace hN) ∧
      IsLocallyUniformlyConvex (N.NormedSpace hN) ∧
      (FiniteDimensional ℝ (N.NormedSpace hN) ↔ FiniteDimensional ℝ E) ∧
      ‖(T : E →L[ℝ] N.NormedSpace hN)‖ ≤ 1 + ε ∧
      ‖(T.symm : N.NormedSpace hN →L[ℝ] E)‖ ≤ 1 ∧
      ‖(T : E →L[ℝ] N.NormedSpace hN)‖ *
        ‖(T.symm : N.NormedSpace hN →L[ℝ] E)‖ ≤ 1 + ε ∧
      TauCeti.banachMazurDist ℝ E (N.NormedSpace hN) ≤ 1 + ε := by
  obtain ⟨N, hN, hbounds, hcomp, hsep, hlur⟩ :=
    exists_seminorm_isLocallyUniformlyConvex_le_one_add (E := E) hε
  have h1ε : 0 ≤ 1 + ε := by linarith
  have hb' : ∀ x : E, 1 * ‖x‖ ≤ N x ∧ N x ≤ (1 + ε) * ‖x‖ :=
    fun x ↦ ⟨by simpa only [one_mul] using (hbounds x).1, (hbounds x).2⟩
  let T := Seminorm.NormedSpace.continuousLinearEquivOfBounds N hN one_pos hb'
  have hT_le := Seminorm.NormedSpace.norm_continuousLinearEquivOfBounds_le N hN one_pos h1ε hb'
  have hTsymm_le : ‖(T.symm : N.NormedSpace hN →L[ℝ] E)‖ ≤ 1 := by
    simpa only [inv_one] using
      Seminorm.NormedSpace.norm_symm_continuousLinearEquivOfBounds_le N hN one_pos hb'
  have hprod_le :
      ‖(T : E →L[ℝ] N.NormedSpace hN)‖ * ‖(T.symm : N.NormedSpace hN →L[ℝ] E)‖ ≤ 1 + ε := by
    simpa only [div_one] using
      Seminorm.NormedSpace.norm_mul_norm_symm_continuousLinearEquivOfBounds_le N hN one_pos h1ε hb'
  have hbm_le : TauCeti.banachMazurDist ℝ E (N.NormedSpace hN) ≤ 1 + ε := by
    simpa only [div_one] using
      Seminorm.NormedSpace.banachMazurDist_le_of_bounds N hN one_pos h1ε hb'
  exact ⟨N, hN, T, hbounds, hcomp, hsep, hlur, Seminorm.NormedSpace.finiteDimensional_iff,
    hT_le, hTsymm_le, hprod_le, hbm_le⟩

/-- **Concrete Kadets renorming witness on `ℓ¹(ℕ; ℝ)`**: `ℓ¹(ℕ; ℝ)` fails strict convexity in its
canonical norm yet admits a `(1 + ε)`-equivalent locally uniformly convex separable Banach norm for
every `ε > 0`. -/
theorem exists_seminorm_isLocallyUniformlyConvex_lp_one {ε : ℝ} (hε : 0 < ε) :
    ¬ StrictConvexSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ∧
    ∃ (N : Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) (hN : N.IsDefinite),
      (∀ x : lp (fun _ : ℕ ↦ ℝ) 1, ‖x‖ ≤ N x ∧ N x ≤ (1 + ε) * ‖x‖) ∧
      CompleteSpace (N.NormedSpace hN) ∧
      TopologicalSpace.SeparableSpace (N.NormedSpace hN) ∧
      IsLocallyUniformlyConvex (N.NormedSpace hN) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.separableSpace ENNReal.one_ne_top
  exact ⟨not_strictConvexSpace_lp_one,
    exists_seminorm_isLocallyUniformlyConvex_le_one_add (E := lp (fun _ : ℕ ↦ ℝ) 1) hε⟩

end NormedSpace
