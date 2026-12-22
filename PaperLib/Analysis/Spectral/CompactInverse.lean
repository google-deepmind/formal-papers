/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
import TauCeti.Order.Northcott.Enumeration

/-!
# Spectral Theory of Positive-Definite Self-Adjoint Operators with Compact Inverse

Spectral decomposition, orthogonal eigenprojections, domain characterizations, and Cauchy--Schwarz
eigenseries estimates for positive-definite self-adjoint unbounded operators `A : X →ₗ.[𝕜] X` with
compact inverse on arbitrary `RCLike` Hilbert spaces `X` (both finite- and infinite-dimensional).

## Main declarations

* `LinearPMap.IsPositiveDefinite`, `LinearPMap.isPositiveDefinite_def`,
  `LinearPMap.isPositiveDefinite_iff`, `LinearPMap.IsPositiveDefinite.isNonnegative`,
  `LinearPMap.IsPositiveDefinite.injective`, `LinearPMap.HasCompactInverse`,
  `LinearPMap.hasCompactInverse_def`, `LinearPMap.hasCompactInverse_iff`,
  `LinearPMap.HasCompactInverse.hasCompactResolvent`,
  `LinearPMap.isPositiveDefinite_of_isNonnegative_hasCompactInverse`,
  `LinearPMap.isSelfAdjoint_of_isFormalAdjoint_of_rightInv`.
* `LinearPMap.compactInverseEigvalSet`, `LinearPMap.exists_compactInverseEigval`,
  `LinearPMap.compactInverseEigval`, `LinearPMap.compactInverseEigval_def`,
  `LinearPMap.compactInverseEigProj`, `LinearPMap.compactInverseEigProj_def`.
* `LinearPMap.compactInverseEigval_pos`, `LinearPMap.compactInverseEigval_strictMono`,
  `LinearPMap.tendsto_compactInverseEigval_atTop`,
  `LinearPMap.isSelfAdjoint_compactInverseEigProj`, `LinearPMap.compactInverseEigProj_mul`,
  `LinearPMap.compactInverseEigProj_mul_self`, `LinearPMap.compactInverseEigProj_mul_of_ne`,
  `LinearPMap.norm_compactInverseEigProj_apply_le`, `LinearPMap.hasSum_compactInverseEigProj`,
  `LinearPMap.tsum_compactInverseEigProj`, `LinearPMap.hasSum_norm_sq_compactInverseEigProj`,
  `LinearPMap.tsum_norm_sq_compactInverseEigProj`, `LinearPMap.compactInverseEigProj_mem_domain`,
  `LinearPMap.apply_compactInverseEigProj`,
  `LinearPMap.compactInverseEigProj_ne_zero_of_not_finiteDimensional`.
* `LinearPMap.mem_domain_iff_summable_eigval_sq_mul_norm_sq`,
  `LinearPMap.compactInverseEigProj_apply`, `LinearPMap.hasSum_smul_compactInverseEigProj_apply`,
  `LinearPMap.norm_sq_apply_eq_tsum_compactInverseEigProj`,
  `LinearPMap.mem_domainPow_two_iff_summable_eigval_pow_four`,
  `LinearPMap.compactInverseEigProj_apply_apply`,
  `LinearPMap.norm_sq_apply_apply_eq_tsum_compactInverseEigProj`,
  `LinearPMap.inner_smul_compactInverseEigProj_eq`,
  `LinearPMap.summable_norm_inner_smul_compactInverseEigProj`,
  `LinearPMap.tsum_norm_inner_smul_compactInverseEigProj_le`,
  `LinearPMap.inner_sq_smul_compactInverseEigProj_eq`,
  `LinearPMap.summable_norm_inner_apply_sq_compactInverseEigProj`,
  `LinearPMap.tsum_norm_inner_apply_sq_compactInverseEigProj_le`,
  `LinearPMap.summable_eigval_sq_mul_norm_inner_compactInverseEigProj`,
  `LinearPMap.tsum_eigval_sq_mul_norm_inner_compactInverseEigProj_le`.
* `LinearPMap.harmonicMulDomain`, `LinearPMap.harmonicMulOp`,
  `LinearPMap.isSelfAdjoint_harmonicMulOp`, `LinearPMap.isPositiveDefinite_harmonicMulOp`,
  `LinearPMap.hasCompactInverse_harmonicMulOp`, `LinearPMap.harmonicMulOp_domain_ne_top`,
  `LinearPMap.idPMap_lp_nat_real_sharpness_witness`.

## References

* Ravshan Ashurov, Masahiro Yamamoto, *Uniqueness for an inverse problem of determining order
  and temporal factor of the source for time-fractional evolution equations*, arXiv:2606.31113
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Module Module.End Submodule Topology
open scoped ENNReal InnerProductSpace LinearPMap

namespace LinearPMap

/-! ### Positive-definite operators and compact inverses -/

section Predicates

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]

/-- A partial linear map `A : X →ₗ.[𝕜] X` is *positive-definite* if `RCLike.re ⟪x, A x⟫_𝕜 > 0`
for every nonzero `x` in `A.domain`. -/
def IsPositiveDefinite (A : X →ₗ.[𝕜] X) : Prop :=
  ∀ x : A.domain, (x : X) ≠ 0 → 0 < RCLike.re ⟪(x : X), A x⟫_𝕜

theorem isPositiveDefinite_def (A : X →ₗ.[𝕜] X) :
    A.IsPositiveDefinite ↔ ∀ x : A.domain, (x : X) ≠ 0 → 0 < RCLike.re ⟪(x : X), A x⟫_𝕜 :=
  Iff.rfl

theorem isPositiveDefinite_iff (A : X →ₗ.[𝕜] X) :
    A.IsPositiveDefinite ↔ ∀ x : A.domain, x ≠ 0 → 0 < RCLike.re ⟪(x : X), A x⟫_𝕜 := by
  simp only [isPositiveDefinite_def, ne_eq, ZeroMemClass.coe_eq_zero]

theorem IsPositiveDefinite.re_inner_pos {A : X →ₗ.[𝕜] X} (hA : A.IsPositiveDefinite)
    {x : A.domain} (hx : (x : X) ≠ 0) : 0 < RCLike.re ⟪(x : X), A x⟫_𝕜 :=
  hA x hx

/-- Every positive-definite partial linear map is nonnegative. -/
theorem IsPositiveDefinite.isNonnegative {A : X →ₗ.[𝕜] X} (hA : A.IsPositiveDefinite) :
    A.IsNonnegative := by
  rw [isNonnegative_iff]
  intro x
  by_cases hx : (x : X) = 0
  · have hx0 : x = 0 := Subtype.ext hx
    rw [hx0, ZeroMemClass.coe_zero, map_zero, inner_zero_left, _root_.map_zero]
  · exact (hA x hx).le

/-- Every positive-definite partial linear map is injective on its domain. -/
theorem IsPositiveDefinite.injective {A : X →ₗ.[𝕜] X} (hA : A.IsPositiveDefinite) :
    Function.Injective A := by
  change Function.Injective A.toFun
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hpos := hA x (by simpa [ZeroMemClass.coe_eq_zero] using hx0)
  have hzero : RCLike.re ⟪(x : X), A x⟫_𝕜 = 0 := by
    change RCLike.re ⟪(x : X), A.toFun x⟫_𝕜 = 0
    rw [hx, inner_zero_right, _root_.map_zero]
  exact hpos.ne' hzero

/-- A partial linear map `A : X →ₗ.[𝕜] X` has a *compact inverse* if
`0 ∈ A.continuousResolventSet` and `A.resolvent 0` is a compact operator. -/
def HasCompactInverse (A : X →ₗ.[𝕜] X) : Prop :=
  (0 : 𝕜) ∈ A.continuousResolventSet ∧ IsCompactOperator (A.resolvent 0)

theorem hasCompactInverse_def (A : X →ₗ.[𝕜] X) :
    A.HasCompactInverse ↔
      (0 : 𝕜) ∈ A.continuousResolventSet ∧ IsCompactOperator (A.resolvent 0) :=
  Iff.rfl

theorem HasCompactInverse.zero_mem_resolventSet {A : X →ₗ.[𝕜] X} (h : A.HasCompactInverse) :
    (0 : 𝕜) ∈ A.continuousResolventSet :=
  h.1

theorem HasCompactInverse.isCompactOperator_resolvent_zero {A : X →ₗ.[𝕜] X}
    (h : A.HasCompactInverse) : IsCompactOperator (A.resolvent 0) :=
  h.2

/-- An operator with a compact inverse has compact resolvent. -/
theorem HasCompactInverse.hasCompactResolvent {A : X →ₗ.[𝕜] X} (h : A.HasCompactInverse) :
    A.HasCompactResolvent :=
  HasCompactResolvent.of_isCompactOperator_resolvent h.1 h.2

theorem hasCompactInverse_iff (A : X →ₗ.[𝕜] X) :
    A.HasCompactInverse ↔ (0 : 𝕜) ∈ A.continuousResolventSet ∧ A.HasCompactResolvent :=
  ⟨fun h ↦ ⟨h.1, h.hasCompactResolvent⟩,
    fun ⟨h0, hc⟩ ↦ ⟨h0, (hasCompactResolvent_iff_isCompactOperator_resolvent h0).mp hc⟩⟩

end Predicates

section RealPredicates

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem isPositiveDefinite_iff_real (A : Y →ₗ.[ℝ] Y) :
    A.IsPositiveDefinite ↔ ∀ x : A.domain, (x : Y) ≠ 0 → 0 < ⟪(x : Y), A x⟫_ℝ :=
  Iff.rfl

end RealPredicates

section Bridges

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]

/-- A densely defined, formally self-adjoint, nonnegative, and injective operator is
positive-definite. -/
theorem isPositiveDefinite_of_isNonnegative_of_injective {A : X →ₗ.[𝕜] X}
    (hdense : Dense (A.domain : Set X)) (hsym : A.IsFormalAdjoint A) (hnn : A.IsNonnegative)
    (hinj : Function.Injective A) : A.IsPositiveDefinite := by
  intro x hx0
  refine lt_of_le_of_ne (hnn.re_inner_nonneg x) (fun hzero ↦ hx0 ?_)
  have hre0 : RCLike.re ⟪(x : X), A x⟫_𝕜 = 0 := hzero.symm
  have hre_all (u : A.domain) : RCLike.re ⟪(u : X), A x⟫_𝕜 = 0 := by
    have hquad (t : ℝ) :
        0 ≤ 2 * t * RCLike.re ⟪(u : X), A x⟫_𝕜 + t ^ 2 * RCLike.re ⟪(u : X), A u⟫_𝕜 := by
      let z : A.domain := x + (t : 𝕜) • u
      have hz := hnn.re_inner_nonneg z
      have hsym_ux : RCLike.re ⟪(x : X), A u⟫_𝕜 = RCLike.re ⟪(u : X), A x⟫_𝕜 := by
        rw [← RCLike.conj_re ⟪(x : X), A u⟫_𝕜, inner_conj_symm, hsym u x]
      have hAz : A z = A x + (t : 𝕜) • A u := by
        dsimp only [z]
        rw [map_add, map_smul]
      have hzcoe : (z : X) = (x : X) + (t : 𝕜) • (u : X) := rfl
      rw [hzcoe, hAz, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_left, RCLike.conj_ofReal] at hz
      simp only [_root_.map_add, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
        zero_mul, sub_zero, hsym_ux, hre0, zero_add] at hz
      linarith
    let a : ℝ := RCLike.re ⟪(u : X), A x⟫_𝕜
    let b : ℝ := RCLike.re ⟪(u : X), A u⟫_𝕜
    have hb : 0 ≤ b := hnn.re_inner_nonneg u
    have hden : 0 < b + 1 := by linarith
    have ht := hquad (-a / (b + 1))
    have hval : 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b =
        -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by field_simp [hden.ne']; ring
    change 0 ≤ 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b at ht
    rw [hval] at ht
    have hnum : a ^ 2 * (b + 2) ≤ 0 := by
      have := mul_nonneg ht (sq_nonneg (b + 1))
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hden.ne')] at this; linarith
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_left hnum (by linarith))
      (sq_nonneg a))
  have hinner_zero (w : A.domain) : ⟪(w : X), A x⟫_𝕜 = 0 := by
    have hs := hre_all (⟪(w : X), A x⟫_𝕜 • w)
    rw [Submodule.coe_smul, inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re] at hs
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hAx0 : A x = 0 := hdense.eq_zero_of_inner_right 𝕜 fun v hv ↦ hinner_zero ⟨v, hv⟩
  exact congrArg Subtype.val (hinj (hAx0.trans A.map_zero.symm))

variable [CompleteSpace X]

/-- A self-adjoint, nonnegative operator with `0` in its resolvent set is positive-definite. -/
theorem isPositiveDefinite_of_isNonnegative_of_zero_mem_resolventSet {A : X →ₗ.[𝕜] X}
    (hA : IsSelfAdjoint A) (hnn : A.IsNonnegative) (h0 : (0 : 𝕜) ∈ A.continuousResolventSet) :
    A.IsPositiveDefinite := by
  refine isPositiveDefinite_of_isNonnegative_of_injective hA.dense_domain hA.isFormalAdjoint hnn ?_
  change Function.Injective A.toFun
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact A.eq_zero_of_apply_eq_smul h0 x (hx.trans (zero_smul 𝕜 (x : X)).symm)

/-- A self-adjoint, nonnegative operator with compact inverse is positive-definite. -/
theorem isPositiveDefinite_of_isNonnegative_hasCompactInverse {A : X →ₗ.[𝕜] X}
    (hA : IsSelfAdjoint A) (hnn : A.IsNonnegative) (hinv : A.HasCompactInverse) :
    A.IsPositiveDefinite :=
  isPositiveDefinite_of_isNonnegative_of_zero_mem_resolventSet hA hnn hinv.zero_mem_resolventSet

/-- A self-adjoint operator is positive-definite iff it is nonnegative and injective. -/
theorem isPositiveDefinite_iff_isNonnegative_and_injective {A : X →ₗ.[𝕜] X}
    (hA : IsSelfAdjoint A) :
    A.IsPositiveDefinite ↔ A.IsNonnegative ∧ Function.Injective A :=
  ⟨fun h ↦ ⟨h.isNonnegative, h.injective⟩, fun ⟨hnn, hinj⟩ ↦
    isPositiveDefinite_of_isNonnegative_of_injective hA.dense_domain hA.isFormalAdjoint hnn hinj⟩

/-- A densely defined symmetric operator admitting a bounded symmetric right inverse
`T : X →L[𝕜] X` (`T y ∈ A.domain` and `A ⟨T y, _⟩ = y`) is self-adjoint. -/
theorem isSelfAdjoint_of_isFormalAdjoint_of_rightInv {A : X →ₗ.[𝕜] X}
    (hdense : Dense (A.domain : Set X)) (hsym : A.IsFormalAdjoint A) {T : X →L[𝕜] X}
    (hTsym : (T : X →ₗ[𝕜] X).IsSymmetric) (hTmem : ∀ y : X, T y ∈ A.domain)
    (hTright : ∀ y : X, A ⟨T y, hTmem y⟩ = y) : IsSelfAdjoint A := by
  have hle : A ≤ A† := hsym.le_adjoint hdense
  have hdom : A†.domain ≤ A.domain := by
    intro y hy
    let w : X := A† ⟨y, hy⟩
    have heq : T w = y := ext_inner_right 𝕜 fun z ↦ calc
      ⟪T w, z⟫_𝕜 = ⟪w, T z⟫_𝕜 := hTsym w z
      _ = ⟪y, A ⟨T z, hTmem z⟩⟫_𝕜 := adjoint_isFormalAdjoint hdense ⟨y, hy⟩ ⟨T z, hTmem z⟩
      _ = ⟪y, z⟫_𝕜 := by rw [hTright z]
    exact heq ▸ hTmem w
  rw [LinearPMap.isSelfAdjoint_def]
  exact (eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

end Bridges

/-! ### Distinct-eigenvalue spectral sequence and orthogonal projections -/

section SpectralConstruction

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]

/-- The set of real eigenvalues of a partial linear map `A : X →ₗ.[𝕜] X`. -/
def compactInverseEigvalSet (A : X →ₗ.[𝕜] X) : Set ℝ :=
  {r : ℝ | ∃ x : A.domain, (x : X) ≠ 0 ∧ A x = (r : 𝕜) • (x : X)}

theorem compactInverseEigvalSet_def (A : X →ₗ.[𝕜] X) :
    A.compactInverseEigvalSet =
      {r : ℝ | ∃ x : A.domain, (x : X) ≠ 0 ∧ A x = (r : 𝕜) • (x : X)} := rfl

@[simp, grind =]
theorem mem_compactInverseEigvalSet_iff (A : X →ₗ.[𝕜] X) (r : ℝ) :
    r ∈ A.compactInverseEigvalSet ↔ ∃ x : A.domain, (x : X) ≠ 0 ∧ A x = (r : 𝕜) • (x : X) :=
  Iff.rfl

private lemma neg_resolvent_zero_mem_domain {A : X →ₗ.[𝕜] X}
    (h0 : (0 : 𝕜) ∈ A.continuousResolventSet) (y : X) : (-A.resolvent 0) y ∈ A.domain := by
  simpa only [_root_.neg_apply] using A.domain.neg_mem (resolvent_mem_domain h0 y)

private lemma apply_neg_resolvent_zero {A : X →ₗ.[𝕜] X}
    (h0 : (0 : 𝕜) ∈ A.continuousResolventSet) (y : X) :
    A ⟨(-A.resolvent 0) y, neg_resolvent_zero_mem_domain h0 y⟩ = y := by
  have hsub : (⟨(-A.resolvent 0) y, neg_resolvent_zero_mem_domain h0 y⟩ : A.domain) =
      -⟨A.resolvent 0 y, resolvent_mem_domain h0 y⟩ := rfl
  rw [hsub, map_neg, apply_resolvent h0 y, zero_smul, zero_sub, neg_neg]

private lemma neg_resolvent_zero_apply {A : X →ₗ.[𝕜] X}
    (h0 : (0 : 𝕜) ∈ A.continuousResolventSet) (x : A.domain) :
    (-A.resolvent 0) (A x) = (x : X) := by
  have h := resolvent_smul_sub_apply h0 x
  rw [zero_smul, zero_sub, (A.resolvent 0).map_neg] at h
  exact h

private lemma ker_neg_resolvent_zero {A : X →ₗ.[𝕜] X}
    (h0 : (0 : 𝕜) ∈ A.continuousResolventSet) :
    LinearMap.ker ((-A.resolvent 0 : X →L[𝕜] X) : X →ₗ[𝕜] X) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro y hy
  calc y = A ⟨(-A.resolvent 0) y, neg_resolvent_zero_mem_domain h0 y⟩ :=
        (apply_neg_resolvent_zero h0 y).symm
    _ = A 0 := congrArg A (Subtype.ext hy)
    _ = 0 := map_zero A

private lemma mem_compactInverseEigvalSet_pos {A : X →ₗ.[𝕜] X} (hpos : A.IsPositiveDefinite)
    {r : ℝ} (hr : r ∈ A.compactInverseEigvalSet) : 0 < r := by
  obtain ⟨x, hx0, hAx⟩ := hr
  have hre := hpos.re_inner_pos hx0
  rw [hAx, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, RCLike.ofReal_re] at hre
  exact pos_of_mul_pos_left hre (sq_nonneg _)

private lemma mem_eigenspace_neg_resolvent_zero_iff {A : X →ₗ.[𝕜] X}
    (h0 : (0 : 𝕜) ∈ A.continuousResolventSet) {r : ℝ} (hr : r ≠ 0) (x : X) :
    x ∈ eigenspace ((-A.resolvent 0 : X →L[𝕜] X) : Module.End 𝕜 X) ((r⁻¹ : ℝ) : 𝕜) ↔
      ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = (r : 𝕜) • x := by
  rw [mem_eigenspace_iff]
  change (-A.resolvent 0) x = ((r⁻¹ : ℝ) : 𝕜) • x ↔ _
  have hrk : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr
  constructor
  · intro hTx
    have hTmem := neg_resolvent_zero_mem_domain h0 x
    have hxeq : x = (r : 𝕜) • (-A.resolvent 0) x := by
      rw [hTx, RCLike.ofReal_inv, smul_smul, mul_inv_cancel₀ hrk, one_smul]
    refine ⟨hxeq ▸ A.domain.smul_mem (r : 𝕜) hTmem, ?_⟩
    have hsub : (⟨x, hxeq ▸ A.domain.smul_mem (r : 𝕜) hTmem⟩ : A.domain) =
        (r : 𝕜) • ⟨(-A.resolvent 0) x, hTmem⟩ := Subtype.ext hxeq
    rw [hsub, map_smul, apply_neg_resolvent_zero h0 x]
  · rintro ⟨hx, hAx⟩
    have hTx := neg_resolvent_zero_apply h0 ⟨x, hx⟩
    rw [hAx, (-A.resolvent 0).map_smul] at hTx
    have hmul := congrArg (fun z : X ↦ (r : 𝕜)⁻¹ • z) hTx
    simpa only [smul_smul, inv_mul_cancel₀ hrk, one_smul, RCLike.ofReal_inv] using hmul

private lemma mem_compactInverseEigvalSet_iff_eigenspace_ne_bot {A : X →ₗ.[𝕜] X}
    (hpos : A.IsPositiveDefinite) (h0 : (0 : 𝕜) ∈ A.continuousResolventSet) (r : ℝ) :
    r ∈ A.compactInverseEigvalSet ↔
      0 < r ∧ eigenspace ((-A.resolvent 0 : X →L[𝕜] X) : Module.End 𝕜 X) ((r⁻¹ : ℝ) : 𝕜) ≠ ⊥ :=
  ⟨fun hr ↦ ⟨mem_compactInverseEigvalSet_pos hpos hr, fun hbot ↦ by
      obtain ⟨x, hx0, hAx⟩ := hr
      have hmem : (x : X) ∈ (⊥ : Submodule 𝕜 X) := hbot ▸
        (mem_eigenspace_neg_resolvent_zero_iff h0
          (mem_compactInverseEigvalSet_pos hpos ⟨x, hx0, hAx⟩).ne' _).mpr ⟨x.property, hAx⟩
      exact hx0 ((Submodule.mem_bot 𝕜).mp hmem)⟩,
    fun ⟨hrpos, hne⟩ ↦ by
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨hxdom, hAx⟩ := (mem_eigenspace_neg_resolvent_zero_iff h0 hrpos.ne' x).mp hx
      exact ⟨⟨x, hxdom⟩, hx0, hAx⟩⟩

variable [CompleteSpace X]

private lemma isSelfAdjoint_neg_resolvent_zero {A : X →ₗ.[𝕜] X} (hA : IsSelfAdjoint A)
    (h0 : (0 : 𝕜) ∈ A.continuousResolventSet) : IsSelfAdjoint (-A.resolvent 0) :=
  (hA.isSelfAdjoint_resolvent h0 RCLike.zero_im).neg

private lemma finite_setOf_compactInverseEigvalSet_le {A : X →ₗ.[𝕜] X}
    (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (R : ℝ) :
    {r ∈ A.compactInverseEigvalSet | r ≤ R}.Finite := by
  classical
  rcases le_or_gt R 0 with hR | hR
  · exact Set.finite_empty.subset fun r ⟨hr, hrR⟩ ↦
      absurd ((mem_compactInverseEigvalSet_pos hpos hr).trans_le hrR) hR.not_gt
  · let T : X →L[𝕜] X := -A.resolvent 0
    have hT_sym : (T : X →ₗ[𝕜] X).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_neg_resolvent_zero hA hinv.zero_mem_resolventSet)
    have hvec (r : A.compactInverseEigvalSet) :
        ∃ v : X, ‖v‖ = 1 ∧ v ∈ eigenspace (T : Module.End 𝕜 X) ((r.val⁻¹ : ℝ) : 𝕜) := by
      have hr := (mem_compactInverseEigvalSet_iff_eigenspace_ne_bot hpos
        hinv.zero_mem_resolventSet r.val).mp r.property
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr.2
      refine ⟨((‖w‖⁻¹ : ℝ) : 𝕜) • w, ?_, Submodule.smul_mem _ _ hw⟩
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    choose v hv_norm hv_mem using hvec
    have hv_orth : Orthonormal 𝕜 v := ⟨hv_norm, fun r₁ r₂ hrne ↦ hT_sym.orthogonalFamily_eigenspaces
      (fun h ↦ hrne (Subtype.ext (inv_inj.mp (RCLike.ofReal_inj.mp h))))
      ⟨v r₁, hv_mem r₁⟩ ⟨v r₂, hv_mem r₂⟩⟩
    have hsub_fin : {r : A.compactInverseEigvalSet | r.val ≤ R}.Finite := by
      refine (hinv.isCompactOperator_resolvent_zero.neg.finite_setOf_le_norm_of_orthonormal hv_orth
        (fun r ↦ mem_eigenspace_iff.mp (hv_mem r)) (inv_pos.mpr hR)).subset fun r hr ↦ ?_
      rw [Set.mem_ofPred_eq, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr (mem_compactInverseEigvalSet_pos hpos r.property))]
      exact inv_anti₀ (mem_compactInverseEigvalSet_pos hpos r.property) hr
    have himg : ((↑) : A.compactInverseEigvalSet → ℝ) ''
        {r : A.compactInverseEigvalSet | r.val ≤ R} = {r ∈ A.compactInverseEigvalSet | r ≤ R} := by
      ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨hr, hrR⟩ ↦ ⟨hr, hrR⟩, fun ⟨hr, hrR⟩ ↦ ⟨hr, hrR⟩⟩
    exact himg ▸ hsub_fin.image _

private lemma exists_eigval_of_finite_le {S : Set ℝ} (hpos : ∀ r ∈ S, 0 < r)
    (hfin : ∀ R : ℝ, {r ∈ S | r ≤ R}.Finite) :
    ∃ eigval : ℕ → ℝ,
      (∀ n, 0 < eigval n) ∧ StrictMono eigval ∧ Tendsto eigval atTop atTop ∧
      S ⊆ Set.range eigval ∧ (∀ n, eigval n ∈ S ↔ S.Infinite ∨ n < S.ncard) ∧
      (∀ n, S.Finite → S.Nonempty → S.ncard ≤ n →
        eigval n = sSup S + ((n - S.ncard + 1 : ℕ) : ℝ)) ∧
      (∀ n, S = ∅ → eigval n = (n : ℝ) + 1) := by
  classical
  by_cases hS : S.Finite
  · let F := hS.toFinset
    let K := F.card
    have hK_eq : K = S.ncard := (Set.ncard_eq_toFinset_card S hS).symm
    by_cases hK0 : K = 0
    · have hSempty : S = ∅ := by rw [← Set.ncard_eq_zero hS, ← hK_eq]; exact hK0
      refine ⟨fun n ↦ (n : ℝ) + 1, fun n ↦ by positivity,
        fun m n hmn ↦ by dsimp only; gcongr,
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop,
        fun r hr ↦ (hSempty ▸ hr).elim, fun n ↦ by simp [hSempty],
        fun n _ hne _ ↦ absurd hne (hSempty ▸ Set.not_nonempty_empty), fun _ _ ↦ rfl⟩
    · have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
      have hSne : S.Nonempty := hS.toFinset_nonempty.mp (Finset.card_pos.mp hKpos)
      let emb : Fin K ↪o ℝ := F.orderEmbOfFin rfl
      have hemb_mem (i : Fin K) : emb i ∈ S := hS.mem_toFinset.mp (F.orderEmbOfFin_mem rfl i)
      have hemb_last : emb ⟨K - 1, Nat.sub_lt hKpos one_pos⟩ = sSup S := by
        refine le_antisymm (le_csSup hS.bddAbove (hemb_mem _)) (csSup_le hSne fun r hr ↦ ?_)
        have hrF : r ∈ (F : Set ℝ) := Finset.mem_coe.mpr (hS.mem_toFinset.mpr hr)
        rw [← F.range_orderEmbOfFin rfl, Set.mem_range] at hrF
        obtain ⟨i, rfl⟩ := hrF
        exact emb.monotone (Nat.le_sub_one_of_lt i.isLt)
      let f : ℕ → ℝ := fun n ↦ if hn : n < K then emb ⟨n, hn⟩ else sSup S + ((n - K + 1 : ℕ) : ℝ)
      have hf_sm : StrictMono f := fun m n hmn ↦ by
        dsimp only [f]
        by_cases hm : m < K <;> by_cases hn : n < K
        · simp only [dite_eq_left hm, dite_eq_left hn]; exact emb.strictMono hmn
        · simp only [dite_eq_left hm, dite_eq_right hn]
          have hle := le_csSup hS.bddAbove (hemb_mem ⟨m, hm⟩)
          have hpad : (0 : ℝ) < ((n - K + 1 : ℕ) : ℝ) := by positivity
          linarith
        · exact absurd (hmn.trans hn) hm
        · simp only [dite_eq_right hm, dite_eq_right hn]
          have hlt : ((m - K + 1 : ℕ) : ℝ) < ((n - K + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m - K + 1 < n - K + 1)
          linarith
      refine ⟨f, fun n ↦ by
        dsimp only [f]; split_ifs
        · exact hpos _ (hemb_mem _)
        · have hsup : 0 < sSup S := hemb_last ▸ hpos _ (hemb_mem _); positivity,
        hf_sm, tendsto_atTop_atTop.mpr fun R ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt (R - sSup S)
          exact ⟨max K (N + K), fun n hn ↦ by
            have hnK : K ≤ n := (le_max_left _ _).trans hn
            have hnN : N + K ≤ n := (le_max_right _ _).trans hn
            dsimp only [f]; rw [dite_eq_right (not_lt.mpr hnK)]
            have hlt : (N : ℝ) < ((n - K + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : N < n - K + 1)
            linarith⟩,
        fun r hr ↦ by
          have hrF : r ∈ (F : Set ℝ) := Finset.mem_coe.mpr (hS.mem_toFinset.mpr hr)
          rw [← F.range_orderEmbOfFin rfl, Set.mem_range] at hrF
          obtain ⟨i, rfl⟩ := hrF
          refine ⟨i.val, ?_⟩
          dsimp only [f]
          rw [dite_eq_left i.isLt],
        fun n ↦ by
          rw [or_iff_right (Set.not_infinite.mpr hS), ← hK_eq]
          refine ⟨fun hfn ↦ by_contra fun hge ↦ ?_, fun hn ↦ by
            dsimp only [f]; rw [dite_eq_left hn]; exact hemb_mem _⟩
          have hf_gt : sSup S < f n := by
            dsimp only [f]; rw [dite_eq_right hge]
            have hpad : (0 : ℝ) < ((n - K + 1 : ℕ) : ℝ) := by positivity
            exact lt_add_of_pos_right _ hpad
          exact hf_gt.not_ge (le_csSup hS.bddAbove hfn),
        fun n _ _ hn ↦ by dsimp only [f]; rw [dite_eq_right (not_lt.mpr (hK_eq ▸ hn)), hK_eq],
        fun _ hE ↦ absurd hSne (hE ▸ Set.not_nonempty_empty)⟩
  · have hS_inf : S.Infinite := hS
    have : Infinite S := Set.infinite_coe_iff.mpr hS_inf
    have hfin_sub (R : ℝ) : {x : S | (x : ℝ) ≤ R}.Finite :=
      ((hfin R).preimage Subtype.coe_injective.injOn).subset fun x hx ↦ ⟨x.property, hx⟩
    obtain ⟨e, he_mono⟩ :=
      TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le (Subtype.val : S → ℝ) hfin_sub
    let f : ℕ → ℝ := Subtype.val ∘ e
    exact ⟨f, fun n ↦ hpos _ (e n).property,
      he_mono.strictMono_of_injective (Subtype.coe_injective.comp e.injective),
      TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin_sub e.injective,
      fun r hr ↦ ⟨e.symm ⟨r, hr⟩, by simp [f]⟩,
      fun n ↦ by simp only [hS_inf, true_or, iff_true]; exact (e n).property,
      fun _ hfin _ _ ↦ absurd hfin hS_inf,
      fun _ hE ↦ absurd (hE ▸ Set.finite_empty) hS_inf⟩

/-- Existence of the strictly increasing divergent eigenvalue sequence (padded above the largest
eigenvalue when finite-dimensional) for a positive-definite self-adjoint operator with compact
inverse. -/
theorem exists_compactInverseEigval (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) :
    ∃ eigval : ℕ → ℝ,
      (∀ n, 0 < eigval n) ∧ StrictMono eigval ∧ Tendsto eigval atTop atTop ∧
      A.compactInverseEigvalSet ⊆ Set.range eigval ∧
      (∀ n, eigval n ∈ A.compactInverseEigvalSet ↔
        A.compactInverseEigvalSet.Infinite ∨ n < A.compactInverseEigvalSet.ncard) ∧
      (∀ n, A.compactInverseEigvalSet.Finite → A.compactInverseEigvalSet.Nonempty →
        A.compactInverseEigvalSet.ncard ≤ n →
        eigval n = sSup A.compactInverseEigvalSet +
          ((n - A.compactInverseEigvalSet.ncard + 1 : ℕ) : ℝ)) ∧
      (∀ n, A.compactInverseEigvalSet = ∅ → eigval n = (n : ℝ) + 1) :=
  exists_eigval_of_finite_le (fun _ hr ↦ mem_compactInverseEigvalSet_pos hpos hr)
    (finite_setOf_compactInverseEigvalSet_le hA hpos hinv)

/-- The strictly increasing sequence `0 < λ 0 < λ 1 < ... → ∞` of distinct eigenvalues of `A`
(padded above the last eigenvalue when `X` is finite-dimensional). -/
noncomputable def compactInverseEigval (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) : ℕ → ℝ :=
  (exists_compactInverseEigval A hA hpos hinv).choose

theorem compactInverseEigval_def (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) :
    compactInverseEigval A hA hpos hinv = (exists_compactInverseEigval A hA hpos hinv).choose :=
  rfl

/-- The `n`-th orthogonal spectral projection `P n` onto the `n`-th eigenspace of `A`
(`0` when `n` exceeds the number of distinct eigenvalues in finite dimensions). -/
noncomputable def compactInverseEigProj (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (n : ℕ) : X →L[𝕜] X :=
  @Submodule.starProjection 𝕜 X _ _ _
    (eigenspace ((-A.resolvent 0 : X →L[𝕜] X) : Module.End 𝕜 X)
      (((compactInverseEigval A hA hpos hinv n)⁻¹ : ℝ) : 𝕜))
    (@Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 X _ _ _ _
      (ContinuousLinearMap.isClosed_eigenspace (-A.resolvent 0) _).completeSpace_coe)

theorem compactInverseEigProj_def (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (n : ℕ) :
    compactInverseEigProj A hA hpos hinv n =
      @Submodule.starProjection 𝕜 X _ _ _
        (eigenspace ((-A.resolvent 0 : X →L[𝕜] X) : Module.End 𝕜 X)
          (((compactInverseEigval A hA hpos hinv n)⁻¹ : ℝ) : 𝕜))
        (@Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 X _ _ _ _
          (ContinuousLinearMap.isClosed_eigenspace (-A.resolvent 0) _).completeSpace_coe) :=
  rfl

/-- Characterization of `compactInverseEigProj` as `Submodule.starProjection` onto the
eigenspace of `-A.resolvent 0` at `(compactInverseEigval A hA hpos hinv n)⁻¹`. -/
theorem compactInverseEigProj_eq_starProjection (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (n : ℕ)
    [(eigenspace ((-A.resolvent 0 : X →L[𝕜] X) : Module.End 𝕜 X)
      (((compactInverseEigval A hA hpos hinv n)⁻¹ : ℝ) : 𝕜)).HasOrthogonalProjection] :
    compactInverseEigProj A hA hpos hinv n =
      (eigenspace ((-A.resolvent 0 : X →L[𝕜] X) : Module.End 𝕜 X)
        (((compactInverseEigval A hA hpos hinv n)⁻¹ : ℝ) : 𝕜)).starProjection :=
  rfl

end SpectralConstruction

/-! ### Spectral sequence properties, Parseval identity, and domain characterizations -/

section SpectralTheory

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
  (hinv : A.HasCompactInverse)

private lemma compactInverseEigval_spec :
    (∀ n, 0 < compactInverseEigval A hA hpos hinv n) ∧
    StrictMono (compactInverseEigval A hA hpos hinv) ∧
    Tendsto (compactInverseEigval A hA hpos hinv) atTop atTop ∧
    A.compactInverseEigvalSet ⊆ Set.range (compactInverseEigval A hA hpos hinv) ∧
    (∀ n, compactInverseEigval A hA hpos hinv n ∈ A.compactInverseEigvalSet ↔
      A.compactInverseEigvalSet.Infinite ∨ n < A.compactInverseEigvalSet.ncard) ∧
    (∀ n, A.compactInverseEigvalSet.Finite → A.compactInverseEigvalSet.Nonempty →
      A.compactInverseEigvalSet.ncard ≤ n →
      compactInverseEigval A hA hpos hinv n = sSup A.compactInverseEigvalSet +
        ((n - A.compactInverseEigvalSet.ncard + 1 : ℕ) : ℝ)) ∧
    (∀ n, A.compactInverseEigvalSet = ∅ →
      compactInverseEigval A hA hpos hinv n = (n : ℝ) + 1) :=
  (exists_compactInverseEigval A hA hpos hinv).choose_spec

/-- Every eigenvalue in `compactInverseEigval` is strictly positive. -/
theorem compactInverseEigval_pos (n : ℕ) : 0 < compactInverseEigval A hA hpos hinv n :=
  (compactInverseEigval_spec A hA hpos hinv).1 n

/-- Every eigenvalue in `compactInverseEigval` is nonzero. -/
theorem compactInverseEigval_ne_zero (n : ℕ) : compactInverseEigval A hA hpos hinv n ≠ 0 :=
  (compactInverseEigval_pos A hA hpos hinv n).ne'

/-- `compactInverseEigval` is strictly increasing. -/
theorem compactInverseEigval_strictMono : StrictMono (compactInverseEigval A hA hpos hinv) :=
  (compactInverseEigval_spec A hA hpos hinv).2.1

/-- `compactInverseEigval` is monotone nondecreasing. -/
theorem compactInverseEigval_mono : Monotone (compactInverseEigval A hA hpos hinv) :=
  (compactInverseEigval_strictMono A hA hpos hinv).monotone

/-- `compactInverseEigval` is injective. -/
theorem compactInverseEigval_injective : Function.Injective (compactInverseEigval A hA hpos hinv) :=
  (compactInverseEigval_strictMono A hA hpos hinv).injective

/-- `compactInverseEigval` diverges to `+∞`. -/
theorem tendsto_compactInverseEigval_atTop :
    Tendsto (compactInverseEigval A hA hpos hinv) atTop atTop :=
  (compactInverseEigval_spec A hA hpos hinv).2.2.1

/-- Every real eigenvalue of `A` lies in the range of `compactInverseEigval`. -/
theorem compactInverseEigvalSet_subset_range :
    A.compactInverseEigvalSet ⊆ Set.range (compactInverseEigval A hA hpos hinv) :=
  (compactInverseEigval_spec A hA hpos hinv).2.2.2.1

/-- `compactInverseEigval ... n` is an actual eigenvalue of `A` iff `A` has infinitely many
distinct eigenvalues or `n` is strictly below the number of distinct eigenvalues. -/
theorem compactInverseEigval_mem_set_iff (n : ℕ) :
    compactInverseEigval A hA hpos hinv n ∈ A.compactInverseEigvalSet ↔
      A.compactInverseEigvalSet.Infinite ∨ n < A.compactInverseEigvalSet.ncard :=
  (compactInverseEigval_spec A hA hpos hinv).2.2.2.2.1 n

/-- In finite dimensions with `0 < K` distinct eigenvalues, for `n ≥ K` the padded sequence
satisfies `λ n = λ (K - 1) + (n - K + 1)`. -/
theorem compactInverseEigval_of_finite_nonempty (hfin : A.compactInverseEigvalSet.Finite)
    (hne : A.compactInverseEigvalSet.Nonempty) {n : ℕ}
    (hn : A.compactInverseEigvalSet.ncard ≤ n) :
    compactInverseEigval A hA hpos hinv n =
      compactInverseEigval A hA hpos hinv (A.compactInverseEigvalSet.ncard - 1) +
        ((n - A.compactInverseEigvalSet.ncard + 1 : ℕ) : ℝ) := by
  have hKlt : A.compactInverseEigvalSet.ncard - 1 < A.compactInverseEigvalSet.ncard :=
    Nat.sub_lt ((Set.ncard_pos hfin).mpr hne) one_pos
  have hlast : compactInverseEigval A hA hpos hinv (A.compactInverseEigvalSet.ncard - 1) =
      sSup A.compactInverseEigvalSet := by
    refine le_antisymm (le_csSup hfin.bddAbove
        ((compactInverseEigval_mem_set_iff A hA hpos hinv _).mpr (Or.inr hKlt)))
      (csSup_le hne fun r hr ↦ ?_)
    obtain ⟨m, rfl⟩ := compactInverseEigvalSet_subset_range A hA hpos hinv hr
    have hm : m < A.compactInverseEigvalSet.ncard :=
      ((compactInverseEigval_mem_set_iff A hA hpos hinv m).mp hr).resolve_left hfin.not_infinite
    exact compactInverseEigval_mono A hA hpos hinv (Nat.le_sub_one_of_lt hm)
  rw [(compactInverseEigval_spec A hA hpos hinv).2.2.2.2.2.1 n hfin hne hn, hlast]

private abbrev eigSpace (n : ℕ) : Submodule 𝕜 X :=
  eigenspace ((-A.resolvent 0 : X →L[𝕜] X) : Module.End 𝕜 X)
    (((compactInverseEigval A hA hpos hinv n)⁻¹ : ℝ) : 𝕜)

private lemma eigSpace_complete (n : ℕ) : CompleteSpace (eigSpace A hA hpos hinv n) :=
  (ContinuousLinearMap.isClosed_eigenspace (-A.resolvent 0) _).completeSpace_coe

private lemma eigProj_eq_starProj (n : ℕ) [(eigSpace A hA hpos hinv n).HasOrthogonalProjection] :
    compactInverseEigProj A hA hpos hinv n = (eigSpace A hA hpos hinv n).starProjection := rfl

private lemma mem_eigSpace_iff {n : ℕ} {y : X} :
    y ∈ eigSpace A hA hpos hinv n ↔
      ∃ hy : y ∈ A.domain, A ⟨y, hy⟩ = (compactInverseEigval A hA hpos hinv n : 𝕜) • y :=
  mem_eigenspace_neg_resolvent_zero_iff hinv.zero_mem_resolventSet
    (compactInverseEigval_ne_zero A hA hpos hinv n) y

/-- Each spectral projection `compactInverseEigProj ... n` is self-adjoint. -/
theorem isSelfAdjoint_compactInverseEigProj (n : ℕ) :
    IsSelfAdjoint (compactInverseEigProj A hA hpos hinv n) := by
  have hc := eigSpace_complete A hA hpos hinv n
  rw [eigProj_eq_starProj A hA hpos hinv n]
  exact isSelfAdjoint_starProjection _

theorem inner_compactInverseEigProj_left (n : ℕ) (x y : X) :
    ⟪compactInverseEigProj A hA hpos hinv n x, y⟫_𝕜 =
      ⟪x, compactInverseEigProj A hA hpos hinv n y⟫_𝕜 := by
  have hc := eigSpace_complete A hA hpos hinv n
  rw [eigProj_eq_starProj A hA hpos hinv n]
  exact Submodule.inner_starProjection_left_eq_right _ x y

theorem inner_compactInverseEigProj_right (n : ℕ) (x y : X) :
    ⟪x, compactInverseEigProj A hA hpos hinv n y⟫_𝕜 =
      ⟪compactInverseEigProj A hA hpos hinv n x, y⟫_𝕜 :=
  (inner_compactInverseEigProj_left A hA hpos hinv n x y).symm

private lemma orthogonalFamily_eigSpace :
    OrthogonalFamily 𝕜 (fun n ↦ eigSpace A hA hpos hinv n)
      fun n ↦ (eigSpace A hA hpos hinv n).subtypeₗᵢ := by
  intro n m hnm
  have hT_sym : ((-A.resolvent 0 : X →L[𝕜] X) : X →ₗ[𝕜] X).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_neg_resolvent_zero hA hinv.zero_mem_resolventSet)
  have hne : (((compactInverseEigval A hA hpos hinv n)⁻¹ : ℝ) : 𝕜) ≠
      (((compactInverseEigval A hA hpos hinv m)⁻¹ : ℝ) : 𝕜) := fun h ↦
    hnm (compactInverseEigval_injective A hA hpos hinv (inv_inj.mp (RCLike.ofReal_inj.mp h)))
  exact hT_sym.orthogonalFamily_eigenspaces hne

/-- The spectral projections satisfy `P n * P m = if n = m then P n else 0`. -/
theorem compactInverseEigProj_mul (n m : ℕ) :
    compactInverseEigProj A hA hpos hinv n * compactInverseEigProj A hA hpos hinv m =
      if n = m then compactInverseEigProj A hA hpos hinv n else 0 := by
  have hcn := eigSpace_complete A hA hpos hinv n
  have hcm := eigSpace_complete A hA hpos hinv m
  rw [eigProj_eq_starProj A hA hpos hinv n, eigProj_eq_starProj A hA hpos hinv m]
  by_cases hnm : n = m
  · subst hnm; rw [ite_eq_left rfl]
    exact (eigSpace A hA hpos hinv n).isIdempotentElem_starProjection.eq
  · rw [ite_eq_right hnm, ContinuousLinearMap.mul_def]
    exact Submodule.IsOrtho.starProjection_comp_starProjection fun x hx y hy ↦
      inner_eq_zero_symm.mp (orthogonalFamily_eigSpace A hA hpos hinv hnm ⟨x, hx⟩ ⟨y, hy⟩)

/-- Idempotence of each spectral projection `compactInverseEigProj ... n`. -/
@[simp]
theorem compactInverseEigProj_mul_self (n : ℕ) :
    compactInverseEigProj A hA hpos hinv n * compactInverseEigProj A hA hpos hinv n =
      compactInverseEigProj A hA hpos hinv n := by
  rw [compactInverseEigProj_mul, ite_eq_left rfl]

/-- Distinct spectral projections have zero product. -/
theorem compactInverseEigProj_mul_of_ne {n m : ℕ} (hnm : n ≠ m) :
    compactInverseEigProj A hA hpos hinv n * compactInverseEigProj A hA hpos hinv m = 0 := by
  rw [compactInverseEigProj_mul, ite_eq_right hnm]

@[simp]
theorem compactInverseEigProj_apply_compactInverseEigProj (n : ℕ) (x : X) :
    compactInverseEigProj A hA hpos hinv n (compactInverseEigProj A hA hpos hinv n x) =
      compactInverseEigProj A hA hpos hinv n x := by
  change (compactInverseEigProj A hA hpos hinv n * compactInverseEigProj A hA hpos hinv n) x = _
  rw [compactInverseEigProj_mul_self]

/-- Distinct spectral projections annihilate one another pointwise. -/
theorem compactInverseEigProj_apply_of_ne {n m : ℕ} (hnm : n ≠ m) (x : X) :
    compactInverseEigProj A hA hpos hinv n (compactInverseEigProj A hA hpos hinv m x) = 0 := by
  change (compactInverseEigProj A hA hpos hinv n * compactInverseEigProj A hA hpos hinv m) x = 0
  rw [compactInverseEigProj_mul_of_ne A hA hpos hinv hnm, _root_.zero_apply]

/-- Distinct spectral projections have orthogonal ranges. -/
theorem inner_compactInverseEigProj_apply_of_ne {n m : ℕ} (hnm : n ≠ m) (x y : X) :
    ⟪compactInverseEigProj A hA hpos hinv n x, compactInverseEigProj A hA hpos hinv m y⟫_𝕜 = 0 := by
  rw [inner_compactInverseEigProj_left, compactInverseEigProj_apply_of_ne A hA hpos hinv hnm,
    inner_zero_right]

/-- Operator-norm bound `‖compactInverseEigProj A hA hpos hinv n‖ ≤ 1`. -/
theorem norm_compactInverseEigProj_le (n : ℕ) :
    ‖compactInverseEigProj A hA hpos hinv n‖ ≤ 1 := by
  have hc := eigSpace_complete A hA hpos hinv n
  rw [eigProj_eq_starProj A hA hpos hinv n]
  exact (eigSpace A hA hpos hinv n).starProjection_norm_le

/-- Pointwise norm bound `‖compactInverseEigProj A hA hpos hinv n a‖ ≤ ‖a‖`. -/
theorem norm_compactInverseEigProj_apply_le (n : ℕ) (a : X) :
    ‖compactInverseEigProj A hA hpos hinv n a‖ ≤ ‖a‖ := by
  have hc := eigSpace_complete A hA hpos hinv n
  rw [eigProj_eq_starProj A hA hpos hinv n]
  exact (eigSpace A hA hpos hinv n).norm_starProjection_apply_le a

private lemma compactInverseEigProj_apply_mem_eigSpace (n : ℕ) (a : X) :
    compactInverseEigProj A hA hpos hinv n a ∈ eigSpace A hA hpos hinv n := by
  have hc := eigSpace_complete A hA hpos hinv n
  rw [eigProj_eq_starProj A hA hpos hinv n]
  exact Submodule.starProjection_apply_mem _ a

/-- Every projected vector `compactInverseEigProj A hA hpos hinv n a` lies in `A.domain`. -/
theorem compactInverseEigProj_mem_domain (n : ℕ) (a : X) :
    compactInverseEigProj A hA hpos hinv n a ∈ A.domain :=
  ((mem_eigSpace_iff A hA hpos hinv).mp
    (compactInverseEigProj_apply_mem_eigSpace A hA hpos hinv n a)).choose

/-- `compactInverseEigProj ... n a` is an eigenvector of `A` with eigenvalue
`compactInverseEigval ... n`. -/
theorem apply_compactInverseEigProj (n : ℕ) (a : X) :
    A ⟨compactInverseEigProj A hA hpos hinv n a,
        compactInverseEigProj_mem_domain A hA hpos hinv n a⟩ =
      (compactInverseEigval A hA hpos hinv n : 𝕜) •
        compactInverseEigProj A hA hpos hinv n a :=
  ((mem_eigSpace_iff A hA hpos hinv).mp
    (compactInverseEigProj_apply_mem_eigSpace A hA hpos hinv n a)).choose_spec

/-- Fixed-point characterization of the range of `compactInverseEigProj ... n`. -/
theorem compactInverseEigProj_apply_eq_self_iff (n : ℕ) (y : X) :
    compactInverseEigProj A hA hpos hinv n y = y ↔
      ∃ hy : y ∈ A.domain, A ⟨y, hy⟩ = (compactInverseEigval A hA hpos hinv n : 𝕜) • y := by
  have hc := eigSpace_complete A hA hpos hinv n
  rw [eigProj_eq_starProj A hA hpos hinv n, Submodule.starProjection_eq_self_iff,
    mem_eigSpace_iff A hA hpos hinv]

/-- Range characterization of `compactInverseEigProj ... n` as the `λₙ`-eigenspace of `A`. -/
theorem mem_range_compactInverseEigProj_iff (n : ℕ) (y : X) :
    y ∈ LinearMap.range (compactInverseEigProj A hA hpos hinv n : X →ₗ[𝕜] X) ↔
      ∃ hy : y ∈ A.domain, A ⟨y, hy⟩ = (compactInverseEigval A hA hpos hinv n : 𝕜) • y := by
  have hc := eigSpace_complete A hA hpos hinv n
  change y ∈ (compactInverseEigProj A hA hpos hinv n).range ↔ _
  rw [eigProj_eq_starProj A hA hpos hinv n, Submodule.range_starProjection,
    mem_eigSpace_iff A hA hpos hinv]

include hA hpos hinv in
private lemma exists_hilbertBasis_eigenvector_neg_resolvent_zero :
    ∃ (s : Set X) (b : HilbertBasis s 𝕜 X) (κ : s → ℝ),
      (∀ j, 0 < κ j) ∧ (∀ j, ∃ hj : b j ∈ A.domain, A ⟨b j, hj⟩ = (κ j : 𝕜) • b j) := by
  let T : X →L[𝕜] X := -A.resolvent 0
  have hT_sym : (T : X →ₗ[𝕜] X).IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_neg_resolvent_zero hA hinv.zero_mem_resolventSet)
  obtain ⟨s, b, nu, hb, hnu, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      hinv.isCompactOperator_resolvent_zero.neg hT_sym
      (ker_neg_resolvent_zero hinv.zero_mem_resolventSet)
  have hreal (j : s) : ((RCLike.re (nu j) : ℝ) : 𝕜) = nu j := by
    rw [← RCLike.conj_eq_iff_re]
    exact hT_sym.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector (hev j))
  have hμne (j : s) : RCLike.re (nu j) ≠ 0 := fun h0 ↦
    hnu j (by rw [← hreal j, h0, RCLike.ofReal_zero])
  have hTeig (j : s) : T (b j) = ((RCLike.re (nu j) : ℝ) : 𝕜) • b j := by
    rw [hreal j, congrFun hb j]; exact (hev j).apply_eq_smul
  have hAeig (j : s) : ∃ hj : b j ∈ A.domain,
      A ⟨b j, hj⟩ = (((RCLike.re (nu j))⁻¹ : ℝ) : 𝕜) • b j :=
    (mem_eigenspace_neg_resolvent_zero_iff hinv.zero_mem_resolventSet
      (inv_ne_zero (hμne j)) (b j)).mp (by rw [mem_eigenspace_iff, inv_inv]; exact hTeig j)
  exact ⟨s, b, fun j ↦ (RCLike.re (nu j))⁻¹, fun j ↦ by
    obtain ⟨hj, hAj⟩ := hAeig j
    exact mem_compactInverseEigvalSet_pos hpos ⟨⟨b j, hj⟩, b.orthonormal.ne_zero j, hAj⟩, hAeig⟩

private lemma iSup_eigSpace_topologicalClosure_eq_top :
    ⊤ ≤ (⨆ n, eigSpace A hA hpos hinv n).topologicalClosure := by
  obtain ⟨s, b, κ, _, hAeig⟩ := exists_hilbertBasis_eigenvector_neg_resolvent_zero A hA hpos hinv
  have hle : Submodule.span 𝕜 (Set.range b) ≤ ⨆ n, eigSpace A hA hpos hinv n := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨hj, hAj⟩ := hAeig j
    obtain ⟨n, hn⟩ := compactInverseEigvalSet_subset_range A hA hpos hinv
      ⟨⟨b j, hj⟩, b.orthonormal.ne_zero j, hAj⟩
    exact Submodule.mem_iSup_of_mem n ((mem_eigSpace_iff A hA hpos hinv).mpr ⟨hj, hn ▸ hAj⟩)
  exact b.dense_span.symm.trans_le (Submodule.topologicalClosure_mono hle)

private lemma isHilbertSum_eigSpace :
    IsHilbertSum 𝕜 (fun n ↦ eigSpace A hA hpos hinv n)
      fun n ↦ (eigSpace A hA hpos hinv n).subtypeₗᵢ := by
  have hc : ∀ n, CompleteSpace (eigSpace A hA hpos hinv n) := eigSpace_complete A hA hpos hinv
  exact IsHilbertSum.mkInternal _ (orthogonalFamily_eigSpace A hA hpos hinv)
    (iSup_eigSpace_topologicalClosure_eq_top A hA hpos hinv)

private lemma linearIsometryEquiv_apply_eq_eigProj (a : X) (n : ℕ) :
    ((isHilbertSum_eigSpace A hA hpos hinv).linearIsometryEquiv a n : X) =
      compactInverseEigProj A hA hpos hinv n a := by
  let e := (isHilbertSum_eigSpace A hA hpos hinv).linearIsometryEquiv
  have hsum0 := (isHilbertSum_eigSpace A hA hpos hinv).hasSum_linearIsometryEquiv_symm (e a)
  have hsym : (isHilbertSum_eigSpace A hA hpos hinv).linearIsometryEquiv.symm (e a) = a :=
    e.symm_apply_apply a
  rw [hsym] at hsum0
  have hsum : HasSum (fun m ↦ (e a m : X)) a := by
    simpa only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype] using hsum0
  have hproj := (compactInverseEigProj A hA hpos hinv n).hasSum hsum
  have hself : compactInverseEigProj A hA hpos hinv n (e a n : X) = (e a n : X) := by
    have hc := eigSpace_complete A hA hpos hinv n
    rw [eigProj_eq_starProj A hA hpos hinv n, Submodule.starProjection_eq_self_iff]; exact
        (e a n).property
  have hsingle : HasSum (fun m ↦ compactInverseEigProj A hA hpos hinv n (e a m : X))
      (e a n : X) := by
    rw [← hself]
    refine hasSum_single n (fun m hm ↦ ?_)
    have hc := eigSpace_complete A hA hpos hinv n
    rw [eigProj_eq_starProj A hA hpos hinv n, Submodule.starProjection_apply_eq_zero_iff]
    exact fun w hw ↦
      orthogonalFamily_eigSpace A hA hpos hinv hm.symm ⟨w, hw⟩ ⟨(e a m : X), (e a m).property⟩
  exact hsingle.unique hproj

/-- **Eigenprojection expansion.** For every `a : X`, the series of orthogonal eigenprojections
`∑' n, compactInverseEigProj A hA hpos hinv n a` converges unconditionally to `a`. -/
theorem hasSum_compactInverseEigProj (a : X) :
    HasSum (fun n ↦ compactInverseEigProj A hA hpos hinv n a) a := by
  let e := (isHilbertSum_eigSpace A hA hpos hinv).linearIsometryEquiv
  have hsum0 := (isHilbertSum_eigSpace A hA hpos hinv).hasSum_linearIsometryEquiv_symm (e a)
  have hsym : (isHilbertSum_eigSpace A hA hpos hinv).linearIsometryEquiv.symm (e a) = a :=
    e.symm_apply_apply a
  rw [hsym] at hsum0
  have hterm (n : ℕ) :
      ((eigSpace A hA hpos hinv n).subtypeₗᵢ (e a n) : X) =
        compactInverseEigProj A hA hpos hinv n a :=
    linearIsometryEquiv_apply_eq_eigProj A hA hpos hinv a n
  simpa only [hterm] using hsum0

/-- Unconditional sum identity `∑' n, compactInverseEigProj A hA hpos hinv n a = a`. -/
theorem tsum_compactInverseEigProj (a : X) :
    ∑' n, compactInverseEigProj A hA hpos hinv n a = a :=
  (hasSum_compactInverseEigProj A hA hpos hinv a).tsum_eq

/-- **Parseval identity for orthogonal eigenprojections.** For every `a : X`, the squared norms
`‖compactInverseEigProj A hA hpos hinv n a‖ ^ 2` sum to `‖a‖ ^ 2`. -/
theorem hasSum_norm_sq_compactInverseEigProj (a : X) :
    HasSum (fun n ↦ ‖compactInverseEigProj A hA hpos hinv n a‖ ^ 2) (‖a‖ ^ 2) := by
  let e := (isHilbertSum_eigSpace A hA hpos hinv).linearIsometryEquiv
  have hlp : HasSum (fun n ↦ ‖e a n‖ ^ 2) (‖a‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, e.norm_map] using
      lp.hasSum_norm (p := 2) (by norm_num) (e a)
  have hterm (n : ℕ) : ‖e a n‖ ^ 2 = ‖compactInverseEigProj A hA hpos hinv n a‖ ^ 2 := by
    have hcoe : ‖e a n‖ = ‖(e a n : X)‖ := rfl
    rw [hcoe, linearIsometryEquiv_apply_eq_eigProj A hA hpos hinv a n]
  simpa only [hterm] using hlp

/-- Summability of the squared eigenprojection norms `‖compactInverseEigProj ... n a‖ ^ 2`. -/
theorem summable_norm_sq_compactInverseEigProj (a : X) :
    Summable (fun n ↦ ‖compactInverseEigProj A hA hpos hinv n a‖ ^ 2) :=
  (hasSum_norm_sq_compactInverseEigProj A hA hpos hinv a).summable

/-- Parseval series equality `∑' n, ‖compactInverseEigProj A hA hpos hinv n a‖ ^ 2 = ‖a‖ ^ 2`. -/
theorem tsum_norm_sq_compactInverseEigProj (a : X) :
    ∑' n, ‖compactInverseEigProj A hA hpos hinv n a‖ ^ 2 = ‖a‖ ^ 2 :=
  (hasSum_norm_sq_compactInverseEigProj A hA hpos hinv a).tsum_eq

/-- On `A.domain`, `compactInverseEigProj ... n` intertwines `A` with scalar multiplication by
`compactInverseEigval ... n`. -/
theorem compactInverseEigProj_apply (n : ℕ) (x : A.domain) :
    compactInverseEigProj A hA hpos hinv n (A x) =
      (compactInverseEigval A hA hpos hinv n : 𝕜) •
        compactInverseEigProj A hA hpos hinv n (x : X) := by
  refine ext_inner_left 𝕜 fun y ↦ ?_
  calc ⟪y, compactInverseEigProj A hA hpos hinv n (A x)⟫_𝕜
      = ⟪compactInverseEigProj A hA hpos hinv n y, A x⟫_𝕜 :=
          inner_compactInverseEigProj_right A hA hpos hinv n y (A x)
    _ = ⟪A ⟨compactInverseEigProj A hA hpos hinv n y,
            compactInverseEigProj_mem_domain A hA hpos hinv n y⟩, (x : X)⟫_𝕜 :=
          (hA.isFormalAdjoint ⟨compactInverseEigProj A hA hpos hinv n y,
            compactInverseEigProj_mem_domain A hA hpos hinv n y⟩ x).symm
    _ = (compactInverseEigval A hA hpos hinv n : 𝕜) *
          ⟪compactInverseEigProj A hA hpos hinv n y, (x : X)⟫_𝕜 := by
          rw [apply_compactInverseEigProj, inner_smul_left, RCLike.conj_ofReal]
    _ = ⟪y, (compactInverseEigval A hA hpos hinv n : 𝕜) •
            compactInverseEigProj A hA hpos hinv n (x : X)⟫_𝕜 := by
          rw [inner_smul_right, inner_compactInverseEigProj_right]

/-- Spectral eigenexpansion of `A x` for `x : A.domain`. -/
theorem hasSum_smul_compactInverseEigProj_apply (x : A.domain) :
    HasSum (fun n ↦ (compactInverseEigval A hA hpos hinv n : 𝕜) •
      compactInverseEigProj A hA hpos hinv n (x : X)) (A x) := by
  simpa only [compactInverseEigProj_apply] using hasSum_compactInverseEigProj A hA hpos hinv (A x)

/-- Spectral series equality `∑' n, λₙ • Pₙ x = A x` for `x : A.domain`. -/
theorem tsum_smul_compactInverseEigProj_apply (x : A.domain) :
    ∑' n, (compactInverseEigval A hA hpos hinv n : 𝕜) •
      compactInverseEigProj A hA hpos hinv n (x : X) = A x :=
  (hasSum_smul_compactInverseEigProj_apply A hA hpos hinv x).tsum_eq

private lemma norm_smul_eigProj_sq (n : ℕ) (x : X) :
    ‖(compactInverseEigval A hA hpos hinv n : 𝕜) •
      compactInverseEigProj A hA hpos hinv n x‖ ^ 2 =
      (compactInverseEigval A hA hpos hinv n) ^ 2 *
        ‖compactInverseEigProj A hA hpos hinv n x‖ ^ 2 := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (compactInverseEigval_pos A hA hpos hinv n),
    mul_pow]

/-- Parseval identity for `‖A x‖ ^ 2` (`x : A.domain`). -/
theorem hasSum_eigval_sq_mul_norm_sq_compactInverseEigProj (x : A.domain) :
    HasSum (fun n ↦ (compactInverseEigval A hA hpos hinv n) ^ 2 *
      ‖compactInverseEigProj A hA hpos hinv n (x : X)‖ ^ 2) (‖A x‖ ^ 2) := by
  simpa only [compactInverseEigProj_apply, norm_smul_eigProj_sq] using
    hasSum_norm_sq_compactInverseEigProj A hA hpos hinv (A x)

/-- Parseval identity `‖A x‖ ^ 2 = ∑' n, λₙ² * ‖Pₙ x‖ ^ 2` for `x : A.domain`. -/
theorem norm_sq_apply_eq_tsum_compactInverseEigProj (x : A.domain) :
    ‖A x‖ ^ 2 = ∑' n, (compactInverseEigval A hA hpos hinv n) ^ 2 *
      ‖compactInverseEigProj A hA hpos hinv n (x : X)‖ ^ 2 :=
  (hasSum_eigval_sq_mul_norm_sq_compactInverseEigProj A hA hpos hinv x).tsum_eq.symm

/-- Spectral characterization of `A.domain`: `x ∈ A.domain` iff `∑ λₙ² ‖Pₙ x‖² < ∞`. -/
theorem mem_domain_iff_summable_eigval_sq_mul_norm_sq (x : X) :
    x ∈ A.domain ↔ Summable (fun n ↦ (compactInverseEigval A hA hpos hinv n) ^ 2 *
      ‖compactInverseEigProj A hA hpos hinv n x‖ ^ 2) := by
  refine ⟨fun hx ↦ (hasSum_eigval_sq_mul_norm_sq_compactInverseEigProj A hA hpos hinv
    ⟨x, hx⟩).summable, fun hsum ↦ ?_⟩
  let T : X →L[𝕜] X := -A.resolvent 0
  have hmem_lp : Memℓp (fun n ↦ (compactInverseEigval A hA hpos hinv n : 𝕜) •
      (⟨compactInverseEigProj A hA hpos hinv n x,
        compactInverseEigProj_apply_mem_eigSpace A hA hpos hinv n x⟩ :
        eigSpace A hA hpos hinv n)) 2 := by
    refine memℓp_gen ?_
    have hsum' : Summable (fun n ↦ ‖(compactInverseEigval A hA hpos hinv n : 𝕜) •
        (⟨compactInverseEigProj A hA hpos hinv n x,
          compactInverseEigProj_apply_mem_eigSpace A hA hpos hinv n x⟩ :
          eigSpace A hA hpos hinv n)‖ ^ 2) := by
      have hterm (n : ℕ) :
          ‖(compactInverseEigval A hA hpos hinv n : 𝕜) •
            (⟨compactInverseEigProj A hA hpos hinv n x,
              compactInverseEigProj_apply_mem_eigSpace A hA hpos hinv n x⟩ :
              eigSpace A hA hpos hinv n)‖ ^ 2 =
            (compactInverseEigval A hA hpos hinv n) ^ 2 *
              ‖compactInverseEigProj A hA hpos hinv n x‖ ^ 2 := by
        rw [norm_smul, RCLike.norm_ofReal,
          abs_of_pos (compactInverseEigval_pos A hA hpos hinv n), mul_pow]
        rfl
      simpa only [hterm] using hsum
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum'
  let w : lp (fun n ↦ eigSpace A hA hpos hinv n) 2 := ⟨_, hmem_lp⟩
  let y : X := (isHilbertSum_eigSpace A hA hpos hinv).linearIsometryEquiv.symm w
  have hsum_Ty : HasSum (fun n ↦ T ((compactInverseEigval A hA hpos hinv n : 𝕜) •
      compactInverseEigProj A hA hpos hinv n x)) (T y) :=
    T.hasSum ((isHilbertSum_eigSpace A hA hpos hinv).hasSum_linearIsometryEquiv_symm w)
  have hTeq (n : ℕ) : T ((compactInverseEigval A hA hpos hinv n : 𝕜) •
      compactInverseEigProj A hA hpos hinv n x) = compactInverseEigProj A hA hpos hinv n x := by
    have heig : T (compactInverseEigProj A hA hpos hinv n x) =
        (((compactInverseEigval A hA hpos hinv n)⁻¹ : ℝ) : 𝕜) •
          compactInverseEigProj A hA hpos hinv n x :=
      mem_eigenspace_iff.mp (compactInverseEigProj_apply_mem_eigSpace A hA hpos hinv n x)
    have hne : (compactInverseEigval A hA hpos hinv n : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (compactInverseEigval_ne_zero A hA hpos hinv n)
    rw [T.map_smul, heig, smul_smul, RCLike.ofReal_inv, mul_inv_cancel₀ hne, one_smul]
  simp_rw [hTeq] at hsum_Ty
  rw [(hasSum_compactInverseEigProj A hA hpos hinv x).unique hsum_Ty]
  exact neg_resolvent_zero_mem_domain hinv.zero_mem_resolventSet y

/-- On `A.domainPow 2`, `compactInverseEigProj ... n` intertwines `A²` with scalar multiplication
by `(compactInverseEigval ... n) ^ 2`. -/
theorem compactInverseEigProj_apply_apply (n : ℕ) (x : A.domain) (hx₂ : A x ∈ A.domain) :
    compactInverseEigProj A hA hpos hinv n (A ⟨A x, hx₂⟩) =
      ((compactInverseEigval A hA hpos hinv n) ^ 2 : 𝕜) •
        compactInverseEigProj A hA hpos hinv n (x : X) := by
  rw [compactInverseEigProj_apply A hA hpos hinv n ⟨A x, hx₂⟩,
    compactInverseEigProj_apply A hA hpos hinv n x, smul_smul, ← sq]

/-- Spectral eigenexpansion of `A² x` for `x ∈ A.domainPow 2`. -/
theorem hasSum_sq_smul_compactInverseEigProj_apply (x : A.domain) (hx₂ : A x ∈ A.domain) :
    HasSum (fun n ↦ ((compactInverseEigval A hA hpos hinv n) ^ 2 : 𝕜) •
      compactInverseEigProj A hA hpos hinv n (x : X)) (A ⟨A x, hx₂⟩) := by
  simpa only [compactInverseEigProj_apply_apply A hA hpos hinv _ x hx₂] using
    hasSum_compactInverseEigProj A hA hpos hinv (A ⟨A x, hx₂⟩)

private lemma norm_sq_smul_eigProj_sq (n : ℕ) (x : X) :
    ‖((compactInverseEigval A hA hpos hinv n) ^ 2 : 𝕜) •
      compactInverseEigProj A hA hpos hinv n x‖ ^ 2 =
      (compactInverseEigval A hA hpos hinv n) ^ 4 *
        ‖compactInverseEigProj A hA hpos hinv n x‖ ^ 2 := by
  have heig : ((compactInverseEigval A hA hpos hinv n) ^ 2 : 𝕜) =
      (((compactInverseEigval A hA hpos hinv n) ^ 2 : ℝ) : 𝕜) := by push_cast; rfl
  rw [heig, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg (compactInverseEigval A hA hpos hinv n)), mul_pow]
  ring

/-- Parseval identity for `‖A² x‖ ^ 2` (`x ∈ A.domainPow 2`). -/
theorem hasSum_eigval_pow_four_mul_norm_sq_compactInverseEigProj (x : A.domain)
    (hx₂ : A x ∈ A.domain) :
    HasSum (fun n ↦ (compactInverseEigval A hA hpos hinv n) ^ 4 *
      ‖compactInverseEigProj A hA hpos hinv n (x : X)‖ ^ 2) (‖A ⟨A x, hx₂⟩‖ ^ 2) := by
  simpa only [compactInverseEigProj_apply_apply A hA hpos hinv _ x hx₂,
    norm_sq_smul_eigProj_sq] using
    hasSum_norm_sq_compactInverseEigProj A hA hpos hinv (A ⟨A x, hx₂⟩)

/-- Parseval identity `‖A² x‖ ^ 2 = ∑' n, λₙ⁴ * ‖Pₙ x‖ ^ 2` for `x ∈ A.domainPow 2`. -/
theorem norm_sq_apply_apply_eq_tsum_compactInverseEigProj (x : A.domain) (hx₂ : A x ∈ A.domain) :
    ‖A ⟨A x, hx₂⟩‖ ^ 2 = ∑' n, (compactInverseEigval A hA hpos hinv n) ^ 4 *
      ‖compactInverseEigProj A hA hpos hinv n (x : X)‖ ^ 2 :=
  (hasSum_eigval_pow_four_mul_norm_sq_compactInverseEigProj A hA hpos hinv x hx₂).tsum_eq.symm

/-- Spectral characterization of `A.domainPow 2`: `x ∈ A.domainPow 2` iff
`∑ λₙ⁴ ‖Pₙ x‖² < ∞`. -/
theorem mem_domainPow_two_iff_summable_eigval_pow_four (x : X) :
    x ∈ A.domainPow 2 ↔ Summable (fun n ↦ (compactInverseEigval A hA hpos hinv n) ^ 4 *
      ‖compactInverseEigProj A hA hpos hinv n x‖ ^ 2) := by
  rw [mem_domainPow_succ, domainPow_one]
  refine ⟨fun ⟨hx, hx₂⟩ ↦ (hasSum_eigval_pow_four_mul_norm_sq_compactInverseEigProj A hA hpos hinv
    ⟨x, hx⟩ hx₂).summable, fun hsum4 ↦ ?_⟩
  have h0pos := compactInverseEigval_pos A hA hpos hinv 0
  have hsum2 : Summable (fun n ↦ (compactInverseEigval A hA hpos hinv n) ^ 2 *
      ‖compactInverseEigProj A hA hpos hinv n x‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (hsum4.mul_left ((compactInverseEigval A hA hpos hinv 0)⁻¹ ^ 2))
    have h1 : 1 ≤ (compactInverseEigval A hA hpos hinv 0)⁻¹ *
        compactInverseEigval A hA hpos hinv n := by
      rw [← div_eq_inv_mul, one_le_div h0pos]
      exact compactInverseEigval_mono A hA hpos hinv (Nat.zero_le n)
    have hsq : 1 ≤ (compactInverseEigval A hA hpos hinv 0)⁻¹ ^ 2 *
        (compactInverseEigval A hA hpos hinv n) ^ 2 := by
      simpa only [one_pow, mul_pow] using pow_le_pow_left₀ zero_le_one h1 2
    calc (compactInverseEigval A hA hpos hinv n) ^ 2 *
          ‖compactInverseEigProj A hA hpos hinv n x‖ ^ 2
        ≤ ((compactInverseEigval A hA hpos hinv 0)⁻¹ ^ 2 *
            (compactInverseEigval A hA hpos hinv n) ^ 2) *
            ((compactInverseEigval A hA hpos hinv n) ^ 2 *
              ‖compactInverseEigProj A hA hpos hinv n x‖ ^ 2) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (compactInverseEigval A hA hpos hinv 0)⁻¹ ^ 2 *
            ((compactInverseEigval A hA hpos hinv n) ^ 4 *
              ‖compactInverseEigProj A hA hpos hinv n x‖ ^ 2) := by ring
  have hx := (mem_domain_iff_summable_eigval_sq_mul_norm_sq A hA hpos hinv x).mpr hsum2
  refine ⟨hx, (mem_domain_iff_summable_eigval_sq_mul_norm_sq A hA hpos hinv _).mpr ?_⟩
  simpa only [compactInverseEigProj_apply, norm_smul_eigProj_sq, ← mul_assoc, ← pow_add] using hsum4

/-- In infinite dimensions, every spectral projection `compactInverseEigProj ... n` is nonzero,
so every `compactInverseEigval ... n` is a genuine eigenvalue of `A`. -/
theorem compactInverseEigProj_ne_zero_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional 𝕜 X) (n : ℕ) :
    compactInverseEigProj A hA hpos hinv n ≠ 0 := by
  have hSinf : A.compactInverseEigvalSet.Infinite := by
    intro hSfin
    let M : Submodule 𝕜 X := ⨆ r : A.compactInverseEigvalSet,
      eigenspace ((-A.resolvent 0 : X →L[𝕜] X) : Module.End 𝕜 X) ((r.val⁻¹ : ℝ) : 𝕜)
    have : ∀ r : A.compactInverseEigvalSet, FiniteDimensional 𝕜
        (eigenspace ((-A.resolvent 0 : X →L[𝕜] X) : Module.End 𝕜 X) ((r.val⁻¹ : ℝ) : 𝕜)) :=
      fun r ↦ ContinuousLinearMap.finite_dimensional_eigenspace
        hinv.isCompactOperator_resolvent_zero.neg _ (RCLike.ofReal_ne_zero.mpr
          (inv_ne_zero (mem_compactInverseEigvalSet_pos hpos r.property).ne'))
    have : Finite A.compactInverseEigvalSet := hSfin
    have hM_fin : FiniteDimensional 𝕜 M := inferInstance
    have hM_closed : _root_.IsClosed (M : Set X) := M.isClosed_of_finiteDimensional
    have hle : ⨆ m, eigSpace A hA hpos hinv m ≤ M := iSup_le fun m ↦ by
      by_cases hm : compactInverseEigval A hA hpos hinv m ∈ A.compactInverseEigvalSet
      · exact le_iSup (fun r : A.compactInverseEigvalSet ↦
          eigenspace ((-A.resolvent 0 : X →L[𝕜] X) : Module.End 𝕜 X) ((r.val⁻¹ : ℝ) : 𝕜)) ⟨_, hm⟩
      · have hbot : eigSpace A hA hpos hinv m = ⊥ := by_contra fun hne ↦
          hm ((mem_compactInverseEigvalSet_iff_eigenspace_ne_bot hpos
            hinv.zero_mem_resolventSet _).mpr ⟨compactInverseEigval_pos A hA hpos hinv m, hne⟩)
        exact hbot ▸ bot_le
    have hM_top : M = ⊤ := top_le_iff.mp
      ((iSup_eigSpace_topologicalClosure_eq_top A hA hpos hinv).trans
        (Submodule.topologicalClosure_minimal _ hle hM_closed))
    rw [hM_top] at hM_fin
    exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := X)))
  have hne_bot : eigSpace A hA hpos hinv n ≠ ⊥ :=
    ((mem_compactInverseEigvalSet_iff_eigenspace_ne_bot hpos hinv.zero_mem_resolventSet _).mp
      ((compactInverseEigval_mem_set_iff A hA hpos hinv n).mpr (Or.inl hSinf))).2
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  intro hP0
  have hc := eigSpace_complete A hA hpos hinv n
  have hPv : compactInverseEigProj A hA hpos hinv n v = v := by
    rw [eigProj_eq_starProj A hA hpos hinv n, Submodule.starProjection_eq_self_iff]; exact hv
  rw [hP0, _root_.zero_apply] at hPv
  exact hv0 hPv.symm

/-- In finite dimensions with `K = A.compactInverseEigvalSet.ncard` distinct eigenvalues,
`compactInverseEigProj ... n = 0` for all `n ≥ K`. -/
theorem compactInverseEigProj_eq_zero_of_finite (hfin : A.compactInverseEigvalSet.Finite)
    {n : ℕ} (hn : A.compactInverseEigvalSet.ncard ≤ n) :
    compactInverseEigProj A hA hpos hinv n = 0 := by
  have hnot : ¬ compactInverseEigval A hA hpos hinv n ∈ A.compactInverseEigvalSet := by
    rw [compactInverseEigval_mem_set_iff A hA hpos hinv n]
    rintro (hinf | hlt)
    · exact absurd hfin hinf
    · exact hlt.not_ge hn
  have hbot : eigSpace A hA hpos hinv n = ⊥ := by_contra fun hne ↦
    hnot ((mem_compactInverseEigvalSet_iff_eigenspace_ne_bot hpos
      hinv.zero_mem_resolventSet _).mpr ⟨compactInverseEigval_pos A hA hpos hinv n, hne⟩)
  ext x
  have hmem := compactInverseEigProj_apply_mem_eigSpace A hA hpos hinv n x
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmem

/-! ### Eigenprojection pairings and Cauchy--Schwarz eigenseries bounds -/

/-- Pairing identity `⟪ψ, λₙ • Pₙ f⟫_𝕜 = ⟪A ψ, Pₙ f⟫_𝕜` for `ψ : A.domain`. -/
theorem inner_smul_compactInverseEigProj_eq (ψ : A.domain) (f : X) (n : ℕ) :
    ⟪(ψ : X), (compactInverseEigval A hA hpos hinv n : 𝕜) •
      compactInverseEigProj A hA hpos hinv n f⟫_𝕜 =
      ⟪A ψ, compactInverseEigProj A hA hpos hinv n f⟫_𝕜 := by
  rw [← apply_compactInverseEigProj A hA hpos hinv n f]
  exact (hA.isFormalAdjoint ψ ⟨compactInverseEigProj A hA hpos hinv n f,
    compactInverseEigProj_mem_domain A hA hpos hinv n f⟩).symm

/-- Iterated pairing identity `⟪ψ, λₙ² • Pₙ f⟫_𝕜 = ⟪A² ψ, Pₙ f⟫_𝕜` for `ψ ∈ A.domainPow 2`. -/
theorem inner_sq_smul_compactInverseEigProj_eq (ψ : A.domain) (hψ₂ : A ψ ∈ A.domain) (f : X)
    (n : ℕ) :
    ⟪(ψ : X), ((compactInverseEigval A hA hpos hinv n) ^ 2 : 𝕜) •
      compactInverseEigProj A hA hpos hinv n f⟫_𝕜 =
      ⟪A ⟨A ψ, hψ₂⟩, compactInverseEigProj A hA hpos hinv n f⟫_𝕜 := by
  have heig : ((compactInverseEigval A hA hpos hinv n) ^ 2 : 𝕜) •
      compactInverseEigProj A hA hpos hinv n f =
      (compactInverseEigval A hA hpos hinv n : 𝕜) •
        ((compactInverseEigval A hA hpos hinv n : 𝕜) •
          compactInverseEigProj A hA hpos hinv n f) := by
    rw [smul_smul, ← sq]
  rw [heig, inner_smul_right, inner_smul_compactInverseEigProj_eq A hA hpos hinv ψ f n,
    ← inner_smul_right, inner_smul_compactInverseEigProj_eq A hA hpos hinv ⟨A ψ, hψ₂⟩ f n]

private lemma hasSum_cauchySchwarz_eigProj (u v : X) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ ‖u‖ * ‖v‖ ∧
      HasSum (fun n ↦ ‖compactInverseEigProj A hA hpos hinv n u‖ *
        ‖compactInverseEigProj A hA hpos hinv n v‖) C := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  exact Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg hpq (norm_nonneg u) (norm_nonneg v)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (by simpa only [Real.rpow_two] using hasSum_norm_sq_compactInverseEigProj A hA hpos hinv u)
    (by simpa only [Real.rpow_two] using hasSum_norm_sq_compactInverseEigProj A hA hpos hinv v)

private lemma norm_inner_eigProj_le (u v : X) (n : ℕ) :
    ‖⟪u, compactInverseEigProj A hA hpos hinv n v⟫_𝕜‖ ≤
      ‖compactInverseEigProj A hA hpos hinv n u‖ *
        ‖compactInverseEigProj A hA hpos hinv n v‖ := by
  calc ‖⟪u, compactInverseEigProj A hA hpos hinv n v⟫_𝕜‖
      = ‖⟪compactInverseEigProj A hA hpos hinv n u,
          compactInverseEigProj A hA hpos hinv n v⟫_𝕜‖ := by
          conv_lhs =>
            rw [← compactInverseEigProj_apply_compactInverseEigProj A hA hpos hinv n v,
              inner_compactInverseEigProj_right]
    _ ≤ ‖compactInverseEigProj A hA hpos hinv n u‖ *
          ‖compactInverseEigProj A hA hpos hinv n v‖ := norm_inner_le_norm _ _

/-- Summability of `‖⟪u, Pₙ v⟫_𝕜‖` for any `u, v : X`. -/
theorem summable_norm_inner_compactInverseEigProj (u v : X) :
    Summable (fun n ↦ ‖⟪u, compactInverseEigProj A hA hpos hinv n v⟫_𝕜‖) :=
  let ⟨_, _, _, hsum⟩ := hasSum_cauchySchwarz_eigProj A hA hpos hinv u v
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_inner_eigProj_le A hA hpos hinv u v) hsum.summable

/-- Cauchy--Schwarz eigenseries bound `∑' n, ‖⟪u, Pₙ v⟫_𝕜‖ ≤ ‖u‖ * ‖v‖`. -/
theorem tsum_norm_inner_compactInverseEigProj_le (u v : X) :
    ∑' n, ‖⟪u, compactInverseEigProj A hA hpos hinv n v⟫_𝕜‖ ≤ ‖u‖ * ‖v‖ := by
  obtain ⟨C, _, hCle, hsum⟩ := hasSum_cauchySchwarz_eigProj A hA hpos hinv u v
  refine le_trans ?_ hCle
  rw [← hsum.tsum_eq]
  exact (summable_norm_inner_compactInverseEigProj A hA hpos hinv u v).tsum_le_tsum
    (norm_inner_eigProj_le A hA hpos hinv u v) hsum.summable

/-- Summability of `‖⟪ψ, λₙ • Pₙ f⟫_𝕜‖` for `ψ : A.domain` and `f : X`. -/
theorem summable_norm_inner_smul_compactInverseEigProj (ψ : A.domain) (f : X) :
    Summable (fun n ↦ ‖⟪(ψ : X), (compactInverseEigval A hA hpos hinv n : 𝕜) •
      compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖) := by
  simpa only [inner_smul_compactInverseEigProj_eq] using
    summable_norm_inner_compactInverseEigProj A hA hpos hinv (A ψ) f

/-- Cauchy--Schwarz eigenseries bound `∑' n, ‖⟪ψ, λₙ • Pₙ f⟫_𝕜‖ ≤ ‖f‖ * ‖A ψ‖`. -/
theorem tsum_norm_inner_smul_compactInverseEigProj_le (ψ : A.domain) (f : X) :
    ∑' n, ‖⟪(ψ : X), (compactInverseEigval A hA hpos hinv n : 𝕜) •
      compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ ≤ ‖f‖ * ‖A ψ‖ := by
  simpa only [inner_smul_compactInverseEigProj_eq, mul_comm ‖f‖ ‖A ψ‖] using
    tsum_norm_inner_compactInverseEigProj_le A hA hpos hinv (A ψ) f

/-- Summability of `‖⟪A² ψ, Pₙ f⟫_𝕜‖` for `ψ ∈ A.domainPow 2` and `f : X`. -/
theorem summable_norm_inner_apply_sq_compactInverseEigProj (ψ : A.domain) (hψ₂ : A ψ ∈ A.domain)
    (f : X) :
    Summable (fun n ↦ ‖⟪A ⟨A ψ, hψ₂⟩, compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖) :=
  summable_norm_inner_compactInverseEigProj A hA hpos hinv (A ⟨A ψ, hψ₂⟩) f

/-- Cauchy--Schwarz eigenseries bound `∑' n, ‖⟪A² ψ, Pₙ f⟫_𝕜‖ ≤ ‖f‖ * ‖A² ψ‖`. -/
theorem tsum_norm_inner_apply_sq_compactInverseEigProj_le (ψ : A.domain) (hψ₂ : A ψ ∈ A.domain)
    (f : X) :
    ∑' n, ‖⟪A ⟨A ψ, hψ₂⟩, compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ ≤
      ‖f‖ * ‖A ⟨A ψ, hψ₂⟩‖ := by
  simpa only [mul_comm ‖f‖ ‖A ⟨A ψ, hψ₂⟩‖] using
    tsum_norm_inner_compactInverseEigProj_le A hA hpos hinv (A ⟨A ψ, hψ₂⟩) f

/-- Division identity `‖⟪ψ, Pₙ f⟫_𝕜‖ = ‖⟪A² ψ, Pₙ f⟫_𝕜‖ / λₙ²` for `ψ ∈ A.domainPow 2`. -/
theorem norm_inner_compactInverseEigProj_eq_div_eigval_sq (ψ : A.domain) (hψ₂ : A ψ ∈ A.domain)
    (f : X) (n : ℕ) :
    ‖⟪(ψ : X), compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ =
      ‖⟪A ⟨A ψ, hψ₂⟩, compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ /
        (compactInverseEigval A hA hpos hinv n) ^ 2 := by
  have hsq_pos : 0 < (compactInverseEigval A hA hpos hinv n) ^ 2 :=
    sq_pos_of_pos (compactInverseEigval_pos A hA hpos hinv n)
  have heq : ‖⟪A ⟨A ψ, hψ₂⟩, compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ =
      (compactInverseEigval A hA hpos hinv n) ^ 2 *
        ‖⟪(ψ : X), compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ := by
    rw [← inner_sq_smul_compactInverseEigProj_eq A hA hpos hinv ψ hψ₂ f n]
    have hcast : ((compactInverseEigval A hA hpos hinv n) ^ 2 : 𝕜) =
        (((compactInverseEigval A hA hpos hinv n) ^ 2 : ℝ) : 𝕜) := by push_cast; rfl
    rw [inner_smul_right, norm_mul, hcast, RCLike.norm_ofReal, abs_of_pos hsq_pos]
  rw [heq, mul_div_cancel_left₀ _ hsq_pos.ne']

/-- Summability of `λₙ² * ‖⟪ψ, Pₙ f⟫_𝕜‖` for `ψ ∈ A.domainPow 2` and `f : X`. -/
theorem summable_eigval_sq_mul_norm_inner_compactInverseEigProj (ψ : A.domain)
    (hψ₂ : A ψ ∈ A.domain) (f : X) :
    Summable (fun n ↦ (compactInverseEigval A hA hpos hinv n) ^ 2 *
      ‖⟪(ψ : X), compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖) := by
  have hterm : (fun n ↦ (compactInverseEigval A hA hpos hinv n) ^ 2 *
        ‖⟪(ψ : X), compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖) =
      fun n ↦ ‖⟪A ⟨A ψ, hψ₂⟩, compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ := by
    ext n; rw [norm_inner_compactInverseEigProj_eq_div_eigval_sq A hA hpos hinv ψ hψ₂ f n,
      mul_div_cancel₀ _ (sq_pos_of_pos (compactInverseEigval_pos A hA hpos hinv n)).ne']
  exact hterm ▸ summable_norm_inner_apply_sq_compactInverseEigProj A hA hpos hinv ψ hψ₂ f

/-- Second-order Cauchy--Schwarz eigenseries bound
`∑' n, λₙ² * ‖⟪ψ, Pₙ f⟫_𝕜‖ ≤ ‖f‖ * ‖A² ψ‖` for `ψ ∈ A.domainPow 2` and `f : X`. -/
theorem tsum_eigval_sq_mul_norm_inner_compactInverseEigProj_le (ψ : A.domain)
    (hψ₂ : A ψ ∈ A.domain) (f : X) :
    ∑' n, (compactInverseEigval A hA hpos hinv n) ^ 2 *
      ‖⟪(ψ : X), compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ ≤ ‖f‖ * ‖A ⟨A ψ, hψ₂⟩‖ := by
  have hterm : (fun n ↦ (compactInverseEigval A hA hpos hinv n) ^ 2 *
        ‖⟪(ψ : X), compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖) =
      fun n ↦ ‖⟪A ⟨A ψ, hψ₂⟩, compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ := by
    ext n; rw [norm_inner_compactInverseEigProj_eq_div_eigval_sq A hA hpos hinv ψ hψ₂ f n,
      mul_div_cancel₀ _ (sq_pos_of_pos (compactInverseEigval_pos A hA hpos hinv n)).ne']
  exact hterm ▸ tsum_norm_inner_apply_sq_compactInverseEigProj_le A hA hpos hinv ψ hψ₂ f

/-- Second-order decay bound
`∑' n, ‖⟪ψ, Pₙ f⟫_𝕜‖ ≤ (λ₀)⁻¹ ^ 2 * (‖f‖ * ‖A² ψ‖)` for `ψ ∈ A.domainPow 2` and `f : X`. -/
theorem tsum_norm_inner_compactInverseEigProj_le_of_mem_domainPow_two (ψ : A.domain)
    (hψ₂ : A ψ ∈ A.domain) (f : X) :
    ∑' n, ‖⟪(ψ : X), compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ ≤
      (compactInverseEigval A hA hpos hinv 0)⁻¹ ^ 2 * (‖f‖ * ‖A ⟨A ψ, hψ₂⟩‖) := by
  have h0pos := compactInverseEigval_pos A hA hpos hinv 0
  have hle (n : ℕ) :
      ‖⟪(ψ : X), compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ ≤
        (compactInverseEigval A hA hpos hinv 0)⁻¹ ^ 2 *
          ‖⟪A ⟨A ψ, hψ₂⟩, compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ := by
    rw [norm_inner_compactInverseEigProj_eq_div_eigval_sq A hA hpos hinv ψ hψ₂ f n, div_eq_inv_mul,
      ← inv_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr (compactInverseEigval_pos A hA hpos hinv n).le)
        (inv_anti₀ h0pos (compactInverseEigval_mono A hA hpos hinv (Nat.zero_le n))) 2)
      (norm_nonneg _)
  calc ∑' n, ‖⟪(ψ : X), compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖
      ≤ ∑' n, (compactInverseEigval A hA hpos hinv 0)⁻¹ ^ 2 *
          ‖⟪A ⟨A ψ, hψ₂⟩, compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ :=
          (summable_norm_inner_compactInverseEigProj A hA hpos hinv (ψ : X) f).tsum_le_tsum hle
            ((summable_norm_inner_apply_sq_compactInverseEigProj A hA hpos hinv ψ hψ₂ f).mul_left
              _)
    _ = (compactInverseEigval A hA hpos hinv 0)⁻¹ ^ 2 *
          ∑' n, ‖⟪A ⟨A ψ, hψ₂⟩, compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ := tsum_mul_left
    _ ≤ (compactInverseEigval A hA hpos hinv 0)⁻¹ ^ 2 * (‖f‖ * ‖A ⟨A ψ, hψ₂⟩‖) := by
          gcongr
          exact tsum_norm_inner_apply_sq_compactInverseEigProj_le A hA hpos hinv ψ hψ₂ f

end SpectralTheory

/-! ### Concrete non-vacuity and sharpness witnesses on `ℓ²(ℕ, ℝ)` -/

section Witnesses

/-- Domain of the unbounded harmonic multiplication operator on `ℓ²(ℕ, ℝ)`:
`{x | Summable (n ↦ ((n + 1 : ℝ) * x n) ^ 2)}`. -/
def harmonicMulDomain : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {x | Summable fun n : ℕ ↦ (((n : ℝ) + 1) * x n) ^ 2}
  zero_mem' := by simp [Set.mem_ofPred_eq]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, FunLike.coe_add, Pi.add_apply] at hx hy ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((hx.mul_left 2).add (hy.mul_left 2))
    nlinarith [sq_nonneg (((n : ℝ) + 1) * x n - ((n : ℝ) + 1) * y n)]
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hx ⊢
    have hterm : (fun n : ℕ ↦ (((n : ℝ) + 1) * (c * x n)) ^ 2) =
        fun n : ℕ ↦ c ^ 2 * (((n : ℝ) + 1) * x n) ^ 2 := by ext n; ring
    exact hterm ▸ hx.mul_left (c ^ 2)

@[simp, grind =]
theorem mem_harmonicMulDomain_iff (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    x ∈ harmonicMulDomain ↔ Summable fun n : ℕ ↦ (((n : ℝ) + 1) * x n) ^ 2 := Iff.rfl

/-- The unbounded harmonic diagonal operator `(A x) n = (n + 1) * x n` on `ℓ²(ℕ, ℝ)`. -/
def harmonicMulOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  domain := harmonicMulDomain
  toFun :=
    { toFun := fun x ↦ ⟨fun n ↦ ((n : ℝ) + 1) * x.val n, memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          (mem_harmonicMulDomain_iff x.val).mp x.property)⟩
      map_add' := fun x y ↦ by
        ext n; change ((n : ℝ) + 1) * (x.val n + y.val n) =
          ((n : ℝ) + 1) * x.val n + ((n : ℝ) + 1) * y.val n; ring
      map_smul' := fun c x ↦ by
        ext n; change ((n : ℝ) + 1) * (c * x.val n) = c * (((n : ℝ) + 1) * x.val n); ring }

@[simp]
theorem harmonicMulOp_domain : harmonicMulOp.domain = harmonicMulDomain := rfl

@[simp, grind =]
theorem harmonicMulOp_apply (x : harmonicMulOp.domain) (n : ℕ) :
    harmonicMulOp x n = ((n : ℝ) + 1) * (x : lp (fun _ : ℕ ↦ ℝ) 2) n := rfl

private def harmonicInvCLM : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) ⟨fun n ↦ ((n : ℝ) + 1)⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩; dsimp only; rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩

private lemma harmonicInvCLM_apply (y : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    harmonicInvCLM y n = ((n : ℝ) + 1)⁻¹ * y n := lp.diagonalCLM_apply _ y n

private lemma harmonicInvCLM_mem_domain (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    harmonicInvCLM y ∈ harmonicMulOp.domain := by
  rw [harmonicMulOp_domain, mem_harmonicMulDomain_iff]
  have heq : (fun n : ℕ ↦ (((n : ℝ) + 1) * harmonicInvCLM y n) ^ 2) =
      fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ≥0∞).toReal := by
    ext n; rw [harmonicInvCLM_apply, mul_inv_cancel_left₀ (by positivity),
      ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact heq ▸ (lp.memℓp y).summable (by norm_num)

private lemma apply_harmonicInvCLM (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    harmonicMulOp ⟨harmonicInvCLM y, harmonicInvCLM_mem_domain y⟩ = y := by
  ext n; rw [harmonicMulOp_apply, harmonicInvCLM_apply, mul_inv_cancel_left₀ (by positivity)]

private lemma dense_harmonicMulOp_domain :
    Dense (harmonicMulOp.domain : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro x
  refine mem_closure_of_tendsto
    ((lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top x).tendsto_sum_nat)
    (Eventually.of_forall fun N ↦ harmonicMulOp.domain.sum_mem fun n _ ↦ ?_)
  rw [harmonicMulOp_domain, mem_harmonicMulDomain_iff]
  refine summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ?_
  rw [lp.single_apply, Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hk), mul_zero,
    zero_pow two_ne_zero]

/-- `harmonicMulOp` is self-adjoint on `ℓ²(ℕ, ℝ)`. -/
theorem isSelfAdjoint_harmonicMulOp : IsSelfAdjoint harmonicMulOp := by
  have hsym : harmonicMulOp.IsFormalAdjoint harmonicMulOp := fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext n
    rw [Real.inner_apply, Real.inner_apply, harmonicMulOp_apply, harmonicMulOp_apply]; ring
  have hTsym : (harmonicInvCLM : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).IsSymmetric :=
    fun u v ↦ by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext n
      rw [Real.inner_apply, Real.inner_apply]
      change harmonicInvCLM u n * v n = u n * harmonicInvCLM v n
      rw [harmonicInvCLM_apply, harmonicInvCLM_apply]; ring
  exact isSelfAdjoint_of_isFormalAdjoint_of_rightInv dense_harmonicMulOp_domain hsym hTsym
    harmonicInvCLM_mem_domain apply_harmonicInvCLM

/-- `harmonicMulOp` is positive-definite on `ℓ²(ℕ, ℝ)`. -/
theorem isPositiveDefinite_harmonicMulOp : harmonicMulOp.IsPositiveDefinite := by
  intro x hx0
  change 0 < ⟪(x : lp (fun _ : ℕ ↦ ℝ) 2), (harmonicMulOp x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ
  have hnorm_sum : HasSum (fun n : ℕ ↦ ‖(x : lp (fun _ : ℕ ↦ ℝ) 2) n‖ ^ 2)
      (‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (p := 2) (by norm_num) (x : lp (fun _ : ℕ ↦ ℝ) 2)
  have hinner_sum : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖(x : lp (fun _ : ℕ ↦ ℝ) 2) n‖ ^ 2)
      ⟪(x : lp (fun _ : ℕ ↦ ℝ) 2), (harmonicMulOp x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ := by
    have hterm (n : ℕ) :
        ⟪(x : lp (fun _ : ℕ ↦ ℝ) 2) n, (harmonicMulOp x : lp (fun _ : ℕ ↦ ℝ) 2) n⟫_ℝ =
          ((n : ℝ) + 1) * ‖(x : lp (fun _ : ℕ ↦ ℝ) 2) n‖ ^ 2 := by
      rw [Real.inner_apply, harmonicMulOp_apply, Real.norm_eq_abs, sq_abs]; ring
    simpa only [hterm] using lp.hasSum_inner (𝕜 := ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2)
      (harmonicMulOp x : lp (fun _ : ℕ ↦ ℝ) 2)
  have hle : ‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 ≤
      ⟪(x : lp (fun _ : ℕ ↦ ℝ) 2), (harmonicMulOp x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ :=
    hasSum_le (fun n ↦ le_mul_of_one_le_left (sq_nonneg _)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])) hnorm_sum hinner_sum
  exact (pow_pos (norm_pos_iff.mpr hx0) 2).trans_le hle

/-- `harmonicMulOp` has compact inverse on `ℓ²(ℕ, ℝ)`. -/
theorem hasCompactInverse_harmonicMulOp : harmonicMulOp.HasCompactInverse := by
  have hres : IsResolventAt harmonicMulOp 0 (-harmonicInvCLM) :=
    { mem_domain := fun y ↦ by
        simpa only [_root_.neg_apply] using
          harmonicMulOp.domain.neg_mem (harmonicInvCLM_mem_domain y)
      smul_sub_apply := fun y ↦ by
        have hsub : (⟨(-harmonicInvCLM) y,
            harmonicMulOp.domain.neg_mem (harmonicInvCLM_mem_domain y)⟩ : harmonicMulOp.domain) =
            -⟨harmonicInvCLM y, harmonicInvCLM_mem_domain y⟩ := rfl
        rw [zero_smul, zero_sub, hsub, map_neg, apply_harmonicInvCLM, neg_neg]
      apply_smul_sub := fun x ↦ by
        rw [zero_smul, zero_sub, _root_.neg_apply, harmonicInvCLM.map_neg, neg_neg]
        ext n
        rw [harmonicInvCLM_apply, harmonicMulOp_apply, inv_mul_cancel_left₀ (by positivity)] }
  have hcomp : IsCompactOperator harmonicInvCLM := by
    rw [harmonicInvCLM]
    refine lp.isCompactOperator_diagonalCLM (p := 2) _ ?_
    rw [Nat.cofinite_eq_atTop]
    have hnorm : (fun n : ℕ ↦ ‖((n : ℝ) + 1)⁻¹‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      funext n; rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
    change Tendsto (fun n : ℕ ↦ ‖((n : ℝ) + 1)⁻¹‖) atTop (𝓝 0)
    exact hnorm ▸ tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨hres.mem_continuousResolventSet, ?_⟩
  rw [resolvent_eq_of_isResolventAt hres, FunLike.coe_neg]
  exact hcomp.neg

/-- `harmonicMulOp` is genuinely unbounded: `n ↦ (n + 1)⁻¹` lies outside `harmonicMulOp.domain`. -/
theorem harmonicMulOp_domain_ne_top : harmonicMulOp.domain ≠ ⊤ := by
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ ((n : ℝ) + 1)⁻¹, memℓp_gen (by
    refine ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr one_lt_two)).congr fun n ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_pow, Nat.cast_add, Nat.cast_one])⟩
  intro htop
  have hx : x ∈ harmonicMulOp.domain := htop ▸ trivial
  rw [harmonicMulOp_domain, mem_harmonicMulDomain_iff] at hx
  have h1 : (fun n : ℕ ↦ (((n : ℝ) + 1) * x n) ^ 2) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext n; change (((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) ^ 2 = 1
    rw [mul_inv_cancel₀ (by positivity), one_pow]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (h1 ▸ hx).tendsto_atTop_zero)

private lemma not_finiteDimensional_lp_nat_real : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  have horth : Orthonormal ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) :=
    ⟨fun n ↦ by rw [lp.norm_single (by norm_num), norm_one], fun m n hmn ↦ by
      dsimp only
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hmn, inner_zero_right]⟩
  have hcard : Cardinal.aleph0 ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    simpa [Cardinal.mk_nat] using horth.linearIndependent.cardinal_le_rank
  exact (not_lt_of_ge hcard) (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

/-- Sharpness counterexample on `ℓ²(ℕ, ℝ)`: the everywhere-defined identity operator is
self-adjoint and positive-definite with `0` in its resolvent set, yet fails `HasCompactInverse`. -/
theorem idPMap_lp_nat_real_sharpness_witness :
    let Iop : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
      (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).toLinearMap.toPMap ⊤
    IsSelfAdjoint Iop ∧ Iop.IsPositiveDefinite ∧ (0 : ℝ) ∈ Iop.continuousResolventSet ∧
      ¬ Iop.HasCompactInverse := by
  let Iclm := ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let Iop : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := Iclm.toLinearMap.toPMap ⊤
  have hsa : IsSelfAdjoint Iop := isSelfAdjoint_toPMap_top
    (by simpa [ContinuousLinearMap.one_def] using
      (IsSelfAdjoint.one (R := lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)))
  have hpos : Iop.IsPositiveDefinite := fun x hx0 ↦ by
    change 0 < ⟪(x : lp (fun _ : ℕ ↦ ℝ) 2), (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hx0) 2
  have hres : IsResolventAt Iop 0 (-Iclm) :=
    { mem_domain := fun _ ↦ Submodule.mem_top
      smul_sub_apply := fun y ↦ by change (0 : ℝ) • (-Iclm y) - (-Iclm y) = y; simp [Iclm]
      apply_smul_sub := fun x ↦ by
        change -Iclm ((0 : ℝ) • (x : lp (fun _ : ℕ ↦ ℝ) 2) - (x : lp (fun _ : ℕ ↦ ℝ) 2)) = _
        simp [Iclm] }
  refine ⟨hsa, hpos, hres.mem_continuousResolventSet, fun hinv ↦ ?_⟩
  have hcomp_neg := hinv.isCompactOperator_resolvent_zero
  rw [resolvent_eq_of_isResolventAt hres] at hcomp_neg
  have hcomp_id : IsCompactOperator (id : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) := by
    have hid : (id : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) =
        -((-Iclm : _ →L[ℝ] _) : _ → _) := by ext1 y; simp [Iclm]
    exact hid ▸ hcomp_neg.neg
  exact not_finiteDimensional_lp_nat_real (isCompactOperator_id_iff_finiteDimensional.mp hcomp_id)

end Witnesses

end LinearPMap

end
