/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint

import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# The Friedrichs Extension and Semibounded Essential Self-Adjointness

This module develops the Friedrichs self-adjoint extension of a densely defined semibounded
symmetric partial linear map on a Hilbert space over any `RCLike` scalar field `𝕜` (covering both
`ℝ` and `ℂ`), together with real-shift surjectivity and coercivity criteria and the Reed–Simon
equivalence characterizing essential self-adjointness of semibounded operators.

## Main declarations

* `LinearPMap.dense_domain_of_surjective_sub_smul`,
  `LinearPMap.isSelfAdjoint_of_surjective_sub_smul`: a symmetric partial linear map with a
  surjective real shift `A - μ I` is automatically densely defined and self-adjoint.
* `LinearPMap.HasLowerBound.mul_norm_le_norm_sub_smul`,
  `LinearPMap.HasLowerBound.norm_le_inv_sub_mul_norm_sub_smul`,
  `LinearPMap.HasLowerBound.isClosed_range_sub_smul`,
  `LinearPMap.HasLowerBound.surjective_sub_smul_of_denseRange`,
  `LinearPMap.forall_inner_sub_smul_eq_zero_iff`,
  `LinearPMap.denseRange_sub_smul_iff_forall_adjoint_apply_eq_smul`: coercivity, closed range,
  and orthogonal-complement / dense-range characterizations for real shifts below a lower bound.
* `LinearPMap.friedrichsExtension`, `LinearPMap.le_friedrichsExtension`,
  `LinearPMap.friedrichsExtension_le_adjoint`, `LinearPMap.friedrichsExtension_apply`,
  `LinearPMap.dense_friedrichsExtension_domain`,
  `LinearPMap.isFormalAdjoint_friedrichsExtension`,
  `LinearPMap.hasLowerBound_friedrichsExtension`,
  `LinearPMap.surjective_friedrichsExtension_sub_smul`,
  `LinearPMap.isSelfAdjoint_friedrichsExtension`,
  `LinearPMap.friedrichsExtension_eq_of_isSelfAdjoint`,
  `LinearPMap.exists_isSelfAdjoint_extension_hasLowerBound`,
  `LinearPMap.exists_seq_tendsto_energy_friedrichsExtension`: canonical Friedrichs self-adjoint
  extension preserving the exact lower bound `γ`, constructed via the energy-norm completion,
  together with energy-norm approximation by domain vectors of `T`.
* `LinearPMap.isEssentiallySelfAdjoint_tfae_of_hasLowerBound`,
  `LinearPMap.isEssentiallySelfAdjoint_iff_hasUniqueSelfAdjointExtension_of_hasLowerBound`,
  `LinearPMap.isEssentiallySelfAdjoint_iff_forall_adjoint_apply_eq_smul_of_hasLowerBound`,
  `LinearPMap.isEssentiallySelfAdjoint_iff_denseRange_sub_smul_of_hasLowerBound`,
  `LinearPMap.isEssentiallySelfAdjoint_iff_closure_eq_friedrichsExtension`,
  `LinearPMap.isEssentiallySelfAdjoint_iff_hasUniqueSelfAdjointExtension_of_isNonnegative`,
  `LinearPMap.isEssentiallySelfAdjoint_iff_forall_adjoint_apply_add_eq_zero_of_isNonnegative`,
  `LinearPMap.isEssentiallySelfAdjoint_iff_forall_adjoint_add_self_eq_zero_of_isNonnegative`:
  Reed–Simon five-way characterization of essential self-adjointness for semibounded and
  nonnegative symmetric operators.
* `LinearPMap.friedrichsExtension_zero`,
  `LinearPMap.friedrichsExtension_zero_euclideanSpace`,
  `LinearPMap.isEssentiallySelfAdjoint_tfae_zero_euclideanSpace`: concrete witnesses on
  `EuclideanSpace`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Academic Press (1975), Chapter X.3 (Theorems X.23 and X.26).
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Springer (1980), Section 5.5.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 10.
-/

public section

noncomputable section

open scoped InnerProductSpace LinearPMap

namespace LinearPMap

/-! ### Real-shift surjectivity criterion and semibounded coercivity -/

section RealShift

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- If `A` is symmetric and `A - μ I` is surjective for some real `μ`, then `A` has dense
domain. -/
theorem dense_domain_of_surjective_sub_smul [CompleteSpace H] {A : H →ₗ.[𝕜] H}
    (hsym : A.IsFormalAdjoint A) {μ : ℝ}
    (hsurj : Function.Surjective (fun x : A.domain ↦ A x - (μ : 𝕜) • (x : H))) :
    Dense (A.domain : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨x, hx⟩ := hsurj y
  obtain ⟨u, hu⟩ := hsurj (x : H)
  dsimp only at hx hu
  have hxx : ⟪(x : H), (x : H)⟫_𝕜 = 0 := by
    calc ⟪(x : H), (x : H)⟫_𝕜
        = ⟪(x : H), A u - (μ : 𝕜) • (u : H)⟫_𝕜 := by rw [hu]
      _ = ⟪(x : H), A u⟫_𝕜 - (μ : 𝕜) * ⟪(x : H), (u : H)⟫_𝕜 := by
          rw [inner_sub_right, inner_smul_right]
      _ = ⟪A x, (u : H)⟫_𝕜 - starRingEnd 𝕜 (μ : 𝕜) * ⟪(x : H), (u : H)⟫_𝕜 := by
          rw [← hsym x u, RCLike.conj_ofReal]
      _ = ⟪A x - (μ : 𝕜) • (x : H), (u : H)⟫_𝕜 := by
          rw [inner_sub_left, inner_smul_left]
      _ = ⟪y, (u : H)⟫_𝕜 := by rw [hx]
      _ = 0 := (Submodule.mem_orthogonal' _ y).mp hy (u : H) u.property
  have hx0 : x = 0 := Subtype.ext (inner_self_eq_zero.mp hxx)
  rw [hx0, map_zero, Submodule.coe_zero, smul_zero, sub_zero] at hx
  exact hx.symm

/-- **Real-shift surjectivity criterion for self-adjointness.** If a symmetric partial linear map
`A` over an `RCLike` Hilbert space has a surjective real shift `x ↦ A x - μ • x`, then `A` is
self-adjoint. Density of the domain follows automatically from surjectivity. -/
theorem isSelfAdjoint_of_surjective_sub_smul [CompleteSpace H] {A : H →ₗ.[𝕜] H}
    (hsym : A.IsFormalAdjoint A) {μ : ℝ}
    (hsurj : Function.Surjective (fun x : A.domain ↦ A x - (μ : 𝕜) • (x : H))) :
    IsSelfAdjoint A := by
  have hd : Dense (A.domain : Set H) := dense_domain_of_surjective_sub_smul hsym hsurj
  have hle : A ≤ A† := hsym.le_adjoint hd
  have hdom : A.domain = A†.domain := by
    refine le_antisymm hle.1 fun y hy ↦ ?_
    let y' : A†.domain := ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hsurj (A† y' - (μ : 𝕜) • y)
    obtain ⟨u, hu⟩ := hsurj (y - (x : H))
    dsimp only at hx hu
    have hdiff : ⟪y - (x : H), y - (x : H)⟫_𝕜 = 0 := by
      calc ⟪y - (x : H), y - (x : H)⟫_𝕜
          = ⟪A u - (μ : 𝕜) • (u : H), y - (x : H)⟫_𝕜 := by rw [hu]
        _ = (⟪A u, y⟫_𝕜 - starRingEnd 𝕜 (μ : 𝕜) * ⟪(u : H), y⟫_𝕜) -
              (⟪A u, (x : H)⟫_𝕜 -
                starRingEnd 𝕜 (μ : 𝕜) * ⟪(u : H), (x : H)⟫_𝕜) := by
            rw [inner_sub_right, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left]
        _ = (⟪(u : H), A† y'⟫_𝕜 - (μ : 𝕜) * ⟪(u : H), y⟫_𝕜) -
              (⟪(u : H), A x⟫_𝕜 - (μ : 𝕜) * ⟪(u : H), (x : H)⟫_𝕜) := by
            rw [(adjoint_isFormalAdjoint hd).symm u y', hsym u x, RCLike.conj_ofReal]
        _ = ⟪(u : H), A† y' - (μ : 𝕜) • y⟫_𝕜 -
              ⟪(u : H), A x - (μ : 𝕜) • (x : H)⟫_𝕜 := by
            rw [inner_sub_right, inner_smul_right, inner_sub_right, inner_smul_right]
        _ = 0 := by rw [hx, sub_self]
    have hyx : y = (x : H) := sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)
    exact hyx ▸ x.property
  rw [LinearPMap.isSelfAdjoint_def]
  exact (eq_of_le_of_domain_eq hle hdom).symm

/-- Coercivity of real shifts of a semibounded partial linear map: if `T` has lower bound `γ`,
then `(γ - μ) * ‖x‖ ≤ ‖T x - μ • x‖` for every `μ : ℝ` and `x ∈ T.domain`. -/
theorem HasLowerBound.mul_norm_le_norm_sub_smul {T : H →ₗ.[𝕜] H} {γ : ℝ}
    (hT : T.HasLowerBound γ) (μ : ℝ) (x : T.domain) :
    (γ - μ) * ‖(x : H)‖ ≤ ‖T x - (μ : 𝕜) • (x : H)‖ := by
  have h1 : (γ - μ) * ‖(x : H)‖ ^ 2 ≤
      RCLike.re ⟪(x : H), T x - (μ : 𝕜) • (x : H)⟫_𝕜 := by
    rw [inner_sub_right, inner_smul_right, _root_.map_sub, RCLike.re_ofReal_mul,
      ← InnerProductSpace.norm_sq_eq_re_inner]
    linarith [hT x]
  have h2 : RCLike.re ⟪(x : H), T x - (μ : 𝕜) • (x : H)⟫_𝕜 ≤
      ‖(x : H)‖ * ‖T x - (μ : 𝕜) • (x : H)‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hx : ‖(x : H)‖ = 0
  · rw [hx, mul_zero]; exact norm_nonneg _
  · have hxpos : 0 < ‖(x : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have hsq : (γ - μ) * ‖(x : H)‖ * ‖(x : H)‖ ≤
        ‖T x - (μ : 𝕜) • (x : H)‖ * ‖(x : H)‖ := by
      nlinarith [h1.trans h2]
    exact le_of_mul_le_mul_right hsq hxpos

/-- Resolvent-type norm bound below the lower bound of a semibounded operator: if `T` has lower
bound `γ` and `μ < γ`, then `‖x‖ ≤ (γ - μ)⁻¹ * ‖T x - μ • x‖`. -/
theorem HasLowerBound.norm_le_inv_sub_mul_norm_sub_smul {T : H →ₗ.[𝕜] H} {γ μ : ℝ}
    (hT : T.HasLowerBound γ) (hμ : μ < γ) (x : T.domain) :
    ‖(x : H)‖ ≤ (γ - μ)⁻¹ * ‖T x - (μ : 𝕜) • (x : H)‖ := by
  rw [le_inv_mul_iff₀ (sub_pos.mpr hμ)]
  exact hT.mul_norm_le_norm_sub_smul μ x

private theorem range_sub_smul_eq_range_smul_sub (T : H →ₗ.[𝕜] H) (c : 𝕜) :
    Set.range (fun x : T.domain ↦ T x - c • (x : H)) =
      Set.range (fun x : T.domain ↦ c • (x : H) - T x) := by
  ext y
  constructor <;> rintro ⟨x, rfl⟩ <;> refine ⟨-x, ?_⟩ <;>
    simp only [map_neg, Submodule.coe_neg, _root_.smul_neg] <;> abel

/-- For a closed operator `T` with lower bound `γ` and `μ < γ`, the range of `T - μ I` is closed
in `H`. -/
theorem HasLowerBound.isClosed_range_sub_smul [CompleteSpace H] {T : H →ₗ.[𝕜] H}
    {γ μ : ℝ} (hT : T.HasLowerBound γ) (hcl : T.IsClosed) (hμ : μ < γ) :
    _root_.IsClosed (Set.range (fun x : T.domain ↦ T x - (μ : 𝕜) • (x : H))) := by
  rw [range_sub_smul_eq_range_smul_sub]
  refine isClosed_range_smul_sub_of_norm_le hcl (sub_pos.mpr hμ) fun x ↦ ?_
  rw [norm_sub_rev]
  exact hT.mul_norm_le_norm_sub_smul μ x

/-- A closed operator `T` with lower bound `γ` and a real shift `μ < γ` having dense range is
surjective at `μ`. -/
theorem HasLowerBound.surjective_sub_smul_of_denseRange [CompleteSpace H] {T : H →ₗ.[𝕜] H}
    {γ μ : ℝ} (hT : T.HasLowerBound γ) (hcl : T.IsClosed) (hμ : μ < γ)
    (hdense : DenseRange (fun x : T.domain ↦ T x - (μ : 𝕜) • (x : H))) :
    Function.Surjective (fun x : T.domain ↦ T x - (μ : 𝕜) • (x : H)) := by
  intro z
  have hrange : Set.range (fun x : T.domain ↦ T x - (μ : 𝕜) • (x : H)) = Set.univ := by
    rw [← (hT.isClosed_range_sub_smul hcl hμ).closure_eq, hdense.closure_range]
  rw [← Set.mem_range, hrange]
  exact Set.mem_univ z

/-- For a densely defined partial linear map `T` and real `μ`, a vector `y` is orthogonal to the
range of `T - μ I` if and only if `y ∈ T†.domain` and `T† y = μ • y`. -/
theorem forall_inner_sub_smul_eq_zero_iff [CompleteSpace H] {T : H →ₗ.[𝕜] H}
    (hd : Dense (T.domain : Set H)) (μ : ℝ) (y : H) :
    (∀ x : T.domain, ⟪y, T x - (μ : 𝕜) • (x : H)⟫_𝕜 = 0) ↔
      ∃ hy : y ∈ T†.domain, T† ⟨y, hy⟩ = (μ : 𝕜) • y := by
  constructor
  · intro h
    have h' : ∀ x : T.domain, ⟪y, (μ : 𝕜) • (x : H) - T x⟫_𝕜 = 0 := fun x ↦ by
      rw [← neg_sub (T x), inner_neg_right, h x, neg_zero]
    obtain ⟨hy, hTy⟩ :=
      (forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq hd).mp h'
    exact ⟨hy, by rwa [RCLike.conj_ofReal] at hTy⟩
  · rintro ⟨hy, hTy⟩ x
    rw [inner_sub_right, inner_smul_right, ← adjoint_isFormalAdjoint hd ⟨y, hy⟩ x, hTy,
      inner_smul_left, RCLike.conj_ofReal, sub_self]

/-- For a densely defined partial linear map `T` and real `μ`, the shift `x ↦ T x - μ • x` has
dense range if and only if `T†` has no nonzero eigenvector with eigenvalue `μ`. -/
theorem denseRange_sub_smul_iff_forall_adjoint_apply_eq_smul [CompleteSpace H]
    {T : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H)) (μ : ℝ) :
    DenseRange (fun x : T.domain ↦ T x - (μ : 𝕜) • (x : H)) ↔
      ∀ y : T†.domain, T† y = (μ : 𝕜) • (y : H) → (y : H) = 0 := by
  rw [DenseRange, range_sub_smul_eq_range_smul_sub, ← T.coe_range_smulSub (μ : 𝕜),
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  constructor
  · intro hbot y hy
    refine hbot (y : H) ((Submodule.mem_orthogonal' _ (y : H)).mpr fun v hv ↦ ?_)
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hv
    rw [T.smulSub_apply, ← neg_sub (T x), inner_neg_right,
      (forall_inner_sub_smul_eq_zero_iff hd μ (y : H)).mpr ⟨y.property, hy⟩ x, neg_zero]
  · intro hker y hy
    have hortho : ∀ x : T.domain, ⟪y, T x - (μ : 𝕜) • (x : H)⟫_𝕜 = 0 := fun x ↦ by
      have h0 := (Submodule.mem_orthogonal' _ y).mp hy _
        (LinearMap.mem_range.mpr ⟨x, T.smulSub_apply (μ : 𝕜) x⟩)
      rw [← neg_sub ((μ : 𝕜) • (x : H)), inner_neg_right, h0, neg_zero]
    obtain ⟨hmem, hTy⟩ := (forall_inner_sub_smul_eq_zero_iff hd μ y).mp hortho
    exact hker ⟨y, hmem⟩ hTy

end RealShift

/-! ### Canonical Friedrichs self-adjoint extension -/

section FriedrichsConstruction

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Private wrapper equipping `T.domain` with the energy inner product
`⟪x, y⟫_E = ⟪x, T y⟫ + (1 - γ) ⟪x, y⟫` without polluting `T.domain`'s norm instance. -/
private structure EnergyDom (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) where
  val : T.domain

private theorem EnergyDom.ext {T : H →ₗ.[𝕜] H} {γ : ℝ}
    {hsym : T.IsFormalAdjoint T} {hbound : T.HasLowerBound γ}
    {x y : EnergyDom T hsym hbound} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance {T : H →ₗ.[𝕜] H} {γ : ℝ}
    {hsym : T.IsFormalAdjoint T} {hbound : T.HasLowerBound γ} :
    AddCommGroup (EnergyDom T hsym hbound) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := EnergyDom.ext (add_assoc _ _ _)
  zero_add _ := EnergyDom.ext (zero_add _)
  add_zero _ := EnergyDom.ext (add_zero _)
  add_comm _ _ := EnergyDom.ext (add_comm _ _)
  neg_add_cancel _ := EnergyDom.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := EnergyDom.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := EnergyDom.ext (zero_nsmul _)
  nsmul_succ _ _ := EnergyDom.ext (succ_nsmul _ _)
  zsmul_zero' _ := EnergyDom.ext (zero_zsmul _)
  zsmul_succ' _ _ := EnergyDom.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := EnergyDom.ext (SubNegMonoid.zsmul_neg' _ _)

private instance {T : H →ₗ.[𝕜] H} {γ : ℝ}
    {hsym : T.IsFormalAdjoint T} {hbound : T.HasLowerBound γ} :
    Module 𝕜 (EnergyDom T hsym hbound) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := EnergyDom.ext (one_smul _ _)
  mul_smul _ _ _ := EnergyDom.ext (mul_smul _ _ _)
  smul_zero _ := EnergyDom.ext (smul_zero _)
  smul_add _ _ _ := EnergyDom.ext (smul_add _ _ _)
  add_smul _ _ _ := EnergyDom.ext (add_smul _ _ _)
  zero_smul _ := EnergyDom.ext (zero_smul _ _)

private def energyInner {T : H →ₗ.[𝕜] H} {γ : ℝ}
    {hsym : T.IsFormalAdjoint T} {hbound : T.HasLowerBound γ}
    (x y : EnergyDom T hsym hbound) : 𝕜 :=
  ⟪(x.val : H), T y.val⟫_𝕜 + ((1 - γ : ℝ) : 𝕜) * ⟪(x.val : H), (y.val : H)⟫_𝕜

private theorem norm_sq_le_re_energyInner {T : H →ₗ.[𝕜] H} {γ : ℝ}
    {hsym : T.IsFormalAdjoint T} {hbound : T.HasLowerBound γ}
    (x : EnergyDom T hsym hbound) :
    ‖(x.val : H)‖ ^ 2 ≤ RCLike.re (energyInner x x) := by
  rw [energyInner, _root_.map_add, RCLike.re_ofReal_mul, ← InnerProductSpace.norm_sq_eq_re_inner]
  linarith [hbound x.val]

@[instance_reducible]
private def energyCore (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) :
    InnerProductSpace.Core 𝕜 (EnergyDom T hsym hbound) where
  inner := energyInner
  conj_inner_symm x y := by
    rw [energyInner, energyInner, _root_.map_add, _root_.map_mul, RCLike.conj_ofReal,
      inner_conj_symm, inner_conj_symm, hsym x.val y.val]
  re_inner_nonneg x := (sq_nonneg _).trans (norm_sq_le_re_energyInner x)
  add_left x y z := by
    change ⟪(x.val : H) + (y.val : H), T z.val⟫_𝕜 +
        ((1 - γ : ℝ) : 𝕜) * ⟪(x.val : H) + (y.val : H), (z.val : H)⟫_𝕜 =
      (⟪(x.val : H), T z.val⟫_𝕜 +
          ((1 - γ : ℝ) : 𝕜) * ⟪(x.val : H), (z.val : H)⟫_𝕜) +
      (⟪(y.val : H), T z.val⟫_𝕜 +
          ((1 - γ : ℝ) : 𝕜) * ⟪(y.val : H), (z.val : H)⟫_𝕜)
    rw [inner_add_left, inner_add_left]
    ring
  smul_left x y r := by
    change ⟪r • (x.val : H), T y.val⟫_𝕜 +
        ((1 - γ : ℝ) : 𝕜) * ⟪r • (x.val : H), (y.val : H)⟫_𝕜 =
      starRingEnd 𝕜 r * (⟪(x.val : H), T y.val⟫_𝕜 +
        ((1 - γ : ℝ) : 𝕜) * ⟪(x.val : H), (y.val : H)⟫_𝕜)
    rw [inner_smul_left, inner_smul_left]
    ring
  definite x hx := by
    have hre : RCLike.re (energyInner x x) = 0 := by rw [hx, _root_.map_zero]
    have hsq : ‖(x.val : H)‖ ^ 2 ≤ 0 := hre ▸ norm_sq_le_re_energyInner x
    have hn : ‖(x.val : H)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (x.val : H)]) (norm_nonneg _)
    exact EnergyDom.ext (Subtype.ext (norm_eq_zero.mp hn))

private instance {T : H →ₗ.[𝕜] H} {γ : ℝ}
    {hsym : T.IsFormalAdjoint T} {hbound : T.HasLowerBound γ} :
    NormedAddCommGroup (EnergyDom T hsym hbound) :=
  (energyCore T hsym hbound).toNormedAddCommGroup

private instance {T : H →ₗ.[𝕜] H} {γ : ℝ}
    {hsym : T.IsFormalAdjoint T} {hbound : T.HasLowerBound γ} :
    InnerProductSpace 𝕜 (EnergyDom T hsym hbound) :=
  let _ := energyCore T hsym hbound
  { toInner := (energyCore T hsym hbound).toInner
    norm_smul_le := (InnerProductSpace.Core.toNormedSpace (𝕜 := 𝕜)).norm_smul_le
    norm_sq_eq_re_inner x := by
      have hnonneg : 0 ≤ RCLike.re (energyInner x x) :=
        (sq_nonneg _).trans (norm_sq_le_re_energyInner x)
      exact Real.sq_sqrt hnonneg
    conj_inner_symm := (energyCore T hsym hbound).conj_inner_symm
    add_left := (energyCore T hsym hbound).add_left
    smul_left := (energyCore T hsym hbound).smul_left }

private theorem norm_val_le_norm_energyDom {T : H →ₗ.[𝕜] H} {γ : ℝ}
    {hsym : T.IsFormalAdjoint T} {hbound : T.HasLowerBound γ}
    (x : EnergyDom T hsym hbound) : ‖(x.val : H)‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) x]
  exact norm_sq_le_re_energyInner x

private def energyIncl (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) :
    EnergyDom T hsym hbound →L[𝕜] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (x.val : H)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ show ‖(x.val : H)‖ ≤ 1 * ‖x‖ by
      rw [one_mul]; exact norm_val_le_norm_energyDom x)

section Complete

variable [CompleteSpace H]

private def energyEmbed (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) :
    UniformSpace.Completion (EnergyDom T hsym hbound) →L[𝕜] H :=
  (energyIncl T hsym hbound).fromCompletion

private theorem energyEmbed_coe {T : H →ₗ.[𝕜] H} {γ : ℝ}
    {hsym : T.IsFormalAdjoint T} {hbound : T.HasLowerBound γ}
    (x : EnergyDom T hsym hbound) :
    energyEmbed T hsym hbound (x : UniformSpace.Completion (EnergyDom T hsym hbound)) =
      (x.val : H) :=
  ContinuousLinearMap.fromCompletion_apply_coe (energyIncl T hsym hbound) x

private theorem norm_energyEmbed_le {T : H →ₗ.[𝕜] H} {γ : ℝ}
    {hsym : T.IsFormalAdjoint T} {hbound : T.HasLowerBound γ}
    (e : UniformSpace.Completion (EnergyDom T hsym hbound)) :
    ‖energyEmbed T hsym hbound e‖ ≤ ‖e‖ := by
  refine UniformSpace.Completion.induction_on e
    (isClosed_le (energyEmbed T hsym hbound).continuous.norm continuous_norm) fun x ↦ ?_
  rw [energyEmbed_coe, UniformSpace.Completion.norm_coe]
  exact norm_val_le_norm_energyDom x

private theorem inner_coe_eq_inner_energyEmbed {T : H →ₗ.[𝕜] H} {γ : ℝ}
    {hsym : T.IsFormalAdjoint T} {hbound : T.HasLowerBound γ}
    (y : EnergyDom T hsym hbound)
    (e : UniformSpace.Completion (EnergyDom T hsym hbound)) :
    ⟪(y : UniformSpace.Completion (EnergyDom T hsym hbound)), e⟫_𝕜 =
      ⟪T y.val + ((1 - γ : ℝ) : 𝕜) • (y.val : H),
        energyEmbed T hsym hbound e⟫_𝕜 := by
  refine UniformSpace.Completion.induction_on e
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (energyEmbed T hsym hbound).continuous)) fun x ↦ ?_
  rw [UniformSpace.Completion.inner_coe, energyEmbed_coe, inner_add_left, inner_smul_left,
    RCLike.conj_ofReal, hsym y.val x.val]
  rfl

private theorem inner_energyEmbed_eq_of_mem_adjoint {T : H →ₗ.[𝕜] H} {γ : ℝ}
    (hd : Dense (T.domain : Set H))
    {hsym : T.IsFormalAdjoint T} {hbound : T.HasLowerBound γ}
    (w e : UniformSpace.Completion (EnergyDom T hsym hbound))
    (hmem : energyEmbed T hsym hbound e ∈ T†.domain) :
    ⟪w, e⟫_𝕜 =
      ⟪energyEmbed T hsym hbound w,
        T† ⟨energyEmbed T hsym hbound e, hmem⟩ +
          ((1 - γ : ℝ) : 𝕜) • energyEmbed T hsym hbound e⟫_𝕜 := by
  refine UniformSpace.Completion.induction_on w
    (isClosed_eq (continuous_id.inner continuous_const)
      ((energyEmbed T hsym hbound).continuous.inner continuous_const)) fun y ↦ ?_
  rw [inner_coe_eq_inner_energyEmbed y e, energyEmbed_coe, inner_add_left, inner_smul_left,
    RCLike.conj_ofReal, inner_add_right, inner_smul_right]
  have hadj : ⟪T y.val, energyEmbed T hsym hbound e⟫_𝕜 =
      ⟪(y.val : H), T† ⟨energyEmbed T hsym hbound e, hmem⟩⟫_𝕜 :=
    (adjoint_isFormalAdjoint hd).symm y.val ⟨energyEmbed T hsym hbound e, hmem⟩
  rw [hadj]

/-- **The canonical Friedrichs self-adjoint extension.** For a symmetric operator `T` with lower
bound `γ`, `friedrichsExtension T hsym hbound` is the restriction of `T†` to the intersection of
`T†.domain` with the energy-norm completion `H₁ ⊆ H`. When `T` is densely defined, it is a
self-adjoint extension of `T` preserving the exact lower bound `γ`. -/
def friedrichsExtension (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) : H →ₗ.[𝕜] H :=
  (T†).domRestrict (LinearMap.range (energyEmbed T hsym hbound).toLinearMap)

/-- The Friedrichs extension is a restriction of `T†`. -/
theorem friedrichsExtension_le_adjoint (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) :
    friedrichsExtension T hsym hbound ≤ T† :=
  domRestrict_le

/-- On its domain, the Friedrichs extension agrees with `T†`. -/
theorem friedrichsExtension_apply (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ)
    (x : (friedrichsExtension T hsym hbound).domain) :
    friedrichsExtension T hsym hbound x =
      T† ⟨(x : H), (friedrichsExtension_le_adjoint T hsym hbound).1 x.property⟩ :=
  (friedrichsExtension_le_adjoint T hsym hbound).2 rfl

/-- The Friedrichs extension extends `T` when `T` is densely defined. -/
theorem le_friedrichsExtension (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) :
    T ≤ friedrichsExtension T hsym hbound := by
  have hle : T ≤ T† := hsym.le_adjoint hd
  refine ⟨fun x hx ↦ ⟨⟨((⟨⟨x, hx⟩⟩ : EnergyDom T hsym hbound) :
      UniformSpace.Completion (EnergyDom T hsym hbound)),
      energyEmbed_coe ⟨⟨x, hx⟩⟩⟩, hle.1 hx⟩, fun x y hxy ↦ ?_⟩
  rw [friedrichsExtension_apply]
  exact hle.2 hxy

/-- The Friedrichs extension of a densely defined semibounded symmetric operator has dense
domain. -/
theorem dense_friedrichsExtension_domain (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) :
    Dense ((friedrichsExtension T hsym hbound).domain : Set H) :=
  hd.mono (le_friedrichsExtension T hd hsym hbound).1

/-- The Friedrichs extension of a densely defined semibounded symmetric operator is formally
self-adjoint (symmetric). -/
theorem isFormalAdjoint_friedrichsExtension (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) :
    (friedrichsExtension T hsym hbound).IsFormalAdjoint
      (friedrichsExtension T hsym hbound) := by
  intro x y
  obtain ⟨ex, hex⟩ := (Submodule.mem_inf.mp x.property).1
  obtain ⟨ey, hey⟩ := (Submodule.mem_inf.mp y.property).1
  change energyEmbed T hsym hbound ex = (x : H) at hex
  change energyEmbed T hsym hbound ey = (y : H) at hey
  have hmx : energyEmbed T hsym hbound ex ∈ T†.domain := hex ▸ (Submodule.mem_inf.mp x.property).2
  have hmy : energyEmbed T hsym hbound ey ∈ T†.domain := hey ▸ (Submodule.mem_inf.mp y.property).2
  have h1 := inner_energyEmbed_eq_of_mem_adjoint hd ex ey hmy
  have h2 := inner_energyEmbed_eq_of_mem_adjoint hd ey ex hmx
  have hconj : ⟪ex, ey⟫_𝕜 = starRingEnd 𝕜 ⟪ey, ex⟫_𝕜 :=
    (inner_conj_symm ex ey).symm
  rw [h1, h2, inner_conj_symm] at hconj
  have hfx : T† ⟨energyEmbed T hsym hbound ex, hmx⟩ =
      friedrichsExtension T hsym hbound x := by
    rw [friedrichsExtension_apply]
    exact congrArg T† (Subtype.ext hex)
  have hfy : T† ⟨energyEmbed T hsym hbound ey, hmy⟩ =
      friedrichsExtension T hsym hbound y := by
    rw [friedrichsExtension_apply]
    exact congrArg T† (Subtype.ext hey)
  rw [hfx, hfy, hex, hey, inner_add_right, inner_smul_right, inner_add_left, inner_smul_left,
    RCLike.conj_ofReal] at hconj
  exact (add_right_cancel hconj).symm

/-- The Friedrichs extension preserves the exact lower bound `γ` of `T`. -/
theorem hasLowerBound_friedrichsExtension (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) :
    (friedrichsExtension T hsym hbound).HasLowerBound γ := by
  intro x
  obtain ⟨ex, hex⟩ := (Submodule.mem_inf.mp x.property).1
  change energyEmbed T hsym hbound ex = (x : H) at hex
  have hmx : energyEmbed T hsym hbound ex ∈ T†.domain := hex ▸ (Submodule.mem_inf.mp x.property).2
  have hfx : T† ⟨energyEmbed T hsym hbound ex, hmx⟩ =
      friedrichsExtension T hsym hbound x := by
    rw [friedrichsExtension_apply]
    exact congrArg T† (Subtype.ext hex)
  have h := congrArg RCLike.re (inner_energyEmbed_eq_of_mem_adjoint hd ex ex hmx)
  rw [hfx, hex, inner_add_right, inner_smul_right, _root_.map_add, RCLike.re_ofReal_mul,
    ← InnerProductSpace.norm_sq_eq_re_inner, ← InnerProductSpace.norm_sq_eq_re_inner] at h
  have hnorm : ‖(x : H)‖ ^ 2 ≤ ‖ex‖ ^ 2 := by
    rw [← hex]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_energyEmbed_le ex)
  linarith

/-- The shifted Friedrichs extension `T_F - (γ - 1) I` is surjective onto `H`. -/
theorem surjective_friedrichsExtension_sub_smul (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) :
    Function.Surjective (fun x : (friedrichsExtension T hsym hbound).domain ↦
      friedrichsExtension T hsym hbound x - ((γ - 1 : ℝ) : 𝕜) • (x : H)) := by
  intro z
  let E := UniformSpace.Completion (EnergyDom T hsym hbound)
  let φ : StrongDual 𝕜 E := (innerSL 𝕜 z).comp (energyEmbed T hsym hbound)
  let e : E := (InnerProductSpace.toDual 𝕜 E).symm φ
  have he : ∀ w : E, ⟪w, e⟫_𝕜 = ⟪energyEmbed T hsym hbound w, z⟫_𝕜 := fun w ↦ by
    have h0 : ⟪e, w⟫_𝕜 = ⟪z, energyEmbed T hsym hbound w⟫_𝕜 :=
      congrArg (fun f : StrongDual 𝕜 E ↦ f w)
        ((InnerProductSpace.toDual 𝕜 E).apply_symm_apply φ)
    calc ⟪w, e⟫_𝕜 = starRingEnd 𝕜 ⟪e, w⟫_𝕜 := (inner_conj_symm w e).symm
      _ = starRingEnd 𝕜 ⟪z, energyEmbed T hsym hbound w⟫_𝕜 := by rw [h0]
      _ = ⟪energyEmbed T hsym hbound w, z⟫_𝕜 := inner_conj_symm _ _
  have hpair : ∀ y : T.domain,
      ⟪z - ((1 - γ : ℝ) : 𝕜) • energyEmbed T hsym hbound e, (y : H)⟫_𝕜 =
        ⟪energyEmbed T hsym hbound e, T y⟫_𝕜 := fun y ↦ by
    have hy := (inner_coe_eq_inner_energyEmbed (⟨y⟩ : EnergyDom T hsym hbound) e).symm.trans
      (he (⟨y⟩ : EnergyDom T hsym hbound))
    rw [energyEmbed_coe, inner_add_left, inner_smul_left, RCLike.conj_ofReal] at hy
    have hsub : ⟪T y, energyEmbed T hsym hbound e⟫_𝕜 =
        ⟪(y : H), z - ((1 - γ : ℝ) : 𝕜) • energyEmbed T hsym hbound e⟫_𝕜 := by
      rw [inner_sub_right, inner_smul_right]
      exact eq_sub_of_add_eq hy
    let rhs := z - ((1 - γ : ℝ) : 𝕜) • energyEmbed T hsym hbound e
    calc ⟪rhs, (y : H)⟫_𝕜
        = starRingEnd 𝕜 ⟪(y : H), rhs⟫_𝕜 := (inner_conj_symm _ _).symm
      _ = starRingEnd 𝕜 ⟪T y, energyEmbed T hsym hbound e⟫_𝕜 := by rw [← hsub]
      _ = ⟪energyEmbed T hsym hbound e, T y⟫_𝕜 := inner_conj_symm _ _
  have hmemAdj : energyEmbed T hsym hbound e ∈ T†.domain :=
    mem_adjoint_domain_of_exists _ ⟨_, hpair⟩
  have hadjEq : T† ⟨energyEmbed T hsym hbound e, hmemAdj⟩ =
      z - ((1 - γ : ℝ) : 𝕜) • energyEmbed T hsym hbound e :=
    adjoint_apply_eq hd ⟨energyEmbed T hsym hbound e, hmemAdj⟩ hpair
  have hmemF : energyEmbed T hsym hbound e ∈ (friedrichsExtension T hsym hbound).domain :=
    ⟨⟨e, rfl⟩, hmemAdj⟩
  refine ⟨⟨energyEmbed T hsym hbound e, hmemF⟩, ?_⟩
  dsimp only
  rw [friedrichsExtension_apply, hadjEq]
  have hc : ((γ - 1 : ℝ) : 𝕜) = -((1 - γ : ℝ) : 𝕜) := by
    rw [← _root_.map_neg, neg_sub]
  rw [hc, _root_.neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- **Friedrichs extension theorem.** For every densely defined symmetric operator `T` with lower
bound `γ`, its Friedrichs extension `friedrichsExtension T hsym hbound` is self-adjoint. -/
theorem isSelfAdjoint_friedrichsExtension (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) :
    IsSelfAdjoint (friedrichsExtension T hsym hbound) :=
  isSelfAdjoint_of_surjective_sub_smul
    (isFormalAdjoint_friedrichsExtension T hd hsym hbound)
    (surjective_friedrichsExtension_sub_smul T hd hsym hbound)

/-- If `T` is already self-adjoint and bounded below, its Friedrichs extension equals `T`. -/
theorem friedrichsExtension_eq_of_isSelfAdjoint (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hT : IsSelfAdjoint T) (hbound : T.HasLowerBound γ) :
    friedrichsExtension T hT.isFormalAdjoint hbound = T :=
  (eq_of_le_of_isSelfAdjoint hT
    (isSelfAdjoint_friedrichsExtension T hT.dense_domain hT.isFormalAdjoint hbound)
    (le_friedrichsExtension T hT.dense_domain hT.isFormalAdjoint hbound)).symm

/-- Every densely defined symmetric operator with lower bound `γ` admits a self-adjoint extension
with the same lower bound `γ`. -/
theorem exists_isSelfAdjoint_extension_hasLowerBound {T : H →ₗ.[𝕜] H} {γ : ℝ}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) :
    ∃ A : H →ₗ.[𝕜] H, T ≤ A ∧ IsSelfAdjoint A ∧ A.HasLowerBound γ :=
  ⟨friedrichsExtension T hsym hbound,
    le_friedrichsExtension T hd hsym hbound,
    isSelfAdjoint_friedrichsExtension T hd hsym hbound,
    hasLowerBound_friedrichsExtension T hd hsym hbound⟩

/-- **Energy-norm approximation in the Friedrichs domain.** Every vector `y` in the domain of the
Friedrichs extension `friedrichsExtension T hsym hbound` is the limit of a sequence
`x : ℕ → T.domain` simultaneously in `H`, in quadratic form `RCLike.re ⟪x n, T (x n)⟫_𝕜`, and as
a Cauchy sequence in the shifted energy form `RCLike.re ⟪u, T u⟫_𝕜 + (1 - γ) * ‖u‖ ^ 2`. -/
theorem exists_seq_tendsto_energy_friedrichsExtension (T : H →ₗ.[𝕜] H) {γ : ℝ}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ)
    (y : (friedrichsExtension T hsym hbound).domain) :
    ∃ x : ℕ → T.domain,
      Filter.Tendsto (fun n ↦ (x n : H)) Filter.atTop (nhds (y : H)) ∧
      Filter.Tendsto (fun n ↦ RCLike.re ⟪(x n : H), T (x n)⟫_𝕜) Filter.atTop
        (nhds (RCLike.re ⟪(y : H), friedrichsExtension T hsym hbound y⟫_𝕜)) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦
        RCLike.re ⟪((x p.1 - x p.2 : T.domain) : H), T (x p.1 - x p.2)⟫_𝕜 +
          (1 - γ) * ‖((x p.1 - x p.2 : T.domain) : H)‖ ^ 2)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  let E := UniformSpace.Completion (EnergyDom T hsym hbound)
  obtain ⟨e, he⟩ := (Submodule.mem_inf.mp y.property).1
  change energyEmbed T hsym hbound e = (y : H) at he
  have hmem : energyEmbed T hsym hbound e ∈ T†.domain := he ▸ (Submodule.mem_inf.mp y.property).2
  have hdenseE : DenseRange (fun u : EnergyDom T hsym hbound ↦ (u : E)) :=
    UniformSpace.Completion.denseRange_coe
  have hmemCl : e ∈ _root_.closure (Set.range (fun u : EnergyDom T hsym hbound ↦ (u : E))) :=
    hdenseE e
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmemCl
  choose w hw using hu_mem
  have hlimH : Filter.Tendsto (fun n ↦ ((w n).val : H)) Filter.atTop (nhds (y : H)) := by
    have hlim : Filter.Tendsto (fun n ↦ energyEmbed T hsym hbound (u n)) Filter.atTop
        (nhds (energyEmbed T hsym hbound e)) :=
      (energyEmbed T hsym hbound).continuous.continuousAt.tendsto.comp hu_tend
    rw [he] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [← hw n, energyEmbed_coe]
  refine ⟨fun n ↦ (w n).val, hlimH, ?_, ?_⟩
  · have hnormE : Filter.Tendsto (fun n ↦ ‖u n‖ ^ 2) Filter.atTop (nhds (‖e‖ ^ 2)) :=
      (hu_tend.norm).pow 2
    have hnormH : Filter.Tendsto (fun n ↦ ‖((w n).val : H)‖ ^ 2) Filter.atTop
        (nhds (‖(y : H)‖ ^ 2)) :=
      (hlimH.norm).pow 2
    have hsub := hnormE.sub (hnormH.const_mul (1 - γ))
    have htarget : ‖e‖ ^ 2 - (1 - γ) * ‖(y : H)‖ ^ 2 =
        RCLike.re ⟪(y : H), friedrichsExtension T hsym hbound y⟫_𝕜 := by
      have hinner := congrArg RCLike.re (inner_energyEmbed_eq_of_mem_adjoint hd e e hmem)
      have hfy : T† ⟨energyEmbed T hsym hbound e, hmem⟩ = friedrichsExtension T hsym hbound y := by
        rw [friedrichsExtension_apply]
        exact congrArg T† (Subtype.ext he)
      rw [hfy, he, inner_add_right, inner_smul_right, _root_.map_add, RCLike.re_ofReal_mul,
        ← InnerProductSpace.norm_sq_eq_re_inner, ← InnerProductSpace.norm_sq_eq_re_inner] at hinner
      linarith
    rw [htarget] at hsub
    refine hsub.congr fun n ↦ ?_
    have hwn : ‖u n‖ ^ 2 =
        RCLike.re ⟪((w n).val : H), T (w n).val⟫_𝕜 + (1 - γ) * ‖((w n).val : H)‖ ^ 2 := by
      rw [← hw n, UniformSpace.Completion.norm_coe,
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) (w n)]
      change RCLike.re (energyInner (w n) (w n)) = _
      rw [energyInner, _root_.map_add, RCLike.re_ofReal_mul,
        ← InnerProductSpace.norm_sq_eq_re_inner]
    linarith
  · have hdiff : Filter.Tendsto (fun p : ℕ × ℕ ↦ ‖u p.1 - u p.2‖ ^ 2)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
      have h1 : Filter.Tendsto (fun p : ℕ × ℕ ↦ u p.1) (Filter.atTop ×ˢ Filter.atTop) (nhds e) :=
        hu_tend.comp Filter.tendsto_fst
      have h2 : Filter.Tendsto (fun p : ℕ × ℕ ↦ u p.2) (Filter.atTop ×ˢ Filter.atTop) (nhds e) :=
        hu_tend.comp Filter.tendsto_snd
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using ((h1.sub h2).norm).pow 2
    refine hdiff.congr fun p ↦ ?_
    have hcoe : u p.1 - u p.2 = (((w p.1 - w p.2 : EnergyDom T hsym hbound) : E)) := by
      rw [← hw p.1, ← hw p.2, UniformSpace.Completion.coe_sub]
    rw [hcoe, UniformSpace.Completion.norm_coe,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) (w p.1 - w p.2)]
    change RCLike.re (energyInner (w p.1 - w p.2) (w p.1 - w p.2)) = _
    rw [energyInner, _root_.map_add, RCLike.re_ofReal_mul, ← InnerProductSpace.norm_sq_eq_re_inner]
    rfl

end Complete

end FriedrichsConstruction

/-! ### Reed–Simon semibounded essential self-adjointness TFAE -/

section SemiboundedTFAE

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Key one-dimensional symmetric extension step for the semibounded essential self-adjointness
theorem: if `T† y = μ • y` with `μ < γ` and `y ≠ 0`, then restricting `T†` to
`T.domain ⊔ span {y}` yields a symmetric extension `T₁` with lower bound `μ`, whose Friedrichs
extension contains `y` and therefore differs from the Friedrichs extension of `T`. -/
private theorem eq_zero_of_hasUniqueSelfAdjointExtension_of_adjoint_apply_eq_smul
    {T : H →ₗ.[𝕜] H} {γ μ : ℝ} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) (hμ : μ < γ)
    (huniq : T.HasUniqueSelfAdjointExtension) (y : T†.domain)
    (hy : T† y = (μ : 𝕜) • (y : H)) : (y : H) = 0 := by
  by_contra hy0
  let TF := friedrichsExtension T hsym hbound
  have hyNotF : (y : H) ∉ TF.domain := by
    intro hyF
    have hTFy : TF ⟨(y : H), hyF⟩ = (μ : 𝕜) • (y : H) := by
      rw [friedrichsExtension_apply]
      exact hy
    have hlb := hasLowerBound_friedrichsExtension T hd hsym hbound ⟨(y : H), hyF⟩
    rw [hTFy, inner_smul_right, RCLike.re_ofReal_mul, ← InnerProductSpace.norm_sq_eq_re_inner]
      at hlb
    have hpos : 0 < ‖(y : H)‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy0) 2
    nlinarith
  let D₁ : Submodule 𝕜 H := T.domain ⊔ Submodule.span 𝕜 {(y : H)}
  let T₁ : H →ₗ.[𝕜] H := (T†).domRestrict D₁
  have hle : T ≤ T† := hsym.le_adjoint hd
  have hD₁_le : D₁ ≤ T†.domain :=
    sup_le hle.1 ((Submodule.span_singleton_le_iff_mem _ _).mpr y.property)
  have hTT₁ : T ≤ T₁ :=
    ⟨le_sup_left.trans (le_inf le_rfl hD₁_le), fun _ _ hxz ↦ hle.2 hxz⟩
  have hd₁ : Dense (T₁.domain : Set H) := hd.mono hTT₁.1
  have hyD₁ : (y : H) ∈ T₁.domain :=
    ⟨Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)), y.property⟩
  have hdecomp : ∀ z : T₁.domain, ∃ (x : T.domain) (α : 𝕜),
      (z : H) = (x : H) + α • (y : H) ∧
        T₁ z = T x + α • ((μ : 𝕜) • (y : H)) := fun z ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (Submodule.mem_inf.mp z.property).1
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine ⟨⟨u, hu⟩, α, huv.symm, ?_⟩
    have hz_eq : (⟨(z : H), (Submodule.mem_inf.mp z.property).2⟩ : T†.domain) =
        ⟨u, hle.1 hu⟩ + α • y := Subtype.ext huv.symm
    change T† ⟨(z : H), (Submodule.mem_inf.mp z.property).2⟩ =
      T ⟨u, hu⟩ + α • ((μ : 𝕜) • (y : H))
    rw [hz_eq, map_add, map_smul, hy]
    congr 1
    exact (hle.2 (x := ⟨u, hu⟩) (y := ⟨u, hle.1 hu⟩) rfl).symm
  have hsym₁ : T₁.IsFormalAdjoint T₁ := fun z₁ z₂ ↦ by
    obtain ⟨x₁, α₁, hz₁, hTz₁⟩ := hdecomp z₁
    obtain ⟨x₂, α₂, hz₂, hTz₂⟩ := hdecomp z₂
    have hxy₁ : ⟪T x₁, (y : H)⟫_𝕜 = ⟪(x₁ : H), (μ : 𝕜) • (y : H)⟫_𝕜 := by
      rw [← hy]; exact (adjoint_isFormalAdjoint hd).symm x₁ y
    have hxy₂ : ⟪(μ : 𝕜) • (y : H), (x₂ : H)⟫_𝕜 = ⟪(y : H), T x₂⟫_𝕜 := by
      rw [← hy]; exact adjoint_isFormalAdjoint hd y x₂
    rw [hz₁, hz₂, hTz₁, hTz₂]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hsym x₁ x₂, RCLike.conj_ofReal]
    rw [inner_smul_right] at hxy₁
    rw [inner_smul_left, RCLike.conj_ofReal] at hxy₂
    rw [hxy₁, hxy₂]
    ring
  have hbound₁ : T₁.HasLowerBound μ := fun z ↦ by
    obtain ⟨x, α, hz, hTz⟩ := hdecomp z
    have hsub : T₁ z - (μ : 𝕜) • (z : H) = T x - (μ : 𝕜) • (x : H) := by
      rw [hTz, hz, smul_add, smul_comm (μ : 𝕜) α (y : H)]
      abel
    have hyorth : ⟪(y : H), T x - (μ : 𝕜) • (x : H)⟫_𝕜 = 0 := by
      rw [inner_sub_right, inner_smul_right, ← adjoint_isFormalAdjoint hd y x, hy,
        inner_smul_left, RCLike.conj_ofReal, sub_self]
    have hre : RCLike.re ⟪(z : H), T₁ z - (μ : 𝕜) • (z : H)⟫_𝕜 =
        RCLike.re ⟪(x : H), T x - (μ : 𝕜) • (x : H)⟫_𝕜 := by
      rw [hsub, hz, inner_add_left, inner_smul_left, hyorth, mul_zero, add_zero]
    have hnonneg : 0 ≤ RCLike.re ⟪(x : H), T x - (μ : 𝕜) • (x : H)⟫_𝕜 := by
      rw [inner_sub_right, inner_smul_right, _root_.map_sub, RCLike.re_ofReal_mul,
        ← InnerProductSpace.norm_sq_eq_re_inner]
      nlinarith [hbound x, sq_nonneg ‖(x : H)‖]
    rw [inner_sub_right, inner_smul_right, _root_.map_sub, RCLike.re_ofReal_mul,
      ← InnerProductSpace.norm_sq_eq_re_inner] at hre
    linarith
  let A₁ := friedrichsExtension T₁ hsym₁ hbound₁
  have hTA₁ : T ≤ A₁ := hTT₁.trans (le_friedrichsExtension T₁ hd₁ hsym₁ hbound₁)
  have hA₁sa : IsSelfAdjoint A₁ :=
    isSelfAdjoint_friedrichsExtension T₁ hd₁ hsym₁ hbound₁
  have hTFsa : IsSelfAdjoint TF := isSelfAdjoint_friedrichsExtension T hd hsym hbound
  have hTTF : T ≤ TF := le_friedrichsExtension T hd hsym hbound
  obtain ⟨_, _, honly⟩ := huniq
  have hEq : A₁ = TF := (honly A₁ ⟨hTA₁, hA₁sa⟩).trans (honly TF ⟨hTTF, hTFsa⟩).symm
  have hyA₁ : (y : H) ∈ A₁.domain :=
    (le_friedrichsExtension T₁ hd₁ hsym₁ hbound₁).1 hyD₁
  exact hyNotF (hEq ▸ hyA₁)

/-- **Reed–Simon characterization of essential self-adjointness for semibounded operators.**
For a densely defined symmetric operator `T` with lower bound `γ` and any real `μ < γ`, the
following five conditions are equivalent:
1. `T` is essentially self-adjoint;
2. `T` has a unique self-adjoint extension;
3. `T†` has no nonzero eigenvector for eigenvalue `μ`;
4. the shift `x ↦ T x - μ • x` has dense range;
5. the closure `T.closure` equals the Friedrichs extension of `T`. -/
theorem isEssentiallySelfAdjoint_tfae_of_hasLowerBound {T : H →ₗ.[𝕜] H} {γ μ : ℝ}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    (hbound : T.HasLowerBound γ) (hμ : μ < γ) :
    List.TFAE
      [ T.IsEssentiallySelfAdjoint
      , T.HasUniqueSelfAdjointExtension
      , ∀ y : T†.domain, T† y = (μ : 𝕜) • (y : H) → (y : H) = 0
      , DenseRange (fun x : T.domain ↦ T x - (μ : 𝕜) • (x : H))
      , T.closure = friedrichsExtension T hsym hbound
      ] := by
  tfae_have 1 → 2 := IsEssentiallySelfAdjoint.hasUniqueSelfAdjointExtension
  tfae_have 2 → 3 := fun huniq y hy ↦
    eq_zero_of_hasUniqueSelfAdjointExtension_of_adjoint_apply_eq_smul
      hd hsym hbound hμ huniq y hy
  tfae_have 3 → 4 := (denseRange_sub_smul_iff_forall_adjoint_apply_eq_smul hd μ).mpr
  tfae_have 4 → 1 := fun hdense ↦ by
    have hcl : T.IsClosable := hsym.isClosable hd
    have hdenseCl :
        DenseRange (fun x : T.closure.domain ↦ T.closure x - (μ : 𝕜) • (x : H)) := by
      refine hdense.mono ?_
      rintro _ ⟨x, rfl⟩
      refine ⟨⟨(x : H), T.le_closure.1 x.property⟩, ?_⟩
      dsimp only
      rw [← T.le_closure.2 (y := ⟨x, T.le_closure.1 x.property⟩) rfl]
    have hsurj := hbound.closure.surjective_sub_smul_of_denseRange hcl.closure_isClosed hμ hdenseCl
    exact ⟨hd, hcl, isSelfAdjoint_of_surjective_sub_smul hsym.closure hsurj⟩
  tfae_have 1 → 5 := fun hT ↦
    (hT.eq_closure_of_le_of_isSelfAdjoint
      (isSelfAdjoint_friedrichsExtension T hd hsym hbound)
      (le_friedrichsExtension T hd hsym hbound)).symm
  tfae_have 5 → 1 := fun heq ↦
    ⟨hd, hsym.isClosable hd, heq ▸ isSelfAdjoint_friedrichsExtension T hd hsym hbound⟩
  tfae_finish

/-- A densely defined semibounded symmetric operator is essentially self-adjoint if and only if
it has a unique self-adjoint extension. -/
theorem isEssentiallySelfAdjoint_iff_hasUniqueSelfAdjointExtension_of_hasLowerBound
    {T : H →ₗ.[𝕜] H} {γ : ℝ} (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    (hbound : T.HasLowerBound γ) :
    T.IsEssentiallySelfAdjoint ↔ T.HasUniqueSelfAdjointExtension :=
  (isEssentiallySelfAdjoint_tfae_of_hasLowerBound hd hsym hbound (sub_one_lt γ)).out 1 2

/-- A densely defined symmetric operator with lower bound `γ` is essentially self-adjoint if and
only if `T†` has no nonzero eigenvector for a real eigenvalue `μ < γ`. -/
theorem isEssentiallySelfAdjoint_iff_forall_adjoint_apply_eq_smul_of_hasLowerBound
    {T : H →ₗ.[𝕜] H} {γ μ : ℝ} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) (hμ : μ < γ) :
    T.IsEssentiallySelfAdjoint ↔
      ∀ y : T†.domain, T† y = (μ : 𝕜) • (y : H) → (y : H) = 0 :=
  (isEssentiallySelfAdjoint_tfae_of_hasLowerBound hd hsym hbound hμ).out 1 3

/-- A densely defined symmetric operator with lower bound `γ` is essentially self-adjoint if and
only if the real shift `x ↦ T x - μ • x` has dense range for a real `μ < γ`. -/
theorem isEssentiallySelfAdjoint_iff_denseRange_sub_smul_of_hasLowerBound
    {T : H →ₗ.[𝕜] H} {γ μ : ℝ} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound γ) (hμ : μ < γ) :
    T.IsEssentiallySelfAdjoint ↔
      DenseRange (fun x : T.domain ↦ T x - (μ : 𝕜) • (x : H)) :=
  (isEssentiallySelfAdjoint_tfae_of_hasLowerBound hd hsym hbound hμ).out 1 4

/-- A densely defined semibounded symmetric operator is essentially self-adjoint if and only if
its closure equals its Friedrichs extension. -/
theorem isEssentiallySelfAdjoint_iff_closure_eq_friedrichsExtension
    {T : H →ₗ.[𝕜] H} {γ : ℝ} (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    (hbound : T.HasLowerBound γ) :
    T.IsEssentiallySelfAdjoint ↔ T.closure = friedrichsExtension T hsym hbound :=
  (isEssentiallySelfAdjoint_tfae_of_hasLowerBound hd hsym hbound (sub_one_lt γ)).out 1 5

/-- A densely defined nonnegative symmetric operator is essentially self-adjoint if and only if
it has a unique self-adjoint extension. -/
theorem isEssentiallySelfAdjoint_iff_hasUniqueSelfAdjointExtension_of_isNonnegative
    {T : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    (hpos : T.IsNonnegative) :
    T.IsEssentiallySelfAdjoint ↔ T.HasUniqueSelfAdjointExtension :=
  isEssentiallySelfAdjoint_iff_hasUniqueSelfAdjointExtension_of_hasLowerBound hd hsym hpos

/-- A densely defined nonnegative symmetric operator is essentially self-adjoint if and only if
`T† y + lam • y = 0` implies `y = 0` for a given positive real `lam`. -/
theorem isEssentiallySelfAdjoint_iff_forall_adjoint_apply_add_eq_zero_of_isNonnegative
    {T : H →ₗ.[𝕜] H} {lam : ℝ} (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    (hpos : T.IsNonnegative) (hlam : 0 < lam) :
    T.IsEssentiallySelfAdjoint ↔
      ∀ y : T†.domain, T† y + (lam : 𝕜) • (y : H) = 0 → (y : H) = 0 := by
  rw [isEssentiallySelfAdjoint_iff_forall_adjoint_apply_eq_smul_of_hasLowerBound hd hsym hpos
    (neg_lt_zero.mpr hlam)]
  refine forall_congr' fun y ↦ imp_congr_left ?_
  rw [RCLike.ofReal_neg, _root_.neg_smul, eq_neg_iff_add_eq_zero]

/-- A densely defined nonnegative symmetric operator is essentially self-adjoint if and only if
`T† y + y = 0` implies `y = 0`. -/
theorem isEssentiallySelfAdjoint_iff_forall_adjoint_add_self_eq_zero_of_isNonnegative
    {T : H →ₗ.[𝕜] H} (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    (hpos : T.IsNonnegative) :
    T.IsEssentiallySelfAdjoint ↔ ∀ y : T†.domain, T† y + (y : H) = 0 → (y : H) = 0 := by
  simpa only [map_one, one_smul] using
    isEssentiallySelfAdjoint_iff_forall_adjoint_apply_add_eq_zero_of_isNonnegative
      hd hsym hpos zero_lt_one

end SemiboundedTFAE

/-! ### Concrete nontrivial witnesses -/

section Witnesses

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The Friedrichs extension of the zero operator (defined on `⊤`) is `0`. -/
theorem friedrichsExtension_zero :
    friedrichsExtension (0 : H →ₗ.[𝕜] H)
      isSelfAdjoint_zero.isFormalAdjoint isNonnegative_zero = 0 :=
  friedrichsExtension_eq_of_isSelfAdjoint
    (0 : H →ₗ.[𝕜] H) isSelfAdjoint_zero isNonnegative_zero

/-- Concrete witness on the nontrivial Hilbert space `EuclideanSpace 𝕜 (Fin 2)`: the Friedrichs
extension of the zero operator is `0`. -/
theorem friedrichsExtension_zero_euclideanSpace :
    friedrichsExtension (0 : EuclideanSpace 𝕜 (Fin 2) →ₗ.[𝕜] EuclideanSpace 𝕜 (Fin 2))
      isSelfAdjoint_zero.isFormalAdjoint isNonnegative_zero = 0 :=
  friedrichsExtension_zero

/-- Active witness verifying all five equivalent conditions of the semibounded essential
self-adjointness TFAE on the zero operator in `EuclideanSpace 𝕜 (Fin 2)` at `μ = -1 < 0`. -/
theorem isEssentiallySelfAdjoint_tfae_zero_euclideanSpace :
    let E := EuclideanSpace 𝕜 (Fin 2)
    let Z : E →ₗ.[𝕜] E := 0
    List.TFAE
      [ Z.IsEssentiallySelfAdjoint
      , Z.HasUniqueSelfAdjointExtension
      , ∀ y : Z†.domain, Z† y = ((-1 : ℝ) : 𝕜) • (y : E) → (y : E) = 0
      , DenseRange (fun x : Z.domain ↦ Z x - ((-1 : ℝ) : 𝕜) • (x : E))
      , Z.closure = friedrichsExtension Z isSelfAdjoint_zero.isFormalAdjoint isNonnegative_zero
      ] :=
  isEssentiallySelfAdjoint_tfae_of_hasLowerBound
    isSelfAdjoint_zero.dense_domain isSelfAdjoint_zero.isFormalAdjoint
    isNonnegative_zero (by norm_num)

end Witnesses

end LinearPMap

end
