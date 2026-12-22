/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ClosedEigenbasis

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Geometry.Manifold.Instances.Comap
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Orientation Double-Cover Deck Involution and Even/Odd Hilbert Space Splitting

This module develops the functional-analytic deck-involution splitting on the Riemannian
orientation double cover `proj : OrientationCoverWithMetric I M → M` of a compact boundaryless
Hausdorff smooth Riemannian manifold `(M, g)`:

1. **Isometric involution decomposition**:
   `isometricInvolution_split` and `hilbertBasis_sum_orthogonal_submodules` split any Hilbert
   space carrying an isometric involution into orthogonal closed `+1` and `-1` eigenspaces.
2. **Deck involutions on `H¹` and `L²`**:
   `deckZeroForm`, `deckHodgeL2`, and `deckHodgeH1` lift the orientation-reversing deck
   isometry `τ := orientationCoverDeckIsometry I M` to isometric involutions commuting with
   `hodgeInc`.
3. **Pullback identification and infinite-dimensionality of the odd subspace**:
   `lpEquivEvenHodgeL2` identifies `Lp ℝ 2 (riemannianVolume I M)` isometrically with the
   `τ`-even `L²` subspace, and `exists_infinite_orthogonal_oddHodgeL2` proves that the `τ`-odd
   `L²` subspace is infinite-dimensional whenever `0 < Module.finrank ℝ E` and `Nonempty M`.

## Main declarations

* `TauCeti.Manifold.isometricInvolution_split`,
  `TauCeti.Manifold.isCompactOperator_codRestrict_of_isClosed`,
  `TauCeti.Manifold.hilbertBasis_sum_orthogonal_submodules`: Hilbert-space involution splitting.
* `TauCeti.Manifold.deckZeroForm`, `TauCeti.Manifold.deckHodgeL2`,
  `TauCeti.Manifold.deckHodgeH1`: deck-involution operators on forms, `L²`, and `H¹`.
* `TauCeti.Manifold.pullbackLpToHodgeL2`, `TauCeti.Manifold.lpEquivEvenHodgeL2`,
  `TauCeti.Manifold.coe_lpEquivEvenHodgeL2_apply`: isometric identification of `L²(M)` with the
  `τ`-even subspace on `OrientationCoverWithMetric I M`.
* `TauCeti.Manifold.exists_infinite_orthogonal_oddHodgeL2`: infinite-dimensionality of the
  `τ`-odd `L²` subspace.

## References

* Yuval Zelig, Shai Dekel, *Numerical Methods For PDEs Over Manifolds Using Spectral Physics
  Informed Neural Networks*, arXiv:2302.05322 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Real Topology

namespace TauCeti.Manifold

/-- Split a Hilbert space `X` under an isometric involution `T` (`T (T x) = x`) into orthogonal
closed `+1` and `-1` eigenspaces spanning `⊤`. -/
theorem isometricInvolution_split
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (T : X ≃ₗᵢ[ℝ] X) (hTT : ∀ x, T (T x) = x) :
    let EPos := LinearMap.ker (T.toLinearMap - LinearMap.id)
    let ENeg := LinearMap.ker (T.toLinearMap + LinearMap.id)
    IsClosed (EPos : Set X) ∧ IsClosed (ENeg : Set X) ∧
      (∀ x ∈ EPos, ∀ y ∈ ENeg, ⟪x, y⟫_ℝ = 0) ∧
      EPos ⊔ ENeg = ⊤ := by
  intro EPos ENeg
  have hclPos : IsClosed (EPos : Set X) :=
    isClosed_eq (T.continuous.sub continuous_id) continuous_const
  have hclNeg : IsClosed (ENeg : Set X) :=
    isClosed_eq (T.continuous.add continuous_id) continuous_const
  have horth : ∀ x ∈ EPos, ∀ y ∈ ENeg, ⟪x, y⟫_ℝ = 0 := by
    intro x hx y hy
    have hTx : T x = x := sub_eq_zero.mp hx
    have hTy : T y = -y := add_eq_zero_iff_eq_neg.mp hy
    have h1 : ⟪T x, T y⟫_ℝ = ⟪x, y⟫_ℝ := T.inner_map_map x y
    rw [hTx, hTy, inner_neg_right] at h1
    linarith
  have hsup : EPos ⊔ ENeg = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxPos : (1 / 2 : ℝ) • (x + T x) ∈ EPos := by
      change T ((1 / 2 : ℝ) • (x + T x)) - (1 / 2 : ℝ) • (x + T x) = 0
      rw [map_smul, map_add, hTT x, add_comm (T x) x, sub_self]
    have hxNeg : (1 / 2 : ℝ) • (x - T x) ∈ ENeg := by
      change T ((1 / 2 : ℝ) • (x - T x)) + (1 / 2 : ℝ) • (x - T x) = 0
      rw [map_smul, map_sub, hTT x, ← smul_add, sub_add_sub_cancel', sub_self, smul_zero]
    have hsum : (1 / 2 : ℝ) • (x + T x) + (1 / 2 : ℝ) • (x - T x) = x := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]
      norm_num
    rw [← hsum]
    exact Submodule.add_mem_sup hxPos hxNeg
  exact ⟨hclPos, hclNeg, horth, hsup⟩

/-- Restricting a compact operator into a closed invariant submodule preserves compactness. -/
theorem isCompactOperator_codRestrict_of_isClosed
    {V' H' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup H'] [NormedSpace ℝ H']
    {K : Submodule ℝ H'} (hK : IsClosed (K : Set H'))
    {T : V' →L[ℝ] H'} (hT : IsCompactOperator T) (hmem : ∀ v, T v ∈ K) :
    IsCompactOperator (T.codRestrict K hmem) :=
  hT.codRestrict hmem hK

/-- Combine Hilbert bases on two orthogonal closed complementary submodules into a Hilbert basis
indexed by `s₁ ⊕ s₂`. -/
theorem hilbertBasis_sum_orthogonal_submodules
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {E₁ E₂ : Submodule ℝ X}
    (horth : ∀ x ∈ E₁, ∀ y ∈ E₂, ⟪x, y⟫_ℝ = 0) (hsup : E₁ ⊔ E₂ = ⊤)
    {s₁ s₂ : Type*} (b₁ : HilbertBasis s₁ ℝ E₁) (b₂ : HilbertBasis s₂ ℝ E₂) :
    ∃ b : HilbertBasis (s₁ ⊕ s₂) ℝ X,
      (∀ i : s₁, b (Sum.inl i) = (b₁ i : X)) ∧
      (∀ j : s₂, b (Sum.inr j) = (b₂ j : X)) := by
  classical
  let v : s₁ ⊕ s₂ → X := Sum.elim (fun i ↦ (b₁ i : X)) (fun j ↦ (b₂ j : X))
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (i₁ | j₁) (i₂ | j₂)
    · simp only [v, Sum.elim_inl, Sum.inl.injEq]
      exact orthonormal_iff_ite.mp b₁.orthonormal i₁ i₂
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact horth (b₁ i₁) (b₁ i₁).property (b₂ j₂) (b₂ j₂).property
    · simp only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]
      exact horth (b₁ i₂) (b₁ i₂).property (b₂ j₁) (b₂ j₁).property
    · simp only [v, Sum.elim_inr, Sum.inr.injEq]
      exact orthonormal_iff_ite.mp b₂.orthonormal j₁ j₂
  have hv_bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx_mem : x ∈ E₁ ⊔ E₂ := hsup ▸ Submodule.mem_top
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx_mem
    have hx₁_0 : (⟨x₁, hx₁⟩ : E₁) = 0 := by
      have hcoord : ∀ i : s₁, b₁.repr ⟨x₁, hx₁⟩ i = 0 := fun i ↦ by
        rw [b₁.repr_apply_apply]
        have hi := (Submodule.mem_orthogonal _ (x₁ + x₂)).mp hx (v (Sum.inl i))
          (Submodule.subset_span ⟨_, rfl⟩)
        simp only [v, Sum.elim_inl, inner_add_right] at hi
        have ho : ⟪(b₁ i : X), x₂⟫_ℝ = 0 := horth (b₁ i) (b₁ i).property x₂ hx₂
        rw [ho, add_zero] at hi
        exact hi
      have hsum0 : (fun i : s₁ ↦ b₁.repr ⟨x₁, hx₁⟩ i • b₁ i) = 0 :=
        funext fun i ↦ by rw [hcoord i, zero_smul]; rfl
      have hsum := b₁.hasSum_repr ⟨x₁, hx₁⟩
      rw [hsum0] at hsum
      exact (hasSum_zero.unique hsum).symm
    have hx₂_0 : (⟨x₂, hx₂⟩ : E₂) = 0 := by
      have hcoord : ∀ j : s₂, b₂.repr ⟨x₂, hx₂⟩ j = 0 := fun j ↦ by
        rw [b₂.repr_apply_apply]
        have hj := (Submodule.mem_orthogonal _ (x₁ + x₂)).mp hx (v (Sum.inr j))
          (Submodule.subset_span ⟨_, rfl⟩)
        simp only [v, Sum.elim_inr, inner_add_right] at hj
        have ho : ⟪(b₂ j : X), x₁⟫_ℝ = 0 := by
          rw [real_inner_comm]; exact horth x₁ hx₁ (b₂ j) (b₂ j).property
        rw [ho, zero_add] at hj
        exact hj
      have hsum0 : (fun j : s₂ ↦ b₂.repr ⟨x₂, hx₂⟩ j • b₂ j) = 0 :=
        funext fun j ↦ by rw [hcoord j, zero_smul]; rfl
      have hsum := b₂.hasSum_repr ⟨x₂, hx₂⟩
      rw [hsum0] at hsum
      exact (hasSum_zero.unique hsum).symm
    have hx₁' : x₁ = 0 := congrArg Subtype.val hx₁_0
    have hx₂' : x₂ = 0 := congrArg Subtype.val hx₂_0
    rw [hx₁', hx₂', add_zero]
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot,
    fun i ↦ congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_bot) (Sum.inl i),
    fun j ↦ congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_bot) (Sum.inr j)⟩

section DeckZeroForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pullback of smooth `0`-forms along the orientation-reversing deck isometry
`orientationCoverDeckIsometry I M`. -/
def deckZeroForm :
    SmoothForm I (OrientationCoverWithMetric I M) ℝ 0 →ₗ[ℝ]
      SmoothForm I (OrientationCoverWithMetric I M) ℝ 0 where
  toFun α := SmoothForm.ofFunction
    ⟨fun y ↦ α.val (orientationCoverDeckIsometry I M y) 0,
      (isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction α.val ▸ α.isSmoothForm)).comp
        (orientationCoverDeckIsometry I M).toDiffeomorph.contMDiff⟩
  map_add' α β := by
    refine SmoothBundleForm.ext fun y v ↦ ?_
    rw [Subsingleton.elim v 0]
    have h1 := congrFun (SmoothForm.ofFunction_apply_zero
      (I := I) (M := OrientationCoverWithMetric I M)
      ⟨fun z ↦ (α + β).val (orientationCoverDeckIsometry I M z) 0,
        (isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction (α + β).val ▸
          (α + β).isSmoothForm)).comp (orientationCoverDeckIsometry I M).toDiffeomorph.contMDiff⟩) y
    have h2 := congrFun (SmoothForm.ofFunction_apply_zero
      (I := I) (M := OrientationCoverWithMetric I M)
      ⟨fun z ↦ α.val (orientationCoverDeckIsometry I M z) 0,
        (isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction α.val ▸ α.isSmoothForm)).comp
          (orientationCoverDeckIsometry I M).toDiffeomorph.contMDiff⟩) y
    have h3 := congrFun (SmoothForm.ofFunction_apply_zero
      (I := I) (M := OrientationCoverWithMetric I M)
      ⟨fun z ↦ β.val (orientationCoverDeckIsometry I M z) 0,
        (isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction β.val ▸ β.isSmoothForm)).comp
          (orientationCoverDeckIsometry I M).toDiffeomorph.contMDiff⟩) y
    exact h1.trans (congrArg₂ (· + ·) h2.symm h3.symm)
  map_smul' r α := by
    refine SmoothBundleForm.ext fun y v ↦ ?_
    rw [Subsingleton.elim v 0]
    let g : OrientationCoverWithMetric I M → ℝ := fun z ↦ r * α.val z 0
    have hg : ContMDiff I 𝓘(ℝ) ∞ g := contMDiff_const.mul
      (isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction α.val ▸ α.isSmoothForm))
    let f : OrientationCoverWithMetric I M → ℝ :=
      fun z ↦ (r • α).val (orientationCoverDeckIsometry I M z) 0
    have hf : ContMDiff I 𝓘(ℝ) ∞ f := by
      have hfg : f = fun z ↦ r * α.val ((orientationCoverDeckIsometry I M).toDiffeomorph z) 0 :=
        funext fun z ↦ by
          simp only [f, Submodule.coe_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
          rfl
      rw [hfg]
      exact hg.comp (orientationCoverDeckIsometry I M).toDiffeomorph.contMDiff
    have h1 := congrFun (SmoothForm.ofFunction_apply_zero
      (I := I) (M := OrientationCoverWithMetric I M) ⟨f, hf⟩) y
    have h2 := congrFun (SmoothForm.ofFunction_apply_zero
      (I := I) (M := OrientationCoverWithMetric I M)
      ⟨fun z ↦ α.val (orientationCoverDeckIsometry I M z) 0,
        (isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction α.val ▸ α.isSmoothForm)).comp
          (orientationCoverDeckIsometry I M).toDiffeomorph.contMDiff⟩) y
    exact h1.trans (congrArg (r * ·) h2.symm)

variable {I M}

/-- Pointwise evaluation of `deckZeroForm I M α` at any `0`-tuple of tangent vectors. -/
@[simp]
theorem deckZeroForm_apply (α : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0)
    (y : OrientationCoverWithMetric I M) (v : Fin 0 → TangentSpace I y) :
    (deckZeroForm I M α).val y v = α.val (orientationCoverDeckIsometry I M y) 0 := by
  rw [Subsingleton.elim v 0]
  exact congrFun (SmoothForm.ofFunction_apply_zero _) y

theorem deckZeroForm_apply_zero (α : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0)
    (y : OrientationCoverWithMetric I M) :
    (deckZeroForm I M α).val y 0 = α.val (orientationCoverDeckIsometry I M y) 0 :=
  deckZeroForm_apply α y 0

theorem deckZeroForm_deckZeroForm (α : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0) :
    deckZeroForm I M (deckZeroForm I M α) = α := by
  refine SmoothBundleForm.ext fun y v ↦ ?_
  rw [Subsingleton.elim v 0, deckZeroForm_apply_zero, deckZeroForm_apply_zero,
    orientationCoverDeckIsometry_involutive]

end DeckZeroForm

section DeckOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma hodgeInner_deckZeroForm
    (α β : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0) :
    hodgeInner (orientationCoverOrientation I M) (deckZeroForm I M α) (deckZeroForm I M β) =
      hodgeInner (orientationCoverOrientation I M) α β := by
  let W := OrientationCoverWithMetric I M
  let _ : LindelofSpace W := isLindelof_univ_iff.mp isCompact_univ.isLindelof
  let τ := orientationCoverDeckIsometry I M
  rw [hodgeInner_zero_eq_integral, hodgeInner_zero_eq_integral]
  simp_rw [deckZeroForm_apply_zero]
  exact τ.measurePreserving_riemannianVolume.integral_comp
    τ.toDiffeomorph.toHomeomorph.measurableEmbedding (fun z ↦ α.val z 0 * β.val z 0)

omit [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma hodgeLaplacian_deckZeroForm
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (α : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0) :
    SmoothForm.hodgeLaplacian (orientationCoverOrientation I M) h0m (deckZeroForm I M α) =
      deckZeroForm I M (SmoothForm.hodgeLaplacian (orientationCoverOrientation I M) h0m α) := by
  let W := OrientationCoverWithMetric I M
  let oW := orientationCoverOrientation I M
  let τ := orientationCoverDeckIsometry I M
  have hiso : IsLocalRiemannianIsometry I I τ := τ.isLocalRiemannianIsometry
  let f : W → ℝ := fun z ↦ α.val z 0
  have hf_sm : ContMDiff I 𝓘(ℝ) ∞ f :=
    isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction α.val ▸ α.isSmoothForm)
  refine SmoothBundleForm.ext fun y v ↦ ?_
  rw [Subsingleton.elim v 0]
  have h1 := congrFun (SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami oW h0m
    (deckZeroForm I M α)) y
  have h1' := congrFun (congrArg DFunLike.coe h1) (0 : Fin 0 → TangentSpace I y)
  simp only [RoughForm.ofFunction_apply, Pi.neg_apply, deckZeroForm_apply_zero] at h1'
  have h2 := congrFun (SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami oW h0m α) (τ y)
  have h2' := congrFun (congrArg DFunLike.coe h2) (0 : Fin 0 → TangentSpace I (τ y))
  simp only [RoughForm.ofFunction_apply, Pi.neg_apply] at h2'
  rw [deckZeroForm_apply_zero, h1', h2']
  exact congrArg Neg.neg (hiso.laplaceBeltrami_comp (x := y) ((hf_sm.of_le (by simp)) (τ y)))

variable (I M) in
/-- Isometric deck involution on `HodgeL2 (orientationCoverOrientation I M) h0m`. -/
def deckHodgeL2 [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    HodgeL2 (orientationCoverOrientation I M) h0m ≃ₗᵢ[ℝ]
      HodgeL2 (orientationCoverOrientation I M) h0m :=
  let oW := orientationCoverOrientation I M
  let T : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0 →ₗ[ℝ] HodgeL2 oW h0m :=
    (toH oW h0m).comp (deckZeroForm I M)
  have hT_norm : ∀ α, ‖T α‖ ≤ 1 * ‖toH oW h0m α‖ := fun α ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), LinearMap.comp_apply, norm_toH_sq,
      norm_toH_sq, hodgeInner_deckZeroForm]
  let F : HodgeL2 oW h0m →L[ℝ] HodgeL2 oW h0m := T.extendOfNorm (toH oW h0m)
  have hF_toH : ∀ α, F (toH oW h0m α) = toH oW h0m (deckZeroForm I M α) :=
    LinearMap.extendOfNorm_eq (denseRange_toH oW h0m) ⟨1, hT_norm⟩
  have hFF : ∀ x, F (F x) = x := fun x ↦ by
    refine (denseRange_toH oW h0m).induction_on x
      (isClosed_eq (F.continuous.comp F.continuous) continuous_id) fun α ↦ ?_
    rw [hF_toH, hF_toH, deckZeroForm_deckZeroForm]
  have hF_norm : ∀ x, ‖F x‖ = ‖x‖ := fun x ↦ by
    refine (denseRange_toH oW h0m).induction_on x
      (isClosed_eq F.continuous.norm continuous_norm) fun α ↦ ?_
    rw [hF_toH, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toH_sq, norm_toH_sq,
      hodgeInner_deckZeroForm]
  { toLinearMap := F.toLinearMap
    invFun := F
    left_inv := hFF
    right_inv := hFF
    norm_map' := hF_norm }

omit [T2Space M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem deckHodgeL2_toH [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (α : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0) :
    deckHodgeL2 I M h0m (toH (orientationCoverOrientation I M) h0m α) =
      toH (orientationCoverOrientation I M) h0m (deckZeroForm I M α) :=
  LinearMap.extendOfNorm_eq (denseRange_toH _ h0m)
    ⟨1, fun _β ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), LinearMap.comp_apply,
        norm_toH_sq, norm_toH_sq, hodgeInner_deckZeroForm]⟩ α

omit [T2Space M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem deckHodgeL2_involutive [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (x : HodgeL2 (orientationCoverOrientation I M) h0m) :
    deckHodgeL2 I M h0m (deckHodgeL2 I M h0m x) = x :=
  (deckHodgeL2 I M h0m).left_inv x

variable (I M) in
/-- Isometric deck involution on `HodgeH1 (orientationCoverOrientation I M) h0m`. -/
def deckHodgeH1 [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    HodgeH1 (orientationCoverOrientation I M) h0m ≃ₗᵢ[ℝ]
      HodgeH1 (orientationCoverOrientation I M) h0m :=
  let oW := orientationCoverOrientation I M
  let T : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0 →ₗ[ℝ] HodgeH1 oW h0m :=
    (toV oW h0m).comp (deckZeroForm I M)
  have hnorm_eq : ∀ α, ‖T α‖ = ‖toV oW h0m α‖ := fun α ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), LinearMap.comp_apply, norm_toV_sq,
      norm_toV_sq, hodgeLaplacian_deckZeroForm, hodgeInner_deckZeroForm, hodgeInner_deckZeroForm]
  let F : HodgeH1 oW h0m →L[ℝ] HodgeH1 oW h0m := T.extendOfNorm (toV oW h0m)
  have hF_toV : ∀ α, F (toV oW h0m α) = toV oW h0m (deckZeroForm I M α) :=
    LinearMap.extendOfNorm_eq (denseRange_toV oW h0m)
      ⟨1, fun α ↦ by rw [one_mul, hnorm_eq]⟩
  have hFF : ∀ w, F (F w) = w := fun w ↦ by
    refine (denseRange_toV oW h0m).induction_on w
      (isClosed_eq (F.continuous.comp F.continuous) continuous_id) fun α ↦ ?_
    rw [hF_toV, hF_toV, deckZeroForm_deckZeroForm]
  have hF_norm : ∀ w, ‖F w‖ = ‖w‖ := fun w ↦ by
    refine (denseRange_toV oW h0m).induction_on w
      (isClosed_eq F.continuous.norm continuous_norm) fun α ↦ ?_
    simpa only [F, T, LinearMap.comp_apply, hF_toV] using hnorm_eq α
  { toLinearMap := F.toLinearMap
    invFun := F
    left_inv := hFF
    right_inv := hFF
    norm_map' := hF_norm }

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem deckHodgeH1_toV [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (α : SmoothForm I (OrientationCoverWithMetric I M) ℝ 0) :
    deckHodgeH1 I M h0m (toV (orientationCoverOrientation I M) h0m α) =
      toV (orientationCoverOrientation I M) h0m (deckZeroForm I M α) :=
  LinearMap.extendOfNorm_eq (denseRange_toV _ h0m)
    ⟨1, fun β ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), LinearMap.comp_apply,
        norm_toV_sq, norm_toV_sq, hodgeLaplacian_deckZeroForm, hodgeInner_deckZeroForm,
        hodgeInner_deckZeroForm]⟩ α

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem deckHodgeH1_involutive [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (w : HodgeH1 (orientationCoverOrientation I M) h0m) :
    deckHodgeH1 I M h0m (deckHodgeH1 I M h0m w) = w :=
  (deckHodgeH1 I M h0m).left_inv w

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem hodgeInc_deckHodgeH1 [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (w : HodgeH1 (orientationCoverOrientation I M) h0m) :
    hodgeInc (orientationCoverOrientation I M) h0m (deckHodgeH1 I M h0m w) =
      deckHodgeL2 I M h0m (hodgeInc (orientationCoverOrientation I M) h0m w) := by
  let oW := orientationCoverOrientation I M
  refine (denseRange_toV oW h0m).induction_on w
    (isClosed_eq ((hodgeInc oW h0m).continuous.comp (deckHodgeH1 I M h0m).continuous)
      ((deckHodgeL2 I M h0m).continuous.comp (hodgeInc oW h0m).continuous)) fun α ↦ ?_
  rw [deckHodgeH1_toV, hodgeInc_toV, hodgeInc_toV, deckHodgeL2_toH]

variable (I M) in
private def pullbackContinuousMapToLp :
    C(M, ℝ) →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I (OrientationCoverWithMetric I M)) where
  toFun f := ContinuousMap.toLp 2 (riemannianVolume I (OrientationCoverWithMetric I M)) ℝ
    ⟨f ∘ orientationCoverProj I M,
      f.continuous.comp (contMDiff_orientationCoverProj I M).continuous⟩
  map_add' f g := by rw [← map_add]; congr 1
  map_smul' r f := by rw [← map_smul]; congr 1

variable (I M) in
omit [I.Boundaryless] in
private lemma norm_pullbackContinuousMapToLp_le (f : C(M, ℝ)) :
    ‖pullbackContinuousMapToLp I M f‖ ≤
      Real.sqrt 2 * ‖ContinuousMap.toLp 2 (riemannianVolume I M) ℝ f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt zero_le_two,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [pullbackContinuousMapToLp, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.inner_toLp, ContinuousMap.coe_mk, Function.comp_apply, conj_trivial]
  exact (integral_comp_orientationCoverProj (fun x ↦ f x * f x)
    (f.continuous.mul f.continuous)).le

variable (I M) in
/-- Pullback of `Lp ℝ 2 (riemannianVolume I M)` into `HodgeL2` on the orientation double cover. -/
def pullbackLpToHodgeL2 [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    Lp ℝ 2 (riemannianVolume I M) →L[ℝ] HodgeL2 (orientationCoverOrientation I M) h0m :=
  have _ : MetrizableSpace M := Manifold.metrizableSpace I M
  let P : Lp ℝ 2 (riemannianVolume I M) →L[ℝ]
      Lp ℝ 2 (riemannianVolume I (OrientationCoverWithMetric I M)) :=
    (pullbackContinuousMapToLp I M).extendOfNorm
      (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ).toLinearMap
  ((hodgeL2ZeroEquivLp (orientationCoverOrientation I M)
    h0m).symm.toLinearIsometry.toContinuousLinearMap).comp P

omit [I.Boundaryless] in
private lemma pullbackLpToHodgeL2_toLp [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) (f : C(M, ℝ)) :
    pullbackLpToHodgeL2 I M h0m (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ f) =
      (hodgeL2ZeroEquivLp (orientationCoverOrientation I M) h0m).symm
        (pullbackContinuousMapToLp I M f) := by
  have _ : MetrizableSpace M := Manifold.metrizableSpace I M
  have hT_dense : DenseRange (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ) :=
    ContinuousMap.toLp_denseRange ℝ (riemannianVolume I M) (p := 2) ℝ (by norm_num)
  change (hodgeL2ZeroEquivLp (orientationCoverOrientation I M) h0m).symm
      (((pullbackContinuousMapToLp I M).extendOfNorm
        (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ).toLinearMap)
        (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ f)) = _
  exact congrArg (hodgeL2ZeroEquivLp (orientationCoverOrientation I M) h0m).symm
    (LinearMap.extendOfNorm_eq hT_dense ⟨Real.sqrt 2, norm_pullbackContinuousMapToLp_le I M⟩ f)

omit [I.Boundaryless] in
theorem norm_pullbackLpToHodgeL2 [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (u : Lp ℝ 2 (riemannianVolume I M)) :
    ‖pullbackLpToHodgeL2 I M h0m u‖ = Real.sqrt 2 * ‖u‖ := by
  let oW := orientationCoverOrientation I M
  have _ : MetrizableSpace M := Manifold.metrizableSpace I M
  have hT_dense : DenseRange (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ) :=
    ContinuousMap.toLp_denseRange ℝ (riemannianVolume I M) (p := 2) ℝ (by norm_num)
  refine hT_dense.induction_on u
    (isClosed_eq (pullbackLpToHodgeL2 I M h0m).continuous.norm
      (continuous_const.mul continuous_norm)) fun f ↦ ?_
  rw [pullbackLpToHodgeL2_toLp, (hodgeL2ZeroEquivLp oW h0m).symm.norm_map,
    ← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt zero_le_two,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [pullbackContinuousMapToLp, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.inner_toLp, ContinuousMap.coe_mk, Function.comp_apply, conj_trivial]
  exact integral_comp_orientationCoverProj (fun x ↦ f x * f x) (f.continuous.mul f.continuous)

omit [I.Boundaryless] in
theorem pullbackLpToHodgeL2_toLp_ofSmooth [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (f : C^∞⟮I, M; ℝ⟯) :
    pullbackLpToHodgeL2 I M h0m
        (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (ContinuousMap.ofClass f)) =
      toH (orientationCoverOrientation I M) h0m
        (SmoothForm.ofFunction
          (f.comp ⟨orientationCoverProj I M, contMDiff_orientationCoverProj I M⟩)) := by
  let oW := orientationCoverOrientation I M
  apply (hodgeL2ZeroEquivLp oW h0m).injective
  rw [hodgeL2ZeroEquivLp_toH_ofFunction, pullbackLpToHodgeL2_toLp,
    (hodgeL2ZeroEquivLp oW h0m).apply_symm_apply]
  rfl

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma deckHodgeL2_symm_toLp [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (h : C(OrientationCoverWithMetric I M, ℝ)) :
    let W := OrientationCoverWithMetric I M
    let oW := orientationCoverOrientation I M
    deckHodgeL2 I M h0m ((hodgeL2ZeroEquivLp oW h0m).symm
      (ContinuousMap.toLp 2 (riemannianVolume I W) ℝ h)) =
    (hodgeL2ZeroEquivLp oW h0m).symm (ContinuousMap.toLp 2 (riemannianVolume I W) ℝ
      ⟨h ∘ orientationCoverDeckIsometry I M,
        h.continuous.comp (orientationCoverDeckIsometry I M).toDiffeomorph.continuous⟩) := by
  let W := OrientationCoverWithMetric I M
  let oW := orientationCoverOrientation I M
  let T_W : C(W, ℝ) →L[ℝ] Lp ℝ 2 (riemannianVolume I W) :=
    ContinuousMap.toLp 2 (riemannianVolume I W) ℝ
  let hτ : C(W, ℝ) := ⟨h ∘ orientationCoverDeckIsometry I M,
    h.continuous.comp (orientationCoverDeckIsometry I M).toDiffeomorph.continuous⟩
  rw [← sub_eq_zero]
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  let δ : ℝ := ε / (2 * (‖T_W‖ + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨g, hg, _⟩ := h.continuous.exists_contMDiff_approx I (⊤ : ℕ∞) continuous_const
    (fun _ ↦ hδ_pos)
  let gC : C(W, ℝ) := ContinuousMap.ofClass g
  have hgh_norm : ‖h - gC‖ ≤ δ :=
    (ContinuousMap.norm_le _ hδ_pos.le).mpr fun y ↦ by
      rw [sub_apply, ← dist_eq_norm, dist_comm]
      exact (hg y).le
  let gτ_sm : C^∞⟮I, W; ℝ⟯ :=
    g.comp ⟨orientationCoverDeckIsometry I M,
      (orientationCoverDeckIsometry I M).toDiffeomorph.contMDiff⟩
  let gτ : C(W, ℝ) := ContinuousMap.ofClass gτ_sm
  have hgτ_norm : ‖gτ - hτ‖ ≤ δ :=
    (ContinuousMap.norm_le _ hδ_pos.le).mpr fun y ↦ by
      rw [sub_apply, ← dist_eq_norm]
      exact (hg (orientationCoverDeckIsometry I M y)).le
  have hsm_eq : deckHodgeL2 I M h0m ((hodgeL2ZeroEquivLp oW h0m).symm (T_W gC)) =
      (hodgeL2ZeroEquivLp oW h0m).symm (T_W gτ) := by
    dsimp only [T_W, gC, gτ]
    rw [← hodgeL2ZeroEquivLp_toH_ofFunction oW h0m g,
      ← hodgeL2ZeroEquivLp_toH_ofFunction oW h0m gτ_sm,
      (hodgeL2ZeroEquivLp oW h0m).symm_apply_apply,
      (hodgeL2ZeroEquivLp oW h0m).symm_apply_apply, deckHodgeL2_toH]
    refine congrArg (toH oW h0m) ?_
    refine SmoothBundleForm.ext fun y v ↦ ?_
    rw [Subsingleton.elim v 0, deckZeroForm_apply_zero]
    have hL := congrFun (SmoothForm.ofFunction_apply_zero g) (orientationCoverDeckIsometry I M y)
    have hR := congrFun (SmoothForm.ofFunction_apply_zero gτ_sm) y
    exact hL.trans hR.symm
  have hdiff1 : ‖deckHodgeL2 I M h0m ((hodgeL2ZeroEquivLp oW h0m).symm (T_W h)) -
      deckHodgeL2 I M h0m ((hodgeL2ZeroEquivLp oW h0m).symm (T_W gC))‖ < ε / 2 := by
    rw [← map_sub, ← map_sub, (deckHodgeL2 I M h0m).norm_map,
      (hodgeL2ZeroEquivLp oW h0m).symm.norm_map, ← map_sub]
    calc ‖T_W (h - gC)‖ ≤ ‖T_W‖ * ‖h - gC‖ := T_W.le_opNorm _
      _ ≤ ‖T_W‖ * δ := mul_le_mul_of_nonneg_left hgh_norm (norm_nonneg T_W)
      _ < (‖T_W‖ + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one ‖T_W‖) hδ_pos
      _ = ε / 2 := by dsimp [δ]; field_simp
  have hdiff2 : ‖deckHodgeL2 I M h0m ((hodgeL2ZeroEquivLp oW h0m).symm (T_W gC)) -
      (hodgeL2ZeroEquivLp oW h0m).symm (T_W hτ)‖ < ε / 2 := by
    rw [hsm_eq, ← map_sub, (hodgeL2ZeroEquivLp oW h0m).symm.norm_map, ← map_sub]
    calc ‖T_W (gτ - hτ)‖ ≤ ‖T_W‖ * ‖gτ - hτ‖ := T_W.le_opNorm _
      _ ≤ ‖T_W‖ * δ := mul_le_mul_of_nonneg_left hgτ_norm (norm_nonneg T_W)
      _ < (‖T_W‖ + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one ‖T_W‖) hδ_pos
      _ = ε / 2 := by dsimp [δ]; field_simp
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (deckHodgeL2 I M h0m ((hodgeL2ZeroEquivLp oW h0m).symm (T_W h)))
    (deckHodgeL2 I M h0m ((hodgeL2ZeroEquivLp oW h0m).symm (T_W gC)))
    ((hodgeL2ZeroEquivLp oW h0m).symm (T_W hτ))
  exact le_of_lt (htri.trans_lt ((add_lt_add hdiff1 hdiff2).trans_eq (add_halves ε)))

omit [I.Boundaryless] in
theorem deckHodgeL2_pullbackLpToHodgeL2 [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (u : Lp ℝ 2 (riemannianVolume I M)) :
    deckHodgeL2 I M h0m (pullbackLpToHodgeL2 I M h0m u) = pullbackLpToHodgeL2 I M h0m u := by
  let W := OrientationCoverWithMetric I M
  let oW := orientationCoverOrientation I M
  let proj := orientationCoverProj I M
  have _ : MetrizableSpace M := Manifold.metrizableSpace I M
  have hT_dense : DenseRange (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ) :=
    ContinuousMap.toLp_denseRange ℝ (riemannianVolume I M) (p := 2) ℝ (by norm_num)
  refine hT_dense.induction_on u
    (isClosed_eq ((deckHodgeL2 I M h0m).continuous.comp (pullbackLpToHodgeL2 I M h0m).continuous)
      (pullbackLpToHodgeL2 I M h0m).continuous) fun f ↦ ?_
  let g_cont : C(W, ℝ) :=
    ⟨f ∘ proj, f.continuous.comp (contMDiff_orientationCoverProj I M).continuous⟩
  have hP_eq : pullbackLpToHodgeL2 I M h0m
      (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ f) =
      (hodgeL2ZeroEquivLp oW h0m).symm
        (ContinuousMap.toLp 2 (riemannianVolume I W) ℝ g_cont) :=
    pullbackLpToHodgeL2_toLp h0m f
  rw [hP_eq, deckHodgeL2_symm_toLp h0m g_cont]
  refine congrArg (hodgeL2ZeroEquivLp oW h0m).symm
    (congrArg (ContinuousMap.toLp 2 (riemannianVolume I W) ℝ) ?_)
  ext y
  change f (orientationCoverProj I M (orientationCoverDeckIsometry I M y)) =
    f (orientationCoverProj I M y)
  rw [orientationCoverProj_deck]

variable (I M) in
/-- Isometric equivalence identifying `Lp ℝ 2 (riemannianVolume I M)` with the `τ`-even `L²`
subspace on `OrientationCoverWithMetric I M`. -/
def lpEquivEvenHodgeL2 [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    Lp ℝ 2 (riemannianVolume I M) ≃ₗᵢ[ℝ]
      LinearMap.ker ((deckHodgeL2 I M h0m).toLinearMap - LinearMap.id) :=
  let W := OrientationCoverWithMetric I M
  let oW := orientationCoverOrientation I M
  let proj := orientationCoverProj I M
  let EPos := LinearMap.ker ((deckHodgeL2 I M h0m).toLinearMap - LinearMap.id)
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  let F : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] EPos :=
    (c • pullbackLpToHodgeL2 I M h0m).codRestrict EPos fun u ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
      change deckHodgeL2 I M h0m (c • pullbackLpToHodgeL2 I M h0m u) -
          c • pullbackLpToHodgeL2 I M h0m u = 0
      rw [map_smul, deckHodgeL2_pullbackLpToHodgeL2, sub_self]
  have hF_norm : ∀ u, ‖F u‖ = ‖u‖ := fun u ↦ by
    change ‖c • pullbackLpToHodgeL2 I M h0m u‖ = ‖u‖
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, norm_pullbackLpToHodgeL2, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two), one_mul]
  let Fli : Lp ℝ 2 (riemannianVolume I M) →ₗᵢ[ℝ] EPos :=
    { toLinearMap := F.toLinearMap
      norm_map' := hF_norm }
  have hF_surj : Function.Surjective F := by
    have hclosed : IsClosed (Set.range F) := Fli.isometry.isClosedEmbedding.isClosed_range
    rw [← Set.range_eq_univ, ← hclosed.closure_eq]
    let PPos : HodgeL2 oW h0m →L[ℝ] EPos :=
      ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (HodgeL2 oW h0m) +
        (deckHodgeL2 I M h0m).toLinearIsometry.toContinuousLinearMap)).codRestrict EPos fun x ↦ by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
        change deckHodgeL2 I M h0m ((1 / 2 : ℝ) • (x + deckHodgeL2 I M h0m x)) -
            (1 / 2 : ℝ) • (x + deckHodgeL2 I M h0m x) = 0
        rw [map_smul, map_add, deckHodgeL2_involutive h0m,
          add_comm (deckHodgeL2 I M h0m x) x, sub_self]
    have hPPos_surj : Function.Surjective PPos := fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext <| by
      have hTx : deckHodgeL2 I M h0m x = x := sub_eq_zero.mp hx
      change (1 / 2 : ℝ) • (x + deckHodgeL2 I M h0m x) = x
      rw [hTx, ← two_smul ℝ x, smul_smul]; norm_num⟩
    have hdense_H : DenseRange (toH oW h0m) := denseRange_toH oW h0m
    have hdense_P : DenseRange (PPos ∘ toH oW h0m) :=
      hPPos_surj.denseRange.comp hdense_H PPos.continuous
    refine (hdense_P.mono ?_).closure_eq
    rintro _ ⟨α, rfl⟩
    let fW : W → ℝ := fun y ↦
      (1 / 2 : ℝ) * (α.val y 0 + α.val (orientationCoverDeckIsometry I M y) 0)
    have hfW_sm : ContMDiff I 𝓘(ℝ) ∞ fW :=
      contMDiff_const.mul ((isSmoothForm_ofFunction_iff.1
        (RoughForm.eq_ofFunction α.val ▸ α.isSmoothForm)).add
        ((isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction α.val ▸ α.isSmoothForm)).comp
          (orientationCoverDeckIsometry I M).toDiffeomorph.contMDiff))
    have hfW_deck : ∀ y : W, fW (orientationCoverDeckIsometry I M y) = fW y := fun y ↦ by
      dsimp only [fW]
      rw [orientationCoverDeckIsometry_involutive, add_comm]
    let fM : M → ℝ := fun x ↦ fW (orientationCoverProj_surjective I M x).choose
    have hfM_comp : ∀ y : W, fM (proj y) = fW y := fun y ↦ by
      dsimp only [fM]
      have hpi : proj (orientationCoverProj_surjective I M (proj y)).choose = proj y :=
        (orientationCoverProj_surjective I M (proj y)).choose_spec
      rcases VectorBundleOrientationCover.eq_or_eq_deck
          (Fintype.card_fin (Module.finrank ℝ E)) hpi with heq | heq
      · exact congrArg fW (WithMetric.ofWithMetric_injective heq)
      · have hdeck : (orientationCoverProj_surjective I M (proj y)).choose =
            orientationCoverDeckIsometry I M y :=
          WithMetric.ofWithMetric_injective
            (by simpa [orientationCoverDeckIsometry_apply] using heq)
        rw [hdeck, hfW_deck]
    have hfM_sm : ContMDiff I 𝓘(ℝ) ∞ fM := by
      intro x₀
      obtain ⟨y₀, rfl⟩ := orientationCoverProj_surjective I M x₀
      let hp := (OrientationCover.isCoveringMap_proj I M).isLocalHomeomorph
      let L := hp.localInverseAt y₀.ofWithMetric
      let s : M → W := WithMetric.toWithMetric (orientationCoverMetric I M) ∘ L
      have hx₀_src : proj y₀ ∈ L.source := by
        simpa only [proj, orientationCoverProj_def, Function.comp_apply] using
          hp.apply_self_mem_localInverseAt_source (x := y₀.ofWithMetric)
      have hs_on : ContMDiffOn I I ∞ s L.source :=
        WithMetric.contMDiff_toWithMetric.comp_contMDiffOn
          (hp.contMDiffOn_chartedSpaceComap_iff.2 ⟨L.continuousOn,
            contMDiffOn_id.congr fun z hz ↦ hp.apply_localInverseAt_of_mem hz⟩)
      have hs_at : ContMDiffAt I I ∞ s (proj y₀) :=
        hs_on.contMDiffAt (L.open_source.mem_nhds hx₀_src)
      refine (hfW_sm.contMDiffAt.comp (proj y₀) hs_at).congr_of_eventuallyEq ?_
      filter_upwards [L.open_source.mem_nhds hx₀_src] with z hz
      have hpi_s : proj (s z) = z :=
        (orientationCoverProj_toWithMetric I M (L z)).trans (hp.apply_localInverseAt_of_mem hz)
      change fM z = fW (s z)
      rw [← hfM_comp (s z), hpi_s]
    let gM : C^∞⟮I, M; ℝ⟯ := ⟨fM, hfM_sm⟩
    refine ⟨Real.sqrt 2 • ContinuousMap.toLp 2 (riemannianVolume I M) ℝ
        (ContinuousMap.ofClass gM), Subtype.ext ?_⟩
    change c • pullbackLpToHodgeL2 I M h0m
        (Real.sqrt 2 • ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (ContinuousMap.ofClass gM)) =
      (1 / 2 : ℝ) • (toH oW h0m α + deckHodgeL2 I M h0m (toH oW h0m α))
    rw [map_smul, smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two), one_smul,
      pullbackLpToHodgeL2_toLp_ofSmooth, deckHodgeL2_toH, ← map_add, ← map_smul]
    refine congrArg (toH oW h0m) ?_
    refine SmoothBundleForm.ext fun y v ↦ ?_
    rw [Subsingleton.elim v 0]
    let projMap : C^∞⟮I, W; I, M⟯ := ⟨proj, contMDiff_orientationCoverProj I M⟩
    have hL : (SmoothForm.ofFunction (gM.comp projMap)).val y 0 = fM (proj y) :=
      congrFun (SmoothForm.ofFunction_apply_zero (gM.comp projMap)) y
    change (SmoothForm.ofFunction (gM.comp projMap)).val y 0 = _
    rw [hL, hfM_comp]
    simp only [fW, Submodule.coe_smul, Pi.smul_apply, smul_apply, Submodule.coe_add, Pi.add_apply,
      add_apply, deckZeroForm_apply_zero, smul_eq_mul]
  { toLinearEquiv := LinearEquiv.ofBijective F.toLinearMap ⟨Fli.injective, hF_surj⟩
    norm_map' := hF_norm }

omit [I.Boundaryless] in
/-- Evaluating `lpEquivEvenHodgeL2 I M h0m u` in `HodgeL2` gives
`(Real.sqrt 2)⁻¹ • pullbackLpToHodgeL2 I M h0m u`. -/
@[simp]
theorem coe_lpEquivEvenHodgeL2_apply [NeZero (Module.finrank ℝ E)]
    (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E)
    (u : Lp ℝ 2 (riemannianVolume I M)) :
    ((lpEquivEvenHodgeL2 I M h0m u :
      LinearMap.ker ((deckHodgeL2 I M h0m).toLinearMap - LinearMap.id)) :
      HodgeL2 (orientationCoverOrientation I M) h0m) =
      (Real.sqrt 2)⁻¹ • pullbackLpToHodgeL2 I M h0m u := by rfl

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The `τ`-odd `L²` subspace on `OrientationCoverWithMetric I M` is infinite-dimensional
whenever `0 < Module.finrank ℝ E` and `Nonempty M`. -/
theorem exists_infinite_orthogonal_oddHodgeL2 [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) (h0m : 0 + Module.finrank ℝ E = Module.finrank ℝ E) :
    let _ : NeZero (Module.finrank ℝ E) := ⟨hdim.ne'⟩
    ¬ FiniteDimensional ℝ
      (LinearMap.ker ((deckHodgeL2 I M h0m).toLinearMap + LinearMap.id)) := by
  intro _
  let W := OrientationCoverWithMetric I M
  let oW := orientationCoverOrientation I M
  let τ := orientationCoverDeckIsometry I M
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨y₀, _⟩ := orientationCoverProj_surjective I M x₀
  obtain ⟨O₁, O₂, hO₁_open, hO₂_open, hy₀_O₁, hτy₀_O₂, hdisj⟩ :=
    t2_separation (orientationCoverDeckIsometry_ne_self I M y₀).symm
  let V : Opens W := ⟨O₁ ∩ τ ⁻¹' O₂, hO₁_open.inter (hO₂_open.preimage τ.toDiffeomorph.continuous)⟩
  have hy₀_V : y₀ ∈ (V : Set W) := ⟨hy₀_O₁, hτy₀_O₂⟩
  have hV_disj : Disjoint (V : Set W) (τ '' (V : Set W)) := by
    rw [Set.disjoint_left]
    rintro z hz ⟨w, hw, rfl⟩
    exact hdisj.le_bot ⟨hz.1, hw.2⟩
  let _ : LindelofSpace W := isLindelof_univ_iff.mp isCompact_univ.isLindelof
  obtain ⟨A, hA_open, hA_sub, hA_ne, hA_disj, _⟩ :=
    exists_pairwise_disjoint_open_in_opens (I := I) hdim ⟨y₀, hy₀_V⟩
  have hc_ne : ∀ k, ∃ c_k : W, c_k ∈ A k := hA_ne
  choose c hc_mem using hc_ne
  have hbump : ∀ k, ∃ g : SmoothBumpFunction I (c k), tsupport g ⊆ A k := fun k ↦
    ((SmoothBumpFunction.nhds_basis_tsupport (I := I) (c k)).mem_iff.mp
      ((hA_open k).mem_nhds (hc_mem k))).imp fun _ h ↦ h.2
  choose g hg_supp using hbump
  let h : ℕ → C^∞⟮I, W; ℝ⟯ := fun k ↦
    ⟨fun y ↦ g k y - g k (τ y),
      (g k).contMDiff.sub ((g k).contMDiff.comp τ.toDiffeomorph.contMDiff)⟩
  let ENeg := LinearMap.ker ((deckHodgeL2 I M h0m).toLinearMap + LinearMap.id)
  let w : ℕ → ENeg := fun k ↦ ⟨toH oW h0m (SmoothForm.ofFunction (h k)), by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
    change deckHodgeL2 I M h0m (toH oW h0m (SmoothForm.ofFunction (h k))) +
        toH oW h0m (SmoothForm.ofFunction (h k)) = 0
    rw [deckHodgeL2_toH, ← map_add]
    have hsum0 : deckZeroForm I M (SmoothForm.ofFunction (h k)) +
        SmoothForm.ofFunction (h k) = 0 := by
      refine SmoothBundleForm.ext fun y v ↦ ?_
      rw [Subsingleton.elim v 0]
      change (deckZeroForm I M (SmoothForm.ofFunction (h k))).val y 0 +
          (SmoothForm.ofFunction (h k)).val y 0 = 0
      rw [deckZeroForm_apply_zero]
      have ha : (SmoothForm.ofFunction (h k)).val (τ y) 0 = g k (τ y) - g k (τ (τ y)) :=
        congrFun (SmoothForm.ofFunction_apply_zero (h k)) (τ y)
      have hb : (SmoothForm.ofFunction (h k)).val y 0 = g k y - g k (τ y) :=
        congrFun (SmoothForm.ofFunction_apply_zero (h k)) y
      rw [ha, hb, orientationCoverDeckIsometry_involutive]
      ring
    rw [hsum0, map_zero]⟩
  have hw_orth : Pairwise (fun j k ↦ ⟪w j, w k⟫_ℝ = 0) := by
    intro j k hjk
    change ⟪toH oW h0m (SmoothForm.ofFunction (h j)),
      toH oW h0m (SmoothForm.ofFunction (h k))⟫_ℝ = 0
    rw [inner_toH, hodgeInner_zero_eq_integral]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have ha : (SmoothForm.ofFunction (h j)).val y 0 = g j y - g j (τ y) :=
      congrFun (SmoothForm.ofFunction_apply_zero (h j)) y
    have hb : (SmoothForm.ofFunction (h k)).val y 0 = g k y - g k (τ y) :=
      congrFun (SmoothForm.ofFunction_apply_zero (h k)) y
    dsimp only
    rw [ha, hb]
    by_cases hyj : y ∈ A j ∪ τ '' A j
    · have hyk_not : y ∉ A k ∪ τ '' A k := by
        rcases hyj with hyj | ⟨u, huj, rfl⟩
        · rintro (hyk | ⟨v, hvk, hyv⟩)
          · exact (hA_disj hjk).le_bot ⟨hyj, hyk⟩
          · rw [← hyv] at hyj
            exact hV_disj.le_bot ⟨hA_sub j hyj, ⟨v, hA_sub k hvk, rfl⟩⟩
        · rintro (hyk | ⟨v, hvk, hyv⟩)
          · exact hV_disj.le_bot ⟨hA_sub k hyk, ⟨u, hA_sub j huj, rfl⟩⟩
          · have huv : u = v := τ.toDiffeomorph.injective hyv.symm
            subst huv
            exact (hA_disj hjk).le_bot ⟨huj, hvk⟩
      have h1 : g k y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hyk_not (Or.inl (hg_supp k hm))
      have h2 : g k (τ y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hyk_not (Or.inr ⟨τ y, hg_supp k hm, orientationCoverDeckIsometry_involutive I M y⟩)
      simp [h1, h2]
    · have h1 : g j y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hyj (Or.inl (hg_supp j hm))
      have h2 : g j (τ y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hyj (Or.inr ⟨τ y, hg_supp j hm, orientationCoverDeckIsometry_involutive I M y⟩)
      simp [h1, h2]
  have hw_ne : ∀ k, w k ≠ 0 := fun k h0 ↦ by
    have hval0' : toH oW h0m (SmoothForm.ofFunction (h k)) = toH oW h0m 0 := by
      rw [map_zero]
      exact congrArg Subtype.val h0
    have hval0 : SmoothForm.ofFunction (h k) = 0 := toH_injective oW h0m hval0'
    have hpt := congrFun (SmoothForm.ofFunction_apply_zero (h k)) (c k)
    rw [hval0] at hpt
    change (0 : ℝ) = h k (c k) at hpt
    dsimp only [h] at hpt
    have hpt' : (0 : ℝ) = g k (c k) - g k (τ (c k)) := hpt
    have hτck : g k (τ (c k)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hV_disj.le_bot ⟨hA_sub k (hg_supp k hm), ⟨c k, hA_sub k (hc_mem k), rfl⟩⟩
    rw [(g k).eq_one, hτck, sub_zero] at hpt'
    exact one_ne_zero hpt'.symm
  intro hfin
  have hli : LinearIndependent ℝ w := linearIndependent_of_ne_zero_of_inner_eq_zero hw_ne hw_orth
  have _ : Finite ℕ := hli.finite
  exact not_finite ℕ

end DeckOperators

end TauCeti.Manifold
