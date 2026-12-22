/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import Mathlib.Geometry.Convex.Cone.Dual

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Cone Bipolar Theorem in Dual Pairs and Compatible Topologies

This module proves the bipolar theorem for pointed convex cones in arbitrary real dual pairs
`(E, F)` paired by a bilinear form `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`, without requiring Hausdorffness or
normed/Banach structure:

1. **Weak topology compatibility**: `LinearMap.isCompatibleTopology_weakBilin` shows that the weak
   topology `σ(E, F; B)` (`WeakBilin.instTopologicalSpace B`) is a locally convex vector topology
   compatible with `B` in the sense of `LinearMap.IsCompatibleTopology`.
2. **Cone bipolar theorem**: `PointedCone.dual_flip_dual_eq_closure_weakBilin` proves that for any
   pointed convex cone `C : PointedCone ℝ E`, its bidual cone
   `(PointedCone.dual B.flip (PointedCone.dual B (C : Set E) : Set F) : Set E)` equals the
   `σ(E, F; B)`-closure of `C`. Consequently, if `C` is closed in `σ(E, F; B)` or in any locally
   convex topology compatible with `B`, then its bidual cone equals `C`
   (`PointedCone.dual_flip_dual_eq_of_isClosed_weakBilin`,
   `PointedCone.dual_flip_dual_eq_of_isClosed_of_isCompatibleTopology`), with symmetric dual-space
   versions for `K : PointedCone ℝ F`.
3. **Non-vacuity and sharpness witnesses on `ℝ × ℝ`**: `PointedCone.nonnegProd_bidual_eq` and
   `PointedCone.rightOpenHalfspaceCone_bidual_ne` verify bipolarity on `[0, ∞) × [0, ∞)` and show
   that closedness is essential on `{(0, 0)} ∪ {(x₁, x₂) | 0 < x₁}`.

## Main declarations

* `LinearMap.isCompatibleTopology_weakBilin`.
* `PointedCone.dual_flip_dual_eq_closure_weakBilin`,
  `PointedCone.dual_flip_dual_eq_of_isClosed_weakBilin`,
  `PointedCone.dual_flip_dual_eq_of_isClosed_of_isCompatibleTopology`,
  `PointedCone.dual_dual_flip_eq_closure_weakBilin`,
  `PointedCone.dual_dual_flip_eq_of_isClosed_weakBilin`,
  `PointedCone.dual_dual_flip_eq_of_isClosed_of_isCompatibleTopology`.
* `PointedCone.r2DotBilin`, `PointedCone.nonnegProd_bidual_eq`,
  `PointedCone.rightOpenHalfspaceCone`, `PointedCone.rightOpenHalfspaceCone_bidual_ne`.

## References

* Pham Duy Khanh, Vu Vinh Huy Khoa, Tran Hong Mo, *Algebraic Farkas Lemma and Strong Duality for
  Perturbed Conic Linear Programming*, arXiv:2601.10390 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set Topology

section CompatibleWeakBilin

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The weak topology `σ(E, F; B)` (`WeakBilin.instTopologicalSpace B`) is compatible with `B`. -/
theorem LinearMap.isCompatibleTopology_weakBilin (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.IsCompatibleTopology (WeakBilin.instTopologicalSpace B : TopologicalSpace E) := by
  have hadd : @IsTopologicalAddGroup E (WeakBilin.instTopologicalSpace B) _ := by
    change IsTopologicalAddGroup (WeakBilin B)
    infer_instance
  have hsmul : @ContinuousSMul 𝕜 E _ _ (WeakBilin.instTopologicalSpace B) := by
    change ContinuousSMul 𝕜 (WeakBilin B)
    infer_instance
  have hlc : @LocallyConvexSpace ℝ E _ _ _ _ (WeakBilin.instTopologicalSpace B) := by
    change LocallyConvexSpace ℝ (WeakBilin B)
    infer_instance
  refine ⟨hadd, hsmul, hlc, fun φ ↦ ⟨fun hφ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
  · let φc : StrongDual 𝕜 (WeakBilin B) :=
      { toLinearMap := LinearMap.comp φ (WeakBilin.linearEquiv B 𝕜).toLinearMap, cont := hφ }
    obtain ⟨y, hy⟩ := LinearMap.IsCompatibleDual.toStrongDual_surjective (WeakBilin.pairing B) φc
    exact ⟨y, fun x ↦ by
      have h := DFunLike.congr_fun hy ((WeakBilin.linearEquiv B 𝕜).symm x)
      exact h.symm⟩
  · have hfun : (fun x : WeakBilin B ↦ φ (WeakBilin.linearEquiv B 𝕜 x)) = fun x ↦ B x y :=
      funext hy
    have hcont : Continuous (fun x : WeakBilin B ↦ φ (WeakBilin.linearEquiv B 𝕜 x)) :=
      hfun ▸ LinearMap.IsWeak.continuous_eval (WeakBilin.pairing B) y
    exact hcont

end CompatibleWeakBilin

namespace PointedCone

section ConeBipolar

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- **Cone Bipolar Theorem in Dual Pairs**: for any pointed convex cone `C` in `E` paired with `F`
via `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`, the bidual cone `C^{**}` equals the `σ(E, F; B)`-closure of `C`. -/
theorem dual_flip_dual_eq_closure_weakBilin (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : PointedCone ℝ E) :
    (dual B.flip (dual B (C : Set E) : Set F) : Set E) =
      @closure E (WeakBilin.instTopologicalSpace B) (C : Set E) := by
  let τ : TopologicalSpace E := WeakBilin.instTopologicalSpace B
  have hcl_conv : Convex ℝ (closure ((WeakBilin.linearEquiv B ℝ).symm '' (C : Set E))) :=
    (C.convex.linear_image (WeakBilin.linearEquiv B ℝ).symm.toLinearMap).closure
  have hmem_iff : ∀ x : E, x ∈ @closure E τ (C : Set E) ↔
      (WeakBilin.linearEquiv B ℝ).symm x ∈
        closure ((WeakBilin.linearEquiv B ℝ).symm '' (C : Set E)) := by
    intro x
    have himg : (WeakBilin.linearEquiv B ℝ).symm '' (C : Set E) = (C : Set E) := by
      change id '' (C : Set E) = (C : Set E)
      exact Set.image_id _
    rw [himg]
    rfl
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx y hy ↦ ?_)
  · by_contra hx_not
    rw [hmem_iff] at hx_not
    obtain ⟨f, u, hfu, hux⟩ :=
      geometric_hahn_banach_closed_point hcl_conv isClosed_closure hx_not
    obtain ⟨y, hy⟩ := LinearMap.IsCompatibleDual.toStrongDual_surjective (WeakBilin.pairing B) f
    have hfy : ∀ v : E, f ((WeakBilin.linearEquiv B ℝ).symm v) = B v y := fun v ↦ by
      have h := DFunLike.congr_fun hy ((WeakBilin.linearEquiv B ℝ).symm v)
      exact h.symm
    have h0u : 0 < u := by
      have h := hfu 0 (subset_closure ⟨0, C.zero_mem, map_zero _⟩)
      rwa [map_zero] at h
    have hy_neg_mem : -y ∈ dual B (C : Set E) := by
      intro v hv
      rw [map_neg, neg_nonneg]
      by_contra! hv_pos
      let t : ℝ := (|u| + 1) / B v y
      have ht_pos : 0 < t := div_pos (by positivity) hv_pos
      have htv : t • v ∈ C := C.smul_mem ht_pos.le hv
      have hlt := hfu ((WeakBilin.linearEquiv B ℝ).symm (t • v)) (subset_closure ⟨t • v, htv, rfl⟩)
      rw [hfy, map_smul, LinearMap.smul_apply, smul_eq_mul] at hlt
      have hmul : t * B v y = |u| + 1 := div_mul_cancel₀ _ hv_pos.ne'
      linarith [le_abs_self u]
    have hx_nonneg : 0 ≤ B x (-y) := hx hy_neg_mem
    rw [map_neg, neg_nonneg] at hx_nonneg
    rw [hfy] at hux
    linarith
  · have hclosed : IsClosed {v : WeakBilin B | 0 ≤ B (WeakBilin.linearEquiv B ℝ v) y} :=
      isClosed_Ici.preimage (LinearMap.IsWeak.continuous_eval (WeakBilin.pairing B) y)
    have hsub : closure ((WeakBilin.linearEquiv B ℝ).symm '' (C : Set E)) ⊆
        {v : WeakBilin B | 0 ≤ B (WeakBilin.linearEquiv B ℝ v) y} :=
      closure_minimal (by rintro _ ⟨v, hv, rfl⟩; exact hy hv) hclosed
    exact hsub ((hmem_iff x).mp hx)

/-- If a pointed convex cone `C` in `E` is closed in `σ(E, F; B)`, then its bidual cone under `B`
equals `C`. -/
theorem dual_flip_dual_eq_of_isClosed_weakBilin (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : PointedCone ℝ E)
    (hC : @IsClosed E (WeakBilin.instTopologicalSpace B) (C : Set E)) :
    (dual B.flip (dual B (C : Set E) : Set F) : Set E) = (C : Set E) := by
  rw [dual_flip_dual_eq_closure_weakBilin B C]
  exact @IsClosed.closure_eq E (WeakBilin.instTopologicalSpace B) _ hC

/-- If a pointed convex cone `C` in `E` is closed in any locally convex topology compatible with
`B`, then its bidual cone under `B` equals `C`. -/
theorem dual_flip_dual_eq_of_isClosed_of_isCompatibleTopology {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    {τ : TopologicalSpace E} (hτ : B.IsCompatibleTopology τ) (C : PointedCone ℝ E)
    (hC : @IsClosed E τ (C : Set E)) :
    (dual B.flip (dual B (C : Set E) : Set F) : Set E) = (C : Set E) := by
  have hweak_closed : @IsClosed E (WeakBilin.instTopologicalSpace B) (C : Set E) :=
    ((B.isCompatibleTopology_weakBilin).isClosed_iff_of_convex hτ C.convex).mpr hC
  exact dual_flip_dual_eq_of_isClosed_weakBilin B C hweak_closed

/-- Dual-space cone bipolar theorem: for any pointed convex cone `K` in `F`, its bidual cone with
respect to `B.flip` equals the `σ(F, E; B.flip)`-closure of `K`. -/
theorem dual_dual_flip_eq_closure_weakBilin (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (K : PointedCone ℝ F) :
    (dual B (dual B.flip (K : Set F) : Set E) : Set F) =
      @closure F (WeakBilin.instTopologicalSpace B.flip) (K : Set F) := by
  simpa using dual_flip_dual_eq_closure_weakBilin B.flip K

/-- If a pointed convex cone `K` in `F` is closed in `σ(F, E; B.flip)`, then its bidual cone
equals `K`. -/
theorem dual_dual_flip_eq_of_isClosed_weakBilin (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (K : PointedCone ℝ F)
    (hK : @IsClosed F (WeakBilin.instTopologicalSpace B.flip) (K : Set F)) :
    (dual B (dual B.flip (K : Set F) : Set E) : Set F) = (K : Set F) :=
  dual_flip_dual_eq_of_isClosed_weakBilin B.flip K hK

/-- If a pointed convex cone `K` in `F` is closed in any locally convex topology compatible with
`B.flip`, then its bidual cone equals `K`. -/
theorem dual_dual_flip_eq_of_isClosed_of_isCompatibleTopology {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    {τ : TopologicalSpace F} (hτ : B.flip.IsCompatibleTopology τ) (K : PointedCone ℝ F)
    (hK : @IsClosed F τ (K : Set F)) :
    (dual B (dual B.flip (K : Set F) : Set E) : Set F) = (K : Set F) :=
  dual_flip_dual_eq_of_isClosed_of_isCompatibleTopology hτ K hK

end ConeBipolar

section Witnesses

/-- Standard Euclidean dot-product bilinear pairing on `ℝ × ℝ`. -/
def r2DotBilin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦ x.1 * y.1 + x.2 * y.2
      map_add' := fun a b ↦ by dsimp; ring
      map_smul' := fun c a ↦ by dsimp; ring }
  map_add' a b := DFunLike.ext _ _ fun y ↦ by dsimp; ring
  map_smul' c a := DFunLike.ext _ _ fun y ↦ by dsimp; ring

@[simp, grind =] lemma r2DotBilin_apply (x y : ℝ × ℝ) :
    r2DotBilin x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- Non-vacuity witness on `ℝ × ℝ`: the nonnegative quadrant `[0, ∞) × [0, ∞)` is closed in the
weak topology and equals its bidual cone. -/
theorem nonnegProd_bidual_eq :
    let Q : PointedCone ℝ (ℝ × ℝ) :=
      { carrier := Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)
        zero_mem' := ⟨le_rfl, le_rfl⟩
        add_mem' := fun hx hy ↦ ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2 hy.2⟩
        smul_mem' := fun c _ hx ↦ ⟨mul_nonneg c.val_nonneg hx.1, mul_nonneg c.val_nonneg hx.2⟩ }
    @IsClosed (ℝ × ℝ) (WeakBilin.instTopologicalSpace r2DotBilin) (Q : Set (ℝ × ℝ)) ∧
      (dual r2DotBilin.flip (dual r2DotBilin (Q : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) =
        (Q : Set (ℝ × ℝ)) := by
  intro Q
  have hQ_closed :
      @IsClosed (ℝ × ℝ) (WeakBilin.instTopologicalSpace r2DotBilin) (Q : Set (ℝ × ℝ)) := by
    have heq : (Q : Set (ℝ × ℝ)) =
        {x : WeakBilin r2DotBilin | 0 ≤ r2DotBilin x (1, 0)} ∩
          {x : WeakBilin r2DotBilin | 0 ≤ r2DotBilin x (0, 1)} := by
      ext ⟨x₁, x₂⟩
      change (x₁, x₂) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ↔
        0 ≤ r2DotBilin (x₁, x₂) (1, 0) ∧ 0 ≤ r2DotBilin (x₁, x₂) (0, 1)
      simp
    change IsClosed (X := WeakBilin r2DotBilin) (Q : Set (ℝ × ℝ))
    rw [heq]
    exact (isClosed_Ici.preimage
        (LinearMap.IsWeak.continuous_eval (WeakBilin.pairing r2DotBilin) (1, 0))).inter
      (isClosed_Ici.preimage
        (LinearMap.IsWeak.continuous_eval (WeakBilin.pairing r2DotBilin) (0, 1)))
  exact ⟨hQ_closed, dual_flip_dual_eq_of_isClosed_weakBilin r2DotBilin Q hQ_closed⟩

/-- The non-closed pointed convex cone `{(0, 0)} ∪ {(x₁, x₂) | 0 < x₁}` in `ℝ × ℝ`. -/
def rightOpenHalfspaceCone : PointedCone ℝ (ℝ × ℝ) where
  carrier := {x : ℝ × ℝ | x = (0, 0) ∨ 0 < x.1}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · left; rw [ha, hb]; simp
    · right; rw [ha]; simpa using hb
    · right; rw [hb]; simpa using ha
    · right; exact add_pos ha hb
  smul_mem' := by
    intro ⟨c, hc⟩ ⟨a₁, a₂⟩ ha
    rcases ha with ha | ha
    · left; rw [ha]; simp
    · rcases eq_or_lt_of_le hc with rfl | hc_pos
      · left; simp
      · right; exact mul_pos hc_pos ha

@[simp, grind =] lemma mem_rightOpenHalfspaceCone_iff {x : ℝ × ℝ} :
    x ∈ rightOpenHalfspaceCone ↔ x = (0, 0) ∨ 0 < x.1 := .rfl

/-- Hypothesis-sharpness witness on `ℝ × ℝ`: `rightOpenHalfspaceCone` is not weakly closed and is
strictly contained in its bidual cone (`(0, 1)` belongs to the bidual cone). -/
theorem rightOpenHalfspaceCone_bidual_ne :
    (0, (1 : ℝ)) ∉ rightOpenHalfspaceCone ∧
      (0, (1 : ℝ)) ∈ dual r2DotBilin.flip
        (dual r2DotBilin (rightOpenHalfspaceCone : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
  refine ⟨by simp, fun y hy ↦ ?_⟩
  have hy_nonneg : ∀ t : ℝ, 0 ≤ y.1 + t * y.2 := fun t ↦ by
    have hmem : ((1 : ℝ), t) ∈ rightOpenHalfspaceCone := Or.inr zero_lt_one
    have h := hy hmem
    simpa using h
  have hy2 : y.2 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hy_nonneg ((|y.1| + 1) / (-y.2))
      have hdiv : (|y.1| + 1) / (-y.2) * y.2 = -(|y.1| + 1) := by field_simp [hne]
      linarith [le_abs_self y.1]
    · have := hy_nonneg (-(|y.1| + 1) / y.2)
      have hdiv : -(|y.1| + 1) / y.2 * y.2 = -(|y.1| + 1) := by field_simp [hne]
      linarith [le_abs_self y.1]
  simp [hy2]

end Witnesses

end PointedCone
