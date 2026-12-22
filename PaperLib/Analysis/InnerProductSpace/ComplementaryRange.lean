module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.OperatorRange

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# Complementary Operator Range Spaces and Isometric Column Models

Complementary pairs of nonnegative contractions `X + Y = 1`, overlapping spaces
`ran X^{1/2} ∩ ran Y^{1/2} = ran (X^{1/2} Y^{1/2})`, de Branges–Rovnyak column isometries `V`
and `W`, orthogonal complements, surjectivity criteria, and common dilation projections.

## Main declarations

* `ContinuousLinearMap.commute_of_add_eq_one`, `comp_comm_of_add_eq_one`,
  `ker_comp_eq_sup_ker_of_add_eq_one`, `disjoint_ker_of_add_eq_one`, `isOrtho_ker_of_add_eq_one`,
  `range_inf_range_eq_range_comp_of_add_eq_one`, `range_cfcSqrt_inf_range_cfcSqrt_of_add_eq_one`,
  `topologicalClosure_range_inf_of_add_eq_one`, `complementary_isStarProjection_tfae`:
  complementary pairs `X + Y = 1`, orthogonal kernel splitting, and 8-way projection equivalence.
* `ContinuousLinearMap.OperatorRangeSpace.overlapLeft`, `overlapRight`,
  `injective_overlapLeft`, `injective_overlapRight`, `opNorm_overlapLeft_le_one`,
  `opNorm_overlapRight_le_one`, `inner_overlap_eq_add`:
  overlapping space `L = ran(X^{1/2} Y^{1/2})` with `⟪φ, ψ⟫_L = ⟪φ, ψ⟫_X + ⟪φ, ψ⟫_Y`.
* `ContinuousLinearMap.add_eq_one_iff_norm_sq_eq_ofApply`, `deBrangesColOp`, `sqrtColOp`,
  `deBrangesProdEquiv`, `isPartialIsometry_adjoint_deBrangesColOp`,
  `deBrangesColOp_comp_adjoint_eq_starProjection`, `isPartialIsometry_adjoint_sqrtColOp`,
  `sqrtColOp_comp_adjoint_eq_starProjection`: Pythagorean complementation equivalence, column
  isometries `V`, `W`, surjective partial-isometry adjoints, complements, and projections `V ∘L V†`,
  `W ∘L W†`.

## References

* L. de Branges, *Complementation in Krein spaces*, Trans. Amer. Math. Soc. 305 (1988), 277–291.
* M. Dritschel and J. Rovnyak, *Extension theorems for contraction operators on Krein spaces*,
  Oper. Theory Adv. Appl. 47 (1990), 221–305.
* P. A. Fillmore and J. P. Williams, *On operator ranges*, Adv. Math. 7 (1971), 254–281.
* Seppo Hassi, Henk de Snoo, *Complementation and Lebesgue type decompositions of linear
  operators and relations*, arXiv:2308.09408 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

private lemma cfcSqrt_apply_cfcSqrt {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K]
    [InnerProductSpace 𝕜 K] [CompleteSpace K]
    [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    {A : K →L[𝕜] K} (hA : 0 ≤ A) (x : K) :
    CFC.sqrt A (CFC.sqrt A x) = A x := by
  simpa only [mul_def, comp_apply] using DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self A hA) x

/-! ### Complementary Nonnegative Contractions `X + Y = 1` and Overlapping Space -/

section ComplementaryPairs

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]

omit [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
/-- Complementary nonnegative operators `0 ≤ X`, `0 ≤ Y` with `X + Y = 1` are contractions. -/
theorem le_one_of_add_eq_one {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    X ≤ 1 ∧ Y ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [← sub_nonneg, show 1 - X = Y from (eq_sub_of_add_eq' hXY).symm]; exact hY
  · rw [← sub_nonneg, show 1 - Y = X from (eq_sub_of_add_eq hXY).symm]; exact hX

omit [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
/-- Operators satisfying `X + Y = 1` commute. -/
theorem commute_of_add_eq_one {X Y : K →L[𝕜] K} (hXY : X + Y = 1) : Commute X Y := by
  rw [eq_sub_of_add_eq' hXY]; exact (Commute.one_right X).sub_right (Commute.refl X)

omit [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
/-- Composition form of commutativity: if `X + Y = 1`, then `X ∘L Y = Y ∘L X`. -/
theorem comp_comm_of_add_eq_one {X Y : K →L[𝕜] K} (hXY : X + Y = 1) : X ∘L Y = Y ∘L X := by
  simpa only [← mul_def] using (commute_of_add_eq_one hXY).eq

/-- If `X + Y = 1`, then `CFC.sqrt X` and `CFC.sqrt Y` commute. -/
theorem commute_cfcSqrt_of_add_eq_one {X Y : K →L[𝕜] K} (hXY : X + Y = 1) :
    Commute (CFC.sqrt X) (CFC.sqrt Y) := by
  rw [CFC.sqrt_eq_cfc, CFC.sqrt_eq_cfc]
  exact (Commute.cfc_nnreal (Commute.cfc_nnreal (commute_of_add_eq_one hXY) NNReal.sqrt).symm
    NNReal.sqrt).symm

private lemma cfcSqrt_comp_comm_of_add_eq_one {X Y : K →L[𝕜] K} (hXY : X + Y = 1) :
    CFC.sqrt X ∘L CFC.sqrt Y = CFC.sqrt Y ∘L CFC.sqrt X := by
  simpa only [← mul_def] using (commute_cfcSqrt_of_add_eq_one hXY).eq

private lemma cfcSqrt_comp_right_comm {X Y : K →L[𝕜] K} (hXY : X + Y = 1) :
    CFC.sqrt X ∘L Y = Y ∘L CFC.sqrt X := by
  have h : Commute (CFC.sqrt X) Y := by
    rw [CFC.sqrt_eq_cfc]; exact Commute.cfc_nnreal (commute_of_add_eq_one hXY) NNReal.sqrt
  simpa only [← mul_def] using h.eq

/-- If `0 ≤ X`, `0 ≤ Y`, and `X + Y = 1`, then `0 ≤ X ∘L Y`. -/
theorem nonneg_comp_of_add_eq_one {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) : 0 ≤ X ∘L Y := by
  let S := CFC.sqrt X ∘L CFC.sqrt Y
  have hS : S.adjoint ∘L S = X ∘L Y := by
    rw [ContinuousLinearMap.adjoint_comp,
      (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg X)).isSelfAdjoint.adjoint_eq,
      (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Y)).isSelfAdjoint.adjoint_eq,
      comp_assoc, ← comp_assoc (CFC.sqrt X), show CFC.sqrt X ∘L CFC.sqrt X = X from by
        rw [← mul_def, CFC.sqrt_mul_sqrt_self X hX],
      ← comp_assoc, cfcSqrt_comp_right_comm (add_comm X Y ▸ hXY), comp_assoc,
      show CFC.sqrt Y ∘L CFC.sqrt Y = Y from by rw [← mul_def, CFC.sqrt_mul_sqrt_self Y hY]]
  rw [← hS, nonneg_iff_isPositive]; exact isPositive_adjoint_comp_self S

/-- If `0 ≤ X`, `0 ≤ Y`, and `X + Y = 1`, then `X ∘L Y ≤ 1`. -/
theorem comp_le_one_of_add_eq_one {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) : X ∘L Y ≤ 1 := by
  obtain ⟨hX1, hY1⟩ := le_one_of_add_eq_one hX hY hXY
  have hnX := (le_one_iff_opNorm_le_one_of_nonneg hX).mp hX1
  have hnY := (le_one_iff_opNorm_le_one_of_nonneg hY).mp hY1
  rw [le_one_iff_opNorm_le_one_of_nonneg (nonneg_comp_of_add_eq_one hX hY hXY)]
  exact (opNorm_comp_le X Y).trans ((mul_le_mul hnX hnY (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1))

/-- If `0 ≤ X`, `0 ≤ Y`, and `X + Y = 1`, then `CFC.sqrt (X ∘L Y) = CFC.sqrt X ∘L CFC.sqrt Y`. -/
theorem cfcSqrt_comp_eq_cfcSqrt_comp_cfcSqrt {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    CFC.sqrt (X ∘L Y) = CFC.sqrt X ∘L CFC.sqrt Y := by
  have hcomm := cfcSqrt_comp_comm_of_add_eq_one hXY
  have hX2 : CFC.sqrt X ∘L CFC.sqrt X = X := by rw [← mul_def, CFC.sqrt_mul_sqrt_self X hX]
  have hY2 : CFC.sqrt Y ∘L CFC.sqrt Y = Y := by rw [← mul_def, CFC.sqrt_mul_sqrt_self Y hY]
  refine CFC.sqrt_unique (by rw [mul_def, comp_assoc, hcomm, ← comp_assoc (CFC.sqrt Y), hY2,
    ← cfcSqrt_comp_right_comm hXY, ← comp_assoc, hX2]) ?_
  rw [nonneg_iff_isPositive, isPositive_def']
  have hsaX := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg X)).isSelfAdjoint
  have hsaY := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Y)).isSelfAdjoint
  refine ⟨by rw [isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp, hsaX.adjoint_eq,
    hsaY.adjoint_eq, hcomm], fun z ↦ ?_⟩
  let B2 := CFC.sqrt (CFC.sqrt Y)
  have hB2_comm : B2 ∘L CFC.sqrt X = CFC.sqrt X ∘L B2 := by
    have hc : Commute B2 (CFC.sqrt X) := by
      dsimp only [B2]; rw [CFC.sqrt_eq_cfc]
      exact Commute.cfc_nnreal (commute_cfcSqrt_of_add_eq_one hXY).symm NNReal.sqrt
    simpa only [← mul_def] using hc.eq
  have hB2_sq : B2 ∘L B2 = CFC.sqrt Y := by
    dsimp only [B2]; rw [← mul_def, CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg Y)]
  have hsaB2 : IsSelfAdjoint B2 :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (CFC.sqrt Y))).isSelfAdjoint
  rw [reApplyInnerSelf_apply, ← hB2_sq, ← comp_assoc (CFC.sqrt X), ← hB2_comm, comp_assoc B2,
    comp_apply, comp_apply]; nth_rw 1 [← hsaB2.adjoint_eq]; rw [adjoint_inner_left]
  exact (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg X)).re_inner_nonneg_left (B2 z)

omit [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
/-- If `X + Y = 1`, then `ker (X ∘L Y) = ker X ⊔ ker Y`. -/
theorem ker_comp_eq_sup_ker_of_add_eq_one {X Y : K →L[𝕜] K} (hXY : X + Y = 1) :
    LinearMap.ker (X ∘L Y).toLinearMap =
      LinearMap.ker X.toLinearMap ⊔ LinearMap.ker Y.toLinearMap := by
  have hcomm := comp_comm_of_add_eq_one hXY
  refine le_antisymm (fun φ hφ ↦ ?_) (sup_le (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_))
  · rw [LinearMap.mem_ker, coe_coe, comp_apply] at hφ
    have h1 : Y φ ∈ LinearMap.ker X.toLinearMap := by simpa [LinearMap.mem_ker] using hφ
    have h2 : X φ ∈ LinearMap.ker Y.toLinearMap := by
      rw [LinearMap.mem_ker, coe_coe, ← comp_apply, ← hcomm, comp_apply]; exact hφ
    have hsum : Y φ + X φ = φ := by
      simpa only [add_apply, one_apply_eq_self, add_comm] using DFunLike.congr_fun hXY φ
    rw [← hsum]; exact Submodule.add_mem_sup h1 h2
  · rw [LinearMap.mem_ker, coe_coe, hcomm, comp_apply,
      show X φ = 0 from by simpa [LinearMap.mem_ker] using hφ, map_zero]
  · rw [LinearMap.mem_ker, coe_coe, comp_apply,
      show Y φ = 0 from by simpa [LinearMap.mem_ker] using hφ, map_zero]

omit [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
/-- If `X + Y = 1`, then `ker X` and `ker Y` are disjoint. -/
theorem disjoint_ker_of_add_eq_one {X Y : K →L[𝕜] K} (hXY : X + Y = 1) :
    Disjoint (LinearMap.ker X.toLinearMap) (LinearMap.ker Y.toLinearMap) := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  have hsum : X x + Y x = x := by
    simpa only [add_apply, one_apply_eq_self] using DFunLike.congr_fun hXY x
  rw [LinearMap.mem_ker, coe_coe] at hx hy
  rw [← hsum, hx, hy, add_zero]

omit [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
/-- If `X` is self-adjoint and `X + Y = 1`, then `ker X ⟂ ker Y`. -/
theorem isOrtho_ker_of_add_eq_one {X Y : K →L[𝕜] K}
    (hX : IsSelfAdjoint X) (hXY : X + Y = 1) :
    (LinearMap.ker X.toLinearMap).IsOrtho (LinearMap.ker Y.toLinearMap) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  rw [LinearMap.mem_ker, coe_coe] at hx hy
  have hXy : X y = y := by
    have hsum : X y + Y y = y := by
      simpa only [add_apply, one_apply_eq_self] using DFunLike.congr_fun hXY y
    rwa [hy, add_zero] at hsum
  rw [← hXy, ← adjoint_inner_left, hX.adjoint_eq, hx, inner_zero_left]

omit [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
/-- If `X + Y = 1`, then `ran X ⊓ ran Y = ran (X ∘L Y)`. -/
theorem range_inf_range_eq_range_comp_of_add_eq_one {X Y : K →L[𝕜] K} (hXY : X + Y = 1) :
    LinearMap.range X.toLinearMap ⊓ LinearMap.range Y.toLinearMap =
      LinearMap.range (X ∘L Y).toLinearMap := by
  have hcomm := comp_comm_of_add_eq_one hXY
  refine le_antisymm ?_ (le_inf (fun _ ⟨φ, hφ⟩ ↦ ⟨Y φ, hφ⟩) (fun _ ⟨φ, hφ⟩ ↦ ⟨X φ, ?_⟩))
  · rintro h ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; refine ⟨x + y, ?_⟩
    simp only [coe_coe] at hx hy
    have hsum : X h + Y h = h := by
      simpa only [add_apply, one_apply_eq_self] using DFunLike.congr_fun hXY h
    calc (X ∘L Y) (x + y) = (Y ∘L X) x + (X ∘L Y) y := by rw [map_add]; nth_rw 1 [hcomm]
      _ = Y h + X h := by change Y (X x) + X (Y y) = _; rw [hx, hy]
      _ = h := by rw [add_comm, hsum]
  · rw [← hφ]; change Y (X φ) = (X ∘L Y) φ; rw [← comp_apply, hcomm]

/-- Square-root range intersection:
`ran (CFC.sqrt X) ⊓ ran (CFC.sqrt Y) = ran (CFC.sqrt X ∘L CFC.sqrt Y)`. -/
theorem range_cfcSqrt_inf_range_cfcSqrt_of_add_eq_one {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    LinearMap.range (CFC.sqrt X).toLinearMap ⊓ LinearMap.range (CFC.sqrt Y).toLinearMap =
      LinearMap.range (CFC.sqrt X ∘L CFC.sqrt Y).toLinearMap := by
  have hcomm := cfcSqrt_comp_comm_of_add_eq_one hXY
  refine le_antisymm ?_
    (le_inf (fun _ ⟨φ, hφ⟩ ↦ ⟨CFC.sqrt Y φ, hφ⟩) (fun _ ⟨φ, hφ⟩ ↦ ⟨CFC.sqrt X φ, ?_⟩))
  · rintro h ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; refine ⟨CFC.sqrt X y + CFC.sqrt Y x, ?_⟩
    simp only [coe_coe] at hx hy
    have hsum : X h + Y h = h := by
      simpa only [add_apply, one_apply_eq_self] using DFunLike.congr_fun hXY h
    calc (CFC.sqrt X ∘L CFC.sqrt Y) (CFC.sqrt X y + CFC.sqrt Y x)
        = (CFC.sqrt X ∘L CFC.sqrt Y) (CFC.sqrt X y) +
            (CFC.sqrt Y ∘L CFC.sqrt X) (CFC.sqrt Y x) := by rw [map_add]; nth_rw 2 [hcomm]
      _ = CFC.sqrt X ((CFC.sqrt Y ∘L CFC.sqrt X) y) +
            CFC.sqrt Y ((CFC.sqrt X ∘L CFC.sqrt Y) x) := rfl
      _ = CFC.sqrt X (CFC.sqrt X (CFC.sqrt Y y)) +
            CFC.sqrt Y (CFC.sqrt Y (CFC.sqrt X x)) := by
          rw [← hcomm]; nth_rw 2 [hcomm]; rfl
      _ = X h + Y h := by rw [cfcSqrt_apply_cfcSqrt hX, hy, cfcSqrt_apply_cfcSqrt hY, hx]
      _ = h := hsum
  · rw [← hφ]; change CFC.sqrt Y (CFC.sqrt X φ) = (CFC.sqrt X ∘L CFC.sqrt Y) φ
    rw [← comp_apply, hcomm]

/-- Closed-range intersection: `(ran X)⁻ ⊓ (ran Y)⁻ = (ran (X ∘L Y))⁻`. -/
theorem topologicalClosure_range_inf_of_add_eq_one {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    (LinearMap.range X.toLinearMap).topologicalClosure ⊓
        (LinearMap.range Y.toLinearMap).topologicalClosure =
      (LinearMap.range (X ∘L Y).toLinearMap).topologicalClosure := by
  have hXsa := (nonneg_iff_isPositive.mp hX).isSelfAdjoint
  have hYsa := (nonneg_iff_isPositive.mp hY).isSelfAdjoint
  have hXYsa := (nonneg_iff_isPositive.mp (nonneg_comp_of_add_eq_one hX hY hXY)).isSelfAdjoint
  nth_rw 1 [← hXsa.adjoint_eq]
  nth_rw 1 [← hYsa.adjoint_eq]
  nth_rw 1 [← hXYsa.adjoint_eq]
  rw [← ContinuousLinearMap.orthogonal_ker X, ← ContinuousLinearMap.orthogonal_ker Y,
    ← ContinuousLinearMap.orthogonal_ker (X ∘L Y), Submodule.inf_orthogonal,
    ker_comp_eq_sup_ker_of_add_eq_one hXY]

/-- Sum decomposition: `ran (CFC.sqrt X) ⊔ ran (CFC.sqrt Y) = ⊤`. -/
theorem range_cfcSqrt_sup_range_cfcSqrt_of_add_eq_one {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    LinearMap.range (CFC.sqrt X).toLinearMap ⊔ LinearMap.range (CFC.sqrt Y).toLinearMap = ⊤ := by
  rw [eq_top_iff]; intro φ _
  have hsum : X φ + Y φ = φ := by
    simpa only [add_apply, one_apply_eq_self] using DFunLike.congr_fun hXY φ
  rw [← hsum]
  exact Submodule.add_mem_sup (range_le_range_cfcSqrt hX ⟨φ, rfl⟩)
    (range_le_range_cfcSqrt hY ⟨φ, rfl⟩)

/-- Characterization of orthogonal projections among complementary nonnegative contractions
(all eight equivalences `(a)`–`(h)`). -/
theorem complementary_isStarProjection_tfae {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    [IsStarProjection X, IsStarProjection Y, X ∘L Y = 0,
      Disjoint (LinearMap.range X.toLinearMap) (LinearMap.range Y.toLinearMap),
      Disjoint (LinearMap.range (CFC.sqrt X).toLinearMap)
        (LinearMap.range (CFC.sqrt Y).toLinearMap),
      Disjoint (LinearMap.range X.toLinearMap).topologicalClosure
        (LinearMap.range Y.toLinearMap).topologicalClosure,
      (LinearMap.range X.toLinearMap).IsOrtho (LinearMap.range Y.toLinearMap),
      (LinearMap.range (CFC.sqrt X).toLinearMap).IsOrtho
        (LinearMap.range (CFC.sqrt Y).toLinearMap)].TFAE := by
  have hXsa := (nonneg_iff_isPositive.mp hX).isSelfAdjoint
  have hYsa := (nonneg_iff_isPositive.mp hY).isSelfAdjoint
  have hcomm := comp_comm_of_add_eq_one hXY
  tfae_have 1 ↔ 3 := by
    rw [isStarProjection_iff_isIdempotentElem_and_isStarNormal, and_iff_left hXsa.isStarNormal,
      IsIdempotentElem, mul_def, show Y = 1 - X from eq_sub_of_add_eq' hXY,
      comp_sub, one_def, comp_id, sub_eq_zero, eq_comm]
  tfae_have 2 ↔ 3 := by
    rw [isStarProjection_iff_isIdempotentElem_and_isStarNormal, and_iff_left hYsa.isStarNormal,
      IsIdempotentElem, mul_def, show X = 1 - Y from eq_sub_of_add_eq hXY,
      sub_comp, one_def, id_comp, sub_eq_zero, eq_comm]
  tfae_have 4 ↔ 3 := by
    rw [disjoint_iff, range_inf_range_eq_range_comp_of_add_eq_one hXY, LinearMap.range_eq_bot]
    exact ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x,
      fun h ↦ by rw [h]; rfl⟩
  tfae_have 5 ↔ 3 := by
    have h0 : LinearMap.range (CFC.sqrt (X ∘L Y)).toLinearMap = ⊥ ↔ CFC.sqrt (X ∘L Y) = 0 := by
      rw [LinearMap.range_eq_bot]
      exact ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x,
        fun h ↦ by rw [h]; rfl⟩
    rw [disjoint_iff, range_cfcSqrt_inf_range_cfcSqrt_of_add_eq_one hX hY hXY,
      ← cfcSqrt_comp_eq_cfcSqrt_comp_cfcSqrt hX hY hXY, h0,
      CFC.sqrt_eq_zero_iff _ (nonneg_comp_of_add_eq_one hX hY hXY)]
  tfae_have 6 ↔ 3 := by
    rw [disjoint_iff, topologicalClosure_range_inf_of_add_eq_one hX hY hXY]
    refine ⟨fun hbot ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h0 ↦ by rw [h0]; simp⟩
    have hx : (X ∘L Y) x ∈ (⊥ : Submodule 𝕜 K) := by
      rw [← hbot]; exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    simpa using hx
  tfae_have 7 ↔ 3 := by
    rw [Submodule.isOrtho_iff_inner_eq]
    refine ⟨fun horth ↦ ?_, fun h0 u hu v hv ↦ ?_⟩
    · refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
      rw [hcomm, comp_apply, zero_apply, inner_zero_left]
      have hxy := horth (X x) ⟨x, rfl⟩ (Y y) ⟨y, rfl⟩
      rwa [← adjoint_inner_left, hYsa.adjoint_eq] at hxy
    · rcases hu with ⟨x, rfl⟩; rcases hv with ⟨y, rfl⟩
      change ⟪X x, Y y⟫_𝕜 = 0
      rw [← adjoint_inner_left, hYsa.adjoint_eq, ← comp_apply, ← hcomm, h0, zero_apply,
        inner_zero_left]
  tfae_have 8 ↔ 3 := by
    have hsqrtYsa := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Y)).isSelfAdjoint
    have hsqrtcomm := cfcSqrt_comp_comm_of_add_eq_one hXY
    rw [Submodule.isOrtho_iff_inner_eq,
      ← CFC.sqrt_eq_zero_iff _ (nonneg_comp_of_add_eq_one hX hY hXY),
      cfcSqrt_comp_eq_cfcSqrt_comp_cfcSqrt hX hY hXY]
    refine ⟨fun horth ↦ ?_, fun h0 u hu v hv ↦ ?_⟩
    · refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
      rw [hsqrtcomm, comp_apply, zero_apply, inner_zero_left]
      have hxy := horth (CFC.sqrt X x) ⟨x, rfl⟩ (CFC.sqrt Y y) ⟨y, rfl⟩
      rwa [← adjoint_inner_left, hsqrtYsa.adjoint_eq] at hxy
    · rcases hu with ⟨x, rfl⟩; rcases hv with ⟨y, rfl⟩
      change ⟪CFC.sqrt X x, CFC.sqrt Y y⟫_𝕜 = 0
      rw [← adjoint_inner_left, hsqrtYsa.adjoint_eq, ← comp_apply, ← hsqrtcomm, h0, zero_apply,
        inner_zero_left]
  tfae_finish

/-! ### Overlapping Space `L = ran X^{1/2} ∩ ran Y^{1/2}` -/

namespace OperatorRangeSpace

/-- Left contractive inclusion from the overlapping space into `OperatorRangeSpace (CFC.sqrt X)`. -/
def overlapLeft {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    OperatorRangeSpace (CFC.sqrt (X ∘L Y)) →L[𝕜] OperatorRangeSpace (CFC.sqrt X) :=
  ((ofApply hX).toLinearMap.comp Y.toLinearMap).extendOfNorm
    (ofApply (nonneg_comp_of_add_eq_one hX hY hXY)).toLinearMap

/-- Right contractive inclusion from the overlapping space into
`OperatorRangeSpace (CFC.sqrt Y)`. -/
def overlapRight {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    OperatorRangeSpace (CFC.sqrt (X ∘L Y)) →L[𝕜] OperatorRangeSpace (CFC.sqrt Y) :=
  ((ofApply hY).toLinearMap.comp X.toLinearMap).extendOfNorm
    (ofApply (nonneg_comp_of_add_eq_one hX hY hXY)).toLinearMap

private lemma overlap_norm_sq_add {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) (a : K) :
    ‖ofApply hX (Y a)‖ ^ 2 + ‖ofApply hY (X a)‖ ^ 2 =
      ‖ofApply (nonneg_comp_of_add_eq_one hX hY hXY) a‖ ^ 2 := by
  rw [norm_ofApply_sq hX, norm_ofApply_sq hY, norm_ofApply_sq, ← map_add]
  have hYX : Y (X a) = (X ∘L Y) a := by
    rw [← comp_apply, ← comp_comm_of_add_eq_one hXY, comp_apply]
  rw [hYX]
  change RCLike.re (⟪(X ∘L Y) a, Y a⟫_𝕜 + ⟪(X ∘L Y) a, X a⟫_𝕜) = RCLike.re ⟪(X ∘L Y) a, a⟫_𝕜
  rw [← inner_add_right, ← add_apply, add_comm Y X, hXY, one_apply_eq_self]

@[simp] theorem overlapLeft_ofApply {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1)
    (a : K) : overlapLeft hX hY hXY (ofApply (nonneg_comp_of_add_eq_one hX hY hXY) a) =
      ofApply hX (Y a) :=
  LinearMap.extendOfNorm_eq (denseRange_ofApply (nonneg_comp_of_add_eq_one hX hY hXY))
    ⟨1, fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖ofApply hX (Y z)‖ ^ 2 ≤ ‖ofApply (nonneg_comp_of_add_eq_one hX hY hXY) z‖ ^ 2
      rw [← overlap_norm_sq_add hX hY hXY z]; exact le_add_of_nonneg_right (sq_nonneg _)⟩ a

@[simp] theorem overlapRight_ofApply {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1)
    (a : K) : overlapRight hX hY hXY (ofApply (nonneg_comp_of_add_eq_one hX hY hXY) a) =
      ofApply hY (X a) :=
  LinearMap.extendOfNorm_eq (denseRange_ofApply (nonneg_comp_of_add_eq_one hX hY hXY))
    ⟨1, fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖ofApply hY (X z)‖ ^ 2 ≤ ‖ofApply (nonneg_comp_of_add_eq_one hX hY hXY) z‖ ^ 2
      rw [← overlap_norm_sq_add hX hY hXY z]; exact le_add_of_nonneg_left (sq_nonneg _)⟩ a

@[simp, grind =] theorem coe_overlapLeft {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1)
    (x : OperatorRangeSpace (CFC.sqrt (X ∘L Y))) : (overlapLeft hX hY hXY x : K) = (x : K) :=
  congrFun ((denseRange_ofApply (nonneg_comp_of_add_eq_one hX hY hXY)).equalizer
    (inclusion (CFC.sqrt X) ∘L overlapLeft hX hY hXY).continuous
    (inclusion (CFC.sqrt (X ∘L Y))).continuous <| funext fun a ↦ by
      simp only [Function.comp_apply, comp_apply, inclusion_apply, overlapLeft_ofApply,
        coe_ofApply]) x

@[simp, grind =] theorem coe_overlapRight {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1)
    (x : OperatorRangeSpace (CFC.sqrt (X ∘L Y))) : (overlapRight hX hY hXY x : K) = (x : K) :=
  congrFun ((denseRange_ofApply (nonneg_comp_of_add_eq_one hX hY hXY)).equalizer
    (inclusion (CFC.sqrt Y) ∘L overlapRight hX hY hXY).continuous
    (inclusion (CFC.sqrt (X ∘L Y))).continuous <| funext fun a ↦ by
      simp only [Function.comp_apply, comp_apply, inclusion_apply, overlapRight_ofApply,
        coe_ofApply]
      rw [← comp_apply, ← comp_comm_of_add_eq_one hXY, comp_apply]) x

/-- Overlapping inner-product identity on `OperatorRangeSpace (CFC.sqrt (X ∘L Y))`. -/
theorem inner_overlap_eq_add {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1)
    (x y : OperatorRangeSpace (CFC.sqrt (X ∘L Y))) :
    ⟪overlapLeft hX hY hXY x, overlapLeft hX hY hXY y⟫_𝕜 +
        ⟪overlapRight hX hY hXY x, overlapRight hX hY hXY y⟫_𝕜 =
      ⟪x, y⟫_𝕜 := by
  have hComp := nonneg_comp_of_add_eq_one hX hY hXY
  have hcomm := comp_comm_of_add_eq_one hXY
  have hdense := denseRange_ofApply hComp
  have h_right (a : K) (z : OperatorRangeSpace (CFC.sqrt (X ∘L Y))) :
      ⟪overlapLeft hX hY hXY (ofApply hComp a), overlapLeft hX hY hXY z⟫_𝕜 +
          ⟪overlapRight hX hY hXY (ofApply hComp a), overlapRight hX hY hXY z⟫_𝕜 =
        ⟪ofApply hComp a, z⟫_𝕜 := by
    refine congrFun (hdense.equalizer
      ((continuous_const.inner (overlapLeft hX hY hXY).continuous).add
        (continuous_const.inner (overlapRight hX hY hXY).continuous))
      (continuous_const.inner continuous_id) <| funext fun b ↦ ?_) z
    simp only [Function.comp_apply, Pi.add_apply, id_eq, overlapLeft_ofApply, overlapRight_ofApply,
      inner_ofApply_ofApply]
    have hYX : Y (X a) = (X ∘L Y) a := by rw [← comp_apply, ← hcomm, comp_apply]
    rw [hYX]; change ⟪(X ∘L Y) a, Y b⟫_𝕜 + ⟪(X ∘L Y) a, X b⟫_𝕜 = ⟪(X ∘L Y) a, b⟫_𝕜
    rw [← inner_add_right, ← add_apply, add_comm Y X, hXY, one_apply_eq_self]
  exact congrFun (hdense.equalizer
    (((overlapLeft hX hY hXY).continuous.inner continuous_const).add
      ((overlapRight hX hY hXY).continuous.inner continuous_const))
    (continuous_id.inner continuous_const) <| funext fun a ↦ h_right a y) x

/-- Elementwise overlapping inner-product identity on `ran X^{1/2} ∩ ran Y^{1/2}`. -/
theorem inner_ofMem_add_inner_ofMem_eq_inner_overlap {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) {φ ψ : K}
    (hφX : φ ∈ LinearMap.range (CFC.sqrt X).toLinearMap)
    (hφY : φ ∈ LinearMap.range (CFC.sqrt Y).toLinearMap)
    (hψX : ψ ∈ LinearMap.range (CFC.sqrt X).toLinearMap)
    (hψY : ψ ∈ LinearMap.range (CFC.sqrt Y).toLinearMap) :
    let hL : ∀ {v : K}, v ∈ LinearMap.range (CFC.sqrt X).toLinearMap →
        v ∈ LinearMap.range (CFC.sqrt Y).toLinearMap →
        v ∈ LinearMap.range (CFC.sqrt (X ∘L Y)).toLinearMap := fun {v} hvX hvY ↦ by
      rw [cfcSqrt_comp_eq_cfcSqrt_comp_cfcSqrt hX hY hXY,
        ← range_cfcSqrt_inf_range_cfcSqrt_of_add_eq_one hX hY hXY]
      exact ⟨hvX, hvY⟩
    ⟪ofMem (CFC.sqrt X) φ hφX, ofMem (CFC.sqrt X) ψ hψX⟫_𝕜 +
        ⟪ofMem (CFC.sqrt Y) φ hφY, ofMem (CFC.sqrt Y) ψ hψY⟫_𝕜 =
      ⟪ofMem (CFC.sqrt (X ∘L Y)) φ (hL hφX hφY),
        ofMem (CFC.sqrt (X ∘L Y)) ψ (hL hψX hψY)⟫_𝕜 := by
  intro hL
  let x := ofMem (CFC.sqrt (X ∘L Y)) φ (hL hφX hφY)
  let y := ofMem (CFC.sqrt (X ∘L Y)) ψ (hL hψX hψY)
  rw [← (by ext; simp [x] : overlapLeft hX hY hXY x = ofMem (CFC.sqrt X) φ hφX),
    ← (by ext; simp [y] : overlapLeft hX hY hXY y = ofMem (CFC.sqrt X) ψ hψX),
    ← (by ext; simp [x] : overlapRight hX hY hXY x = ofMem (CFC.sqrt Y) φ hφY),
    ← (by ext; simp [y] : overlapRight hX hY hXY y = ofMem (CFC.sqrt Y) ψ hψY)]
  exact inner_overlap_eq_add hX hY hXY x y

/-- `overlapLeft hX hY hXY` is injective. -/
theorem injective_overlapLeft {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    Function.Injective (overlapLeft hX hY hXY) := fun x y hxy ↦ by
  ext
  simpa only [coe_overlapLeft] using
    congrArg (fun z : OperatorRangeSpace (CFC.sqrt X) ↦ (z : K)) hxy

/-- `overlapRight hX hY hXY` is injective. -/
theorem injective_overlapRight {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    Function.Injective (overlapRight hX hY hXY) := fun x y hxy ↦ by
  ext
  simpa only [coe_overlapRight] using
    congrArg (fun z : OperatorRangeSpace (CFC.sqrt Y) ↦ (z : K)) hxy

/-- `overlapLeft hX hY hXY` is a contraction (`‖overlapLeft hX hY hXY‖ ≤ 1`). -/
theorem opNorm_overlapLeft_le_one {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    ‖overlapLeft hX hY hXY‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsq : ‖overlapLeft hX hY hXY x‖ ^ 2 + ‖overlapRight hX hY hXY x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hre := congrArg (RCLike.re (K := 𝕜)) (inner_overlap_eq_add hX hY hXY x x)
    simpa only [map_add, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)] using hre
  linarith [sq_nonneg ‖overlapRight hX hY hXY x‖]

/-- `overlapRight hX hY hXY` is a contraction (`‖overlapRight hX hY hXY‖ ≤ 1`). -/
theorem opNorm_overlapRight_le_one {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    ‖overlapRight hX hY hXY‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsq : ‖overlapLeft hX hY hXY x‖ ^ 2 + ‖overlapRight hX hY hXY x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hre := congrArg (RCLike.re (K := 𝕜)) (inner_overlap_eq_add hX hY hXY x x)
    simpa only [map_add, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)] using hre
  linarith [sq_nonneg ‖overlapLeft hX hY hXY x‖]

end OperatorRangeSpace

end ComplementaryPairs

/-! ### Isometric Column Models `V` and `W` and Common Dilation Projections -/

section ColumnModels

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]

open OperatorRangeSpace

omit [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
private lemma norm_adjoint_sq_eq_iff_mem_range_of_isometry {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
    {T : E' →L[𝕜] F'} (hT : Isometry T) (p : F') :
    ‖T.adjoint p‖ ^ 2 = ‖p‖ ^ 2 ↔ p ∈ T.range := by
  have : CompleteSpace ↥T.range := hT.isClosedEmbedding.isClosed_range.completeSpace_coe
  have hnorm : ‖T.range.starProjection p‖ = ‖T.adjoint p‖ := by
    rw [← comp_adjoint_eq_starProjection_range hT, comp_apply,
      (AddMonoidHomClass.isometry_iff_norm T).mp hT]
  refine ⟨fun heq ↦ ?_, fun hp ↦ by rw [← hnorm, Submodule.starProjection_eq_self_iff.mpr hp]⟩
  let q := T.range.starProjection p
  have horth : ⟪p - q, q⟫_𝕜 = 0 := inner_eq_zero_symm.mp
    ((Submodule.mem_orthogonal T.range _).mp (Submodule.sub_starProjection_mem_orthogonal p)
      q (T.range.starProjection_apply_mem p))
  have hpyth : ‖p‖ ^ 2 = ‖p - q‖ ^ 2 + ‖q‖ ^ 2 := by
    simpa only [← sq, sub_add_cancel] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (p - q) q horth
  have hzero : p - q = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [hnorm] at hpyth; linarith [sq_nonneg ‖p - q‖]))
  rw [sub_eq_zero.mp hzero]; exact T.range.starProjection_apply_mem p

omit [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
private lemma adjoint_comp_self_of_isometry {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
    {T : E' →L[𝕜] F'} (hT : Isometry T) : T.adjoint ∘L T = 1 := by
  let L : E' →ₗᵢ[𝕜] F' :=
    { toLinearMap := T.toLinearMap
      norm_map' := (AddMonoidHomClass.isometry_iff_norm T).mp hT }
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
  rw [comp_apply, adjoint_inner_left, one_apply_eq_self]
  exact L.inner_map_map x y

omit [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
private lemma isPartialIsometry_adjoint_of_isometry {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
    {T : E' →L[𝕜] F'} (hT : Isometry T) : T.adjoint.IsPartialIsometry := by
  rw [isPartialIsometry_iff, adjoint_adjoint, ← comp_assoc,
    adjoint_comp_self_of_isometry hT, one_def, id_comp]

omit [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
private lemma surjective_adjoint_of_isometry {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
    {T : E' →L[𝕜] F'} (hT : Isometry T) : Function.Surjective T.adjoint := fun x ↦
  ⟨T x, by rw [← comp_apply, adjoint_comp_self_of_isometry hT, one_apply_eq_self]⟩

omit [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
private lemma isStarProjection_comp_adjoint_of_isometry {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
    {T : E' →L[𝕜] F'} (hT : Isometry T) : IsStarProjection (T ∘L T.adjoint) := by
  have hsa : IsSelfAdjoint (T ∘L T.adjoint) := by
    rw [isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp, adjoint_adjoint]
  rw [isStarProjection_iff_isIdempotentElem_and_isStarNormal]
  refine ⟨?_, hsa.isStarNormal⟩
  rw [IsIdempotentElem, mul_def, comp_assoc, ← comp_assoc T.adjoint,
    adjoint_comp_self_of_isometry hT, one_def, id_comp]

/-- Characterization of complementary pairs `X + Y = 1` by the Pythagorean operator-range
norm identity `‖h‖ ^ 2 = ‖ofApply hX h‖ ^ 2 + ‖ofApply hY h‖ ^ 2`. -/
theorem add_eq_one_iff_norm_sq_eq_ofApply {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    X + Y = 1 ↔ ∀ h : K, ‖h‖ ^ 2 =
      ‖ofApply hX h‖ ^ 2 + ‖ofApply hY h‖ ^ 2 := by
  refine ⟨fun hXY h ↦ ?_, fun hnorm ↦ ?_⟩
  · rw [norm_ofApply_sq hX, norm_ofApply_sq hY, ← map_add, ← inner_add_left, ← add_apply, hXY,
      one_apply_eq_self, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
  · let S : K →L[𝕜] K := X + Y - 1
    have hSsa : IsSelfAdjoint S :=
      ((nonneg_iff_isPositive.mp hX).isSelfAdjoint.add
        (nonneg_iff_isPositive.mp hY).isSelfAdjoint).sub (IsSelfAdjoint.one _)
    have hdiag : ∀ h : K, RCLike.re ⟪S h, h⟫_𝕜 = 0 := fun h ↦ by
      have hh := hnorm h
      rw [norm_ofApply_sq hX, norm_ofApply_sq hY, ← map_add, ← inner_add_left, ← add_apply,
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)] at hh
      change RCLike.re ⟪(X + Y) h - h, h⟫_𝕜 = 0
      rw [inner_sub_left, map_sub, ← hh, sub_self]
    have hbilin : ∀ x y : K, RCLike.re ⟪S x, y⟫_𝕜 = 0 := fun x y ↦ by
      have hxy := hdiag (x + y)
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, map_add, map_add, map_add,
        hdiag x, hdiag y, zero_add, add_zero] at hxy
      have hsymm : RCLike.re ⟪S y, x⟫_𝕜 = RCLike.re ⟪S x, y⟫_𝕜 := by
        rw [← adjoint_inner_right, hSsa.adjoint_eq, ← inner_conj_symm, RCLike.conj_re]
      linarith
    have hS0 : S = 0 := ContinuousLinearMap.ext fun x ↦ by
      have hsq : ‖S x‖ ^ 2 = 0 := by
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
        exact hbilin x (S x)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact sub_eq_zero.mp hS0

/-- De Branges–Rovnyak isometric column operator `V : K →L[𝕜] WithLp 2 (HX × HY)`. -/
def deBrangesColOp {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    K →L[𝕜] WithLp 2 (OperatorRangeSpace (CFC.sqrt X) × OperatorRangeSpace (CFC.sqrt Y)) :=
  WithLp.inlL 2 𝕜 _ _ ∘L ofApply hX + WithLp.inrL 2 𝕜 _ _ ∘L ofApply hY

theorem deBrangesColOp_def {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) : deBrangesColOp hX hY =
    WithLp.inlL 2 𝕜 _ _ ∘L ofApply hX + WithLp.inrL 2 𝕜 _ _ ∘L ofApply hY := rfl

@[simp, grind =] theorem deBrangesColOp_apply {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (φ : K) : deBrangesColOp hX hY φ = WithLp.toLp 2 (ofApply hX φ, ofApply hY φ) := by
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [deBrangesColOp]

theorem isometry_deBrangesColOp {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) : Isometry (deBrangesColOp hX hY) := by
  refine AddMonoidHomClass.isometry_of_norm (deBrangesColOp hX hY) fun φ ↦ ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), deBrangesColOp_apply,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_ofApply_sq hX,
    norm_ofApply_sq hY, ← map_add, ← inner_add_left, ← add_apply, hXY, one_apply_eq_self,
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]

/-- The adjoint `(deBrangesColOp hX hY).adjoint` is a partial isometry when `X + Y = 1`. -/
theorem isPartialIsometry_adjoint_deBrangesColOp {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    (deBrangesColOp hX hY).adjoint.IsPartialIsometry :=
  isPartialIsometry_adjoint_of_isometry (isometry_deBrangesColOp hX hY hXY)

/-- The adjoint `(deBrangesColOp hX hY).adjoint` is surjective when `X + Y = 1`. -/
theorem surjective_adjoint_deBrangesColOp {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    Function.Surjective (deBrangesColOp hX hY).adjoint :=
  surjective_adjoint_of_isometry (isometry_deBrangesColOp hX hY hXY)

/-- Adjoint formula for the de Branges–Rovnyak column operator `deBrangesColOp`. -/
@[simp, grind =] theorem adjoint_deBrangesColOp_apply {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (p : WithLp 2 (OperatorRangeSpace (CFC.sqrt X) × OperatorRangeSpace (CFC.sqrt Y))) :
    (deBrangesColOp hX hY).adjoint p = (p.fst : K) + (p.snd : K) := by
  refine ext_inner_right 𝕜 fun φ ↦ ?_
  rw [adjoint_inner_left, deBrangesColOp_apply, WithLp.prod_inner_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, inner_add_left]
  change ⟪(p.fst : OperatorRangeSpace (CFC.sqrt X)), ofApply hX φ⟫_𝕜 +
      ⟪(p.snd : OperatorRangeSpace (CFC.sqrt Y)), ofApply hY φ⟫_𝕜 =
    ⟪(p.fst : K), φ⟫_𝕜 + ⟪(p.snd : K), φ⟫_𝕜
  rw [ofApply_def, adjoint_inner_right, ofApply_def, adjoint_inner_right, inclusion_apply,
    inclusion_apply]

/-- Pythagorean contraction inequality for complementary operator-range spaces. -/
theorem norm_add_sq_le_of_operatorRange {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1)
    (f : OperatorRangeSpace (CFC.sqrt X)) (g : OperatorRangeSpace (CFC.sqrt Y)) :
    ‖(f : K) + (g : K)‖ ^ 2 ≤ ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  let V := deBrangesColOp hX hY; let p := WithLp.toLp 2 (f, g)
  have hnormV : ‖V‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun φ ↦ by
    rw [one_mul, (AddMonoidHomClass.isometry_iff_norm V).mp (isometry_deBrangesColOp hX hY hXY) φ]
  have hnormVadj : ‖V.adjoint‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  calc ‖(f : K) + (g : K)‖ ^ 2 = ‖V.adjoint p‖ ^ 2 := by rw [adjoint_deBrangesColOp_apply]; rfl
    _ ≤ (‖V.adjoint‖ * ‖p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (V.adjoint.le_opNorm p) 2
    _ ≤ (1 * ‖p‖) ^ 2 := by gcongr
    _ = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by rw [one_mul, WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Pythagorean equality criterion for complementary operator-range spaces. -/
theorem norm_add_sq_eq_iff_of_operatorRange {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1)
    (f : OperatorRangeSpace (CFC.sqrt X)) (g : OperatorRangeSpace (CFC.sqrt Y)) :
    ‖(f : K) + (g : K)‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 ↔
      ∃ φ : K, f = ofApply hX φ ∧ g = ofApply hY φ := by
  let V := deBrangesColOp hX hY; let p := WithLp.toLp 2 (f, g)
  have hiff := norm_adjoint_sq_eq_iff_mem_range_of_isometry (isometry_deBrangesColOp hX hY hXY) p
  rw [adjoint_deBrangesColOp_apply, WithLp.prod_norm_sq_eq_of_L2] at hiff
  refine hiff.trans ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, ?_, ?_⟩, fun ⟨φ, hf, hg⟩ ↦ ⟨φ, by simp [p, hf, hg]⟩⟩
  · simpa [V, p] using congrArg (fun q : WithLp 2 (_ × _) ↦ q.fst) hφ.symm
  · simpa [V, p] using congrArg (fun q : WithLp 2 (_ × _) ↦ q.snd) hφ.symm

theorem mem_orthogonal_range_deBrangesColOp_iff_add_eq_zero {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (p : WithLp 2 (OperatorRangeSpace (CFC.sqrt X) × OperatorRangeSpace (CFC.sqrt Y))) :
    p ∈ (LinearMap.range (deBrangesColOp hX hY).toLinearMap)ᗮ ↔
      (p.fst : K) + (p.snd : K) = 0 := by
  change p ∈ (deBrangesColOp hX hY).rangeᗮ ↔ _
  rw [ContinuousLinearMap.orthogonal_range, LinearMap.mem_ker, coe_coe,
    adjoint_deBrangesColOp_apply]

/-- Orthogonal complement of the range of `deBrangesColOp`. -/
theorem mem_orthogonal_range_deBrangesColOp_iff_closure_comp {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1)
    (p : WithLp 2 (OperatorRangeSpace (CFC.sqrt X) × OperatorRangeSpace (CFC.sqrt Y))) :
    p ∈ (LinearMap.range (deBrangesColOp hX hY).toLinearMap)ᗮ ↔
      ∃ k ∈ (LinearMap.range (X ∘L Y).toLinearMap).topologicalClosure,
        (p.fst : K) = -(CFC.sqrt X (CFC.sqrt Y k)) ∧
          (p.snd : K) = CFC.sqrt X (CFC.sqrt Y k) := by
  rw [mem_orthogonal_range_deBrangesColOp_iff_add_eq_zero]
  have hComp := nonneg_comp_of_add_eq_one hX hY hXY
  have hsqrt := cfcSqrt_comp_eq_cfcSqrt_comp_cfcSqrt hX hY hXY
  refine ⟨fun hadd ↦ ?_, fun ⟨k, _, hfst, hsnd⟩ ↦ by rw [hfst, hsnd, neg_add_cancel]⟩
  have hp2 : (p.snd : K) ∈ LinearMap.range (CFC.sqrt (X ∘L Y)).toLinearMap := by
    rw [hsqrt, ← range_cfcSqrt_inf_range_cfcSqrt_of_add_eq_one hX hY hXY]
    exact ⟨(neg_eq_of_add_eq_zero_right hadd).symm ▸ Submodule.neg_mem _ p.fst.mem_range,
      p.snd.mem_range⟩
  let y : OperatorRangeSpace (CFC.sqrt (X ∘L Y)) := ofMem _ (p.snd : K) hp2
  let k := ((closureRangeEquiv hComp).symm y : K)
  have hk_eq : CFC.sqrt X (CFC.sqrt Y k) = (p.snd : K) := by
    have h1 := coe_closureRangeEquiv hComp ((closureRangeEquiv hComp).symm y)
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    simpa only [hsqrt, comp_apply, y, coe_ofMem] using h1.symm
  exact ⟨k, ((closureRangeEquiv hComp).symm y).property,
    by rw [hk_eq]; exact eq_neg_of_add_eq_zero_left hadd, hk_eq.symm⟩

/-- Surjectivity of `deBrangesColOp` characterizes orthogonal projections. -/
theorem surjective_deBrangesColOp_iff {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    Function.Surjective (deBrangesColOp hX hY) ↔ IsStarProjection X := by
  let V := deBrangesColOp hX hY
  have hV := isometry_deBrangesColOp hX hY hXY
  have : CompleteSpace ↥V.range := hV.isClosedEmbedding.isClosed_range.completeSpace_coe
  have hsurj : Function.Surjective V ↔ V.rangeᗮ = ⊥ :=
    ⟨fun hs ↦ by rw [LinearMap.range_eq_top.mpr hs, Submodule.top_orthogonal_eq_bot],
      fun hbot p ↦ by
        change p ∈ V.range
        rw [← V.range.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]; trivial⟩
  have htfae := (complementary_isStarProjection_tfae hX hY hXY).out 1 5
  rw [hsurj, htfae, disjoint_iff]
  refine ⟨fun hbot ↦ eq_bot_iff.mpr fun ψ ⟨hψX, hψY⟩ ↦ ?_, fun hbot ↦ eq_bot_iff.mpr fun p hp ↦ ?_⟩
  · let p := WithLp.toLp 2 (ofMem (CFC.sqrt X) ψ hψX, -ofMem (CFC.sqrt Y) ψ hψY)
    have hp : p ∈ V.rangeᗮ :=
      (mem_orthogonal_range_deBrangesColOp_iff_add_eq_zero hX hY p).mpr (by simp [p])
    rw [hbot, Submodule.mem_bot] at hp
    simpa [p] using congrArg (fun q : WithLp 2
      (OperatorRangeSpace (CFC.sqrt X) × OperatorRangeSpace (CFC.sqrt Y)) ↦ (q.fst : K)) hp
  · have hadd := (mem_orthogonal_range_deBrangesColOp_iff_add_eq_zero hX hY p).mp hp
    have hmem : (p.fst : K) ∈ LinearMap.range (CFC.sqrt X).toLinearMap ⊓
        LinearMap.range (CFC.sqrt Y).toLinearMap :=
      ⟨p.fst.mem_range, (eq_neg_of_add_eq_zero_left hadd) ▸ Submodule.neg_mem _ p.snd.mem_range⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hsnd : (p.snd : K) = 0 := by rw [eq_neg_of_add_eq_zero_right hadd, hmem, neg_zero]
    exact WithLp.ofLp_injective 2 <| by
      rw [WithLp.ofLp_zero]
      exact Prod.ext (by ext; simpa using hmem) (by ext; simpa using hsnd)

/-- Block-operator formula for `V ∘L V†`. -/
theorem deBrangesColOp_comp_adjoint_eq_blockOp {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    deBrangesColOp hX hY ∘L (deBrangesColOp hX hY).adjoint =
      blockOp (ofApply hX ∘L inclusion (CFC.sqrt X)) (ofApply hX ∘L inclusion (CFC.sqrt Y))
        (ofApply hY ∘L inclusion (CFC.sqrt X)) (ofApply hY ∘L inclusion (CFC.sqrt Y)) := by
  refine ContinuousLinearMap.ext fun p ↦ WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
    simp [comp_apply, deBrangesColOp_apply, adjoint_deBrangesColOp_apply, blockOp_apply]

/-- When `X + Y = 1`, `deBrangesColOp hX hY ∘L (deBrangesColOp hX hY).adjoint` is an orthogonal
projection. -/
theorem isStarProjection_deBrangesColOp_comp_adjoint {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    IsStarProjection (deBrangesColOp hX hY ∘L (deBrangesColOp hX hY).adjoint) :=
  isStarProjection_comp_adjoint_of_isometry (isometry_deBrangesColOp hX hY hXY)

/-- When `X + Y = 1`, `deBrangesColOp hX hY ∘L (deBrangesColOp hX hY).adjoint` equals the
orthogonal projection onto `ran (deBrangesColOp hX hY)`. -/
theorem deBrangesColOp_comp_adjoint_eq_starProjection {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1)
    [(deBrangesColOp hX hY).range.HasOrthogonalProjection] :
    deBrangesColOp hX hY ∘L (deBrangesColOp hX hY).adjoint =
      (deBrangesColOp hX hY).range.starProjection :=
  comp_adjoint_eq_starProjection_range (isometry_deBrangesColOp hX hY hXY)

/-! ### Closed-Range Column Model `W = col(X^{1/2}, Y^{1/2})` and Unitary Equivalence `U` -/

/-- Unitary block-diagonal equivalence from `(ran X)⁻ × (ran Y)⁻` onto
`OperatorRangeSpace (CFC.sqrt X) × OperatorRangeSpace (CFC.sqrt Y)`. -/
def deBrangesProdEquiv {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    WithLp 2 (↥(LinearMap.range X.toLinearMap).topologicalClosure ×
        ↥(LinearMap.range Y.toLinearMap).topologicalClosure) ≃ₗᵢ[𝕜]
      WithLp 2 (OperatorRangeSpace (CFC.sqrt X) × OperatorRangeSpace (CFC.sqrt Y)) :=
  { toLinearEquiv :=
      { toFun := fun p ↦ WithLp.toLp 2 (closureRangeEquiv hX p.fst, closureRangeEquiv hY p.snd)
        invFun := fun q ↦
          WithLp.toLp 2 ((closureRangeEquiv hX).symm q.fst, (closureRangeEquiv hY).symm q.snd)
        map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 <| Prod.ext (map_add _ _ _) (map_add _ _ _)
        map_smul' := fun _ _ ↦
          WithLp.ofLp_injective 2 <| Prod.ext (map_smul _ _ _) (map_smul _ _ _)
        left_inv := fun p ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
        right_inv := fun q ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp) }
    norm_map' := fun p ↦ by
      have h1 := WithLp.prod_norm_eq_of_L2
        (WithLp.toLp 2 (closureRangeEquiv hX p.fst, closureRangeEquiv hY p.snd))
      have h2 := WithLp.prod_norm_eq_of_L2 p
      change ‖WithLp.toLp 2 (closureRangeEquiv hX p.fst, closureRangeEquiv hY p.snd)‖ = ‖p‖
      rw [h1, h2]; simp only [WithLp.toLp_fst, WithLp.toLp_snd, LinearIsometryEquiv.norm_map] }

theorem deBrangesProdEquiv_def {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (deBrangesProdEquiv hX hY : _ → _) =
      fun p ↦ WithLp.toLp 2 (closureRangeEquiv hX p.fst, closureRangeEquiv hY p.snd) := rfl

@[simp, grind =] theorem deBrangesProdEquiv_apply {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (p : WithLp 2 (↥(LinearMap.range X.toLinearMap).topologicalClosure ×
      ↥(LinearMap.range Y.toLinearMap).topologicalClosure)) :
    deBrangesProdEquiv hX hY p =
      WithLp.toLp 2 (closureRangeEquiv hX p.fst, closureRangeEquiv hY p.snd) := rfl

/-- Closed-range column isometry `W : K →L[𝕜] WithLp 2 ((ran X)⁻ × (ran Y)⁻)`. -/
def sqrtColOp {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    K →L[𝕜] WithLp 2 (↥(LinearMap.range X.toLinearMap).topologicalClosure ×
      ↥(LinearMap.range Y.toLinearMap).topologicalClosure) :=
  WithLp.inlL 2 𝕜 _ _ ∘L (CFC.sqrt X).codRestrict _ (fun φ ↦
    topologicalClosure_range_cfcSqrt hX ▸ Submodule.le_topologicalClosure _ ⟨φ, rfl⟩) +
  WithLp.inrL 2 𝕜 _ _ ∘L (CFC.sqrt Y).codRestrict _ (fun φ ↦
    topologicalClosure_range_cfcSqrt hY ▸ Submodule.le_topologicalClosure _ ⟨φ, rfl⟩)

theorem sqrtColOp_def {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    sqrtColOp hX hY =
      WithLp.inlL 2 𝕜 _ _ ∘L (CFC.sqrt X).codRestrict _ (fun φ ↦
        topologicalClosure_range_cfcSqrt hX ▸ Submodule.le_topologicalClosure _ ⟨φ, rfl⟩) +
      WithLp.inrL 2 𝕜 _ _ ∘L (CFC.sqrt Y).codRestrict _ (fun φ ↦
        topologicalClosure_range_cfcSqrt hY ▸ Submodule.le_topologicalClosure _ ⟨φ, rfl⟩) := rfl

@[simp, grind =] theorem sqrtColOp_apply_fst_coe {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (φ : K) : ((sqrtColOp hX hY φ).fst : K) = CFC.sqrt X φ := by simp [sqrtColOp]

@[simp, grind =] theorem sqrtColOp_apply_snd_coe {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (φ : K) : ((sqrtColOp hX hY φ).snd : K) = CFC.sqrt Y φ := by simp [sqrtColOp]

/-- Unitary intertwining `deBrangesProdEquiv hX hY ∘L sqrtColOp hX hY = deBrangesColOp hX hY`. -/
@[simp] theorem deBrangesProdEquiv_comp_sqrtColOp {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (deBrangesProdEquiv hX hY).toLinearIsometry.toContinuousLinearMap ∘L sqrtColOp hX hY =
      deBrangesColOp hX hY := by
  refine ContinuousLinearMap.ext fun φ ↦ WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
    ext <;> simp [cfcSqrt_apply_cfcSqrt hX φ, cfcSqrt_apply_cfcSqrt hY φ]

theorem isometry_sqrtColOp {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) : Isometry (sqrtColOp hX hY) := by
  have hW : sqrtColOp hX hY =
      (deBrangesProdEquiv hX hY).symm.toLinearIsometry.toContinuousLinearMap ∘L
        deBrangesColOp hX hY := ContinuousLinearMap.ext fun φ ↦ by
    have hφ := DFunLike.congr_fun (deBrangesProdEquiv_comp_sqrtColOp hX hY) φ
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] at hφ ⊢
    exact (deBrangesProdEquiv hX hY).eq_symm_apply.mpr hφ
  rw [hW]; exact (deBrangesProdEquiv hX hY).symm.isometry.comp (isometry_deBrangesColOp hX hY hXY)

/-- The adjoint `(sqrtColOp hX hY).adjoint` is a partial isometry when `X + Y = 1`. -/
theorem isPartialIsometry_adjoint_sqrtColOp {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    (sqrtColOp hX hY).adjoint.IsPartialIsometry :=
  isPartialIsometry_adjoint_of_isometry (isometry_sqrtColOp hX hY hXY)

/-- The adjoint `(sqrtColOp hX hY).adjoint` is surjective when `X + Y = 1`. -/
theorem surjective_adjoint_sqrtColOp {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    Function.Surjective (sqrtColOp hX hY).adjoint :=
  surjective_adjoint_of_isometry (isometry_sqrtColOp hX hY hXY)

/-- Adjoint formula for the closed-range column operator `sqrtColOp`. -/
@[simp, grind =] theorem adjoint_sqrtColOp_apply {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (p : WithLp 2 (↥(LinearMap.range X.toLinearMap).topologicalClosure ×
      ↥(LinearMap.range Y.toLinearMap).topologicalClosure)) :
    (sqrtColOp hX hY).adjoint p = CFC.sqrt X (p.fst : K) + CFC.sqrt Y (p.snd : K) := by
  refine ext_inner_right 𝕜 fun φ ↦ ?_
  rw [adjoint_inner_left, WithLp.prod_inner_apply, inner_add_left]
  change ⟪(p.fst : K), ((sqrtColOp hX hY φ).fst : K)⟫_𝕜 +
      ⟪(p.snd : K), ((sqrtColOp hX hY φ).snd : K)⟫_𝕜 = _
  rw [sqrtColOp_apply_fst_coe, sqrtColOp_apply_snd_coe,
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg X)).inner_left_eq_inner_right,
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Y)).inner_left_eq_inner_right]

theorem norm_cfcSqrt_add_cfcSqrt_sq_le {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1)
    (f : ↥(LinearMap.range X.toLinearMap).topologicalClosure)
    (g : ↥(LinearMap.range Y.toLinearMap).topologicalClosure) :
    ‖CFC.sqrt X (f : K) + CFC.sqrt Y (g : K)‖ ^ 2 ≤ ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  simpa only [coe_closureRangeEquiv, LinearIsometryEquiv.norm_map] using
    norm_add_sq_le_of_operatorRange hX hY hXY (closureRangeEquiv hX f) (closureRangeEquiv hY g)

/-- Pythagorean equality criterion for the closed-range column operator `sqrtColOp`. -/
theorem norm_cfcSqrt_add_cfcSqrt_sq_eq_iff {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1)
    (f : ↥(LinearMap.range X.toLinearMap).topologicalClosure)
    (g : ↥(LinearMap.range Y.toLinearMap).topologicalClosure) :
    ‖CFC.sqrt X (f : K) + CFC.sqrt Y (g : K)‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 ↔
      ∃ h : K, (f : K) = CFC.sqrt X h ∧ (g : K) = CFC.sqrt Y h := by
  let W := sqrtColOp hX hY; let p := WithLp.toLp 2 (f, g)
  have hiff := norm_adjoint_sq_eq_iff_mem_range_of_isometry (isometry_sqrtColOp hX hY hXY) p
  rw [adjoint_sqrtColOp_apply, WithLp.prod_norm_sq_eq_of_L2] at hiff
  refine hiff.trans ⟨fun ⟨h, hh⟩ ↦ ⟨h, ?_, ?_⟩, fun ⟨h, hf, hg⟩ ↦
    ⟨h, WithLp.ofLp_injective 2 <| Prod.ext (Subtype.ext (by simpa [p] using hf.symm))
      (Subtype.ext (by simpa [p] using hg.symm))⟩⟩
  · simpa [W, p] using congrArg (fun q : WithLp 2
      (↥(LinearMap.range X.toLinearMap).topologicalClosure ×
       ↥(LinearMap.range Y.toLinearMap).topologicalClosure) ↦ (q.fst : K)) hh.symm
  · simpa [W, p] using congrArg (fun q : WithLp 2
      (↥(LinearMap.range X.toLinearMap).topologicalClosure ×
       ↥(LinearMap.range Y.toLinearMap).topologicalClosure) ↦ (q.snd : K)) hh.symm

private lemma eq_of_mem_closure_range_of_cfcSqrt_eq {A : K →L[𝕜] K} (hA : 0 ≤ A) {u v : K}
    (hu : u ∈ (LinearMap.range A.toLinearMap).topologicalClosure)
    (hv : v ∈ (LinearMap.range A.toLinearMap).topologicalClosure)
    (heq : CFC.sqrt A u = CFC.sqrt A v) : u = v := by
  have hdiff : u - v ∈
      (LinearMap.ker (CFC.sqrt A).toLinearMap) ⊓ (LinearMap.ker (CFC.sqrt A).toLinearMap)ᗮ :=
    ⟨by change CFC.sqrt A (u - v) = 0; rw [map_sub, sub_eq_zero, heq],
      Submodule.sub_mem _ ((orthogonal_ker_cfcSqrt hA).symm ▸ hu)
        ((orthogonal_ker_cfcSqrt hA).symm ▸ hv)⟩
  rw [(LinearMap.ker (CFC.sqrt A).toLinearMap).orthogonal_disjoint.eq_bot, Submodule.mem_bot,
    sub_eq_zero] at hdiff; exact hdiff

private lemma cfcSqrt_mem_closure_range_of_mem_closure_comp {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) {k : K}
    (hk : k ∈ (LinearMap.range (X ∘L Y).toLinearMap).topologicalClosure) :
    CFC.sqrt Y k ∈ (LinearMap.range X.toLinearMap).topologicalClosure := by
  have hkX : k ∈ (LinearMap.range X.toLinearMap).topologicalClosure :=
    (topologicalClosure_range_inf_of_add_eq_one hX hY hXY ▸ hk).1
  rw [← orthogonal_ker_cfcSqrt hX, Submodule.mem_orthogonal]; intro z hz
  rw [← orthogonal_ker_cfcSqrt hX] at hkX
  have hzY : CFC.sqrt Y z ∈ LinearMap.ker (CFC.sqrt X).toLinearMap := by
    rw [LinearMap.mem_ker, coe_coe, ← comp_apply, cfcSqrt_comp_comm_of_add_eq_one hXY, comp_apply]
    rw [LinearMap.mem_ker, coe_coe] at hz; rw [hz, map_zero]
  rw [← (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Y)).inner_left_eq_inner_right]
  exact hkX (CFC.sqrt Y z) hzY

/-- Orthogonal complement of the range of `sqrtColOp`. -/
theorem mem_orthogonal_range_sqrtColOp_iff {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1)
    (p : WithLp 2 (↥(LinearMap.range X.toLinearMap).topologicalClosure ×
      ↥(LinearMap.range Y.toLinearMap).topologicalClosure)) :
    p ∈ (LinearMap.range (sqrtColOp hX hY).toLinearMap)ᗮ ↔
      ∃ k ∈ (LinearMap.range (X ∘L Y).toLinearMap).topologicalClosure,
        (p.fst : K) = -(CFC.sqrt Y k) ∧ (p.snd : K) = CFC.sqrt X k := by
  change p ∈ (sqrtColOp hX hY).rangeᗮ ↔ _
  rw [ContinuousLinearMap.orthogonal_range, LinearMap.mem_ker, coe_coe, adjoint_sqrtColOp_apply]
  have hcomm := cfcSqrt_comp_comm_of_add_eq_one hXY
  refine ⟨fun hadd ↦ ?_, fun ⟨k, _, hfst, hsnd⟩ ↦ by
    rw [hfst, hsnd, map_neg, ← comp_apply, hcomm, comp_apply, neg_add_cancel]⟩
  have hVmem : deBrangesProdEquiv hX hY p ∈
      (LinearMap.range (deBrangesColOp hX hY).toLinearMap)ᗮ := by
    rw [mem_orthogonal_range_deBrangesColOp_iff_add_eq_zero]; simpa using hadd
  obtain ⟨k, hk, hfst, hsnd⟩ :=
    (mem_orthogonal_range_deBrangesColOp_iff_closure_comp hX hY hXY _).mp hVmem
  have hk' : k ∈ (LinearMap.range (Y ∘L X).toLinearMap).topologicalClosure := by
    rwa [← comp_comm_of_add_eq_one hXY]
  refine ⟨k, hk,
    eq_of_mem_closure_range_of_cfcSqrt_eq hX p.fst.property
      (Submodule.neg_mem _ (cfcSqrt_mem_closure_range_of_mem_closure_comp hX hY hXY hk))
      (by simpa [map_neg] using hfst),
    eq_of_mem_closure_range_of_cfcSqrt_eq hY p.snd.property
      (cfcSqrt_mem_closure_range_of_mem_closure_comp hY hX (add_comm X Y ▸ hXY) hk')
      (by have hs : CFC.sqrt Y (p.snd : K) = CFC.sqrt X (CFC.sqrt Y k) := by simpa using hsnd
          rw [hs, ← comp_apply, hcomm, comp_apply])⟩

/-- Surjectivity of `sqrtColOp hX hY` characterizes orthogonal projections. -/
theorem surjective_sqrtColOp_iff {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    Function.Surjective (sqrtColOp hX hY) ↔ IsStarProjection X := by
  have hsurj : Function.Surjective (sqrtColOp hX hY) ↔
      Function.Surjective (deBrangesColOp hX hY) := by
    rw [← deBrangesProdEquiv_comp_sqrtColOp hX hY]
    refine ⟨fun h y ↦ ?_, fun h q ↦ ?_⟩
    · obtain ⟨x, hx⟩ := h ((deBrangesProdEquiv hX hY).symm y); refine ⟨x, ?_⟩
      rw [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, hx, LinearIsometryEquiv.apply_symm_apply]
    · obtain ⟨x, hx⟩ := h (deBrangesProdEquiv hX hY q)
      refine ⟨x, (deBrangesProdEquiv hX hY).injective ?_⟩
      simpa only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry] using hx
  exact hsurj.trans (surjective_deBrangesColOp_iff hX hY hXY)

/-- Block-operator formula `W ∘L W† = [[X, X^{1/2} Y^{1/2}], [Y^{1/2} X^{1/2}, Y]]`. -/
theorem sqrtColOp_comp_adjoint_eq_blockOp {X Y : K →L[𝕜] K} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    let K₁ := (LinearMap.range X.toLinearMap).topologicalClosure
    let K₂ := (LinearMap.range Y.toLinearMap).topologicalClosure
    let W₁₁ : K₁ →L[𝕜] K₁ :=
      (X ∘L K₁.subtypeL).codRestrict K₁ fun f ↦ Submodule.le_topologicalClosure _ ⟨(f : K), rfl⟩
    let W₁₂ : K₂ →L[𝕜] K₁ :=
      ((CFC.sqrt X ∘L CFC.sqrt Y) ∘L K₂.subtypeL).codRestrict K₁ fun g ↦ by
        change CFC.sqrt X (CFC.sqrt Y (g : K)) ∈ (LinearMap.range X.toLinearMap).topologicalClosure
        rw [← topologicalClosure_range_cfcSqrt hX]; exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
    let W₂₁ : K₁ →L[𝕜] K₂ :=
      ((CFC.sqrt Y ∘L CFC.sqrt X) ∘L K₁.subtypeL).codRestrict K₂ fun f ↦ by
        change CFC.sqrt Y (CFC.sqrt X (f : K)) ∈ (LinearMap.range Y.toLinearMap).topologicalClosure
        rw [← topologicalClosure_range_cfcSqrt hY]; exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
    let W₂₂ : K₂ →L[𝕜] K₂ :=
      (Y ∘L K₂.subtypeL).codRestrict K₂ fun g ↦ Submodule.le_topologicalClosure _ ⟨(g : K), rfl⟩
    sqrtColOp hX hY ∘L (sqrtColOp hX hY).adjoint = blockOp W₁₁ W₁₂ W₂₁ W₂₂ := by
  intro K₁ K₂ W₁₁ W₁₂ W₂₁ W₂₂
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rw [comp_apply, adjoint_sqrtColOp_apply, map_add, blockOp_apply]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> ext
  · change ((sqrtColOp hX hY (CFC.sqrt X (p.fst : K)) +
        sqrtColOp hX hY (CFC.sqrt Y (p.snd : K))).fst : K) =
      ((W₁₁ p.fst + W₁₂ p.snd : K₁) : K)
    simp [W₁₁, W₁₂, cfcSqrt_apply_cfcSqrt hX]
  · change ((sqrtColOp hX hY (CFC.sqrt X (p.fst : K)) +
        sqrtColOp hX hY (CFC.sqrt Y (p.snd : K))).snd : K) =
      ((W₂₁ p.fst + W₂₂ p.snd : K₂) : K)
    simp [W₂₁, W₂₂, cfcSqrt_apply_cfcSqrt hY]

/-- When `X + Y = 1`, `sqrtColOp hX hY ∘L (sqrtColOp hX hY).adjoint` is an orthogonal
projection. -/
theorem isStarProjection_sqrtColOp_comp_adjoint {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1) :
    IsStarProjection (sqrtColOp hX hY ∘L (sqrtColOp hX hY).adjoint) :=
  isStarProjection_comp_adjoint_of_isometry (isometry_sqrtColOp hX hY hXY)

/-- When `X + Y = 1`, `sqrtColOp hX hY ∘L (sqrtColOp hX hY).adjoint` equals the orthogonal
projection onto `ran (sqrtColOp hX hY)`. -/
theorem sqrtColOp_comp_adjoint_eq_starProjection {X Y : K →L[𝕜] K}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y = 1)
    [(sqrtColOp hX hY).range.HasOrthogonalProjection] :
    sqrtColOp hX hY ∘L (sqrtColOp hX hY).adjoint =
      (sqrtColOp hX hY).range.starProjection :=
  comp_adjoint_eq_starProjection_range (isometry_sqrtColOp hX hY hXY)

end ColumnModels

/-! ### Positive and Negative Witnesses -/

section Witnesses

private lemma isStarProjection_blockOp_diag (a b : ℝ →L[ℝ] ℝ)
    (ha : IsStarProjection a) (hb : IsStarProjection b) : IsStarProjection (blockOp a 0 0 b) := by
  rw [isStarProjection_iff_isIdempotentElem_and_isStarNormal]
  refine ⟨by rw [IsIdempotentElem, mul_def, blockOp_comp_blockOp]; simp [← mul_def,
      ha.isIdempotentElem.eq, hb.isIdempotentElem.eq],
    (isSelfAdjoint_blockOp_iff.mpr ⟨ha.isSelfAdjoint, hb.isSelfAdjoint, by simp⟩).isStarNormal⟩

/-- Positive witness on `WithLp 2 (ℝ × ℝ)`: `P = blockOp 1 0 0 0`, `Q = blockOp 0 0 0 1`. -/
theorem exists_surjective_deBrangesColOp_real :
    ∃ (P Q : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)), ∃ (hP : 0 ≤ P) (hQ : 0 ≤ Q),
      P + Q = 1 ∧ IsStarProjection P ∧ Function.Surjective (deBrangesColOp hP hQ) := by
  let P : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) := blockOp 1 0 0 0
  let Q : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) := blockOp 0 0 0 1
  have h1 : IsStarProjection (1 : ℝ →L[ℝ] ℝ) :=
    isStarProjection_iff_isIdempotentElem_and_isStarNormal.mpr
      ⟨IsIdempotentElem.one, (IsSelfAdjoint.one _).isStarNormal⟩
  have h0 : IsStarProjection (0 : ℝ →L[ℝ] ℝ) :=
    isStarProjection_iff_isIdempotentElem_and_isStarNormal.mpr
      ⟨IsIdempotentElem.zero, (IsSelfAdjoint.zero _).isStarNormal⟩
  have hP := isStarProjection_blockOp_diag 1 0 h1 h0
  have hQ := isStarProjection_blockOp_diag 0 1 h0 h1
  have hPQ : P + Q = 1 := by
    change blockOp (1 : ℝ →L[ℝ] ℝ) 0 0 0 + blockOp 0 0 0 1 = 1; rw [← blockOp_add]; simp
  exact ⟨P, Q, hP.nonneg, hQ.nonneg, hPQ, hP,
    (surjective_deBrangesColOp_iff hP.nonneg hQ.nonneg hPQ).mpr hP⟩

/-- Negative witness on `ℝ`: `X = (1 / 2 : ℝ) • 1` gives `X + X = 1` without being a projection. -/
theorem exists_nonSurjective_deBrangesColOp_real :
    ∃ (X Y : ℝ →L[ℝ] ℝ), ∃ (hX : 0 ≤ X) (hY : 0 ≤ Y),
      X + Y = 1 ∧ ¬ IsStarProjection X ∧ ¬ Function.Surjective (deBrangesColOp hX hY) := by
  let X : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • 1
  have hX : 0 ≤ X := smul_nonneg (by norm_num) (nonneg_iff_isPositive.mpr isPositive_one)
  have hXX : X + X = 1 := by ext; simp [X]; ring
  have hnot : ¬ IsStarProjection X := fun hP ↦ by
    have h1 := DFunLike.congr_fun hP.isIdempotentElem.eq 1; simp [X] at h1
  refine ⟨X, X, hX, hX, hXX, hnot, ?_⟩; rw [surjective_deBrangesColOp_iff hX hX hXX]; exact hnot

end Witnesses

end ContinuousLinearMap
