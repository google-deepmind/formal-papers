/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap

/-!
# Ascending Principal Angles, Biorthogonal Bases, and Line Interlacing

This module develops the ascending principal angles between subspaces of a finite-dimensional real
or complex inner product space, their Jordan–Björck–Golub biorthogonal principal-vector
characterization, equidimensional direct-sum stabilization, and Thompson's one-dimensional
line-interlacing inequalities, following Jordan, *Bull. Soc. Math. France* 3 (1875), 103–174,
Björck and Golub, *Math. Comp.* 27 (1973), 579–594, and Thompson, *Linear Algebra Appl.* 5 (1972),
1–12. All theorems are proved under standard Lean axioms.

## Main declarations

* Ascending principal angles and fundamental bridges: `Submodule.ascendingPrincipalAngle`,
  `Submodule.ascendingPrincipalAngle_def`, `Submodule.ascendingPrincipalAngle_comm`,
  `Submodule.ascendingPrincipalAngle_comm_apply`, `Submodule.ascendingPrincipalAngle_nonneg`,
  `Submodule.ascendingPrincipalAngle_le_pi_div_two`, `Submodule.ascendingPrincipalAngle_monotone`,
  `Submodule.cos_ascendingPrincipalAngle`, `Submodule.sin_ascendingPrincipalAngle`,
  `Submodule.sin_ascendingPrincipalAngle_nonneg`, `Submodule.principalCosines_of_min_le`,
  `Submodule.ascendingPrincipalAngle_of_min_le`,
  `Submodule.principalCosines_eq_one_of_lt_finrank_inf`,
  `Submodule.ascendingPrincipalAngle_eq_zero_of_lt_finrank_inf`,
  `Submodule.principalCosines_self_of_lt`, `Submodule.ascendingPrincipalAngle_self_of_lt`,
  `Submodule.cos_ascendingPrincipalAngle_eq_singularValues_overlapOperator`,
  `Submodule.principalSines_sq_add_principalCosines_sub_sq`,
  `Submodule.ascendingPrincipalAngle_eq_principalAngles_sub`,
  `Submodule.ascendingPrincipalAngle_sub_one_eq_maxPrincipalAngle`.
* Biorthogonal principal-vector bases and equidimensional stabilization:
  `Submodule.orthonormal_and_span_of_orthonormalBasis`,
  `Submodule.exists_orthonormal_span_inner_eq_principalCosines`,
  `Submodule.principalCosines_eq_of_biorthogonal`,
  `Submodule.ascendingPrincipalAngle_eq_arccos_of_biorthogonal`,
  `Submodule.equidimLift`, `Submodule.equidimLift_def`, `Submodule.finrank_equidimLift`,
  `Submodule.principalCosines_equidimLift_of_finrank_le`,
  `Submodule.ascendingPrincipalAngle_equidimLift_of_finrank_le`.
* Thompson line-interlacing and three-dimensional witness:
  `Submodule.ascendingPrincipalAngle_line_interlacing`,
  `Submodule.ascendingPrincipalAngle_zero_le_of_finrank_eq_one`,
  `Submodule.ascendingPrincipalAngle_le_of_finrank_eq_one`,
  `Submodule.ascendingPrincipalAngle_finThree_line_interlacing_witness`.

## References

* Saugata Basu, Nathanael Cox, *Harmonic Persistent Homology*, arXiv:2105.15170 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Module
open scoped InnerProductSpace

namespace Submodule

/-! ### Section 1: Ascending principal angles and singular-value bridges -/

section AscendingPrincipalAngles

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The `i`-th ascending principal angle `arccos (U.principalCosines V i) ∈ [0, π / 2]` between two
subspaces of a finite-dimensional inner product space. -/
def ascendingPrincipalAngle (U V : Submodule 𝕜 E) (i : ℕ) : ℝ :=
  Real.arccos (U.principalCosines V i)

/-- Definitional expansion of `Submodule.ascendingPrincipalAngle`. -/
theorem ascendingPrincipalAngle_def (U V : Submodule 𝕜 E) (i : ℕ) :
    U.ascendingPrincipalAngle V i = Real.arccos (U.principalCosines V i) := rfl

/-- Unconditional symmetry of the ascending principal angle sequence. -/
theorem ascendingPrincipalAngle_comm (U V : Submodule 𝕜 E) :
    U.ascendingPrincipalAngle V = V.ascendingPrincipalAngle U := by
  funext i
  rw [ascendingPrincipalAngle_def, ascendingPrincipalAngle_def, U.principalCosines_comm V]

/-- Pointwise symmetry of the `i`-th ascending principal angle. -/
theorem ascendingPrincipalAngle_comm_apply (U V : Submodule 𝕜 E) (i : ℕ) :
    U.ascendingPrincipalAngle V i = V.ascendingPrincipalAngle U i :=
  congrFun (U.ascendingPrincipalAngle_comm V) i

/-- Every ascending principal angle is nonnegative. -/
theorem ascendingPrincipalAngle_nonneg (U V : Submodule 𝕜 E) (i : ℕ) :
    0 ≤ U.ascendingPrincipalAngle V i :=
  Real.arccos_nonneg _

/-- Every ascending principal angle is at most `π / 2`. -/
theorem ascendingPrincipalAngle_le_pi_div_two (U V : Submodule 𝕜 E) (i : ℕ) :
    U.ascendingPrincipalAngle V i ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.2 (U.principalCosines_nonneg V i)

/-- The ascending principal angles form a nondecreasing sequence `θ₀ ≤ θ₁ ≤ ⋯`. -/
theorem ascendingPrincipalAngle_monotone (U V : Submodule 𝕜 E) :
    Monotone (U.ascendingPrincipalAngle V) := fun _ _ hij ↦
  Real.arccos_le_arccos (U.principalCosines_antitone V hij)

/-- The cosine of the `i`-th ascending principal angle is the `i`-th principal cosine. -/
@[simp, grind =]
theorem cos_ascendingPrincipalAngle (U V : Submodule 𝕜 E) (i : ℕ) :
    Real.cos (U.ascendingPrincipalAngle V i) = U.principalCosines V i :=
  Real.cos_arccos (by linarith [U.principalCosines_nonneg V i]) (U.principalCosines_le_one V i)

/-- The sine of the `i`-th ascending principal angle equals `√(1 - U.principalCosines V i ^ 2)`. -/
theorem sin_ascendingPrincipalAngle (U V : Submodule 𝕜 E) (i : ℕ) :
    Real.sin (U.ascendingPrincipalAngle V i) = √(1 - U.principalCosines V i ^ 2) :=
  Real.sin_arccos _

/-- The sine of any ascending principal angle is nonnegative. -/
theorem sin_ascendingPrincipalAngle_nonneg (U V : Submodule 𝕜 E) (i : ℕ) :
    0 ≤ Real.sin (U.ascendingPrincipalAngle V i) := by
  rw [sin_ascendingPrincipalAngle]; exact Real.sqrt_nonneg _

/-- Beyond `min (dim U) (dim V)`, all principal cosines vanish. -/
theorem principalCosines_of_min_le (U V : Submodule 𝕜 E) {i : ℕ}
    (hi : min (finrank 𝕜 U) (finrank 𝕜 V) ≤ i) :
    U.principalCosines V i = 0 := by
  rcases le_total (finrank 𝕜 U) (finrank 𝕜 V) with hUV | hVU
  · exact U.principalCosines_of_finrank_le V ((min_eq_left hUV).symm ▸ hi)
  · rw [U.principalCosines_comm V]
    exact V.principalCosines_of_finrank_le U ((min_eq_right hVU).symm ▸ hi)

/-- Beyond `min (dim U) (dim V)`, all ascending principal angles equal `π / 2`. -/
theorem ascendingPrincipalAngle_of_min_le (U V : Submodule 𝕜 E) {i : ℕ}
    (hi : min (finrank 𝕜 U) (finrank 𝕜 V) ≤ i) :
    U.ascendingPrincipalAngle V i = Real.pi / 2 := by
  rw [ascendingPrincipalAngle_def, U.principalCosines_of_min_le V hi, Real.arccos_zero]

/-- For every index below `dim (U ⊓ V)`, the `i`-th principal cosine equals `1`. -/
theorem principalCosines_eq_one_of_lt_finrank_inf (U V : Submodule 𝕜 E) {i : ℕ}
    (hi : i < finrank 𝕜 ↥(U ⊓ V)) :
    U.principalCosines V i = 1 := by
  have hiE : i < finrank 𝕜 E := hi.trans_le (Submodule.finrank_le (U ⊓ V))
  let A : E →ₗ[𝕜] E := U.cosThetaMap V
  obtain ⟨x, hxUV, hx1, hle⟩ :=
    A.isSymmetric_adjoint_comp_self.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
      rfl ⟨i, hiE⟩ (U ⊓ V) hi
  obtain ⟨hxU, hxV⟩ := Submodule.mem_inf.1 hxUV
  have hAx : A x = x := by
    rw [ContinuousLinearMap.coe_coe, cosThetaMap_apply,
      starProjection_eq_self_iff.2 hxU, starProjection_eq_self_iff.2 hxV]
  have hre : RCLike.re ⟪(LinearMap.adjoint A ∘ₗ A) x, x⟫_𝕜 = 1 := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, hAx, inner_self_eq_norm_sq, hx1,
      one_pow]
  rw [hre, ← A.sq_singularValues_of_lt rfl hiE, ← U.principalCosines_def V] at hle
  exact le_antisymm (U.principalCosines_le_one V i)
    (by nlinarith [U.principalCosines_nonneg V i])

/-- For every index below `dim (U ⊓ V)`, the `i`-th ascending principal angle vanishes. -/
theorem ascendingPrincipalAngle_eq_zero_of_lt_finrank_inf (U V : Submodule 𝕜 E) {i : ℕ}
    (hi : i < finrank 𝕜 ↥(U ⊓ V)) :
    U.ascendingPrincipalAngle V i = 0 := by
  rw [ascendingPrincipalAngle_def, U.principalCosines_eq_one_of_lt_finrank_inf V hi,
    Real.arccos_one]

/-- Every principal cosine of a subspace `U` with itself below `dim U` equals `1`. -/
theorem principalCosines_self_of_lt (U : Submodule 𝕜 E) {i : ℕ} (hi : i < finrank 𝕜 U) :
    U.principalCosines U i = 1 := by
  have hi' : i < finrank 𝕜 ↥(U ⊓ U) := by rwa [inf_idem]
  exact U.principalCosines_eq_one_of_lt_finrank_inf U hi'

/-- Every ascending principal angle of a subspace `U` with itself below `dim U` vanishes. -/
theorem ascendingPrincipalAngle_self_of_lt (U : Submodule 𝕜 E) {i : ℕ} (hi : i < finrank 𝕜 U) :
    U.ascendingPrincipalAngle U i = 0 := by
  have hi' : i < finrank 𝕜 ↥(U ⊓ U) := by rwa [inf_idem]
  exact U.ascendingPrincipalAngle_eq_zero_of_lt_finrank_inf U hi'

/-- **Björck–Golub overlap bridge**: if `u` and `v` are finite orthonormal families spanning `U`
and `V`, then `cos (U.ascendingPrincipalAngle V i)` equals the `i`-th singular value of their
overlap operator `TauCeti.overlapOperator 𝕜 u v`. -/
theorem cos_ascendingPrincipalAngle_eq_singularValues_overlapOperator
    {ι κ : Type*} [Fintype ι] [Fintype κ] {U V : Submodule 𝕜 E}
    {u : ι → E} {v : κ → E} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v)
    (hU : Submodule.span 𝕜 (Set.range u) = U) (hV : Submodule.span 𝕜 (Set.range v) = V) (i : ℕ) :
    Real.cos (U.ascendingPrincipalAngle V i) =
      (TauCeti.overlapOperator 𝕜 u v).singularValues i := by
  rw [cos_ascendingPrincipalAngle, hu.principalCosines_eq_cosPrincipalAngles hv hU hV,
    TauCeti.cosPrincipalAngles_def]

/-- **Pythagorean duality between principal sines and reversed principal cosines**: for every
`i < finrank 𝕜 U`,
`(U.principalSines V i) ^ 2 + (U.principalCosines V (finrank 𝕜 U - 1 - i)) ^ 2 = 1`. -/
theorem principalSines_sq_add_principalCosines_sub_sq (U V : Submodule 𝕜 E) {i : ℕ}
    (hi : i < finrank 𝕜 U) :
    U.principalSines V i ^ 2 + U.principalCosines V (finrank 𝕜 U - 1 - i) ^ 2 = 1 := by
  let C : U →ₗ[𝕜] E := (V.starProjection ∘L U.subtypeL : U →L[𝕜] E)
  let S : U →ₗ[𝕜] E := (Vᗮ.starProjection ∘L U.subtypeL : U →L[𝕜] E)
  have hC_sv : U.principalCosines V = C.singularValues := by
    simpa only [C, toLinearMap_subtypeL, range_subtype] using
      V.principalCosines_range_eq_singularValues (X := U.subtypeL) U.subtypeₗᵢ.isometry
  have hS_sv : U.principalSines V = S.singularValues := by
    simpa only [S, toLinearMap_subtypeL, range_subtype] using
      V.principalSines_range_eq_singularValues (X := U.subtypeL) U.subtypeₗᵢ.isometry
  have hgram : LinearMap.adjoint C ∘ₗ C + LinearMap.adjoint S ∘ₗ S = LinearMap.id := by
    refine LinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
    rw [LinearMap.add_apply, inner_add_left, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]
    change ⟪V.starProjection (x : E), V.starProjection (y : E)⟫_𝕜 +
        ⟪Vᗮ.starProjection (x : E), Vᗮ.starProjection (y : E)⟫_𝕜 = ⟪(x : E), (y : E)⟫_𝕜
    rw [V.inner_starProjection_left_eq_right, Vᗮ.inner_starProjection_left_eq_right,
      V.starProjection_eq_self_iff.2 (V.starProjection_apply_mem _),
      Vᗮ.starProjection_eq_self_iff.2 (Vᗮ.starProjection_apply_mem _), ← inner_add_right,
      V.starProjection_add_starProjection_orthogonal]
  let m := finrank 𝕜 U
  let e : OrthonormalBasis (Fin m) 𝕜 U := S.rightSingularBasis
  let e' : OrthonormalBasis (Fin m) 𝕜 U := e.reindex Fin.revPerm
  let μ : Fin m → ℝ := fun k ↦ 1 - S.singularValues (Fin.rev k) ^ 2
  have hμ : Antitone μ := fun _ _ hab ↦
    sub_le_sub_left (S.sq_singularValues_antitone (Fin.rev_le_rev.2 hab)) 1
  have he' : ∀ k : Fin m, (LinearMap.adjoint C ∘ₗ C) (e' k) = (μ k : 𝕜) • e' k := fun k ↦ by
    have hk : e' k = e (Fin.rev k) := by simp [e', OrthonormalBasis.reindex_apply]
    have hsum := LinearMap.congr_fun hgram (e (Fin.rev k))
    rw [LinearMap.add_apply, S.adjoint_comp_self_rightSingularBasis, LinearMap.id_apply] at hsum
    rw [hk, eq_sub_of_add_eq hsum]; dsimp [e, μ]
    rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
  have hC_eq := C.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e' hμ he' (Fin.rev ⟨i, hi⟩)
  have hrev : (Fin.rev (⟨i, hi⟩ : Fin m) : ℕ) = finrank 𝕜 U - 1 - i := by
    simp only [m, Fin.val_rev]; omega
  rw [hS_sv, hC_sv, ← hrev, hC_eq]; simp only [μ, Fin.rev_rev]; ring

/-- For `i < finrank 𝕜 U`, the `i`-th ascending principal angle equals `TauCeti`'s descending
principal angle `U.principalAngles V (finrank 𝕜 U - 1 - i)`. -/
theorem ascendingPrincipalAngle_eq_principalAngles_sub (U V : Submodule 𝕜 E) {i : ℕ}
    (hi : i < finrank 𝕜 U) :
    U.ascendingPrincipalAngle V i = U.principalAngles V (finrank 𝕜 U - 1 - i) := by
  let j := finrank 𝕜 U - 1 - i
  have hj : j < finrank 𝕜 U := by omega
  have hpyth := U.principalSines_sq_add_principalCosines_sub_sq V hj
  rw [show finrank 𝕜 U - 1 - j = i by omega] at hpyth
  have hcos : Real.cos (U.principalAngles V j) = U.principalCosines V i := by
    rw [U.principalAngles_apply V j, Real.cos_arcsin,
      show 1 - U.principalSines V j ^ 2 = U.principalCosines V i ^ 2 by linarith,
      Real.sqrt_sq (U.principalCosines_nonneg V i)]
  rw [ascendingPrincipalAngle_def, ← hcos]
  exact Real.arccos_cos (U.principalAngles_nonneg V j)
    ((U.principalAngles_le_pi_div_two V j).trans (by linarith [Real.pi_pos]))

/-- For nonzero subspaces of equal dimension `m = finrank 𝕜 U = finrank 𝕜 V`, the top ascending
principal angle at index `m - 1` coincides with `U.maxPrincipalAngle V`. -/
theorem ascendingPrincipalAngle_sub_one_eq_maxPrincipalAngle (U V : Submodule 𝕜 E)
    (hdim : finrank 𝕜 U = finrank 𝕜 V) (hpos : 0 < finrank 𝕜 U) :
    U.ascendingPrincipalAngle V (finrank 𝕜 U - 1) = U.maxPrincipalAngle V := by
  rw [U.ascendingPrincipalAngle_eq_principalAngles_sub V (by omega),
    show finrank 𝕜 U - 1 - (finrank 𝕜 U - 1) = 0 by omega,
    U.maxPrincipalAngle_eq_principalAngles_zero V hdim]

end AscendingPrincipalAngles

/-! ### Section 2: Jordan–Björck–Golub biorthogonal principal-vector bases -/

section OrthonormalBasisSpan

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Coercing an orthonormal basis of a submodule `Z ≤ E` into the ambient space `E` yields an
orthonormal family spanning `Z`. -/
theorem orthonormal_and_span_of_orthonormalBasis (Z : Submodule 𝕜 E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 Z) :
    Orthonormal 𝕜 (fun i ↦ (b i : E)) ∧
      Submodule.span 𝕜 (Set.range fun i ↦ (b i : E)) = Z := by
  refine ⟨Z.subtypeₗᵢ.orthonormal_comp_iff.2 b.orthonormal, ?_⟩
  have h1 : (Set.range fun i ↦ (b i : E)) = Z.subtype '' Set.range b :=
    Set.range_comp Z.subtype b
  rw [h1, ← Submodule.map_span, ← b.coe_toBasis, b.toBasis.span_eq, Submodule.map_top,
    Z.range_subtype]

end OrthonormalBasisSpan

section BiorthogonalPrincipalVectors

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Jordan–Björck–Golub biorthogonal principal vectors**: any pair of subspaces `X, Y ≤ E`
admits orthonormal bases `u : Fin (finrank 𝕜 X) → E` of `X` and `v : Fin (finrank 𝕜 Y) → E` of `Y`
whose cross-inner products diagonalize as `⟪u i, v j⟫_𝕜 = δ_{i, j} * X.principalCosines Y i`. -/
theorem exists_orthonormal_span_inner_eq_principalCosines (X Y : Submodule 𝕜 E) :
    ∃ (u : Fin (finrank 𝕜 X) → E) (v : Fin (finrank 𝕜 Y) → E),
      Orthonormal 𝕜 u ∧ Submodule.span 𝕜 (Set.range u) = X ∧
      Orthonormal 𝕜 v ∧ Submodule.span 𝕜 (Set.range v) = Y ∧
      ∀ (i : Fin (finrank 𝕜 X)) (j : Fin (finrank 𝕜 Y)),
        ⟪u i, v j⟫_𝕜 = if (i : ℕ) = (j : ℕ) then (X.principalCosines Y i : 𝕜) else 0 := by
  let M : X →ₗ[𝕜] Y := Y.orthogonalProjectionOnto.toLinearMap ∘ₗ X.subtype
  have hM_sv : M.singularValues = X.principalCosines Y := by
    have hM_comp : Y.subtypeₗᵢ.toLinearMap ∘ₗ M =
        ((Y.starProjection ∘L X.subtypeL : X →L[𝕜] E) : X →ₗ[𝕜] E) := by ext x; rfl
    rw [← LinearMap.singularValues_linearIsometry_comp Y.subtypeₗᵢ M, hM_comp]
    simpa only [toLinearMap_subtypeL, range_subtype] using
      (Y.principalCosines_range_eq_singularValues (X := X.subtypeL) X.subtypeₗᵢ.isometry).symm
  let u₀ := M.rightSingularBasis
  obtain ⟨v₀, hv₀⟩ := M.exists_orthonormalBasis_apply_eq_leftSingularVector
  obtain ⟨hu, hX⟩ := orthonormal_and_span_of_orthonormalBasis X u₀
  obtain ⟨hv, hY⟩ := orthonormal_and_span_of_orthonormalBasis Y v₀
  refine ⟨fun i ↦ u₀ i, fun j ↦ v₀ j, hu, hX, hv, hY, fun i j ↦ ?_⟩
  have hinner_M : ⟪(u₀ i : E), (v₀ j : E)⟫_𝕜 = ⟪M (u₀ i), v₀ j⟫_𝕜 := by
    change ⟪(u₀ i : E), (v₀ j : E)⟫_𝕜 = ⟪Y.starProjection (u₀ i : E), (v₀ j : E)⟫_𝕜
    rw [Y.inner_starProjection_left_eq_right, Y.starProjection_eq_self_iff.2 (v₀ j).property]
  rw [hinner_M, M.apply_rightSingularBasis i, inner_smul_left, RCLike.conj_ofReal, ← hM_sv]
  by_cases hσ : M.singularValues i = 0
  · simp [hσ]
  · split_ifs with hij
    · rw [← hv₀ i j hij hσ, inner_self_eq_norm_sq_to_K, v₀.norm_eq_one, RCLike.ofReal_one,
        one_pow, mul_one]
    · have hj_lt : (i : ℕ) < finrank 𝕜 Y :=
        lt_of_not_ge fun hge ↦ hσ (M.singularValues_of_finrank_le_right hge)
      have hj' : v₀ ⟨i, hj_lt⟩ = M.leftSingularVector i := hv₀ i ⟨i, hj_lt⟩ rfl hσ
      have hne : (⟨i, hj_lt⟩ : Fin (finrank 𝕜 Y)) ≠ j := fun h ↦ hij (congrArg Fin.val h)
      rw [← hj', v₀.inner_eq_zero hne, mul_zero]

/-- **Converse biorthogonal characterization of principal cosines**: if `u, v : Fin m → E` are
orthonormal bases of `X` and `Y` satisfying `⟪u i, v j⟫_𝕜 = δ_{i, j} * d i` for a nonincreasing
nonnegative sequence `d`, then `X.principalCosines Y k = d k` for all `k : Fin m`. -/
theorem principalCosines_eq_of_biorthogonal {m : ℕ} {X Y : Submodule 𝕜 E}
    {u v : Fin m → E} (hu : Orthonormal 𝕜 u) (hX : Submodule.span 𝕜 (Set.range u) = X)
    (hv : Orthonormal 𝕜 v) (hY : Submodule.span 𝕜 (Set.range v) = Y)
    {d : Fin m → ℝ} (hd_nonneg : ∀ i, 0 ≤ d i) (hd_anti : Antitone d)
    (hinner : ∀ i j : Fin m, ⟪u i, v j⟫_𝕜 = if i = j then (d i : 𝕜) else 0) (k : Fin m) :
    X.principalCosines Y k = d k := by
  let C : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] E :=
    Y.starProjection.toLinearMap ∘ₗ hu.synthesisMapIsometry.toLinearMap
  have hX_range : hu.synthesisMapIsometry.toContinuousLinearMap.range = X := by
    change LinearMap.range hu.synthesisMapIsometry.toLinearMap = X
    rw [hu.range_synthesisMapIsometry, hX]
  have hC_sv : X.principalCosines Y = C.singularValues := by
    rw [← hX_range, Y.principalCosines_range_eq_singularValues hu.synthesisMapIsometry.isometry]
    rfl
  let b := EuclideanSpace.basisFun (Fin m) 𝕜
  have hCb : ∀ i : Fin m, C (b i) = (d i : 𝕜) • v i := fun i ↦ by
    have hSu : hu.synthesisMapIsometry (b i) = u i := by
      rw [EuclideanSpace.basisFun_apply]
      convert (hu.synthesisMapIsometry_single i 1).trans (one_smul 𝕜 (u i))
    change Y.starProjection (hu.synthesisMapIsometry (b i)) = (d i : 𝕜) • v i
    rw [hSu, hv.starProjection_apply_eq_sum hY]
    have hvu : ∀ j : Fin m, ⟪v j, u i⟫_𝕜 = if i = j then (d i : 𝕜) else 0 := fun j ↦ by
      rw [← inner_conj_symm, hinner i j]; split_ifs <;> simp [RCLike.conj_ofReal]
    simp_rw [hvu, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq Finset.univ i (fun x ↦ (d i : 𝕜) • v x)]; simp
  have heig : ∀ i : Fin m, (LinearMap.adjoint C ∘ₗ C) (b i) = ((d i ^ 2 : ℝ) : 𝕜) • b i :=
    fun i ↦ ext_inner_right 𝕜 fun z ↦ by
      rw [← b.sum_repr z, inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, inner_smul_right, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
        hCb i, hCb j, inner_smul_left, inner_smul_right, inner_smul_left, RCLike.conj_ofReal]
      rcases eq_or_ne i j with rfl | hij
      · simp [hv.1 i, b.norm_eq_one i, inner_self_eq_norm_sq_to_K, sq]
      · simp [hv.2 hij, b.inner_eq_zero hij]
  have hd_sq_anti : Antitone (fun i : Fin m ↦ d i ^ 2) := fun _ _ hij ↦
    pow_le_pow_left₀ (hd_nonneg _) (hd_anti hij) 2
  rw [hC_sv]
  exact (sq_eq_sq₀ (C.singularValues_nonneg k) (hd_nonneg k)).1
    (C.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hd_sq_anti heig k)

/-- **Converse biorthogonal characterization of ascending principal angles**: under the hypotheses
of `principalCosines_eq_of_biorthogonal`, `X.ascendingPrincipalAngle Y k = Real.arccos (d k)`. -/
theorem ascendingPrincipalAngle_eq_arccos_of_biorthogonal {m : ℕ} {X Y : Submodule 𝕜 E}
    {u v : Fin m → E} (hu : Orthonormal 𝕜 u) (hX : Submodule.span 𝕜 (Set.range u) = X)
    (hv : Orthonormal 𝕜 v) (hY : Submodule.span 𝕜 (Set.range v) = Y)
    {d : Fin m → ℝ} (hd_nonneg : ∀ i, 0 ≤ d i) (hd_anti : Antitone d)
    (hinner : ∀ i j : Fin m, ⟪u i, v j⟫_𝕜 = if i = j then (d i : 𝕜) else 0) (k : Fin m) :
    X.ascendingPrincipalAngle Y k = Real.arccos (d k) := by
  rw [ascendingPrincipalAngle_def,
    principalCosines_eq_of_biorthogonal hu hX hv hY hd_nonneg hd_anti hinner k]

end BiorthogonalPrincipalVectors

/-! ### Section 3: Equidimensional direct-sum stabilization of principal angles -/

section EquidimLift

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The canonical equidimensional lift of a subspace `X ≤ E` into the orthogonal direct sum
`WithLp 2 (E × EuclideanSpace 𝕜 (Fin (finrank 𝕜 E)))`, appending the first
`finrank 𝕜 E - finrank 𝕜 X` standard basis vectors of the second summand so that `X.equidimLift`
has dimension `finrank 𝕜 E`. -/
def equidimLift (X : Submodule 𝕜 E) :
    Submodule 𝕜 (WithLp 2 (E × EuclideanSpace 𝕜 (Fin (finrank 𝕜 E)))) :=
  (X.map ((WithLp.linearEquiv 2 𝕜 (E × EuclideanSpace 𝕜 (Fin (finrank 𝕜 E)))).symm.toLinearMap ∘ₗ
      LinearMap.inl 𝕜 E (EuclideanSpace 𝕜 (Fin (finrank 𝕜 E))))) ⊔
    Submodule.span 𝕜
      (Set.range fun j : Fin (finrank 𝕜 E - finrank 𝕜 X) ↦
        ((WithLp.linearEquiv 2 𝕜 (E × EuclideanSpace 𝕜 (Fin (finrank 𝕜 E)))).symm.toLinearMap ∘ₗ
          LinearMap.inr 𝕜 E (EuclideanSpace 𝕜 (Fin (finrank 𝕜 E))))
          (EuclideanSpace.single ⟨j.val, by have := Submodule.finrank_le X; omega⟩ 1))

/-- Definitional expansion of `Submodule.equidimLift`. -/
theorem equidimLift_def (X : Submodule 𝕜 E) :
    X.equidimLift =
      (X.map
        ((WithLp.linearEquiv 2 𝕜 (E × EuclideanSpace 𝕜 (Fin (finrank 𝕜 E)))).symm.toLinearMap ∘ₗ
          LinearMap.inl 𝕜 E (EuclideanSpace 𝕜 (Fin (finrank 𝕜 E))))) ⊔
      Submodule.span 𝕜
        (Set.range fun j : Fin (finrank 𝕜 E - finrank 𝕜 X) ↦
          ((WithLp.linearEquiv 2 𝕜 (E × EuclideanSpace 𝕜 (Fin (finrank 𝕜 E)))).symm.toLinearMap ∘ₗ
            LinearMap.inr 𝕜 E (EuclideanSpace 𝕜 (Fin (finrank 𝕜 E))))
            (EuclideanSpace.single ⟨j.val, by have := Submodule.finrank_le X; omega⟩ 1)) := rfl

private lemma equidimLift_frame (X : Submodule 𝕜 E) {k : ℕ} (hk : finrank 𝕜 X = k)
    {u : Fin k → E} (hu : Orthonormal 𝕜 u) (hX : Submodule.span 𝕜 (Set.range u) = X) :
    let n := finrank 𝕜 E
    let inl : E →ₗ[𝕜] WithLp 2 (E × EuclideanSpace 𝕜 (Fin n)) :=
      (WithLp.linearEquiv 2 𝕜 (E × EuclideanSpace 𝕜 (Fin n))).symm.toLinearMap ∘ₗ
        LinearMap.inl 𝕜 E (EuclideanSpace 𝕜 (Fin n))
    let inr : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] WithLp 2 (E × EuclideanSpace 𝕜 (Fin n)) :=
      (WithLp.linearEquiv 2 𝕜 (E × EuclideanSpace 𝕜 (Fin n))).symm.toLinearMap ∘ₗ
        LinearMap.inr 𝕜 E (EuclideanSpace 𝕜 (Fin n))
    let frame := Sum.elim (fun j : Fin (n - k) ↦
        inr (EuclideanSpace.single ⟨j.val, by have := hk ▸ Submodule.finrank_le X; omega⟩ 1))
      (fun i : Fin k ↦ inl (u i))
    Orthonormal 𝕜 frame ∧ Submodule.span 𝕜 (Set.range frame) = X.equidimLift := by
  intro n inl inr frame
  have hk_le : k ≤ n := hk ▸ Submodule.finrank_le X
  have hinl : ∀ x y : E, ⟪inl x, inl y⟫_𝕜 = ⟪x, y⟫_𝕜 := fun _ _ ↦ by simp [inl]
  have hinr : ∀ x y : EuclideanSpace 𝕜 (Fin n), ⟪inr x, inr y⟫_𝕜 = ⟪x, y⟫_𝕜 :=
    fun _ _ ↦ by simp [inr]
  have hinlr : ∀ (x : E) (y : EuclideanSpace 𝕜 (Fin n)), ⟪inl x, inr y⟫_𝕜 = 0 :=
    fun _ _ ↦ by simp [inl, inr]
  refine ⟨orthonormal_iff_ite.2 fun a b ↦ ?_, ?_⟩
  · cases a with
    | inl j₁ =>
      cases b with
      | inl j₂ =>
        simp only [frame, Sum.elim_inl, hinr, Sum.inl.injEq, Fin.ext_iff]
        simpa [Fin.ext_iff, EuclideanSpace.basisFun_apply] using
          orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) 𝕜).orthonormal
            ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
      | inr i₂ =>
        simp only [frame, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        rw [← inner_conj_symm, hinlr, map_zero]
    | inr i₁ =>
      cases b with
      | inl j₂ => simp [frame, hinlr]
      | inr i₂ => simp [frame, hinl, orthonormal_iff_ite.1 hu i₁ i₂]
  · have hmap : Submodule.span 𝕜 (Set.range fun i : Fin k ↦ inl (u i)) = X.map inl := by
      rw [← hX, Submodule.map_span, ← Set.range_comp]; rfl
    dsimp only [frame]
    rw [Set.Sum.elim_range, Submodule.span_union, hmap, sup_comm]
    subst hk; rfl

/-- The equidimensional lift `X.equidimLift` always has dimension `finrank 𝕜 E`. -/
@[simp]
theorem finrank_equidimLift (X : Submodule 𝕜 E) :
    finrank 𝕜 X.equidimLift = finrank 𝕜 E := by
  obtain ⟨hu, hX⟩ := orthonormal_and_span_of_orthonormalBasis X (stdOrthonormalBasis 𝕜 X)
  obtain ⟨hf_ortho, hf_span⟩ := equidimLift_frame X rfl hu hX
  rw [← hf_span, finrank_span_eq_card hf_ortho.linearIndependent, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  have := Submodule.finrank_le X; omega

/-- **Principal-cosine spectrum of the equidimensional lift**: for `finrank 𝕜 X ≤ finrank 𝕜 Y` and
`r < finrank 𝕜 E`, `X.equidimLift.principalCosines Y.equidimLift r` consists of
`finrank 𝕜 E - finrank 𝕜 Y` ones, the `finrank 𝕜 X` cosines `X.principalCosines Y`, and
`finrank 𝕜 Y - finrank 𝕜 X` zeros. -/
theorem principalCosines_equidimLift_of_finrank_le {X Y : Submodule 𝕜 E}
    (hXY : finrank 𝕜 X ≤ finrank 𝕜 Y) {r : ℕ} (hr : r < finrank 𝕜 E) :
    X.equidimLift.principalCosines Y.equidimLift r =
      if r < finrank 𝕜 E - finrank 𝕜 Y then 1
      else if r < finrank 𝕜 E - finrank 𝕜 Y + finrank 𝕜 X then
        X.principalCosines Y (r - (finrank 𝕜 E - finrank 𝕜 Y))
      else 0 := by
  let n := finrank 𝕜 E
  let k := finrank 𝕜 X
  let ℓ := finrank 𝕜 Y
  have hXY' : k ≤ ℓ := hXY
  have hℓ_le : ℓ ≤ n := Submodule.finrank_le Y
  have hk_le : k ≤ n := hXY'.trans hℓ_le
  let inl : E →ₗ[𝕜] WithLp 2 (E × EuclideanSpace 𝕜 (Fin n)) :=
    (WithLp.linearEquiv 2 𝕜 (E × EuclideanSpace 𝕜 (Fin n))).symm.toLinearMap ∘ₗ
      LinearMap.inl 𝕜 E (EuclideanSpace 𝕜 (Fin n))
  let inr : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] WithLp 2 (E × EuclideanSpace 𝕜 (Fin n)) :=
    (WithLp.linearEquiv 2 𝕜 (E × EuclideanSpace 𝕜 (Fin n))).symm.toLinearMap ∘ₗ
      LinearMap.inr 𝕜 E (EuclideanSpace 𝕜 (Fin n))
  have hinl : ∀ x y : E, ⟪inl x, inl y⟫_𝕜 = ⟪x, y⟫_𝕜 := fun _ _ ↦ by simp [inl]
  have hinr : ∀ x y : EuclideanSpace 𝕜 (Fin n), ⟪inr x, inr y⟫_𝕜 = ⟪x, y⟫_𝕜 :=
    fun _ _ ↦ by simp [inr]
  have hinlr : ∀ (x : E) (y : EuclideanSpace 𝕜 (Fin n)), ⟪inl x, inr y⟫_𝕜 = 0 :=
    fun _ _ ↦ by simp [inl, inr]
  obtain ⟨u, v, hu, hX_span, hv, hY_span, huv⟩ :=
    exists_orthonormal_span_inner_eq_principalCosines X Y
  obtain ⟨hfX_ortho, hfX_span⟩ := equidimLift_frame X rfl hu hX_span
  obtain ⟨hfY_ortho, hfY_span⟩ := equidimLift_frame Y rfl hv hY_span
  obtain ⟨eX, heX⟩ : ∃ eX : Fin n ≃ Fin (n - k) ⊕ Fin k, ∀ s : Fin n, eX s =
      if hs1 : (s : ℕ) < n - ℓ then Sum.inl ⟨s.val, by omega⟩
      else if hs2 : (s : ℕ) < n - ℓ + k then Sum.inr ⟨s.val - (n - ℓ), by omega⟩
      else Sum.inl ⟨n - ℓ + ((s : ℕ) - (n - ℓ + k)),
        by have : (s : ℕ) < n := s.isLt; omega⟩ :=
    ⟨{ toFun := fun s ↦
        if hs1 : (s : ℕ) < n - ℓ then Sum.inl ⟨s.val, by omega⟩
        else if hs2 : (s : ℕ) < n - ℓ + k then Sum.inr ⟨s.val - (n - ℓ), by omega⟩
        else Sum.inl ⟨n - ℓ + ((s : ℕ) - (n - ℓ + k)), by have : (s : ℕ) < n := s.isLt; omega⟩
       invFun := Sum.elim
        (fun j ↦ if hj : (j : ℕ) < n - ℓ then ⟨j.val, by omega⟩
          else ⟨(j : ℕ) + k, by have : (j : ℕ) < n - k := j.isLt; omega⟩)
        (fun i ↦ ⟨n - ℓ + i.val, by have : (i : ℕ) < k := i.isLt; omega⟩)
       left_inv := fun s ↦ by
        have : (s : ℕ) < n := s.isLt
        by_cases hs1 : (s : ℕ) < n - ℓ
        · ext; simp [hs1]
        · by_cases hs2 : (s : ℕ) < n - ℓ + k
          · ext; simp [hs1, hs2]; omega
          · have hge : ¬ n - ℓ + ((s : ℕ) - (n - ℓ + k)) < n - ℓ := by omega
            ext; simp [hs1, hs2, hge]; omega
       right_inv := fun s ↦ by
        rcases s with j | i
        · have : (j : ℕ) < n - k := j.isLt
          by_cases hj : (j : ℕ) < n - ℓ
          · simp [hj]
          · have h1 : ¬ (j : ℕ) + k < n - ℓ := by omega
            have h2 : ¬ (j : ℕ) + k < n - ℓ + k := by omega
            simp only [hj, h1, h2, ↓reduceDIte, Sum.elim_inl, Sum.inl.injEq, Fin.ext_iff]; omega
        · have : (i : ℕ) < k := i.isLt
          have h1 : ¬ n - ℓ + (i : ℕ) < n - ℓ := by omega
          have h2 : n - ℓ + (i : ℕ) < n - ℓ + k := by omega
          simp [h1, h2] }, fun _ ↦ rfl⟩
  obtain ⟨eY, heY⟩ : ∃ eY : Fin n ≃ Fin (n - ℓ) ⊕ Fin ℓ, ∀ s : Fin n, eY s =
      if hs1 : (s : ℕ) < n - ℓ then Sum.inl ⟨s.val, hs1⟩
      else Sum.inr ⟨s.val - (n - ℓ), by have : (s : ℕ) < n := s.isLt; omega⟩ :=
    ⟨{ toFun := fun s ↦
        if hs1 : (s : ℕ) < n - ℓ then Sum.inl ⟨s.val, hs1⟩
        else Sum.inr ⟨s.val - (n - ℓ), by have : (s : ℕ) < n := s.isLt; omega⟩
       invFun := Sum.elim (fun j ↦ ⟨j.val, by have : (j : ℕ) < n - ℓ := j.isLt; omega⟩)
        (fun j ↦ ⟨n - ℓ + j.val, by have : (j : ℕ) < ℓ := j.isLt; omega⟩)
       left_inv := fun s ↦ by
        have : (s : ℕ) < n := s.isLt
        by_cases hs1 : (s : ℕ) < n - ℓ
        · ext; simp [hs1]
        · ext; simp [hs1]; omega
       right_inv := fun s ↦ by
        rcases s with j | j
        · have hj : (j : ℕ) < n - ℓ := j.isLt
          simp [hj]
        · have : (j : ℕ) < ℓ := j.isLt
          have h1 : ¬ n - ℓ + (j : ℕ) < n - ℓ := by omega
          simp [h1] }, fun _ ↦ rfl⟩
  let BX := (Sum.elim (fun j : Fin (n - k) ↦ inr (EuclideanSpace.single ⟨j.val, by omega⟩ 1))
    (fun i : Fin k ↦ inl (u i))) ∘ eX
  let BY := (Sum.elim (fun j : Fin (n - ℓ) ↦ inr (EuclideanSpace.single ⟨j.val, by omega⟩ 1))
    (fun j : Fin ℓ ↦ inl (v j))) ∘ eY
  have hBX_ortho : Orthonormal 𝕜 BX := hfX_ortho.comp _ eX.injective
  have hBY_ortho : Orthonormal 𝕜 BY := hfY_ortho.comp _ eY.injective
  have hBX_span : Submodule.span 𝕜 (Set.range BX) = X.equidimLift := by
    rw [Set.range_comp, eX.range_eq_univ, Set.image_univ, hfX_span]
  have hBY_span : Submodule.span 𝕜 (Set.range BY) = Y.equidimLift := by
    rw [Set.range_comp, eY.range_eq_univ, Set.image_univ, hfY_span]
  let d : Fin n → ℝ := fun s ↦
    if (s : ℕ) < n - ℓ then 1
    else if (s : ℕ) < n - ℓ + k then X.principalCosines Y ((s : ℕ) - (n - ℓ))
    else 0
  have hd_nonneg : ∀ s : Fin n, 0 ≤ d s := fun s ↦ by
    dsimp [d]; split_ifs
    · exact zero_le_one
    · exact X.principalCosines_nonneg Y _
    · exact le_rfl
  have hd_anti : Antitone d := fun a b hab ↦ by
    have hab' : (a : ℕ) ≤ (b : ℕ) := hab
    dsimp [d]; split_ifs
    · exact le_rfl
    · omega
    · omega
    · exact X.principalCosines_le_one Y _
    · exact X.principalCosines_antitone Y (Nat.sub_le_sub_right hab' _)
    · omega
    · exact zero_le_one
    · exact X.principalCosines_nonneg Y _
    · exact le_rfl
  have hinrl : ∀ (y : EuclideanSpace 𝕜 (Fin n)) (x : E), ⟪inr y, inl x⟫_𝕜 = 0 := fun y x ↦ by
    rw [← inner_conj_symm, hinlr, map_zero]
  have hB_inner : ∀ a b : Fin n, ⟪BX a, BY b⟫_𝕜 = if a = b then (d a : 𝕜) else 0 := by
    intro a b; dsimp only [BX, BY, d, Function.comp_apply]; rw [heX, heY]
    by_cases ha1 : (a : ℕ) < n - ℓ
    · by_cases hb1 : (b : ℕ) < n - ℓ
      · simp only [ha1, hb1, ↓reduceDIte, ↓reduceIte, Sum.elim_inl, hinr, RCLike.ofReal_one]
        simpa [Fin.ext_iff, EuclideanSpace.basisFun_apply] using
          orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) 𝕜).orthonormal
            ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
      · have hab : a ≠ b := fun h ↦ hb1 (h ▸ ha1)
        simp [ha1, hb1, hab, hinrl]
    · by_cases ha2 : (a : ℕ) < n - ℓ + k
      · by_cases hb1 : (b : ℕ) < n - ℓ
        · have hab : a ≠ b := fun h ↦ ha1 (h ▸ hb1)
          simp [ha1, ha2, hb1, hab, hinlr]
        · simp only [ha1, ha2, hb1, ↓reduceDIte, ↓reduceIte, Sum.elim_inr, hinl, huv]
          rcases eq_or_ne a b with rfl | hab
          · simp
          · have hne : (a : ℕ) - (n - ℓ) ≠ (b : ℕ) - (n - ℓ) := by
              have := Fin.val_ne_of_ne hab; omega
            simp [hab, hne]
      · by_cases hb1 : (b : ℕ) < n - ℓ
        · have hab : a ≠ b := fun h ↦ ha1 (h ▸ hb1)
          simp only [ha1, ha2, hb1, hab, ↓reduceDIte, ↓reduceIte, Sum.elim_inl, hinr]
          have hidx_ne : (⟨n - ℓ + ((a : ℕ) - (n - ℓ + k)),
              by have : (a : ℕ) < n := a.isLt; omega⟩ : Fin n) ≠ ⟨b.val, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simpa [EuclideanSpace.basisFun_apply] using
            (EuclideanSpace.basisFun (Fin n) 𝕜).inner_eq_zero hidx_ne
        · simp [ha1, ha2, hb1, hinrl]
  simpa [d, n, k, ℓ] using
    principalCosines_eq_of_biorthogonal hBX_ortho hBX_span hBY_ortho hBY_span
      hd_nonneg hd_anti hB_inner ⟨r, hr⟩

/-- **Ascending principal-angle spectrum of the equidimensional lift**: for
`finrank 𝕜 X ≤ finrank 𝕜 Y` and `r < finrank 𝕜 E`,
`X.equidimLift.ascendingPrincipalAngle Y.equidimLift r` consists of `finrank 𝕜 E - finrank 𝕜 Y`
zeros, the `finrank 𝕜 X` angles `X.ascendingPrincipalAngle Y`, and `finrank 𝕜 Y - finrank 𝕜 X`
right angles `π / 2`. -/
theorem ascendingPrincipalAngle_equidimLift_of_finrank_le {X Y : Submodule 𝕜 E}
    (hXY : finrank 𝕜 X ≤ finrank 𝕜 Y) {r : ℕ} (hr : r < finrank 𝕜 E) :
    X.equidimLift.ascendingPrincipalAngle Y.equidimLift r =
      if r < finrank 𝕜 E - finrank 𝕜 Y then 0
      else if r < finrank 𝕜 E - finrank 𝕜 Y + finrank 𝕜 X then
        X.ascendingPrincipalAngle Y (r - (finrank 𝕜 E - finrank 𝕜 Y))
      else Real.pi / 2 := by
  rw [ascendingPrincipalAngle_def, principalCosines_equidimLift_of_finrank_le hXY hr]
  split_ifs
  · exact Real.arccos_one
  · rfl
  · exact Real.arccos_zero

end EquidimLift

/-! ### Section 4: Thompson's one-dimensional line-interlacing inequality -/

section LineInterlacing

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Two-sided line principal-angle interlacing**: for `L ≤ W₂` with `finrank 𝕜 L = 1`, the angle
of `L` with `W₁` lies between `θ₀(W₁, W₂)` and `θ_{dim W₂ - 1}(W₁, W₂)`. -/
theorem ascendingPrincipalAngle_line_interlacing (W₁ : Submodule 𝕜 E)
    {W₂ L : Submodule 𝕜 E} (hL : L ≤ W₂) (hdimL : finrank 𝕜 L = 1) :
    W₁.ascendingPrincipalAngle W₂ 0 ≤ L.ascendingPrincipalAngle W₁ 0 ∧
      L.ascendingPrincipalAngle W₁ 0 ≤
        W₁.ascendingPrincipalAngle W₂ (finrank 𝕜 W₂ - 1) := by
  let xL : L := stdOrthonormalBasis 𝕜 L ⟨0, by omega⟩
  have hxL_norm : ‖(xL : E)‖ = 1 := (stdOrthonormalBasis 𝕜 L).norm_eq_one _
  have hcos_L : L.principalCosines W₁ 0 = ‖W₁.starProjection (xL : E)‖ := by
    let AL : L →ₗ[𝕜] E := (W₁.starProjection ∘L L.subtypeL : L →L[𝕜] E)
    have hAL_sv : L.principalCosines W₁ = AL.singularValues := by
      simpa only [AL, toLinearMap_subtypeL, range_subtype] using
        W₁.principalCosines_range_eq_singularValues (X := L.subtypeL) L.subtypeₗᵢ.isometry
    have hxL_norm' : ‖xL‖ = 1 := hxL_norm
    rw [hAL_sv, AL.singularValues_eq_single_of_finrank_eq_one hdimL hxL_norm',
      Finsupp.single_eq_same]; rfl
  let A : W₂ →ₗ[𝕜] E := (W₁.starProjection ∘L W₂.subtypeL : W₂ →L[𝕜] E)
  have hA_sv : W₁.principalCosines W₂ = A.singularValues := by
    rw [W₁.principalCosines_comm W₂]
    simpa only [A, toLinearMap_subtypeL, range_subtype] using
      W₁.principalCosines_range_eq_singularValues (X := W₂.subtypeL) W₂.subtypeₗᵢ.isometry
  let xW₂ : W₂ := ⟨xL, hL xL.property⟩
  have hxW₂_norm : ‖xW₂‖ = 1 := hxL_norm
  have hAx : ‖A xW₂‖ = ‖W₁.starProjection (xL : E)‖ := rfl
  have h_up : L.principalCosines W₁ 0 ≤ W₁.principalCosines W₂ 0 := by
    have h := A.norm_apply_le_singularValues_mul_norm (n := 0) (x := xW₂)
      (by simp [OrthonormalBasis.mem_spanIndices_iff])
    rwa [hAx, hxW₂_norm, mul_one, ← hA_sv, ← hcos_L] at h
  have h_low : W₁.principalCosines W₂ (finrank 𝕜 W₂ - 1) ≤ L.principalCosines W₁ 0 := by
    have h := A.singularValues_mul_norm_le_norm_apply (n := finrank 𝕜 W₂ - 1) (x := xW₂)
      ((OrthonormalBasis.mem_spanIndices_iff _).2 fun i hi ↦
        False.elim (hi (Set.mem_ofPred.2 (by have := i.isLt; omega))))
    rwa [hAx, hxW₂_norm, mul_one, ← hA_sv, ← hcos_L] at h
  exact ⟨Real.arccos_le_arccos h_up, Real.arccos_le_arccos h_low⟩

/-- **Line principal-angle lower interlacing**: for any one-dimensional subspace `L ≤ W₂` and any
subspace `W₁`, `W₁.ascendingPrincipalAngle W₂ 0 ≤ L.ascendingPrincipalAngle W₁ 0`. -/
theorem ascendingPrincipalAngle_zero_le_of_finrank_eq_one (W₁ : Submodule 𝕜 E)
    {W₂ L : Submodule 𝕜 E} (hL : L ≤ W₂) (hdimL : finrank 𝕜 L = 1) :
    W₁.ascendingPrincipalAngle W₂ 0 ≤ L.ascendingPrincipalAngle W₁ 0 :=
  (ascendingPrincipalAngle_line_interlacing W₁ hL hdimL).1

/-- **Line principal-angle upper interlacing**: for any one-dimensional subspace `L ≤ W₂` and any
subspace `W₁`,
`L.ascendingPrincipalAngle W₁ 0 ≤ W₁.ascendingPrincipalAngle W₂ (finrank 𝕜 W₂ - 1)`. -/
theorem ascendingPrincipalAngle_le_of_finrank_eq_one (W₁ : Submodule 𝕜 E)
    {W₂ L : Submodule 𝕜 E} (hL : L ≤ W₂) (hdimL : finrank 𝕜 L = 1) :
    L.ascendingPrincipalAngle W₁ 0 ≤
      W₁.ascendingPrincipalAngle W₂ (finrank 𝕜 W₂ - 1) :=
  (ascendingPrincipalAngle_line_interlacing W₁ hL hdimL).2

private lemma principalCosines_span_singleton_zero_of_norm_eq_one (W : Submodule 𝕜 E) {v : E}
    (hv : ‖v‖ = 1) :
    (𝕜 ∙ v).principalCosines W 0 = ‖W.starProjection v‖ := by
  let L : Submodule 𝕜 E := 𝕜 ∙ v
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; exact zero_ne_one hv
  have hdimL : finrank 𝕜 L = 1 := finrank_span_singleton hv_ne
  let AL : L →ₗ[𝕜] E := (W.starProjection ∘L L.subtypeL : L →L[𝕜] E)
  have hAL_sv : L.principalCosines W = AL.singularValues := by
    simpa only [AL, toLinearMap_subtypeL, range_subtype] using
      W.principalCosines_range_eq_singularValues (X := L.subtypeL) L.subtypeₗᵢ.isometry
  let vL : L := ⟨v, Submodule.mem_span_singleton_self v⟩
  have hvL_norm : ‖vL‖ = 1 := hv
  rw [hAL_sv, AL.singularValues_eq_single_of_finrank_eq_one hdimL hvL_norm,
    Finsupp.single_eq_same]; rfl

end LineInterlacing

/-! ### Section 5: Concrete three-dimensional witness for strict line interlacing -/

section Witnesses

variable (𝕜 : Type*) [RCLike 𝕜]

/-- **Three-dimensional strict line-interlacing witness**: in `EuclideanSpace 𝕜 (Fin 3)`, the
orthogonal planes `P₁ = span {e₀, e₂}` and `P₂ = span {e₀, e₁}` and the diagonal line
`L = span {e₀ + e₁} ≤ P₂` satisfy `θ₀(P₁, P₂) = 0`, `θ₀(L, P₁) = π / 4`, and
`θ₁(P₁, P₂) = π / 2`, witnessing strict two-sided Thompson line interlacing `0 < π / 4 < π / 2`. -/
theorem ascendingPrincipalAngle_finThree_line_interlacing_witness :
    let e₀ : EuclideanSpace 𝕜 (Fin 3) := EuclideanSpace.single 0 (1 : 𝕜)
    let e₁ : EuclideanSpace 𝕜 (Fin 3) := EuclideanSpace.single 1 (1 : 𝕜)
    let e₂ : EuclideanSpace 𝕜 (Fin 3) := EuclideanSpace.single 2 (1 : 𝕜)
    let P₁ := Submodule.span 𝕜 {e₀, e₂}
    let P₂ := Submodule.span 𝕜 {e₀, e₁}
    let L := Submodule.span 𝕜 {e₀ + e₁}
    L ≤ P₂ ∧ finrank 𝕜 L = 1 ∧
      P₁.ascendingPrincipalAngle P₂ 0 = 0 ∧
      L.ascendingPrincipalAngle P₁ 0 = Real.pi / 4 ∧
      P₁.ascendingPrincipalAngle P₂ 1 = Real.pi / 2 := by
  intro e₀ e₁ e₂ P₁ P₂ L
  have hLP₂ : L ≤ P₂ := Submodule.span_le.2 (Set.singleton_subset_iff.2
    (P₂.add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))
  let u₁ : Fin 2 → EuclideanSpace 𝕜 (Fin 3) := ![e₀, e₂]
  let u₂ : Fin 2 → EuclideanSpace 𝕜 (Fin 3) := ![e₀, e₁]
  have hu₁_ortho : Orthonormal 𝕜 u₁ := orthonormal_iff_ite.2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [u₁, e₀, e₂, EuclideanSpace.inner_single_left]
  have hu₂_ortho : Orthonormal 𝕜 u₂ := orthonormal_iff_ite.2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [u₂, e₀, e₁, EuclideanSpace.inner_single_left]
  have hu₁_span : Submodule.span 𝕜 (Set.range u₁) = P₁ := by
    dsimp [u₁, P₁]; congr 1; ext x; simp [or_comm]
  have hu₂_span : Submodule.span 𝕜 (Set.range u₂) = P₂ := by
    dsimp [u₂, P₂]; congr 1; ext x; simp [or_comm]
  let d : Fin 2 → ℝ := ![1, 0]
  have hd_nonneg : ∀ i : Fin 2, 0 ≤ d i := fun i ↦ by fin_cases i <;> simp [d]
  have hd_anti : Antitone d := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
  have hinner : ∀ i j : Fin 2, ⟪u₁ i, u₂ j⟫_𝕜 = if i = j then (d i : 𝕜) else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [u₁, u₂, d, e₀, e₁, e₂, EuclideanSpace.inner_single_left]
  have hang0 : P₁.ascendingPrincipalAngle P₂ 0 = 0 := by
    simpa [d, Real.arccos_one] using
      ascendingPrincipalAngle_eq_arccos_of_biorthogonal hu₁_ortho hu₁_span hu₂_ortho hu₂_span
        hd_nonneg hd_anti hinner 0
  have hang1 : P₁.ascendingPrincipalAngle P₂ 1 = Real.pi / 2 := by
    simpa [d, Real.arccos_zero] using
      ascendingPrincipalAngle_eq_arccos_of_biorthogonal hu₁_ortho hu₁_span hu₂_ortho hu₂_span
        hd_nonneg hd_anti hinner 1
  let c : ℝ := (√2)⁻¹
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_sq : c ^ 2 = 1 / 2 := by dsimp [c]; rw [inv_pow, Real.sq_sqrt (by positivity)]; ring
  let v : EuclideanSpace 𝕜 (Fin 3) := (c : 𝕜) • (e₀ + e₁)
  have hv_norm : ‖v‖ = 1 := by
    have h01 : ⟪e₀ + e₁, e₀ + e₁⟫_𝕜 = (2 : 𝕜) := by
      rw [inner_add_left, inner_add_right, inner_add_right]
      simp [e₀, e₁, EuclideanSpace.inner_single_left]; norm_num
    have hv2 : ‖v‖ ^ 2 = 1 := by
      have hvv : ⟪v, v⟫_𝕜 = (1 : 𝕜) := by
        dsimp [v]; rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, h01]
        have : (c : ℝ) * ((c : ℝ) * 2) = 1 := by nlinarith [hc_sq]
        exact_mod_cast this
      exact_mod_cast (inner_self_eq_norm_sq_to_K v).symm.trans hvv
    nlinarith [norm_nonneg v]
  have hv_span : (𝕜 ∙ v) = L := by
    have hc_ne : (c : 𝕜) ≠ 0 := by exact_mod_cast hc_pos.ne'
    refine le_antisymm ((Submodule.span_singleton_le_iff_mem v L).2
        (L.smul_mem _ (Submodule.subset_span rfl)))
      ((Submodule.span_singleton_le_iff_mem (e₀ + e₁) (𝕜 ∙ v)).2 ?_)
    have hinv : (c : 𝕜)⁻¹ • v = e₀ + e₁ := by
      dsimp [v]; rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    exact hinv ▸ (𝕜 ∙ v).smul_mem (c : 𝕜)⁻¹ (Submodule.mem_span_singleton_self v)
  have h01_ne : e₀ + e₁ ≠ 0 := fun h0 ↦ by
    have hv0 : v = 0 := by dsimp [v]; rw [h0, smul_zero]
    rw [hv0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
  have hdimL : finrank 𝕜 L = 1 := finrank_span_singleton h01_ne
  have hproj_sq : ‖P₁.starProjection v‖ ^ 2 = c ^ 2 := by
    rw [hu₁_ortho.norm_starProjection_sq_eq_sum hu₁_span v, Fin.sum_univ_two]
    have h0 : ⟪u₁ 0, v⟫_𝕜 = (c : 𝕜) := by
      simp [u₁, v, e₀, e₁, inner_add_right, EuclideanSpace.inner_single_left,
        RCLike.real_smul_eq_coe_mul]
    have h1 : ⟪u₁ 1, v⟫_𝕜 = 0 := by
      simp [u₁, v, e₀, e₁, e₂, inner_add_right, EuclideanSpace.inner_single_left]
    rw [h0, h1, norm_zero, RCLike.norm_ofReal, abs_of_pos hc_pos]; ring
  have hproj : ‖P₁.starProjection v‖ = c :=
    (sq_eq_sq₀ (norm_nonneg _) hc_pos.le).1 hproj_sq
  have hcosL : L.principalCosines P₁ 0 = c := by
    rw [← hv_span, P₁.principalCosines_span_singleton_zero_of_norm_eq_one hv_norm, hproj]
  have hc_cos : c = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; dsimp [c]
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    field_simp [h2]; exact (Real.sq_sqrt (by positivity)).symm
  have hangL : L.ascendingPrincipalAngle P₁ 0 = Real.pi / 4 := by
    rw [ascendingPrincipalAngle_def, hcosL, hc_cos,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  exact ⟨hLP₂, hdimL, hang0, hangL, hang1⟩

end Witnesses

end Submodule
