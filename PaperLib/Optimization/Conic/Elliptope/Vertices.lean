/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Elliptope.BlockIrreducible
public import PaperLib.Optimization.Conic.Elliptope.NormalCone

import PaperLib.Optimization.Conic.SemidefiniteCone

/-!
# Vertices, Sign-Pattern Optimality, and Regular Extreme Points of the Elliptope

This module proves the Laurent–Poljak vertex characterization, strict off-diagonal sign-pattern and
unit-ball support optimality, the intrinsic normal-cone dimension formula, and the corank-one
characterization of regular (smooth) extreme points on the symmetric matrix elliptope
`Matrix.SymmFrobenius.elliptope d`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Kernel symmetric subspace and hollow-projection isomorphism**:
   the symmetric matrix space `SymmFrobenius (Fin n)` has dimension `n * (n + 1) / 2`, and for
   `X ∈ elliptope d` with `k = Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin)`, the subspace
   `{S | X.toMatrix * S.toMatrix = 0}` is linearly isomorphic to `SymmFrobenius (Fin k)`, spanned
   by its positive semidefinite cone, and mapped injectively into `hollowSubmodule d` by
   `S ↦ diag(S) - S`.
2. **Laurent–Poljak vertex theorem and sign-pattern optimality**:
   `Optimization.IsConvexVertex (elliptope d) X` is equivalent to `X ∈ elliptope d` having all
   entries in `{-1, 1}`, to `X = outerSelf (WithLp.toLp 2 s)` for a `{-1, 1}`-valued vector `s`,
   and (for `0 < d`) to `X ∈ elliptope d` of rank `1`. Every geometric vertex has squared Frobenius
   norm `(d : ℝ) ^ 2`, is block-irreducible, and is the unique support maximizer in
   `Optimization.linOptSet (elliptope d) M` whenever `M` strictly agrees in off-diagonal sign with
   `X` or lies in `Metric.ball X 1 ⊆ VariationalAnalysis.convexNormalCone (elliptope d) X`.
3. **Intrinsic normal-cone dimension and corank-one regular extreme points**:
   for `X ∈ elliptope d`, `VariationalAnalysis.convexNormalCone (elliptope d) X ∩ hollowSubmodule d`
   is the image under `M ↦ diag(M) - M` of PSD matrices orthogonal to `X`, whose linear span has
   dimension `k * (k + 1) / 2`; hence `Optimization.IsRegularExtremePt (elliptope d) X` holds if
   and only if `X ∈ (elliptope d).extremePoints ℝ` and `k = 1`.
4. **Concrete `Fin 3` benchmark witnesses**:
   `Matrix.SymmFrobenius.signedRankOneFinThree` is a geometric vertex (rank `1`, corank `2`) that
   is not a regular extreme point, whereas the `Fin 3` equicorrelation matrix
   `Matrix.SymmFrobenius.equicorrFinThree` (off-diagonal `-1 / 2`) is a corank-one regular extreme
   point that is not a geometric vertex.

## Main definitions

* `Matrix.SymmFrobenius.signedRankOneFinThree`: the rank-one `3 × 3` correlation matrix generated
  by `(1, -1, -1)`.
* `Matrix.SymmFrobenius.equicorrFinThree`: the `3 × 3` symmetric equicorrelation matrix with `1` on
  the diagonal and `-1 / 2` off the diagonal.

## Main results

* `Matrix.SymmFrobenius.linOptSet_elliptope_eq_singleton_of_sign_outerSelf`,
  `Matrix.SymmFrobenius.linOptSet_elliptope_eq_singleton_of_offDiag_mul_pos`,
  `Matrix.SymmFrobenius.linOptSet_elliptope_eq_singleton_of_mem_ball`,
  `Matrix.SymmFrobenius.ball_subset_convexNormalCone_of_isConvexVertex_elliptope`:
  strict off-diagonal sign-pattern and unit-ball support optimality.
* `Matrix.SymmFrobenius.isConvexVertex_elliptope_iff_forall_entry_eq_one_or_neg_one`,
  `Matrix.SymmFrobenius.isConvexVertex_elliptope_iff_exists_sign_outerSelf`,
  `Matrix.SymmFrobenius.isConvexVertex_elliptope_iff_mem_and_rank_eq_one`:
  Laurent–Poljak geometric vertex equivalences.
* `Matrix.SymmFrobenius.inner_self_of_isConvexVertex_elliptope`,
  `Matrix.SymmFrobenius.norm_sq_of_isConvexVertex_elliptope`,
  `Matrix.SymmFrobenius.norm_of_isConvexVertex_elliptope`,
  `Matrix.SymmFrobenius.isBlockIrreducible_of_isConvexVertex_elliptope`:
  Frobenius norm and block-irreducibility consequences for geometric vertices.
* `Matrix.SymmFrobenius.convexNormalCone_elliptope_inter_hollowSubmodule`,
  `Matrix.SymmFrobenius.finrank_span_convexNormalCone_elliptope_inter_hollowSubmodule`,
  `Matrix.SymmFrobenius.isRegularExtremePt_elliptope_iff`,
  `Matrix.SymmFrobenius.not_isRegularExtremePt_of_isConvexVertex_elliptope`:
  intrinsic normal-cone dimension formula, corank-one regular extreme-point characterization, and
  non-regularity of geometric vertices for `3 ≤ d`.
* `Matrix.SymmFrobenius.isConvexVertex_elliptope_signedRankOneFinThree`,
  `Matrix.SymmFrobenius.not_isRegularExtremePt_elliptope_signedRankOneFinThree`,
  `Matrix.SymmFrobenius.equicorrFinThree_mem_elliptope`,
  `Matrix.SymmFrobenius.equicorrFinThree_mem_extremePoints`,
  `Matrix.SymmFrobenius.ker_equicorrFinThree_eq_span`,
  `Matrix.SymmFrobenius.finrank_ker_equicorrFinThree`,
  `Matrix.SymmFrobenius.isRegularExtremePt_elliptope_equicorrFinThree`,
  `Matrix.SymmFrobenius.not_isConvexVertex_elliptope_equicorrFinThree`:
  separation properties for the concrete `Fin 3` witnesses.

## References

* M. Laurent and S. Poljak, *On a positive semidefinite relaxation of the cut polytope*, Linear
  Algebra and its Applications 223/224 (1995), 439–461, `doi:10.1016/0024-3795(95)00271-r`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
* G. Blekherman, P. A. Parrilo, and R. R. Thomas (eds.), *Semidefinite Optimization and Convex
  Algebraic Geometry*, SIAM, 2012, `doi:10.1137/1.9781611972290`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`.
* Pedro Felzenszwalb, Caroline Klivans, Alice Paul, *Iterated Linear Optimization*,
  arXiv:2012.02213 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace Matrix.SymmFrobenius

/-! ### 1. Private linear-algebraic helpers for `SymmFrobenius` and kernel subspaces -/

section Helpers

private def upperTriEquiv (n : ℕ) :
    SymmFrobenius (Fin n) ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) where
  toFun X p := X.toMatrix p.val.1 p.val.2
  invFun v := ofIsSymm
    (Matrix.of fun i j ↦ if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩)
    (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      by_cases h₁ : j ≤ i <;> by_cases h₂ : i ≤ j <;> simp only [h₁, h₂, ↓reduceDIte]
      · have hij : i = j := le_antisymm h₂ h₁
        subst hij; rfl
      · exact absurd (le_of_not_ge h₁) h₂)
  map_add' X Y := by
    ext p
    simp [map_add]
  map_smul' c X := by
    ext p
    simp [map_smul]
  left_inv X := toMatrix_injective <| by
    ext i j
    simp only [toMatrix_ofIsSymm, Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact X.toMatrix_apply_comm j i
  right_inv v := by
    ext ⟨⟨i, j⟩, h⟩
    change (if h' : i ≤ j then v ⟨(i, j), h'⟩ else v ⟨(j, i), le_of_not_ge h'⟩) = v ⟨(i, j), h⟩
    exact dite_eq_left h

private theorem card_upperTriPairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) / 2 := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let T : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hT : T = S.image Prod.swap := by
    ext ⟨i, j⟩
    simp [S, T]
  have hcardT : T.card = S.card := by
    rw [hT, Finset.card_image_of_injective _ Prod.swap_injective]
  have hunion : S ∪ T = Finset.univ := by
    ext ⟨i, j⟩
    simp [S, T, le_total]
  have hinter : S ∩ T = Finset.univ.image fun i : Fin n ↦ (i, i) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, S, T,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨i, rfl, le_antisymm h₁ h₂⟩,
      fun ⟨k, hk₁, hk₂⟩ ↦ by subst hk₁ hk₂; simp⟩
  have hcard_inter : (S ∩ T).card = n := by
    rw [hinter, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_fin]
  have hsum := Finset.card_union_add_card_inter S T
  rw [hunion, hcardT, hcard_inter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
  have hmul : n * n + n = n * (n + 1) := by ring
  rw [Fintype.card_subtype]
  change S.card = n * (n + 1) / 2
  omega

private theorem finrank_symmFrobenius (n : ℕ) :
    Module.finrank ℝ (SymmFrobenius (Fin n)) = n * (n + 1) / 2 := by
  rw [(upperTriEquiv n).finrank_eq, Module.finrank_pi, card_upperTriPairs]

private theorem rank_pos_of_mem_elliptope_symm {d : ℕ} (hd : 0 < d) {X : SymmFrobenius (Fin d)}
    (hX : X ∈ elliptope d) : 1 ≤ X.toMatrix.rank := by
  by_contra hlt
  have hrk0 : X.toMatrix.rank = 0 := by omega
  obtain ⟨A, _, hdec⟩ := Matrix.exists_isRankDecomposition_of_mem_elliptope hX hrk0
  have h00 := congrFun₂ hdec.eq_mul_transpose ⟨0, hd⟩ ⟨0, hd⟩
  have h1 : X.toMatrix ⟨0, hd⟩ ⟨0, hd⟩ = 1 := hX.2 ⟨0, hd⟩
  simp [h1] at h00

private def diagLM (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] SymmFrobenius (Fin d) where
  toFun g := ofIsSymm (Matrix.diagonal g) (Matrix.isSymm_diagonal g)
  map_add' g₁ g₂ := toMatrix_injective <| by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  map_smul' c g := toMatrix_injective <| by
    ext i j
    by_cases hij : i = j <;> simp [hij]

private def diagSubmodule (d : ℕ) : Submodule ℝ (SymmFrobenius (Fin d)) :=
  LinearMap.range (diagLM d)

private theorem mem_diagSubmodule_of_eq {d : ℕ} {D : SymmFrobenius (Fin d)} {g : Fin d → ℝ}
    (hD : D.toMatrix = Matrix.diagonal g) : D ∈ diagSubmodule d :=
  ⟨g, toMatrix_injective (by simpa [diagLM] using hD.symm)⟩

private theorem finrank_diagSubmodule_le (d : ℕ) :
    Module.finrank ℝ (diagSubmodule d) ≤ d := by
  calc Module.finrank ℝ (diagSubmodule d)
      ≤ Module.finrank ℝ (Fin d → ℝ) := (diagLM d).finrank_range_le
    _ = d := by rw [Module.finrank_pi, Fintype.card_fin]

private def kerSymmSubmodule {d : ℕ} (X : SymmFrobenius (Fin d)) :
    Submodule ℝ (SymmFrobenius (Fin d)) where
  carrier := {S | X.toMatrix * S.toMatrix = 0}
  add_mem' {S₁ S₂} h₁ h₂ := by
    change X.toMatrix * (S₁ + S₂).toMatrix = 0
    rw [map_add, Matrix.mul_add, h₁, h₂, add_zero]
  zero_mem' := by
    change X.toMatrix * (0 : SymmFrobenius (Fin d)).toMatrix = 0
    rw [map_zero, Matrix.mul_zero]
  smul_mem' c {S} hS := by
    change X.toMatrix * (c • S).toMatrix = 0
    rw [map_smul, Matrix.mul_smul, hS, smul_zero]

private theorem mem_kerSymmSubmodule_iff {d : ℕ} {X S : SymmFrobenius (Fin d)} :
    S ∈ kerSymmSubmodule X ↔ X.toMatrix * S.toMatrix = 0 :=
  Iff.rfl

private def kerEuclSubmodule {d : ℕ} (X : SymmFrobenius (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (LinearMap.ker X.toMatrix.mulVecLin).comap (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap

private def kerEuclEquiv {d : ℕ} (X : SymmFrobenius (Fin d)) :
    kerEuclSubmodule X ≃ₗ[ℝ] LinearMap.ker X.toMatrix.mulVecLin where
  toFun v := ⟨v.val.ofLp, v.property⟩
  invFun w := ⟨WithLp.toLp 2 w.val, w.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finrank_kerEuclSubmodule {d : ℕ} (X : SymmFrobenius (Fin d)) :
    Module.finrank ℝ (kerEuclSubmodule X) =
      Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) :=
  (kerEuclEquiv X).finrank_eq

private noncomputable def kerBasis {d : ℕ} (X : SymmFrobenius (Fin d)) :
    OrthonormalBasis (Fin (Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin))) ℝ
      (kerEuclSubmodule X) :=
  (stdOrthonormalBasis ℝ (kerEuclSubmodule X)).reindex (finCongr (finrank_kerEuclSubmodule X))

private noncomputable def kerBasisMatrix {d : ℕ} (X : SymmFrobenius (Fin d)) :
    Matrix (Fin d) (Fin (Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin))) ℝ :=
  Matrix.of fun i r ↦ ((kerBasis X r : kerEuclSubmodule X) : EuclideanSpace ℝ (Fin d)).ofLp i

private theorem transpose_mul_kerBasisMatrix {d : ℕ} (X : SymmFrobenius (Fin d)) :
    (kerBasisMatrix X)ᵀ * kerBasisMatrix X = 1 := by
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner :
      inner ℝ (kerBasis X r) (kerBasis X s) = if r = s then (1 : ℝ) else 0 :=
    (kerBasis X).inner_eq_ite r s
  have hpi :
      inner ℝ (kerBasis X r) (kerBasis X s) =
        ∑ i : Fin d, (kerBasisMatrix X)ᵀ r i * kerBasisMatrix X i s := by
    change inner ℝ ((kerBasis X r : kerEuclSubmodule X) : EuclideanSpace ℝ (Fin d))
      ((kerBasis X s : kerEuclSubmodule X) : EuclideanSpace ℝ (Fin d)) = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [kerBasisMatrix, Matrix.transpose_apply, RCLike.inner_apply, mul_comm]
  rw [← hpi, hinner]

private theorem toMatrix_mul_kerBasisMatrix {d : ℕ} (X : SymmFrobenius (Fin d)) :
    X.toMatrix * kerBasisMatrix X = 0 := by
  ext i r
  have hmem : X.toMatrix *ᵥ ((kerBasis X r : kerEuclSubmodule X) :
      EuclideanSpace ℝ (Fin d)).ofLp = 0 :=
    (kerBasis X r).prop
  have hi := congrFun hmem i
  simpa [kerBasisMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi

private theorem kerBasisMatrix_mul_transpose_mulVec {d : ℕ} (X : SymmFrobenius (Fin d))
    {w : Fin d → ℝ} (hw : X.toMatrix *ᵥ w = 0) :
    kerBasisMatrix X *ᵥ ((kerBasisMatrix X)ᵀ *ᵥ w) = w := by
  let v : kerEuclSubmodule X := ⟨WithLp.toLp 2 w, hw⟩
  have hrepr : ∑ r, inner ℝ (kerBasis X r) v • (kerBasis X r) = v := (kerBasis X).sum_repr' v
  ext i
  have hi := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val hrepr)) i
  simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hi
  have hcoeff : ((kerBasisMatrix X)ᵀ *ᵥ w) r = inner ℝ (kerBasis X r) v := by
    change ∑ j : Fin d, (kerBasisMatrix X)ᵀ r j * w j =
      inner ℝ ((kerBasis X r : kerEuclSubmodule X) : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 w)
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [kerBasisMatrix, Matrix.transpose_apply, RCLike.inner_apply, mul_comm]
  rw [hcoeff, mul_comm]
  rfl

private theorem kerBasisMatrix_conj_eq {d : ℕ} {X S : SymmFrobenius (Fin d)}
    (hS : S ∈ kerSymmSubmodule X) :
    kerBasisMatrix X * ((kerBasisMatrix X)ᵀ * S.toMatrix * kerBasisMatrix X) *
      (kerBasisMatrix X)ᵀ = S.toMatrix := by
  let U := kerBasisMatrix X
  have hleft : (U * Uᵀ) * S.toMatrix = S.toMatrix := by
    ext i j
    have hw : X.toMatrix *ᵥ (fun a ↦ S.toMatrix a j) = 0 := by
      ext l
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun₂ hS l j
    have hv := congrFun (kerBasisMatrix_mul_transpose_mulVec X hw) i
    calc ((U * Uᵀ) * S.toMatrix) i j
        = ∑ r, U i r * (∑ a, U a r * S.toMatrix a j) := by
            simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ mul_assoc _ _ _
      _ = (U *ᵥ (Uᵀ *ᵥ (fun a ↦ S.toMatrix a j))) i := by
            simp [U, Matrix.mulVec, dotProduct]
      _ = S.toMatrix i j := hv
  have hright : S.toMatrix * (U * Uᵀ) = S.toMatrix := by
    apply Matrix.transpose_injective
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      S.transpose_toMatrix, hleft]
  calc U * (Uᵀ * S.toMatrix * U) * Uᵀ
      = (U * Uᵀ) * S.toMatrix * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = S.toMatrix * (U * Uᵀ) := by rw [hleft]
    _ = S.toMatrix := hright

private noncomputable def kerSymmEquiv {d : ℕ} (X : SymmFrobenius (Fin d)) :
    SymmFrobenius (Fin (Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin))) ≃ₗ[ℝ]
      kerSymmSubmodule X where
  toFun B :=
    let U := kerBasisMatrix X
    ⟨ofIsSymm (U * B.toMatrix * Uᵀ) (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        B.transpose_toMatrix, Matrix.mul_assoc]), by
      rw [mem_kerSymmSubmodule_iff, toMatrix_ofIsSymm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        toMatrix_mul_kerBasisMatrix, Matrix.zero_mul, Matrix.zero_mul]⟩
  invFun S :=
    let U := kerBasisMatrix X
    ofIsSymm (Uᵀ * S.val.toMatrix * U) (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        S.val.transpose_toMatrix, Matrix.mul_assoc])
  map_add' B₁ B₂ := by
    ext i j
    simp [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c B := by
    ext i j
    simp [map_smul, Matrix.mul_smul, Matrix.smul_mul]
  left_inv B := by
    apply toMatrix_injective
    simp only [toMatrix_ofIsSymm]
    calc (kerBasisMatrix X)ᵀ * (kerBasisMatrix X * B.toMatrix * (kerBasisMatrix X)ᵀ) *
          kerBasisMatrix X
        = ((kerBasisMatrix X)ᵀ * kerBasisMatrix X) * B.toMatrix *
            ((kerBasisMatrix X)ᵀ * kerBasisMatrix X) := by
            simp only [Matrix.mul_assoc]
      _ = B.toMatrix := by
            rw [transpose_mul_kerBasisMatrix, Matrix.one_mul, Matrix.mul_one]
  right_inv S := by
    ext i j
    exact congrFun₂ (kerBasisMatrix_conj_eq S.prop) i j

private theorem kerSymmEquiv_mem_psd_iff {d : ℕ} (X : SymmFrobenius (Fin d))
    (B : SymmFrobenius (Fin (Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin)))) :
    ((kerSymmEquiv X B : SymmFrobenius (Fin d))).toMatrix.PosSemidef ↔ B.toMatrix.PosSemidef := by
  let U := kerBasisMatrix X
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : (Uᵀ * (U * B.toMatrix * Uᵀ) * (Uᵀ)ᴴ).PosSemidef :=
      h.mul_mul_conjTranspose_same Uᵀ
    have hEq : Uᵀ * (U * B.toMatrix * Uᵀ) * (Uᵀ)ᴴ = B.toMatrix := by
      have hUT : (Uᵀ)ᴴ = U := by
        ext i j
        simp
      rw [hUT]
      calc Uᵀ * (U * B.toMatrix * Uᵀ) * U
          = (Uᵀ * U) * B.toMatrix * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = B.toMatrix := by rw [transpose_mul_kerBasisMatrix, Matrix.one_mul, Matrix.mul_one]
    rwa [hEq] at h'
  · have hUH : Uᴴ = Uᵀ := by
      ext i j
      simp
    simpa [kerSymmEquiv, U, hUH, Matrix.mul_assoc] using h.mul_mul_conjTranspose_same U

private theorem finrank_kerSymmSubmodule {d : ℕ} (X : SymmFrobenius (Fin d)) :
    Module.finrank ℝ (kerSymmSubmodule X) =
      Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) *
        (Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) + 1) / 2 := by
  rw [← (kerSymmEquiv X).finrank_eq, finrank_symmFrobenius]

private theorem span_posSemidef_kerSymmSubmodule {d : ℕ} (X : SymmFrobenius (Fin d)) :
    Submodule.span ℝ {M : SymmFrobenius (Fin d) |
      M.toMatrix.PosSemidef ∧ M ∈ kerSymmSubmodule X} = kerSymmSubmodule X := by
  let k := Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin)
  let K_psd : Set (SymmFrobenius (Fin k)) := (ProperCone.psdCone (Fin k) : Set _)
  have hspan_psd : Submodule.span ℝ K_psd = ⊤ :=
    (ProperCone.isSolid_psdCone (Fin k)).span_eq_top
  have hspan_sub : Submodule.span ℝ ((kerSymmEquiv X) '' K_psd) = ⊤ := by
    rw [Submodule.span_image_linearEquiv, hspan_psd, Submodule.map_top, LinearEquiv.range]
  have himage :
      (kerSymmSubmodule X).subtype '' ((kerSymmEquiv X) '' K_psd) =
        {M : SymmFrobenius (Fin d) | M.toMatrix.PosSemidef ∧ M ∈ kerSymmSubmodule X} := by
    ext M
    simp only [Set.mem_image, Submodule.coe_subtype, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      refine ⟨(kerSymmEquiv_mem_psd_iff X B).mpr ?_, (kerSymmEquiv X B).prop⟩
      exact ProperCone.mem_psdCone_iff.mp hB
    · rintro ⟨hM_psd, hM_ker⟩
      refine ⟨⟨M, hM_ker⟩, ⟨(kerSymmEquiv X).symm ⟨M, hM_ker⟩, ?_,
        (kerSymmEquiv X).apply_symm_apply _⟩, rfl⟩
      rw [SetLike.mem_coe, ProperCone.mem_psdCone_iff, ← kerSymmEquiv_mem_psd_iff X]
      simpa using hM_psd
  rw [← himage, Submodule.span_image, hspan_sub, Submodule.map_subtype_top]

private def hollowProjLM (d : ℕ) : SymmFrobenius (Fin d) →ₗ[ℝ] SymmFrobenius (Fin d) where
  toFun S := ofIsSymm (Matrix.diagonal fun i ↦ S.toMatrix i i) (Matrix.isSymm_diagonal _) - S
  map_add' S₁ S₂ := toMatrix_injective <| by
    ext i j
    by_cases hij : i = j <;> simp [hij]
    ring
  map_smul' c S := toMatrix_injective <| by
    ext i j
    by_cases hij : i = j <;> simp [hij]

private theorem toMatrix_hollowProjLM {d : ℕ} (S : SymmFrobenius (Fin d)) :
    (hollowProjLM d S).toMatrix = Matrix.diagonal (fun i ↦ S.toMatrix i i) - S.toMatrix :=
  rfl

private theorem injOn_hollowProjLM_kerSymmSubmodule {d : ℕ} {X : SymmFrobenius (Fin d)}
    (hX : X ∈ elliptope d) :
    Function.Injective ((hollowProjLM d).comp (kerSymmSubmodule X).subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro ⟨S, hS⟩ hker
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype] at hker
  have hS_diag : S.toMatrix = Matrix.diagonal fun i ↦ S.toMatrix i i := by
    have h0 := congrArg toMatrix hker
    rw [map_zero, toMatrix_hollowProjLM, sub_eq_zero] at h0
    exact h0.symm
  have hdiag0 : ∀ i, S.toMatrix i i = 0 := fun i ↦ by
    have hmul : (X.toMatrix * S.toMatrix) i i = 0 := congrFun₂ hS i i
    rw [hS_diag, Matrix.mul_diagonal, hX.2 i, one_mul] at hmul
    exact hmul
  ext i j
  rw [hS_diag]
  by_cases hij : i = j
  · subst hij
    simp [hdiag0]
  · simp [hij]

private theorem entry_mul_pos_of_norm_sub_lt_one {d : ℕ} {X M : Matrix.SymmFrobenius (Fin d)}
    (hM : ‖M - X‖ < 1) {i j : Fin d} (hX_sq : X.toMatrix i j ^ 2 = 1) :
    0 < M.toMatrix i j * X.toMatrix i j := by
  have hle : (M.toMatrix i j - X.toMatrix i j) ^ 2 ≤ ‖M - X‖ ^ 2 := by
    rw [(M - X).norm_sq_eq_sum_sq]
    have hrow : (M.toMatrix i j - X.toMatrix i j) ^ 2 ≤
        ∑ l : Fin d, (M - X).toMatrix i l ^ 2 := by
      simpa [map_sub] using Finset.single_le_sum (f := fun l : Fin d ↦
        (M - X).toMatrix i l ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact hrow.trans <| Finset.single_le_sum
      (f := fun a : Fin d ↦ ∑ l : Fin d, (M - X).toMatrix a l ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hlt1 : ‖M - X‖ ^ 2 < 1 := by nlinarith [norm_nonneg (M - X)]
  have hsq : (M.toMatrix i j - X.toMatrix i j) ^ 2 < 1 := lt_of_le_of_lt hle hlt1
  nlinarith [hsq, sq_nonneg (M.toMatrix i j - X.toMatrix i j)]

private theorem mem_elliptope_of_sign_outerSelf {d : ℕ} {s : Fin d → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : outerSelf (WithLp.toLp 2 s) ∈ elliptope d := by
  rw [mem_elliptope_iff_posSemidef_and_isStandardized]
  refine ⟨posSemidef_toMatrix_outerSelf _, fun i ↦ ?_⟩
  rw [toMatrix_outerSelf_apply, WithLp.ofLp_toLp]
  rcases hs i with hi | hi <;> simp [hi]

end Helpers

/-! ### 2. Strict off-diagonal sign-pattern and unit-ball support optimality -/

section SignOptimality

/-- **Strict off-diagonal sign-pattern optimality**: if `X = outerSelf (WithLp.toLp 2 s)` for a
`{-1, 1}`-valued sign vector `s : Fin d → ℝ` and `M : Matrix.SymmFrobenius (Fin d)` satisfies
`0 < M.toMatrix i j * X.toMatrix i j` for all off-diagonal pairs `i ≠ j`, then `X` is the unique
linear support maximizer over `elliptope d` in direction `M`. -/
theorem linOptSet_elliptope_eq_singleton_of_sign_outerSelf {d : ℕ} {s : Fin d → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {X M : Matrix.SymmFrobenius (Fin d)}
    (hX : X = outerSelf (WithLp.toLp 2 s))
    (hM : ∀ i j, i ≠ j → 0 < M.toMatrix i j * X.toMatrix i j) :
    Optimization.linOptSet (elliptope d) M = {X} := by
  have hX_mem : X ∈ elliptope d := hX ▸ mem_elliptope_of_sign_outerSelf hs
  have hX_entry : ∀ i j, X.toMatrix i j = 1 ∨ X.toMatrix i j = -1 := fun i j ↦ by
    rw [hX, toMatrix_outerSelf_apply, WithLp.ofLp_toLp]
    rcases hs i with hi | hi <;> rcases hs j with hj | hj <;> simp [hi, hj]
  have hterm_nonpos : ∀ Z ∈ elliptope d, ∀ i j : Fin d,
      M.toMatrix i j * (Z.toMatrix i j - X.toMatrix i j) ≤ 0 := fun Z hZ i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp [hZ.2 i, hX_mem.2 i]
    · have hpos := hM i j hij
      have hle := abs_toMatrix_apply_le_one_of_mem_elliptope hZ i j
      rw [abs_le] at hle
      rcases hX_entry i j with h1 | h1 <;> rw [h1] at hpos ⊢
      · have hMpos : 0 < M.toMatrix i j := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos hMpos.le (by linarith)
      · have hMneg : M.toMatrix i j < 0 := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg hMneg.le (by linarith)
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun Z hZ ↦ ?_⟩
  · rw [Optimization.mem_linOptSet_iff]
    refine ⟨hX_mem, fun Z hZ ↦ ?_⟩
    rw [← sub_nonpos, ← inner_sub_right, inner_eq_sum]
    exact Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ by
      simpa [map_sub] using hterm_nonpos Z hZ i j
  · rw [Optimization.mem_linOptSet_iff] at hZ
    have hsum0 : ∑ i : Fin d, ∑ j : Fin d, M.toMatrix i j * (Z.toMatrix i j - X.toMatrix i j) =
        0 := by
      have hle0 : ∑ i : Fin d, ∑ j : Fin d,
          M.toMatrix i j * (Z.toMatrix i j - X.toMatrix i j) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ hterm_nonpos Z hZ.1 i j
      have hge0 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
          M.toMatrix i j * (Z.toMatrix i j - X.toMatrix i j) := by
        have hsub : 0 ≤ ⟪M, Z - X⟫_ℝ := by
          rw [inner_sub_right, sub_nonneg]
          exact hZ.2 X hX_mem
        simpa [inner_eq_sum, map_sub] using hsub
      exact le_antisymm hle0 hge0
    have hrow0 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        ∑ j : Fin d, M.toMatrix i j * (Z.toMatrix i j - X.toMatrix i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦
        Finset.sum_nonpos fun j _ ↦ hterm_nonpos Z hZ.1 i j).mp hsum0
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [hZ.1.2 i, hX_mem.2 i]
    · have hij0 : M.toMatrix i j * (Z.toMatrix i j - X.toMatrix i j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonpos fun l _ ↦
          hterm_nonpos Z hZ.1 i l).mp (hrow0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
      have hMne : M.toMatrix i j ≠ 0 := fun h0 ↦ by
        have hpos := hM i j hij
        rw [h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      exact sub_eq_zero.mp ((mul_eq_zero.mp hij0).resolve_left hMne)

end SignOptimality

/-! ### 3. Laurent–Poljak Vertex Theorem -/

section VertexTheorem

/-- **Laurent–Poljak Vertex Theorem (sign-vector form)**: `X` is a geometric vertex of `elliptope d`
if and only if `X = outerSelf (WithLp.toLp 2 s)` for some `s : Fin d → ℝ` with every coordinate in
`{-1, 1}`. -/
theorem isConvexVertex_elliptope_iff_exists_sign_outerSelf {d : ℕ}
    {X : Matrix.SymmFrobenius (Fin d)} :
    Optimization.IsConvexVertex (elliptope d) X ↔
      ∃ s : Fin d → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ X = outerSelf (WithLp.toLp 2 s) := by
  refine ⟨fun hX ↦ ?_, fun ⟨s, hs, hX⟩ ↦ ?_⟩
  · by_cases hd : d = 0
    · subst hd
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      have hX_mem : X ∈ elliptope d := hX.mem
      let k := Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin)
      -- Step 1: A nonempty interior ball in the normal cone spans the ambient symmetric space.
      have hspan_N :
          Submodule.span ℝ (VariationalAnalysis.convexNormalCone (elliptope d) X) = ⊤ := by
        obtain ⟨Y₀, hY₀⟩ := hX.interior_nonempty
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hY₀)
        rw [eq_top_iff]
        rintro Z -
        let t : ℝ := (r / 2) / (‖Z‖ + 1)
        have ht : 0 < t := div_pos (half_pos hr) (by positivity)
        have hmem_ball : Y₀ + t • Z ∈ Metric.ball Y₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht.le]
          have hle : t * ‖Z‖ ≤ r / 2 := by
            dsimp [t]
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg Z, half_pos hr]
          exact lt_of_le_of_lt hle (half_lt_self hr)
        have hY₀_N : Y₀ ∈ VariationalAnalysis.convexNormalCone (elliptope d) X :=
          hball (Metric.mem_ball_self hr)
        have hsum_N : Y₀ + t • Z ∈ VariationalAnalysis.convexNormalCone (elliptope d) X :=
          hball hmem_ball
        have htZ : t • Z ∈
            Submodule.span ℝ (VariationalAnalysis.convexNormalCone (elliptope d) X) := by
          have hsub : (Y₀ + t • Z) - Y₀ ∈
              Submodule.span ℝ (VariationalAnalysis.convexNormalCone (elliptope d) X) :=
            Submodule.sub_mem _ (Submodule.subset_span hsum_N) (Submodule.subset_span hY₀_N)
          simpa using hsub
        simpa [inv_smul_smul₀ ht.ne'] using Submodule.smul_mem _ t⁻¹ htZ
      -- Step 2: Compare dimensions of `diagSubmodule d ⊔ kerSymmSubmodule X` to force `rank = 1`.
      have hN_sub :
          (VariationalAnalysis.convexNormalCone (elliptope d) X) ⊆
            ((diagSubmodule d ⊔ kerSymmSubmodule X : Submodule ℝ _) : Set _) := by
        intro Y hY
        obtain ⟨_, g, M, hM_psd, hXM, hY_eq⟩ := mem_convexNormalCone_elliptope_iff.mp hY
        let D : SymmFrobenius (Fin d) :=
          ofIsSymm (Matrix.diagonal g) (Matrix.isSymm_diagonal g)
        have hD_mem : D ∈ diagSubmodule d := mem_diagSubmodule_of_eq rfl
        have hM_mem : M ∈ kerSymmSubmodule X :=
          (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX_mem.1 hM_psd).mp hXM
        have hY_eq' : Y = D - M :=
          toMatrix_injective (hY_eq.trans (by rw [map_sub, toMatrix_ofIsSymm]))
        rw [SetLike.mem_coe, hY_eq']
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hD_mem)
          (Submodule.mem_sup_right hM_mem)
      have htop_le : (⊤ : Submodule ℝ (SymmFrobenius (Fin d))) ≤
          diagSubmodule d ⊔ kerSymmSubmodule X := by
        rw [← hspan_N]
        exact Submodule.span_le.mpr hN_sub
      have hfin_eq :
          Module.finrank ℝ ↥(diagSubmodule d ⊔ kerSymmSubmodule X) = d * (d + 1) / 2 := by
        rw [top_le_iff.mp htop_le, _root_.finrank_top, finrank_symmFrobenius]
      have hfin_sup :
          Module.finrank ℝ ↥(diagSubmodule d ⊔ kerSymmSubmodule X) ≤
            Module.finrank ℝ (diagSubmodule d) + Module.finrank ℝ (kerSymmSubmodule X) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq (diagSubmodule d) (kerSymmSubmodule X)
        omega
      have hfin_bound : d * (d + 1) / 2 ≤ d + k * (k + 1) / 2 := by
        have h1 := finrank_diagSubmodule_le d
        have h2 : Module.finrank ℝ (kerSymmSubmodule X) = k * (k + 1) / 2 :=
          finrank_kerSymmSubmodule X
        omega
      have hrk_null : X.toMatrix.rank + k = d := by
        have h := X.toMatrix.mulVecLin.finrank_range_add_finrank_ker
        rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at h
        exact h
      have hrk_pos : 1 ≤ X.toMatrix.rank :=
        rank_pos_of_mem_elliptope_symm hd_pos hX_mem
      have hk_le : k ≤ d - 1 := by omega
      have hk_eq : k = d - 1 := by
        by_contra hne
        have hk_lt : k + 1 ≤ d - 1 := by omega
        have hk_le2 : k ≤ d - 2 := by omega
        have hmul : k * (k + 1) ≤ (d - 2) * (d - 1) := Nat.mul_le_mul hk_le2 hk_lt
        have hstep : (d - 2) * (d - 1) + 2 ≤ (d - 1) * d := by
          cases d with
          | zero => omega
          | succ n =>
            cases n with
            | zero => omega
            | succ m =>
              simp only [Nat.add_one_sub_one, Nat.reduceSubDiff]
              nlinarith
        have hsplit : d * (d + 1) = 2 * d + (d - 1) * d := by
          cases d with
          | zero => contradiction
          | succ n => simp; ring
        have hdiv : d * (d + 1) / 2 = d + (d - 1) * d / 2 := by
          rw [hsplit]
          omega
        omega
      -- Step 3: Factor the rank-1 correlation matrix into a `{±1}`-valued vector `s`.
      have hrk_one : X.toMatrix.rank = 1 := by omega
      obtain ⟨A, hA_unit, hA_dec⟩ :=
        Matrix.exists_isRankDecomposition_of_mem_elliptope hX_mem hrk_one
      let s : Fin d → ℝ := fun i ↦ A i 0
      refine ⟨s, fun i ↦ ?_, ?_⟩
      · have hsq : s i ^ 2 = 1 := by simpa [s] using hA_unit i
        exact sq_eq_one_iff.mp hsq
      · ext i j
        have hij := congrFun₂ hA_dec.eq_mul_transpose i j
        simpa [s, Matrix.mul_apply, toMatrix_outerSelf_apply, WithLp.ofLp_toLp] using hij
  · have hX_mem : X ∈ elliptope d := hX ▸ mem_elliptope_of_sign_outerSelf hs
    have hball : Metric.ball X 1 ⊆ VariationalAnalysis.convexNormalCone (elliptope d) X := by
      intro M hM
      rw [Metric.mem_ball, dist_eq_norm] at hM
      have hsing : Optimization.linOptSet (elliptope d) M = {X} := by
        refine linOptSet_elliptope_eq_singleton_of_sign_outerSelf hs hX fun i j _ ↦ ?_
        have hX_sq : X.toMatrix i j ^ 2 = 1 := by
          rw [hX, toMatrix_outerSelf_apply, WithLp.ofLp_toLp]
          rcases hs i with hi | hi <;> rcases hs j with hj | hj <;> simp [hi, hj]
        exact entry_mul_pos_of_norm_sub_lt_one hM hX_sq
      exact Optimization.mem_linOptSet_iff_mem_convexNormalCone.mp
        (by rw [hsing]; exact Set.mem_singleton X)
    exact ⟨hX_mem, X, mem_interior.mpr
      ⟨Metric.ball X 1, hball, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩

/-- **Laurent–Poljak Vertex Theorem (`±1`-entry form)**: `X` is a geometric vertex of `elliptope d`
if and only if `X ∈ elliptope d` and every entry of `X.toMatrix` equals `1` or `-1`. -/
theorem isConvexVertex_elliptope_iff_forall_entry_eq_one_or_neg_one {d : ℕ}
    {X : Matrix.SymmFrobenius (Fin d)} :
    Optimization.IsConvexVertex (elliptope d) X ↔
      X ∈ elliptope d ∧ ∀ i j, X.toMatrix i j = 1 ∨ X.toMatrix i j = -1 := by
  refine ⟨fun hX ↦ ⟨hX.mem, ?_⟩, fun ⟨hX_mem, hpm⟩ ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := isConvexVertex_elliptope_iff_exists_sign_outerSelf.mp hX
    intro i j
    rw [toMatrix_outerSelf_apply, WithLp.ofLp_toLp]
    rcases hs i with hi | hi <;> rcases hs j with hj | hj <;> simp [hi, hj]
  · rw [isConvexVertex_elliptope_iff_exists_sign_outerSelf]
    by_cases hd : d = 0
    · subst hd
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      obtain ⟨v, hv_unit, hv_gram⟩ := mem_elliptope_iff_exists_unit_gram.mp hX_mem
      let i0 : Fin d := ⟨0, hd_pos⟩
      let s : Fin d → ℝ := fun i ↦ X.toMatrix i i0
      refine ⟨s, fun i ↦ hpm i i0, ?_⟩
      ext i j
      have hvec : ∀ i : Fin d, v i = s i • v i0 := fun i ↦ by
        apply sub_eq_zero.mp
        rw [← norm_eq_zero]
        have hsq : ‖v i - s i • v i0‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
            sq_abs, hv_unit i, hv_unit i0, ← hv_gram i i0]
          have hs_sq : s i ^ 2 = 1 := by
            rcases hpm i i0 with h1 | h1 <;> simp [s, h1]
          dsimp [s]
          linarith
        exact sq_eq_zero_iff.mp hsq
      rw [toMatrix_outerSelf_apply, WithLp.ofLp_toLp, hv_gram i j, hvec i, hvec j,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_unit i0]
      ring

/-- **Laurent–Poljak Vertex Theorem (rank-one form)**: for `0 < d`, `X` is a geometric vertex of
`elliptope d` if and only if `X ∈ elliptope d` and `X.toMatrix.rank = 1`. -/
theorem isConvexVertex_elliptope_iff_mem_and_rank_eq_one {d : ℕ}
    {X : Matrix.SymmFrobenius (Fin d)} (hd : 0 < d) :
    Optimization.IsConvexVertex (elliptope d) X ↔ X ∈ elliptope d ∧ X.toMatrix.rank = 1 := by
  rw [isConvexVertex_elliptope_iff_exists_sign_outerSelf]
  refine ⟨fun ⟨s, hs, hX⟩ ↦ ⟨?_, ?_⟩, fun ⟨hX_mem, hrk⟩ ↦ ?_⟩
  · exact hX ▸ mem_elliptope_of_sign_outerSelf hs
  · have hX_mem : X ∈ elliptope d := hX ▸ mem_elliptope_of_sign_outerSelf hs
    have hvec : X.toMatrix = Matrix.vecMulVec s s := by
      rw [hX, toMatrix_outerSelf, WithLp.ofLp_toLp]
    have hle : X.toMatrix.rank ≤ 1 := by
      rw [hvec]
      exact Matrix.rank_vecMulVec_le s s
    have hpos : 1 ≤ X.toMatrix.rank := rank_pos_of_mem_elliptope_symm hd hX_mem
    omega
  · obtain ⟨A, hA_unit, hA_dec⟩ :=
      Matrix.exists_isRankDecomposition_of_mem_elliptope hX_mem hrk
    let s : Fin d → ℝ := fun i ↦ A i 0
    refine ⟨s, fun i ↦ ?_, ?_⟩
    · have hsq : s i ^ 2 = 1 := by simpa [s] using hA_unit i
      exact sq_eq_one_iff.mp hsq
    · ext i j
      have hij := congrFun₂ hA_dec.eq_mul_transpose i j
      simpa [s, Matrix.mul_apply, toMatrix_outerSelf_apply, WithLp.ofLp_toLp] using hij

/-- Every geometric vertex `X` of `elliptope d` has Frobenius self-inner product `(d : ℝ) ^ 2`. -/
theorem inner_self_of_isConvexVertex_elliptope {d : ℕ} {X : Matrix.SymmFrobenius (Fin d)}
    (hX : Optimization.IsConvexVertex (elliptope d) X) : ⟪X, X⟫_ℝ = (d : ℝ) ^ 2 := by
  have hpm := (isConvexVertex_elliptope_iff_forall_entry_eq_one_or_neg_one.mp hX).2
  rw [inner_eq_sum]
  calc ∑ i : Fin d, ∑ j : Fin d, X.toMatrix i j * X.toMatrix i j
      = ∑ _i : Fin d, ∑ _j : Fin d, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rcases hpm i j with hij | hij <;> simp [hij]
    _ = (d : ℝ) ^ 2 := by simp [sq]

/-- Every geometric vertex `X` of `elliptope d` has squared Frobenius norm `(d : ℝ) ^ 2`. -/
theorem norm_sq_of_isConvexVertex_elliptope {d : ℕ} {X : Matrix.SymmFrobenius (Fin d)}
    (hX : Optimization.IsConvexVertex (elliptope d) X) : ‖X‖ ^ 2 = (d : ℝ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_self_of_isConvexVertex_elliptope hX]

/-- Every geometric vertex `X` of `elliptope d` has Frobenius norm `(d : ℝ)`. -/
theorem norm_of_isConvexVertex_elliptope {d : ℕ} {X : Matrix.SymmFrobenius (Fin d)}
    (hX : Optimization.IsConvexVertex (elliptope d) X) : ‖X‖ = d :=
  (sq_eq_sq₀ (norm_nonneg X) (Nat.cast_nonneg d)).mp (norm_sq_of_isConvexVertex_elliptope hX)

/-- Every geometric vertex of `elliptope d` (`0 < d`) is block-irreducible. -/
theorem isBlockIrreducible_of_isConvexVertex_elliptope {d : ℕ} (hd : 0 < d)
    {X : Matrix.SymmFrobenius (Fin d)} (hX : Optimization.IsConvexVertex (elliptope d) X) :
    X.toMatrix.IsBlockIrreducible := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hpm := (isConvexVertex_elliptope_iff_forall_entry_eq_one_or_neg_one.mp hX).2
  rw [Matrix.isBlockIrreducible_iff_not_exists_partition]
  rintro ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, _, _, hzero⟩
  have h0 := hzero a ha b hb
  rcases hpm a b with hab | hab <;> norm_num [hab] at h0

/-- If `X` is a geometric vertex of `elliptope d` and `M` strictly agrees in off-diagonal sign
with `X` (`0 < M.toMatrix i j * X.toMatrix i j` for `i ≠ j`), then `X` is the unique support
maximizer over `elliptope d` in direction `M`. -/
theorem linOptSet_elliptope_eq_singleton_of_offDiag_mul_pos {d : ℕ}
    {X M : Matrix.SymmFrobenius (Fin d)} (hX : Optimization.IsConvexVertex (elliptope d) X)
    (hM : ∀ i j, i ≠ j → 0 < M.toMatrix i j * X.toMatrix i j) :
    Optimization.linOptSet (elliptope d) M = {X} := by
  obtain ⟨s, hs, hXs⟩ := isConvexVertex_elliptope_iff_exists_sign_outerSelf.mp hX
  exact linOptSet_elliptope_eq_singleton_of_sign_outerSelf hs hXs hM

/-- For every geometric vertex `X` of `elliptope d` and every `M ∈ Metric.ball X 1`, `X` is the
unique linear support maximizer over `elliptope d` in direction `M`. -/
theorem linOptSet_elliptope_eq_singleton_of_mem_ball {d : ℕ}
    {X M : Matrix.SymmFrobenius (Fin d)} (hX : Optimization.IsConvexVertex (elliptope d) X)
    (hM : M ∈ Metric.ball X 1) : Optimization.linOptSet (elliptope d) M = {X} := by
  have hpm := (isConvexVertex_elliptope_iff_forall_entry_eq_one_or_neg_one.mp hX).2
  rw [Metric.mem_ball, dist_eq_norm] at hM
  refine linOptSet_elliptope_eq_singleton_of_offDiag_mul_pos hX fun i j _ ↦ ?_
  have hX_sq : X.toMatrix i j ^ 2 = 1 := by
    rcases hpm i j with h1 | h1 <;> simp [h1]
  exact entry_mul_pos_of_norm_sub_lt_one hM hX_sq

/-- For every geometric vertex `X` of `elliptope d`, the open unit Frobenius ball `Metric.ball X 1`
is contained in `VariationalAnalysis.convexNormalCone (elliptope d) X`. -/
theorem ball_subset_convexNormalCone_of_isConvexVertex_elliptope {d : ℕ}
    {X : Matrix.SymmFrobenius (Fin d)} (hX : Optimization.IsConvexVertex (elliptope d) X) :
    Metric.ball X 1 ⊆ VariationalAnalysis.convexNormalCone (elliptope d) X := by
  intro M hM
  exact Optimization.mem_linOptSet_iff_mem_convexNormalCone.mp
    (by rw [linOptSet_elliptope_eq_singleton_of_mem_ball hX hM]; exact Set.mem_singleton X)

end VertexTheorem

/-! ### 4. Intrinsic normal-cone dimension and corank-one regular extreme points -/

section RegularExtremePoints

/-- For `X ∈ elliptope d`, the intersection of
`VariationalAnalysis.convexNormalCone (elliptope d) X` with `hollowSubmodule d` consists of
matrices `diag(M_{1,1}, ..., M_{d,d}) - M` where `M` is positive semidefinite and `⟪X, M⟫_ℝ = 0`.
-/
theorem convexNormalCone_elliptope_inter_hollowSubmodule {d : ℕ}
    {X : Matrix.SymmFrobenius (Fin d)} (hX : X ∈ elliptope d) :
    VariationalAnalysis.convexNormalCone (elliptope d) X ∩
        (hollowSubmodule d : Set (Matrix.SymmFrobenius (Fin d))) =
      {Y | ∃ M : Matrix.SymmFrobenius (Fin d), M.toMatrix.PosSemidef ∧ ⟪X, M⟫_ℝ = 0 ∧
        Y.toMatrix = Matrix.diagonal (fun i ↦ M.toMatrix i i) - M.toMatrix} := by
  ext Y
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_hollowSubmodule_iff,
    mem_convexNormalCone_elliptope_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨_, g, M, hM_psd, hXM, hY⟩, hY_diag⟩ ↦ ⟨M, hM_psd, hXM, ?_⟩,
    fun ⟨M, hM_psd, hXM, hY⟩ ↦ ⟨⟨hX, fun i ↦ M.toMatrix i i, M, hM_psd, hXM, hY⟩, fun i ↦ ?_⟩⟩
  · have hg : g = fun i ↦ M.toMatrix i i := by
      ext i
      have hi := congrFun₂ hY i i
      rw [hY_diag i, Matrix.sub_apply, Matrix.diagonal_apply_eq] at hi
      linarith
    rwa [← hg]
  · have hi := congrFun₂ hY i i
    simpa [Matrix.sub_apply, Matrix.diagonal_apply_eq] using hi

/-- **Intrinsic normal-cone dimension formula**: for `X ∈ elliptope d` with kernel dimension
`k = Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin)`, the real linear span of
`VariationalAnalysis.convexNormalCone (elliptope d) X ∩ hollowSubmodule d` has dimension
`k * (k + 1) / 2`. -/
theorem finrank_span_convexNormalCone_elliptope_inter_hollowSubmodule {d : ℕ}
    {X : Matrix.SymmFrobenius (Fin d)} (hX : X ∈ elliptope d) :
    Module.finrank ℝ
        (Submodule.span ℝ
          (VariationalAnalysis.convexNormalCone (elliptope d) X ∩
            (hollowSubmodule d : Set (Matrix.SymmFrobenius (Fin d))))) =
      Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) *
        (Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) + 1) / 2 := by
  let W_plus : Set (SymmFrobenius (Fin d)) :=
    {M | M.toMatrix.PosSemidef ∧ M ∈ kerSymmSubmodule X}
  have himage :
      VariationalAnalysis.convexNormalCone (elliptope d) X ∩
          (hollowSubmodule d : Set (SymmFrobenius (Fin d))) =
        hollowProjLM d '' W_plus := by
    rw [convexNormalCone_elliptope_inter_hollowSubmodule hX]
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_image, W_plus, mem_kerSymmSubmodule_iff]
    constructor
    · rintro ⟨M, hM_psd, hXM, hY⟩
      have hM_ker : X.toMatrix * M.toMatrix = 0 :=
        (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX.1 hM_psd).mp hXM
      exact ⟨M, ⟨hM_psd, hM_ker⟩,
        toMatrix_injective (by simpa [toMatrix_hollowProjLM] using hY.symm)⟩
    · rintro ⟨M, ⟨hM_psd, hM_ker⟩, rfl⟩
      have hXM : ⟪X, M⟫_ℝ = 0 :=
        (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX.1 hM_psd).mpr hM_ker
      exact ⟨M, hM_psd, hXM, toMatrix_hollowProjLM M⟩
  have hspan_eq :
      Submodule.span ℝ
          (VariationalAnalysis.convexNormalCone (elliptope d) X ∩
            (hollowSubmodule d : Set (SymmFrobenius (Fin d)))) =
        LinearMap.range ((hollowProjLM d).comp (kerSymmSubmodule X).subtype) := by
    rw [himage, Submodule.span_image, span_posSemidef_kerSymmSubmodule X, LinearMap.range_comp,
      Submodule.range_subtype]
  rw [hspan_eq, LinearMap.finrank_range_of_inj (injOn_hollowProjLM_kerSymmSubmodule hX),
    finrank_kerSymmSubmodule X]

/-- **Corank-one characterization of regular extreme points**: `X : Matrix.SymmFrobenius (Fin d)`
is a regular (smooth) extreme point of `elliptope d` if and only if
`X ∈ (elliptope d).extremePoints ℝ` and
`Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) = 1`. -/
theorem isRegularExtremePt_elliptope_iff {d : ℕ} {X : Matrix.SymmFrobenius (Fin d)} :
    Optimization.IsRegularExtremePt (elliptope d) X ↔
      X ∈ (elliptope d).extremePoints ℝ ∧
        Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) = 1 := by
  rw [Optimization.isRegularExtremePt_iff, direction_affineSpan_elliptope]
  refine and_congr_right fun hX_ext ↦ ?_
  have hX_mem : X ∈ elliptope d := extremePoints_subset hX_ext
  rw [finrank_span_convexNormalCone_elliptope_inter_hollowSubmodule hX_mem]
  set k : ℕ := Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin)
  refine ⟨fun hk ↦ ?_, fun hk ↦ by rw [hk]⟩
  rcases Nat.lt_trichotomy k 1 with hlt | hk1 | hgt
  · have hk0 : k = 0 := by omega
    rw [hk0] at hk
    norm_num at hk
  · exact hk1
  · have hmul : 6 ≤ k * (k + 1) := by nlinarith
    omega

/-- For `3 ≤ d`, no geometric vertex of `elliptope d` is a regular extreme point (every geometric
vertex has rank `1`, hence kernel dimension `d - 1 ≥ 2`). -/
theorem not_isRegularExtremePt_of_isConvexVertex_elliptope {d : ℕ} (hd : 3 ≤ d)
    {X : Matrix.SymmFrobenius (Fin d)} (hX : Optimization.IsConvexVertex (elliptope d) X) :
    ¬ Optimization.IsRegularExtremePt (elliptope d) X := by
  rw [isRegularExtremePt_elliptope_iff]
  rintro ⟨_, hker⟩
  have hd_pos : 0 < d := by omega
  have hrk : X.toMatrix.rank = 1 :=
    ((isConvexVertex_elliptope_iff_mem_and_rank_eq_one hd_pos).mp hX).2
  have hrk_null :
      X.toMatrix.rank + Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) = d := by
    have h := X.toMatrix.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at h
    exact h
  omega

end RegularExtremePoints

/-! ### 5. Concrete `Fin 3` benchmark witnesses -/

section Witnesses

/-- The signed rank-one `3 × 3` correlation matrix generated by `(1, -1, -1)` in
`Matrix.SymmFrobenius (Fin 3)`. -/
@[expose] def signedRankOneFinThree : Matrix.SymmFrobenius (Fin 3) :=
  outerSelf (WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else -1)

/-- Definitional unfolding of `Matrix.SymmFrobenius.signedRankOneFinThree`. -/
theorem signedRankOneFinThree_def :
    signedRankOneFinThree =
      outerSelf (WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else -1) :=
  rfl

/-- Entrywise formula for `Matrix.SymmFrobenius.signedRankOneFinThree`. -/
@[simp, grind =]
theorem toMatrix_signedRankOneFinThree_apply (i j : Fin 3) :
    signedRankOneFinThree.toMatrix i j =
      (if i = 0 then (1 : ℝ) else -1) * (if j = 0 then (1 : ℝ) else -1) :=
  rfl

/-- The signed rank-one matrix `signedRankOneFinThree` is a geometric vertex of `elliptope 3`. -/
theorem isConvexVertex_elliptope_signedRankOneFinThree :
    Optimization.IsConvexVertex (elliptope 3) signedRankOneFinThree := by
  rw [isConvexVertex_elliptope_iff_exists_sign_outerSelf]
  refine ⟨fun i : Fin 3 ↦ if i = 0 then 1 else -1, fun i ↦ ?_, rfl⟩
  fin_cases i <;> simp

/-- The signed rank-one matrix `signedRankOneFinThree` is not a regular extreme point of
`elliptope 3` (its rank is `1`, so its kernel has dimension `2 ≠ 1`). -/
theorem not_isRegularExtremePt_elliptope_signedRankOneFinThree :
    ¬ Optimization.IsRegularExtremePt (elliptope 3) signedRankOneFinThree :=
  not_isRegularExtremePt_of_isConvexVertex_elliptope le_rfl
    isConvexVertex_elliptope_signedRankOneFinThree

/-- The `3 × 3` symmetric equicorrelation matrix with `1` on the diagonal and `-1 / 2` off the
diagonal in `Matrix.SymmFrobenius (Fin 3)`. -/
@[expose] noncomputable def equicorrFinThree : Matrix.SymmFrobenius (Fin 3) :=
  ofIsSymm (Matrix.of fun i j : Fin 3 ↦ if i = j then (1 : ℝ) else -(1 / 2 : ℝ)) (by
    ext i j
    by_cases hij : i = j <;> simp [hij, eq_comm])

/-- Definitional unfolding of `Matrix.SymmFrobenius.equicorrFinThree`. -/
theorem equicorrFinThree_def :
    equicorrFinThree =
      ofIsSymm (Matrix.of fun i j : Fin 3 ↦ if i = j then (1 : ℝ) else -(1 / 2 : ℝ)) (by
        ext i j
        by_cases hij : i = j <;> simp [hij, eq_comm]) :=
  rfl

/-- Entrywise formula for `Matrix.SymmFrobenius.equicorrFinThree`. -/
@[simp, grind =]
theorem toMatrix_equicorrFinThree_apply (i j : Fin 3) :
    equicorrFinThree.toMatrix i j = if i = j then (1 : ℝ) else -(1 / 2 : ℝ) :=
  rfl

/-- The equicorrelation matrix `equicorrFinThree` belongs to `elliptope 3`. -/
theorem equicorrFinThree_mem_elliptope : equicorrFinThree ∈ elliptope 3 := by
  rw [mem_elliptope_iff_posSemidef_and_isStandardized]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg equicorrFinThree.isHermitian_toMatrix
    fun x ↦ ?_, fun i ↦ by simp⟩
  have hquad : star x ⬝ᵥ (equicorrFinThree.toMatrix *ᵥ x) =
      ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) / 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      toMatrix_equicorrFinThree_apply]
    norm_num
    ring
  rw [hquad]
  positivity

/-- The equicorrelation matrix `equicorrFinThree` is an extreme point of `elliptope 3`. -/
theorem equicorrFinThree_mem_extremePoints : equicorrFinThree ∈ (elliptope 3).extremePoints ℝ := by
  rw [_root_.mem_extremePoints]
  refine ⟨equicorrFinThree_mem_elliptope, fun Y₁ hY₁ Y₂ hY₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, _, hcomb⟩
  let u : Fin 3 → ℝ := fun _ ↦ 1
  have hu_eq : ∀ Y ∈ elliptope 3, u ⬝ᵥ (Y.toMatrix *ᵥ u) = 0 → Y = equicorrFinThree := by
    intro Y hY huY
    have hmul0 : Y.toMatrix *ᵥ u = 0 := by
      ext i
      let c : ℝ := (Y.toMatrix *ᵥ u) i
      let w : Fin 3 → ℝ := u + (-c) • Pi.single i (1 : ℝ)
      have hnn : 0 ≤ w ⬝ᵥ (Y.toMatrix *ᵥ w) := by
        simpa [star_trivial] using hY.1.dotProduct_mulVec_nonneg w
      have hsymm : Y.toMatrix.IsSymm := Y.isSymm_toMatrix
      have hcross : Pi.single i (1 : ℝ) ⬝ᵥ (Y.toMatrix *ᵥ u) = c := by
        simp [c]
      have hu_cross : u ⬝ᵥ (Y.toMatrix *ᵥ Pi.single i (1 : ℝ)) = c := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, dotProduct_comm,
          hcross]
      have hdiag : Pi.single i (1 : ℝ) ⬝ᵥ (Y.toMatrix *ᵥ Pi.single i (1 : ℝ)) = 1 := by
        simp [hY.2 i]
      have hexp : w ⬝ᵥ (Y.toMatrix *ᵥ w) =
          u ⬝ᵥ (Y.toMatrix *ᵥ u) + (-c) * u ⬝ᵥ (Y.toMatrix *ᵥ Pi.single i 1) +
            (-c) * (Pi.single i 1 ⬝ᵥ (Y.toMatrix *ᵥ u)) +
            (-c) * (-c) * (Pi.single i 1 ⬝ᵥ (Y.toMatrix *ᵥ Pi.single i 1)) := by
        simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hexp, huY, hu_cross, hcross, hdiag] at hnn
      have hcsq : c ^ 2 ≤ 0 := by
        rw [show (0 : ℝ) + (-c) * c + (-c) * c + (-c) * (-c) * 1 = -(c ^ 2) by ring,
          neg_nonneg] at hnn
        exact hnn
      exact sq_eq_zero_iff.mp (le_antisymm hcsq (sq_nonneg c))
    have h0 := congrFun hmul0 0
    have h1 := congrFun hmul0 1
    have h2 := congrFun hmul0 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, u, mul_one, Pi.zero_apply,
      hY.2 0, hY.2 1, hY.2 2] at h0 h1 h2
    have h10 : Y.toMatrix 1 0 = Y.toMatrix 0 1 := Y.toMatrix_apply_comm 1 0
    have h20 : Y.toMatrix 2 0 = Y.toMatrix 0 2 := Y.toMatrix_apply_comm 2 0
    have h21 : Y.toMatrix 2 1 = Y.toMatrix 1 2 := Y.toMatrix_apply_comm 2 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hY.2 0, hY.2 1, hY.2 2] <;> linarith
  have hX_u : u ⬝ᵥ (equicorrFinThree.toMatrix *ᵥ u) = 0 := by
    simp [u, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    norm_num
  have hY₁_nn : 0 ≤ u ⬝ᵥ (Y₁.toMatrix *ᵥ u) := by
    simpa [star_trivial] using hY₁.1.dotProduct_mulVec_nonneg u
  have hY₂_nn : 0 ≤ u ⬝ᵥ (Y₂.toMatrix *ᵥ u) := by
    simpa [star_trivial] using hY₂.1.dotProduct_mulVec_nonneg u
  have hcomb_u : a * (u ⬝ᵥ (Y₁.toMatrix *ᵥ u)) + b * (u ⬝ᵥ (Y₂.toMatrix *ᵥ u)) = 0 := by
    have hm := congrArg (fun M : SymmFrobenius (Fin 3) ↦ u ⬝ᵥ (M.toMatrix *ᵥ u)) hcomb
    simpa [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hX_u] using hm
  have hY₁_u : u ⬝ᵥ (Y₁.toMatrix *ᵥ u) = 0 := by nlinarith
  have hY₂_u : u ⬝ᵥ (Y₂.toMatrix *ᵥ u) = 0 := by nlinarith
  exact ⟨hu_eq Y₁ hY₁ hY₁_u, hu_eq Y₂ hY₂ hY₂_u⟩

/-- The kernel of `equicorrFinThree.toMatrix.mulVecLin` is the `1`-dimensional line spanned by
`(1, 1, 1)`. -/
theorem ker_equicorrFinThree_eq_span :
    LinearMap.ker equicorrFinThree.toMatrix.mulVecLin =
      Submodule.span ℝ {fun _ : Fin 3 ↦ (1 : ℝ)} := by
  ext w
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  refine ⟨fun hw ↦ ⟨w 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h0 := congrFun hw 0
    have h1 := congrFun hw 1
    have h2 := congrFun hw 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, toMatrix_equicorrFinThree_apply,
      Pi.zero_apply] at h0 h1 h2
    norm_num at h0 h1 h2
    ext i
    fin_cases i <;> simp <;> linarith
  · subst hc
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The kernel of `equicorrFinThree.toMatrix.mulVecLin` has dimension `1`. -/
theorem finrank_ker_equicorrFinThree :
    Module.finrank ℝ (LinearMap.ker equicorrFinThree.toMatrix.mulVecLin) = 1 := by
  rw [ker_equicorrFinThree_eq_span]
  exact finrank_span_singleton (fun h0 ↦ one_ne_zero (congrFun h0 0))

/-- The `Fin 3` equicorrelation matrix `equicorrFinThree` is a regular extreme point of
`elliptope 3`. -/
theorem isRegularExtremePt_elliptope_equicorrFinThree :
    Optimization.IsRegularExtremePt (elliptope 3) equicorrFinThree :=
  isRegularExtremePt_elliptope_iff.mpr
    ⟨equicorrFinThree_mem_extremePoints, finrank_ker_equicorrFinThree⟩

/-- The `Fin 3` equicorrelation matrix `equicorrFinThree` is not a geometric vertex of
`elliptope 3`. -/
theorem not_isConvexVertex_elliptope_equicorrFinThree :
    ¬ Optimization.IsConvexVertex (elliptope 3) equicorrFinThree := by
  rw [isConvexVertex_elliptope_iff_forall_entry_eq_one_or_neg_one]
  rintro ⟨_, hpm⟩
  rcases hpm 0 1 with h | h <;> norm_num at h

end Witnesses

end Matrix.SymmFrobenius
