/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import TauCeti.Analysis.Matrix.PosSemidef.Basic

import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Real Dimension, Rank-One Splitting, and Rank Reduction for Separable Hermitian SDPs

Dimension counting, rank-one PSD splitting, conic duality, optimal attainment, and Huang–Palomar
rank reduction for separable complex Hermitian semidefinite programs:
1. `Matrix.HermFrobenius`: `realFunEquiv` onto `n → n → ℝ` and `finrank_eq_card_sq` (`|n| ^ 2`).
2. `Matrix.PosSemidef.rankOneProj`: Cauchy–Schwarz rank-one splitting (`W - rankOneProj W h ⪰ 0`).
3. `Optimization.SeparableHermitianSDP`: weak duality, conic embedding, Slater strong duality, and
   primal attainment for positive definite and kernel-compatible PSD costs.
4. `Optimization.SeparableHermitianSDP.exists_isPrimalOptimal_sum_rank_sq_le`:
   $\sum_k \mathrm{rank}(W'_k)^2 \le |\mu|$, rank-one corollaries, and `Fin 2` SIC-POVM sharpness.

## Main declarations

`Matrix.HermFrobenius.{reindexEquiv,realFunEquiv,finrank_eq_card_sq,finrank_pi_eq_sum_card_sq}`,
`Matrix.PosSemidef.{rankOneVec,rankOneProj,posSemidef_sub_rankOneProj,rank_sub_rankOneProj_lt}`,
`Optimization.SeparableHermitianSDP.{IsHermitian,primalObjective,IsPrimalFeasible,IsPrimalOptimal}`,
`Optimization.SeparableHermitianSDP.{dualObjective,dualSlack,IsDualFeasible,IsDualOptimal}`,
`weak_duality`, `dualValue_eq_primalValue_of_primalSlater`,
`exists_isPrimalOptimal_of_feasible_of_posDef_cost`, `exists_rankOneOptimal_witness_fin_two`,
`exists_isPrimalOptimal_of_feasible_of_posSemidef_ker`, `exists_isPrimalOptimal_sum_rank_sq_le`,
`exists_isPrimalOptimal_rank_le_one_of_card_le`, `exists_sicPovm_rankTwoOptimal_witness_fin_two`.

## References

* Zheng Zhang, Yuanwei Liu, Zhaolin Wang, Xidong Mu, Jian Chen, *Simultaneous Wireless
  Information and Power Transfer in Near-Field Communications*, arXiv:2305.03775 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Matrix
namespace HermFrobenius

/-- Reindexing `Matrix.HermFrobenius` along an index equivalence `e : m ≃ n`. -/
noncomputable def reindexEquiv {m n : Type*} (e : m ≃ n) :
    HermFrobenius m ≃ₗ[ℝ] HermFrobenius n where
  toFun X := ofIsHermitian (X.toMatrix.submatrix e.symm e.symm) <| by
    ext i j; simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
      congrFun (congrFun X.conjTranspose_toMatrix (e.symm i)) (e.symm j)
  invFun Y := ofIsHermitian (Y.toMatrix.submatrix e e) <| by
    ext i j; simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
      congrFun (congrFun Y.conjTranspose_toMatrix (e i)) (e j)
  left_inv _ := by ext i j; simp
  right_inv _ := by ext i j; simp
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
@[simp, grind =] lemma reindexEquiv_toMatrix {m n : Type*} (e : m ≃ n) (X : HermFrobenius m) :
    (reindexEquiv e X).toMatrix = X.toMatrix.submatrix e.symm e.symm := rfl
@[simp, grind =] lemma reindexEquiv_symm_toMatrix {m n : Type*} (e : m ≃ n)
    (Y : HermFrobenius n) : ((reindexEquiv e).symm Y).toMatrix = Y.toMatrix.submatrix e e := rfl

/-- Explicit `ℝ`-linear equivalence `Matrix.HermFrobenius n ≃ₗ[ℝ] (n → n → ℝ)`. -/
noncomputable def realFunEquiv (n : Type*) [LinearOrder n] :
    HermFrobenius n ≃ₗ[ℝ] (n → n → ℝ) where
  toFun X i j := if i = j then (X.toMatrix i i).re
    else if i < j then (X.toMatrix i j).re else (X.toMatrix j i).im
  invFun A := ofIsHermitian (Matrix.of fun i j ↦ if i = j then (A i i : ℂ)
      else if i < j then (A i j : ℂ) + (A j i : ℂ) * Complex.I
      else (A j i : ℂ) - (A i j : ℂ) * Complex.I) <| by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.ne, ↓reduceIte, hij, hij.ne', not_lt.mpr hij.le, star_sub, star_mul,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
    · simp
    · simp only [hji.ne', ↓reduceIte, not_lt.mpr hji.le, hji.ne, hji, star_add, star_mul,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
  left_inv X := by
    ext i j; simp only [toMatrix_ofIsHermitian, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.ne, ↓reduceIte, hij, hij.ne', not_lt.mpr hij.le, Complex.re_add_im]
    · have him : (X.toMatrix i i).im = 0 := by
        simpa [Matrix.conjTranspose_apply] using Complex.conj_eq_iff_im.mp
          (congrFun (congrFun X.conjTranspose_toMatrix i) i)
      simp only [↓reduceIte]; exact Complex.ext (by simp) (by simp [him])
    · simp only [hji.ne', ↓reduceIte, not_lt.mpr hji.le, hji.ne, hji]
      rw [show X.toMatrix i j = star (X.toMatrix j i) from by
        simpa [Matrix.conjTranspose_apply] using
          (congrFun (congrFun X.conjTranspose_toMatrix i) j).symm]
      exact Complex.ext (by simp) (by simp)
  right_inv A := by
    ext i j; simp only [toMatrix_ofIsHermitian, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.ne, hij]
    · simp
    · simp [hji.ne', not_lt.mpr hji.le, hji.ne, hji]
  map_add' _ _ := by
    ext i j; simp only [map_add, Matrix.add_apply, Pi.add_apply, Complex.add_re, Complex.add_im]
    split_ifs <;> rfl
  map_smul' _ _ := by
    ext i j; simp only [map_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]; split_ifs <;> rfl

lemma realFunEquiv_def (n : Type*) [LinearOrder n] (X : HermFrobenius n) (i j : n) :
    realFunEquiv n X i j = if i = j then (X.toMatrix i i).re
      else if i < j then (X.toMatrix i j).re else (X.toMatrix j i).im := rfl
@[simp, grind =] lemma realFunEquiv_apply (n : Type*) [LinearOrder n] (X : HermFrobenius n)
    (i j : n) : realFunEquiv n X i j = if i = j then (X.toMatrix i i).re
      else if i < j then (X.toMatrix i j).re else (X.toMatrix j i).im := rfl
@[simp, grind =] lemma realFunEquiv_symm_toMatrix_apply (n : Type*) [LinearOrder n]
    (A : n → n → ℝ) (i j : n) : ((realFunEquiv n).symm A).toMatrix i j =
      if i = j then (A i i : ℂ) else if i < j then (A i j : ℂ) + (A j i : ℂ) * Complex.I
      else (A j i : ℂ) - (A i j : ℂ) * Complex.I := rfl
/-- The real vector space `Matrix.HermFrobenius n` has real dimension `(Fintype.card n) ^ 2`. -/
theorem finrank_eq_card_sq (n : Type*) [Fintype n] :
    Module.finrank ℝ (HermFrobenius n) = Fintype.card n ^ 2 := by
  rw [((reindexEquiv (Fintype.equivFin n)).trans (realFunEquiv _)).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, sq]
/-- Real dimension of `∀ k : κ, Matrix.HermFrobenius (N k)` is `∑ k, |N k| ^ 2`. -/
theorem finrank_pi_eq_sum_card_sq {κ : Type*} [Fintype κ] (N : κ → Type*) [∀ k, Fintype (N k)] :
    Module.finrank ℝ (∀ k : κ, HermFrobenius (N k)) = ∑ k : κ, Fintype.card (N k) ^ 2 := by
  rw [Module.finrank_pi_fintype]; exact Finset.sum_congr rfl fun k _ ↦ finrank_eq_card_sq (N k)

end HermFrobenius

section MatrixHelpers

/-- Pairing `A` with `vecMulVec x (star x)` recovers `(star x ⬝ᵥ A *ᵥ x).re`. -/
@[simp] theorem hermTraceInner_vecMulVec_self_star {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (x : n → ℂ) : hermTraceInner A (Matrix.vecMulVec x (star x)) = (star x ⬝ᵥ (A *ᵥ x)).re := by
  rw [hermTraceInner_def]; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma one_add_smul_eq_eigenvectorUnitary_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    (1 : Matrix n n ℂ) + c • A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      (diagonal fun j ↦ ((1 + c * hA.eigenvalues j : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have hsub := hA.one_sub_smul_eq_conjStarAlgAut_diagonal (-c : ℂ)
  rw [show (-c : ℂ) • A = -(c • A) from by ext i j; simp [Complex.real_smul],
    sub_neg_eq_add, Unitary.conjStarAlgAut_apply] at hsub
  rw [hsub]; congr 1; congr 1; ext j k; simp only [diagonal_apply]; split_ifs <;>
    simp [sub_eq_add_neg, neg_mul]

/-- Positive semidefiniteness characterization of `1 + c • A` via eigenvalues of `A`. -/
theorem IsHermitian.posSemidef_one_add_smul_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    (1 + c • A).PosSemidef ↔ ∀ i, 0 ≤ 1 + c * hA.eigenvalues i := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  let D : Matrix n n ℂ := diagonal fun j ↦ ((1 + c * hA.eigenvalues j : ℝ) : ℂ)
  have hequiv : (U * D * Uᴴ).PosSemidef ↔ D.PosSemidef :=
    ⟨fun h ↦ by simpa [conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U,
      hU_left] using h.mul_mul_conjTranspose_same Uᴴ, fun h ↦ h.mul_mul_conjTranspose_same U⟩
  rw [one_add_smul_eq_eigenvectorUnitary_diagonal hA c, hequiv, posSemidef_diagonal_iff]
  exact forall_congr' fun i ↦ by norm_cast

/-- Matrix rank of `1 + c • A` in terms of nonzero shifted eigenvalues `1 + c * λ_i`. -/
theorem IsHermitian.rank_one_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    (1 + c • A).rank = Fintype.card {i // 1 + c * hA.eigenvalues i ≠ 0} := by
  rw [one_add_smul_eq_eigenvectorUnitary_diagonal hA c]
  have hU : IsUnit (hA.eigenvectorUnitary : Matrix n n ℂ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ⟨⟨_, _, Matrix.mem_unitaryGroup_iff.mp
      hA.eigenvectorUnitary.prop, Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop⟩, rfl⟩
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by simpa [det_conjTranspose] using hU.star),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU, Matrix.rank_diagonal]
  exact Fintype.card_congr ⟨fun ⟨i, hi⟩ ↦ ⟨i, fun h0 ↦ hi (by simp [h0])⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, fun h0 ↦ hi (Complex.ofReal_eq_zero.mp h0)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end MatrixHelpers

namespace PosSemidef
section RankOneSplitting
variable {n : Type*} [Fintype n]

/-- Normalized column vector `(√(Re(hᴴ W h)))⁻¹ • (W *ᵥ h)` for rank-one splitting. -/
noncomputable def rankOneVec (W : Matrix n n ℂ) (h : n → ℂ) : n → ℂ :=
  (((Real.sqrt (star h ⬝ᵥ W *ᵥ h).re)⁻¹ : ℝ) : ℂ) • (W *ᵥ h)
lemma rankOneVec_def (W : Matrix n n ℂ) (h : n → ℂ) :
    rankOneVec W h = (((Real.sqrt (star h ⬝ᵥ W *ᵥ h).re)⁻¹ : ℝ) : ℂ) • (W *ᵥ h) := rfl
@[simp, grind =] lemma rankOneVec_apply (W : Matrix n n ℂ) (h : n → ℂ) (i : n) :
    rankOneVec W h i = (((Real.sqrt (star h ⬝ᵥ W *ᵥ h).re)⁻¹ : ℝ) : ℂ) * (W *ᵥ h) i := rfl
/-- Rank-one Hermitian projector `(W h)(W h)ᴴ / Re(hᴴ W h)` induced by `W` and `h`. -/
noncomputable def rankOneProj (W : Matrix n n ℂ) (h : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec (rankOneVec W h) (star (rankOneVec W h))
lemma rankOneProj_def (W : Matrix n n ℂ) (h : n → ℂ) :
    rankOneProj W h = Matrix.vecMulVec (rankOneVec W h) (star (rankOneVec W h)) := rfl
@[simp, grind =] lemma rankOneProj_apply (W : Matrix n n ℂ) (h : n → ℂ) (i j : n) :
    rankOneProj W h i j = rankOneVec W h i * star (rankOneVec W h j) := rfl
@[simp] lemma rankOneProj_eq_zero_of_re_nonpos {W : Matrix n n ℂ} {h : n → ℂ}
    (h0 : (star h ⬝ᵥ W *ᵥ h).re ≤ 0) : rankOneProj W h = 0 := by
  ext i j; simp [rankOneProj_apply, rankOneVec_apply, Real.sqrt_eq_zero_of_nonpos h0]
/-- `Matrix.PosSemidef.rankOneProj W h` is always Hermitian. -/
theorem isHermitian_rankOneProj (W : Matrix n n ℂ) (h : n → ℂ) : (rankOneProj W h).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, rankOneProj_apply, mul_comm]
/-- `Matrix.PosSemidef.rankOneProj W h` is always positive semidefinite. -/
theorem posSemidef_rankOneProj (W : Matrix n n ℂ) (h : n → ℂ) : (rankOneProj W h).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (rankOneVec W h)
private lemma vecMulVec_self_star_mulVec (u x : n → ℂ) :
    Matrix.vecMulVec u (star u) *ᵥ x = (star u ⬝ᵥ x) • u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma star_rankOneVec_dotProduct (W : Matrix n n ℂ) (h x : n → ℂ) :
    star (rankOneVec W h) ⬝ᵥ x =
      (((Real.sqrt (star h ⬝ᵥ W *ᵥ h).re)⁻¹ : ℝ) : ℂ) * star (star x ⬝ᵥ W *ᵥ h) := by
  rw [← show star (W *ᵥ h) ⬝ᵥ x = star (star x ⬝ᵥ W *ᵥ h) from by simp [dotProduct, mul_comm],
    rankOneVec_def]
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Complex.star_def, Complex.conj_ofReal]; ring

/-- `Matrix.PosSemidef.rankOneProj W h` has matrix rank at most `1`. -/
theorem rank_rankOneProj_le_one (W : Matrix n n ℂ) (h : n → ℂ) : (rankOneProj W h).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le (rankOneVec W h) (star (rankOneVec W h))

/-- When `W` is PSD and `0 < (star h ⬝ᵥ W *ᵥ h).re`, `rankOneProj W h *ᵥ h = W *ᵥ h`. -/
theorem mulVec_rankOneProj_self {W : Matrix n n ℂ} (hW : W.PosSemidef) {h : n → ℂ}
    (hh : 0 < (star h ⬝ᵥ W *ᵥ h).re) : rankOneProj W h *ᵥ h = W *ᵥ h := by
  set a : ℝ := (star h ⬝ᵥ W *ᵥ h).re; set c : ℝ := (Real.sqrt a)⁻¹
  have hre : (a : ℂ) = star h ⬝ᵥ W *ᵥ h := Complex.ext rfl
    ((Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
      (hW.isHermitian.star_dotProduct_mulVec_comm h h)).symm
  have hcc : c * c * a = 1 := by
    dsimp [c]; rw [← mul_inv, Real.mul_self_sqrt hh.le, inv_mul_cancel₀ hh.ne']
  rw [rankOneProj_def, vecMulVec_self_star_mulVec,
    show star (rankOneVec W h) ⬝ᵥ h = (c : ℂ) * (a : ℂ) from by
      rw [star_rankOneVec_dotProduct, ← hre]; simp [c],
    show rankOneVec W h = (c : ℂ) • (W *ᵥ h) from by dsimp [rankOneVec, c, a], smul_smul,
    show ((c : ℂ) * (a : ℂ)) * (c : ℂ) = 1 from by
      rw [show ((c : ℂ) * (a : ℂ)) * (c : ℂ) = ((c * c * a : ℝ) : ℂ) from by push_cast; ring,
        hcc]; simp, one_smul]

/-- Quadratic-form preservation: `star h ⬝ᵥ (rankOneProj W h *ᵥ h) = star h ⬝ᵥ W *ᵥ h`. -/
theorem dotProduct_mulVec_rankOneProj {W : Matrix n n ℂ} (hW : W.PosSemidef) {h : n → ℂ}
    (hh : 0 < (star h ⬝ᵥ W *ᵥ h).re) :
    star h ⬝ᵥ (rankOneProj W h *ᵥ h) = star h ⬝ᵥ W *ᵥ h := by rw [mulVec_rankOneProj_self hW hh]

/-- Trace-inner preservation against `h hᴴ` whenever `0 < (star h ⬝ᵥ W *ᵥ h).re`. -/
theorem hermTraceInner_rankOneProj {W : Matrix n n ℂ} (hW : W.PosSemidef) {h : n → ℂ}
    (hh : 0 < (star h ⬝ᵥ W *ᵥ h).re) :
    hermTraceInner (rankOneProj W h) (Matrix.vecMulVec h (star h)) =
      hermTraceInner W (Matrix.vecMulVec h (star h)) := by
  rw [hermTraceInner_vecMulVec_self_star, hermTraceInner_vecMulVec_self_star,
    dotProduct_mulVec_rankOneProj hW hh]

/-- Exact rank `1` of `rankOneProj W h` when `W` is PSD and `0 < (star h ⬝ᵥ W *ᵥ h).re`. -/
theorem rank_rankOneProj_eq_one {W : Matrix n n ℂ} (hW : W.PosSemidef) {h : n → ℂ}
    (hh : 0 < (star h ⬝ᵥ W *ᵥ h).re) : (rankOneProj W h).rank = 1 := by
  refine le_antisymm (rank_rankOneProj_le_one W h) ?_; by_contra hlt
  have h0 : rankOneProj W h = 0 := Matrix.rank_eq_zero_iff.mp (Nat.lt_one_iff.mp (not_le.mp hlt))
  have hmv : rankOneProj W h *ᵥ h = 0 := by simp [h0]
  rw [mulVec_rankOneProj_self hW hh] at hmv; simp [hmv] at hh

/-- **Cauchy–Schwarz rank-one PSD splitting**: `(W - rankOneProj W h).PosSemidef`. -/
theorem posSemidef_sub_rankOneProj {W : Matrix n n ℂ} (hW : W.PosSemidef) (h : n → ℂ) :
    (W - rankOneProj W h).PosSemidef := by
  by_cases hnonpos : (star h ⬝ᵥ W *ᵥ h).re ≤ 0
  · rwa [rankOneProj_eq_zero_of_re_nonpos hnonpos, sub_zero]
  · push Not at hnonpos
    set a : ℝ := (star h ⬝ᵥ W *ᵥ h).re; set c : ℝ := (Real.sqrt a)⁻¹
    have hH : (W - rankOneProj W h).IsHermitian := hW.isHermitian.sub (isHermitian_rankOneProj W h)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
    let v : Fin 2 → (n → ℂ) := ![x, h]
    let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ star (v i) ⬝ᵥ W *ᵥ v j
    have hGH : G.IsHermitian := by
      ext i j; simp only [Matrix.conjTranspose_apply, G, Matrix.of_apply]
      simpa using hW.isHermitian.star_dotProduct_mulVec_comm (v j) (v i)
    have hG : G.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hGH fun z ↦ by
      let y : n → ℂ := z 0 • x + z 1 • h
      rw [show star z ⬝ᵥ G *ᵥ z = star y ⬝ᵥ W *ᵥ y from by
        rw [show W *ᵥ y = z 0 • (W *ᵥ x) + z 1 • (W *ᵥ h) from by
            simp [y, Matrix.mulVec_add, Matrix.mulVec_smul],
          show star y = star (z 0) • star x + star (z 1) • star h from by
            ext i; simp [y, mul_comm], add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul,
          dotProduct_smul, dotProduct_smul, dotProduct_smul]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, G, v, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, smul_eq_mul]; ring]
      exact hW.dotProduct_mulVec_nonneg y
    have hcs := hG.normSq_le 0 1
    simp only [G, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hcs
    have hre_proj :
        (star x ⬝ᵥ (rankOneProj W h *ᵥ x)).re = a⁻¹ * Complex.normSq (star x ⬝ᵥ W *ᵥ h) := by
      have hcc : c * c = a⁻¹ := by dsimp [c]; rw [← mul_inv, Real.mul_self_sqrt hnonpos.le]
      rw [rankOneProj_def, vecMulVec_self_star_mulVec, dotProduct_smul, star_rankOneVec_dotProduct,
        show star x ⬝ᵥ rankOneVec W h = (c : ℂ) * (star x ⬝ᵥ W *ᵥ h) from by
          rw [show rankOneVec W h = (c : ℂ) • (W *ᵥ h) from by dsimp [rankOneVec, c, a],
            dotProduct_smul, smul_eq_mul], smul_eq_mul]
      change (((c : ℂ) * star (star x ⬝ᵥ W *ᵥ h)) * ((c : ℂ) * (star x ⬝ᵥ W *ᵥ h))).re = _
      rw [show ((c : ℂ) * star (star x ⬝ᵥ W *ᵥ h)) * ((c : ℂ) * (star x ⬝ᵥ W *ᵥ h)) =
          ((c * c : ℝ) : ℂ) * ((star x ⬝ᵥ W *ᵥ h) * star (star x ⬝ᵥ W *ᵥ h)) from by
            push_cast; ring, Complex.star_def, Complex.mul_conj, hcc]
      push_cast; simp [Complex.ofReal_re]
    rw [← Complex.re_nonneg_iff_nonneg (hH.star_dotProduct_mulVec_comm x x),
      Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg, hre_proj,
      inv_mul_le_iff₀ hnonpos]; simpa [mul_comm] using hcs

/-- Subtracting `rankOneProj W h` annihilates `h`: `(W - rankOneProj W h) *ᵥ h = 0`. -/
theorem sub_rankOneProj_mulVec_self {W : Matrix n n ℂ} (hW : W.PosSemidef) {h : n → ℂ}
    (hh : 0 < (star h ⬝ᵥ W *ᵥ h).re) : (W - rankOneProj W h) *ᵥ h = 0 := by
  rw [Matrix.sub_mulVec, mulVec_rankOneProj_self hW hh, sub_self]

/-- Subtracting `rankOneProj W h` strictly reduces rank: `(W - rankOneProj W h).rank < W.rank`. -/
theorem rank_sub_rankOneProj_lt {W : Matrix n n ℂ} (hW : W.PosSemidef) {h : n → ℂ}
    (hh : 0 < (star h ⬝ᵥ W *ᵥ h).re) : (W - rankOneProj W h).rank < W.rank := by
  classical
  have hlt_ker := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (show
      LinearMap.ker W.mulVecLin ≤ LinearMap.ker (W - rankOneProj W h).mulVecLin from by
    intro x hx; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    have h0 : star (star x ⬝ᵥ W *ᵥ h) = 0 := by
      have hsymm : star (W *ᵥ h) ⬝ᵥ x = star h ⬝ᵥ (W *ᵥ x) := by
        calc star (W *ᵥ h) ⬝ᵥ x = star (star x ⬝ᵥ (W *ᵥ h)) := by simp [dotProduct, mul_comm]
          _ = star (star (star h ⬝ᵥ (W *ᵥ x))) := by
              congr 1; exact (hW.isHermitian.star_dotProduct_mulVec_comm h x).symm
          _ = star h ⬝ᵥ (W *ᵥ x) := star_star _
      rw [hx, dotProduct_zero] at hsymm; simpa [dotProduct, mul_comm] using hsymm
    rw [Matrix.sub_mulVec, hx, rankOneProj_def, vecMulVec_self_star_mulVec,
      star_rankOneVec_dotProduct, h0, mul_zero, zero_smul, sub_zero]) fun heq ↦
    (fun h0 ↦ by simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h0; simp [h0] at hh)
      (heq ▸ show h ∈ LinearMap.ker (W - rankOneProj W h).mulVecLin from by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact sub_rankOneProj_mulVec_self hW hh))
  have h1 := W.mulVecLin.finrank_range_add_finrank_ker
  have h2 := (W - rankOneProj W h).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at h1 h2; omega
end RankOneSplitting
end PosSemidef
end Matrix

/-! ### Canonical Separable Hermitian SDP, Duality, Attainment, and Rank Reduction -/
namespace Optimization

/-- A canonical separable complex Hermitian semidefinite program over blocks `k : κ` of sizes
`N k × N k` with linear inequality constraints indexed by `m : μ`. -/
@[ext] structure SeparableHermitianSDP (κ μ : Type*) (N : κ → Type*) where
  /-- Cost matrices `C k` for each block `k : κ`. -/
  cost : ∀ k, Matrix (N k) (N k) ℂ
  /-- Constraint matrices `A m k` for constraint `m : μ` and block `k : κ`. -/
  constraint : μ → ∀ k, Matrix (N k) (N k) ℂ
  /-- Right-hand side bounds `b m` for each constraint `m : μ`. -/
  rhs : μ → ℝ

namespace SeparableHermitianSDP
section Basic
variable {κ μ : Type*} {N : κ → Type*}

/-- Predicate asserting that every cost and constraint matrix of `P` is Hermitian. -/
def IsHermitian (P : SeparableHermitianSDP κ μ N) : Prop :=
  (∀ k : κ, (P.cost k).IsHermitian) ∧ (∀ (m : μ) (k : κ), (P.constraint m k).IsHermitian)
lemma isHermitian_def (P : SeparableHermitianSDP κ μ N) : P.IsHermitian = ((∀ k : κ,
    (P.cost k).IsHermitian) ∧ (∀ (m : μ) (k : κ), (P.constraint m k).IsHermitian)) := rfl
@[simp, grind =] lemma isHermitian_iff {P : SeparableHermitianSDP κ μ N} : P.IsHermitian ↔
    (∀ k : κ, (P.cost k).IsHermitian) ∧ (∀ (m : μ) (k : κ), (P.constraint m k).IsHermitian) := .rfl
/-- Bundled Hermitian cost matrices in `∀ k, Matrix.HermFrobenius (N k)`. -/
def costHerm (P : SeparableHermitianSDP κ μ N) (hP : P.IsHermitian) (k : κ) :
    Matrix.HermFrobenius (N k) := Matrix.HermFrobenius.ofIsHermitian (P.cost k) (hP.1 k)
/-- Bundled right-hand side vector in `EuclideanSpace ℝ μ`. -/
def rhsVec (P : SeparableHermitianSDP κ μ N) : EuclideanSpace ℝ μ := WithLp.toLp 2 P.rhs
end Basic

section PrimalDefs
variable {κ μ : Type*} {N : κ → Type*} [Fintype κ] [∀ k, Fintype (N k)]

/-- Primal objective value $\sum_{k \in \kappa} \mathrm{Re}\,\mathrm{tr}(C_k W_k)$. -/
def primalObjective (P : SeparableHermitianSDP κ μ N) (W : ∀ k, Matrix (N k) (N k) ℂ) : ℝ :=
  ∑ k : κ, Matrix.hermTraceInner (P.cost k) (W k)
lemma primalObjective_def (P : SeparableHermitianSDP κ μ N) (W : ∀ k, Matrix (N k) (N k) ℂ) :
    P.primalObjective W = ∑ k : κ, Matrix.hermTraceInner (P.cost k) (W k) := rfl
@[simp, grind =] lemma primalObjective_zero (P : SeparableHermitianSDP κ μ N) :
    P.primalObjective 0 = 0 := by simp [primalObjective_def]
@[simp, grind =] lemma primalObjective_add (P : SeparableHermitianSDP κ μ N)
    (W₁ W₂ : ∀ k, Matrix (N k) (N k) ℂ) : P.primalObjective (W₁ + W₂) =
      P.primalObjective W₁ + P.primalObjective W₂ := by
  simp [primalObjective_def, Finset.sum_add_distrib]
@[simp, grind =] lemma primalObjective_sub (P : SeparableHermitianSDP κ μ N)
    (W₁ W₂ : ∀ k, Matrix (N k) (N k) ℂ) : P.primalObjective (W₁ - W₂) =
      P.primalObjective W₁ - P.primalObjective W₂ := by
  simp [primalObjective_def, Finset.sum_sub_distrib]
@[simp, grind =] lemma primalObjective_smul (P : SeparableHermitianSDP κ μ N) (r : ℝ)
    (W : ∀ k, Matrix (N k) (N k) ℂ) : P.primalObjective (r • W) = r * P.primalObjective W := by
  simp [primalObjective_def, Finset.mul_sum]
/-- Primal feasibility of `W` for `P`. -/
def IsPrimalFeasible (P : SeparableHermitianSDP κ μ N) (W : ∀ k, Matrix (N k) (N k) ℂ) : Prop :=
  (∀ k : κ, (W k).PosSemidef) ∧
    (∀ m : μ, P.rhs m ≤ ∑ k : κ, Matrix.hermTraceInner (P.constraint m k) (W k))
lemma isPrimalFeasible_def (P : SeparableHermitianSDP κ μ N) (W : ∀ k, Matrix (N k) (N k) ℂ) :
    P.IsPrimalFeasible W = ((∀ k : κ, (W k).PosSemidef) ∧
      (∀ m : μ, P.rhs m ≤ ∑ k : κ, Matrix.hermTraceInner (P.constraint m k) (W k))) := rfl
@[simp, grind =] lemma isPrimalFeasible_iff {P : SeparableHermitianSDP κ μ N}
    {W : ∀ k, Matrix (N k) (N k) ℂ} : P.IsPrimalFeasible W ↔ (∀ k : κ, (W k).PosSemidef) ∧
      (∀ m : μ, P.rhs m ≤ ∑ k : κ, Matrix.hermTraceInner (P.constraint m k) (W k)) := .rfl
/-- Strict primal feasibility (primal Slater condition) of `W` for `P`. -/
def IsStrictlyPrimalFeasible (P : SeparableHermitianSDP κ μ N)
    (W : ∀ k, Matrix (N k) (N k) ℂ) : Prop := (∀ k : κ, (W k).PosDef) ∧
  (∀ m : μ, P.rhs m < ∑ k : κ, Matrix.hermTraceInner (P.constraint m k) (W k))
lemma isStrictlyPrimalFeasible_def (P : SeparableHermitianSDP κ μ N)
    (W : ∀ k, Matrix (N k) (N k) ℂ) : P.IsStrictlyPrimalFeasible W = ((∀ k : κ, (W k).PosDef) ∧
      (∀ m : μ, P.rhs m < ∑ k : κ, Matrix.hermTraceInner (P.constraint m k) (W k))) := rfl
@[simp, grind =] lemma isStrictlyPrimalFeasible_iff {P : SeparableHermitianSDP κ μ N}
    {W : ∀ k, Matrix (N k) (N k) ℂ} : P.IsStrictlyPrimalFeasible W ↔ (∀ k : κ, (W k).PosDef) ∧
      (∀ m : μ, P.rhs m < ∑ k : κ, Matrix.hermTraceInner (P.constraint m k) (W k)) := .rfl
theorem IsStrictlyPrimalFeasible.isPrimalFeasible {P : SeparableHermitianSDP κ μ N}
    {W : ∀ k, Matrix (N k) (N k) ℂ} (hW : P.IsStrictlyPrimalFeasible W) :
    P.IsPrimalFeasible W := ⟨fun k ↦ (hW.1 k).posSemidef, fun m ↦ (hW.2 m).le⟩
/-- Primal optimality of `W` for `P`. -/
def IsPrimalOptimal (P : SeparableHermitianSDP κ μ N) (W : ∀ k, Matrix (N k) (N k) ℂ) : Prop :=
  P.IsPrimalFeasible W ∧ ∀ W' : ∀ k, Matrix (N k) (N k) ℂ,
    P.IsPrimalFeasible W' → P.primalObjective W ≤ P.primalObjective W'
lemma isPrimalOptimal_def (P : SeparableHermitianSDP κ μ N) (W : ∀ k, Matrix (N k) (N k) ℂ) :
    P.IsPrimalOptimal W = (P.IsPrimalFeasible W ∧ ∀ W' : ∀ k, Matrix (N k) (N k) ℂ,
      P.IsPrimalFeasible W' → P.primalObjective W ≤ P.primalObjective W') := rfl
@[simp, grind =] lemma isPrimalOptimal_iff {P : SeparableHermitianSDP κ μ N}
    {W : ∀ k, Matrix (N k) (N k) ℂ} : P.IsPrimalOptimal W ↔ P.IsPrimalFeasible W ∧
      ∀ W' : ∀ k, Matrix (N k) (N k) ℂ, P.IsPrimalFeasible W' →
        P.primalObjective W ≤ P.primalObjective W' := .rfl
/-- Set of primal objective values attained by primal feasible matrix tuples. -/
def primalObjectiveSet (P : SeparableHermitianSDP κ μ N) : Set ℝ :=
  P.primalObjective '' {W : ∀ k, Matrix (N k) (N k) ℂ | P.IsPrimalFeasible W}
lemma primalObjectiveSet_def (P : SeparableHermitianSDP κ μ N) : P.primalObjectiveSet =
    P.primalObjective '' {W : ∀ k, Matrix (N k) (N k) ℂ | P.IsPrimalFeasible W} := rfl
/-- Primal optimal value in `EReal`. -/
noncomputable def primalOptVal (P : SeparableHermitianSDP κ μ N) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) '' P.primalObjectiveSet)
lemma primalOptVal_def (P : SeparableHermitianSDP κ μ N) :
    P.primalOptVal = sInf ((fun r : ℝ ↦ (r : EReal)) '' P.primalObjectiveSet) := rfl
/-- Real primal optimal value `sInf P.primalObjectiveSet`. -/
noncomputable def primalValue (P : SeparableHermitianSDP κ μ N) : ℝ := sInf P.primalObjectiveSet
lemma primalValue_def (P : SeparableHermitianSDP κ μ N) :
    P.primalValue = sInf P.primalObjectiveSet := rfl
end PrimalDefs

section DualDefs
variable {κ μ : Type*} {N : κ → Type*} [Fintype μ]

/-- Dual objective value $\sum_{m \in \mu} b_m y_m$. -/
def dualObjective (P : SeparableHermitianSDP κ μ N) (y : μ → ℝ) : ℝ := ∑ m : μ, P.rhs m * y m
lemma dualObjective_def (P : SeparableHermitianSDP κ μ N) (y : μ → ℝ) :
    P.dualObjective y = ∑ m : μ, P.rhs m * y m := rfl
@[simp, grind =] lemma dualObjective_zero (P : SeparableHermitianSDP κ μ N) :
    P.dualObjective 0 = 0 := by simp [dualObjective_def]
@[simp, grind =] lemma dualObjective_add (P : SeparableHermitianSDP κ μ N) (y₁ y₂ : μ → ℝ) :
    P.dualObjective (y₁ + y₂) = P.dualObjective y₁ + P.dualObjective y₂ := by
  simp [dualObjective_def, mul_add, Finset.sum_add_distrib]
@[simp, grind =] lemma dualObjective_smul (P : SeparableHermitianSDP κ μ N) (r : ℝ) (y : μ → ℝ) :
    P.dualObjective (r • y) = r * P.dualObjective y := by
  simp only [dualObjective_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring
/-- Dual slack matrix $C_k - \sum_{m \in \mu} y_m A_{m, k}$ on block `k`. -/
noncomputable def dualSlack (P : SeparableHermitianSDP κ μ N) (y : μ → ℝ) (k : κ) :
    Matrix (N k) (N k) ℂ := P.cost k - ∑ m : μ, y m • P.constraint m k
lemma dualSlack_def (P : SeparableHermitianSDP κ μ N) (y : μ → ℝ) (k : κ) :
    P.dualSlack y k = P.cost k - ∑ m : μ, y m • P.constraint m k := rfl
@[simp, grind =] lemma dualSlack_zero (P : SeparableHermitianSDP κ μ N) (k : κ) :
    P.dualSlack 0 k = P.cost k := by simp [dualSlack_def]
/-- Dual feasibility of `y : μ → ℝ` for `P`. -/
def IsDualFeasible (P : SeparableHermitianSDP κ μ N) (y : μ → ℝ) : Prop :=
  (∀ m : μ, 0 ≤ y m) ∧ (∀ k : κ, (P.dualSlack y k).PosSemidef)
lemma isDualFeasible_def (P : SeparableHermitianSDP κ μ N) (y : μ → ℝ) :
    P.IsDualFeasible y = ((∀ m : μ, 0 ≤ y m) ∧ (∀ k : κ, (P.dualSlack y k).PosSemidef)) := rfl
@[simp, grind =] lemma isDualFeasible_iff {P : SeparableHermitianSDP κ μ N} {y : μ → ℝ} :
    P.IsDualFeasible y ↔ (∀ m : μ, 0 ≤ y m) ∧ (∀ k : κ, (P.dualSlack y k).PosSemidef) := .rfl
/-- Strict dual feasibility (dual Slater point) of `y : μ → ℝ` for `P`. -/
def IsStrictlyDualFeasible (P : SeparableHermitianSDP κ μ N) (y : μ → ℝ) : Prop :=
  (∀ m : μ, 0 < y m) ∧ (∀ k : κ, (P.dualSlack y k).PosDef)
lemma isStrictlyDualFeasible_def (P : SeparableHermitianSDP κ μ N) (y : μ → ℝ) :
    P.IsStrictlyDualFeasible y =
      ((∀ m : μ, 0 < y m) ∧ (∀ k : κ, (P.dualSlack y k).PosDef)) := rfl
@[simp, grind =] lemma isStrictlyDualFeasible_iff {P : SeparableHermitianSDP κ μ N} {y : μ → ℝ} :
    P.IsStrictlyDualFeasible y ↔ (∀ m : μ, 0 < y m) ∧ (∀ k : κ, (P.dualSlack y k).PosDef) := .rfl
theorem IsStrictlyDualFeasible.isDualFeasible {P : SeparableHermitianSDP κ μ N} {y : μ → ℝ}
    (hy : P.IsStrictlyDualFeasible y) : P.IsDualFeasible y :=
  ⟨fun m ↦ (hy.1 m).le, fun k ↦ (hy.2 k).posSemidef⟩
/-- Dual optimality of `y : μ → ℝ` for `P`. -/
def IsDualOptimal (P : SeparableHermitianSDP κ μ N) (y : μ → ℝ) : Prop :=
  P.IsDualFeasible y ∧ ∀ y' : μ → ℝ, P.IsDualFeasible y' → P.dualObjective y' ≤ P.dualObjective y
lemma isDualOptimal_def (P : SeparableHermitianSDP κ μ N) (y : μ → ℝ) : P.IsDualOptimal y =
    (P.IsDualFeasible y ∧ ∀ y' : μ → ℝ, P.IsDualFeasible y' →
      P.dualObjective y' ≤ P.dualObjective y) := rfl
@[simp, grind =] lemma isDualOptimal_iff {P : SeparableHermitianSDP κ μ N} {y : μ → ℝ} :
    P.IsDualOptimal y ↔ P.IsDualFeasible y ∧
      ∀ y' : μ → ℝ, P.IsDualFeasible y' → P.dualObjective y' ≤ P.dualObjective y := .rfl
/-- Set of dual objective values over all dual feasible vectors. -/
def dualObjectiveSet (P : SeparableHermitianSDP κ μ N) : Set ℝ :=
  P.dualObjective '' {y : μ → ℝ | P.IsDualFeasible y}
lemma dualObjectiveSet_def (P : SeparableHermitianSDP κ μ N) :
    P.dualObjectiveSet = P.dualObjective '' {y : μ → ℝ | P.IsDualFeasible y} := rfl
/-- Dual optimal value in `EReal`. -/
noncomputable def dualOptVal (P : SeparableHermitianSDP κ μ N) : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) '' P.dualObjectiveSet)
lemma dualOptVal_def (P : SeparableHermitianSDP κ μ N) :
    P.dualOptVal = sSup ((fun r : ℝ ↦ (r : EReal)) '' P.dualObjectiveSet) := rfl
/-- Real dual optimal value `sSup P.dualObjectiveSet`. -/
noncomputable def dualValue (P : SeparableHermitianSDP κ μ N) : ℝ := sSup P.dualObjectiveSet
lemma dualValue_def (P : SeparableHermitianSDP κ μ N) :
    P.dualValue = sSup P.dualObjectiveSet := rfl

end DualDefs

section WeakDuality
variable {κ μ : Type*} {N : κ → Type*} [Fintype κ] [Fintype μ] [∀ k, Fintype (N k)]

/-- Exact primal–dual gap identity for `SeparableHermitianSDP`. -/
theorem primalObjective_sub_dualObjective (P : SeparableHermitianSDP κ μ N)
    (W : ∀ k, Matrix (N k) (N k) ℂ) (y : μ → ℝ) :
    P.primalObjective W - P.dualObjective y =
      (∑ k : κ, Matrix.hermTraceInner (P.dualSlack y k) (W k)) +
        ∑ m : μ, y m * ((∑ k : κ, Matrix.hermTraceInner (P.constraint m k) (W k)) - P.rhs m) := by
  simp only [primalObjective_def, dualObjective_def, dualSlack_def, Matrix.hermTraceInner_sub_left,
    Matrix.hermTraceInner_sum_left, Matrix.hermTraceInner_smul_left, Finset.sum_sub_distrib,
    mul_sub, Finset.mul_sum]; rw [Finset.sum_comm, show ∑ m : μ, y m * P.rhs m =
      ∑ m : μ, P.rhs m * y m from Finset.sum_congr rfl fun m _ ↦ mul_comm _ _]; linarith
/-- Pointwise weak duality for `SeparableHermitianSDP`. -/
theorem weak_duality {P : SeparableHermitianSDP κ μ N} {W : ∀ k, Matrix (N k) (N k) ℂ} {y : μ → ℝ}
    (hW : P.IsPrimalFeasible W) (hy : P.IsDualFeasible y) :
    P.dualObjective y ≤ P.primalObjective W := by
  rw [← sub_nonneg, P.primalObjective_sub_dualObjective W y]
  exact add_nonneg (Finset.sum_nonneg fun k _ ↦ (hy.2 k).hermTraceInner_nonneg (hW.1 k))
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hy.1 m) (sub_nonneg.mpr (hW.2 m)))
/-- Any dual feasible vector lower-bounds `P.primalObjectiveSet`. -/
theorem bddBelow_primalObjectiveSet {P : SeparableHermitianSDP κ μ N} {y : μ → ℝ}
    (hy : P.IsDualFeasible y) : BddBelow P.primalObjectiveSet :=
  ⟨P.dualObjective y, by rintro _ ⟨W, hW, rfl⟩; exact weak_duality hW hy⟩
/-- Any primal feasible matrix tuple upper-bounds `P.dualObjectiveSet`. -/
theorem bddAbove_dualObjectiveSet {P : SeparableHermitianSDP κ μ N}
    {W : ∀ k, Matrix (N k) (N k) ℂ} (hW : P.IsPrimalFeasible W) : BddAbove P.dualObjectiveSet :=
  ⟨P.primalObjective W, by rintro _ ⟨y, hy, rfl⟩; exact weak_duality hW hy⟩
/-- Complementary slackness optimality certificate for `SeparableHermitianSDP`. -/
theorem isPrimalOptimal_and_isDualOptimal_of_eq {P : SeparableHermitianSDP κ μ N}
    {W : ∀ k, Matrix (N k) (N k) ℂ} {y : μ → ℝ} (hW : P.IsPrimalFeasible W)
    (hy : P.IsDualFeasible y) (heq : P.primalObjective W = P.dualObjective y) :
    P.IsPrimalOptimal W ∧ P.IsDualOptimal y :=
  ⟨⟨hW, fun _ hW' ↦ heq ▸ weak_duality hW' hy⟩, ⟨hy, fun _ hy' ↦ heq.symm ▸ weak_duality hW hy'⟩⟩

end WeakDuality

section ConicEmbedding
variable {κ μ : Type*} {N : κ → Type*}

/-- Finite-dimensionality of `PiLp 2 fun k ↦ Matrix.HermFrobenius (N k)`. -/
lemma finiteDimensional_piHermFrobenius [Finite κ] (N : κ → Type*) [∀ k, Finite (N k)] :
    FiniteDimensional ℝ (PiLp 2 fun k : κ ↦ Matrix.HermFrobenius (N k)) :=
  let _ := Fintype.ofFinite κ; let _ := fun k ↦ Fintype.ofFinite (N k)
  FiniteDimensional.of_injective
    (PiLp.continuousLinearEquiv 2 ℝ fun k : κ ↦ Matrix.HermFrobenius (N k)).toLinearMap
    (PiLp.continuousLinearEquiv 2 ℝ fun k : κ ↦ Matrix.HermFrobenius (N k)).injective
/-- Completeness of `PiLp 2 fun k ↦ Matrix.HermFrobenius (N k)`. -/
lemma completeSpace_piHermFrobenius [Finite κ] (N : κ → Type*) [∀ k, Fintype (N k)] :
    CompleteSpace (PiLp 2 fun k : κ ↦ Matrix.HermFrobenius (N k)) := by
  let _ := Fintype.ofFinite κ; have := finiteDimensional_piHermFrobenius N
  exact FiniteDimensional.completeSpace ℝ _
/-- Product ambient space for the conic formulation of `SeparableHermitianSDP` with slacks. -/
abbrev ConicSpace (κ μ : Type*) (N : κ → Type*) : Type _ :=
  WithLp 2 ((PiLp 2 fun k : κ ↦ Matrix.HermFrobenius (N k)) × EuclideanSpace ℝ μ)
/-- Finite-dimensionality of `ConicSpace κ μ N`. -/
lemma finiteDimensional_conicSpace [Finite κ] [Finite μ] (N : κ → Type*) [∀ k, Finite (N k)] :
    FiniteDimensional ℝ (ConicSpace κ μ N) := by
  let _ := Fintype.ofFinite κ; let _ := Fintype.ofFinite μ
  have := finiteDimensional_piHermFrobenius N
  exact FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℝ
    ((PiLp 2 fun k : κ ↦ Matrix.HermFrobenius (N k)) × EuclideanSpace ℝ μ)).toLinearMap
    (WithLp.equiv 2 _).injective

/-- Proper cone of `(W, s) : ConicSpace κ μ N` with each `W k` PSD and `s m ≥ 0`. -/
noncomputable def conicCone (κ μ : Type*) (N : κ → Type*) [Fintype κ] [Fintype μ]
    [∀ k, Fintype (N k)] : ProperCone ℝ (ConicSpace κ μ N) where
  carrier := {x | (∀ k : κ, (x.ofLp.1.ofLp k).toMatrix.PosSemidef) ∧ (∀ m : μ, 0 ≤ x.ofLp.2.ofLp m)}
  add_mem' {x y} hx hy := ⟨fun k ↦ by
      change (x.ofLp.1.ofLp k + y.ofLp.1.ofLp k).toMatrix.PosSemidef
      rw [map_add]; exact (hx.1 k).add (hy.1 k), fun m ↦ add_nonneg (hx.2 m) (hy.2 m)⟩
  zero_mem' := ⟨fun k ↦ by
      change (0 : Matrix.HermFrobenius (N k)).toMatrix.PosSemidef
      rw [map_zero]; exact Matrix.PosSemidef.zero, fun _ ↦ le_rfl⟩
  smul_mem' c {x} hx := ⟨fun k ↦ by
      change ((c : ℝ) • x.ofLp.1.ofLp k).toMatrix.PosSemidef
      rw [map_smul]; exact (hx.1 k).smul c.val_nonneg, fun m ↦ mul_nonneg c.val_nonneg (hx.2 m)⟩
  isClosed' := by
    have := completeSpace_piHermFrobenius N
    have := finiteDimensional_conicSpace (κ := κ) (μ := μ) N
    let f₁ (k : κ) : ConicSpace κ μ N →ₗ[ℝ] Matrix.HermFrobenius (N k) :=
      { toFun x := x.ofLp.1.ofLp k, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    let f₂ (m : μ) : ConicSpace κ μ N →ₗ[ℝ] ℝ :=
      { toFun x := x.ofLp.2.ofLp m, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    rw [show {x : ConicSpace κ μ N | (∀ k, (x.ofLp.1.ofLp k).toMatrix.PosSemidef) ∧
        (∀ m, 0 ≤ x.ofLp.2.ofLp m)} =
        (⋂ k : κ, {x | (f₁ k x).toMatrix.PosSemidef}) ∩ (⋂ m : μ, {x | 0 ≤ f₂ m x}) from by
      ext x; simp [f₁, f₂]]
    exact (isClosed_iInter fun k ↦ isClosed_setOfPred_posSemidef.preimage
      (Matrix.HermFrobenius.continuous_toMatrix.comp
        (LinearMap.continuous_of_finiteDimensional (f₁ k)))).inter
      (isClosed_iInter fun m ↦ isClosed_Ici.preimage
        (LinearMap.continuous_of_finiteDimensional (f₂ m)))

lemma conicCone_def (κ μ : Type*) (N : κ → Type*) [Fintype κ] [Fintype μ] [∀ k, Fintype (N k)] :
    (conicCone κ μ N : Set (ConicSpace κ μ N)) =
      {x | (∀ k : κ, (x.ofLp.1.ofLp k).toMatrix.PosSemidef) ∧ (∀ m : μ, 0 ≤ x.ofLp.2.ofLp m)} := rfl

variable [Fintype κ] [Fintype μ] [∀ k, Fintype (N k)]

@[simp, grind =] lemma mem_conicCone_iff {x : ConicSpace κ μ N} : x ∈ conicCone κ μ N ↔
    (∀ k : κ, (x.ofLp.1.ofLp k).toMatrix.PosSemidef) ∧ (∀ m : μ, 0 ≤ x.ofLp.2.ofLp m) := .rfl

private noncomputable def conicSingleBlock [DecidableEq κ] (k : κ)
    (B : Matrix.HermFrobenius (N k)) : ConicSpace κ μ N := WithLp.toLp 2 (PiLp.single 2 k B, 0)
private noncomputable def conicSingleSlack [DecidableEq μ] (m : μ) : ConicSpace κ μ N :=
  WithLp.toLp 2 (0, EuclideanSpace.single m (1 : ℝ))

private lemma conicSingleBlock_mem [DecidableEq κ] {k : κ} {B : Matrix.HermFrobenius (N k)}
    (hB : B ∈ ProperCone.hermPsdCone (N k)) : conicSingleBlock (μ := μ) k B ∈ conicCone κ μ N :=
  ⟨fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simpa [conicSingleBlock] using hB
    · simp [conicSingleBlock, Pi.single_eq_of_ne hjk, Matrix.PosSemidef.zero],
    fun _ ↦ by simp [conicSingleBlock]⟩

private lemma inner_conicSingleBlock [DecidableEq κ] (k : κ)
    (B : Matrix.HermFrobenius (N k)) (y : ConicSpace κ μ N) :
    inner ℝ (conicSingleBlock (μ := μ) k B) y = inner ℝ B (y.ofLp.1.ofLp k) := by
  rw [conicSingleBlock, WithLp.prod_inner_apply, inner_zero_left, add_zero, PiLp.inner_apply,
    Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private lemma conicSingleSlack_mem [DecidableEq μ] (m : μ) :
    conicSingleSlack (κ := κ) (N := N) m ∈ conicCone κ μ N :=
  ⟨fun _ ↦ by simp [conicSingleSlack, Matrix.PosSemidef.zero],
    fun j ↦ by by_cases hjm : j = m <;> simp [conicSingleSlack, hjm]⟩

private lemma inner_conicSingleSlack [DecidableEq μ] (m : μ) (y : ConicSpace κ μ N) :
    inner ℝ (conicSingleSlack (κ := κ) (N := N) m) y = y.ofLp.2.ofLp m := by
  rw [conicSingleSlack, WithLp.prod_inner_apply, inner_zero_left, zero_add, PiLp.inner_apply,
    Finset.sum_eq_single m]
  · simp [RCLike.inner_apply]
  · intro j _ hjm; simp [hjm]
  · intro hm; exact False.elim (hm (Finset.mem_univ m))

@[simp] theorem innerDual_conicCone :
    ProperCone.innerDual (conicCone κ μ N : Set (ConicSpace κ μ N)) = conicCone κ μ N := by
  classical
  ext y; rw [ProperCone.mem_innerDual, mem_conicCone_iff]
  refine ⟨fun h ↦ ⟨fun k ↦ ?_, fun m ↦ ?_⟩, fun ⟨hy1, hy2⟩ x hx ↦ ?_⟩
  · rw [← ProperCone.mem_hermPsdCone_iff, ← ProperCone.innerDual_hermPsdCone (N k),
      ProperCone.mem_innerDual]
    intro B hB; rw [← inner_conicSingleBlock (μ := μ) k B y]; exact h (conicSingleBlock_mem hB)
  · rw [← inner_conicSingleSlack (κ := κ) (N := N) m y]; exact h (conicSingleSlack_mem m)
  · change 0 ≤ inner ℝ x y; rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    exact add_nonneg (Finset.sum_nonneg fun k _ ↦
        ProperCone.inner_nonneg_of_mem_hermPsdCone (hx.1 k) (hy1 k))
      (Finset.sum_nonneg fun m _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; exact mul_nonneg (hy2 m) (hx.2 m))

@[simp] theorem mem_interior_conicCone_iff {x : ConicSpace κ μ N} :
    x ∈ interior (conicCone κ μ N : Set (ConicSpace κ μ N)) ↔
      (∀ k : κ, (x.ofLp.1.ofLp k).toMatrix.PosDef) ∧ (∀ m : μ, 0 < x.ofLp.2.ofLp m) := by
  classical
  have := finiteDimensional_conicSpace (κ := κ) (μ := μ) N
  rw [ProperCone.mem_interior_iff_forall_innerDual_pos, innerDual_conicCone]
  refine ⟨fun h ↦ ⟨fun k ↦ ?_, fun m ↦ ?_⟩, fun ⟨hx1, hx2⟩ y hy hy0 ↦ ?_⟩
  · rw [← ProperCone.mem_interior_hermPsdCone_iff, ProperCone.mem_interior_iff_forall_innerDual_pos,
      ProperCone.innerDual_hermPsdCone]
    intro B hB hB0
    have hpos := h _ (conicSingleBlock_mem hB) (fun h0 ↦ hB0 <| by
      simpa [conicSingleBlock] using congrArg (fun z : ConicSpace κ μ N ↦ z.ofLp.1.ofLp k) h0)
    rwa [real_inner_comm, inner_conicSingleBlock, real_inner_comm] at hpos
  · have hpos := h _ (conicSingleSlack_mem m) (fun h0 ↦ by
      have hm := congrArg (fun z : ConicSpace κ μ N ↦ z.ofLp.2.ofLp m) h0
      simp [conicSingleSlack] at hm)
    rwa [real_inner_comm, inner_conicSingleSlack] at hpos
  · change 0 < inner ℝ x y; rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    have ht1 (k : κ) : 0 ≤ inner ℝ (x.ofLp.1.ofLp k) (y.ofLp.1.ofLp k) :=
      ProperCone.inner_nonneg_of_mem_hermPsdCone (hx1 k).posSemidef (hy.1 k)
    have ht2 (m : μ) : 0 ≤ inner ℝ (x.ofLp.2.ofLp m) (y.ofLp.2.ofLp m) := by
      simp only [RCLike.inner_apply, conj_trivial]; exact mul_nonneg (hy.2 m) (hx2 m).le
    rcases (by by_contra! hall; exact hy0 ((WithLp.equiv 2 _).injective (Prod.ext
        ((WithLp.equiv 2 _).injective (funext fun k ↦ hall.1 k))
        ((WithLp.equiv 2 _).injective (funext fun m ↦ hall.2 m)))) :
        (∃ k : κ, y.ofLp.1.ofLp k ≠ 0) ∨ (∃ m : μ, y.ofLp.2.ofLp m ≠ 0)) with
      ⟨k₀, hk₀⟩ | ⟨m₀, hm₀⟩
    · exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun k _ ↦ ht1 k)
        ⟨k₀, Finset.mem_univ k₀, ProperCone.inner_pos_of_mem_interior_of_mem_innerDual
          (ProperCone.mem_interior_hermPsdCone_iff.mpr (hx1 k₀))
          (by simpa [ProperCone.innerDual_hermPsdCone] using hy.1 k₀) hk₀⟩)
        (Finset.sum_nonneg fun m _ ↦ ht2 m)
    · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦ ht1 k)
        (Finset.sum_pos' (fun m _ ↦ ht2 m) ⟨m₀, Finset.mem_univ m₀, by
          simp only [RCLike.inner_apply, conj_trivial]
          exact mul_pos (lt_of_le_of_ne (hy.2 m₀) hm₀.symm) (hx2 m₀)⟩)

/-- Continuous `ℝ`-linear primal constraint-and-slack operator. -/
noncomputable def conicMap (P : SeparableHermitianSDP κ μ N) :
    ConicSpace κ μ N →L[ℝ] EuclideanSpace ℝ μ :=
  have := finiteDimensional_conicSpace (κ := κ) (μ := μ) N
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun m : μ ↦
        (∑ k : κ, Matrix.hermTraceInner (P.constraint m k) (x.ofLp.1.ofLp k).toMatrix) -
          x.ofLp.2.ofLp m
      map_add' _ _ := by ext m; simp [Matrix.hermTraceInner_add_right, Finset.sum_add_distrib]; ring
      map_smul' r x := by
        ext m; simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
          smul_eq_mul, map_smul, Matrix.hermTraceInner_smul_right, RingHom.id_apply]
        rw [← Finset.mul_sum]; ring }

@[simp, grind =] lemma conicMap_apply (P : SeparableHermitianSDP κ μ N)
    (x : ConicSpace κ μ N) (m : μ) : (P.conicMap x).ofLp m =
    (∑ k : κ, Matrix.hermTraceInner (P.constraint m k) (x.ofLp.1.ofLp k).toMatrix) -
      x.ofLp.2.ofLp m := rfl

/-- Continuous `ℝ`-linear dual adjoint operator `EuclideanSpace ℝ μ →L[ℝ] ConicSpace κ μ N`. -/
noncomputable def conicDualAdjoint (P : SeparableHermitianSDP κ μ N) (hP : P.IsHermitian) :
    EuclideanSpace ℝ μ →L[ℝ] ConicSpace κ μ N :=
  LinearMap.toContinuousLinearMap
    { toFun y := WithLp.toLp 2 (WithLp.toLp 2 fun k : κ ↦ ∑ m : μ, y.ofLp m •
        Matrix.HermFrobenius.ofIsHermitian (P.constraint m k) (hP.2 m k), -y)
      map_add' _ _ := by
        apply (WithLp.equiv 2 _).injective; apply Prod.ext
        · ext k; simp [add_smul, Finset.sum_add_distrib]
        · ext m; simp; abel
      map_smul' _ _ := by
        apply (WithLp.equiv 2 _).injective; apply Prod.ext
        · ext k; simp [mul_smul, Finset.smul_sum]
        · ext m; simp }

/-- Bundled conic cost vector `(costHerm, 0) : ConicSpace κ μ N`. -/
noncomputable def conicCost (P : SeparableHermitianSDP κ μ N) (hP : P.IsHermitian) :
    ConicSpace κ μ N := WithLp.toLp 2 (WithLp.toLp 2 (P.costHerm hP), 0)

lemma conicMap_adjoint_eq (P : SeparableHermitianSDP κ μ N) (hP : P.IsHermitian)
    [CompleteSpace (PiLp 2 fun k : κ ↦ Matrix.HermFrobenius (N k))] :
    P.conicMap.adjoint = P.conicDualAdjoint hP := by
  apply ContinuousLinearMap.ext; intro y; apply ext_inner_left ℝ; intro x
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, WithLp.prod_inner_apply,
    PiLp.inner_apply, PiLp.inner_apply]
  have h1 : (∑ m : μ, inner ℝ ((P.conicMap x).ofLp m) (y.ofLp m)) = (∑ k : κ, ∑ m : μ, y.ofLp m *
      Matrix.hermTraceInner (P.constraint m k) (x.ofLp.1.ofLp k).toMatrix) -
      ∑ m : μ, x.ofLp.2.ofLp m * y.ofLp m := by
    simp only [conicMap_apply, RCLike.inner_apply, conj_trivial, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]; rw [Finset.sum_comm]
    exact congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun m _ ↦ mul_comm _ _)
  have h2 : (∑ k : κ, inner ℝ (x.ofLp.1.ofLp k) ((P.conicDualAdjoint hP y).ofLp.1.ofLp k)) +
      ∑ m : μ, inner ℝ (x.ofLp.2.ofLp m) ((P.conicDualAdjoint hP y).ofLp.2.ofLp m) =
      (∑ k : κ, ∑ m : μ, y.ofLp m * Matrix.hermTraceInner (P.constraint m k)
        (x.ofLp.1.ofLp k).toMatrix) - ∑ m : μ, x.ofLp.2.ofLp m * y.ofLp m := by
    rw [show ∑ m : μ, inner ℝ (x.ofLp.2.ofLp m) ((P.conicDualAdjoint hP y).ofLp.2.ofLp m) =
        -(∑ m : μ, x.ofLp.2.ofLp m * y.ofLp m) from by
      simp_rw [show ∀ m : μ, (P.conicDualAdjoint hP y).ofLp.2.ofLp m = -y.ofLp m from fun _ ↦ rfl,
        RCLike.inner_apply, conj_trivial, neg_mul, Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _, ← sub_eq_add_neg]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change inner ℝ (x.ofLp.1.ofLp k) (∑ m : μ,
        y.ofLp m • Matrix.HermFrobenius.ofIsHermitian (P.constraint m k) (hP.2 m k)) = _
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, map_sum, ← Matrix.hermTraceInner_def,
      Matrix.hermTraceInner_sum_right]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.hermTraceInner_smul_right,
        Matrix.hermTraceInner_comm (x.ofLp.1.ofLp k).toMatrix (P.constraint m k)]
  rw [h1, h2]

private lemma inner_conicCost_eq (P : SeparableHermitianSDP κ μ N) (hP : P.IsHermitian)
    (x : ConicSpace κ μ N) :
    inner ℝ (P.conicCost hP) x = P.primalObjective (fun k ↦ (x.ofLp.1.ofLp k).toMatrix) := by
  rw [conicCost, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, add_zero,
    PiLp.inner_apply, primalObjective_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [WithLp.ofLp_toLp, Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Matrix.hermTraceInner_def,
    costHerm, Matrix.HermFrobenius.toMatrix_ofIsHermitian]

omit [Fintype κ] [∀ k, Fintype (N k)] in
private lemma inner_rhsVec_eq (P : SeparableHermitianSDP κ μ N) (y : EuclideanSpace ℝ μ) :
    inner ℝ P.rhsVec y = P.dualObjective y.ofLp := by
  rw [PiLp.inner_apply, dualObjective_def]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [rhsVec, RCLike.inner_apply, mul_comm]

private lemma mem_conicDualFeasible_iff (P : SeparableHermitianSDP κ μ N) (hP : P.IsHermitian)
    [CompleteSpace (PiLp 2 fun k : κ ↦ Matrix.HermFrobenius (N k))] (y : EuclideanSpace ℝ μ) :
    y ∈ (conicCone κ μ N).dualFeasible P.conicMap (P.conicCost hP) ↔ P.IsDualFeasible y.ofLp := by
  rw [ProperCone.mem_dualFeasible_iff, innerDual_conicCone, mem_conicCone_iff,
    conicMap_adjoint_eq P hP, isDualFeasible_iff, and_comm (a := ∀ m : μ, 0 ≤ y.ofLp m)]
  refine and_congr (forall_congr' fun k ↦ ?_) (forall_congr' fun m ↦ ?_)
  · rw [show ((P.conicCost hP - P.conicDualAdjoint hP y).ofLp.1.ofLp k).toMatrix =
        P.dualSlack y.ofLp k from by
      change (Matrix.HermFrobenius.ofIsHermitian (P.cost k) (hP.1 k) - ∑ m : μ, y.ofLp m •
          Matrix.HermFrobenius.ofIsHermitian (P.constraint m k) (hP.2 m k)).toMatrix = _
      simp [dualSlack_def]]
  · change 0 ≤ 0 - (-y.ofLp m) ↔ 0 ≤ y.ofLp m; simp

private noncomputable def conicLift (P : SeparableHermitianSDP κ μ N)
    (W : ∀ k, Matrix (N k) (N k) ℂ) (hW : ∀ k, (W k).IsHermitian) : ConicSpace κ μ N :=
  WithLp.toLp 2 (WithLp.toLp 2 fun k ↦ Matrix.HermFrobenius.ofIsHermitian (W k) (hW k),
    WithLp.toLp 2 fun m ↦ (∑ k : κ, Matrix.hermTraceInner (P.constraint m k) (W k)) - P.rhs m)

private lemma primalOptVal_eq_cone (P : SeparableHermitianSDP κ μ N) (hP : P.IsHermitian) :
    P.primalOptVal = (conicCone κ μ N).primalOptVal P.conicMap P.rhsVec (P.conicCost hP) := by
  rw [primalOptVal_def, ProperCone.primalOptVal_def]; congr 1; ext v; constructor
  · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
    exact ⟨P.conicLift W (fun k ↦ (hW.1 k).isHermitian),
      ⟨⟨fun k ↦ hW.1 k, fun m ↦ sub_nonneg.mpr (hW.2 m)⟩, by
        ext m; simp [conicLift, conicMap_apply, rhsVec]⟩,
      congrArg ((↑) : ℝ → EReal) (inner_conicCost_eq P hP _)⟩
  · rintro ⟨x, ⟨hxcone, hxeq⟩, rfl⟩; rw [mem_conicCone_iff] at hxcone
    refine ⟨P.primalObjective (fun k ↦ (x.ofLp.1.ofLp k).toMatrix),
      ⟨fun k ↦ (x.ofLp.1.ofLp k).toMatrix, ⟨hxcone.1, fun m ↦ ?_⟩, rfl⟩,
      congrArg ((↑) : ℝ → EReal) (inner_conicCost_eq P hP x).symm⟩
    have hm := congrArg (fun z : EuclideanSpace ℝ μ ↦ z.ofLp m) hxeq
    simp only [conicMap_apply, rhsVec, WithLp.ofLp_toLp] at hm; linarith [hxcone.2 m]

private lemma dualOptVal_eq_cone (P : SeparableHermitianSDP κ μ N) (hP : P.IsHermitian)
    [CompleteSpace (PiLp 2 fun k : κ ↦ Matrix.HermFrobenius (N k))] :
    P.dualOptVal = (conicCone κ μ N).dualOptVal P.conicMap P.rhsVec (P.conicCost hP) := by
  rw [dualOptVal_def, ProperCone.dualOptVal_def]; congr 1; ext v; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨WithLp.toLp 2 y, (mem_conicDualFeasible_iff P hP _).mpr hy,
      congrArg ((↑) : ℝ → EReal) (inner_rhsVec_eq P (WithLp.toLp 2 y))⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨P.dualObjective y.ofLp, ⟨y.ofLp, (mem_conicDualFeasible_iff P hP y).mp hy, rfl⟩,
      congrArg ((↑) : ℝ → EReal) (inner_rhsVec_eq P y).symm⟩

private lemma hasPrimalSlater_of_isStrictlyPrimalFeasible (P : SeparableHermitianSDP κ μ N)
    {W₀ : ∀ k, Matrix (N k) (N k) ℂ} (hW₀ : P.IsStrictlyPrimalFeasible W₀) :
    (conicCone κ μ N).HasPrimalSlater P.conicMap P.rhsVec :=
  ⟨P.conicLift W₀ (fun k ↦ (hW₀.1 k).isHermitian), mem_interior_conicCone_iff.mpr
    ⟨fun k ↦ hW₀.1 k, fun m ↦ sub_pos.mpr (hW₀.2 m)⟩,
    by ext m; simp [conicLift, conicMap_apply, rhsVec]⟩

/-- **Primal Slater strong duality in `EReal`** for `SeparableHermitianSDP`. -/
theorem dualOptVal_eq_primalOptVal_of_primalSlater {P : SeparableHermitianSDP κ μ N}
    (hP : P.IsHermitian) {W₀ : ∀ k, Matrix (N k) (N k) ℂ}
    (hW₀ : P.IsStrictlyPrimalFeasible W₀) : P.dualOptVal = P.primalOptVal := by
  have := completeSpace_piHermFrobenius N
  rw [dualOptVal_eq_cone P hP, primalOptVal_eq_cone P hP]
  exact (hasPrimalSlater_of_isStrictlyPrimalFeasible P hW₀).dualOptVal_eq_primalOptVal

/-- **Primal Slater dual attainment in `EReal`** for `SeparableHermitianSDP`. -/
theorem exists_isDualOptimal_of_primalSlater {P : SeparableHermitianSDP κ μ N}
    (hP : P.IsHermitian) {W₀ : ∀ k, Matrix (N k) (N k) ℂ}
    (hW₀ : P.IsStrictlyPrimalFeasible W₀) {y₀ : μ → ℝ} (hy₀ : P.IsDualFeasible y₀) :
    ∃ y : μ → ℝ, P.IsDualOptimal y ∧ (P.dualObjective y : EReal) = P.primalOptVal := by
  have := completeSpace_piHermFrobenius N
  have hS := hasPrimalSlater_of_isStrictlyPrimalFeasible P hW₀
  obtain ⟨y, hyOpt, hyEq⟩ := hS.exists_isDualOptimal_of_dualFeasible_nonempty
    ⟨WithLp.toLp 2 y₀, (mem_conicDualFeasible_iff P hP _).mpr hy₀⟩
  refine ⟨y.ofLp, ⟨(mem_conicDualFeasible_iff P hP y).mp hyOpt.1, fun y' hy' ↦ ?_⟩, ?_⟩
  · have hle := hyOpt.2 (WithLp.toLp 2 y') ((mem_conicDualFeasible_iff P hP _).mpr hy')
    rwa [inner_rhsVec_eq, inner_rhsVec_eq, WithLp.ofLp_toLp] at hle
  · rw [primalOptVal_eq_cone P hP, ← hyEq, inner_rhsVec_eq]

/-- **Real-valued primal Slater strong duality and dual attainment** for `SeparableHermitianSDP`. -/
theorem dualValue_eq_primalValue_of_primalSlater {P : SeparableHermitianSDP κ μ N}
    (hP : P.IsHermitian) {W₀ : ∀ k, Matrix (N k) (N k) ℂ}
    (hW₀ : P.IsStrictlyPrimalFeasible W₀) {y₀ : μ → ℝ} (hy₀ : P.IsDualFeasible y₀) :
    P.dualValue = P.primalValue ∧
      ∃ y : μ → ℝ, P.IsDualOptimal y ∧ P.dualObjective y = P.primalValue := by
  obtain ⟨y, hyOpt, hyEq⟩ := exists_isDualOptimal_of_primalSlater hP hW₀ hy₀
  have hpVal : P.primalValue = P.dualObjective y := by
    refine le_antisymm ?_ (le_csInf ⟨P.primalObjective W₀, W₀, hW₀.isPrimalFeasible, rfl⟩
      (by rintro _ ⟨W', hW', rfl⟩; exact weak_duality hW' hyOpt.1))
    by_contra hlt; push Not at hlt
    have hle : (P.primalValue : EReal) ≤ P.primalOptVal := le_sInf <| by
      rintro _ ⟨_, ⟨W', hW', rfl⟩, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (csInf_le (bddBelow_primalObjectiveSet hyOpt.1) ⟨W', hW', rfl⟩)
    rw [← hyEq, EReal.coe_le_coe_iff] at hle; linarith
  have hdVal : P.dualValue = P.dualObjective y :=
    le_antisymm (csSup_le ⟨P.dualObjective y₀, y₀, hy₀, rfl⟩
        (by rintro _ ⟨y', hy', rfl⟩; exact hyOpt.2 y' hy'))
      (le_csSup (bddAbove_dualObjectiveSet hW₀.isPrimalFeasible) ⟨y, hyOpt.1, rfl⟩)
  exact ⟨hdVal.trans hpVal.symm, y, hyOpt, hpVal.symm⟩

end ConicEmbedding

section PrimalAttainment
variable {κ μ : Type*} {N : κ → Type*} [Fintype κ] [∀ k, Fintype (N k)]

/-- **Primal optimal attainment for positive-definite costs**. -/
theorem exists_isPrimalOptimal_of_feasible_of_posDef_cost {P : SeparableHermitianSDP κ μ N}
    (hP : P.IsHermitian) (hC : ∀ k : κ, (P.cost k).PosDef)
    {W₀ : ∀ k, Matrix (N k) (N k) ℂ} (hW₀ : P.IsPrimalFeasible W₀) :
    ∃ W : ∀ k, Matrix (N k) (N k) ℂ, P.IsPrimalOptimal W := by
  have := finiteDimensional_piHermFrobenius N
  let c : PiLp 2 fun k : κ ↦ Matrix.HermFrobenius (N k) := WithLp.toLp 2 (P.costHerm hP)
  have hc_pos : ∀ y ∈ ProperCone.innerDual
      (ProperCone.piHermPsdCone N : Set (PiLp 2 fun k : κ ↦ Matrix.HermFrobenius (N k))),
      y ≠ 0 → 0 < inner ℝ c y := ProperCone.mem_interior_iff_forall_innerDual_pos.mp
        (ProperCone.mem_interior_piHermPsdCone_iff.mpr hC)
  obtain ⟨δ, hδ, hbound⟩ := ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos hc_pos
  rw [ProperCone.innerDual_piHermPsdCone] at hbound
  have hinner_eq (X : PiLp 2 fun k : κ ↦ Matrix.HermFrobenius (N k)) :
      inner ℝ c X = P.primalObjective (fun k ↦ (X.ofLp k).toMatrix) := by
    rw [PiLp.inner_apply, primalObjective_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Matrix.hermTraceInner_def]; rfl
  let Φ (m : μ) : (PiLp 2 fun k : κ ↦ Matrix.HermFrobenius (N k)) →ₗ[ℝ] ℝ :=
    { toFun X := ∑ k : κ, Matrix.hermTraceInner (P.constraint m k) (X.ofLp k).toMatrix
      map_add' _ _ := by simp [Matrix.hermTraceInner_add_right, Finset.sum_add_distrib]
      map_smul' _ _ := by simp [Matrix.hermTraceInner_smul_right, Finset.mul_sum] }
  let S : Set (PiLp 2 fun k : κ ↦ Matrix.HermFrobenius (N k)) :=
    (ProperCone.piHermPsdCone N : Set _) ∩ (⋂ m : μ, {X | P.rhs m ≤ Φ m X}) ∩
      {X | inner ℝ c X ≤ P.primalObjective W₀}
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded
    (((ProperCone.piHermPsdCone N).isClosed.inter (isClosed_iInter fun m ↦ isClosed_Ici.preimage
      (LinearMap.continuous_of_finiteDimensional (Φ m)))).inter
      (isClosed_Iic.preimage (innerSL ℝ c).continuous))
    (isBounded_iff_forall_norm_le.mpr ⟨δ⁻¹ * P.primalObjective W₀, fun X hX ↦
      (le_inv_mul_iff₀ hδ).mpr ((hbound X hX.1.1).trans hX.2)⟩)
  let bundle (W : ∀ k, Matrix (N k) (N k) ℂ) (hW : P.IsPrimalFeasible W) :
      PiLp 2 fun k : κ ↦ Matrix.HermFrobenius (N k) :=
    WithLp.toLp 2 fun k ↦ Matrix.HermFrobenius.ofIsHermitian (W k) (hW.1 k).isHermitian
  have hX₀_mem : bundle W₀ hW₀ ∈ S :=
    ⟨⟨ProperCone.mem_piHermPsdCone_iff.mpr hW₀.1, Set.mem_iInter.mpr fun m ↦ hW₀.2 m⟩,
      by rw [Set.mem_ofPred_eq, hinner_eq]; rfl⟩
  obtain ⟨Xstar, hXs_mem, hXs_min⟩ := hS_compact.exists_isMinOn ⟨bundle W₀ hW₀, hX₀_mem⟩
    (innerSL ℝ c).continuous.continuousOn
  refine ⟨fun k ↦ (Xstar.ofLp k).toMatrix,
    ⟨ProperCone.mem_piHermPsdCone_iff.mp hXs_mem.1.1, fun m ↦ Set.mem_iInter.mp hXs_mem.1.2 m⟩,
    fun W' hW' ↦ ?_⟩
  rw [← hinner_eq Xstar]
  by_cases hle : P.primalObjective W' ≤ P.primalObjective W₀
  · have hX'_mem : bundle W' hW' ∈ S :=
      ⟨⟨ProperCone.mem_piHermPsdCone_iff.mpr hW'.1, Set.mem_iInter.mpr fun m ↦ hW'.2 m⟩,
        by rw [Set.mem_ofPred_eq, hinner_eq]; exact hle⟩
    simpa [hinner_eq, bundle] using hXs_min hX'_mem
  · push Not at hle; exact (hXs_min hX₀_mem).trans (by
      change inner ℝ c (bundle W₀ hW₀) ≤ _; rw [hinner_eq]; exact hle.le)

private lemma hermTraceInner_isometry_comp {n m : Type*} [Fintype n] [Fintype m]
    (U : Matrix n m ℂ) (M : Matrix m m ℂ) (W : Matrix n n ℂ) :
    Matrix.hermTraceInner (U * M * Uᴴ) W = Matrix.hermTraceInner M (Uᴴ * W * U) := by
  rw [Matrix.hermTraceInner_def, Matrix.hermTraceInner_def]; congr 1
  calc (U * M * Uᴴ * W).trace = (U * (M * Uᴴ * W)).trace := by simp only [Matrix.mul_assoc]
    _ = (M * Uᴴ * W * U).trace := Matrix.trace_mul_comm _ _
    _ = (M * (Uᴴ * W * U)).trace := by simp only [Matrix.mul_assoc]

private lemma hermTraceInner_isometry_lift {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (U : Matrix n m ℂ) (hU : Uᴴ * U = 1) (M V : Matrix m m ℂ) :
    Matrix.hermTraceInner (U * M * Uᴴ) (U * V * Uᴴ) = Matrix.hermTraceInner M V := by
  rw [hermTraceInner_isometry_comp, show Uᴴ * (U * V * Uᴴ) * U =
    (Uᴴ * U) * V * (Uᴴ * U) by simp only [Matrix.mul_assoc], hU, Matrix.one_mul, Matrix.mul_one]

private lemma posSemidef_ker_block_compression {n : Type*} [Fintype n]
    {C : Matrix n n ℂ} (hC : C.PosSemidef) {A : μ → Matrix n n ℂ}
    (hA : ∀ m : μ, (A m).IsHermitian ∧ LinearMap.ker C.mulVecLin ≤ LinearMap.ker (A m).mulVecLin) :
    ∃ (r : ℕ) (U : Matrix n (Fin r) ℂ), Uᴴ * U = 1 ∧ (Uᴴ * C * U).PosDef ∧
      C = U * (Uᴴ * C * U) * Uᴴ ∧
      (∀ m : μ, (Uᴴ * A m * U).IsHermitian ∧ A m = U * (Uᴴ * A m * U) * Uᴴ) := by
  classical
  let ev : n → ℝ := hC.isHermitian.eigenvalues
  let B : Matrix n n ℂ := hC.isHermitian.eigenvectorUnitary
  let ePos := Fintype.equivFin {i : n // 0 < ev i}; let r := Fintype.card {i : n // 0 < ev i}
  let emb (q : Fin r) : n := (ePos.symm q).val
  have hemb_inj : Function.Injective emb := fun q₁ q₂ h ↦ ePos.symm.injective (Subtype.ext h)
  let U : Matrix n (Fin r) ℂ := Matrix.of fun i q ↦ B i (emb q)
  have hB_left : Bᴴ * B = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hC.isHermitian.eigenvectorUnitary.prop
  have hB_right : B * Bᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hC.isHermitian.eigenvectorUnitary.prop
  have hdiag : Uᴴ * C * U = Matrix.diagonal fun q : Fin r ↦ (ev (emb q) : ℂ) := by
    have hspec := hC.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
    calc Uᴴ * C * U = (Uᴴ * B) * Matrix.diagonal (RCLike.ofReal ∘ ev) * (Bᴴ * U) := by
          have := congrArg (fun M ↦ Uᴴ * M * U) hspec
          have hst : star (hC.isHermitian.eigenvectorUnitary : Matrix n n ℂ) = Bᴴ := rfl
          simpa [B, ev, hst, Matrix.mul_assoc] using this
      _ = Matrix.diagonal fun q : Fin r ↦ (ev (emb q) : ℂ) := by
          rw [show Uᴴ * B = Matrix.of fun (q : Fin r) (i : n) ↦ if emb q = i then 1 else 0 from by
              ext q i; simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
                using congrFun (congrFun hB_left (emb q)) i,
            show Bᴴ * U = Matrix.of fun (i : n) (q : Fin r) ↦ if i = emb q then 1 else 0 from by
              ext i q; simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
                using congrFun (congrFun hB_left i) (emb q)]
          ext q₁ q₂; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, mul_ite,
            mul_zero, ite_mul, zero_mul, one_mul, mul_one, Function.comp_apply]
          rw [Finset.sum_eq_single (emb q₁)]
          · by_cases hq : q₁ = q₂ <;> simp [hq, hemb_inj.ne]
          · intro i _ hi; simp [hi.symm]
          · intro habs; exact False.elim (habs (Finset.mem_univ _))
  have hM_fac (M : Matrix n n ℂ) (hMh : M.IsHermitian)
      (hMker : LinearMap.ker C.mulVecLin ≤ LinearMap.ker M.mulVecLin) :
      M = U * (Uᴴ * M * U) * Uᴴ := by
    let Q : Matrix n n ℂ := U * Uᴴ
    have hMR : M * (1 - Q) = 0 := by
      have hR_sum (t s : n) : (1 - Q) t s =
          ∑ x ∈ Finset.univ with ¬ 0 < ev x, B t x * star (B s x) := by
        have h1 : (1 : Matrix n n ℂ) t s = ∑ x : n, B t x * star (B s x) := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
            (congrFun (congrFun hB_right t) s).symm
        have hQ : Q t s = ∑ x ∈ Finset.univ with 0 < ev x, B t x * star (B s x) := by
          simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply]
          rw [show (∑ q : Fin r, B t (emb q) * star (B s (emb q))) =
              ∑ p : {x : n // 0 < ev x}, B t p.val * star (B s p.val) from by
            dsimp only [emb]
            exact Equiv.sum_comp ePos.symm fun p : {x : n // 0 < ev x} ↦
              B t p.val * star (B s p.val)]
          exact (Finset.sum_subtype (Finset.univ.filter fun x ↦ 0 < ev x)
            (fun _ ↦ by simp) (fun x ↦ B t x * star (B s x))).symm
        simp only [Matrix.sub_apply, h1, hQ]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 < ev x)]; ring
      ext a b; simp only [Matrix.mul_apply, hR_sum, Finset.mul_sum, Matrix.zero_apply]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      have hBx_ker : ⇑(hC.isHermitian.eigenvectorBasis x) ∈ LinearMap.ker C.mulVecLin := by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
          hC.isHermitian.mulVec_eigenvectorBasis]
        rw [show hC.isHermitian.eigenvalues x = 0 from le_antisymm hx (hC.eigenvalues_nonneg x),
          zero_smul]
      rw [show (∑ t : n, M a t * (B t x * star (B b x))) =
          (∑ t : n, M a t * B t x) * star (B b x) from by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ ↦ by ring,
        show (∑ t : n, M a t * B t x) = 0 from by
          simpa [B, Matrix.mulVec, dotProduct, Matrix.IsHermitian.eigenvectorUnitary_apply] using
            congrFun (hMker hBx_ker) a, zero_mul]
    have hMQ : M * Q = M := by
      have h1 : M * Q + M * (1 - Q) = M := by rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
      rwa [hMR, add_zero] at h1
    have hQM : Q * M = M := by
      calc Q * M = (M * Q)ᴴ := by
            rw [Matrix.conjTranspose_mul,
              show Q.IsHermitian from by simp [Q, Matrix.IsHermitian, Matrix.conjTranspose_mul],
              hMh.eq]
        _ = M := by rw [hMQ, hMh.eq]
    calc M = Q * (M * Q) := by rw [hMQ, hQM]
      _ = U * (Uᴴ * M * U) * Uᴴ := by simp only [Q, Matrix.mul_assoc]
  refine ⟨r, U, by ext q₁ q₂; simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, hemb_inj.eq_iff] using congrFun (congrFun hB_left (emb q₁)) (emb q₂),
    by rw [hdiag, Matrix.posDef_diagonal_iff]; exact fun q ↦ by simpa using (ePos.symm q).property,
    hM_fac C hC.isHermitian le_rfl, fun m ↦ ⟨?_, hM_fac _ (hA m).1 (hA m).2⟩⟩
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (hA m).1.eq, Matrix.mul_assoc]

private lemma exists_isPrimalOptimal_of_isometry_compression
    {P : SeparableHermitianSDP κ μ N} {I : κ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] (U : ∀ k, Matrix (N k) (I k) ℂ) (hU : ∀ k, (U k)ᴴ * U k = 1)
    (hC_pd : ∀ k, ((U k)ᴴ * P.cost k * U k).PosDef)
    (hC_fac : ∀ k, P.cost k = U k * ((U k)ᴴ * P.cost k * U k) * (U k)ᴴ)
    (hA_fac : ∀ m k, P.constraint m k = U k * ((U k)ᴴ * P.constraint m k * U k) * (U k)ᴴ)
    (hPsub : ∀ m k, ((U k)ᴴ * P.constraint m k * U k).IsHermitian)
    {W₀ : ∀ k, Matrix (N k) (N k) ℂ} (hW₀ : P.IsPrimalFeasible W₀) :
    ∃ W : ∀ k, Matrix (N k) (N k) ℂ, P.IsPrimalOptimal W := by
  let Psub : SeparableHermitianSDP κ μ I :=
    { cost := fun k ↦ (U k)ᴴ * P.cost k * U k
      constraint := fun m k ↦ (U k)ᴴ * P.constraint m k * U k, rhs := P.rhs }
  let comp (W : ∀ k, Matrix (N k) (N k) ℂ) (k : κ) : Matrix (I k) (I k) ℂ := (U k)ᴴ * W k * U k
  have hcomp_feas {W : ∀ k, Matrix (N k) (N k) ℂ} (hW : P.IsPrimalFeasible W) :
      Psub.IsPrimalFeasible (comp W) :=
    ⟨fun k ↦ by simpa [comp, Matrix.conjTranspose_conjTranspose] using
        (hW.1 k).mul_mul_conjTranspose_same (U k)ᴴ,
      fun m ↦ (hW.2 m).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
        conv_lhs => rw [hA_fac m k]; exact hermTraceInner_isometry_comp (U k) _ (W k))⟩
  obtain ⟨Vstar, hVstar_opt⟩ := exists_isPrimalOptimal_of_feasible_of_posDef_cost
    ⟨fun k ↦ (hC_pd k).isHermitian, hPsub⟩ hC_pd (hcomp_feas hW₀)
  let Wstar : ∀ k, Matrix (N k) (N k) ℂ := fun k ↦ U k * Vstar k * (U k)ᴴ
  refine ⟨Wstar, ⟨fun k ↦ (hVstar_opt.1.1 k).mul_mul_conjTranspose_same (U k), fun m ↦
    (hVstar_opt.1.2 m).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [Wstar]; conv_rhs => rw [hA_fac m k]
      exact (hermTraceInner_isometry_lift (U k) (hU k) _ (Vstar k)).symm)⟩, fun W' hW' ↦ ?_⟩
  rw [show P.primalObjective Wstar = Psub.primalObjective Vstar from
      Finset.sum_congr rfl (fun k _ ↦ by
        dsimp only [Wstar]; conv_lhs => rw [hC_fac k]
        exact hermTraceInner_isometry_lift (U k) (hU k) _ (Vstar k)),
    ← show Psub.primalObjective (comp W') = P.primalObjective W' from
      Finset.sum_congr rfl (fun k _ ↦ by
        dsimp only [comp]; conv_rhs => rw [hC_fac k]
        exact (hermTraceInner_isometry_comp (U k) _ (W' k)).symm)]
  exact hVstar_opt.2 (comp W') (hcomp_feas hW')

/-- **Primal optimal attainment for kernel-compatible positive semidefinite costs**. -/
theorem exists_isPrimalOptimal_of_feasible_of_posSemidef_ker {P : SeparableHermitianSDP κ μ N}
    (hP : P.IsHermitian) (hC : ∀ k : κ, (P.cost k).PosSemidef)
    (hker : ∀ (m : μ) (k : κ),
      LinearMap.ker (P.cost k).mulVecLin ≤ LinearMap.ker (P.constraint m k).mulVecLin)
    {W₀ : ∀ k, Matrix (N k) (N k) ℂ} (hW₀ : P.IsPrimalFeasible W₀) :
    ∃ W : ∀ k, Matrix (N k) (N k) ℂ, P.IsPrimalOptimal W := by
  have hcomp (k : κ) := posSemidef_ker_block_compression (hC k) (fun m ↦ ⟨hP.2 m k, hker m k⟩)
  exact exists_isPrimalOptimal_of_isometry_compression (I := fun k ↦ Fin (hcomp k).choose)
    (fun k ↦ (hcomp k).choose_spec.choose) (fun k ↦ (hcomp k).choose_spec.choose_spec.1)
    (fun k ↦ (hcomp k).choose_spec.choose_spec.2.1)
    (fun k ↦ (hcomp k).choose_spec.choose_spec.2.2.1)
    (fun m k ↦ ((hcomp k).choose_spec.choose_spec.2.2.2 m).2)
    (fun m k ↦ ((hcomp k).choose_spec.choose_spec.2.2.2 m).1) hW₀

end PrimalAttainment

section RankReduction
variable {κ μ : Type*} {N : κ → Type*} [Fintype κ] [Fintype μ] [∀ k, Fintype (N k)]

private lemma exists_max_abs_on_finite {ι : Type*} [Finite ι] (f : ι → ℝ)
    (hf : ∃ i, f i ≠ 0) : ∃ (M : ℝ) (i₁ : ι), 0 < M ∧ |f i₁| = M ∧ ∀ i, |f i| ≤ M := by
  classical
  let _ := Fintype.ofFinite ι; obtain ⟨i₀, hi₀⟩ := hf
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_sup' (⟨i₀, Finset.mem_univ i₀⟩ : Finset.univ.Nonempty)
    (fun i ↦ |f i|)
  exact ⟨|f i₁|, i₁, lt_of_lt_of_le (abs_pos.mpr hi₀) (hi₁ ▸ Finset.le_sup' (fun i ↦ |f i|)
    (Finset.mem_univ i₀)), rfl, fun i ↦ hi₁ ▸ Finset.le_sup' (fun j ↦ |f j|) (Finset.mem_univ i)⟩

private lemma exists_nonzero_ker_herm_block (A : μ → ∀ k, Matrix (N k) (N k) ℂ)
    {r : κ → ℕ} (U : ∀ k, Matrix (N k) (Fin (r k)) ℂ)
    (hgt : Fintype.card μ < ∑ k : κ, r k ^ 2) :
    ∃ Δ : ∀ k : κ, Matrix.HermFrobenius (Fin (r k)),
      (∀ m : μ, ∑ k : κ, Matrix.hermTraceInner (A m k) (U k * (Δ k).toMatrix * (U k)ᴴ) = 0) ∧
      Δ ≠ 0 := by
  let L : (∀ k : κ, Matrix.HermFrobenius (Fin (r k))) →ₗ[ℝ] (μ → ℝ) :=
    { toFun Δ m := ∑ k : κ, Matrix.hermTraceInner (A m k) (U k * (Δ k).toMatrix * (U k)ᴴ)
      map_add' _ _ := by
        ext m; simp [map_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' _ _ := by
        ext m; simp [map_smul, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective L := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Matrix.HermFrobenius.finrank_pi_eq_sum_card_sq, Module.finrank_fintype_fun_eq_card] at hle
    simp only [Fintype.card_fin] at hle; omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj; push Not at hnot_inj
  obtain ⟨Δ, hΔ_ker, hΔ_ne⟩ := hnot_inj; exact ⟨Δ, fun m ↦ congr_fun hΔ_ker m, hΔ_ne⟩

private lemma rank_reduction_step_given_factor {P : SeparableHermitianSDP κ μ N}
    {W : ∀ k, Matrix (N k) (N k) ℂ} (hW : P.IsPrimalOptimal W)
    {r : κ → ℕ} (hr : ∀ k : κ, (W k).rank = r k)
    (U : ∀ k, Matrix (N k) (Fin (r k)) ℂ) (hU : ∀ k, W k = U k * (U k)ᴴ)
    (hgt : Fintype.card μ < ∑ k : κ, r k ^ 2) :
    ∃ W' : ∀ k, Matrix (N k) (N k) ℂ, P.IsPrimalOptimal W' ∧
      (∀ k : κ, (W' k).rank ≤ (W k).rank) ∧ (∑ k : κ, (W' k).rank) < ∑ k : κ, (W k).rank := by
  classical
  obtain ⟨Δ, hΔ_ker, hΔ_ne⟩ := exists_nonzero_ker_herm_block P.constraint U hgt
  obtain ⟨M, ⟨k₁, i₁⟩, hM_pos, hk₁, hM_bound⟩ := exists_max_abs_on_finite
    (fun p : Σ k : κ, Fin (r k) ↦ (Δ p.1).isHermitian_toMatrix.eigenvalues p.2) (by
      by_contra! hall; apply hΔ_ne; ext k i j
      rw [show (Δ k).toMatrix = 0 from (Δ k).isHermitian_toMatrix.eigenvalues_eq_zero_iff.mp
        (funext fun q ↦ hall ⟨k, q⟩)]; rfl)
  let t₀ : ℝ := if 0 ≤ (Δ k₁).isHermitian_toMatrix.eigenvalues i₁ then -M⁻¹ else M⁻¹
  let W_of (t : ℝ) (k : κ) : Matrix (N k) (N k) ℂ := U k * (1 + t • (Δ k).toMatrix) * (U k)ᴴ
  have hW_split (t : ℝ) (k : κ) : W_of t k = W k + t • (U k * (Δ k).toMatrix * (U k)ᴴ) := by
    dsimp [W_of]; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU k,
      Matrix.mul_smul, Matrix.smul_mul]
  have hW_feas_of (t : ℝ) (ht : |t| ≤ M⁻¹) : P.IsPrimalFeasible (W_of t) := by
    refine ⟨fun k ↦ Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ (U k), fun m ↦ ?_⟩
    · rw [(Δ k).isHermitian_toMatrix.posSemidef_one_add_smul_iff]; intro i
      have hmul : |t * (Δ k).isHermitian_toMatrix.eigenvalues i| ≤ 1 := by
        rw [abs_mul]; calc |t| * |(Δ k).isHermitian_toMatrix.eigenvalues i|
            ≤ M⁻¹ * M := mul_le_mul ht (hM_bound ⟨k, i⟩) (abs_nonneg _) (inv_nonneg.mpr hM_pos.le)
          _ = 1 := inv_mul_cancel₀ hM_pos.ne'
      linarith [(abs_le.mp hmul).1]
    · rw [show (∑ k : κ, Matrix.hermTraceInner (P.constraint m k) (W_of t k)) =
          (∑ k : κ, Matrix.hermTraceInner (P.constraint m k) (W k)) +
            t * ∑ k : κ, Matrix.hermTraceInner (P.constraint m k)
              (U k * (Δ k).toMatrix * (U k)ᴴ) from by
        simp_rw [hW_split, Matrix.hermTraceInner_add_right, Matrix.hermTraceInner_smul_right,
          Finset.sum_add_distrib, ← Finset.mul_sum], hΔ_ker m, mul_zero, add_zero]; exact hW.1.2 m
  let objΔ : ℝ := ∑ k : κ, Matrix.hermTraceInner (P.cost k) (U k * (Δ k).toMatrix * (U k)ᴴ)
  have hobj_of (t : ℝ) : P.primalObjective (W_of t) = P.primalObjective W + t * objΔ := by
    simp only [SeparableHermitianSDP.primalObjective_def, hW_split, objΔ,
      Matrix.hermTraceInner_add_right, Matrix.hermTraceInner_smul_right, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hobjΔ_zero : objΔ = 0 := by
    have hle1 := hW.2 _ (hW_feas_of M⁻¹ (by rw [abs_of_pos (inv_pos.mpr hM_pos)]))
    have hle2 := hW.2 _ (hW_feas_of (-M⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.mpr hM_pos)]))
    rw [hobj_of] at hle1 hle2; nlinarith [inv_pos.mpr hM_pos]
  have hrank_le (k : κ) : (W_of t₀ k).rank ≤ (W k).rank :=
    (Matrix.rank_mul_le_left _ _).trans <| (Matrix.rank_mul_le_right _ _).trans <|
      (1 + t₀ • (Δ k).toMatrix).rank_le_card_width.trans_eq
        ((Fintype.card_fin (r k)).trans (hr k).symm)
  have hzero_eig : 1 + t₀ * (Δ k₁).isHermitian_toMatrix.eigenvalues i₁ = 0 := by
    dsimp [t₀]; split_ifs with hsign
    · rw [abs_of_nonneg hsign] at hk₁; rw [hk₁, neg_mul, inv_mul_cancel₀ hM_pos.ne', add_neg_cancel]
    · push Not at hsign; rw [abs_of_neg hsign] at hk₁
      rw [show (Δ k₁).isHermitian_toMatrix.eigenvalues i₁ = -M from by linarith,
        mul_neg, inv_mul_cancel₀ hM_pos.ne', add_neg_cancel]
  exact ⟨W_of t₀, ⟨hW_feas_of t₀ (by
        dsimp [t₀]; split_ifs <;> simp [abs_of_pos (inv_pos.mpr hM_pos)]),
      fun W'' hW'' ↦ by rw [hobj_of, hobjΔ_zero, mul_zero, add_zero]; exact hW.2 W'' hW''⟩,
    hrank_le, Finset.sum_lt_sum (fun k _ ↦ hrank_le k) ⟨k₁, Finset.mem_univ k₁, by
      calc (W_of t₀ k₁).rank ≤ (1 + t₀ • (Δ k₁).toMatrix).rank :=
            (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
        _ = Fintype.card
              {i : Fin (r k₁) // 1 + t₀ * (Δ k₁).isHermitian_toMatrix.eigenvalues i ≠ 0} :=
            (Δ k₁).isHermitian_toMatrix.rank_one_add_smul t₀
        _ < Fintype.card (Fin (r k₁)) := by
            rw [Fintype.card_subtype]; exact Finset.card_lt_card
              ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
                ⟨i₁, Finset.mem_univ i₁, by simp [hzero_eig]⟩)
        _ = (W k₁).rank := (Fintype.card_fin (r k₁)).trans (hr k₁).symm⟩⟩

/-- **Huang–Palomar Rank Reduction Theorem**: any primal optimal solution `W` of `P` (with no
Slater condition) reduces to a primal optimal `W'` with `(W' k).rank ≤ (W k).rank` and
`∑ k : κ, (W' k).rank ^ 2 ≤ Fintype.card μ`. -/
theorem exists_isPrimalOptimal_sum_rank_sq_le {P : SeparableHermitianSDP κ μ N}
    {W : ∀ k, Matrix (N k) (N k) ℂ} (hW : P.IsPrimalOptimal W) :
    ∃ W' : ∀ k, Matrix (N k) (N k) ℂ, P.IsPrimalOptimal W' ∧
      (∀ k : κ, (W' k).rank ≤ (W k).rank) ∧ ∑ k : κ, (W' k).rank ^ 2 ≤ Fintype.card μ := by
  suffices h : ∀ s : ℕ, ∀ W₀ : ∀ k, Matrix (N k) (N k) ℂ, (∑ k : κ, (W₀ k).rank) = s →
      P.IsPrimalOptimal W₀ → ∃ W' : ∀ k, Matrix (N k) (N k) ℂ, P.IsPrimalOptimal W' ∧
        (∀ k : κ, (W' k).rank ≤ (W₀ k).rank) ∧ ∑ k : κ, (W' k).rank ^ 2 ≤ Fintype.card μ from
    h _ W rfl hW
  intro s; induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro W₀ hs hW₀
    by_cases hle : ∑ k : κ, (W₀ k).rank ^ 2 ≤ Fintype.card μ
    · exact ⟨W₀, hW₀, fun _ ↦ le_rfl, hle⟩
    · push Not at hle
      have hU_ex (k : κ) : ∃ U : Matrix (N k) (Fin (W₀ k).rank) ℂ, W₀ k = U * Uᴴ := by
        obtain ⟨A, hA⟩ := (hW₀.1.1 k).exists_eq_conjTranspose_mul_self_of_rank_le
          (m := Fin (W₀ k).rank) (by simp); exact ⟨Aᴴ, by simpa using hA⟩
      obtain ⟨W₁, hW₁, hrank_le, hsum_lt⟩ := rank_reduction_step_given_factor hW₀ (fun _ ↦ rfl)
        (fun k ↦ (hU_ex k).choose) (fun k ↦ (hU_ex k).choose_spec) hle
      obtain ⟨W', hW', hrank_le', hsq⟩ := ih _ (hs ▸ hsum_lt) W₁ rfl hW₁
      exact ⟨W', hW', fun k ↦ (hrank_le' k).trans (hrank_le k), hsq⟩

end RankReduction

/-- If `∑ k : κ, (W k).rank ^ 2 ≤ Fintype.card κ + 2` and every block `W k` is nonzero, then
every block has exact rank `1`. -/
theorem rank_eq_one_of_sum_sq_le_card_add_two {κ : Type*} {N : κ → Type*} [Fintype κ]
    [∀ k, Finite (N k)] {W : ∀ k, Matrix (N k) (N k) ℂ}
    (hpos : ∀ k : κ, W k ≠ 0) (hle : ∑ k : κ, (W k).rank ^ 2 ≤ Fintype.card κ + 2) (k : κ) :
    (W k).rank = 1 := by
  classical
  have hr_ge (j : κ) : 1 ≤ (W j).rank :=
    Nat.one_le_iff_ne_zero.mpr (mt Matrix.rank_eq_zero_iff.mp (hpos j))
  by_contra hne
  have hge2 : 2 ≤ (W k).rank := by have := hr_ge k; omega
  have hsq4 : 4 ≤ (W k).rank ^ 2 := by nlinarith
  have hsplit :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ (W j).rank ^ 2) (Finset.mem_univ k)).symm
  have hrest : Fintype.card κ - 1 ≤ ∑ j ∈ Finset.univ.erase k, (W j).rank ^ 2 :=
    calc Fintype.card κ - 1 = ∑ j ∈ Finset.univ.erase k, (1 : ℕ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
            smul_eq_mul, mul_one]
      _ ≤ ∑ j ∈ Finset.univ.erase k, (W j).rank ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by nlinarith [hr_ge j]
  have hcard_pos : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨k⟩; omega

section RankReductionCorollaries
variable {κ μ : Type*} {N : κ → Type*} [Fintype κ] [Fintype μ] [∀ k, Fintype (N k)]

/-- **Huang–Palomar rank-one corollary** when `Fintype.card μ ≤ Fintype.card κ + 2`. -/
theorem exists_isPrimalOptimal_rank_le_one_of_card_le {P : SeparableHermitianSDP κ μ N}
    {W : ∀ k, Matrix (N k) (N k) ℂ} (hW : P.IsPrimalOptimal W)
    (hμ : Fintype.card μ ≤ Fintype.card κ + 2) :
    ∃ W' : ∀ k, Matrix (N k) (N k) ℂ, P.IsPrimalOptimal W' ∧
      (∀ k : κ, (W' k).rank ≤ (W k).rank) ∧ ∑ k : κ, (W' k).rank ^ 2 ≤ Fintype.card μ ∧
      ((∀ k : κ, W' k ≠ 0) → ∀ k : κ, (W' k).rank = 1) := by
  obtain ⟨W', hW', hrank, hsq⟩ := exists_isPrimalOptimal_sum_rank_sq_le hW
  exact ⟨W', hW', hrank, hsq, fun hpos k ↦
    rank_eq_one_of_sum_sq_le_card_add_two hpos (hsq.trans hμ) k⟩

/-- Unconditional rank-one-or-zero Huang–Palomar corollary when `Fintype.card μ ≤ 3`. -/
theorem exists_isPrimalOptimal_rank_le_one_of_card_le_three {P : SeparableHermitianSDP κ μ N}
    {W : ∀ k, Matrix (N k) (N k) ℂ} (hW : P.IsPrimalOptimal W) (hμ : Fintype.card μ ≤ 3) :
    ∃ W' : ∀ k, Matrix (N k) (N k) ℂ, P.IsPrimalOptimal W' ∧
      (∀ k : κ, (W' k).rank ≤ (W k).rank) ∧ (∀ k : κ, (W' k).rank ≤ 1) := by
  obtain ⟨W', hW', hrank, hsq⟩ := exists_isPrimalOptimal_sum_rank_sq_le hW
  refine ⟨W', hW', hrank, fun k ↦ ?_⟩
  have hsq3 : (W' k).rank ^ 2 ≤ 3 :=
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans (hsq.trans hμ)
  by_contra hlt; push Not at hlt; nlinarith

end RankReductionCorollaries

section Witnesses

private def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
private lemma mat2_isHermitian {a d : ℝ} {b : ℂ} :
    (mat2 (a : ℂ) b (star b) (d : ℂ)).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.conjTranspose_apply]
private lemma hermTraceInner_mat2 (a b c d : ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.hermTraceInner (mat2 a b c d) W =
      (a * W 0 0 + b * W 1 0 + c * W 0 1 + d * W 1 1).re := by
  rw [Matrix.hermTraceInner_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, mat2,
    Matrix.of_apply]; ring_nf

/-- Concrete `Fin 2` witness (`κ = Fin 1`, `μ = Fin 2`, `N 0 = Fin 2`) with positive-definite cost,
strict primal feasibility, dual attainment, and an explicit rank-1 primal optimal solution. -/
theorem exists_rankOneOptimal_witness_fin_two :
    ∃ (P : SeparableHermitianSDP (Fin 1) (Fin 2) (fun _ ↦ Fin 2))
      (W₀ Wstar : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) (ystar : Fin 2 → ℝ),
      P.IsHermitian ∧ (∀ k, (P.cost k).PosDef) ∧ P.IsStrictlyPrimalFeasible W₀ ∧
      P.IsPrimalOptimal Wstar ∧ P.IsDualOptimal ystar ∧ (Wstar 0).rank = 1 ∧
      P.dualValue = P.primalValue := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 (-Complex.I) Complex.I 1
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ := mat2 2 0 0 (-1)
  let P : SeparableHermitianSDP (Fin 1) (Fin 2) (fun _ ↦ Fin 2) :=
    { cost := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)
      constraint := fun m _ ↦ match m with | 0 => A₀ | 1 => A₁
      rhs := fun m ↦ match m with | 0 => 2 | 1 => 0 }
  let u : Fin 2 → ℂ := ![1, Complex.I]; let v : Fin 2 → ℂ := ![1, -Complex.I]
  let Wstar : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ ((1 / 2 : ℝ) • A₀)
  let W₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  let ystar : Fin 2 → ℝ := ![1 / 2, 0]
  have hA₀_vec : A₀ = Matrix.vecMulVec u (star u) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, mat2, u, Matrix.vecMulVec_apply]
  have hP : P.IsHermitian := ⟨fun _ ↦ Matrix.isHermitian_one, fun m _ ↦ by
    fin_cases m
    · simpa [P, A₀, Complex.star_def] using mat2_isHermitian (a := 1) (d := 1) (b := -Complex.I)
    · simpa [P, A₁] using mat2_isHermitian (a := 2) (d := -1) (b := 0)⟩
  have hW₀ : P.IsStrictlyPrimalFeasible W₀ := ⟨fun _ ↦ Matrix.PosDef.one.smul (by norm_num),
    fun m ↦ by fin_cases m <;> simp [P, W₀, A₀, A₁, hermTraceInner_mat2]⟩
  have hWstar_feas : P.IsPrimalFeasible Wstar := ⟨fun _ ↦ by
      rw [show Wstar 0 = (1 / 2 : ℝ) • Matrix.vecMulVec u (star u) by rw [← hA₀_vec]]
      exact (Matrix.posSemidef_vecMulVec_self_star u).smul (by norm_num),
    fun m ↦ by fin_cases m <;> simp only [P, Wstar, Fin.sum_univ_one,
      Matrix.hermTraceInner_smul_right, A₀, A₁, hermTraceInner_mat2] <;> simp [mat2]; norm_num⟩
  have hystar_feas : P.IsDualFeasible ystar := ⟨fun m ↦ by fin_cases m <;> simp [ystar],
    fun k ↦ by
      rw [Fin.eq_zero k,
        show P.dualSlack ystar 0 = (1 / 2 : ℝ) • Matrix.vecMulVec v (star v) from by
          have hv0 : v 0 = 1 := rfl; have hv1 : v 1 = -Complex.I := rfl
          rw [SeparableHermitianSDP.dualSlack_def]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [P, ystar, A₀, A₁, mat2, Matrix.vecMulVec_apply, Fin.sum_univ_two, hv0, hv1] <;>
            ring_nf]
      exact (Matrix.posSemidef_vecMulVec_self_star v).smul (by norm_num)⟩
  obtain ⟨hWstar_opt, hystar_opt⟩ :=
    SeparableHermitianSDP.isPrimalOptimal_and_isDualOptimal_of_eq hWstar_feas hystar_feas (by
      rw [SeparableHermitianSDP.primalObjective_def, Fin.sum_univ_one]
      change Matrix.hermTraceInner 1 ((1 / 2 : ℝ) • A₀) = P.dualObjective ystar
      rw [Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_def, Matrix.one_mul]
      simp [A₀, mat2, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        SeparableHermitianSDP.dualObjective_def, P, ystar]; norm_num)
  have hrank1 : (Wstar 0).rank = 1 := by
    refine le_antisymm ?_
      (Nat.one_le_iff_ne_zero.mpr (mt Matrix.rank_eq_zero_iff.mp fun h0 ↦ by
        have h00 := congrFun (congrFun h0 0) 0; simp [Wstar, A₀, mat2] at h00))
    have hW0 : Wstar 0 = Matrix.vecMulVec (((1 / 2 : ℝ) : ℂ) • u) (star u) := by
      ext i j; simp [Wstar, hA₀_vec, Matrix.vecMulVec_apply, Complex.real_smul, mul_assoc]
    rw [hW0]
    exact Matrix.rank_vecMulVec_le _ _
  exact ⟨P, W₀, Wstar, ystar, hP, fun _ ↦ Matrix.PosDef.one, hW₀, hWstar_opt, hystar_opt,
    hrank1, (SeparableHermitianSDP.dualValue_eq_primalValue_of_primalSlater hP hW₀ hystar_feas).1⟩

private noncomputable def blochProj (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℝ) • mat2 ((1 + z : ℝ) : ℂ) ((x : ℂ) - (y : ℂ) * Complex.I)
    ((x : ℂ) + (y : ℂ) * Complex.I) ((1 - z : ℝ) : ℂ)
private lemma isHermitian_blochProj (x y z : ℝ) : (blochProj x y z).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blochProj, mat2, Matrix.conjTranspose_apply, Complex.real_smul] <;> ring
private lemma hermTraceInner_blochProj_one (x y z : ℝ) :
    Matrix.hermTraceInner (blochProj x y z) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  simp only [blochProj, Matrix.hermTraceInner_smul_left, hermTraceInner_mat2, Matrix.one_apply,
    Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]; norm_num
private lemma hermTraceInner_blochProj_outer (x y z : ℝ) (v : Fin 2 → ℂ) :
    Matrix.hermTraceInner (blochProj x y z) (Matrix.vecMulVec v (star v)) =
      (Complex.normSq (v 0) + Complex.normSq (v 1) + x * (2 * (v 0 * star (v 1)).re) +
        y * (-2 * (v 0 * star (v 1)).im) +
        z * (Complex.normSq (v 0) - Complex.normSq (v 1))) / 2 := by
  rw [blochProj, Matrix.hermTraceInner_smul_left, hermTraceInner_mat2,
    show Matrix.vecMulVec v (star v) 0 0 = (Complex.normSq (v 0) : ℂ) from by
      simp [Matrix.vecMulVec_apply, Complex.mul_conj],
    show Matrix.vecMulVec v (star v) 1 1 = (Complex.normSq (v 1) : ℂ) from by
      simp [Matrix.vecMulVec_apply, Complex.mul_conj],
    show Matrix.vecMulVec v (star v) 1 0 = star (v 0 * star (v 1)) from by
      simp [Matrix.vecMulVec_apply, mul_comm]]
  change (1 / 2 : ℝ) * (((1 + z : ℝ) : ℂ) * ↑(Complex.normSq (v 0)) +
    (↑x - ↑y * Complex.I) * star (v 0 * star (v 1)) +
    (↑x + ↑y * Complex.I) * (v 0 * star (v 1)) + ((1 - z : ℝ) : ℂ) * ↑(Complex.normSq (v 1))).re = _
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- **Sharpness of Huang–Palomar rank reduction (`Fin 2` tetrahedral SIC-POVM witness)**. -/
theorem exists_sicPovm_rankTwoOptimal_witness_fin_two :
    ∃ (P : SeparableHermitianSDP (Fin 1) (Fin 4) (fun _ ↦ Fin 2)),
      P.IsHermitian ∧ (∀ k, (P.cost k).PosDef) ∧
      P.IsPrimalOptimal (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℂ)).rank = 2 ∧
      (∀ W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ,
        P.IsPrimalFeasible W → (W 0).rank ≤ 1 → 3 ≤ P.primalObjective W) ∧
      (¬ ∃ W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ, P.IsPrimalOptimal W ∧ (W 0).rank ≤ 1) := by
  let α : ℝ := Real.sqrt 2 / 3; let β : ℝ := Real.sqrt (2 / 3)
  have hα_sq : α ^ 2 = 2 / 9 := by dsimp [α]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hβ_sq : β ^ 2 = 2 / 3 := by dsimp [β]; exact Real.sq_sqrt (by norm_num)
  let nx : Fin 4 → ℝ := ![0, 2 * α, -α, -α]; let ny : Fin 4 → ℝ := ![0, 0, β, -β]
  let nz : Fin 4 → ℝ := ![1, -1 / 3, -1 / 3, -1 / 3]
  let P : SeparableHermitianSDP (Fin 1) (Fin 4) (fun _ ↦ Fin 2) :=
    { cost := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)
      constraint := fun m _ ↦ blochProj (nx m) (ny m) (nz m), rhs := fun _ ↦ 1 }
  let Wopt : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1; let yopt : Fin 4 → ℝ := fun _ ↦ 1 / 2
  have hP : P.IsHermitian :=
    ⟨fun _ ↦ Matrix.isHermitian_one, fun m _ ↦ isHermitian_blochProj (nx m) (ny m) (nz m)⟩
  have hWopt_feas : P.IsPrimalFeasible Wopt :=
    ⟨fun _ ↦ Matrix.PosSemidef.one, fun m ↦ by simp [P, Wopt, hermTraceInner_blochProj_one]⟩
  have hunit (m : Fin 4) : nx m ^ 2 + ny m ^ 2 + nz m ^ 2 = 1 := by
    fin_cases m <;> simp [nx, ny, nz] <;> linarith [hα_sq, hβ_sq]
  have hyopt_feas : P.IsDualFeasible yopt := ⟨fun _ ↦ by norm_num, fun k ↦ by
    rw [Fin.eq_zero k, SeparableHermitianSDP.dualSlack_def, show P.cost 0 -
        ∑ m : Fin 4, yopt m • P.constraint m 0 = 0 from by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, yopt, blochProj, mat2, Fin.sum_univ_four, nx, ny, nz, Complex.real_smul] <;> ring]
    exact Matrix.PosSemidef.zero⟩
  have hWopt_opt : P.IsPrimalOptimal Wopt :=
    (SeparableHermitianSDP.isPrimalOptimal_and_isDualOptimal_of_eq hWopt_feas hyopt_feas (by
      simp [SeparableHermitianSDP.primalObjective_def, SeparableHermitianSDP.dualObjective_def,
        P, Wopt, yopt, Matrix.hermTraceInner_def]; norm_num)).1
  have hlower : ∀ W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ,
      P.IsPrimalFeasible W → (W 0).rank ≤ 1 → 3 ≤ P.primalObjective W := by
    intro W hWfeas hWrank
    obtain ⟨A, hA⟩ := (hWfeas.1 0).exists_eq_conjTranspose_mul_self_of_rank_le
      (m := Fin 1) (by simpa using hWrank)
    let v : Fin 2 → ℂ := fun i ↦ star (A 0 i)
    have hWv : W 0 = Matrix.vecMulVec v (star v) := by
      ext i j; simp [hA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, v]
    let t : ℝ := Complex.normSq (v 0) + Complex.normSq (v 1)
    have ht_pos : 0 < t := by
      by_contra! ht0
      have hv0 : v 0 = 0 := Complex.normSq_eq_zero.mp
        (by linarith [Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1)])
      have hv1 : v 1 = 0 := Complex.normSq_eq_zero.mp
        (by linarith [Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1)])
      have h1 := hWfeas.2 0; simp [P, show W 0 = 0 from by ext i j; fin_cases i <;> fin_cases j <;>
        simp [hWv, Matrix.vecMulVec_apply, hv0, hv1]] at h1; linarith
    let rx : ℝ := 2 * (v 0 * star (v 1)).re; let ry : ℝ := -2 * (v 0 * star (v 1)).im
    let rz : ℝ := Complex.normSq (v 0) - Complex.normSq (v 1)
    let ux : ℝ := rx / t; let uy : ℝ := ry / t; let uz : ℝ := rz / t
    have hu_sq : ux ^ 2 + uy ^ 2 + uz ^ 2 = 1 := by
      have hr_sq : rx ^ 2 + ry ^ 2 + rz ^ 2 = t ^ 2 := by
        rw [show rx ^ 2 + ry ^ 2 = 4 * Complex.normSq (v 0 * star (v 1)) from by
            dsimp [rx, ry]; rw [Complex.normSq_apply]; ring,
          Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]; dsimp [rz, t]; ring
      dsimp [ux, uy, uz]; rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hr_sq,
        div_self (sq_pos_of_pos ht_pos).ne']
    let a : Fin 4 → ℝ := fun m ↦ nx m * ux + ny m * uy + nz m * uz
    let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty a
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
    have hprod_nonneg : 0 ≤ ∑ m : Fin 4, (1 - a m) * (a m - m₀) :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (sub_nonneg.mpr <| by
        have hsq : 0 ≤ (nx m - ux) ^ 2 + (ny m - uy) ^ 2 + (nz m - uz) ^ 2 := by positivity
        linarith [hunit m, hu_sq]) (sub_nonneg.mpr (Finset.inf'_le a (Finset.mem_univ m)))
    rw [show (∑ m : Fin 4, (1 - a m) * (a m - m₀)) =
        (1 + m₀) * (∑ m : Fin 4, a m) - (∑ m : Fin 4, a m ^ 2) - 4 * m₀ by
      simp_rw [show ∀ m : Fin 4, (1 - a m) * (a m - m₀) = (1 + m₀) * a m - a m ^ 2 - m₀ by
          intro; ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; norm_num,
      show (∑ m : Fin 4, a m) = 0 from by rw [Fin.sum_univ_four]; dsimp [a, nx, ny, nz]; ring,
      show (∑ m : Fin 4, a m ^ 2) = 4 / 3 from by
        rw [show (∑ m : Fin 4, a m ^ 2) = 6 * α ^ 2 * ux ^ 2 + 2 * β ^ 2 * uy ^ 2 +
            (4 / 3) * uz ^ 2 by rw [Fin.sum_univ_four]; dsimp [a, nx, ny, nz]; ring,
          hα_sq, hβ_sq]; linarith [hu_sq]] at hprod_nonneg
    have hfeas_j₀ : 1 ≤ Matrix.hermTraceInner (blochProj (nx j₀) (ny j₀) (nz j₀)) (W 0) := by
      simpa [P] using hWfeas.2 j₀
    rw [show Matrix.hermTraceInner (blochProj (nx j₀) (ny j₀) (nz j₀)) (W 0) =
        t * (1 + m₀) / 2 by
      rw [hWv, hermTraceInner_blochProj_outer]
      change (t + nx j₀ * rx + ny j₀ * ry + nz j₀ * rz) / 2 = t * (1 + m₀) / 2
      rw [show m₀ = nx j₀ * ux + ny j₀ * uy + nz j₀ * uz from hj₀]
      dsimp [ux, uy, uz]; field_simp [ht_pos.ne']; ring] at hfeas_j₀
    have hup := mul_le_mul_of_nonneg_left (show 1 + m₀ ≤ 2 / 3 by linarith) ht_pos.le
    rw [show P.primalObjective W = t from by simp [SeparableHermitianSDP.primalObjective_def, P,
      hWv, Matrix.hermTraceInner_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.vecMulVec_apply, Complex.mul_conj, t]]; linarith
  refine ⟨P, hP, fun _ ↦ Matrix.PosDef.one, hWopt_opt, by rw [Matrix.rank_one, Fintype.card_fin],
    hlower, fun ⟨W, hWopt, hWrank⟩ ↦ by
      have h3 := hlower W hWopt.1 hWrank; have hle := hWopt.2 Wopt hWopt_feas
      have h2 : P.primalObjective Wopt = 2 := by
        simp [SeparableHermitianSDP.primalObjective_def, P, Wopt, Matrix.hermTraceInner_def]
      linarith⟩

end Witnesses

end SeparableHermitianSDP

end Optimization
