/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.PositiveLyapunov.Basic
public import PaperLib.Analysis.Matrix.PositiveLyapunov.Symmetric

import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Full-Space Kraus Theory and Generalized Lyapunov Solvability

Full-space completely positive (Kraus) generalized Lyapunov theory extending the symmetric
Damm–Benner five-way equivalence (`PaperLib.Analysis.Matrix.PositiveLyapunov.Symmetric`) to
the full matrix space `Matrix n n ℝ`, together with concrete `Fin 2` non-vacuity and sharpness
witnesses:

1. **Complex-Hermitian spectral transfer** via the real isomorphism
   `M_n(ℝ) ≃L[ℝ] Herm_n(ℂ)`: `Matrix.isHurwitzOp_lyapunovLeftRightCLM_add_krausCLM_iff`,
   `Matrix.spectralRadius_lyapunovLeftRight_inv_comp_kraus_lt_one_iff`,
   `Matrix.spectralRadius_complexify_lt_one_of_norm_lt_one`, and
   `Matrix.norm_sym_inv_comp_kraus_le`.
2. **Full-space five-way Kraus equivalence (`Matrix.tfae_positiveLyapunov_kraus`)** and **unique
   positive-semidefinite / positive-definite generalized Lyapunov solvability**
   (`Matrix.existsUnique_posSemidef_generalizedLyapunov`,
   `Matrix.existsUnique_posSemidef_generalizedLyapunov_of_norm_lt_one`,
   `Matrix.existsUnique_posSemidef_generalizedLyapunov_mul_transpose`).
3. **Concrete `Fin 2` non-vacuity and sharpness witnesses**:
   - `Matrix.positiveLyapunov_finTwo_witness` (stable Kraus perturbation satisfying all 5 items),
   - `Matrix.positiveLyapunov_finTwo_unstable_witness` (unstable Kraus perturbation failing all 5),
   - `Matrix.positiveLyapunov_finTwo_skewPerturbation_witness` (skew-symmetric positive operator on
     `Matrix (Fin 2) (Fin 2) ℝ` satisfying (1)–(3) while failing (4)–(5)).

## Main declarations

- `Matrix.isHurwitzOp_lyapunovLeftRightCLM_add_krausCLM_iff`,
  `Matrix.spectralRadius_lyapunovLeftRight_inv_comp_kraus_lt_one_iff`,
  `Matrix.spectralRadius_complexify_lt_one_of_norm_lt_one`,
  `Matrix.norm_sym_inv_comp_kraus_le`.
- `Matrix.tfae_positiveLyapunov_kraus`, `Matrix.isControllable_mul_transpose_iff`,
  `Matrix.existsUnique_posSemidef_generalizedLyapunov`,
  `Matrix.existsUnique_posSemidef_generalizedLyapunov_of_norm_lt_one`,
  `Matrix.existsUnique_posSemidef_generalizedLyapunov_mul_transpose`.
- `Matrix.positiveLyapunov_finTwo_witness`, `Matrix.positiveLyapunov_finTwo_unstable_witness`,
  `Matrix.positiveLyapunov_finTwo_skewPerturbation_witness`.

## References

* Heike Faßbender, Serkan Gugercin, Till Peters, *Bilinear Quadratic Output Systems and Balanced
  Truncation*, arXiv:2507.03684 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexOrder ENNReal Matrix

namespace Matrix

/-! ### 1. Full-Space Kraus Theory and Generalized Lyapunov Existence/Uniqueness -/

section KrausTFAE

open scoped Matrix.Norms.L2Operator

/-- Real normed algebra structure on `Matrix n n 𝕜` induced by the Euclidean `ℓ²` operator norm. -/
local instance krausL2OpNormedAlgebraReal {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] :
    NormedAlgebra ℝ (Matrix n n 𝕜) :=
  Matrix.l2OpNormedAlgebraReal

private lemma posDef_map_ofReal {n : Type*} [Finite n] {M : Matrix n n ℝ} (hM : M.PosDef) :
    (M.map (algebraMap ℝ ℂ)).PosDef := by
  classical
  have := Fintype.ofFinite n
  have hH : (M.map (algebraMap ℝ ℂ)).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, hM.isHermitian.isSymm.apply i j]
  refine PosDef.of_dotProduct_mulVec_pos hH fun w hw ↦ RCLike.pos_iff.mpr ⟨?_,
    RCLike.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm w w)⟩
  let u : n → ℝ := fun i ↦ (w i).re; let v : n → ℝ := fun i ↦ (w i).im
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h; apply hw; ext i
    exact Complex.ext (by simpa [u] using congrFun h.1 i) (by simpa [v] using congrFun h.2 i)
  have hre : RCLike.re (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ w) =
      u ⬝ᵥ M *ᵥ u + v ⬝ᵥ M *ᵥ v := by
    simp [u, v, dotProduct, Matrix.mulVec, Finset.sum_add_distrib]
  rw [hre]
  have hu := hM.posSemidef.dotProduct_mulVec_nonneg u
  have hv := hM.posSemidef.dotProduct_mulVec_nonneg v
  rcases huv with hu0 | hv0
  · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hM.dotProduct_mulVec_pos hu0)
      (by simpa [star_trivial] using hv)
  · exact add_pos_of_nonneg_of_pos (by simpa [star_trivial] using hu)
      (by simpa [star_trivial] using hM.dotProduct_mulVec_pos hv0)

variable {n m : Type*} [Fintype n]

/-- Real linear isomorphism `Matrix n n ℝ ≃L[ℝ] hermSubmodule n ℂ` sending `M` to
`((M + Mᵀ)/2) + i • ((M - Mᵀ)/2)`. -/
private def matRealToHermComplexEquiv :
    Matrix n n ℝ ≃L[ℝ] hermSubmodule n ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M ↦ ⟨Matrix.of fun i j ↦ ⟨(M i j + M j i) / 2, (M i j - M j i) / 2⟩, by
        change (Matrix.of fun i j : n ↦
          (⟨(M i j + M j i) / 2, (M i j - M j i) / 2⟩ : ℂ)).IsHermitian
        ext i j; simp [Matrix.conjTranspose_apply, Complex.ext_iff]; constructor <;> ring⟩
      invFun := fun H ↦ Matrix.of fun i j ↦ (H.val i j).re + (H.val i j).im
      map_add' := fun M N ↦ Subtype.ext <| by
        ext i j
        change (⟨((M i j + N i j) + (M j i + N j i)) / 2,
          ((M i j + N i j) - (M j i + N j i)) / 2⟩ : ℂ) =
          ⟨(M i j + M j i) / 2 + (N i j + N j i) / 2, (M i j - M j i) / 2 + (N i j - N j i) / 2⟩
        apply Complex.ext <;> dsimp only <;> ring
      map_smul' := fun c M ↦ Subtype.ext <| by
        ext i j
        change (⟨(c * M i j + c * M j i) / 2, (c * M i j - c * M j i) / 2⟩ : ℂ) =
          c • (⟨(M i j + M j i) / 2, (M i j - M j i) / 2⟩ : ℂ)
        apply Complex.ext <;> simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im] <;> ring
      left_inv := fun M ↦ by
        ext i j; change (M i j + M j i) / 2 + (M i j - M j i) / 2 = M i j; ring
      right_inv := fun H ↦ Subtype.ext <| by
        ext i j
        have hji : star (H.val j i) = H.val i j := congrFun (congrFun H.property.eq i) j
        have hre : (H.val j i).re = (H.val i j).re := by simpa using congrArg Complex.re hji
        have him : -(H.val j i).im = (H.val i j).im := by simpa using congrArg Complex.im hji
        change (⟨(((H.val i j).re + (H.val i j).im) + ((H.val j i).re + (H.val j i).im)) / 2,
          (((H.val i j).re + (H.val i j).im) - ((H.val j i).re + (H.val j i).im)) / 2⟩ : ℂ) =
              H.val i j
        apply Complex.ext <;> dsimp only <;> linarith }

private lemma matRealToHermComplexEquiv_apply_val (M : Matrix n n ℝ) (i j : n) :
    (matRealToHermComplexEquiv (n := n) M).val i j =
      ⟨(M i j + M j i) / 2, (M i j - M j i) / 2⟩ := rfl

private lemma matRealToHermComplexEquiv_lyapunov (A M : Matrix n n ℝ) :
    hermLyapunovCLM ℂ A (matRealToHermComplexEquiv (n := n) M) =
      matRealToHermComplexEquiv (n := n) (lyapunovLeftRightCLM A M) := by
  apply Subtype.ext; ext i j
  rw [matRealToHermComplexEquiv_apply_val]
  change (A.map (algebraMap ℝ ℂ) * (matRealToHermComplexEquiv (n := n) M).val +
    (matRealToHermComplexEquiv (n := n) M).val * (A.map (algebraMap ℝ ℂ))ᴴ) i j = _
  simp only [lyapunovLeftRightCLM_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    Complex.coe_algebraMap, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    matRealToHermComplexEquiv_apply_val, Complex.star_def, Complex.conj_ofReal, Complex.ext_iff,
    Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  constructor <;>
    (simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
     exact Finset.sum_congr rfl fun k _ ↦ by ring)

private def krausHermCLM [Fintype m] (N : m → Matrix n n ℝ) :
    hermSubmodule n ℂ →L[ℝ] hermSubmodule n ℂ :=
  (matRealToHermComplexEquiv (n := n)).toContinuousLinearMap.comp
    ((krausCLM N).comp (matRealToHermComplexEquiv (n := n)).symm.toContinuousLinearMap)

private lemma krausHermCLM_apply [Fintype m] (N : m → Matrix n n ℝ) (H : hermSubmodule n ℂ) :
    (krausHermCLM N H).val =
      ∑ k : m, ((N k).map (algebraMap ℝ ℂ)) * H.val * ((N k).map (algebraMap ℝ ℂ))ᴴ := by
  let M : Matrix n n ℝ := (matRealToHermComplexEquiv (n := n)).symm H
  have hHM : matRealToHermComplexEquiv (n := n) M = H :=
    (matRealToHermComplexEquiv (n := n)).apply_symm_apply H
  have h1 : (krausHermCLM N H).val = (matRealToHermComplexEquiv (n := n) (krausCLM N M)).val := rfl
  rw [h1, ← hHM]
  ext i j
  rw [matRealToHermComplexEquiv_apply_val]
  simp only [krausCLM_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.map_apply,
    Complex.coe_algebraMap, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    matRealToHermComplexEquiv_apply_val, Complex.star_def, Complex.conj_ofReal, Complex.ext_iff,
    Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  constructor
  · rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.sum_mul, mul_zero, sub_zero]
    rw [Finset.sum_comm (s := Finset.univ) (f := fun a b ↦ N k j b * M b a * N k i a),
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  · rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.sum_mul, mul_zero, zero_add]
    rw [Finset.sum_comm (s := Finset.univ) (f := fun a b ↦ N k j b * M b a * N k i a),
      ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma krausHermCLM_posSemidef [Fintype m] (N : m → Matrix n n ℝ)
    (H : hermSubmodule n ℂ) (hH : H.val.PosSemidef) : (krausHermCLM N H).val.PosSemidef := by
  rw [krausHermCLM_apply]
  exact posSemidef_sum Finset.univ fun k _ ↦ hH.mul_mul_conjTranspose_same _

private lemma matRealToHermComplexEquiv_symm_coe (X : symMatrixSubmodule n ℝ) :
    (matRealToHermComplexEquiv (n := n) X.val).val = X.val.map (algebraMap ℝ ℂ) := by
  ext i j
  have hji : X.val j i = X.val i j := congrFun (congrFun X.property.eq i) j
  rw [matRealToHermComplexEquiv_apply_val]
  simp [Complex.ext_iff, hji]

variable [DecidableEq n]

/-- **Complex-Hermitian Hurwitz transfer for Kraus perturbations**:
`lyapunovLeftRightCLM A + krausCLM N` is Hurwitz on `Matrix n n ℝ` iff
`lyapunovSymCLM A + krausSymCLM N` is Hurwitz on `symMatrixSubmodule n ℝ`. -/
theorem isHurwitzOp_lyapunovLeftRightCLM_add_krausCLM_iff [Fintype m]
    (A : Matrix n n ℝ) (N : m → Matrix n n ℝ) :
    IsHurwitzOp (lyapunovLeftRightCLM A + krausCLM N) ↔
      IsHurwitzOp (lyapunovSymCLM A + krausSymCLM N) := by
  refine ⟨fun hfull ↦ isHurwitzOp_of_intertwine_injective (symMatrixSubmodule n ℝ).subtypeL
    Subtype.val_injective (fun _ ↦ rfl) hfull, fun hsym ↦ ?_⟩
  have hTFAE := tfae_positiveLyapunov_sym A (krausSymMap N) (isPositiveSymOp_krausSymMap N)
  obtain ⟨Y, X, hY, hX, hEq⟩ := (hTFAE.out 4 2).mp hsym
  let Ψ := matRealToHermComplexEquiv (n := n)
  have hXℂ : (Ψ X.val).val.PosDef := by
    rw [matRealToHermComplexEquiv_symm_coe]; exact posDef_map_ofReal hX
  have hYℂ : (Ψ Y.val).val.PosDef := by
    rw [matRealToHermComplexEquiv_symm_coe]; exact posDef_map_ofReal hY
  have hcomm (M : Matrix n n ℝ) :
      (hermLyapunovCLM ℂ A + krausHermCLM N) (Ψ M) =
        Ψ ((lyapunovLeftRightCLM A + krausCLM N) M) := by
    rw [add_apply, matRealToHermComplexEquiv_lyapunov,
      show krausHermCLM N (Ψ M) = Ψ (krausCLM N M) by simp [krausHermCLM, Ψ],
      ← map_add]; rfl
  have hEqH : hermLyapunovCLM ℂ A (Ψ X.val) + krausHermCLM N (Ψ X.val) = -(Ψ Y.val) := by
    rw [← add_apply, hcomm X.val, ← map_neg]; exact congrArg Ψ (congrArg Subtype.val hEq)
  exact isHurwitzOp_of_intertwine_injective Ψ.toContinuousLinearMap Ψ.injective hcomm
    (isHurwitzOp_add_of_posDef_dissipation_herm (krausHermCLM_posSemidef N) hYℂ hXℂ hEqH)

/-- **Complex-Hermitian spectral-radius transfer for Kraus operators**: for Hurwitz-stable `A`,
the spectral radius of `(Ring.inverse (lyapunovLeftRightCLM A)).comp (krausCLM N)` on
`Matrix n n ℝ` is strictly less than `1` iff its restriction to `symMatrixSubmodule n ℝ` has
spectral radius strictly less than `1`. -/
theorem spectralRadius_lyapunovLeftRight_inv_comp_kraus_lt_one_iff [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (N : m → Matrix n n ℝ) :
    spectralRadius ℂ ((Ring.inverse (lyapunovLeftRightCLM A)).comp (krausCLM N)).complexify < 1 ↔
      spectralRadius ℂ ((Ring.inverse (lyapunovSymCLM A)).comp (krausSymCLM N)).complexify < 1 := by
  constructor
  · intro hlt
    exact (spectralRadius_le_of_intertwine_injective (symMatrixSubmodule n ℝ).subtypeL
      Subtype.val_injective fun X ↦ by
        change Ring.inverse (lyapunovLeftRightCLM A) (krausCLM N X.val) =
          (Ring.inverse (lyapunovSymCLM A) (krausSymCLM N X)).val
        rw [coe_ringInverse_lyapunovSymCLM_eq hA]; rfl).trans_lt hlt
  · intro hlt
    have hTFAE := tfae_positiveLyapunov_sym A (krausSymMap N) (isPositiveSymOp_krausSymMap N)
    have h5 : IsHurwitzOp (lyapunovSymCLM A) ∧
        spectralRadius ℂ ((Ring.inverse (lyapunovSymCLM A)).comp
          (krausSymMap N).toContinuousLinearMap).complexify < 1 :=
      ⟨(isHurwitzOp_lyapunovSymCLM_iff_isHurwitzStable A).mpr hA, hlt⟩
    obtain ⟨Y, X, hY, hX, hEq⟩ := (hTFAE.out 5 2).mp h5
    let Ψ := matRealToHermComplexEquiv (n := n)
    have hcomm_inv (M : Matrix n n ℝ) :
        Ring.inverse (hermLyapunovCLM ℂ A) (Ψ M) = Ψ (Ring.inverse (lyapunovLeftRightCLM A) M) := by
      have hL : hermLyapunovCLM ℂ A (Ψ (Ring.inverse (lyapunovLeftRightCLM A) M)) = Ψ M := by
        rw [matRealToHermComplexEquiv_lyapunov]; congr 1
        simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
          congrArg (fun g : Matrix n n ℝ →L[ℝ] Matrix n n ℝ ↦ g M)
            (Ring.mul_inverse_cancel (lyapunovLeftRightCLM A)
              (isUnit_lyapunovLeftRightCLM_of_isHurwitzStable hA))
      have hinv := congrArg (fun g : hermSubmodule n ℂ →L[ℝ] hermSubmodule n ℂ ↦
          g (Ψ (Ring.inverse (lyapunovLeftRightCLM A) M)))
        (Ring.inverse_mul_cancel (hermLyapunovCLM ℂ A)
          (isHurwitzOp_hermLyapunovCLM_of_isHurwitzStable (𝕜 := ℂ) hA).isUnit)
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self, hL]
        using hinv
    have hW_real : (-(Ring.inverse (lyapunovLeftRightCLM A) Y.val)).PosDef := by
      rw [ringInverse_lyapunovLeftRightCLM_eq_neg_integral hA Y.val, neg_neg]
      refine posDef_neg_integral_of_isControllable hA hY.posSemidef ?_
      rw [Matrix.isControllable_iff, eq_top_iff]; intro v _
      obtain ⟨w, hw⟩ := (Matrix.mulVec_surjective_iff_isUnit).mpr hY.isUnit v
      simpa [← hw] using Matrix.mulVec_mem_reachableSubmodule A Y.val w
    have hW_sym : (-(Ring.inverse (lyapunovLeftRightCLM A) Y.val)).IsSymm :=
      hW_real.isHermitian.isSymm
    have hWℂ : (-(Ring.inverse (hermLyapunovCLM ℂ A) (Ψ Y.val))).val.PosDef := by
      rw [hcomm_inv Y.val, ← map_neg,
        show Ψ (-(Ring.inverse (lyapunovLeftRightCLM A) Y.val)) =
          Ψ (⟨_, hW_sym⟩ : symMatrixSubmodule n ℝ).val from rfl,
        matRealToHermComplexEquiv_symm_coe]
      exact posDef_map_ofReal hW_real
    have hXℂ : (Ψ X.val).val.PosDef := by
      rw [matRealToHermComplexEquiv_symm_coe]; exact posDef_map_ofReal hX
    have hEqH : hermLyapunovCLM ℂ A (Ψ X.val) + krausHermCLM N (Ψ X.val) = -(Ψ Y.val) := by
      rw [matRealToHermComplexEquiv_lyapunov,
        show krausHermCLM N (Ψ X.val) = Ψ (krausCLM N X.val) by simp [krausHermCLM, Ψ],
        ← map_add, ← map_neg]
      exact congrArg Ψ (congrArg Subtype.val hEq)
    have hsrH := spectralRadius_lt_one_of_posDef_dissipation_herm hA (krausHermCLM_posSemidef N)
      hXℂ hWℂ hEqH
    refine (spectralRadius_le_of_intertwine_injective Ψ.toContinuousLinearMap Ψ.injective
      (fun M ↦ by
        change Ring.inverse (hermLyapunovCLM ℂ A) (krausHermCLM N (Ψ M)) = _
        rw [show krausHermCLM N (Ψ M) = Ψ (krausCLM N M) by simp [krausHermCLM, Ψ], hcomm_inv]
        rfl)).trans_lt hsrH

/-- If `‖T‖ < 1` on a real Banach space, then `spectralRadius ℂ T.complexify < 1`. -/
theorem spectralRadius_complexify_lt_one_of_norm_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : ‖T‖ < 1) :
    spectralRadius ℂ T.complexify < 1 := by
  rw [ContinuousLinearMap.spectralRadius_complexify_eq_gelfandRadius, ENNReal.ofReal_lt_one]
  exact (gelfandRadius_le_norm T).trans_lt hT

/-- Under Hurwitz stability of `A`, the operator norm of the symmetric-subspace Kraus resolvent
is bounded above by the full-space operator norm. -/
theorem norm_sym_inv_comp_kraus_le [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (N : m → Matrix n n ℝ) :
    ‖(Ring.inverse (lyapunovSymCLM A)).comp (krausSymCLM N)‖ ≤
      ‖(Ring.inverse (lyapunovLeftRightCLM A)).comp (krausCLM N)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun X ↦ ?_
  change ‖(Ring.inverse (lyapunovSymCLM A) (krausSymCLM N X)).val‖ ≤ _
  rw [coe_ringInverse_lyapunovSymCLM_eq hA]
  exact ((Ring.inverse (lyapunovLeftRightCLM A)).comp (krausCLM N)).le_opNorm X.val

/-- **Full-space five-way Damm–Benner theorem for Kraus operators
(`Matrix.tfae_positiveLyapunov_kraus`)**. -/
theorem tfae_positiveLyapunov_kraus [Fintype m] (A : Matrix n n ℝ) (N : m → Matrix n n ℝ) :
    List.TFAE [
      ∀ Y : Matrix n n ℝ, Y.PosDef →
        ∃ X : Matrix n n ℝ, X.PosDef ∧ lyapunovLeftRightMap A X + krausMap N X = -Y,
      ∃ Y X : Matrix n n ℝ, Y.PosDef ∧ X.PosDef ∧ lyapunovLeftRightMap A X + krausMap N X = -Y,
      ∃ Y X : Matrix n n ℝ,
        Y.PosSemidef ∧ A.IsControllable Y ∧ X.PosDef ∧
          lyapunovLeftRightMap A X + krausMap N X = -Y,
      IsHurwitzOp (lyapunovLeftRightCLM A + krausCLM N),
      IsHurwitzOp (lyapunovLeftRightCLM A) ∧
        spectralRadius ℂ ((Ring.inverse (lyapunovLeftRightCLM A)).comp (krausCLM N)).complexify < 1
    ] := by
  have hsym := tfae_positiveLyapunov_sym A (krausSymMap N) (isPositiveSymOp_krausSymMap N)
  have h1 : (∀ Y : Matrix n n ℝ, Y.PosDef →
        ∃ X : Matrix n n ℝ, X.PosDef ∧ lyapunovLeftRightMap A X + krausMap N X = -Y) ↔
      (∀ Y : symMatrixSubmodule n ℝ, Y.val.PosDef →
        ∃ X : symMatrixSubmodule n ℝ, X.val.PosDef ∧
          lyapunovSymMap A X + krausSymMap N X = -Y) :=
    ⟨fun h Y hY ↦ let ⟨X, hX, hEq⟩ := h Y.val hY; ⟨⟨X, hX.isHermitian.isSymm⟩, hX, Subtype.ext hEq⟩,
     fun h Y hY ↦ let ⟨X, hX, hEq⟩ := h ⟨Y, hY.isHermitian.isSymm⟩ hY
       ⟨X.val, hX, congrArg Subtype.val hEq⟩⟩
  have h2 : (∃ Y X : Matrix n n ℝ,
        Y.PosDef ∧ X.PosDef ∧ lyapunovLeftRightMap A X + krausMap N X = -Y) ↔
      (∃ Y X : symMatrixSubmodule n ℝ, Y.val.PosDef ∧ X.val.PosDef ∧
        lyapunovSymMap A X + krausSymMap N X = -Y) :=
    ⟨fun ⟨Y, X, hY, hX, hEq⟩ ↦
        ⟨⟨Y, hY.isHermitian.isSymm⟩, ⟨X, hX.isHermitian.isSymm⟩, hY, hX, Subtype.ext hEq⟩,
     fun ⟨Y, X, hY, hX, hEq⟩ ↦ ⟨Y.val, X.val, hY, hX, congrArg Subtype.val hEq⟩⟩
  have h3 : (∃ Y X : Matrix n n ℝ,
        Y.PosSemidef ∧ A.IsControllable Y ∧ X.PosDef ∧
          lyapunovLeftRightMap A X + krausMap N X = -Y) ↔
      (∃ Y X : symMatrixSubmodule n ℝ,
        Y.val.PosSemidef ∧ A.IsControllable Y.val ∧ X.val.PosDef ∧
          lyapunovSymMap A X + krausSymMap N X = -Y) :=
    ⟨fun ⟨Y, X, hY, hc, hX, hEq⟩ ↦
        ⟨⟨Y, hY.isHermitian.isSymm⟩, ⟨X, hX.isHermitian.isSymm⟩, hY, hc, hX, Subtype.ext hEq⟩,
     fun ⟨Y, X, hY, hc, hX, hEq⟩ ↦ ⟨Y.val, X.val, hY, hc, hX, congrArg Subtype.val hEq⟩⟩
  have h4 : IsHurwitzOp (lyapunovLeftRightCLM A + krausCLM N) ↔
      IsHurwitzOp (lyapunovSymCLM A + (krausSymMap N).toContinuousLinearMap) :=
    isHurwitzOp_lyapunovLeftRightCLM_add_krausCLM_iff A N
  have h5 : (IsHurwitzOp (lyapunovLeftRightCLM A) ∧
        spectralRadius ℂ
          ((Ring.inverse (lyapunovLeftRightCLM A)).comp (krausCLM N)).complexify < 1) ↔
      (IsHurwitzOp (lyapunovSymCLM A) ∧
        spectralRadius ℂ ((Ring.inverse (lyapunovSymCLM A)).comp
          (krausSymMap N).toContinuousLinearMap).complexify < 1) := by
    rw [isHurwitzOp_lyapunovLeftRightCLM_iff_isHurwitzStable,
      isHurwitzOp_lyapunovSymCLM_iff_isHurwitzStable]
    exact and_congr_right fun hA ↦
      spectralRadius_lyapunovLeftRight_inv_comp_kraus_lt_one_iff hA N
  tfae_have 1 ↔ 2 := by rw [h1, h2]; exact hsym.out 1 2
  tfae_have 2 ↔ 3 := by rw [h2, h3]; exact hsym.out 2 3
  tfae_have 3 ↔ 4 := by rw [h3, h4]; exact hsym.out 3 4
  tfae_have 4 ↔ 5 := by rw [h4, h5]; exact hsym.out 4 5
  tfae_finish

/-- `(A, B * Bᵀ)` is controllable if and only if `(A, B)` is controllable. -/
theorem isControllable_mul_transpose_iff {p : Type*} [Fintype p] (A : Matrix n n ℝ)
    (B : Matrix n p ℝ) : A.IsControllable (B * Bᵀ) ↔ A.IsControllable B := by
  have hsymm : (B * Bᵀ)ᵀ = B * Bᵀ := by simp [Matrix.transpose_mul]
  simp_rw [Matrix.isControllable_iff_isObservable_transpose, hsymm,
    Matrix.isObservable_iff_forall_eq_zero]
  refine forall_congr' fun v ↦ imp_congr (forall_congr' fun k ↦ ?_) Iff.rfl
  constructor
  · intro h
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
    have hdot : (Bᵀ *ᵥ (Aᵀ ^ k *ᵥ v)) ⬝ᵥ (Bᵀ *ᵥ (Aᵀ ^ k *ᵥ v)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, h,
        zero_dotProduct]
    simpa [Matrix.mulVec_mulVec] using dotProduct_self_eq_zero.mp hdot
  · intro h; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- **Unique positive-semidefinite (and positive-definite) generalized Lyapunov solvability**
under Hurwitz stability of `A` and the spectral-radius threshold `< 1`. -/
theorem existsUnique_posSemidef_generalizedLyapunov [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (N : m → Matrix n n ℝ)
    (hsr : spectralRadius ℂ ((Ring.inverse (lyapunovSymCLM A)).comp (krausSymCLM N)).complexify < 1)
    {F : Matrix n n ℝ} (hF : F.PosSemidef) :
    (∃! X : Matrix n n ℝ, A * X + X * Aᵀ + ∑ k : m, N k * X * (N k)ᵀ + F = 0) ∧
      (∀ X : Matrix n n ℝ, A * X + X * Aᵀ + ∑ k : m, N k * X * (N k)ᵀ + F = 0 →
        X.PosSemidef ∧ (A.IsControllable F → X.PosDef)) := by
  have hsym_tfae := tfae_positiveLyapunov_sym A (krausSymMap N) (isPositiveSymOp_krausSymMap N)
  have h5 : IsHurwitzOp (lyapunovSymCLM A) ∧
      spectralRadius ℂ ((Ring.inverse (lyapunovSymCLM A)).comp
        (krausSymMap N).toContinuousLinearMap).complexify < 1 :=
    ⟨(isHurwitzOp_lyapunovSymCLM_iff_isHurwitzStable A).mpr hA, hsr⟩
  have hhur : IsHurwitzOp (lyapunovLeftRightCLM A + krausCLM N) :=
    (isHurwitzOp_lyapunovLeftRightCLM_add_krausCLM_iff A N).mpr ((hsym_tfae.out 5 4).mp h5)
  have hu_bij := ContinuousLinearMap.isUnit_iff_bijective.mp hhur.isUnit
  have hex_uniq : ∃! X : Matrix n n ℝ, A * X + X * Aᵀ + ∑ k : m, N k * X * (N k)ᵀ + F = 0 := by
    obtain ⟨X, hX⟩ := hu_bij.2 (-F)
    refine ⟨X, add_eq_zero_iff_eq_neg.mpr hX, fun X' hX' ↦ hu_bij.1 (by
      change (lyapunovLeftRightCLM A + krausCLM N) X' = (lyapunovLeftRightCLM A + krausCLM N) X
      rw [hX]; exact eq_neg_of_add_eq_zero_left hX')⟩
  refine ⟨hex_uniq, fun X hX ↦ ?_⟩
  obtain ⟨X_sym, hX_psd, hX_eq, hX_pd⟩ := neumann_series_generalizedLyapunov_sym
    (isPositiveSymOp_krausSymMap N) hA hsr ⟨F, hF.isHermitian.isSymm⟩ hF
  have hsame : X = X_sym.val :=
    hex_uniq.unique hX (add_eq_zero_iff_eq_neg.mpr (congrArg Subtype.val hX_eq))
  rw [hsame]; exact ⟨hX_psd, hX_pd⟩

/-- **Unique positive-semidefinite generalized Lyapunov solvability** from the operator-norm
condition `‖(Ring.inverse (lyapunovLeftRightCLM A)).comp (krausCLM N)‖ < 1`. -/
theorem existsUnique_posSemidef_generalizedLyapunov_of_norm_lt_one [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (N : m → Matrix n n ℝ)
    (hnorm : ‖(Ring.inverse (lyapunovLeftRightCLM A)).comp (krausCLM N)‖ < 1)
    {F : Matrix n n ℝ} (hF : F.PosSemidef) :
    (∃! X : Matrix n n ℝ, A * X + X * Aᵀ + ∑ k : m, N k * X * (N k)ᵀ + F = 0) ∧
      (∀ X : Matrix n n ℝ, A * X + X * Aᵀ + ∑ k : m, N k * X * (N k)ᵀ + F = 0 →
        X.PosSemidef ∧ (A.IsControllable F → X.PosDef)) := by
  have : CompleteSpace (symMatrixSubmodule n ℝ) :=
    (isClosed_symMatrixSubmodule n ℝ).completeSpace_coe
  exact existsUnique_posSemidef_generalizedLyapunov hA N
    (spectralRadius_complexify_lt_one_of_norm_lt_one
      ((norm_sym_inv_comp_kraus_le hA N).trans_lt hnorm)) hF

/-- **Generalized Lyapunov solvability with `F = B * Bᵀ`**: if `(A, B)` is controllable, the unique
solution is positive definite. -/
theorem existsUnique_posSemidef_generalizedLyapunov_mul_transpose [Fintype m]
    {p : Type*} [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (N : m → Matrix n n ℝ)
    (hsr : spectralRadius ℂ ((Ring.inverse (lyapunovSymCLM A)).comp (krausSymCLM N)).complexify < 1)
    (B : Matrix n p ℝ) :
    (∃! X : Matrix n n ℝ, A * X + X * Aᵀ + ∑ k : m, N k * X * (N k)ᵀ + B * Bᵀ = 0) ∧
      (∀ X : Matrix n n ℝ, A * X + X * Aᵀ + ∑ k : m, N k * X * (N k)ᵀ + B * Bᵀ = 0 →
        X.PosSemidef ∧ (A.IsControllable B → X.PosDef)) := by
  have hpsd : (B * Bᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B
  obtain ⟨hu, hall⟩ := existsUnique_posSemidef_generalizedLyapunov hA N hsr hpsd
  exact ⟨hu, fun X hX ↦
    ⟨(hall X hX).1, fun hc ↦ (hall X hX).2 ((isControllable_mul_transpose_iff A B).mpr hc)⟩⟩

end KrausTFAE

/-! ### 2. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section FinTwoWitnesses

open scoped Matrix.Norms.L2Operator

private lemma isHurwitzStable_neg_one_finTwo :
    ((-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable := by
  rw [isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hAv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have h1 := congrFun hAv i
  have hmap : ((-1 : Matrix (Fin 2) (Fin 2) ℝ)).map (algebraMap ℝ ℂ) = -1 := by
    ext a b; by_cases h : a = b <;> simp [h]
  rw [hmap, Matrix.neg_mulVec, Matrix.one_mulVec] at h1
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1
  have hz : z = -1 := mul_right_cancel₀ hi (by linear_combination -h1)
  rw [hz]; norm_num

/-- Positive `Fin 2` witness: `A = -1`, `N = ![ (1/2) • 1 ]` satisfies all 5 TFAE conditions on
full `Matrix`, and the unique solution for `F = 1` is `(4/7) • 1 > 0`. -/
theorem positiveLyapunov_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let N : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := ![(1 / 2 : ℝ) • 1]
    (∀ p ∈ [
        ∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.PosDef →
          ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X.PosDef ∧ lyapunovLeftRightMap A X + krausMap N X = -Y,
        ∃ Y X : Matrix (Fin 2) (Fin 2) ℝ, Y.PosDef ∧ X.PosDef ∧
          lyapunovLeftRightMap A X + krausMap N X = -Y,
        ∃ Y X : Matrix (Fin 2) (Fin 2) ℝ, Y.PosSemidef ∧ A.IsControllable Y ∧ X.PosDef ∧
          lyapunovLeftRightMap A X + krausMap N X = -Y,
        IsHurwitzOp (lyapunovLeftRightCLM A + krausCLM N),
        IsHurwitzOp (lyapunovLeftRightCLM A) ∧
          spectralRadius ℂ
            ((Ring.inverse (lyapunovLeftRightCLM A)).comp (krausCLM N)).complexify < 1],
      p) ∧
      (∃! X : Matrix (Fin 2) (Fin 2) ℝ,
        A * X + X * Aᵀ + ∑ k : Fin 1, N k * X * (N k)ᵀ + 1 = 0 ∧ X.PosDef) := by
  intro A N
  have h1 : ∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.PosDef →
      ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X.PosDef ∧ lyapunovLeftRightMap A X + krausMap N X = -Y :=
    fun Y hY ↦ ⟨(4 / 7 : ℝ) • Y, hY.smul (by norm_num), by
      simp only [A, N, lyapunovLeftRightMap_apply, krausMap_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.transpose_neg,
        Matrix.transpose_one, Matrix.transpose_smul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j; simp; ring⟩
  have hTFAE := tfae_positiveLyapunov_kraus A N
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact (hTFAE.out 1 2).mp h1
    · exact (hTFAE.out 1 3).mp h1
    · exact (hTFAE.out 1 4).mp h1
    · exact (hTFAE.out 1 5).mp h1
  · have h5 := (hTFAE.out 1 5).mp h1
    have hsr : spectralRadius ℂ
        ((Ring.inverse (lyapunovSymCLM A)).comp (krausSymCLM N)).complexify < 1 :=
      (spectralRadius_lyapunovLeftRight_inv_comp_kraus_lt_one_iff
        isHurwitzStable_neg_one_finTwo N).mp h5.2
    obtain ⟨hu, hall⟩ := existsUnique_posSemidef_generalizedLyapunov
      isHurwitzStable_neg_one_finTwo N hsr PosSemidef.one
    obtain ⟨X, hX, huniq⟩ := hu
    refine ⟨X, ⟨hX, (hall X hX).2 ?_⟩, fun X' hX' ↦ huniq X' hX'.1⟩
    rw [Matrix.isControllable_iff, eq_top_iff]; intro v _
    simpa using Matrix.mulVec_mem_reachableSubmodule A (1 : Matrix (Fin 2) (Fin 2) ℝ) v

/-- Sharpness witness 1: `A = -1`, `N = ![ 2 • 1 ]` violates all 5 TFAE conditions on both
`symMatrixSubmodule` and full `Matrix`. -/
theorem positiveLyapunov_finTwo_unstable_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let N : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := ![(2 : ℝ) • 1]
    (¬ IsHurwitzOp (lyapunovSymCLM A + krausSymCLM N)) ∧
      (¬ IsHurwitzOp (lyapunovLeftRightCLM A + krausCLM N)) ∧
      (¬ ∃ Y X : symMatrixSubmodule (Fin 2) ℝ,
        Y.val.PosDef ∧ X.val.PosDef ∧ lyapunovSymMap A X + krausSymMap N X = -Y) ∧
      (¬ ∃ Y X : Matrix (Fin 2) (Fin 2) ℝ,
        Y.PosDef ∧ X.PosDef ∧ lyapunovLeftRightMap A X + krausMap N X = -Y) ∧
      (¬ spectralRadius ℂ
        ((Ring.inverse (lyapunovSymCLM A)).comp (krausSymCLM N)).complexify < 1) := by
  intro A N
  have hnot4_sym : ¬ IsHurwitzOp (lyapunovSymCLM A + krausSymCLM N) := by
    intro hhur
    let I : symMatrixSubmodule (Fin 2) ℝ := ⟨1, isSymm_one⟩
    let w : TauCeti.Complexification (symMatrixSubmodule (Fin 2) ℝ) :=
      TauCeti.Complexification.ofReal I
    have hw_ne : w ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) <| by
      simpa [w, I] using
        congrArg (fun z : TauCeti.Complexification (symMatrixSubmodule (Fin 2) ℝ) ↦ z.re.val 0 0) h0
    have hw_eig : (lyapunovSymCLM A + krausSymCLM N).complexify w = (2 : ℂ) • w := by
      apply TauCeti.Complexification.ext <;> apply Subtype.ext <;> ext i j
      · simp [w, I, A, N]; ring
      · simp [w, I, A, N]
    have : FiniteDimensional ℝ (TauCeti.Complexification (symMatrixSubmodule (Fin 2) ℝ)) :=
      (TauCeti.Complexification.equivProd _).symm.toLinearEquiv.finiteDimensional
    have : FiniteDimensional ℂ (TauCeti.Complexification (symMatrixSubmodule (Fin 2) ℝ)) :=
      Module.Finite.of_restrictScalars_finite ℝ ℂ _
    have hmem : (2 : ℂ) ∈ spectrum ℂ (lyapunovSymCLM A + krausSymCLM N).complexify := by
      rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum]
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hw_eig, hw_ne⟩
    have hre := hhur (2 : ℂ) hmem; norm_num at hre
  have hTFAE_sym := tfae_positiveLyapunov_sym A (krausSymMap N) (isPositiveSymOp_krausSymMap N)
  have hTFAE_full := tfae_positiveLyapunov_kraus A N
  have hnot4_full : ¬ IsHurwitzOp (lyapunovLeftRightCLM A + krausCLM N) :=
    fun h ↦ hnot4_sym ((isHurwitzOp_lyapunovLeftRightCLM_add_krausCLM_iff A N).mp h)
  have hnot2_sym : ¬ ∃ Y X : symMatrixSubmodule (Fin 2) ℝ,
      Y.val.PosDef ∧ X.val.PosDef ∧ lyapunovSymMap A X + krausSymMap N X = -Y :=
    fun h ↦ hnot4_sym ((hTFAE_sym.out 2 4).mp h)
  have hnot2_full : ¬ ∃ Y X : Matrix (Fin 2) (Fin 2) ℝ,
      Y.PosDef ∧ X.PosDef ∧ lyapunovLeftRightMap A X + krausMap N X = -Y :=
    fun h ↦ hnot4_full ((hTFAE_full.out 2 4).mp h)
  have hnot5_sym : ¬ spectralRadius ℂ
      ((Ring.inverse (lyapunovSymCLM A)).comp (krausSymCLM N)).complexify < 1 := fun h ↦ by
    have h5 : IsHurwitzOp (lyapunovSymCLM A) ∧
        spectralRadius ℂ ((Ring.inverse (lyapunovSymCLM A)).comp
          (krausSymMap N).toContinuousLinearMap).complexify < 1 :=
      ⟨(isHurwitzOp_lyapunovSymCLM_iff_isHurwitzStable A).mpr isHurwitzStable_neg_one_finTwo, h⟩
    exact hnot4_sym ((hTFAE_sym.out 5 4).mp h5)
  exact ⟨hnot4_sym, hnot4_full, hnot2_sym, hnot2_full, hnot5_sym⟩

/-- Sharpness witness 2: on full `Matrix (Fin 2) (Fin 2) ℝ`, `Φ(X) = 5 • (X - Xᵀ)` satisfies
`IsPositiveMatrixOp Φ` and conditions (1)–(3), yet fails BOTH (4) and (5), showing the symmetric
domain restriction in `tfae_positiveLyapunov_sym` is essential. -/
theorem positiveLyapunov_finTwo_skewPerturbation_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      { toFun := fun X ↦ (5 : ℝ) • (X - Xᵀ)
        map_add' := fun X Y ↦ by rw [Matrix.transpose_add, ← smul_add]; congr 1; abel
        map_smul' := fun c X ↦ by
          rw [Matrix.transpose_smul, ← smul_sub, smul_comm, RingHom.id_apply] }
    IsPositiveMatrixOp Φ ∧
      (∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.PosDef →
        ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X.PosDef ∧ lyapunovLeftRightMap A X + Φ X = -Y) ∧
      (∃ Y X : Matrix (Fin 2) (Fin 2) ℝ,
        Y.PosDef ∧ X.PosDef ∧ lyapunovLeftRightMap A X + Φ X = -Y) ∧
      (∃ Y X : Matrix (Fin 2) (Fin 2) ℝ,
        Y.PosSemidef ∧ A.IsControllable Y ∧ X.PosDef ∧ lyapunovLeftRightMap A X + Φ X = -Y) ∧
      (¬ IsHurwitzOp (lyapunovLeftRightCLM A + Φ.toContinuousLinearMap)) ∧
      (¬ spectralRadius ℂ
        ((Ring.inverse (lyapunovLeftRightCLM A)).comp Φ.toContinuousLinearMap).complexify < 1) := by
  intro A Φ
  have hpos : IsPositiveMatrixOp Φ := fun X hX ↦ by
    have hsymm : Xᵀ = X := hX.isHermitian.isSymm.eq; simp [Φ, hsymm, PosSemidef.zero]
  have h1 : ∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.PosDef →
      ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X.PosDef ∧ lyapunovLeftRightMap A X + Φ X = -Y :=
    fun Y hY ↦ ⟨(1 / 2 : ℝ) • Y, hY.smul (by norm_num), by
      have hsymm : Yᵀ = Y := hY.isHermitian.isSymm.eq
      ext i j; simp [A, Φ, hsymm]; ring⟩
  have h2 : ∃ Y X : Matrix (Fin 2) (Fin 2) ℝ,
      Y.PosDef ∧ X.PosDef ∧ lyapunovLeftRightMap A X + Φ X = -Y :=
    let ⟨X, hX, hEq⟩ := h1 1 Matrix.PosDef.one; ⟨1, X, Matrix.PosDef.one, hX, hEq⟩
  have h3 : ∃ Y X : Matrix (Fin 2) (Fin 2) ℝ,
      Y.PosSemidef ∧ A.IsControllable Y ∧ X.PosDef ∧ lyapunovLeftRightMap A X + Φ X = -Y :=
    let ⟨X, hX, hEq⟩ := h1 1 Matrix.PosDef.one
    ⟨1, X, PosSemidef.one, by
      rw [Matrix.isControllable_iff, eq_top_iff]; intro v _
      simpa using Matrix.mulVec_mem_reachableSubmodule A (1 : Matrix (Fin 2) (Fin 2) ℝ) v, hX, hEq⟩
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hJ_skew : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hJ_ne : J ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [J] using congrFun (congrFun h0 0) 1)
  let wJ : TauCeti.Complexification (Matrix (Fin 2) (Fin 2) ℝ) := TauCeti.Complexification.ofReal J
  have hwJ_ne : wJ ≠ 0 := fun h0 ↦
    hJ_ne (by simpa [wJ] using congrArg TauCeti.Complexification.re h0)
  have : FiniteDimensional ℝ (TauCeti.Complexification (Matrix (Fin 2) (Fin 2) ℝ)) :=
    (TauCeti.Complexification.equivProd _).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ (TauCeti.Complexification (Matrix (Fin 2) (Fin 2) ℝ)) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have hnot4 : ¬ IsHurwitzOp (lyapunovLeftRightCLM A + Φ.toContinuousLinearMap) := by
    intro hhur
    have hw_eig :
        (lyapunovLeftRightCLM A + Φ.toContinuousLinearMap).complexify wJ = (8 : ℂ) • wJ := by
      apply TauCeti.Complexification.ext <;> ext i j
      · simp [wJ, A, Φ, hJ_skew]; ring
      · simp [wJ]
    have hmem : (8 : ℂ) ∈
        spectrum ℂ (lyapunovLeftRightCLM A + Φ.toContinuousLinearMap).complexify := by
      rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum]
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hw_eig, hwJ_ne⟩
    have hre := hhur (8 : ℂ) hmem; norm_num at hre
  have hnot5 : ¬ spectralRadius ℂ
      ((Ring.inverse (lyapunovLeftRightCLM A)).comp Φ.toContinuousLinearMap).complexify < 1 := by
    intro hsr
    have hLA_J : (lyapunovLeftRightCLM A) J = (-2 : ℝ) • J := by ext i j; simp [A]; ring
    have hinv_J : Ring.inverse (lyapunovLeftRightCLM A) J = (-1 / 2 : ℝ) • J := by
      have hinv := congrArg (fun g : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ ↦ g J)
        (Ring.inverse_mul_cancel (lyapunovLeftRightCLM A)
          (isUnit_lyapunovLeftRightCLM_of_isHurwitzStable isHurwitzStable_neg_one_finTwo))
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self,
        hLA_J, map_smul] at hinv
      calc Ring.inverse (lyapunovLeftRightCLM A) J
          = (-1 / 2 : ℝ) • ((-2 : ℝ) • Ring.inverse (lyapunovLeftRightCLM A) J) := by
              rw [smul_smul]; norm_num
        _ = (-1 / 2 : ℝ) • J := by rw [hinv]
    have hw_eig :
        ((Ring.inverse (lyapunovLeftRightCLM A)).comp Φ.toContinuousLinearMap).complexify wJ =
          (-5 : ℂ) • wJ := by
      apply TauCeti.Complexification.ext <;> ext i j
      · have hPhi : Φ J = (10 : ℝ) • J := by ext a b; simp [Φ, hJ_skew]; ring
        have hcomp : Ring.inverse (lyapunovLeftRightCLM A) (Φ J) = (-5 : ℝ) • J := by
          rw [hPhi, map_smul, hinv_J, smul_smul]; norm_num
        simp only [ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.comp_apply,
          LinearMap.coe_toContinuousLinearMap', wJ, TauCeti.Complexification.ofReal_re,
          TauCeti.Complexification.ofReal_im, TauCeti.Complexification.smul_re, hcomp]
        simp
      · simp [wJ]
    have hmem : (-5 : ℂ) ∈ spectrum ℂ
        ((Ring.inverse (lyapunovLeftRightCLM A)).comp Φ.toContinuousLinearMap).complexify := by
      rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum]
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hw_eig, hwJ_ne⟩
    have hle : (5 : ℝ≥0∞) ≤ spectralRadius ℂ
        ((Ring.inverse (lyapunovLeftRightCLM A)).comp Φ.toContinuousLinearMap).complexify := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le (-5 : ℂ) hmem (by rw [eNorm_eq_nnNorm]; norm_num)
    exact not_lt_of_ge hle (hsr.trans (by norm_num))
  exact ⟨hpos, h1, h2, h3, hnot4, hnot5⟩

end FinTwoWitnesses

end Matrix
