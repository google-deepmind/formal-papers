module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Euclidean (Frobenius) Projection onto the Positive Semidefinite Cone

This module develops the spectral positive and negative parts of a Hermitian matrix
`A : Matrix n n 𝕜` over an `RCLike` field `𝕜` (`ℝ` or `ℂ`), together with Higham's (1988)
Euclidean (Frobenius) nearest positive semidefinite matrix theorem, variational inequality,
Pythagorean inequality, firm nonexpansiveness, diagonal perturbation bounds, and `Fin 2`
witnesses.

All norms and inner products use Mathlib's and TauCeti's canonical scoped Frobenius structure
`Matrix.Norms.Frobenius` (`⟪A, B⟫_𝕜 = (Aᴴ * B).trace` and
`‖A‖ = √(∑ i, ∑ j, ‖A i j‖ ^ 2)`). The spectral positive part is defined via Mathlib's
Hermitian continuous functional calculus `hA.cfc (fun t : ℝ ↦ max t 0)`, agreeing with
`cfc (fun t : ℝ ↦ max t 0) A` and `CFC.posPart` (`A⁺`) under `MatrixOrder`.

## Main declarations

- **Spectral positive and negative parts**:
  `Matrix.IsHermitian.posSemidefPart`, `Matrix.IsHermitian.posSemidefPart_def`,
  `Matrix.IsHermitian.posSemidefPart_eq_cfc`, `Matrix.IsHermitian.posSemidefPart_eq_posPart`,
  `Matrix.IsHermitian.posSemidefPart_eq_conjStarAlgAut`,
  `Matrix.IsHermitian.posSemidef_posSemidefPart`,
  `Matrix.IsHermitian.isHermitian_posSemidefPart`,
  `Matrix.IsHermitian.posSemidefPart_neg_eq_negPart`,
  `Matrix.IsHermitian.posSemidefPart_sub_neg`,
  `Matrix.IsHermitian.posSemidefPart_mul_neg`,
  `Matrix.IsHermitian.neg_mul_posSemidefPart`,
  `Matrix.IsHermitian.posSemidefPart_sub_self`,
  `Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef`,
  `Matrix.IsHermitian.posSemidefPart_eq_self_iff`,
  `Matrix.IsHermitian.posSemidefPart_eq_zero_iff`,
  `Matrix.IsHermitian.posSemidefPart_idempotent`,
  `Matrix.IsHermitian.posSemidefPart_zero`,
  `Matrix.IsHermitian.posSemidefPart_one`,
  `Matrix.IsHermitian.posSemidefPart_diagonal`,
  `Matrix.IsHermitian.posSemidefPart_smul`,
  `Matrix.IsHermitian.toEuclideanLin_posSemidefPart_apply_of_apply_eq_smul`,
  `Matrix.IsHermitian.charpoly_posSemidefPart`,
  `Matrix.IsHermitian.eigenvalues₀_posSemidefPart`.
- **Frobenius inner product and Higham's projection theorem**:
  `Matrix.PosSemidef.re_frobenius_inner_nonneg`,
  `Matrix.IsHermitian.frobenius_inner_posSemidefPart_neg`,
  `Matrix.IsHermitian.re_frobenius_inner_sub_posSemidefPart_nonpos`,
  `Matrix.IsHermitian.frobenius_norm_sq_add_le_of_posSemidef`,
  `Matrix.IsHermitian.frobenius_norm_sub_posSemidefPart_le`,
  `Matrix.IsHermitian.frobenius_norm_sub_posSemidefPart_eq_iff`,
  `Matrix.IsHermitian.frobenius_norm_posSemidefPart_sub_le_of_posSemidef`,
  `Matrix.IsHermitian.firmly_nonexpansive_posSemidefPart`,
  `Matrix.IsHermitian.frobenius_norm_posSemidefPart_sub_le`.
- **Diagonal entry and Weyl perturbation corollaries**:
  `Matrix.sum_norm_diag_sq_le_frobenius_norm_sq`,
  `Matrix.norm_diag_le_frobenius_norm`,
  `Matrix.abs_diag_le_frobenius_norm`,
  `Matrix.IsHermitian.norm_diag_posSemidefPart_sub_le`,
  `Matrix.IsHermitian.abs_diag_posSemidefPart_sub_le`,
  `Matrix.IsHermitian.le_posSemidefPart_diag_sub_of_posSemidef`,
  `Matrix.IsHermitian.l2_opNorm_posSemidefPart_neg_le_of_posSemidef`,
  `Matrix.IsHermitian.diag_posSemidefPart_sub_le_l2_opNorm_of_posSemidef`.
- **Nontrivial `Fin 2` witness**:
  `Matrix.exists_indefinite_posSemidefPart_witness_fin_two`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Spectral Positive Part of a Hermitian Matrix -/

section PosSemidefPart

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The spectral positive part $A_+ = f_+(A)$ of a Hermitian matrix `A : Matrix n n 𝕜`, where
$f_+(t) = \max(t, 0)$, defined via the continuous functional calculus. It coincides with the
spectral diagonalization $U\,\mathrm{diag}(\max(\lambda_i, 0))\,U^*$ and with `CFC.posPart`
under `MatrixOrder`. -/
def IsHermitian.posSemidefPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) : Matrix n n 𝕜 :=
  hA.cfc (fun t : ℝ ↦ max t 0)

/-- Definitional expansion of `Matrix.IsHermitian.posSemidefPart` via `Matrix.IsHermitian.cfc`. -/
theorem IsHermitian.posSemidefPart_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart = hA.cfc (fun t : ℝ ↦ max t 0) := rfl

/-- The spectral positive part equals `cfc (fun t : ℝ ↦ max t 0) A`. -/
theorem IsHermitian.posSemidefPart_eq_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart = cfc (fun t : ℝ ↦ max t 0) A :=
  (hA.cfc_eq (fun t : ℝ ↦ max t 0)).symm

/-- The spectral positive part agrees with the C⋆-algebraic positive part `A⁺` (`CFC.posPart`)
under the Loewner order `MatrixOrder`. -/
theorem IsHermitian.posSemidefPart_eq_posPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart = A⁺ := by
  rw [posSemidefPart_eq_cfc, CFC.posPart_def, cfcₙ_eq_cfc]
  exact cfc_congr fun t _ ↦ rfl

/-- Spectral diagonalization of `hA.posSemidefPart` in the eigenvector unitary basis of `A`. -/
theorem IsHermitian.posSemidefPart_eq_conjStarAlgAut {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart =
      Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ (fun t : ℝ ↦ max t 0) ∘ hA.eigenvalues)) := rfl

/-- The spectral positive part of a Hermitian matrix is positive semidefinite. -/
theorem IsHermitian.posSemidef_posSemidefPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart.PosSemidef := by
  rw [hA.posSemidefPart_eq_posPart]
  exact nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)

/-- The spectral positive part of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.isHermitian_posSemidefPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart.IsHermitian :=
  hA.posSemidef_posSemidefPart.isHermitian

/-- The spectral positive part of `-A` equals the C⋆-algebraic negative part `A⁻`. -/
theorem IsHermitian.posSemidefPart_neg_eq_negPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.neg.posSemidefPart = A⁻ := by
  rw [hA.neg.posSemidefPart_eq_posPart, CFC.posPart_neg]

/-- Jordan decomposition of a Hermitian matrix: `A = A_+ - (-A)_+`. -/
theorem IsHermitian.posSemidefPart_sub_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart - hA.neg.posSemidefPart = A := by
  rw [hA.posSemidefPart_eq_posPart, hA.posSemidefPart_neg_eq_negPart]
  exact CFC.posPart_sub_negPart A hA.isSelfAdjoint

/-- Left product orthogonality of positive and negative spectral parts: `A_+ * (-A)_+ = 0`. -/
@[simp]
theorem IsHermitian.posSemidefPart_mul_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart * hA.neg.posSemidefPart = 0 := by
  rw [hA.posSemidefPart_eq_posPart, hA.posSemidefPart_neg_eq_negPart]
  exact CFC.posPart_mul_negPart A

/-- Right product orthogonality of negative and positive spectral parts: `(-A)_+ * A_+ = 0`. -/
@[simp]
theorem IsHermitian.neg_mul_posSemidefPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.neg.posSemidefPart * hA.posSemidefPart = 0 := by
  rw [hA.posSemidefPart_eq_posPart, hA.posSemidefPart_neg_eq_negPart]
  exact CFC.negPart_mul_posPart A

/-- A Hermitian matrix satisfies `A ≤ A_+` in the Loewner order, i.e., `A_+ - A` is positive
semidefinite (in fact `A_+ - A = (-A)_+`). -/
theorem IsHermitian.posSemidefPart_sub_self {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart - A = hA.neg.posSemidefPart := by
  have h := hA.posSemidefPart_sub_neg
  calc hA.posSemidefPart - A
      = hA.posSemidefPart - (hA.posSemidefPart - hA.neg.posSemidefPart) := by rw [h]
    _ = hA.neg.posSemidefPart := sub_sub_cancel _ _

/-- A Hermitian matrix is fixed by `posSemidefPart` if and only if it is positive semidefinite. -/
@[simp]
theorem IsHermitian.posSemidefPart_eq_self_iff {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart = A ↔ A.PosSemidef := by
  rw [hA.posSemidefPart_eq_posPart, CFC.posPart_eq_self, nonneg_iff_posSemidef]

/-- Every positive semidefinite matrix equals its spectral positive part. -/
theorem IsHermitian.posSemidefPart_eq_self_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    hA.isHermitian.posSemidefPart = A :=
  hA.isHermitian.posSemidefPart_eq_self_iff.mpr hA

/-- The spectral positive part vanishes if and only if `-A` is positive semidefinite. -/
theorem IsHermitian.posSemidefPart_eq_zero_iff {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart = 0 ↔ (-A).PosSemidef := by
  rw [hA.posSemidefPart_eq_posPart, CFC.posPart_eq_zero_iff A hA.isSelfAdjoint,
    ← neg_nonneg, nonneg_iff_posSemidef]

/-- Idempotence of the spectral positive part: `(A_+)_+ = A_+`. -/
@[simp]
theorem IsHermitian.posSemidefPart_idempotent {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.isHermitian_posSemidefPart.posSemidefPart = hA.posSemidefPart :=
  posSemidefPart_eq_self_of_posSemidef hA.posSemidef_posSemidefPart

/-- The spectral positive part of `0` is `0`. -/
@[simp]
theorem IsHermitian.posSemidefPart_zero :
    (isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian).posSemidefPart = 0 :=
  posSemidefPart_eq_self_of_posSemidef PosSemidef.zero

/-- The spectral positive part of the identity matrix `1` is `1`. -/
@[simp]
theorem IsHermitian.posSemidefPart_one :
    (isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian).posSemidefPart = 1 :=
  posSemidefPart_eq_self_of_posSemidef PosSemidef.one

/-- Positive real homogeneity of `posSemidefPart`: for `0 ≤ c`, `(c • A)_+ = c • A_+`. -/
theorem IsHermitian.posSemidefPart_smul {A : Matrix n n 𝕜} (hA : A.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) (hcA : (c • A).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]) :
    hcA.posSemidefPart = c • hA.posSemidefPart := by
  rw [hcA.posSemidefPart_eq_posPart, hA.posSemidefPart_eq_posPart,
    CFC.posPart_smul_of_nonneg hc]

/-- The spectral positive part of a real diagonal matrix is the diagonal matrix of entrywise
positive parts `fun i ↦ max (d i) 0`. -/
@[simp]
theorem IsHermitian.posSemidefPart_diagonal (d : n → ℝ)
    (hd : (diagonal (fun i ↦ (d i : 𝕜))).IsHermitian) :
    hd.posSemidefPart = diagonal (fun i ↦ ((max (d i) 0 : ℝ) : 𝕜)) := by
  refine toEuclideanLin.injective ((EuclideanSpace.basisFun n 𝕜).toBasis.ext fun k ↦ ?_)
  have heig :
      toEuclideanLin (diagonal (fun i ↦ (d i : 𝕜))) (EuclideanSpace.basisFun n 𝕜 k) =
      (d k : 𝕜) • EuclideanSpace.basisFun n 𝕜 k := by
    ext j
    simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hd.posSemidefPart_eq_cfc, hd.toEuclideanLin_cfc_apply_of_apply_eq_smul _ heig]
  ext j
  simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

/-- On an eigenvector of `A` with real eigenvalue `μ`, `hA.posSemidefPart` acts by `max μ 0`. -/
theorem IsHermitian.toEuclideanLin_posSemidefPart_apply_of_apply_eq_smul {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {μ : ℝ} {x : EuclideanSpace 𝕜 n}
    (hx : toEuclideanLin A x = (μ : 𝕜) • x) :
    toEuclideanLin hA.posSemidefPart x = ((max μ 0 : ℝ) : 𝕜) • x := by
  rw [hA.posSemidefPart_eq_cfc]
  exact hA.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun t : ℝ ↦ max t 0) hx

/-- Characteristic polynomial of `hA.posSemidefPart`: its roots are `max (hA.eigenvalues i) 0`. -/
theorem IsHermitian.charpoly_posSemidefPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart.charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((max (hA.eigenvalues i) 0 : ℝ) : 𝕜)) := by
  rw [hA.posSemidefPart_eq_cfc]
  exact hA.charpoly_cfc_eq (fun t : ℝ ↦ max t 0)

/-- The decreasingly sorted eigenvalues of `hA.posSemidefPart` are `max (hA.eigenvalues₀ k) 0`. -/
theorem IsHermitian.eigenvalues₀_posSemidefPart {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) :
    hA.isHermitian_posSemidefPart.eigenvalues₀ k = max (hA.eigenvalues₀ k) 0 := by
  have hanti : Antitone (fun i : Fin (Fintype.card n) ↦ max (hA.eigenvalues₀ i) 0) :=
    fun _ _ hij ↦ max_le_max_right 0 (hA.eigenvalues₀_antitone hij)
  have hroots : hA.posSemidefPart.charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ fun i ↦ max (hA.eigenvalues₀ i) 0) Finset.univ.val := by
    rw [hA.charpoly_posSemidefPart, Polynomial.roots_prod]
    · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
      have hbind : (Finset.univ.val.bind fun a : n ↦
            ({((max (hA.eigenvalues a) 0 : ℝ) : 𝕜)} : Multiset 𝕜)) =
          Multiset.map (fun a : n ↦ ((max (hA.eigenvalues a) 0 : ℝ) : 𝕜))
            Finset.univ.val := by
        simp [Multiset.bind_singleton]
      simp only [Polynomial.roots_X_sub_C]
      rw [hbind]
      have hfun : (fun a : n ↦ ((max (hA.eigenvalues a) 0 : ℝ) : 𝕜)) =
          (RCLike.ofReal ∘ fun i ↦ max (hA.eigenvalues₀ i) 0) ∘ e.symm := by
        funext a; rfl
      rw [hfun, ← Multiset.map_map]
      congr 1
      have hmap : Multiset.map e.symm (Finset.univ : Finset n).val =
          (Finset.univ.map e.symm.toEmbedding).val := rfl
      rw [hmap, Finset.map_univ_equiv]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hlist : List.ofFn hA.isHermitian_posSemidefPart.eigenvalues₀ =
      List.ofFn (fun i : Fin (Fintype.card n) ↦ max (hA.eigenvalues₀ i) 0) := by
    rw [← hA.isHermitian_posSemidefPart.sort_roots_charpoly_eq_eigenvalues₀, hroots,
      Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Multiset.coe_sort]
    simp only [Function.comp_def, RCLike.ofReal_re]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq]
    exact List.sortedGE_iff_pairwise.mp hanti.sortedGE_ofFn
  exact congrFun (List.ofFn_injective hlist) k

end PosSemidefPart

/-! ### 2. Frobenius Inner Product and Higham's PSD Projection Theorem -/

section HighamProjection

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

open scoped Matrix.Norms.Frobenius

/-- For positive semidefinite matrices `X` and `Y` over `𝕜`, the real part of their Frobenius
inner product `RCLike.re ⟪X, Y⟫_𝕜 = RCLike.re (Xᴴ * Y).trace` is nonnegative. -/
theorem PosSemidef.re_frobenius_inner_nonneg {X Y : Matrix n n 𝕜}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ RCLike.re ⟪X, Y⟫_𝕜 := by
  classical
  rw [frobenius_inner_eq_trace_conjTranspose_mul, hX.isHermitian.eq]
  have htr : (X * Y).trace = (cfc (fun t : ℝ ↦ t) X * cfc (fun t : ℝ ↦ t) Y).trace := by
    rw [cfc_id' ℝ X hX.isHermitian.isSelfAdjoint, cfc_id' ℝ Y hY.isHermitian.isSelfAdjoint]
  rw [htr, hX.isHermitian.re_trace_cfc_mul_cfc hY.isHermitian
    (fun t : ℝ ↦ t) (fun t : ℝ ↦ t)]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hx : 0 ≤ hX.isHermitian.eigenvalues i := hX.eigenvalues_nonneg i
  have hy : 0 ≤ hY.isHermitian.eigenvalues j := hY.eigenvalues_nonneg j
  exact mul_nonneg (mul_nonneg hx hy) (sq_nonneg _)

variable [DecidableEq n]

/-- Orthogonality of the positive and negative spectral parts in the Frobenius inner product:
`⟪A_+, (-A)_+⟫_𝕜 = 0`. -/
theorem IsHermitian.frobenius_inner_posSemidefPart_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ⟪hA.posSemidefPart, hA.neg.posSemidefPart⟫_𝕜 = 0 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, hA.isHermitian_posSemidefPart.eq,
    hA.posSemidefPart_mul_neg, trace_zero]

/-- **Variational inequality for the PSD projection**: for any Hermitian `A` and positive
semidefinite `B`, `RCLike.re ⟪A - A_+, B - A_+⟫_𝕜 ≤ 0`. -/
theorem IsHermitian.re_frobenius_inner_sub_posSemidefPart_nonpos {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    RCLike.re ⟪A - hA.posSemidefPart, B - hA.posSemidefPart⟫_𝕜 ≤ 0 := by
  have hsub : A - hA.posSemidefPart = -hA.neg.posSemidefPart := by
    rw [← neg_sub hA.posSemidefPart A, hA.posSemidefPart_sub_self]
  rw [hsub, inner_neg_left, inner_sub_right,
    inner_eq_zero_symm.mp hA.frobenius_inner_posSemidefPart_neg, sub_zero, map_neg]
  exact neg_nonpos.mpr (hA.neg.posSemidef_posSemidefPart.re_frobenius_inner_nonneg hB)

/-- **Pythagorean inequality for the PSD projection**: for any Hermitian `A` and positive
semidefinite `B`, `‖A - A_+‖_F² + ‖A_+ - B‖_F² ≤ ‖A - B‖_F²`. -/
theorem IsHermitian.frobenius_norm_sq_add_le_of_posSemidef {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    ‖A - hA.posSemidefPart‖ ^ 2 + ‖hA.posSemidefPart - B‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
  have hsplit : A - B = (A - hA.posSemidefPart) - (B - hA.posSemidefPart) := by abel
  have hnorm : ‖B - hA.posSemidefPart‖ = ‖hA.posSemidefPart - B‖ := norm_sub_rev B _
  have hexp : ‖A - B‖ ^ 2 = ‖A - hA.posSemidefPart‖ ^ 2 -
      2 * RCLike.re ⟪A - hA.posSemidefPart, B - hA.posSemidefPart⟫_𝕜 +
      ‖hA.posSemidefPart - B‖ ^ 2 := by
    rw [hsplit, norm_sub_sq (𝕜 := 𝕜), hnorm]
  linarith [hA.re_frobenius_inner_sub_posSemidefPart_nonpos hB]

/-- **Higham's nearest PSD matrix theorem (best approximation)**: for any Hermitian `A` and
positive semidefinite `B`, `‖A - A_+‖_F ≤ ‖A - B‖_F`. -/
theorem IsHermitian.frobenius_norm_sub_posSemidefPart_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    ‖A - hA.posSemidefPart‖ ≤ ‖A - B‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [hA.frobenius_norm_sq_add_le_of_posSemidef hB, sq_nonneg ‖hA.posSemidefPart - B‖]

/-- **Uniqueness of the best PSD approximation**: for Hermitian `A` and positive semidefinite `B`,
`‖A - B‖_F = ‖A - A_+‖_F` if and only if `B = A_+`. -/
theorem IsHermitian.frobenius_norm_sub_posSemidefPart_eq_iff {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    ‖A - B‖ = ‖A - hA.posSemidefPart‖ ↔ B = hA.posSemidefPart := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := hA.frobenius_norm_sq_add_le_of_posSemidef hB
  rw [heq] at hpyth
  have hsq0 : ‖hA.posSemidefPart - B‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm

/-- **Nonexpansiveness relative to any positive semidefinite matrix**: for any Hermitian `A` and
positive semidefinite `B`, `‖A_+ - B‖_F ≤ ‖A - B‖_F`. -/
theorem IsHermitian.frobenius_norm_posSemidefPart_sub_le_of_posSemidef {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    ‖hA.posSemidefPart - B‖ ≤ ‖A - B‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [hA.frobenius_norm_sq_add_le_of_posSemidef hB, sq_nonneg ‖A - hA.posSemidefPart‖]

/-- **Firm nonexpansiveness of the PSD projection**: for any two Hermitian matrices `A` and `B`,
`‖A_+ - B_+‖_F² ≤ RCLike.re ⟪A - B, A_+ - B_+⟫_𝕜`. -/
theorem IsHermitian.firmly_nonexpansive_posSemidefPart {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖hA.posSemidefPart - hB.posSemidefPart‖ ^ 2 ≤
      RCLike.re ⟪A - B, hA.posSemidefPart - hB.posSemidefPart⟫_𝕜 := by
  have h1 := hA.re_frobenius_inner_sub_posSemidefPart_nonpos hB.posSemidef_posSemidefPart
  have h2 := hB.re_frobenius_inner_sub_posSemidefPart_nonpos hA.posSemidef_posSemidefPart
  have h1' :
      RCLike.re ⟪hA.posSemidefPart - A, hA.posSemidefPart - hB.posSemidefPart⟫_𝕜 ≤ 0 := by
    have heq : ⟪hA.posSemidefPart - A, hA.posSemidefPart - hB.posSemidefPart⟫_𝕜 =
        ⟪A - hA.posSemidefPart, hB.posSemidefPart - hA.posSemidefPart⟫_𝕜 := by
      rw [← neg_sub A hA.posSemidefPart, ← neg_sub hB.posSemidefPart hA.posSemidefPart,
        inner_neg_left, inner_neg_right, neg_neg]
    rwa [heq]
  have hsum : RCLike.re ⟪(hA.posSemidefPart - A) + (B - hB.posSemidefPart),
      hA.posSemidefPart - hB.posSemidefPart⟫_𝕜 ≤ 0 := by
    rw [inner_add_left, map_add]
    linarith
  have hdecomp : (hA.posSemidefPart - A) + (B - hB.posSemidefPart) =
      (hA.posSemidefPart - hB.posSemidefPart) - (A - B) := by abel
  rw [hdecomp, inner_sub_left, map_sub, inner_self_eq_norm_sq (𝕜 := 𝕜)] at hsum
  linarith

/-- **Global nonexpansiveness of the PSD projection**: for any two Hermitian matrices `A` and `B`,
`‖A_+ - B_+‖_F ≤ ‖A - B‖_F`. -/
theorem IsHermitian.frobenius_norm_posSemidefPart_sub_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖hA.posSemidefPart - hB.posSemidefPart‖ ≤ ‖A - B‖ := by
  have hfirm := hA.firmly_nonexpansive_posSemidefPart hB
  have hcs : RCLike.re ⟪A - B, hA.posSemidefPart - hB.posSemidefPart⟫_𝕜 ≤
      ‖A - B‖ * ‖hA.posSemidefPart - hB.posSemidefPart‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hle : ‖hA.posSemidefPart - hB.posSemidefPart‖ ^ 2 ≤
      ‖A - B‖ * ‖hA.posSemidefPart - hB.posSemidefPart‖ := hfirm.trans hcs
  by_cases h0 : ‖hA.posSemidefPart - hB.posSemidefPart‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖hA.posSemidefPart - hB.posSemidefPart‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

end HighamProjection

/-! ### 3. Diagonal Entry and Weyl Perturbation Corollaries -/

section DiagonalCorollaries

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

open scoped Matrix.Norms.Frobenius

/-- The sum of squared norms of diagonal entries is bounded by the squared Frobenius norm. -/
theorem sum_norm_diag_sq_le_frobenius_norm_sq (M : Matrix n n 𝕜) :
    ∑ i : n, ‖M i i‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have hsq : ‖M‖ ^ 2 = ∑ i : n, ∑ j : n, ‖M i j‖ ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two]
  rw [hsq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.single_le_sum (f := fun j ↦ ‖M i j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Every diagonal entry of a matrix has norm at most its Frobenius norm. -/
theorem norm_diag_le_frobenius_norm (M : Matrix n n 𝕜) (i : n) :
    ‖M i i‖ ≤ ‖M‖ :=
  norm_apply_le_frobenius_norm M i i

/-- Every diagonal entry of a real matrix has absolute value at most its Frobenius norm. -/
theorem abs_diag_le_frobenius_norm (M : Matrix n n ℝ) (i : n) :
    |M i i| ≤ ‖M‖ := by
  simpa only [Real.norm_eq_abs] using norm_diag_le_frobenius_norm M i

variable [DecidableEq n]

/-- Diagonal perturbation bound for the PSD projection: for Hermitian `A` and PSD `B`,
`‖(A_+ - B) i i‖ ≤ ‖A - B‖_F`. -/
theorem IsHermitian.norm_diag_posSemidefPart_sub_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) (i : n) :
    ‖(hA.posSemidefPart - B) i i‖ ≤ ‖A - B‖ :=
  (norm_diag_le_frobenius_norm _ i).trans (hA.frobenius_norm_posSemidefPart_sub_le_of_posSemidef hB)

/-- Real diagonal perturbation bound for the PSD projection: for symmetric `A` and PSD `B`,
`|(A_+ - B) i i| ≤ ‖A - B‖_F`. -/
theorem IsHermitian.abs_diag_posSemidefPart_sub_le {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.PosSemidef) (i : n) :
    |(hA.posSemidefPart - B) i i| ≤ ‖A - B‖ := by
  simpa only [Real.norm_eq_abs] using hA.norm_diag_posSemidefPart_sub_le hB i

/-- Projecting a real symmetric matrix onto the PSD cone can only increase its diagonal entries:
`A i i ≤ A_+ i i`. -/
theorem IsHermitian.le_posSemidefPart_diag_sub_of_posSemidef {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (i : n) :
    0 ≤ hA.posSemidefPart i i - A i i := by
  have hdiag : hA.posSemidefPart i i - A i i = hA.neg.posSemidefPart i i := by
    have := congrFun (congrFun hA.posSemidefPart_sub_self i) i
    exact this
  rw [hdiag]
  exact hA.neg.posSemidef_posSemidefPart.diag_nonneg

end DiagonalCorollaries

section WeylBound

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- **Weyl operator-norm bound for the negative spectral part**: if `A` is Hermitian and `B` is
positive semidefinite, then `‖(-A)_+‖_{2→2} ≤ ‖B - A‖_{2→2}`. -/
theorem IsHermitian.l2_opNorm_posSemidefPart_neg_le_of_posSemidef {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    ‖hA.neg.posSemidefPart‖ ≤ ‖B - A‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim hA.neg.posSemidefPart 0, norm_zero]
    exact norm_nonneg _
  · rw [hA.neg.posSemidef_posSemidefPart.l2_opNorm_eq_eigenvalues₀_zero,
      hA.neg.eigenvalues₀_posSemidefPart]
    refine max_le ?_ (norm_nonneg _)
    set μ : ℝ := hA.neg.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    have hmem : μ ∈ spectrum ℝ (-A) := by
      rw [hA.neg.spectrum_real_eq_range_eigenvalues]
      exact ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩,
        hA.neg.eigenvalues_apply_equivOfCardEq _⟩
    have hneg_mem : -μ ∈ spectrum ℝ A := by
      rw [spectrum.mem_iff] at hmem ⊢
      rw [show algebraMap ℝ (Matrix n n 𝕜) (-μ) - A = -(algebraMap ℝ (Matrix n n 𝕜) μ - -A) by
        rw [map_neg]; abel, IsUnit.neg_iff]
      exact hmem
    rw [hA.spectrum_real_eq_range_eigenvalues] at hneg_mem
    obtain ⟨j, hj⟩ := hneg_mem
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have hweyl := hB.isHermitian.abs_eigenvalues₀_sub_le_norm hA (e.symm j)
    have hBj : 0 ≤ hB.isHermitian.eigenvalues₀ (e.symm j) := hB.eigenvalues₀_nonneg (e.symm j)
    have hAj : hA.eigenvalues₀ (e.symm j) = -μ := by
      simpa only [IsHermitian.eigenvalues, e] using hj
    have hle := (abs_le.mp hweyl).2
    linarith

/-- For real symmetric `A` and positive semidefinite `B`, the diagonal increase from PSD
projection satisfies `0 ≤ A_+ i i - A i i ≤ ‖B - A‖_{2→2}`. -/
theorem IsHermitian.diag_posSemidefPart_sub_le_l2_opNorm_of_posSemidef {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.PosSemidef) (i : n) :
    hA.posSemidefPart i i - A i i ≤ ‖B - A‖ := by
  have hdiag : hA.posSemidefPart i i - A i i = hA.neg.posSemidefPart i i := by
    exact congrFun (congrFun hA.posSemidefPart_sub_self i) i
  rw [hdiag]
  have hnn : 0 ≤ hA.neg.posSemidefPart i i := hA.neg.posSemidef_posSemidefPart.diag_nonneg
  calc hA.neg.posSemidefPart i i
      = ‖hA.neg.posSemidefPart i i‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    _ ≤ ‖hA.neg.posSemidefPart‖ := norm_apply_le_l2_opNorm _ i i
    _ ≤ ‖B - A‖ := hA.l2_opNorm_posSemidefPart_neg_le_of_posSemidef hB

end WeylBound

/-! ### 4. Nontrivial `Fin 2` Witness -/

section Witness

open scoped Matrix.Norms.Frobenius

/-- Concrete `Fin 2` non-vacuity witness: `A = diag(2, -1)` is real symmetric and indefinite,
its PSD projection is `A_+ = diag(2, 0) ≠ A`, `A_+` is positive semidefinite, and its Frobenius
distance to `A` is `1`, strictly smaller than `‖A - 0‖_F = √5`. -/
theorem exists_indefinite_posSemidefPart_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian),
      hA.posSemidefPart ≠ A ∧
      hA.posSemidefPart.PosSemidef ∧
      ‖A - hA.posSemidefPart‖ = 1 ∧
      ‖A - hA.posSemidefPart‖ < ‖A - (0 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
  let d : Fin 2 → ℝ := ![2, -1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  have hA : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hproj : hA.posSemidefPart = diagonal (fun i : Fin 2 ↦ max (d i) 0) :=
    hA.posSemidefPart_diagonal d
  have hne : hA.posSemidefPart ≠ A := by
    intro heq
    have h11 := congrFun (congrFun heq 1) 1
    simp [A, d] at h11
  have hdiff : A - hA.posSemidefPart = diagonal (fun i : Fin 2 ↦ d i - max (d i) 0) := by
    rw [hproj, diagonal_sub]
  have hnorm1 : ‖A - hA.posSemidefPart‖ = 1 := by
    rw [hdiff, frobenius_norm_diagonal, PiLp.norm_eq_of_L2]
    simp [d, Fin.sum_univ_two]
  have hnorm0 : 1 < ‖A - (0 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
    rw [sub_zero, frobenius_norm_diagonal, PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin 2, ‖d i‖ ^ 2 = 5 := by
      simp [d, Fin.sum_univ_two]
      norm_num
    rw [hsum]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  exact ⟨A, hA, hne, hA.posSemidef_posSemidefPart, hnorm1, hnorm1.symm ▸ hnorm0⟩

end Witness

end Matrix
