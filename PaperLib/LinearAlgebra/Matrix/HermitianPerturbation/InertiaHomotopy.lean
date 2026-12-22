module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.LinearAlgebra.Matrix.Signature

import Mathlib.LinearAlgebra.Eigenspace.Zero
import PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.Weyl
import PaperLib.LinearAlgebra.QuadraticForm.Signature

/-!
# Inertia Triple, Spectral Eigenvalue-Count Bridge, and Homotopy Invariance

This module develops the full inertia triple `(n₊, n₋, n₀)` of real square matrices, the
spectral-theorem eigenvalue-count characterization for real symmetric matrices, homotopy
zero-crossing and inertia-invariance theorems along continuous paths of real symmetric matrices,
and a concrete `Fin 2` real symmetric witness, all proved under standard Lean axioms:

1. **Matrix inertia triple API**:
   `PaperLib.Matrix.inertia A` is defined as
   `(_root_.sigPos A.toQuadraticForm', _root_.sigNeg A.toQuadraticForm',`
   `Module.finrank ℝ A.toQuadraticForm'.radical)`, together with `PaperLib.Matrix.inertia_def`,
   `PaperLib.Matrix.inertia_eq_iff`, `PaperLib.Matrix.inertia_eq_of_equivalent`,
   `PaperLib.Matrix.inertia_transpose`, `PaperLib.Matrix.inertia_neg`,
   `PaperLib.Matrix.inertia_zero`, `PaperLib.Matrix.inertia_of_isEmpty`,
   `PaperLib.Matrix.inertia_congr`, `PaperLib.Matrix.inertia_inv_of_isSymm`,
   `PaperLib.Matrix.inertia_fromBlocks_zero`, `PaperLib.Matrix.inertia_blockDiagonal'`,
   `PaperLib.Matrix.inertia_smul_of_pos`, and `PaperLib.Matrix.inertia_smul_of_neg`.
2. **Spectral-theorem eigenvalue-count bridge for real symmetric matrices**:
   for `hA : A.IsSymm`, Sylvester's law of inertia applied to the spectral theorem yields
   `PaperLib.Matrix.IsSymm.equivalent_weightedSumSquares_eigenvalues`, identifying `sigPos`,
   `sigNeg`, and `finrank radical` with the counts of positive, negative, and zero eigenvalues
   (`PaperLib.Matrix.IsSymm.sigPos_eq_card_pos`, `PaperLib.Matrix.IsSymm.sigNeg_eq_card_neg`,
   `PaperLib.Matrix.IsSymm.finrank_radical_eq_card_zero`), characterizing invertible symmetric
   inertia (`PaperLib.Matrix.IsSymm.inertia_eq_of_isUnit`), establishing sign thresholds for the
   decreasingly sorted eigenvalues `PaperLib.Matrix.IsSymm.eigenvalues₀ hA`
   (`PaperLib.Matrix.IsSymm.eigenvalues₀_pos_of_lt_sigPos`,
   `PaperLib.Matrix.IsSymm.eigenvalues₀_neg_of_sigPos_le`), and equating
   `Module.finrank ℝ (LinearMap.ker A.mulVecLin)` with the multiplicity of `0` in
   `PaperLib.Matrix.IsSymm.eigenvalues₀ hA`
   (`PaperLib.Matrix.IsSymm.finrank_ker_eq_card_eigenvalues₀_eq_zero`).
3. **Homotopy zero-crossing and inertia-invariance theorems**:
   along any continuous path `V : ℝ → Matrix (Fin m) (Fin m) ℝ` that is symmetric on `[0, 1]` and
   invertible at the endpoints, symmetrization `W θ = (1 / 2 : ℝ) • (V θ + (V θ)ᵀ)` and
   intermediate-value zero crossings of sorted eigenvalues produce a finite set `S ⊆ (0, 1)` of
   singular parameters whose kernel nullities sum to at least
   `|(sigPos (V 0) : ℤ) - sigPos (V 1)|`
   (`PaperLib.Matrix.IsSymm.exists_finset_zero_crossing_sum_finrank_ker`), yielding singularity
   whenever inertia changes (`PaperLib.Matrix.IsSymm.exists_not_isUnit_of_inertia_ne`) and
   inertia invariance along paths of invertible real symmetric matrices
   (`PaperLib.Matrix.IsSymm.inertia_eq_of_forall_isUnit`).
4. **Internal `Fin 2` real symmetric homotopy sanity check**:
   a private `Fin 2` example verifies the non-diagonal continuous family
   `V θ = !![2 - 4 * θ, 1; 1, 2 - 4 * θ]` traversing all five inertia triples `(2, 0, 0)`,
   `(1, 0, 1)`, `(1, 1, 0)`, `(0, 1, 1)`, and `(0, 2, 0)` across `θ ∈ [0, 1]` with singular
   crossings at `θ = 1 / 4` and `θ = 3 / 4`.

## Main definitions

- `PaperLib.Matrix.inertia`
- `PaperLib.Matrix.IsSymm.eigenvalues₀`
- `PaperLib.Matrix.IsSymm.eigenvalues`

## Main results

- `PaperLib.Matrix.inertia_def`, `PaperLib.Matrix.inertia_eq_iff`,
  `PaperLib.Matrix.inertia_eq_of_equivalent`
- `PaperLib.Matrix.inertia_transpose`, `PaperLib.Matrix.inertia_neg`,
  `PaperLib.Matrix.inertia_zero`, `PaperLib.Matrix.inertia_of_isEmpty`
- `PaperLib.Matrix.inertia_congr`, `PaperLib.Matrix.inertia_inv_of_isSymm`
- `PaperLib.Matrix.inertia_fromBlocks_zero`, `PaperLib.Matrix.inertia_blockDiagonal'`
- `PaperLib.Matrix.inertia_smul_of_pos`, `PaperLib.Matrix.inertia_smul_of_neg`
- `PaperLib.Matrix.IsSymm.equivalent_weightedSumSquares_eigenvalues`
- `PaperLib.Matrix.IsSymm.sigPos_eq_card_pos`, `PaperLib.Matrix.IsSymm.sigNeg_eq_card_neg`,
  `PaperLib.Matrix.IsSymm.finrank_radical_eq_card_zero`,
  `PaperLib.Matrix.IsSymm.inertia_eq_of_isUnit`
- `PaperLib.Matrix.IsSymm.eigenvalues₀_pos_of_lt_sigPos`,
  `PaperLib.Matrix.IsSymm.eigenvalues₀_neg_of_sigPos_le`,
  `PaperLib.Matrix.IsSymm.finrank_ker_eq_card_eigenvalues₀_eq_zero`
- `PaperLib.Matrix.IsSymm.exists_finset_zero_crossing_sum_finrank_ker`
- `PaperLib.Matrix.IsSymm.exists_not_isUnit_of_inertia_ne`
- `PaperLib.Matrix.IsSymm.inertia_eq_of_forall_isUnit`

## References

- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2012, `doi:10.1017/cbo9781139020411`, ISBN 978-0-521-54823-6.
- Tosio Kato, *Perturbation Theory for Linear Operators*, Springer, 1995,
  `doi:10.1007/978-3-642-66282-9`.
* Andy Wathen, *On complex eigenvalues of a real nonsymmetric matrix*, arXiv:2503.18501 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Matrix Inertia Triple API -/

section InertiaAPI

/-- The inertia triple `(n₊, n₋, n₀)` of a real square matrix `A`, consisting of the positive index
of inertia, the negative index of inertia, and the radical dimension (nullity) of the associated
quadratic form `x ↦ x ⬝ᵥ A *ᵥ x`. -/
noncomputable def inertia {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℕ × ℕ × ℕ :=
  let _ := Classical.decEq ι
  (_root_.sigPos A.toQuadraticForm', _root_.sigNeg A.toQuadraticForm',
    Module.finrank ℝ A.toQuadraticForm'.radical)

/-- Definitional unfolding of `PaperLib.Matrix.inertia` for any `DecidableEq ι` instance. -/
theorem inertia_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    inertia A = (_root_.sigPos A.toQuadraticForm', _root_.sigNeg A.toQuadraticForm',
      Module.finrank ℝ A.toQuadraticForm'.radical) := by
  dsimp only [inertia]
  rw [Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›]

/-- Two real matrices on the same finite index type have equal inertia triples if and only if
their positive indices, negative indices, and radical dimensions agree. -/
theorem inertia_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    inertia A = inertia B ↔
      _root_.sigPos A.toQuadraticForm' = _root_.sigPos B.toQuadraticForm' ∧
      _root_.sigNeg A.toQuadraticForm' = _root_.sigNeg B.toQuadraticForm' ∧
      Module.finrank ℝ A.toQuadraticForm'.radical =
        Module.finrank ℝ B.toQuadraticForm'.radical := by
  rw [inertia_def, inertia_def, Prod.mk.injEq, Prod.mk.injEq]

/-- Matrices with isometric quadratic forms have equal inertia triples. -/
theorem inertia_eq_of_equivalent {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (h : A.toQuadraticForm'.Equivalent B.toQuadraticForm') :
    inertia A = inertia B := by
  rw [inertia_def, inertia_def, h.sigPos_eq, h.sigNeg_eq, h.rank_radical_eq]

/-- The three components of `inertia A` sum to `Fintype.card ι`. -/
private theorem inertia_sum_eq_card {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    (inertia A).1 + (inertia A).2.1 + (inertia A).2.2 = Fintype.card ι := by
  classical
  simpa [inertia_def, Module.finrank_pi] using
    QuadraticForm.sigPos_add_sigNeg_add_radical (Q := A.toQuadraticForm')

/-- Transposing a real square matrix preserves its inertia triple. -/
@[simp]
theorem inertia_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    inertia Aᵀ = inertia A := by
  classical
  rw [inertia_def, inertia_def, toQuadraticForm'_transpose]

/-- Negating a real square matrix swaps its positive and negative inertia indices and preserves
its nullity. -/
@[simp]
theorem inertia_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    inertia (-A) = ((inertia A).2.1, (inertia A).1, (inertia A).2.2) := by
  classical
  rw [inertia_def, inertia_def, toQuadraticForm'_neg, sigPos_neg, sigNeg_neg,
    QuadraticMap.radical_neg]

/-- The zero matrix on `ι` has inertia `(0, 0, Fintype.card ι)`. -/
@[simp]
theorem inertia_zero {ι : Type*} [Fintype ι] :
    inertia (0 : Matrix ι ι ℝ) = (0, 0, Fintype.card ι) := by
  classical
  have h0 : (0 : Matrix ι ι ℝ).toQuadraticForm' = 0 := by
    ext x
    simp [toQuadraticForm'_apply]
  have hpos : _root_.sigPos (0 : Matrix ι ι ℝ).toQuadraticForm' = 0 := by
    rw [h0, ← QuadraticForm.forall_nonpos_iff_sigPos_eq_zero]
    intro x
    simp
  have hneg : _root_.sigNeg (0 : Matrix ι ι ℝ).toQuadraticForm' = 0 := by
    rw [h0, ← QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero]
    intro x
    simp
  have hrad : Module.finrank ℝ (0 : Matrix ι ι ℝ).toQuadraticForm'.radical = Fintype.card ι := by
    have htop : (0 : QuadraticForm ℝ (ι → ℝ)).radical = ⊤ := by
      ext x
      simp [QuadraticMap.mem_radical_iff']
    rw [h0, htop, finrank_top, Module.finrank_pi]
  rw [inertia_def, hpos, hneg, hrad]

/-- Any matrix indexed by an empty type has inertia `(0, 0, 0)`. -/
@[simp]
theorem inertia_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (A : Matrix ι ι ℝ) :
    inertia A = (0, 0, 0) := by
  classical
  have hfin : Module.finrank ℝ (ι → ℝ) = 0 := by simp
  have hrad : Module.finrank ℝ A.toQuadraticForm'.radical = 0 := by
    have hle : Module.finrank ℝ A.toQuadraticForm'.radical ≤ Module.finrank ℝ (ι → ℝ) :=
      Submodule.finrank_le _
    omega
  rw [inertia_def, sigPos_of_isEmpty, sigNeg_of_isEmpty, hrad]

/-- **Sylvester's law of inertia (congruence invariance)**: congruence `A ↦ P * A * Pᵀ` by a
matrix `P` with unit determinant preserves `inertia A`. -/
theorem inertia_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsUnit P.det) (A : Matrix ι ι ℝ) :
    inertia (P * A * Pᵀ) = inertia A :=
  inertia_eq_of_equivalent ⟨_root_.Matrix.isometryEquivCongr hP A⟩

/-- Inverting a symmetric matrix with unit determinant preserves its inertia triple. -/
theorem inertia_inv_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAs : A.IsSymm) (hA : IsUnit A.det) :
    inertia A⁻¹ = inertia A := by
  have heq : (A⁻¹ * A * (A⁻¹)ᵀ).toQuadraticForm'.Equivalent A.toQuadraticForm' :=
    ⟨_root_.Matrix.isometryEquivCongr (isUnit_det_inv hA) A⟩
  rw [nonsing_inv_mul _ hA, one_mul, transpose_nonsing_inv, hAs.eq] at heq
  exact inertia_eq_of_equivalent heq

/-- The inertia triple is componentwise additive along a two-block diagonal matrix
`fromBlocks A 0 0 B`. -/
@[simp]
theorem inertia_fromBlocks_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    inertia (fromBlocks A 0 0 B) =
      ((inertia A).1 + (inertia B).1, (inertia A).2.1 + (inertia B).2.1,
        (inertia A).2.2 + (inertia B).2.2) := by
  classical
  have hsum := inertia_sum_eq_card (fromBlocks A 0 0 B)
  have hsumA := inertia_sum_eq_card A
  have hsumB := inertia_sum_eq_card B
  have hcard : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
  simp only [inertia_def] at hsum hsumA hsumB ⊢
  rw [sigPos_fromBlocks_zero, sigNeg_fromBlocks_zero] at hsum ⊢
  congr 2
  omega

/-- The inertia triple of a dependent block-diagonal matrix `Matrix.blockDiagonal' M` is the
componentwise sum of the inertia triples of its diagonal blocks. -/
@[simp]
theorem inertia_blockDiagonal' {σ : Type*} [Fintype σ] [DecidableEq σ]
    {α : σ → Type*} [∀ s, Fintype (α s)] (M : ∀ s, Matrix (α s) (α s) ℝ) :
    inertia (_root_.Matrix.blockDiagonal' M) =
      (∑ s : σ, (inertia (M s)).1, ∑ s : σ, (inertia (M s)).2.1,
        ∑ s : σ, (inertia (M s)).2.2) := by
  have htot : (inertia (_root_.Matrix.blockDiagonal' M)).1 +
      (inertia (_root_.Matrix.blockDiagonal' M)).2.1 +
      (inertia (_root_.Matrix.blockDiagonal' M)).2.2 =
      ∑ s : σ, ((inertia (M s)).1 + (inertia (M s)).2.1 + (inertia (M s)).2.2) := by
    refine (inertia_sum_eq_card (_root_.Matrix.blockDiagonal' M)).trans ?_
    refine (Fintype.card_congr (Equiv.refl (Sigma α))).trans ?_
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun s _ ↦ (inertia_sum_eq_card (M s)).symm
  classical
  simp only [inertia_def] at htot ⊢
  rw [sigPos_blockDiagonal', sigNeg_blockDiagonal'] at htot ⊢
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
  congr 2
  omega

/-- Scaling a real matrix by a strictly positive scalar preserves its inertia triple. -/
theorem inertia_smul_of_pos {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) (A : Matrix ι ι ℝ) :
    inertia (c • A) = inertia A := by
  classical
  rw [inertia_def, inertia_def, toQuadraticForm'_smul, QuadraticForm.sigPos_smul_of_pos _ hc,
    QuadraticForm.sigNeg_smul_of_pos _ hc, QuadraticMap.radical_smul hc.ne'.isUnit]

/-- Scaling a real matrix by a strictly negative scalar swaps its positive and negative inertia
indices and preserves its nullity. -/
theorem inertia_smul_of_neg {ι : Type*} [Fintype ι] {c : ℝ} (hc : c < 0) (A : Matrix ι ι ℝ) :
    inertia (c • A) = ((inertia A).2.1, (inertia A).1, (inertia A).2.2) := by
  classical
  rw [inertia_def, inertia_def, toQuadraticForm'_smul, QuadraticForm.sigPos_smul_of_neg _ hc,
    QuadraticForm.sigNeg_smul_of_neg _ hc, QuadraticMap.radical_smul hc.ne.isUnit]

end InertiaAPI

/-! ### 2. Spectral-Theorem Eigenvalue-Count Bridge for Real Symmetric Matrices -/

section SpectralBridge

/-- Decreasingly sorted eigenvalues of a real symmetric matrix. -/
noncomputable abbrev IsSymm.eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) : Fin (Fintype.card ι) → ℝ :=
  (_root_.Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀

/-- Matrix-indexed eigenvalues of a real symmetric matrix. -/
noncomputable abbrev IsSymm.eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) : ι → ℝ :=
  (_root_.Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues

/-- **Spectral-theorem quadratic-form diagonalization**: for any real symmetric matrix `A`,
`A.toQuadraticForm'` is isometric to the weighted sum of squares `QuadraticMap.weightedSumSquares ℝ`
`(IsSymm.eigenvalues hA)`. -/
theorem IsSymm.equivalent_weightedSumSquares_eigenvalues
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.toQuadraticForm'.Equivalent
      (QuadraticMap.weightedSumSquares ℝ (IsSymm.eigenvalues hA)) := by
  let hH : A.IsHermitian := _root_.Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU : IsUnit U.det := (_root_.Matrix.isUnit_iff_isUnit_det U).mp Unitary.isUnit_coe
  have hspec : A = U * _root_.Matrix.diagonal hH.eigenvalues * Uᵀ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, _root_.Matrix.star_eq_conjTranspose,
      _root_.Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl
  have hcongr :
      A.toQuadraticForm'.Equivalent
        (_root_.Matrix.diagonal hH.eigenvalues).toQuadraticForm' := by
    conv_lhs => rw [hspec]
    exact ⟨_root_.Matrix.isometryEquivCongr hU (_root_.Matrix.diagonal hH.eigenvalues)⟩
  simpa only [_root_.Matrix.toQuadraticForm'_diagonal] using hcongr

/-- The positive index of inertia of a real symmetric matrix equals the number of its strictly
positive eigenvalues. -/
theorem IsSymm.sigPos_eq_card_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    _root_.sigPos A.toQuadraticForm' =
      (Finset.univ.filter fun i ↦ 0 < IsSymm.eigenvalues hA i).card := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares
      (IsSymm.equivalent_weightedSumSquares_eigenvalues hA),
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

/-- The negative index of inertia of a real symmetric matrix equals the number of its strictly
negative eigenvalues. -/
theorem IsSymm.sigNeg_eq_card_neg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    _root_.sigNeg A.toQuadraticForm' =
      (Finset.univ.filter fun i ↦ IsSymm.eigenvalues hA i < 0).card := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares
      (IsSymm.equivalent_weightedSumSquares_eigenvalues hA),
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

/-- The dimension of the radical of the quadratic form of a real symmetric matrix equals the
multiplicity of `0` as an eigenvalue. -/
theorem IsSymm.finrank_radical_eq_card_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Module.finrank ℝ A.toQuadraticForm'.radical =
      (Finset.univ.filter fun i ↦ IsSymm.eigenvalues hA i = 0).card := by
  rw [QuadraticForm.finrank_radical_of_equiv_weightedSumSquares
    (IsSymm.equivalent_weightedSumSquares_eigenvalues hA), Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred]

/-- For an invertible real symmetric matrix `A`, the nullity vanishes (`(inertia A).2.2 = 0`) and
`_root_.sigPos A.toQuadraticForm' + _root_.sigNeg A.toQuadraticForm' = Fintype.card ι`. -/
theorem IsSymm.inertia_eq_of_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hAu : IsUnit A) :
    inertia A = (_root_.sigPos A.toQuadraticForm', _root_.sigNeg A.toQuadraticForm', 0) ∧
      _root_.sigPos A.toQuadraticForm' + _root_.sigNeg A.toQuadraticForm' = Fintype.card ι := by
  have hdet : IsUnit A.det := (_root_.Matrix.isUnit_iff_isUnit_det A).mp hAu
  have hsum : _root_.sigPos A.toQuadraticForm' + _root_.sigNeg A.toQuadraticForm' =
      Fintype.card ι :=
    _root_.Matrix.sigPos_add_sigNeg_of_isSymm hA hdet
  have htot := inertia_sum_eq_card A
  simp only [inertia_def] at htot ⊢
  have hrad : Module.finrank ℝ A.toQuadraticForm'.radical = 0 := by omega
  exact ⟨by rw [hrad], hsum⟩

private lemma card_filter_eigenvalues_eq_card_filter_eigenvalues₀
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i ↦ P (IsSymm.eigenvalues hA i)).card =
      (Finset.univ.filter fun k ↦ P (IsSymm.eigenvalues₀ hA k)).card := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  refine Finset.card_equiv e.symm fun i ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private lemma card_fin_filter_lt {N : ℕ} (k : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < (k : ℕ)).card = (k : ℕ) := by
  conv_rhs => rw [← Fintype.card_fin (k : ℕ), ← Finset.card_univ]
  refine (Finset.card_bij (fun (j : Fin (k : ℕ)) _ ↦ Fin.castLE k.isLt.le j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.castLE_inj.mp h)
    fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩).symm

private lemma card_fin_filter_le {N : ℕ} (k : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) ≤ (k : ℕ)).card = (k : ℕ) + 1 := by
  conv_rhs => rw [← Fintype.card_fin ((k : ℕ) + 1), ← Finset.card_univ]
  refine (Finset.card_bij (fun (j : Fin ((k : ℕ) + 1)) _ ↦ Fin.castLE k.isLt j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp j.isLt⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.castLE_inj.mp h)
    fun j hj ↦ ⟨⟨j, Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hj).2⟩,
      Finset.mem_univ _, Fin.ext rfl⟩).symm

/-- **Positive sorted-eigenvalue sign threshold**: if `A` is real symmetric and
`(k : ℕ) < _root_.sigPos A.toQuadraticForm'`, then `0 < IsSymm.eigenvalues₀ hA k`. -/
theorem IsSymm.eigenvalues₀_pos_of_lt_sigPos
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (k : Fin (Fintype.card ι)) (hk : (k : ℕ) < _root_.sigPos A.toQuadraticForm') :
    0 < IsSymm.eigenvalues₀ hA k := by
  by_contra! hle
  have hanti : Antitone (IsSymm.eigenvalues₀ hA) :=
    (_root_.Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀_antitone
  have hsub :
      (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ 0 < IsSymm.eigenvalues₀ hA j) ⊆
      Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < (k : ℕ) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra! hkj
    have hle_j : IsSymm.eigenvalues₀ hA j ≤ IsSymm.eigenvalues₀ hA k := hanti hkj
    linarith [hj.2]
  have hcard :
      (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ 0 < IsSymm.eigenvalues₀ hA j).card ≤
      (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < (k : ℕ)).card :=
    Finset.card_le_card hsub
  have hpos_eq : _root_.sigPos A.toQuadraticForm' =
      (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ 0 < IsSymm.eigenvalues₀ hA j).card :=
    (IsSymm.sigPos_eq_card_pos hA).trans
      (card_filter_eigenvalues_eq_card_filter_eigenvalues₀ hA (0 < ·))
  rw [card_fin_filter_lt] at hcard
  omega

/-- **Negative sorted-eigenvalue sign threshold**: if `A` is invertible and real symmetric and
`_root_.sigPos A.toQuadraticForm' ≤ (k : ℕ)`, then `IsSymm.eigenvalues₀ hA k < 0`. -/
theorem IsSymm.eigenvalues₀_neg_of_sigPos_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hAu : IsUnit A) (k : Fin (Fintype.card ι))
    (hk : _root_.sigPos A.toQuadraticForm' ≤ (k : ℕ)) :
    IsSymm.eigenvalues₀ hA k < 0 := by
  have hdet_ne : A.det ≠ 0 := ((_root_.Matrix.isUnit_iff_isUnit_det A).mp hAu).ne_zero
  have hne_zero : IsSymm.eigenvalues₀ hA k ≠ 0 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have hdet_prod : A.det = ∏ i, IsSymm.eigenvalues hA i := by
      simpa using (_root_.Matrix.isHermitian_iff_isSymm.mpr hA).det_eq_prod_eigenvalues
    intro hzero
    apply hdet_ne
    rw [hdet_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (e k)) ?_
    simpa [IsSymm.eigenvalues, IsSymm.eigenvalues₀, _root_.Matrix.IsHermitian.eigenvalues, e]
      using hzero
  by_contra! hge
  have hpos_k : 0 < IsSymm.eigenvalues₀ hA k := lt_of_le_of_ne hge hne_zero.symm
  have hanti : Antitone (IsSymm.eigenvalues₀ hA) :=
    (_root_.Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀_antitone
  have hsub : (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ (j : ℕ) ≤ (k : ℕ)) ⊆
      Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ 0 < IsSymm.eigenvalues₀ hA j := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, lt_of_lt_of_le hpos_k (hanti hj.2)⟩
  have hcard : (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ (j : ℕ) ≤ (k : ℕ)).card ≤
      (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ 0 < IsSymm.eigenvalues₀ hA j).card :=
    Finset.card_le_card hsub
  have hpos_eq : _root_.sigPos A.toQuadraticForm' =
      (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ 0 < IsSymm.eigenvalues₀ hA j).card :=
    (IsSymm.sigPos_eq_card_pos hA).trans
      (card_filter_eigenvalues_eq_card_filter_eigenvalues₀ hA (0 < ·))
  rw [card_fin_filter_le] at hcard
  omega

/-- For any real symmetric matrix `A`, the dimension of `LinearMap.ker A.mulVecLin` equals the
number of sorted eigenvalues `IsSymm.eigenvalues₀ hA k` equal to `0`. -/
theorem IsSymm.finrank_ker_eq_card_eigenvalues₀_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Module.finrank ℝ (LinearMap.ker A.mulVecLin) =
      (Finset.univ.filter fun k ↦ IsSymm.eigenvalues₀ hA k = 0).card := by
  let hH : A.IsHermitian := _root_.Matrix.isHermitian_iff_isSymm.mpr hA
  have hsymm : A.toEuclideanLin.IsSymmetric := _root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hspec :=
    LinearMap.IsSymmetric.card_filter_eigenvalues_eq hsymm finrank_euclideanSpace (0 : ℝ)
  rw [Module.End.eigenspace_zero] at hspec
  let e : EuclideanSpace ℝ ι ≃ₗ[ℝ] (ι → ℝ) := (EuclideanSpace.equiv ι ℝ).toLinearEquiv
  have hker_map : (LinearMap.ker A.toEuclideanLin).map e.toLinearMap =
      LinearMap.ker A.mulVecLin := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hcomp : e (A.toEuclideanLin x) = A.mulVecLin (e x) := rfl
      rw [← hcomp, hx, map_zero]
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      apply e.injective
      have hcomp : e (A.toEuclideanLin (e.symm y)) = A.mulVecLin (e (e.symm y)) := rfl
      rw [hcomp, e.apply_symm_apply, hy, map_zero]
  rw [← hker_map, LinearEquiv.finrank_map_eq, ← hspec]
  rfl

end SpectralBridge

/-! ### 3. Homotopy Eigenvalue-Crossing and Inertia-Invariance Theorems -/

section HomotopyInvariance

private lemma not_isUnit_of_finrank_ker_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hpos : 0 < Module.finrank ℝ (LinearMap.ker B.mulVecLin)) :
    ¬ IsUnit B := by
  intro hBu
  have hdet : IsUnit B.det := (_root_.Matrix.isUnit_iff_isUnit_det B).mp hBu
  have hbot : LinearMap.ker B.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, _root_.Matrix.mulVecLin_apply] at hv
    calc
      v = (B⁻¹ * B) *ᵥ v := by rw [_root_.Matrix.nonsing_inv_mul B hdet, _root_.Matrix.one_mulVec]
      _ = B⁻¹ *ᵥ (B *ᵥ v) := (_root_.Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv, _root_.Matrix.mulVec_zero]
  rw [hbot, finrank_bot] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- **Homotopy eigenvalue-crossing multiplicity bound**: along any continuous path
`V : ℝ → Matrix (Fin m) (Fin m) ℝ` that is real symmetric on `[0, 1]` and invertible at `0` and
`1`, there exists a finite set `S ⊆ (0, 1)` of singular parameters `θ` (`¬ IsUnit (V θ)`) whose
kernel nullities sum to at least `|(sigPos (V 0) : ℤ) - sigPos (V 1)|`. -/
theorem IsSymm.exists_finset_zero_crossing_sum_finrank_ker
    {m : ℕ} {V : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hVc : Continuous V)
    (hVs : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (V θ).IsSymm)
    (hV0 : IsUnit (V 0)) (hV1 : IsUnit (V 1)) :
    ∃ S : Finset ℝ,
      (S : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1 ∧
      (∀ θ ∈ S, ¬ IsUnit (V θ)) ∧
      Int.natAbs
        ((_root_.sigPos (V 0).toQuadraticForm' : ℤ) -
          _root_.sigPos (V 1).toQuadraticForm') ≤
        ∑ θ ∈ S, Module.finrank ℝ (LinearMap.ker (V θ).mulVecLin) := by
  let W : ℝ → Matrix (Fin m) (Fin m) ℝ := fun θ ↦ (1 / 2 : ℝ) • (V θ + (V θ)ᵀ)
  have hWc : Continuous W := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hij : Continuous (fun θ ↦ V θ i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hVc)
    have hji : Continuous (fun θ ↦ V θ j i) :=
      (continuous_apply i).comp ((continuous_apply j).comp hVc)
    have hsum : Continuous (fun θ ↦ (1 / 2 : ℝ) * V θ i j + (1 / 2 : ℝ) * V θ j i) :=
      (continuous_const.mul hij).add (continuous_const.mul hji)
    convert hsum using 1
    ext θ
    simp [W]
  have hWs : ∀ θ, (W θ).IsSymm := fun θ ↦ by
    ext i j
    simp [W, add_comm]
  have hWh : ∀ θ, (W θ).IsHermitian := fun θ ↦ _root_.Matrix.isHermitian_iff_isSymm.mpr (hWs θ)
  have hWV : ∀ θ ∈ Set.Icc (0 : ℝ) 1, W θ = V θ := fun θ hθ ↦ by
    ext i j
    have hsym : V θ j i = V θ i j := (hVs θ hθ).apply i j
    simp only [W, _root_.Matrix.smul_apply, _root_.Matrix.add_apply, _root_.Matrix.transpose_apply,
      smul_eq_mul, hsym]
    ring
  have hW0 : W 0 = V 0 := hWV 0 ⟨le_rfl, zero_le_one⟩
  have hW1 : W 1 = V 1 := hWV 1 ⟨zero_le_one, le_rfl⟩
  let N : ℕ := Fintype.card (Fin m)
  let p₀ : ℕ := _root_.sigPos (V 0).toQuadraticForm'
  let p₁ : ℕ := _root_.sigPos (V 1).toQuadraticForm'
  have hp₀ : p₀ ≤ N := by
    simpa [p₀, N, Module.finrank_pi] using _root_.sigPos_le_finrank (V 0).toQuadraticForm'
  have hp₁ : p₁ ≤ N := by
    simpa [p₁, N, Module.finrank_pi] using _root_.sigPos_le_finrank (V 1).toQuadraticForm'
  let lo : ℕ := min p₀ p₁
  let hi : ℕ := max p₀ p₁
  have hhi : hi ≤ N := max_le hp₀ hp₁
  let I : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ lo ≤ (k : ℕ) ∧ (k : ℕ) < hi
  have hI_card : I.card = Int.natAbs ((p₀ : ℤ) - (p₁ : ℤ)) := by
    have hbij : I.card = (Finset.Ico lo hi).card := by
      refine Finset.card_bij (fun (k : Fin N) _ ↦ (k : ℕ))
        (fun k hk ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
        (fun k₁ _ k₂ _ h ↦ Fin.ext h)
        fun n hn ↦ ?_
      obtain ⟨hlo_n, hn_hi⟩ := Finset.mem_Ico.mp hn
      have hn_N : n < N := lt_of_lt_of_le hn_hi hhi
      exact ⟨⟨n, hn_N⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_n, hn_hi⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
    rcases le_total p₀ p₁ with h | h <;> simp [lo, hi, h] <;> omega
  have hex : ∀ k : Fin N, k ∈ I → ∃ θ ∈ Set.Ioo (0 : ℝ) 1, (hWh θ).eigenvalues₀ k = 0 := by
    intro k hk
    obtain ⟨hlo_k, hk_hi⟩ := (Finset.mem_filter.mp hk).2
    have hf_cont : ContinuousOn (fun θ ↦ (hWh θ).eigenvalues₀ k) (Set.Icc 0 1) :=
      (PaperLib.Matrix.IsHermitian.continuous_eigenvalues₀ hWh hWc k).continuousOn
    have hW0_sym : (W 0).IsSymm := hWs 0
    have hW1_sym : (W 1).IsSymm := hWs 1
    have hW0_u : IsUnit (W 0) := hW0 ▸ hV0
    have hW1_u : IsUnit (W 1) := hW1 ▸ hV1
    have hp₀_eq : _root_.sigPos (W 0).toQuadraticForm' = p₀ := by rw [hW0]
    have hp₁_eq : _root_.sigPos (W 1).toQuadraticForm' = p₁ := by rw [hW1]
    rcases le_total p₀ p₁ with hp_le | hp_le
    · have h0_le : _root_.sigPos (W 0).toQuadraticForm' ≤ (k : ℕ) := by
        simpa [hp₀_eq, lo, min_eq_left hp_le] using hlo_k
      have hk_lt1 : (k : ℕ) < _root_.sigPos (W 1).toQuadraticForm' := by
        simpa [hp₁_eq, hi, max_eq_right hp_le] using hk_hi
      have hf0 : (hWh 0).eigenvalues₀ k < 0 :=
        IsSymm.eigenvalues₀_neg_of_sigPos_le hW0_sym hW0_u k h0_le
      have hf1 : 0 < (hWh 1).eigenvalues₀ k :=
        IsSymm.eigenvalues₀_pos_of_lt_sigPos hW1_sym k hk_lt1
      obtain ⟨θ, hθ_icc, hθ_eq⟩ :=
        intermediate_value_Icc zero_le_one hf_cont ⟨le_of_lt hf0, le_of_lt hf1⟩
      refine ⟨θ, ⟨lt_of_le_of_ne hθ_icc.1 ?_, lt_of_le_of_ne hθ_icc.2 ?_⟩, hθ_eq⟩
      · rintro rfl
        linarith
      · rintro rfl
        linarith
    · have hk_lt0 : (k : ℕ) < _root_.sigPos (W 0).toQuadraticForm' := by
        simpa [hp₀_eq, hi, max_eq_left hp_le] using hk_hi
      have h1_le : _root_.sigPos (W 1).toQuadraticForm' ≤ (k : ℕ) := by
        simpa [hp₁_eq, lo, min_eq_right hp_le] using hlo_k
      have hf0 : 0 < (hWh 0).eigenvalues₀ k :=
        IsSymm.eigenvalues₀_pos_of_lt_sigPos hW0_sym k hk_lt0
      have hf1 : (hWh 1).eigenvalues₀ k < 0 :=
        IsSymm.eigenvalues₀_neg_of_sigPos_le hW1_sym hW1_u k h1_le
      obtain ⟨θ, hθ_icc, hθ_eq⟩ :=
        intermediate_value_Icc' zero_le_one hf_cont ⟨le_of_lt hf1, le_of_lt hf0⟩
      refine ⟨θ, ⟨lt_of_le_of_ne hθ_icc.1 ?_, lt_of_le_of_ne hθ_icc.2 ?_⟩, hθ_eq⟩
      · rintro rfl
        linarith
      · rintro rfl
        linarith
  let g : Fin N → ℝ := fun k ↦ if hk : k ∈ I then Classical.choose (hex k hk) else 1 / 2
  have hg : ∀ k ∈ I, g k ∈ Set.Ioo (0 : ℝ) 1 ∧ (hWh (g k)).eigenvalues₀ k = 0 := by
    intro k hk
    dsimp only [g]
    split_ifs
    exact Classical.choose_spec (hex k hk)
  let S : Finset ℝ := I.image g
  have hS_sub : (S : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro θ hθ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hθ)
    exact (hg k hk).1
  have hS_fiber_le : ∀ θ ∈ S,
      (I.filter fun k ↦ g k = θ).card ≤ Module.finrank ℝ (LinearMap.ker (V θ).mulVecLin) := by
    intro θ hθ
    have hθ_ioo : θ ∈ Set.Ioo (0 : ℝ) 1 := hS_sub hθ
    have hWθ : W θ = V θ := hWV θ (Set.Ioo_subset_Icc_self hθ_ioo)
    have hsub : (I.filter fun k ↦ g k = θ) ⊆
        Finset.univ.filter fun k ↦ (hWh θ).eigenvalues₀ k = 0 := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hk.2]
      exact (hg k hk.1).2
    have hker : Module.finrank ℝ (LinearMap.ker (W θ).mulVecLin) =
        (Finset.univ.filter fun k ↦ (hWh θ).eigenvalues₀ k = 0).card :=
      IsSymm.finrank_ker_eq_card_eigenvalues₀_eq_zero (hWs θ)
    have hker_eq : Module.finrank ℝ (LinearMap.ker (W θ).mulVecLin) =
        Module.finrank ℝ (LinearMap.ker (V θ).mulVecLin) :=
      congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦
        Module.finrank ℝ (LinearMap.ker M.mulVecLin)) hWθ
    rw [hker_eq] at hker
    exact (Finset.card_le_card hsub).trans_eq hker.symm
  have hS_not_unit : ∀ θ ∈ S, ¬ IsUnit (V θ) := by
    intro θ hθ
    obtain ⟨k, hkI, hgk⟩ := Finset.mem_image.mp hθ
    have hk_mem : k ∈ I.filter fun j ↦ g j = θ := Finset.mem_filter.mpr ⟨hkI, hgk⟩
    have hpos_fib : 0 < (I.filter fun j ↦ g j = θ).card := Finset.card_pos.mpr ⟨k, hk_mem⟩
    exact not_isUnit_of_finrank_ker_pos (lt_of_lt_of_le hpos_fib (hS_fiber_le θ hθ))
  have hsum_le : Int.natAbs ((p₀ : ℤ) - (p₁ : ℤ)) ≤
      ∑ θ ∈ S, Module.finrank ℝ (LinearMap.ker (V θ).mulVecLin) := by
    rw [← hI_card, Finset.card_eq_sum_card_fiberwise (fun k hk ↦ Finset.mem_image_of_mem g hk)]
    exact Finset.sum_le_sum hS_fiber_le
  exact ⟨S, hS_sub, hS_not_unit, hsum_le⟩

/-- **Homotopy zero-crossing existence**: along any continuous path
`V : ℝ → Matrix (Fin m) (Fin m) ℝ` that is real symmetric on `[0, 1]` and invertible at `0` and
`1`, if `inertia (V 0) ≠ inertia (V 1)`, then `V θ` fails to be invertible at some `θ ∈ (0, 1)`.
-/
theorem IsSymm.exists_not_isUnit_of_inertia_ne
    {m : ℕ} {V : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hVc : Continuous V)
    (hVs : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (V θ).IsSymm)
    (hV0 : IsUnit (V 0)) (hV1 : IsUnit (V 1))
    (hne : inertia (V 0) ≠ inertia (V 1)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ¬ IsUnit (V θ) := by
  obtain ⟨hI0, hsum0⟩ := IsSymm.inertia_eq_of_isUnit (hVs 0 ⟨le_rfl, zero_le_one⟩) hV0
  obtain ⟨hI1, hsum1⟩ := IsSymm.inertia_eq_of_isUnit (hVs 1 ⟨zero_le_one, le_rfl⟩) hV1
  have hpos_ne : _root_.sigPos (V 0).toQuadraticForm' ≠ _root_.sigPos (V 1).toQuadraticForm' := by
    intro hp
    apply hne
    rw [hI0, hI1, hp]
    have hneg : _root_.sigNeg (V 0).toQuadraticForm' = _root_.sigNeg (V 1).toQuadraticForm' := by
      omega
    rw [hneg]
  obtain ⟨S, hS_sub, hS_not_unit, hsum_le⟩ :=
    IsSymm.exists_finset_zero_crossing_sum_finrank_ker hVc hVs hV0 hV1
  have hS_ne : S ≠ ∅ := by
    rintro rfl
    simp only [Finset.sum_empty, nonpos_iff_eq_zero, Int.natAbs_eq_zero, sub_eq_zero,
      Nat.cast_inj] at hsum_le
    exact hpos_ne hsum_le
  obtain ⟨θ, hθS⟩ := Finset.nonempty_of_ne_empty hS_ne
  exact ⟨θ, hS_sub hθS, hS_not_unit θ hθS⟩

/-- **Homotopy invariance of inertia**: along any continuous path `V : ℝ → Matrix (Fin m) (Fin m) ℝ`
that is real symmetric and invertible at every `θ ∈ [0, 1]`, `inertia (V 0) = inertia (V 1)`. -/
theorem IsSymm.inertia_eq_of_forall_isUnit
    {m : ℕ} {V : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hVc : Continuous V)
    (hV : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (V θ).IsSymm ∧ IsUnit (V θ)) :
    inertia (V 0) = inertia (V 1) := by
  by_contra hne
  obtain ⟨θ, hθ_ioo, hnot⟩ := IsSymm.exists_not_isUnit_of_inertia_ne hVc
    (fun t ht ↦ (hV t ht).1) (hV 0 ⟨le_rfl, zero_le_one⟩).2
    (hV 1 ⟨zero_le_one, le_rfl⟩).2 hne
  exact hnot (hV θ (Set.Ioo_subset_Icc_self hθ_ioo)).2

end HomotopyInvariance

/-! ### 4. Concrete `Fin 2` Real Symmetric Homotopy Witness -/

section Witness

open Polynomial

private lemma eigenvalues₀_fin_two_of_trace_det
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) {a b : ℝ} (hba : b ≤ a)
    (htr : M.trace = a + b) (hdet : M.det = a * b) :
    hM.eigenvalues₀ 0 = a ∧ hM.eigenvalues₀ 1 = b := by
  have hchar : M.charpoly = (X - C a) * (X - C b) := by
    rw [M.charpoly_fin_two, htr, hdet]
    simp only [map_add, map_mul]
    ring
  have hroots : M.charpoly.roots = {a, b} := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
      (Polynomial.X_sub_C_ne_zero b)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hsort := hM.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hsort
  have hpair : ([a, b] : List ℝ).Pairwise (fun x y ↦ decide (x ≥ y) = true) := by
    simp [hba]
  have hmerge : ([a, b] : List ℝ).mergeSort (fun x y ↦ decide (x ≥ y)) = [a, b] :=
    List.mergeSort_of_pairwise hpair
  have hofFn : List.ofFn hM.eigenvalues₀ = [hM.eigenvalues₀ 0, hM.eigenvalues₀ 1] :=
    List.ofFn_eq_map
  have hcoe : ({a, b} : Multiset ℝ) = ↑([a, b] : List ℝ) := rfl
  have hre : (({a, b} : Multiset ℝ).map RCLike.re).sort (· ≥ ·) = [a, b] := by
    have hmap : ({a, b} : Multiset ℝ).map RCLike.re = ↑([a, b] : List ℝ) := by
      rw [hcoe]
      simp [RCLike.re_to_real]
    rw [hmap, Multiset.coe_sort]
    exact hmerge
  rw [hre, hofFn] at hsort
  simp only [List.cons.injEq, and_true] at hsort
  exact ⟨hsort.1.symm, hsort.2.symm⟩

private lemma isSymm_coupler (a : ℝ) : (!![a, 1; 1, a]).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma eigenvalues₀_coupler (a : ℝ) :
    (_root_.Matrix.isHermitian_iff_isSymm.mpr (isSymm_coupler a)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ = a + 1 ∧
      (_root_.Matrix.isHermitian_iff_isSymm.mpr (isSymm_coupler a)).eigenvalues₀
        ⟨1, by simp⟩ = a - 1 := by
  refine eigenvalues₀_fin_two_of_trace_det
    (_root_.Matrix.isHermitian_iff_isSymm.mpr (isSymm_coupler a)) (by linarith) ?_ ?_
  · simp [_root_.Matrix.trace, _root_.Matrix.diag]
  · simp [_root_.Matrix.det_fin_two]
    ring

private lemma inertia_coupler (a : ℝ) :
    inertia !![a, 1; 1, a] =
      ((if 0 < a + 1 then 1 else 0) + (if 0 < a - 1 then 1 else 0),
       (if a + 1 < 0 then 1 else 0) + (if a - 1 < 0 then 1 else 0),
       (if a + 1 = 0 then 1 else 0) + (if a - 1 = 0 then 1 else 0)) := by
  have hsym := isSymm_coupler a
  obtain ⟨h0, h1⟩ := eigenvalues₀_coupler a
  have hsum_eig : ∀ f : ℝ → ℕ,
      (∑ i : Fin 2, f (IsSymm.eigenvalues hsym i)) = f (a + 1) + f (a - 1) := by
    intro f
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    let c : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := (finCongr (Fintype.card_fin 2)).symm
    have hc0 : c 0 = ⟨0, Fintype.card_pos⟩ := Fin.ext rfl
    have hc1 : c 1 = ⟨1, by simp⟩ := Fin.ext rfl
    have hsum_eq : (∑ i : Fin 2, f (IsSymm.eigenvalues hsym i)) =
        ∑ j : Fin 2, f (IsSymm.eigenvalues₀ hsym (c j)) := by
      refine Fintype.sum_equiv (e.symm.trans c.symm)
        (fun i ↦ f (IsSymm.eigenvalues hsym i))
        (fun j ↦ f (IsSymm.eigenvalues₀ hsym (c j))) fun i ↦ ?_
      simp [IsSymm.eigenvalues, _root_.Matrix.IsHermitian.eigenvalues, e]
    rw [hsum_eq, Fin.sum_univ_two, hc0, hc1]
    simp only [h0, h1]
  rw [inertia_def, IsSymm.sigPos_eq_card_pos hsym, IsSymm.sigNeg_eq_card_neg hsym,
    IsSymm.finrank_radical_eq_card_zero hsym]
  simp only [Finset.card_filter]
  rw [hsum_eig (fun x ↦ if 0 < x then 1 else 0),
    hsum_eig (fun x ↦ if x < 0 then 1 else 0),
    hsum_eig (fun x ↦ if x = 0 then 1 else 0)]

-- Concrete `Fin 2` real symmetric homotopy sanity check.
private theorem inertiaHomotopyWitness :
    let V : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun θ ↦ !![2 - 4 * θ, 1; 1, 2 - 4 * θ]
    Continuous V ∧
    (∀ θ, (V θ).IsSymm) ∧
    IsUnit (V 0) ∧
    IsUnit (V (1 / 2)) ∧
    IsUnit (V 1) ∧
    inertia (V 0) = (2, 0, 0) ∧
    inertia (V (1 / 4)) = (1, 0, 1) ∧
    inertia (V (1 / 2)) = (1, 1, 0) ∧
    inertia (V (3 / 4)) = (0, 1, 1) ∧
    inertia (V 1) = (0, 2, 0) ∧
    ¬ IsUnit (V (1 / 4)) ∧
    ¬ IsUnit (V (3 / 4)) ∧
    (∃ θ ∈ Set.Ioo (0 : ℝ) 1, ¬ IsUnit (V θ)) ∧
    inertia (V (0 / 8)) = inertia (V (1 / 8)) := by
  intro V
  have hVc : Continuous V := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const.sub (continuous_const.mul continuous_id)
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.sub (continuous_const.mul continuous_id)
  have hVs : ∀ θ, (V θ).IsSymm := fun θ ↦ isSymm_coupler (2 - 4 * θ)
  have hdet_eq : ∀ θ, (V θ).det = (3 - 4 * θ) * (1 - 4 * θ) := fun θ ↦ by
    simp only [V, _root_.Matrix.det_fin_two, _root_.Matrix.of_apply, _root_.Matrix.cons_val',
      _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_fin_one, _root_.Matrix.cons_val_one]
    ring
  have hV0_u : IsUnit (V 0) := by
    rw [_root_.Matrix.isUnit_iff_isUnit_det, hdet_eq 0, isUnit_iff_ne_zero]
    norm_num
  have hVhalf_u : IsUnit (V (1 / 2)) := by
    rw [_root_.Matrix.isUnit_iff_isUnit_det, hdet_eq (1 / 2), isUnit_iff_ne_zero]
    norm_num
  have hV1_u : IsUnit (V 1) := by
    rw [_root_.Matrix.isUnit_iff_isUnit_det, hdet_eq 1, isUnit_iff_ne_zero]
    norm_num
  have hV0_in : inertia (V 0) = (2, 0, 0) := by
    have hV0 : V 0 = !![(2 : ℝ), 1; 1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [V]
    rw [hV0, inertia_coupler 2]
    norm_num
  have hVq1_in : inertia (V (1 / 4)) = (1, 0, 1) := by
    have hVq1 : V (1 / 4) = !![(1 : ℝ), 1; 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [V] <;> norm_num
    rw [hVq1, inertia_coupler 1]
    norm_num
  have hVhalf_in : inertia (V (1 / 2)) = (1, 1, 0) := by
    have hVhalf : V (1 / 2) = !![(0 : ℝ), 1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [V] <;> norm_num
    rw [hVhalf, inertia_coupler 0]
    norm_num
  have hVq3_in : inertia (V (3 / 4)) = (0, 1, 1) := by
    have hVq3 : V (3 / 4) = !![(-1 : ℝ), 1; 1, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [V] <;> norm_num
    rw [hVq3, inertia_coupler (-1)]
    norm_num
  have hV1_in : inertia (V 1) = (0, 2, 0) := by
    have hV1 : V 1 = !![(-2 : ℝ), 1; 1, -2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [V] <;> norm_num
    rw [hV1, inertia_coupler (-2)]
    norm_num
  have hVq1_nu : ¬ IsUnit (V (1 / 4)) := by
    rw [_root_.Matrix.isUnit_iff_isUnit_det, hdet_eq (1 / 4), isUnit_iff_ne_zero]
    norm_num
  have hVq3_nu : ¬ IsUnit (V (3 / 4)) := by
    rw [_root_.Matrix.isUnit_iff_isUnit_det, hdet_eq (3 / 4), isUnit_iff_ne_zero]
    norm_num
  have hex_sing : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ¬ IsUnit (V θ) := by
    refine IsSymm.exists_not_isUnit_of_inertia_ne hVc (fun θ _ ↦ hVs θ) hV0_u hV1_u ?_
    rw [hV0_in, hV1_in]
    decide
  have hsub_in : inertia (V (0 / 8)) = inertia (V (1 / 8)) := by
    let U : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ V (t / 8)
    have hUc : Continuous U := hVc.comp (continuous_id.div_const 8)
    have hU_good : ∀ t ∈ Set.Icc (0 : ℝ) 1, (U t).IsSymm ∧ IsUnit (U t) := by
      rintro t ⟨ht0, ht1⟩
      refine ⟨hVs (t / 8), ?_⟩
      rw [_root_.Matrix.isUnit_iff_isUnit_det, hdet_eq (t / 8), isUnit_iff_ne_zero]
      have hpos : 0 < (3 - 4 * (t / 8)) * (1 - 4 * (t / 8)) := by nlinarith
      exact hpos.ne'
    change inertia (U 0) = inertia (U 1)
    exact IsSymm.inertia_eq_of_forall_isUnit hUc hU_good
  exact ⟨hVc, hVs, hV0_u, hVhalf_u, hV1_u, hV0_in, hVq1_in, hVhalf_in, hVq3_in, hV1_in,
    hVq1_nu, hVq3_nu, hex_sing, hsub_in⟩

end Witness

end PaperLib.Matrix
