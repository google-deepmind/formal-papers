module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.MMatrix

import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Gershgorin Spectral Radius Bound and Inverse Gershgorin Lower Bound

For finite square matrices over seminormed groups, normed fields, `ℝ`, and `ℂ`, this module
develops the Gershgorin spectral radius upper bound `Matrix.gershgorinSpectralBound` and the
reciprocal inverse Gershgorin lower bound `Matrix.invGershgorinBound`:

1. **Gershgorin spectral radius bound (`Matrix.gershgorinSpectralBound`)**:
   $\hat{\rho}(A) = \min(\sup_i \sum_j \|A_{ij}\|, \sup_j \sum_i \|A_{ij}\|)$ (returning `0` when
   the index type is empty), `_def`/`@[simp]` API, invariance under negation, transposition,
   conjugate transposition, and simultaneous index permutations, universal upper-bound
   equivalences, equality with `min ‖A‖ ‖Aᵀ‖` in `Matrix.Norms.Operator`, diagonal collapse,
   positive homogeneity, and positivity characterization `0 < A.gershgorinSpectralBound ↔ A ≠ 0`.
2. **Spectral radius and eigenvalue upper bounds**: every eigenvalue of `A : Matrix n n K` over a
   normed field satisfies `‖μ‖ ≤ A.gershgorinSpectralBound` (in `mulVec`, `HasEigenvalue`,
   `spectrum`, and `charpoly.IsRoot` forms), giving `spectralRadius K A ≤ ENNReal.ofReal
   A.gershgorinSpectralBound` unconditionally and `A.perronRoot ≤ A.gershgorinSpectralBound` for
   real matrices.
3. **Inverse Gershgorin lower bound (`Matrix.invGershgorinBound`)**:
   $\hat{\sigma}(A) = \hat{\rho}(A^{-1})^{-1}$ (returning `0` on empty index types and singular
   matrices via totalized `A⁻¹`), positivity characterization `0 < A.invGershgorinBound ↔
   Nonempty n ∧ IsUnit A`, reciprocal identities with `A⁻¹.gershgorinSpectralBound`, transpose and
   conjugate-transpose invariance, scalar homogeneity, diagonal formula `inf' i ‖d i‖`, and
   eigenvalue/spectral-radius lower bounds `A.invGershgorinBound ≤ ‖μ‖` and
   `A.invGershgorinBound ≤ (spectralRadius ℂ A⁻¹).toReal⁻¹` (and `≤ (A⁻¹).perronRoot⁻¹` /
   `(-A)⁻¹.perronRoot⁻¹` over `ℝ`).
4. **Linear-system evaluation for negated and positive nonsingular M-matrices**: when `(-D)` is a
   real nonsingular M-matrix (such as a negated diagonally dominant principal subblock) or
   `M.IsNonsingularMMatrix`, every entry of `(-D)⁻¹` is nonnegative (`D⁻¹ ≤ 0` entrywise), the
   unique solutions `u = -D⁻¹ *ᵥ 1` (`D *ᵥ u = -1`) and `v = -(1 ᵥ* D⁻¹)` (`v ᵥ* D = -1`) are
   strictly positive, and `D⁻¹.gershgorinSpectralBound` and `D.invGershgorinBound` reduce to
   `min (sup' u) (sup' v)` and its reciprocal without taking entrywise absolute values.
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses showing strict improvement of
   `gershgorinSpectralBound` over both `‖A‖` and `‖Aᵀ‖` in `Matrix.Norms.Operator`, and sharp
   `Fin 2` negated nonsingular M-matrix witnesses for exact attainment and strict row/column
   asymmetry of `invGershgorinBound`.

## Main declarations

- `Matrix.gershgorinSpectralBound`, `Matrix.gershgorinSpectralBound_def`,
  `Matrix.gershgorinSpectralBound_eq`, `Matrix.gershgorinSpectralBound_nonneg`,
  `Matrix.gershgorinSpectralBound_eq_min_linfty_opNorm`,
  `Matrix.gershgorinSpectralBound_diagonal`, `Matrix.gershgorinSpectralBound_smul`,
  `Matrix.gershgorinSpectralBound_pos_iff`.
- `Matrix.norm_le_gershgorinSpectralBound_of_mulVec_eq_smul`,
  `Matrix.norm_le_gershgorinSpectralBound_of_hasEigenvalue`,
  `Matrix.norm_le_gershgorinSpectralBound_of_mem_spectrum`,
  `Matrix.spectralRadius_le_ofReal_gershgorinSpectralBound`,
  `Matrix.toReal_spectralRadius_le_gershgorinSpectralBound`,
  `Matrix.perronRoot_le_gershgorinSpectralBound`.
- `Matrix.invGershgorinBound`, `Matrix.invGershgorinBound_def`,
  `Matrix.invGershgorinBound_nonneg`, `Matrix.invGershgorinBound_pos_of_isUnit`,
  `Matrix.invGershgorinBound_pos_iff`, `Matrix.invGershgorinBound_diagonal`,
  `Matrix.invGershgorinBound_le_norm_of_mulVec_eq_smul`,
  `Matrix.invGershgorinBound_le_norm_of_hasEigenvalue`,
  `Matrix.invGershgorinBound_le_norm_of_mem_spectrum`,
  `Matrix.invGershgorinBound_le_inv_toReal_spectralRadius_inv`,
  `Matrix.invGershgorinBound_le_inv_perronRoot_inv`.
- `Matrix.inv_nonpos_of_neg_isNonsingularMMatrix`,
  `Matrix.exists_pos_mulVec_eq_neg_one_of_neg_isNonsingularMMatrix`,
  `Matrix.exists_pos_vecMul_eq_neg_one_of_neg_isNonsingularMMatrix`,
  `Matrix.gershgorinSpectralBound_inv_eq_min_sup'_of_neg_isNonsingularMMatrix`,
  `Matrix.invGershgorinBound_eq_inv_min_sup'_of_neg_isNonsingularMMatrix`,
  `Matrix.gershgorinSpectralBound_inv_eq_min_sup'_of_isNonsingularMMatrix`,
  `Matrix.invGershgorinBound_eq_inv_min_sup'_of_isNonsingularMMatrix`.
- `Matrix.gershgorinSpectralBound_strict_twoByTwo`,
  `Matrix.negMMatrix_invGershgorinBound_twoByTwo`,
  `Matrix.negMMatrix_invGershgorinBound_asymm_twoByTwo`.

## References

* Satoru Iwata, Taihei Oki, Shinsaku Sakaue, *Rate Constant Matrix Contraction Method for Stiff
  Master Equations with Detailed Balance*, arXiv:2312.05470 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Gershgorin spectral radius bound -/

section GershgorinSpectralBound

section SeminormedAddCommGroup

variable {n K : Type*} [Fintype n] [SeminormedAddCommGroup K]

/-- The Gershgorin spectral radius upper bound
$\hat{\rho}(A) = \min(\sup_i \sum_j \|A_{ij}\|, \sup_j \sum_i \|A_{ij}\|)$ of a square matrix
`A : Matrix n n K`, equal to `0` when `n` is empty. -/
noncomputable def gershgorinSpectralBound (A : Matrix n n K) : ℝ :=
  min
    ((Finset.univ.sup fun i : n ↦ ∑ j : n, ‖A i j‖₊ : NNReal) : ℝ)
    ((Finset.univ.sup fun j : n ↦ ∑ i : n, ‖A i j‖₊ : NNReal) : ℝ)

/-- Definitional expansion of `Matrix.gershgorinSpectralBound`. -/
theorem gershgorinSpectralBound_def (A : Matrix n n K) :
    A.gershgorinSpectralBound =
      min
        ((Finset.univ.sup fun i : n ↦ ∑ j : n, ‖A i j‖₊ : NNReal) : ℝ)
        ((Finset.univ.sup fun j : n ↦ ∑ i : n, ‖A i j‖₊ : NNReal) : ℝ) := rfl

private lemma coe_sup_nnnorm_sum_eq_sup' [Nonempty n] (f : n → n → K) :
    ((Finset.univ.sup fun i : n ↦ ∑ j : n, ‖f i j‖₊ : NNReal) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty fun i : n ↦ ∑ j : n, ‖f i j‖ := by
  refine le_antisymm ?_ ?_
  · rw [← NNReal.coe_mk _ (Finset.le_sup'_of_le
        (fun i : n ↦ ∑ j : n, ‖f i j‖) (Finset.mem_univ (Classical.arbitrary n))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)),
      NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simpa [coe_nnNorm] using Finset.le_sup' (f := fun k : n ↦ ∑ j : n, ‖f k j‖) (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hle : (∑ j : n, ‖f i j‖₊) ≤ Finset.univ.sup fun k : n ↦ ∑ j : n, ‖f k j‖₊ :=
      Finset.le_sup (f := fun k : n ↦ ∑ j : n, ‖f k j‖₊) (Finset.mem_univ i)
    have hcoe := NNReal.coe_le_coe.mpr hle
    simpa [NNReal.coe_sum, coe_nnNorm] using hcoe

/-- Explicit `Finset.sup'` formula for `Matrix.gershgorinSpectralBound` on nonempty `n`. -/
theorem gershgorinSpectralBound_eq [Nonempty n] (A : Matrix n n K) :
    A.gershgorinSpectralBound =
      min
        (Finset.univ.sup' Finset.univ_nonempty fun i : n ↦ ∑ j : n, ‖A i j‖)
        (Finset.univ.sup' Finset.univ_nonempty fun j : n ↦ ∑ i : n, ‖A i j‖) := by
  rw [gershgorinSpectralBound_def, coe_sup_nnnorm_sum_eq_sup' (fun i j ↦ A i j),
    coe_sup_nnnorm_sum_eq_sup' (fun j i ↦ A i j)]

/-- `A.gershgorinSpectralBound` is always nonnegative. -/
theorem gershgorinSpectralBound_nonneg (A : Matrix n n K) : 0 ≤ A.gershgorinSpectralBound :=
  le_min (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

/-- On an empty index type, `A.gershgorinSpectralBound = 0`. -/
@[simp, grind =] theorem gershgorinSpectralBound_of_isEmpty [IsEmpty n] (A : Matrix n n K) :
    A.gershgorinSpectralBound = 0 := by
  simp [gershgorinSpectralBound_def]

/-- The Gershgorin spectral bound of the zero matrix is `0`. -/
@[simp, grind =] theorem gershgorinSpectralBound_zero :
    (0 : Matrix n n K).gershgorinSpectralBound = 0 := by
  simp [gershgorinSpectralBound_def]

/-- Entrywise negation preserves `Matrix.gershgorinSpectralBound`. -/
@[simp, grind =] theorem gershgorinSpectralBound_neg (A : Matrix n n K) :
    (-A).gershgorinSpectralBound = A.gershgorinSpectralBound := by
  simp [gershgorinSpectralBound_def]

/-- Transposition preserves `Matrix.gershgorinSpectralBound`. -/
@[simp, grind =] theorem gershgorinSpectralBound_transpose (A : Matrix n n K) :
    Aᵀ.gershgorinSpectralBound = A.gershgorinSpectralBound := by
  rw [gershgorinSpectralBound_def, gershgorinSpectralBound_def, min_comm]
  rfl

/-- Conjugate transposition preserves `Matrix.gershgorinSpectralBound` over any
`NormedAddCommGroup` with isometric `star`. -/
@[simp, grind =] theorem gershgorinSpectralBound_conjTranspose [StarAddMonoid K]
    [NormedStarGroup K] (A : Matrix n n K) :
    Aᴴ.gershgorinSpectralBound = A.gershgorinSpectralBound := by
  rw [gershgorinSpectralBound_def, gershgorinSpectralBound_def, min_comm]
  simp only [conjTranspose_apply, nnNorm_star]

/-- Simultaneous permutation of rows and columns preserves `Matrix.gershgorinSpectralBound`. -/
@[simp, grind =] theorem gershgorinSpectralBound_submatrix_equiv {m : Type*} [Fintype m]
    (A : Matrix n n K) (e : m ≃ n) :
    (A.submatrix e e).gershgorinSpectralBound = A.gershgorinSpectralBound := by
  have hrow :
      (Finset.univ.sup fun i : m ↦ ∑ j : m, ‖(A.submatrix e e) i j‖₊) =
        Finset.univ.sup fun i : n ↦ ∑ j : n, ‖A i j‖₊ := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
    · refine le_trans ?_ (Finset.le_sup (f := fun r : n ↦ ∑ s : n, ‖A r s‖₊)
        (Finset.mem_univ (e i)))
      exact le_of_eq (e.sum_comp fun s ↦ ‖A (e i) s‖₊)
    · refine le_trans ?_ (Finset.le_sup (f := fun r : m ↦ ∑ s : m, ‖(A.submatrix e e) r s‖₊)
        (Finset.mem_univ (e.symm i)))
      have heq : (∑ s : m, ‖(A.submatrix e e) (e.symm i) s‖₊) = ∑ s : n, ‖A i s‖₊ := by
        simpa [submatrix_apply] using e.sum_comp fun s ↦ ‖A i s‖₊
      exact heq.symm.le
  have hcol :
      (Finset.univ.sup fun j : m ↦ ∑ i : m, ‖(A.submatrix e e) i j‖₊) =
        Finset.univ.sup fun j : n ↦ ∑ i : n, ‖A i j‖₊ := by
    refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
    · refine le_trans ?_ (Finset.le_sup (f := fun s : n ↦ ∑ r : n, ‖A r s‖₊)
        (Finset.mem_univ (e j)))
      exact le_of_eq (e.sum_comp fun r ↦ ‖A r (e j)‖₊)
    · refine le_trans ?_ (Finset.le_sup (f := fun s : m ↦ ∑ r : m, ‖(A.submatrix e e) r s‖₊)
        (Finset.mem_univ (e.symm j)))
      have heq : (∑ r : m, ‖(A.submatrix e e) r (e.symm j)‖₊) = ∑ r : n, ‖A r j‖₊ := by
        simpa [submatrix_apply] using e.sum_comp fun r ↦ ‖A r j‖₊
      exact heq.symm.le
  rw [gershgorinSpectralBound_def, gershgorinSpectralBound_def, hrow, hcol]

/-- Every row `ℓ₁` sum bounds `A.gershgorinSpectralBound` when all row sums are at most `r`. -/
theorem gershgorinSpectralBound_le_of_forall_rowSum_le (A : Matrix n n K) {r : ℝ} (hr : 0 ≤ r)
    (hrow : ∀ i : n, ∑ j : n, ‖A i j‖ ≤ r) : A.gershgorinSpectralBound ≤ r := by
  refine min_le_of_left_le ?_
  rw [← NNReal.coe_mk r hr, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_mk]
  simpa [coe_nnNorm] using hrow i

/-- Every column `ℓ₁` sum bounds `A.gershgorinSpectralBound` when all column sums are at most `r`.
-/
theorem gershgorinSpectralBound_le_of_forall_colSum_le (A : Matrix n n K) {r : ℝ} (hr : 0 ≤ r)
    (hcol : ∀ j : n, ∑ i : n, ‖A i j‖ ≤ r) : A.gershgorinSpectralBound ≤ r := by
  rw [← gershgorinSpectralBound_transpose]
  exact gershgorinSpectralBound_le_of_forall_rowSum_le Aᵀ hr hcol

/-- Characterization of `A.gershgorinSpectralBound ≤ r` for `0 ≤ r`. -/
theorem gershgorinSpectralBound_le_iff (A : Matrix n n K) {r : ℝ} (hr : 0 ≤ r) :
    A.gershgorinSpectralBound ≤ r ↔
      (∀ i : n, ∑ j : n, ‖A i j‖ ≤ r) ∨ (∀ j : n, ∑ i : n, ‖A i j‖ ≤ r) := by
  constructor
  · intro h
    rcases min_le_iff.mp h with hrow | hcol
    · left
      intro i
      have hi : (∑ j : n, ‖A i j‖₊) ≤ Finset.univ.sup fun k : n ↦ ∑ j : n, ‖A k j‖₊ :=
        Finset.le_sup (f := fun k : n ↦ ∑ j : n, ‖A k j‖₊) (Finset.mem_univ i)
      have hcoe := (NNReal.coe_le_coe.mpr hi).trans hrow
      simpa [NNReal.coe_sum, coe_nnNorm] using hcoe
    · right
      intro j
      have hj : (∑ i : n, ‖A i j‖₊) ≤ Finset.univ.sup fun l : n ↦ ∑ i : n, ‖A i l‖₊ :=
        Finset.le_sup (f := fun l : n ↦ ∑ i : n, ‖A i l‖₊) (Finset.mem_univ j)
      have hcoe := (NNReal.coe_le_coe.mpr hj).trans hcol
      simpa [NNReal.coe_sum, coe_nnNorm] using hcoe
  · rintro (hrow | hcol)
    · exact gershgorinSpectralBound_le_of_forall_rowSum_le A hr hrow
    · exact gershgorinSpectralBound_le_of_forall_colSum_le A hr hcol

/-- On nonempty `n`, `A.gershgorinSpectralBound ≤ r` holds unconditionally iff either all row sums
or all column sums are at most `r`. -/
theorem gershgorinSpectralBound_le_iff_of_nonempty [Nonempty n] (A : Matrix n n K) (r : ℝ) :
    A.gershgorinSpectralBound ≤ r ↔
      (∀ i : n, ∑ j : n, ‖A i j‖ ≤ r) ∨ (∀ j : n, ∑ i : n, ‖A i j‖ ≤ r) := by
  by_cases hr : 0 ≤ r
  · exact gershgorinSpectralBound_le_iff A hr
  · refine ⟨fun h ↦ absurd (A.gershgorinSpectralBound_nonneg.trans h) hr, ?_⟩
    rintro (hrow | hcol)
    · exact absurd ((Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans
        (hrow (Classical.arbitrary n))) hr
    · exact absurd ((Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans
        (hcol (Classical.arbitrary n))) hr

/-- On nonempty `n`, `r ≤ A.gershgorinSpectralBound` holds iff both some row sum and some column sum
are at least `r`. -/
theorem le_gershgorinSpectralBound_iff [Nonempty n] (A : Matrix n n K) (r : ℝ) :
    r ≤ A.gershgorinSpectralBound ↔
      (∃ i : n, r ≤ ∑ j : n, ‖A i j‖) ∧ (∃ j : n, r ≤ ∑ i : n, ‖A i j‖) := by
  rw [gershgorinSpectralBound_eq, le_min_iff]
  simp only [Finset.le_sup'_iff, Finset.mem_univ, true_and]

section LinftyOperator
open scoped Matrix.Norms.Operator

/-- Every row `ℓ₁` sum is bounded by `‖A‖` in `Matrix.Norms.Operator`, and every column `ℓ₁` sum
is bounded by `‖Aᵀ‖`, so `A.gershgorinSpectralBound` equals `min ‖A‖ ‖Aᵀ‖`. -/
theorem gershgorinSpectralBound_eq_min_linfty_opNorm (A : Matrix n n K) :
    A.gershgorinSpectralBound = min ‖A‖ ‖Aᵀ‖ := by
  rw [gershgorinSpectralBound_def, linfty_opNorm_def, linfty_opNorm_def]
  rfl

/-- `A.gershgorinSpectralBound` is bounded above by the `ℓ_∞` operator norm `‖A‖`. -/
theorem gershgorinSpectralBound_le_linfty_opNorm (A : Matrix n n K) :
    A.gershgorinSpectralBound ≤ ‖A‖ := by
  rw [gershgorinSpectralBound_eq_min_linfty_opNorm]
  exact min_le_left _ _

/-- `A.gershgorinSpectralBound` is bounded above by the `ℓ_∞` operator norm of `Aᵀ`. -/
theorem gershgorinSpectralBound_le_linfty_opNorm_transpose (A : Matrix n n K) :
    A.gershgorinSpectralBound ≤ ‖Aᵀ‖ := by
  rw [gershgorinSpectralBound_eq_min_linfty_opNorm]
  exact min_le_right _ _

/-- For a diagonal matrix `diagonal d`, `gershgorinSpectralBound` equals `‖d‖` (the sup norm). -/
@[simp, grind =] theorem gershgorinSpectralBound_diagonal [DecidableEq n] (d : n → K) :
    (diagonal d).gershgorinSpectralBound = ‖d‖ := by
  rw [gershgorinSpectralBound_eq_min_linfty_opNorm, diagonal_transpose, min_self,
    linfty_opNorm_diagonal]

/-- On nonempty `n`, `(diagonal d).gershgorinSpectralBound` equals `Finset.univ.sup' _ (‖d ·‖)`. -/
theorem gershgorinSpectralBound_diagonal_eq_sup' [DecidableEq n] [Nonempty n] (d : n → K) :
    (diagonal d).gershgorinSpectralBound =
      Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦ ‖d i‖) := by
  rw [gershgorinSpectralBound_diagonal]
  refine le_antisymm ?_ ?_
  · rw [Pi.norm_def, ← NNReal.coe_mk _ (Finset.le_sup'_of_le (fun i : n ↦ ‖d i‖)
        (Finset.mem_univ (Classical.arbitrary n)) (norm_nonneg _)),
      NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk]
    exact Finset.le_sup' (f := fun k : n ↦ ‖d k‖) (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ norm_le_pi_norm d i

end LinftyOperator

end SeminormedAddCommGroup

section NormedAddCommGroup

variable {n K : Type*} [Fintype n] [NormedAddCommGroup K]

/-- `0 < A.gershgorinSpectralBound` if and only if `A ≠ 0`. -/
theorem gershgorinSpectralBound_pos_iff (A : Matrix n n K) :
    0 < A.gershgorinSpectralBound ↔ A ≠ 0 := by
  constructor
  · intro hpos h0
    rw [h0, gershgorinSpectralBound_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    have hex : ∃ i j : n, A i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Matrix.ext hall)
    obtain ⟨i₀, j₀, hij₀⟩ := hex
    have _ : Nonempty n := ⟨i₀⟩
    have hpos_ij : 0 < ‖A i₀ j₀‖ := norm_pos_iff.mpr hij₀
    refine lt_of_lt_of_le hpos_ij ((le_gershgorinSpectralBound_iff A ‖A i₀ j₀‖).mpr ?_)
    refine ⟨⟨i₀, ?_⟩, ⟨j₀, ?_⟩⟩
    · exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (A i₀ j)) (Finset.mem_univ j₀)
    · exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (A i j₀)) (Finset.mem_univ i₀)

/-- Positive `gershgorinSpectralBound` on any nonzero matrix over a normed additive group. -/
theorem gershgorinSpectralBound_pos {A : Matrix n n K} (hA : A ≠ 0) :
    0 < A.gershgorinSpectralBound :=
  (gershgorinSpectralBound_pos_iff A).mpr hA

end NormedAddCommGroup

section NormedRing

variable {n K : Type*} [Fintype n]

/-- On nonempty `n` over a `NormedRing` with `NormOneClass`,
`(1 : Matrix n n K).gershgorinSpectralBound = 1`. -/
@[simp, grind =] theorem gershgorinSpectralBound_one [DecidableEq n] [Nonempty n] [NormedRing K]
    [NormOneClass K] :
    (1 : Matrix n n K).gershgorinSpectralBound = 1 := by
  rw [← diagonal_one, gershgorinSpectralBound_diagonal_eq_sup']
  simp

section SmulAndMap
open scoped Matrix.Norms.Operator

/-- Scalar homogeneity of `Matrix.gershgorinSpectralBound`. -/
@[simp, grind =] theorem gershgorinSpectralBound_smul {R : Type*} [NormedField R]
    [SeminormedAddCommGroup K] [NormedSpace R K] (c : R) (A : Matrix n n K) :
    (c • A).gershgorinSpectralBound = ‖c‖ * A.gershgorinSpectralBound := by
  rw [gershgorinSpectralBound_eq_min_linfty_opNorm, gershgorinSpectralBound_eq_min_linfty_opNorm,
    transpose_smul, norm_smul, norm_smul, mul_min_of_nonneg _ _ (norm_nonneg c)]

end SmulAndMap

/-- Isometric additive embeddings preserve `Matrix.gershgorinSpectralBound`. -/
theorem gershgorinSpectralBound_map_of_isometry {L : Type*} [SeminormedAddCommGroup K]
    [SeminormedAddCommGroup L] {f : K →+ L} (hf : Isometry f) (A : Matrix n n K) :
    (A.map f).gershgorinSpectralBound = A.gershgorinSpectralBound := by
  have hnorm : ∀ x : K, ‖f x‖₊ = ‖x‖₊ := fun x ↦ by
    apply NNReal.eq
    simpa [dist_zero_right] using (hf.dist_eq x 0)
  simp [gershgorinSpectralBound_def, hnorm]

/-- `Complex.ofReal` preserves `Matrix.gershgorinSpectralBound`. -/
@[simp, grind =] theorem gershgorinSpectralBound_map_ofReal (A : Matrix n n ℝ) :
    (A.map Complex.ofReal).gershgorinSpectralBound = A.gershgorinSpectralBound :=
  gershgorinSpectralBound_map_of_isometry (f := Complex.ofRealHom.toAddMonoidHom)
    Complex.isometry_ofReal A

end NormedRing

end GershgorinSpectralBound

/-! ### 2. Gershgorin eigenvalue and spectral-radius upper bounds -/

section GershgorinSpectralTheorem

variable {n K : Type*} [Fintype n]

section NormedField

variable [NormedField K]

private lemma norm_diag_add_offDiagRowSum_le [DecidableEq n] (A : Matrix n n K) (i : n) :
    ‖A i i‖ + A.offDiagRowSum i = ∑ j : n, ‖A i j‖ := by
  rw [offDiagRowSum_def, Finset.add_sum_erase Finset.univ (fun j ↦ ‖A i j‖) (Finset.mem_univ i)]

private lemma norm_diag_add_offDiagColSum_le [DecidableEq n] (A : Matrix n n K) (j : n) :
    ‖A j j‖ + A.offDiagColSum j = ∑ i : n, ‖A i j‖ := by
  rw [offDiagColSum_def, Finset.add_sum_erase Finset.univ (fun i ↦ ‖A i j‖) (Finset.mem_univ j)]

/-- **Gershgorin eigenvalue upper bound (`mulVec` form)**: over any normed field `K`, every
eigenvalue `μ` of `A : Matrix n n K` (`A *ᵥ x = μ • x`, `x ≠ 0`) satisfies
`‖μ‖ ≤ A.gershgorinSpectralBound`. -/
theorem norm_le_gershgorinSpectralBound_of_mulVec_eq_smul {A : Matrix n n K} {x : n → K} {μ : K}
    (hAx : A *ᵥ x = μ • x) (hx : x ≠ 0) : ‖μ‖ ≤ A.gershgorinSpectralBound := by
  classical
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx
  have _ : Nonempty n := ⟨i₀⟩
  rw [gershgorinSpectralBound_eq]
  refine le_min ?_ ?_
  · obtain ⟨i, hi⟩ := exists_mem_gershgorinRowDisk_of_mulVec_eq_smul hAx hx
    rw [mem_gershgorinRowDisk_iff] at hi
    have htri : ‖μ‖ ≤ ‖μ - A i i‖ + ‖A i i‖ := by
      simpa [sub_add_cancel] using norm_add_le (μ - A i i) (A i i)
    have hrow : ‖μ‖ ≤ ∑ j : n, ‖A i j‖ := by
      linarith [norm_diag_add_offDiagRowSum_le A i]
    exact hrow.trans (Finset.le_sup' (f := fun k : n ↦ ∑ j : n, ‖A k j‖) (Finset.mem_univ i))
  · obtain ⟨j, hj⟩ := exists_norm_sub_diag_le_offDiagColSum_of_mulVec_eq_smul hAx hx
    have htri : ‖μ‖ ≤ ‖μ - A j j‖ + ‖A j j‖ := by
      simpa [sub_add_cancel] using norm_add_le (μ - A j j) (A j j)
    have hcol : ‖μ‖ ≤ ∑ i : n, ‖A i j‖ := by
      linarith [norm_diag_add_offDiagColSum_le A j]
    exact hcol.trans (Finset.le_sup' (f := fun l : n ↦ ∑ i : n, ‖A i l‖) (Finset.mem_univ j))

/-- **Gershgorin eigenvalue upper bound (`HasEigenvalue` form)**: every eigenvalue `μ` of
`Matrix.toLin' A` satisfies `‖μ‖ ≤ A.gershgorinSpectralBound`. -/
theorem norm_le_gershgorinSpectralBound_of_hasEigenvalue [DecidableEq n] {A : Matrix n n K}
    {μ : K} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ‖μ‖ ≤ A.gershgorinSpectralBound :=
  let ⟨_, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
  norm_le_gershgorinSpectralBound_of_mulVec_eq_smul
    (Module.End.mem_eigenspace_iff.mp hx_eig) hx_ne

/-- **Gershgorin spectrum bound (`spectrum` form)**: every `μ ∈ spectrum K A` satisfies
`‖μ‖ ≤ A.gershgorinSpectralBound`. -/
theorem norm_le_gershgorinSpectralBound_of_mem_spectrum [DecidableEq n] {A : Matrix n n K}
    {μ : K} (hμ : μ ∈ spectrum K A) : ‖μ‖ ≤ A.gershgorinSpectralBound := by
  rw [← spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  exact norm_le_gershgorinSpectralBound_of_hasEigenvalue hμ

/-- **Gershgorin characteristic-root bound (`charpoly.IsRoot` form)**: every root `μ` of
`A.charpoly` satisfies `‖μ‖ ≤ A.gershgorinSpectralBound`. -/
theorem norm_le_gershgorinSpectralBound_of_isRoot_charpoly [DecidableEq n] {A : Matrix n n K}
    {μ : K} (hμ : A.charpoly.IsRoot μ) : ‖μ‖ ≤ A.gershgorinSpectralBound :=
  norm_le_gershgorinSpectralBound_of_mem_spectrum (mem_spectrum_iff_isRoot_charpoly.mpr hμ)

/-- **Gershgorin spectral radius bound (in `ℝ≥0∞`)**: over any normed field `K`,
`spectralRadius K A ≤ ENNReal.ofReal A.gershgorinSpectralBound`. -/
theorem spectralRadius_le_ofReal_gershgorinSpectralBound (A : Matrix n n K) :
    spectralRadius K A ≤ ENNReal.ofReal A.gershgorinSpectralBound := by
  classical
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_gershgorinSpectralBound_of_mem_spectrum hμ)

/-- **Gershgorin spectral radius bound (in `ℝ`)**: over any normed field `K`,
`(spectralRadius K A).toReal ≤ A.gershgorinSpectralBound` (since `spectralRadius K A ≠ ⊤`). -/
theorem toReal_spectralRadius_le_gershgorinSpectralBound (A : Matrix n n K) :
    (spectralRadius K A).toReal ≤ A.gershgorinSpectralBound := by
  have hle : spectralRadius K A ≤ ENNReal.ofReal A.gershgorinSpectralBound :=
    spectralRadius_le_ofReal_gershgorinSpectralBound A
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal A.gershgorinSpectralBound_nonneg)

end NormedField

/-- **Real-matrix Gershgorin spectral radius bound (in `ℝ≥0∞`)**: for `A : Matrix n n ℝ`,
`spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal A.gershgorinSpectralBound`. -/
theorem spectralRadius_map_ofReal_le_ofReal_gershgorinSpectralBound (A : Matrix n n ℝ) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal A.gershgorinSpectralBound := by
  simpa using spectralRadius_le_ofReal_gershgorinSpectralBound (A.map Complex.ofReal)

/-- **Perron-root Gershgorin bound**: for any real square matrix `A : Matrix n n ℝ`,
`A.perronRoot ≤ A.gershgorinSpectralBound`. -/
theorem perronRoot_le_gershgorinSpectralBound (A : Matrix n n ℝ) :
    A.perronRoot ≤ A.gershgorinSpectralBound := by
  rw [perronRoot_def]
  have hle := toReal_spectralRadius_le_gershgorinSpectralBound (A.map Complex.ofReal)
  simpa using hle

end GershgorinSpectralTheorem

/-! ### 3. Inverse Gershgorin lower bound -/

section InvGershgorinBound

section NormedCommRing

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedCommRing K]

/-- The inverse Gershgorin lower bound $\hat{\sigma}(A) = \hat{\rho}(A^{-1})^{-1}$ of a square
matrix `A : Matrix n n K`, using Mathlib's totalized nonsingular inverse `A⁻¹` (returning `0` on
empty index types and singular matrices). -/
noncomputable def invGershgorinBound (A : Matrix n n K) : ℝ :=
  (A⁻¹.gershgorinSpectralBound)⁻¹

/-- Definitional expansion of `Matrix.invGershgorinBound`. -/
theorem invGershgorinBound_def (A : Matrix n n K) :
    A.invGershgorinBound = (A⁻¹.gershgorinSpectralBound)⁻¹ := rfl

/-- `A.invGershgorinBound` is always nonnegative. -/
theorem invGershgorinBound_nonneg (A : Matrix n n K) : 0 ≤ A.invGershgorinBound :=
  inv_nonneg.mpr A⁻¹.gershgorinSpectralBound_nonneg

/-- On an empty index type, `A.invGershgorinBound = 0`. -/
@[simp, grind =] theorem invGershgorinBound_of_isEmpty [IsEmpty n] (A : Matrix n n K) :
    A.invGershgorinBound = 0 := by
  rw [invGershgorinBound_def, gershgorinSpectralBound_of_isEmpty]
  norm_num

/-- The inverse Gershgorin bound of the zero matrix is `0`. -/
@[simp, grind =] theorem invGershgorinBound_zero :
    (0 : Matrix n n K).invGershgorinBound = 0 := by
  rw [invGershgorinBound_def, inv_zero, gershgorinSpectralBound_zero]
  norm_num

/-- Every non-invertible matrix has `A.invGershgorinBound = 0`. -/
theorem invGershgorinBound_eq_zero_of_not_isUnit {A : Matrix n n K} (hA : ¬ IsUnit A) :
    A.invGershgorinBound = 0 := by
  have hdet : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
  rw [invGershgorinBound_def, nonsing_inv_apply_not_isUnit A hdet, gershgorinSpectralBound_zero]
  norm_num

/-- Entrywise negation preserves `Matrix.invGershgorinBound`. -/
@[simp, grind =] theorem invGershgorinBound_neg (A : Matrix n n K) :
    (-A).invGershgorinBound = A.invGershgorinBound := by
  by_cases hA : IsUnit A
  · have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
    have hinv : (-A)⁻¹ = -A⁻¹ := Matrix.inv_eq_right_inv (by simp [mul_nonsing_inv A hdetA])
    rw [invGershgorinBound_def, invGershgorinBound_def, hinv, gershgorinSpectralBound_neg]
  · have hnotneg : ¬ IsUnit (-A) := fun h ↦ hA (by simpa using h.neg)
    rw [invGershgorinBound_eq_zero_of_not_isUnit hA,
      invGershgorinBound_eq_zero_of_not_isUnit hnotneg]

/-- Transposition preserves `Matrix.invGershgorinBound`. -/
@[simp, grind =] theorem invGershgorinBound_transpose (A : Matrix n n K) :
    Aᵀ.invGershgorinBound = A.invGershgorinBound := by
  rw [invGershgorinBound_def, invGershgorinBound_def, ← transpose_nonsing_inv,
    gershgorinSpectralBound_transpose]

/-- Conjugate transposition preserves `Matrix.invGershgorinBound` when `star` is an isometric
ring involution. -/
@[simp, grind =] theorem invGershgorinBound_conjTranspose [StarRing K] [NormedStarGroup K]
    (A : Matrix n n K) :
    Aᴴ.invGershgorinBound = A.invGershgorinBound := by
  rw [invGershgorinBound_def, invGershgorinBound_def, ← conjTranspose_nonsing_inv,
    gershgorinSpectralBound_conjTranspose]

/-- Simultaneous permutation of rows and columns preserves `Matrix.invGershgorinBound`. -/
@[simp, grind =] theorem invGershgorinBound_submatrix_equiv {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n K) (e : m ≃ n) :
    (A.submatrix e e).invGershgorinBound = A.invGershgorinBound := by
  have hinv : (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
    by_cases hA : IsUnit A.det
    · refine Matrix.inv_eq_right_inv ?_
      rw [submatrix_mul_equiv, mul_nonsing_inv A hA, submatrix_one_equiv]
    · have hA' : ¬ IsUnit (A.submatrix e e).det := by rwa [det_submatrix_equiv_self]
      rw [nonsing_inv_apply_not_isUnit _ hA, nonsing_inv_apply_not_isUnit _ hA']
      ext; simp
  rw [invGershgorinBound_def, invGershgorinBound_def, hinv,
    gershgorinSpectralBound_submatrix_equiv]

/-- On nonempty `n` over a nontrivial normed commutative ring, `0 < A.invGershgorinBound` for
every unit `A : Matrix n n K`. -/
theorem invGershgorinBound_pos_of_isUnit [Nonempty n] [Nontrivial K] {A : Matrix n n K}
    (hA : IsUnit A) : 0 < A.invGershgorinBound := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hinv_ne : A⁻¹ ≠ 0 := fun h0 ↦ by
    have hmul : A * A⁻¹ = 1 := mul_nonsing_inv A hdetA
    rw [h0, Matrix.mul_zero] at hmul
    have h01 := congr_fun₂ hmul (Classical.arbitrary n) (Classical.arbitrary n)
    simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h01
    exact zero_ne_one h01
  rw [invGershgorinBound_def]
  exact inv_pos.mpr (gershgorinSpectralBound_pos hinv_ne)

/-- Positivity characterization of `Matrix.invGershgorinBound` on a nontrivial normed commutative
ring: `0 < A.invGershgorinBound` iff `Nonempty n` and `IsUnit A`. -/
theorem invGershgorinBound_pos_iff [Nontrivial K] (A : Matrix n n K) :
    0 < A.invGershgorinBound ↔ Nonempty n ∧ IsUnit A := by
  constructor
  · intro hpos
    have hne : Nonempty n := by
      by_contra hEmpty
      have _ : IsEmpty n := not_nonempty_iff.mp hEmpty
      rw [invGershgorinBound_of_isEmpty] at hpos
      exact lt_irrefl 0 hpos
    have hunit : IsUnit A := by
      by_contra hnot
      rw [invGershgorinBound_eq_zero_of_not_isUnit hnot] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨hne, hunit⟩
  · rintro ⟨_, hA⟩
    exact invGershgorinBound_pos_of_isUnit hA

/-- On nonempty `n` over a nontrivial ring, for every unit `A`,
`A.invGershgorinBound * A⁻¹.gershgorinSpectralBound = 1`. -/
theorem invGershgorinBound_mul_gershgorinSpectralBound_inv_eq_one [Nonempty n] [Nontrivial K]
    {A : Matrix n n K} (hA : IsUnit A) :
    A.invGershgorinBound * A⁻¹.gershgorinSpectralBound = 1 := by
  have hpos : 0 < A.invGershgorinBound := invGershgorinBound_pos_of_isUnit hA
  have hbound_ne : A⁻¹.gershgorinSpectralBound ≠ 0 := fun h0 ↦ by
    rw [invGershgorinBound_def, h0] at hpos
    norm_num at hpos
  rw [invGershgorinBound_def, inv_mul_cancel₀ hbound_ne]

/-- For every unit `A`, `(A⁻¹).invGershgorinBound = (A.gershgorinSpectralBound)⁻¹`, and
`(A⁻¹).gershgorinSpectralBound = (A.invGershgorinBound)⁻¹`. -/
theorem invGershgorinBound_inv_of_isUnit {A : Matrix n n K} (hA : IsUnit A) :
    A⁻¹.invGershgorinBound = (A.gershgorinSpectralBound)⁻¹ := by
  have hinv_inv : (A⁻¹)⁻¹ = A := Matrix.inv_eq_right_inv (nonsing_inv_mul A
    (A.isUnit_iff_isUnit_det.mp hA))
  rw [invGershgorinBound_def, hinv_inv]

/-- Reciprocal relation `A.invGershgorinBound⁻¹ = A⁻¹.gershgorinSpectralBound` for every unit
`A` on nonempty `n` over a nontrivial ring. -/
theorem invGershgorinBound_inv_eq_gershgorinSpectralBound_inv {A : Matrix n n K} :
    (A.invGershgorinBound)⁻¹ = A⁻¹.gershgorinSpectralBound := by
  rw [invGershgorinBound_def, inv_inv]

/-- On nonempty `n`, `(1 : Matrix n n K).invGershgorinBound = 1` when `[NormOneClass K]`. -/
@[simp, grind =] theorem invGershgorinBound_one [Nonempty n] [NormOneClass K] :
    (1 : Matrix n n K).invGershgorinBound = 1 := by
  rw [invGershgorinBound_def, inv_one, gershgorinSpectralBound_one, inv_one]

end NormedCommRing

section NormedField

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- Scalar homogeneity of `Matrix.invGershgorinBound` over a normed field. -/
@[simp, grind =] theorem invGershgorinBound_smul (c : K) (A : Matrix n n K) :
    (c • A).invGershgorinBound = ‖c‖ * A.invGershgorinBound := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hA : IsUnit A
    · have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
      have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := Matrix.inv_eq_right_inv
        (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, mul_nonsing_inv A hdetA, one_smul])
      rw [invGershgorinBound_def, invGershgorinBound_def, hinv, gershgorinSpectralBound_smul,
        norm_inv, mul_inv, inv_inv]
    · have hnotcA : ¬ IsUnit (c • A) := fun h ↦ hA <| by
        have hdet : IsUnit (c • A).det := (c • A).isUnit_iff_isUnit_det.mp h
        rw [det_smul] at hdet
        exact A.isUnit_iff_isUnit_det.mpr (IsUnit.mul_iff.mp hdet).2
      rw [invGershgorinBound_eq_zero_of_not_isUnit hA,
        invGershgorinBound_eq_zero_of_not_isUnit hnotcA, mul_zero]

/-- On nonempty `n`, for any diagonal matrix `diagonal d` over a normed field,
`(diagonal d).invGershgorinBound = Finset.univ.inf' Finset.univ_nonempty (‖d ·‖)`. -/
@[simp, grind =] theorem invGershgorinBound_diagonal [Nonempty n] (d : n → K) :
    (diagonal d).invGershgorinBound =
      Finset.univ.inf' Finset.univ_nonempty (fun i : n ↦ ‖d i‖) := by
  by_cases hd : ∀ i : n, d i ≠ 0
  · have hdet : IsUnit (diagonal d).det := by
      rw [det_diagonal]
      exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i).isUnit
    have hinv : (diagonal d)⁻¹ = diagonal (fun i ↦ (d i)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hd i)]
      · simp [hij]
    rw [invGershgorinBound_def, hinv, gershgorinSpectralBound_diagonal_eq_sup']
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      have hpos_i : 0 < ‖d i‖ := norm_pos_iff.mpr (hd i)
      have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty (fun k : n ↦ ‖(d k)⁻¹‖) := by
        have hi : 0 < ‖(d i)⁻¹‖ := by rw [norm_inv]; exact inv_pos.mpr hpos_i
        exact hi.trans_le (Finset.le_sup' (f := fun k : n ↦ ‖(d k)⁻¹‖) (Finset.mem_univ i))
      rw [inv_le_iff_one_le_mul₀ hsup_pos]
      have hle_i : ‖(d i)⁻¹‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : n ↦ ‖(d k)⁻¹‖) :=
        Finset.le_sup' (f := fun k : n ↦ ‖(d k)⁻¹‖) (Finset.mem_univ i)
      calc
        (1 : ℝ) = ‖(d i)⁻¹‖ * ‖d i‖ := by rw [norm_inv, inv_mul_cancel₀ hpos_i.ne']
        _ ≤ (Finset.univ.sup' Finset.univ_nonempty fun k : n ↦ ‖(d k)⁻¹‖) * ‖d i‖ :=
            mul_le_mul_of_nonneg_right hle_i hpos_i.le
        _ = ‖d i‖ * Finset.univ.sup' Finset.univ_nonempty (fun k : n ↦ ‖(d k)⁻¹‖) := mul_comm _ _
    · obtain ⟨i, -, hi_sup⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : n ↦ ‖(d k)⁻¹‖)
      rw [hi_sup, norm_inv, inv_inv]
      exact Finset.inf'_le (fun k : n ↦ ‖d k‖) (Finset.mem_univ i)
  · push Not at hd
    obtain ⟨i₀, hi₀⟩ := hd
    have hnot : ¬ IsUnit (diagonal d) := fun h ↦ by
      have hdet := (diagonal d).isUnit_iff_isUnit_det.mp h
      rw [det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀] at hdet
      exact hdet.ne_zero rfl
    rw [invGershgorinBound_eq_zero_of_not_isUnit hnot]
    symm
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ norm_nonneg _)
    calc
      Finset.univ.inf' Finset.univ_nonempty (fun i : n ↦ ‖d i‖) ≤ ‖d i₀‖ :=
        Finset.inf'_le (fun i : n ↦ ‖d i‖) (Finset.mem_univ i₀)
      _ = 0 := by simp [hi₀]

/-- `Complex.ofReal` preserves `Matrix.invGershgorinBound` for real square matrices. -/
@[simp, grind =] theorem invGershgorinBound_map_ofReal (A : Matrix n n ℝ) :
    (A.map Complex.ofReal).invGershgorinBound = A.invGershgorinBound := by
  have hdet_eq : (A.map Complex.ofReal).det = Complex.ofRealHom A.det :=
    (RingHom.map_det Complex.ofRealHom A).symm
  by_cases hA : IsUnit A
  · have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
    have hdetC : IsUnit (A.map Complex.ofReal).det := by
      rw [hdet_eq]
      exact hdetA.map Complex.ofRealHom
    have hinv : (A.map Complex.ofReal)⁻¹ = A⁻¹.map Complex.ofReal := by
      refine Matrix.inv_eq_right_inv ?_
      change Complex.ofRealHom.mapMatrix A * Complex.ofRealHom.mapMatrix A⁻¹ = 1
      rw [← map_mul, mul_nonsing_inv A hdetA, map_one]
    rw [invGershgorinBound_def, invGershgorinBound_def, hinv, gershgorinSpectralBound_map_ofReal]
  · have hnotC : ¬ IsUnit (A.map Complex.ofReal) := fun hC ↦ hA <| by
      have hdetC := (A.map Complex.ofReal).isUnit_iff_isUnit_det.mp hC
      rw [hdet_eq] at hdetC
      exact A.isUnit_iff_isUnit_det.mpr (by
        by_contra hnot
        have h0 : A.det = 0 := by by_contra hne; exact hnot (Ne.isUnit hne)
        rw [h0, map_zero] at hdetC
        exact hdetC.ne_zero rfl)
    rw [invGershgorinBound_eq_zero_of_not_isUnit hA,
      invGershgorinBound_eq_zero_of_not_isUnit hnotC]

/-- **Inverse Gershgorin eigenvalue lower bound (`mulVec` form)**: over any normed field `K`,
every eigenvalue `μ` of a square matrix `A` (`A *ᵥ x = μ • x`, `x ≠ 0`) satisfies
`A.invGershgorinBound ≤ ‖μ‖` (trivial when `¬ IsUnit A`, and sharp via `A⁻¹` when `IsUnit A`). -/
theorem invGershgorinBound_le_norm_of_mulVec_eq_smul {A : Matrix n n K} {x : n → K} {μ : K}
    (hAx : A *ᵥ x = μ • x) (hx : x ≠ 0) : A.invGershgorinBound ≤ ‖μ‖ := by
  by_cases hA : IsUnit A
  · obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx
    have _ : Nonempty n := ⟨i₀⟩
    have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
    have hμ0 : μ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hAx
      exact hx (mulVec_injective_of_det_ne_zero hdetA.ne_zero (hAx.trans (mulVec_zero A).symm))
    have hinv_eig : A⁻¹ *ᵥ x = μ⁻¹ • x := by
      calc
        A⁻¹ *ᵥ x = A⁻¹ *ᵥ (μ⁻¹ • (μ • x)) := by rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
        _ = μ⁻¹ • (A⁻¹ *ᵥ (A *ᵥ x)) := by rw [← hAx, mulVec_smul]
        _ = μ⁻¹ • ((A⁻¹ * A) *ᵥ x) := by rw [mulVec_mulVec]
        _ = μ⁻¹ • x := by rw [nonsing_inv_mul A hdetA, one_mulVec]
    have hup := norm_le_gershgorinSpectralBound_of_mulVec_eq_smul hinv_eig hx
    rw [norm_inv] at hup
    have hpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
    have hbound_pos : 0 < A⁻¹.gershgorinSpectralBound :=
      (inv_pos.mpr hpos).trans_le hup
    rw [invGershgorinBound_def]
    exact (inv_le_comm₀ hbound_pos hpos).mpr hup
  · rw [invGershgorinBound_eq_zero_of_not_isUnit hA]
    exact norm_nonneg μ

/-- **Inverse Gershgorin eigenvalue lower bound (`HasEigenvalue` form)**: every eigenvalue `μ` of
`Matrix.toLin' A` satisfies `A.invGershgorinBound ≤ ‖μ‖`. -/
theorem invGershgorinBound_le_norm_of_hasEigenvalue {A : Matrix n n K} {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) : A.invGershgorinBound ≤ ‖μ‖ :=
  let ⟨_, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
  invGershgorinBound_le_norm_of_mulVec_eq_smul (Module.End.mem_eigenspace_iff.mp hx_eig) hx_ne

/-- **Inverse Gershgorin spectrum lower bound (`spectrum` form)**: every `μ ∈ spectrum K A`
satisfies `A.invGershgorinBound ≤ ‖μ‖`. -/
theorem invGershgorinBound_le_norm_of_mem_spectrum {A : Matrix n n K} {μ : K}
    (hμ : μ ∈ spectrum K A) : A.invGershgorinBound ≤ ‖μ‖ := by
  rw [← spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  exact invGershgorinBound_le_norm_of_hasEigenvalue hμ

/-- **Inverse Gershgorin characteristic-root lower bound**: every root `μ` of `A.charpoly`
satisfies `A.invGershgorinBound ≤ ‖μ‖`. -/
theorem invGershgorinBound_le_norm_of_isRoot_charpoly {A : Matrix n n K} {μ : K}
    (hμ : A.charpoly.IsRoot μ) : A.invGershgorinBound ≤ ‖μ‖ :=
  invGershgorinBound_le_norm_of_mem_spectrum (mem_spectrum_iff_isRoot_charpoly.mpr hμ)

end NormedField

section ComplexAndReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Complex spectral-radius reciprocal bound**: for an invertible matrix `A : Matrix n n ℂ` on
nonempty `n`, `0 < (spectralRadius ℂ A⁻¹).toReal` and
`A.invGershgorinBound ≤ (spectralRadius ℂ A⁻¹).toReal⁻¹`. -/
theorem invGershgorinBound_le_inv_toReal_spectralRadius_inv [Nonempty n] {A : Matrix n n ℂ}
    (hA : IsUnit A) :
    0 < (spectralRadius ℂ A⁻¹).toReal ∧ A.invGershgorinBound ≤ (spectralRadius ℂ A⁻¹).toReal⁻¹ := by
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hinv_unit : IsUnit A⁻¹ := ⟨⟨A⁻¹, A, nonsing_inv_mul A hdetA, mul_nonsing_inv A hdetA⟩, rfl⟩
  have hnonempty : (spectrum ℂ A⁻¹).Nonempty := spectrum.nonempty A⁻¹
  obtain ⟨μ, hμ⟩ := hnonempty
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    rw [h0] at hμ
    exact (spectrum.zero_notMem_iff ℂ (a := A⁻¹)).mpr hinv_unit hμ
  have hμ_le : ENNReal.ofReal ‖μ‖ ≤ spectralRadius ℂ A⁻¹ := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le μ hμ (by simp)
  have hnot_top : spectralRadius ℂ A⁻¹ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (spectralRadius_le_ofReal_gershgorinSpectralBound A⁻¹)
  have hρ_pos : 0 < (spectralRadius ℂ A⁻¹).toReal := by
    have hpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne
    exact hpos.trans_le ((ENNReal.toReal_ofReal hpos.le).symm ▸ ENNReal.toReal_mono hnot_top hμ_le)
  have hρ_le := toReal_spectralRadius_le_gershgorinSpectralBound A⁻¹
  have hbound_pos : 0 < A⁻¹.gershgorinSpectralBound := by
    have hpos := invGershgorinBound_pos_of_isUnit hA
    rw [invGershgorinBound_def] at hpos
    exact inv_pos.mp hpos
  refine ⟨hρ_pos, ?_⟩
  rw [invGershgorinBound_def]
  exact (inv_le_inv₀ hbound_pos hρ_pos).mpr hρ_le

/-- **Real-matrix Perron-root reciprocal bound**: for an invertible real matrix `A : Matrix n n ℝ`
on nonempty `n`, `A.invGershgorinBound * (A⁻¹).perronRoot ≤ 1`. -/
theorem invGershgorinBound_mul_perronRoot_inv_le_one [Nonempty n] {A : Matrix n n ℝ}
    (hA : IsUnit A) :
    A.invGershgorinBound * A⁻¹.perronRoot ≤ 1 := by
  calc
    A.invGershgorinBound * A⁻¹.perronRoot
      ≤ A.invGershgorinBound * A⁻¹.gershgorinSpectralBound :=
        mul_le_mul_of_nonneg_left A⁻¹.perronRoot_le_gershgorinSpectralBound
          A.invGershgorinBound_nonneg
    _ = 1 := invGershgorinBound_mul_gershgorinSpectralBound_inv_eq_one hA

/-- Reciprocal form of `Matrix.invGershgorinBound_mul_perronRoot_inv_le_one` whenever
`0 < A⁻¹.perronRoot`. -/
theorem invGershgorinBound_le_inv_perronRoot_inv [Nonempty n] {A : Matrix n n ℝ}
    (hρ : 0 < A⁻¹.perronRoot) :
    A.invGershgorinBound ≤ (A⁻¹.perronRoot)⁻¹ := by
  by_cases hA : IsUnit A
  · have hmul := invGershgorinBound_mul_perronRoot_inv_le_one hA
    rw [← one_div, le_div_iff₀ hρ]
    exact hmul
  · rw [invGershgorinBound_eq_zero_of_not_isUnit hA]
    exact inv_nonneg.mpr hρ.le

end ComplexAndReal

end InvGershgorinBound

/-! ### 4. Negated and positive nonsingular M-matrix linear-system reduction -/

section MMatrixLinearSystem

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inv_isEntrywiseNonneg_of_isNonsingularMMatrix {M : Matrix n n ℝ}
    (hM : M.IsNonsingularMMatrix) : M⁻¹.IsEntrywiseNonneg := by
  obtain ⟨α, N, _, hN, hρ, rfl⟩ := hM
  exact inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt hN hρ

/-- If `(-D).IsNonsingularMMatrix` (e.g. `D = K_SS` is a principal rate-constant submatrix), then
`D` is invertible (`IsUnit D`). -/
theorem isUnit_of_neg_isNonsingularMMatrix {D : Matrix n n ℝ} (hD : (-D).IsNonsingularMMatrix) :
    IsUnit D := by
  simpa using hD.isUnit.neg

/-- If `(-D).IsNonsingularMMatrix`, then every entry of `D⁻¹` is nonpositive (`D⁻¹ i j ≤ 0`). -/
theorem inv_nonpos_of_neg_isNonsingularMMatrix {D : Matrix n n ℝ}
    (hD : (-D).IsNonsingularMMatrix) (i j : n) : D⁻¹ i j ≤ 0 := by
  have hdet : IsUnit (-D).det := (-D).isUnit_iff_isUnit_det.mp hD.isUnit
  have hneg : D⁻¹ = -((-D)⁻¹) := Matrix.inv_eq_right_inv (by
    calc
      D * -((-D)⁻¹) = (-D) * (-D)⁻¹ := by simp
      _ = 1 := mul_nonsing_inv (-D) hdet)
  rw [hneg, Matrix.neg_apply, neg_nonpos]
  exact (inv_isEntrywiseNonneg_of_isNonsingularMMatrix hD) i j

/-- If `(-D).IsNonsingularMMatrix`, then `u = (-D⁻¹) *ᵥ 1` is the unique solution to `D *ᵥ u = -1`
and satisfies `0 < u i` for every `i : n`. -/
theorem exists_pos_mulVec_eq_neg_one_of_neg_isNonsingularMMatrix {D : Matrix n n ℝ}
    (hD : (-D).IsNonsingularMMatrix) :
    ∃! u : n → ℝ, D *ᵥ u = -1 ∧ ∀ i : n, 0 < u i := by
  have hunit : IsUnit D := isUnit_of_neg_isNonsingularMMatrix hD
  have hdet : IsUnit D.det := D.isUnit_iff_isUnit_det.mp hunit
  let u : n → ℝ := -(D⁻¹ *ᵥ (1 : n → ℝ))
  have hDu : D *ᵥ u = -1 := by
    rw [show u = -(D⁻¹ *ᵥ (1 : n → ℝ)) by rfl, mulVec_neg, mulVec_mulVec,
      mul_nonsing_inv D hdet, one_mulVec]
  have hu_pos : ∀ i : n, 0 < u i := fun i ↦ by
    have hnonneg : ∀ j : n, 0 ≤ -D⁻¹ i j := fun j ↦
      neg_nonneg.mpr (inv_nonpos_of_neg_isNonsingularMMatrix hD i j)
    have hdet_inv : (-D⁻¹).det ≠ 0 := by
      have hdetD_inv : D⁻¹.det ≠ 0 := by
        intro h0
        have h1 : (D * D⁻¹).det = 0 := by rw [det_mul, h0, mul_zero]
        rw [mul_nonsing_inv D hdet, det_one] at h1
        exact one_ne_zero h1
      rw [det_neg]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdetD_inv
    have hex : ∃ j : n, -D⁻¹ i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdet_inv (Matrix.det_eq_zero_of_row_eq_zero i hall)
    obtain ⟨j, hj⟩ := hex
    have hu_eq : u i = ∑ k : n, -D⁻¹ i k := by
      simp [u, mulVec, dotProduct, Finset.sum_neg_distrib]
    rw [hu_eq]
    exact Finset.sum_pos' (fun k _ ↦ hnonneg k)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hnonneg j) hj.symm⟩
  refine ⟨u, ⟨hDu, hu_pos⟩, fun u' ⟨hDu', _⟩ ↦ ?_⟩
  exact mulVec_injective_of_det_ne_zero hdet.ne_zero (hDu'.trans hDu.symm)

/-- If `(-D).IsNonsingularMMatrix`, then `v = -(1 ᵥ* D⁻¹)` is the unique solution to `v ᵥ* D = -1`
and satisfies `0 < v j` for every `j : n`. -/
theorem exists_pos_vecMul_eq_neg_one_of_neg_isNonsingularMMatrix {D : Matrix n n ℝ}
    (hD : (-D).IsNonsingularMMatrix) :
    ∃! v : n → ℝ, v ᵥ* D = -1 ∧ ∀ j : n, 0 < v j := by
  have hDT : (-Dᵀ).IsNonsingularMMatrix := by
    rw [← transpose_neg]
    exact isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hD.isZMatrix.transpose, hD.isPMatrix.transpose⟩
  obtain ⟨v, ⟨hTv, hv_pos⟩, hv_uniq⟩ := exists_pos_mulVec_eq_neg_one_of_neg_isNonsingularMMatrix hDT
  refine ⟨v, ⟨by rwa [← mulVec_transpose], hv_pos⟩, fun v' ⟨hv', hv'_pos⟩ ↦ ?_⟩
  exact hv_uniq v' ⟨by rwa [mulVec_transpose], hv'_pos⟩

/-- **Linear-system formula for `D⁻¹.gershgorinSpectralBound` (`(-D).IsNonsingularMMatrix`)**:
when `(-D).IsNonsingularMMatrix`, `D⁻¹.gershgorinSpectralBound` equals
`min (Finset.univ.sup' _ u) (Finset.univ.sup' _ v)` for the unique solutions to `D *ᵥ u = -1` and
`v ᵥ* D = -1` on nonempty `n` (and `0` on empty `n`). -/
theorem gershgorinSpectralBound_inv_eq_min_sup'_of_neg_isNonsingularMMatrix [Nonempty n]
    {D : Matrix n n ℝ} (hD : (-D).IsNonsingularMMatrix) {u v : n → ℝ}
    (hu : D *ᵥ u = -1) (hv : v ᵥ* D = -1) :
    D⁻¹.gershgorinSpectralBound =
      min (Finset.univ.sup' Finset.univ_nonempty u) (Finset.univ.sup' Finset.univ_nonempty v) := by
  have hunit : IsUnit D := isUnit_of_neg_isNonsingularMMatrix hD
  have hdet : IsUnit D.det := D.isUnit_iff_isUnit_det.mp hunit
  have hu_eq : u = -(D⁻¹ *ᵥ (1 : n → ℝ)) := by
    calc
      u = (D⁻¹ * D) *ᵥ u := by rw [nonsing_inv_mul D hdet, one_mulVec]
      _ = D⁻¹ *ᵥ (D *ᵥ u) := by rw [mulVec_mulVec]
      _ = -(D⁻¹ *ᵥ (1 : n → ℝ)) := by rw [hu, mulVec_neg]
  have hv_eq : v = -((1 : n → ℝ) ᵥ* D⁻¹) := by
    calc
      v = v ᵥ* (D * D⁻¹) := by rw [mul_nonsing_inv D hdet, vecMul_one]
      _ = (v ᵥ* D) ᵥ* D⁻¹ := by rw [vecMul_vecMul]
      _ = -((1 : n → ℝ) ᵥ* D⁻¹) := by rw [hv, neg_vecMul]
  have hrow (i : n) : ∑ j : n, ‖D⁻¹ i j‖ = u i := by
    have hu_i := congrFun hu_eq i
    simp only [Pi.neg_apply, mulVec, dotProduct, Pi.one_apply, mul_one] at hu_i
    rw [hu_i, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonpos (inv_nonpos_of_neg_isNonsingularMMatrix hD i j)]
  have hcol (j : n) : ∑ i : n, ‖D⁻¹ i j‖ = v j := by
    have hv_j := congrFun hv_eq j
    simp only [Pi.neg_apply, vecMul, dotProduct, Pi.one_apply, one_mul] at hv_j
    rw [hv_j, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonpos (inv_nonpos_of_neg_isNonsingularMMatrix hD i j)]
  rw [gershgorinSpectralBound_eq]
  simp_rw [hrow, hcol]

/-- **Linear-system formula for `D.invGershgorinBound` (`(-D).IsNonsingularMMatrix`)**:
for any `u, v : n → ℝ` solving `D *ᵥ u = -1` and `v ᵥ* D = -1`,
`D.invGershgorinBound = (min (Finset.univ.sup' _ u) (Finset.univ.sup' _ v))⁻¹`. -/
theorem invGershgorinBound_eq_inv_min_sup'_of_neg_isNonsingularMMatrix [Nonempty n]
    {D : Matrix n n ℝ} (hD : (-D).IsNonsingularMMatrix) {u v : n → ℝ}
    (hu : D *ᵥ u = -1) (hv : v ᵥ* D = -1) :
    D.invGershgorinBound =
      (min (Finset.univ.sup' Finset.univ_nonempty u)
        (Finset.univ.sup' Finset.univ_nonempty v))⁻¹ := by
  rw [invGershgorinBound_def,
    gershgorinSpectralBound_inv_eq_min_sup'_of_neg_isNonsingularMMatrix hD hu hv]

/-- **Positive M-matrix linear-system formula for `M⁻¹.gershgorinSpectralBound`**: if
`M.IsNonsingularMMatrix` and `M *ᵥ u = 1`, `v ᵥ* M = 1`, then
`M⁻¹.gershgorinSpectralBound = min (sup' _ u) (sup' _ v)`. -/
theorem gershgorinSpectralBound_inv_eq_min_sup'_of_isNonsingularMMatrix [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsNonsingularMMatrix) {u v : n → ℝ}
    (hu : M *ᵥ u = 1) (hv : v ᵥ* M = 1) :
    M⁻¹.gershgorinSpectralBound =
      min (Finset.univ.sup' Finset.univ_nonempty u) (Finset.univ.sup' Finset.univ_nonempty v) := by
  have hneg : (-(-M)).IsNonsingularMMatrix := by simpa using hM
  have hu' : (-M) *ᵥ u = -1 := by rw [neg_mulVec, hu]
  have hv' : v ᵥ* (-M) = -1 := by rw [vecMul_neg, hv]
  have hinv : (-M)⁻¹ = -M⁻¹ := Matrix.inv_eq_right_inv (by
    rw [neg_mul_neg, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM.isUnit)])
  have hspec := gershgorinSpectralBound_inv_eq_min_sup'_of_neg_isNonsingularMMatrix hneg hu' hv'
  rwa [hinv, gershgorinSpectralBound_neg] at hspec

/-- **Positive M-matrix linear-system formula for `M.invGershgorinBound`**: if
`M.IsNonsingularMMatrix` and `M *ᵥ u = 1`, `v ᵥ* M = 1`, then
`M.invGershgorinBound = (min (sup' _ u) (sup' _ v))⁻¹`. -/
theorem invGershgorinBound_eq_inv_min_sup'_of_isNonsingularMMatrix [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsNonsingularMMatrix) {u v : n → ℝ}
    (hu : M *ᵥ u = 1) (hv : v ᵥ* M = 1) :
    M.invGershgorinBound =
      (min (Finset.univ.sup' Finset.univ_nonempty u)
        (Finset.univ.sup' Finset.univ_nonempty v))⁻¹ := by
  rw [invGershgorinBound_def,
    gershgorinSpectralBound_inv_eq_min_sup'_of_isNonsingularMMatrix hM hu hv]

end MMatrixLinearSystem

/-! ### 5. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Strict `2 × 2` Gershgorin bound separation**: on `Fin 2`, `A = Matrix.of ![![1, 3], ![0, 2]]`
has `A.perronRoot = 2`, `‖A‖ = 4`, `‖Aᵀ‖ = 5`, and `A.gershgorinSpectralBound = 4`, so
`A.perronRoot < A.gershgorinSpectralBound < ‖Aᵀ‖`, while its transpose `B = Aᵀ` satisfies
`B.gershgorinSpectralBound = 4 < 5 = ‖B‖`. -/
theorem gershgorinSpectralBound_strict_twoByTwo :
    let _ := Matrix.linftyOpSeminormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 3], ![0, 2]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Aᵀ
    A.perronRoot = 2 ∧
      A.gershgorinSpectralBound = 4 ∧
      ‖A‖ = 4 ∧
      ‖Aᵀ‖ = 5 ∧
      A.perronRoot < A.gershgorinSpectralBound ∧
      A.gershgorinSpectralBound < ‖Aᵀ‖ ∧
      B.gershgorinSpectralBound = 4 ∧
      ‖B‖ = 5 ∧
      B.gershgorinSpectralBound < ‖B‖ := by
  let _ := Matrix.linftyOpSeminormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 3], ![0, 2]]
  set B : Matrix (Fin 2) (Fin 2) ℝ := Aᵀ
  have hAnn : A.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hAut : A.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hρ : A.perronRoot = 2 := by
    rw [perronRoot_of_isUpperTriangular hAnn hAut]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [A]
    · exact le_trans (by norm_num [A])
        (Finset.le_sup' (f := fun i : Fin 2 ↦ A i i) (Finset.mem_univ (1 : Fin 2)))
  have hrow : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖) = 4 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [A, Fin.sum_univ_two] <;> norm_num
    · exact le_trans (by simp [A, Fin.sum_univ_two]; norm_num)
        (Finset.le_sup' (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖) (Finset.mem_univ (0 : Fin 2)))
  have hcol : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ ∑ i : Fin 2, ‖A i j‖) = 5 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_) ?_
    · fin_cases j <;> simp [A, Fin.sum_univ_two]; norm_num
    · exact le_trans (by simp [A, Fin.sum_univ_two]; norm_num)
        (Finset.le_sup' (f := fun j : Fin 2 ↦ ∑ i : Fin 2, ‖A i j‖) (Finset.mem_univ (1 : Fin 2)))
  have hnormA : ‖A‖ = 4 := by
    rw [linfty_opNorm_def]
    simpa [NNReal.coe_sum, coe_nnNorm] using
      (coe_sup_nnnorm_sum_eq_sup' (fun i j ↦ A i j)).trans hrow
  have hnormAT : ‖Aᵀ‖ = 5 := by
    rw [linfty_opNorm_def]
    simpa [NNReal.coe_sum, coe_nnNorm] using
      (coe_sup_nnnorm_sum_eq_sup' (fun j i ↦ A i j)).trans hcol
  have hboundA : A.gershgorinSpectralBound = 4 := by
    rw [gershgorinSpectralBound_eq, hrow, hcol]; norm_num
  have hboundB : B.gershgorinSpectralBound = 4 := by
    rw [show B = Aᵀ from rfl, gershgorinSpectralBound_transpose, hboundA]
  refine ⟨hρ, hboundA, hnormA, hnormAT, by linarith, by linarith, hboundB, hnormAT, by linarith⟩

/-- **Sharp `2 × 2` negated nonsingular M-matrix witness**: `K = Matrix.of ![![-2, 1], ![1, -2]]`
satisfies `(-K).IsNonsingularMMatrix`, has unique linear-system solutions `u = ![1, 1]`
(`K *ᵥ u = -1`) and `v = ![1, 1]` (`v ᵥ* K = -1`), satisfies `K⁻¹ i j < 0` everywhere, and
attains `K.invGershgorinBound = 1 = |-1|` at the eigenvalue `-1` of `K`. -/
theorem negMMatrix_invGershgorinBound_twoByTwo :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 1], ![1, -2]]
    let u : Fin 2 → ℝ := ![1, 1]
    (-K).IsNonsingularMMatrix ∧
      (∀ i j : Fin 2, K⁻¹ i j < 0) ∧
      K *ᵥ u = -1 ∧
      u ᵥ* K = -1 ∧
      K.invGershgorinBound = 1 ∧
      (∃ x : Fin 2 → ℝ, x ≠ 0 ∧ K *ᵥ x = (-1 : ℝ) • x ∧ |(-1 : ℝ)| = K.invGershgorinBound) := by
  dsimp only
  set K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 1], ![1, -2]]
  set u : Fin 2 → ℝ := ![1, 1]
  have hZ : (-K).IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [K]
  have hdet_neg : (-K).det = 3 := by rw [det_fin_two]; norm_num [K]
  have hM : (-K).IsNonsingularMMatrix := by
    refine ((isNonsingularMMatrix_finTwo_tfae hZ).out 1 2).mpr ?_
    exact ⟨by norm_num [K], by norm_num [K], by rw [hdet_neg]; norm_num⟩
  let invK : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ) / 3, (-1) / 3], ![(-1) / 3, -2 / 3]]
  have hmul : K * invK = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K, invK, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv_eq : K⁻¹ = invK := Matrix.inv_eq_right_inv hmul
  have hinv_neg : ∀ i j : Fin 2, K⁻¹ i j < 0 := fun i j ↦ by
    rw [hinv_eq]; fin_cases i <;> fin_cases j <;> norm_num [invK]
  have hKu : K *ᵥ u = -1 := by
    ext i; fin_cases i <;> simp [K, u, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have huK : u ᵥ* K = -1 := by
    ext j; fin_cases j <;> simp [K, u, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hbound : K.invGershgorinBound = 1 := by
    rw [invGershgorinBound_eq_inv_min_sup'_of_neg_isNonsingularMMatrix hM hKu huK]
    have hsup : Finset.univ.sup' Finset.univ_nonempty u = 1 := by
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
      · fin_cases i <;> norm_num [u]
      · exact le_trans (by norm_num [u])
          (Finset.le_sup' (f := u) (Finset.mem_univ (0 : Fin 2)))
    rw [hsup, min_self, inv_one]
  have heig : K *ᵥ u = (-1 : ℝ) • u := by
    ext i; fin_cases i <;> simp [K, u, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hu0 : u ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [u] at this
  exact ⟨hM, hinv_neg, hKu, huK, hbound, ⟨u, hu0, heig, by rw [hbound]; norm_num⟩⟩

/-- **Asymmetric `2 × 2` negated nonsingular M-matrix witness**:
`K₂ = Matrix.of ![![-3, 2], ![0, -2]]` satisfies `(-K₂).IsNonsingularMMatrix`, solves
`K₂ *ᵥ u = -1` with `u = ![2 / 3, 1 / 2]` (`sup' u = 2 / 3`) and `v ᵥ* K₂ = -1` with
`v = ![1 / 3, 5 / 6]` (`sup' v = 5 / 6`), strictly separating row and column inverse bounds
(`2 / 3 < 5 / 6`) and giving `K₂.invGershgorinBound = 3 / 2 < 2` (with eigenvalue `-2`). -/
theorem negMMatrix_invGershgorinBound_asymm_twoByTwo :
    let K₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-3 : ℝ), 2], ![0, -2]]
    let u : Fin 2 → ℝ := ![2 / 3, 1 / 2]
    let v : Fin 2 → ℝ := ![1 / 3, 5 / 6]
    (-K₂).IsNonsingularMMatrix ∧
      K₂ *ᵥ u = -1 ∧
      v ᵥ* K₂ = -1 ∧
      Finset.univ.sup' Finset.univ_nonempty u = 2 / 3 ∧
      Finset.univ.sup' Finset.univ_nonempty v = 5 / 6 ∧
      K₂⁻¹.gershgorinSpectralBound = 2 / 3 ∧
      K₂.invGershgorinBound = 3 / 2 ∧
      K₂.invGershgorinBound < |(-2 : ℝ)| := by
  dsimp only
  set K₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-3 : ℝ), 2], ![0, -2]]
  set u : Fin 2 → ℝ := ![2 / 3, 1 / 2]
  set v : Fin 2 → ℝ := ![1 / 3, 5 / 6]
  have hZ : (-K₂).IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [K₂]
  have hdet_neg : (-K₂).det = 6 := by rw [det_fin_two]; norm_num [K₂]
  have hM : (-K₂).IsNonsingularMMatrix := by
    refine ((isNonsingularMMatrix_finTwo_tfae hZ).out 1 2).mpr ?_
    exact ⟨by norm_num [K₂], by norm_num [K₂], by rw [hdet_neg]; norm_num⟩
  have hKu : K₂ *ᵥ u = -1 := by
    ext i; fin_cases i <;> simp [K₂, u, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hvK : v ᵥ* K₂ = -1 := by
    ext j; fin_cases j <;> simp [K₂, v, vecMul, dotProduct, Fin.sum_univ_two]; norm_num
  have hsup_u : Finset.univ.sup' Finset.univ_nonempty u = 2 / 3 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [u]
    · exact le_trans (by norm_num [u]) (Finset.le_sup' (f := u) (Finset.mem_univ (0 : Fin 2)))
  have hsup_v : Finset.univ.sup' Finset.univ_nonempty v = 5 / 6 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [v]
    · exact le_trans (by norm_num [v]) (Finset.le_sup' (f := v) (Finset.mem_univ (1 : Fin 2)))
  have hspec_inv : K₂⁻¹.gershgorinSpectralBound = 2 / 3 := by
    rw [gershgorinSpectralBound_inv_eq_min_sup'_of_neg_isNonsingularMMatrix hM hKu hvK,
      hsup_u, hsup_v]
    norm_num
  have hinv_bound : K₂.invGershgorinBound = 3 / 2 := by
    rw [invGershgorinBound_def, hspec_inv]
    norm_num
  exact ⟨hM, hKu, hvK, hsup_u, hsup_v, hspec_inv, hinv_bound, by rw [hinv_bound]; norm_num⟩

end Witnesses

end Matrix
