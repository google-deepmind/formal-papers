/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.NumericalAnalysis.IntervalArithmetic.IntervalMatrix.Basic
public import PaperLib.Probability.Queueing.HypoexponentialRate

import PaperLib.Analysis.Matrix.Perturbation
import PaperLib.LinearAlgebra.Matrix.SymmetricPerron

/-!
# Spectral Eigenvalue Lower Bounds for Symmetric Interval Matrices

Certified lower bounds on the real eigenvalues and minimum Hermitian eigenvalue `hS.minEigenvalue`
for matrices `S ∈ A` in a real interval matrix `A : NumericalAnalysis.IntervalMatrix n n`. This
module develops entrywise monotonicity of the real spectral radius, symmetric Euclidean operator
norm bounds, the interval Gershgorin lower bound (GGN), the Deif–Rohn modified-midpoint bound (EM)
and its standard shift specializations, the Mori–Kokame lower bound (MK), positive
(semi)definiteness certificates, and diagonal sharpness and strict `2 × 2` separation witnesses.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `NumericalAnalysis.IntervalMatrix.gershgorinRowLower`: the `i`-th interval Gershgorin row lower
  bound `A.lo i i - ∑ j ∈ Finset.univ.erase i, max |A.lo i j| |A.hi i j|`.
* `NumericalAnalysis.IntervalMatrix.gershgorinLowerBound`: the global interval Gershgorin lower
  bound `min_{i : n} A.gershgorinRowLower i` on a nonempty finite index type.

## Main results

* `Matrix.realSpectralRadius_eq_perronRoot`, `Matrix.realSpectralRadius_le_of_abs_le`,
  `Matrix.IsHermitian.l2_opNorm_le_realSpectralRadius`,
  `Matrix.IsHermitian.neg_realSpectralRadius_le_minEigenvalue`,
  `Matrix.IsHermitian.minEigenvalue_diagonal`: spectral radius monotonicity and symmetric bounds.
* `NumericalAnalysis.IntervalMatrix.exists_gershgorinRowLower_le_of_mulVec_eq_smul`,
  `NumericalAnalysis.IntervalMatrix.gershgorinLowerBound_le_of_mulVec_eq_smul`,
  `NumericalAnalysis.IntervalMatrix.gershgorinLowerBound_le_minEigenvalue`,
  `NumericalAnalysis.IntervalMatrix.posDef_of_gershgorinLowerBound_pos`,
  `NumericalAnalysis.IntervalMatrix.posSemidef_of_gershgorinLowerBound_nonneg`: interval
  Gershgorin lower bound (GGN) and definiteness certificates.
* `NumericalAnalysis.IntervalMatrix.minEigenvalue_ge_deifRohn`,
  `NumericalAnalysis.IntervalMatrix.minEigenvalue_ge_deifRohn_rad`,
  `NumericalAnalysis.IntervalMatrix.minEigenvalue_ge_deifRohn_diag`,
  `NumericalAnalysis.IntervalMatrix.minEigenvalue_ge_deifRohn_zero`,
  `NumericalAnalysis.IntervalMatrix.posDef_of_deifRohn_pos`,
  `NumericalAnalysis.IntervalMatrix.posSemidef_of_deifRohn_nonneg`,
  `NumericalAnalysis.IntervalMatrix.posDef_of_deifRohn_diag_pos`,
  `NumericalAnalysis.IntervalMatrix.posSemidef_of_deifRohn_diag_nonneg`: Deif–Rohn
  modified-midpoint lower bound (EM) and definiteness certificates.
* `NumericalAnalysis.IntervalMatrix.minEigenvalue_ge_moriKokame_of_isHermitian_lo`,
  `NumericalAnalysis.IntervalMatrix.minEigenvalue_ge_moriKokame`,
  `NumericalAnalysis.IntervalMatrix.posDef_of_moriKokame_pos`,
  `NumericalAnalysis.IntervalMatrix.posSemidef_of_moriKokame_nonneg`: Mori–Kokame lower bound (MK)
  and definiteness certificates.
* `NumericalAnalysis.IntervalMatrix.gershgorinLowerBound_diagonal_eq`,
  `NumericalAnalysis.IntervalMatrix.deifRohn_zero_diagonal_eq`,
  `NumericalAnalysis.IntervalMatrix.intervalMatrix_bounds_separation_witness_fin_two`,
  `NumericalAnalysis.IntervalMatrix.intervalMatrix_diagonal_sharpness_witness_fin_two`: general
  diagonal sharpness and concrete `Fin 2` separation and sharpness witnesses.

## References

* A. S. Deif, *The Interval Eigenvalue Problem*, ZAMM **71** (1991), 61–64,
  `doi:10.1002/zamm.19910710117`.
* M. Hladík, D. Daney, and E. Tsigaridas, *Bounds on Real Eigenvalues and Singular Values of
  Interval Matrices*, SIAM J. Matrix Anal. Appl. **31** (2010), 2116–2129,
  `doi:10.1137/090753991`.
* G. Mayer, *Interval Analysis and Automatic Result Verification*, De Gruyter, 2017,
  `doi:10.1515/9783110499469`.
* A. Neumaier, *Interval Methods for Systems of Equations*, Cambridge University Press, 1990,
  `doi:10.1017/cbo9780511526473`.
* J. Rohn, *Positive Definiteness and Stability of Interval Matrices*, SIAM J. Matrix Anal. Appl.
  **15** (1994), 175–184, `doi:10.1137/s0895479891219216`.
* Krishan Kumar, Ashutosh Sharma, Gauransh Dingwani, Nikhil Gupta, Vaishnavi Gupta, et al.,
  *INTHOP: A Second-Order Globally Convergent Method for Nonconvex Optimization*,
  arXiv:2510.22342 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### Spectral radius monotonicity and symmetric operator norm bounds -/

section SpectralRadiusComparison

/-- The real spectral radius `Matrix.realSpectralRadius` agrees with `Matrix.perronRoot` for every
finite real square matrix. -/
theorem realSpectralRadius_eq_perronRoot {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    M.realSpectralRadius = M.perronRoot := by
  have h1 := ofReal_realSpectralRadius_eq M
  have h2 := spectralRadius_map_ofReal_eq_ofReal_perronRoot M
  have hmap : (M.map Complex.ofRealHom : Matrix n n ℂ) = M.map Complex.ofReal := rfl
  rw [hmap, ← h2] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff M.realSpectralRadius_nonneg (perronRoot_nonneg M)).mp h1

private lemma abs_pow_apply_le_of_abs_le {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℝ} (h : ∀ i j, |M i j| ≤ N i j) (k : ℕ) (i j : n) :
    |(M ^ k) i j| ≤ (N ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc
      |∑ l : n, (M ^ k) i l * M l j|
        ≤ ∑ l : n, |(M ^ k) i l * M l j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : n, |(M ^ k) i l| * |M l j| :=
          Finset.sum_congr rfl fun l _ ↦ abs_mul _ _
      _ ≤ ∑ l : n, (N ^ k) i l * N l j :=
          Finset.sum_le_sum fun l _ ↦
            mul_le_mul (ih i l) (h l j) (abs_nonneg _) ((abs_nonneg _).trans (ih i l))

/-- **Entrywise monotonicity of `Matrix.realSpectralRadius`**: if `|M i j| ≤ N i j` for all
entries `(i, j)`, then `M.realSpectralRadius ≤ N.realSpectralRadius`. -/
theorem realSpectralRadius_le_of_abs_le {n : Type*} [Fintype n] {M N : Matrix n n ℝ}
    (h : ∀ i j, |M i j| ≤ N i j) : M.realSpectralRadius ≤ N.realSpectralRadius := by
  classical
  have hnorm : ∀ k : ℕ, (M ^ k).linftyOpNorm ≤ (N ^ k).linftyOpNorm := fun k ↦ by
    rw [linftyOpNorm_def, linftyOpNorm_def, NNReal.coe_le_coe]
    refine Finset.sup_mono_fun fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_pow_apply_le_of_abs_le h k i j).trans (le_abs_self _)
  have hrpow : ∀ k : ℕ,
      ((M ^ k).linftyOpNorm) ^ (1 / (k : ℝ)) ≤ ((N ^ k).linftyOpNorm) ^ (1 / (k : ℝ)) :=
    fun k ↦ Real.rpow_le_rpow (linftyOpNorm_nonneg _) (hnorm k) (by positivity)
  exact le_of_tendsto_of_tendsto
    (tendsto_linftyOpNorm_pow_one_div_realSpectralRadius M)
    (tendsto_linftyOpNorm_pow_one_div_realSpectralRadius N)
    (Filter.Eventually.of_forall hrpow)

end SpectralRadiusComparison

private lemma IsHermitian.eigenvectorBasis_apply_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (i : n) :
    (⇑(hM.eigenvectorBasis i) : n → ℝ) ≠ 0 := fun h0 ↦ by
  have h1 := hM.eigenvectorBasis.orthonormal.1 i
  have hb0 : hM.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
  simp [hb0] at h1

section SymmetricBounds

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- For a real symmetric (Hermitian) matrix on a nonempty index type, the Euclidean operator norm
is bounded above by the real spectral radius: `‖M‖ ≤ M.realSpectralRadius`. -/
theorem IsHermitian.l2_opNorm_le_realSpectralRadius {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    ‖M‖ ≤ M.realSpectralRadius := by
  rw [hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, realSpectralRadius_eq_perronRoot]
  obtain ⟨i, hi⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨j, hj⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  exact max_le (hi ▸ hM.abs_eigenvalues_le_perronRoot i)
    (hj ▸ hM.abs_eigenvalues_le_perronRoot j)

/-- For a real symmetric (Hermitian) matrix on a nonempty index type, `-M.realSpectralRadius ≤
hM.minEigenvalue`. -/
theorem IsHermitian.neg_realSpectralRadius_le_minEigenvalue {M : Matrix n n ℝ}
    (hM : M.IsHermitian) : -M.realSpectralRadius ≤ hM.minEigenvalue := by
  have h1 : |hM.minEigenvalue| ≤ ‖M‖ := by
    rw [hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    exact le_max_left _ _
  exact neg_le_of_abs_le (h1.trans hM.l2_opNorm_le_realSpectralRadius)

/-- The minimum eigenvalue of a real diagonal matrix `diagonal d` on a nonempty finite type equals
`Finset.univ.inf' Finset.univ_nonempty d`. -/
theorem IsHermitian.minEigenvalue_diagonal (d : n → ℝ) :
    (isHermitian_diagonal d).minEigenvalue = Finset.univ.inf' Finset.univ_nonempty d := by
  let hD : (diagonal d).IsHermitian := isHermitian_diagonal d
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
    have hmul : (diagonal d) *ᵥ (Pi.single k (1 : ℝ)) = d k • (Pi.single k (1 : ℝ)) := by
      ext i
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    have hne : (Pi.single k (1 : ℝ) : n → ℝ) ≠ 0 := fun h0 ↦ by
      have hk := congrFun h0 k
      simp at hk
    have hmem : d k ∈ Set.range hD.eigenvalues := by
      rw [← hD.spectrum_real_eq_range_eigenvalues]
      exact mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hne, hmul⟩
    exact hD.isLeast_range_eigenvalues_minEigenvalue.2 hmem
  · obtain ⟨i₀, hi₀⟩ := hD.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (hD.eigenvectorBasis_apply_ne_zero i₀)
    have heig := congrFun (hD.mulVec_eigenvectorBasis i₀) k
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hi₀] at heig
    have hmin_eq : hD.minEigenvalue = d k := mul_right_cancel₀ hk heig.symm
    rw [hmin_eq]
    exact Finset.inf'_le d (Finset.mem_univ k)

end SymmetricBounds

end Matrix

namespace NumericalAnalysis

noncomputable section

namespace IntervalMatrix

/-! ### Interval Gershgorin lower bound (GGN) -/

section Gershgorin

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `i`-th interval Gershgorin row lower bound
`A.lo i i - ∑ j ∈ Finset.univ.erase i, max |A.lo i j| |A.hi i j|`. -/
@[expose]
def gershgorinRowLower (A : IntervalMatrix n n) (i : n) : ℝ :=
  A.lo i i - ∑ j ∈ Finset.univ.erase i, Max.max |A.lo i j| |A.hi i j|

/-- Definitional expansion of `IntervalMatrix.gershgorinRowLower`. -/
theorem gershgorinRowLower_def (A : IntervalMatrix n n) (i : n) :
    A.gershgorinRowLower i =
      A.lo i i - ∑ j ∈ Finset.univ.erase i, Max.max |A.lo i j| |A.hi i j| := rfl

/-- For a singleton interval matrix `singleton M`, the `i`-th Gershgorin row lower bound equals
`M i i - M.offDiagRowSum i`. -/
@[simp, grind =]
theorem gershgorinRowLower_singleton (M : Matrix n n ℝ) (i : n) :
    (singleton M).gershgorinRowLower i = M i i - M.offDiagRowSum i := by
  rw [gershgorinRowLower_def, Matrix.offDiagRowSum_def]
  simp only [singleton_lo, singleton_hi, max_self, Real.norm_eq_abs]

/-- For every matrix `S ∈ A`, `A.gershgorinRowLower i ≤ S i i - S.offDiagRowSum i`. -/
theorem gershgorinRowLower_le_diag_sub_offDiagRowSum {A : IntervalMatrix n n}
    {S : Matrix n n ℝ} (hmem : A.mem S) (i : n) :
    A.gershgorinRowLower i ≤ S i i - S.offDiagRowSum i := by
  rw [gershgorinRowLower_def, Matrix.offDiagRowSum_def]
  refine sub_le_sub (hmem i i).1 (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact A.abs_le_max_abs_of_mem hmem i j

/-- The global interval Gershgorin eigenvalue lower bound (GGN)
`min_{i : n} A.gershgorinRowLower i` on a nonempty finite index type. -/
@[expose]
def gershgorinLowerBound [Nonempty n] (A : IntervalMatrix n n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty A.gershgorinRowLower

/-- Definitional expansion of `IntervalMatrix.gershgorinLowerBound`. -/
theorem gershgorinLowerBound_def [Nonempty n] (A : IntervalMatrix n n) :
    A.gershgorinLowerBound = Finset.univ.inf' Finset.univ_nonempty A.gershgorinRowLower := rfl

/-- Each row lower bound dominates `A.gershgorinLowerBound`. -/
theorem gershgorinLowerBound_le_rowLower [Nonempty n] (A : IntervalMatrix n n) (i : n) :
    A.gershgorinLowerBound ≤ A.gershgorinRowLower i :=
  Finset.inf'_le A.gershgorinRowLower (Finset.mem_univ i)

/-- **Interval Gershgorin row localization (`mulVec` form)**: for any `S ∈ A` and real eigenpair
`S *ᵥ v = μ • v` with `v ≠ 0`, some row lower bound satisfies `A.gershgorinRowLower i ≤ μ`. -/
theorem exists_gershgorinRowLower_le_of_mulVec_eq_smul {A : IntervalMatrix n n}
    {S : Matrix n n ℝ} (hmem : A.mem S) {v : n → ℝ} {μ : ℝ}
    (hSv : S *ᵥ v = μ • v) (hv : v ≠ 0) :
    ∃ i : n, A.gershgorinRowLower i ≤ μ := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul hSv hv
  rw [Matrix.mem_gershgorinRowDisk_iff, Real.norm_eq_abs, abs_le] at hi
  refine ⟨i, le_trans (gershgorinRowLower_le_diag_sub_offDiagRowSum hmem i) ?_⟩
  linarith [hi.1]

/-- **Interval Gershgorin lower bound (`mulVec` form)**: for any `S ∈ A` on `[Nonempty n]` and
any real eigenvalue `μ` of `S` (`S *ᵥ v = μ • v`, `v ≠ 0`), `A.gershgorinLowerBound ≤ μ`. -/
theorem gershgorinLowerBound_le_of_mulVec_eq_smul [Nonempty n] {A : IntervalMatrix n n}
    {S : Matrix n n ℝ} (hmem : A.mem S) {v : n → ℝ} {μ : ℝ}
    (hSv : S *ᵥ v = μ • v) (hv : v ≠ 0) :
    A.gershgorinLowerBound ≤ μ := by
  obtain ⟨i, hi⟩ := exists_gershgorinRowLower_le_of_mulVec_eq_smul hmem hSv hv
  exact (A.gershgorinLowerBound_le_rowLower i).trans hi

/-- **Interval Gershgorin lower bound (GGN) for Hermitian matrices**: for every symmetric
(Hermitian) `S ∈ A` on `[Nonempty n]`, `A.gershgorinLowerBound ≤ hS.minEigenvalue`. -/
theorem gershgorinLowerBound_le_minEigenvalue [Nonempty n] {A : IntervalMatrix n n}
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (hmem : A.mem S) :
    A.gershgorinLowerBound ≤ hS.minEigenvalue := by
  obtain ⟨i, hi⟩ := hS.isLeast_range_eigenvalues_minEigenvalue.1
  have hSv : S *ᵥ (⇑(hS.eigenvectorBasis i) : n → ℝ) =
      hS.minEigenvalue • (⇑(hS.eigenvectorBasis i) : n → ℝ) := by
    simpa only [hi] using hS.mulVec_eigenvectorBasis i
  exact gershgorinLowerBound_le_of_mulVec_eq_smul hmem hSv (hS.eigenvectorBasis_apply_ne_zero i)

/-- **GGN positive-definiteness certificate**: if `0 < A.gershgorinLowerBound`, then every symmetric
`S ∈ A` is positive definite. -/
theorem posDef_of_gershgorinLowerBound_pos [Nonempty n] {A : IntervalMatrix n n}
    (hpos : 0 < A.gershgorinLowerBound) {S : Matrix n n ℝ}
    (hS : S.IsHermitian) (hmem : A.mem S) : S.PosDef :=
  hS.posDef_iff_minEigenvalue_pos.mpr
    (hpos.trans_le (gershgorinLowerBound_le_minEigenvalue hS hmem))

/-- **GGN positive-semidefiniteness certificate**: if `0 ≤ A.gershgorinLowerBound`, then every
symmetric `S ∈ A` is positive semidefinite. -/
theorem posSemidef_of_gershgorinLowerBound_nonneg [Nonempty n] {A : IntervalMatrix n n}
    (hnn : 0 ≤ A.gershgorinLowerBound) {S : Matrix n n ℝ}
    (hS : S.IsHermitian) (hmem : A.mem S) : S.PosSemidef :=
  hS.posSemidef_iff_minEigenvalue_nonneg.mpr
    (hnn.trans (gershgorinLowerBound_le_minEigenvalue hS hmem))

end Gershgorin

/-! ### Deif–Rohn modified-midpoint bound (EM) -/

section DeifRohn

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Deif–Rohn modified-midpoint eigenvalue lower bound (EM)**: for a symmetric interval matrix
`A`, any real symmetric (Hermitian) shift `E`, and any symmetric matrix `S ∈ A`,
`(hsymA.isHermitian_modMid.add hE).minEigenvalue - (A.modRad + E.map abs).realSpectralRadius ≤
hS.minEigenvalue`. -/
theorem minEigenvalue_ge_deifRohn {A : IntervalMatrix n n} (hsymA : A.IsSymmetric)
    {E : Matrix n n ℝ} (hE : E.IsHermitian) {S : Matrix n n ℝ}
    (hS : S.IsHermitian) (hmem : A.mem S) :
    (hsymA.isHermitian_modMid.add hE).minEigenvalue -
        (A.modRad + E.map abs).realSpectralRadius ≤
      hS.minEigenvalue := by
  -- Step 1: Decompose `S = B + D + M` with `D ≥ 0` diagonal and apply Weyl superadditivity.
  let B : Matrix n n ℝ := A.modMid + E
  have hB : B.IsHermitian := hsymA.isHermitian_modMid.add hE
  let D : Matrix n n ℝ := Matrix.diagonal fun i ↦ S i i - A.lo i i
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal _
  have hD_psd : D.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (hmem i i).1
  have hD_eig : 0 ≤ hD.minEigenvalue := hD.posSemidef_iff_minEigenvalue_nonneg.mp hD_psd
  let M : Matrix n n ℝ := S - B - D
  have hM : M.IsHermitian := (hS.sub hB).sub hD
  have hBDM : B + D + M = S := by
    dsimp only [M]
    abel
  have hweyl1 := hB.le_minEigenvalue_add hD
  have hweyl2 := (hB.add hD).le_minEigenvalue_add hM
  rw [((hB.add hD).add hM).minEigenvalue_congr hBDM hS] at hweyl2
  have hmin_sum : hB.minEigenvalue + hM.minEigenvalue ≤ hS.minEigenvalue :=
    calc
      hB.minEigenvalue + hM.minEigenvalue
        ≤ hB.minEigenvalue + hD.minEigenvalue + hM.minEigenvalue := by linarith [hD_eig]
      _ ≤ (hB.add hD).minEigenvalue + hM.minEigenvalue := add_le_add hweyl1 le_rfl
      _ ≤ hS.minEigenvalue := hweyl2
  -- Step 2: Bound `|M i j| ≤ (A.modRad + E.map abs) i j` entrywise on and off the diagonal.
  have habs_le : ∀ i j, |M i j| ≤ (A.modRad + E.map abs) i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [M, B, D, Matrix.sub_apply, Matrix.add_apply, modMid_apply, ↓reduceIte,
        Matrix.diagonal_apply_eq, modRad_apply, Matrix.map_apply, zero_add]
      rw [show S i i - (A.lo i i + E i i) - (S i i - A.lo i i) = -E i i by ring, abs_neg]
    · simp only [M, B, D, Matrix.sub_apply, Matrix.add_apply, modMid_apply, hij, ↓reduceIte,
        Matrix.diagonal_apply_ne _ hij, sub_zero, modRad_apply, Matrix.map_apply]
      rw [show S i j - (A.mid i j + E i j) = (S i j - A.mid i j) - E i j by ring]
      exact (abs_sub _ _).trans (add_le_add (A.abs_sub_mid_le_rad hmem i j) le_rfl)
  -- Step 3: Conclude by entrywise monotonicity of `realSpectralRadius` and `-ρ(M) ≤ λ_min(M)`.
  have hspec_le : M.realSpectralRadius ≤ (A.modRad + E.map abs).realSpectralRadius :=
    Matrix.realSpectralRadius_le_of_abs_le habs_le
  have hM_eig := hM.neg_realSpectralRadius_le_minEigenvalue
  calc
    hB.minEigenvalue - (A.modRad + E.map abs).realSpectralRadius
      ≤ hB.minEigenvalue - M.realSpectralRadius := sub_le_sub_left hspec_le _
    _ ≤ hB.minEigenvalue + hM.minEigenvalue := by linarith [hM_eig]
    _ ≤ hS.minEigenvalue := hmin_sum

/-- **Deif–Rohn bound with `E = A.rad`**:
`(hsymA.isHermitian_modMid.add hsymA.isHermitian_rad).minEigenvalue -
(A.modRad + A.rad).realSpectralRadius ≤ hS.minEigenvalue`. -/
theorem minEigenvalue_ge_deifRohn_rad {A : IntervalMatrix n n} (hsymA : A.IsSymmetric)
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (hmem : A.mem S) :
    (hsymA.isHermitian_modMid.add hsymA.isHermitian_rad).minEigenvalue -
        (A.modRad + A.rad).realSpectralRadius ≤
      hS.minEigenvalue := by
  have h := minEigenvalue_ge_deifRohn hsymA hsymA.isHermitian_rad hS hmem
  rwa [A.map_abs_rad] at h

/-- **Deif–Rohn bound with diagonal shift `E = Matrix.diagonal (fun i ↦ A.rad i i)`**:
simplifies cleanly to the midpoint–radius bound
`hsymA.isHermitian_mid.minEigenvalue - A.rad.realSpectralRadius ≤ hS.minEigenvalue`. -/
theorem minEigenvalue_ge_deifRohn_diag {A : IntervalMatrix n n} (hsymA : A.IsSymmetric)
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (hmem : A.mem S) :
    hsymA.isHermitian_mid.minEigenvalue - A.rad.realSpectralRadius ≤ hS.minEigenvalue := by
  let E : Matrix n n ℝ := Matrix.diagonal fun i ↦ A.rad i i
  have hE : E.IsHermitian := Matrix.isHermitian_diagonal _
  have h := minEigenvalue_ge_deifRohn hsymA hE hS hmem
  have hmin_eq :
      (hsymA.isHermitian_modMid.add hE).minEigenvalue = hsymA.isHermitian_mid.minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr A.modMid_add_diagonal_rad _ _
  rwa [hmin_eq, A.modRad_add_map_abs_diagonal_rad] at h

/-- **Deif–Rohn bound with zero shift `E = 0`**:
`hsymA.isHermitian_modMid.minEigenvalue - A.modRad.realSpectralRadius ≤ hS.minEigenvalue`. -/
theorem minEigenvalue_ge_deifRohn_zero {A : IntervalMatrix n n} (hsymA : A.IsSymmetric)
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (hmem : A.mem S) :
    hsymA.isHermitian_modMid.minEigenvalue - A.modRad.realSpectralRadius ≤ hS.minEigenvalue := by
  have h := minEigenvalue_ge_deifRohn hsymA Matrix.isHermitian_zero hS hmem
  have hmin_eq :
      (hsymA.isHermitian_modMid.add Matrix.isHermitian_zero).minEigenvalue =
        hsymA.isHermitian_modMid.minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr (add_zero A.modMid) _ _
  have hmap0 : (0 : Matrix n n ℝ).map abs = 0 := by ext i j; simp
  rwa [hmin_eq, hmap0, add_zero] at h

/-- **EM positive-definiteness certificate** for arbitrary symmetric shift `E`. -/
theorem posDef_of_deifRohn_pos {A : IntervalMatrix n n} (hsymA : A.IsSymmetric)
    {E : Matrix n n ℝ} (hE : E.IsHermitian)
    (hpos : 0 < (hsymA.isHermitian_modMid.add hE).minEigenvalue -
      (A.modRad + E.map abs).realSpectralRadius)
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (hmem : A.mem S) : S.PosDef :=
  hS.posDef_iff_minEigenvalue_pos.mpr
    (hpos.trans_le (minEigenvalue_ge_deifRohn hsymA hE hS hmem))

/-- **EM positive-semidefiniteness certificate** for arbitrary symmetric shift `E`. -/
theorem posSemidef_of_deifRohn_nonneg {A : IntervalMatrix n n} (hsymA : A.IsSymmetric)
    {E : Matrix n n ℝ} (hE : E.IsHermitian)
    (hnn : 0 ≤ (hsymA.isHermitian_modMid.add hE).minEigenvalue -
      (A.modRad + E.map abs).realSpectralRadius)
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (hmem : A.mem S) : S.PosSemidef :=
  hS.posSemidef_iff_minEigenvalue_nonneg.mpr
    (hnn.trans (minEigenvalue_ge_deifRohn hsymA hE hS hmem))

/-- **EM midpoint–radius positive-definiteness certificate** (`E = diag(A.rad)`). -/
theorem posDef_of_deifRohn_diag_pos {A : IntervalMatrix n n} (hsymA : A.IsSymmetric)
    (hpos : 0 < hsymA.isHermitian_mid.minEigenvalue - A.rad.realSpectralRadius)
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (hmem : A.mem S) : S.PosDef :=
  hS.posDef_iff_minEigenvalue_pos.mpr
    (hpos.trans_le (minEigenvalue_ge_deifRohn_diag hsymA hS hmem))

/-- **EM midpoint–radius positive-semidefiniteness certificate** (`E = diag(A.rad)`). -/
theorem posSemidef_of_deifRohn_diag_nonneg {A : IntervalMatrix n n} (hsymA : A.IsSymmetric)
    (hnn : 0 ≤ hsymA.isHermitian_mid.minEigenvalue - A.rad.realSpectralRadius)
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (hmem : A.mem S) : S.PosSemidef :=
  hS.posSemidef_iff_minEigenvalue_nonneg.mpr
    (hnn.trans (minEigenvalue_ge_deifRohn_diag hsymA hS hmem))

end DeifRohn

/-! ### Mori–Kokame lower bound (MK) -/

section MoriKokame

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Mori–Kokame eigenvalue lower bound (MK)** assuming only symmetry (Hermiticity) of `A.lo`:
for any symmetric `S ∈ A`, `hlo.minEigenvalue - (A.hi - A.lo).realSpectralRadius ≤
hS.minEigenvalue`. -/
theorem minEigenvalue_ge_moriKokame_of_isHermitian_lo {A : IntervalMatrix n n}
    (hlo : A.lo.IsHermitian) {S : Matrix n n ℝ} (hS : S.IsHermitian) (hmem : A.mem S) :
    hlo.minEigenvalue - (A.hi - A.lo).realSpectralRadius ≤ hS.minEigenvalue := by
  have hsub : (S - A.lo).IsHermitian := hS.sub hlo
  have hweyl := hlo.le_minEigenvalue_add hsub
  rw [(hlo.add hsub).minEigenvalue_congr (add_sub_cancel A.lo S) hS] at hweyl
  have habs_le : ∀ i j, |(S - A.lo) i j| ≤ (A.hi - A.lo) i j := fun i j ↦ by
    simp only [Matrix.sub_apply]
    have hnn : 0 ≤ S i j - A.lo i j := sub_nonneg.mpr (hmem i j).1
    rw [abs_of_nonneg hnn]
    exact sub_le_sub (hmem i j).2 le_rfl
  have hspec_le : (S - A.lo).realSpectralRadius ≤ (A.hi - A.lo).realSpectralRadius :=
    Matrix.realSpectralRadius_le_of_abs_le habs_le
  have hsub_eig := hsub.neg_realSpectralRadius_le_minEigenvalue
  linarith

/-- **Mori–Kokame eigenvalue lower bound (MK)** for symmetric interval matrices:
`hsymA.isHermitian_lo.minEigenvalue - (A.hi - A.lo).realSpectralRadius ≤ hS.minEigenvalue`. -/
theorem minEigenvalue_ge_moriKokame {A : IntervalMatrix n n} (hsymA : A.IsSymmetric)
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (hmem : A.mem S) :
    hsymA.isHermitian_lo.minEigenvalue - (A.hi - A.lo).realSpectralRadius ≤ hS.minEigenvalue :=
  minEigenvalue_ge_moriKokame_of_isHermitian_lo hsymA.isHermitian_lo hS hmem

/-- **MK positive-definiteness certificate**. -/
theorem posDef_of_moriKokame_pos {A : IntervalMatrix n n} (hsymA : A.IsSymmetric)
    (hpos : 0 < hsymA.isHermitian_lo.minEigenvalue - (A.hi - A.lo).realSpectralRadius)
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (hmem : A.mem S) : S.PosDef :=
  hS.posDef_iff_minEigenvalue_pos.mpr
    (hpos.trans_le (minEigenvalue_ge_moriKokame hsymA hS hmem))

/-- **MK positive-semidefiniteness certificate**. -/
theorem posSemidef_of_moriKokame_nonneg {A : IntervalMatrix n n} (hsymA : A.IsSymmetric)
    (hnn : 0 ≤ hsymA.isHermitian_lo.minEigenvalue - (A.hi - A.lo).realSpectralRadius)
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (hmem : A.mem S) : S.PosSemidef :=
  hS.posSemidef_iff_minEigenvalue_nonneg.mpr
    (hnn.trans (minEigenvalue_ge_moriKokame hsymA hS hmem))

end MoriKokame

/-! ### General diagonal sharpness and `2 × 2` witnesses -/

section Witnesses

/-- **General diagonal sharpness for GGN**: on any nonempty diagonal interval matrix
`[diagonal dLo, diagonal dHi]`, `gershgorinLowerBound` attains the exact minimum eigenvalue of
`diagonal dLo`. -/
theorem gershgorinLowerBound_diagonal_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {dLo dHi : n → ℝ} (hle : ∀ i, dLo i ≤ dHi i) :
    let D : IntervalMatrix n n :=
      ⟨Matrix.diagonal dLo, Matrix.diagonal dHi, fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simpa using hle i
        · simp [hij]⟩
    D.gershgorinLowerBound = (Matrix.isHermitian_diagonal dLo).minEigenvalue := by
  dsimp only
  let D : IntervalMatrix n n :=
    ⟨Matrix.diagonal dLo, Matrix.diagonal dHi, fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simpa using hle i
      · simp [hij]⟩
  have hrow : D.gershgorinRowLower = dLo := by
    ext i
    rw [gershgorinRowLower_def]
    have hsum : ∑ j ∈ Finset.univ.erase i,
        Max.max |(Matrix.diagonal dLo) i j| |(Matrix.diagonal dHi) i j| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [hne]
    simp [D, hsum]
  rw [gershgorinLowerBound_def, hrow, Matrix.IsHermitian.minEigenvalue_diagonal]

private lemma realSpectralRadius_zero {n : Type*} [Fintype n] :
    (0 : Matrix n n ℝ).realSpectralRadius = 0 := by
  rw [Matrix.realSpectralRadius_eq_perronRoot, Matrix.perronRoot_def]
  simp

/-- **General diagonal sharpness for EM (`E = 0`)**: on any nonempty diagonal interval matrix
`D = [diagonal dLo, diagonal dHi]`, `D.modMid = D.lo` and `D.modRad = 0`, so the zero-shift EM
bound attains the exact minimum eigenvalue of `diagonal dLo`. -/
theorem deifRohn_zero_diagonal_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {dLo dHi : n → ℝ} (hle : ∀ i, dLo i ≤ dHi i) :
    let D : IntervalMatrix n n :=
      ⟨Matrix.diagonal dLo, Matrix.diagonal dHi, fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simpa using hle i
        · simp [hij]⟩
    ∃ hsymD : D.IsSymmetric,
      hsymD.isHermitian_modMid.minEigenvalue - D.modRad.realSpectralRadius =
        (Matrix.isHermitian_diagonal dLo).minEigenvalue := by
  dsimp only
  let D : IntervalMatrix n n :=
    ⟨Matrix.diagonal dLo, Matrix.diagonal dHi, fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simpa using hle i
      · simp [hij]⟩
  have hsymD : D.IsSymmetric := ⟨Matrix.isSymm_diagonal dLo, Matrix.isSymm_diagonal dHi⟩
  have hmodMid : D.modMid = Matrix.diagonal dLo := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij]
  have hmodRad : D.modRad = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij]
  refine ⟨hsymD, ?_⟩
  rw [hsymD.isHermitian_modMid.minEigenvalue_congr hmodMid (Matrix.isHermitian_diagonal dLo),
    hmodRad, realSpectralRadius_zero, sub_zero]

private lemma finTwo_isSymm (a b d : ℝ) :
    (Matrix.of ![![a, b], ![b, d]]).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma finTwo_symm_minEigenvalue (a b d s : ℝ) (hs : 0 ≤ s)
    (hdisc : (a + d) ^ 2 - 4 * (a * d - b ^ 2) = (2 * s) ^ 2) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, d]]
    ∃ hM : M.IsHermitian, hM.minEigenvalue = (a + d) / 2 - s := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, d]]
  have hsym : M.IsSymm := finTwo_isSymm a b d
  have htr : M.trace = a + d := by simp [M, Matrix.trace_fin_two]
  have hdet : M.det = a * d - b ^ 2 := by simp [M, Matrix.det_fin_two]; ring
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsym, ?_⟩
  rw [Matrix.minEigenvalue_fin_two_of_isSymm hsym, htr, hdet, hdisc, Real.sqrt_sq (by linarith)]
  ring

private lemma finTwo_symm_nonneg_realSpectralRadius (a b d s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hdisc : (a + d) ^ 2 - 4 * (a * d - b ^ 2) = (2 * s) ^ 2) :
    (Matrix.of ![![a, b], ![b, d]]).realSpectralRadius = (a + d) / 2 + s := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, d]]
  have hsym : M.IsSymm := finTwo_isSymm a b d
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsym
  have hnn : ∀ i j : Fin 2, 0 ≤ M i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [M, ha, hb, hd]
  have htr : M.trace = a + d := by simp [M, Matrix.trace_fin_two]
  have hdet : M.det = a * d - b ^ 2 := by simp [M, Matrix.det_fin_two]; ring
  rw [Matrix.realSpectralRadius_eq_perronRoot, ← hH.eigenvalues₀_zero_eq_perronRoot hnn,
    ← Matrix.IsHermitian.maxEigenvalue_def, Matrix.maxEigenvalue_fin_two_of_isSymm hsym,
    htr, hdet, hdisc, Real.sqrt_sq (by linarith)]
  ring

private lemma finTwo_inf'_eq (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  refine le_antisymm
    (le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1)))
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- **Strict `2 × 2` separation witness for GGN, EM (`E = rad` and `E = diag`), and MK**:
for the non-diagonal symmetric interval matrix `A` with `A.lo = ![![118, 9], ![9, 198]]` and
`A.hi = ![![122, 75], ![75, 202]]`, and symmetric witness `S = ![![118, 75], ![75, 198]] ∈ A`, all
four lower bounds are strictly positive and strictly separated:
`0 < EM(rad) = 7 < GGN = 43 < MK = 47 < EM(diag) = 67 < λ_min(S) = 73 < λ_min(A.mid) = 102`,
and `S.PosDef` holds. -/
theorem intervalMatrix_bounds_separation_witness_fin_two :
    let Alo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![118, 9], ![9, 198]]
    let Ahi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![122, 75], ![75, 202]]
    let hle : ∀ i j, Alo i j ≤ Ahi i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [Alo, Ahi]
    let A : IntervalMatrix (Fin 2) (Fin 2) := ⟨Alo, Ahi, hle⟩
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![118, 75], ![75, 198]]
    ∃ (hsymA : A.IsSymmetric) (hS : S.IsHermitian),
      A.mem S ∧ S.PosDef ∧
      (hsymA.isHermitian_modMid.add hsymA.isHermitian_rad).minEigenvalue -
          (A.modRad + A.rad).realSpectralRadius = 7 ∧
      A.gershgorinLowerBound = 43 ∧
      hsymA.isHermitian_lo.minEigenvalue - (A.hi - A.lo).realSpectralRadius = 47 ∧
      hsymA.isHermitian_mid.minEigenvalue - A.rad.realSpectralRadius = 67 ∧
      hS.minEigenvalue = 73 ∧
      hsymA.isHermitian_mid.minEigenvalue = 102 := by
  dsimp only
  -- Step 1: Establish symmetry of `A`, membership `S ∈ A`, and `λ_min(S) = 73` (`S.PosDef`).
  set Alo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![118, 9], ![9, 198]]
  set Ahi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![122, 75], ![75, 202]]
  have hle : ∀ i j : Fin 2, Alo i j ≤ Ahi i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [Alo, Ahi]
  set A : IntervalMatrix (Fin 2) (Fin 2) := ⟨Alo, Ahi, hle⟩
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![118, 75], ![75, 198]]
  have hsymA : A.IsSymmetric := ⟨finTwo_isSymm 118 9 198, finTwo_isSymm 122 75 202⟩
  have hmem : A.mem S := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A, Alo, Ahi, S]
  obtain ⟨hS, hS_eig⟩ := finTwo_symm_minEigenvalue 118 75 198 85 (by norm_num) (by norm_num)
  norm_num at hS_eig
  have hS_pd : S.PosDef := hS.posDef_iff_minEigenvalue_pos.mpr (by rw [hS_eig]; norm_num)
  -- Step 2: Evaluate explicit `2 × 2` splitting matrices (`mid`, `rad`, `modMid + rad`, width).
  have hmid_eq : A.mid = Matrix.of ![![120, 42], ![42, 200]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Alo, Ahi]
  have hrad_eq : A.rad = Matrix.of ![![2, 33], ![33, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Alo, Ahi]
  have hmod_add_rad_eq : A.modMid + A.rad = Matrix.of ![![120, 75], ![75, 200]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Alo, Ahi]
  have hmodRad_add_rad_eq : A.modRad + A.rad = Matrix.of ![![2, 66], ![66, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Alo, Ahi]
  have hwid_eq : A.hi - A.lo = Matrix.of ![![4, 66], ![66, 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Alo, Ahi]
  -- Step 3: Compute the exact `minEigenvalue`, `realSpectralRadius`, and GGN values.
  obtain ⟨hMid, hMid_eig⟩ := finTwo_symm_minEigenvalue 120 42 200 58 (by norm_num) (by norm_num)
  norm_num at hMid_eig
  have hMid_congr : hsymA.isHermitian_mid.minEigenvalue = 102 :=
    (hsymA.isHermitian_mid.minEigenvalue_congr hmid_eq hMid).trans hMid_eig
  have hRad_rho : A.rad.realSpectralRadius = 35 := by
    rw [hrad_eq, finTwo_symm_nonneg_realSpectralRadius 2 33 2 33
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨hModR, hModR_eig⟩ := finTwo_symm_minEigenvalue 120 75 200 85 (by norm_num) (by norm_num)
  norm_num at hModR_eig
  have hModR_congr :
      (hsymA.isHermitian_modMid.add hsymA.isHermitian_rad).minEigenvalue = 75 :=
    ((hsymA.isHermitian_modMid.add hsymA.isHermitian_rad).minEigenvalue_congr
      hmod_add_rad_eq hModR).trans hModR_eig
  have hModRadR_rho : (A.modRad + A.rad).realSpectralRadius = 68 := by
    rw [hmodRad_add_rad_eq, finTwo_symm_nonneg_realSpectralRadius 2 66 2 66
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨hLo, hLo_eig⟩ := finTwo_symm_minEigenvalue 118 9 198 41 (by norm_num) (by norm_num)
  norm_num at hLo_eig
  have hLo_congr : hsymA.isHermitian_lo.minEigenvalue = 117 :=
    (hsymA.isHermitian_lo.minEigenvalue_congr rfl hLo).trans hLo_eig
  have hWid_rho : (A.hi - A.lo).realSpectralRadius = 70 := by
    rw [hwid_eq, finTwo_symm_nonneg_realSpectralRadius 4 66 4 66
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hGGN : A.gershgorinLowerBound = 43 := by
    have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have hr0 : A.gershgorinRowLower 0 = 43 := by
      rw [gershgorinRowLower_def, her0, Finset.sum_singleton]
      norm_num [A, Alo, Ahi]
    have hr1 : A.gershgorinRowLower 1 = 123 := by
      rw [gershgorinRowLower_def, her1, Finset.sum_singleton]
      norm_num [A, Alo, Ahi]
    rw [gershgorinLowerBound_def, finTwo_inf'_eq, hr0, hr1]
    norm_num
  refine ⟨hsymA, hS, hmem, hS_pd, ?_, hGGN, ?_, ?_, hS_eig, hMid_congr⟩
  · rw [hModR_congr, hModRadR_rho]; norm_num
  · rw [hLo_congr, hWid_rho]; norm_num
  · rw [hMid_congr, hRad_rho]; norm_num

/-- **Diagonal sharpness `2 × 2` witness**: for `D` with `D.lo = ![![2, 0], ![0, 5]]` and
`D.hi = ![![4, 0], ![0, 7]]`, `D.lo ∈ D` has `minEigenvalue = 2`, GGN and all three EM bounds
(`E = 0`, `E = diag(rad)`, `E = rad`) attain exact equality `= 2`, while MK gives `0 < 2`. -/
theorem intervalMatrix_diagonal_sharpness_witness_fin_two :
    let Dlo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 5]]
    let Dhi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 0], ![0, 7]]
    let hle : ∀ i j, Dlo i j ≤ Dhi i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [Dlo, Dhi]
    let D : IntervalMatrix (Fin 2) (Fin 2) := ⟨Dlo, Dhi, hle⟩
    ∃ hsymD : D.IsSymmetric,
      D.mem D.lo ∧
      hsymD.isHermitian_lo.minEigenvalue = 2 ∧
      D.gershgorinLowerBound = 2 ∧
      hsymD.isHermitian_modMid.minEigenvalue - D.modRad.realSpectralRadius = 2 ∧
      hsymD.isHermitian_mid.minEigenvalue - D.rad.realSpectralRadius = 2 ∧
      (hsymD.isHermitian_modMid.add hsymD.isHermitian_rad).minEigenvalue -
          (D.modRad + D.rad).realSpectralRadius = 2 ∧
      hsymD.isHermitian_lo.minEigenvalue - (D.hi - D.lo).realSpectralRadius = 0 := by
  dsimp only
  -- Step 1: Verify symmetry, `λ_min(D.lo) = 2`, and diagonal sharpness of GGN.
  set Dlo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 5]]
  set Dhi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 0], ![0, 7]]
  have hle : ∀ i j : Fin 2, Dlo i j ≤ Dhi i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [Dlo, Dhi]
  set D : IntervalMatrix (Fin 2) (Fin 2) := ⟨Dlo, Dhi, hle⟩
  have hsymD : D.IsSymmetric := ⟨finTwo_isSymm 2 0 5, finTwo_isSymm 4 0 7⟩
  have hDlo_eq : D.lo = Matrix.diagonal ![2, 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dlo]
  have hDlo_eig : hsymD.isHermitian_lo.minEigenvalue = 2 := by
    rw [hsymD.isHermitian_lo.minEigenvalue_congr hDlo_eq (Matrix.isHermitian_diagonal ![2, 5]),
      Matrix.IsHermitian.minEigenvalue_diagonal, finTwo_inf'_eq]
    norm_num
  have hGGN : D.gershgorinLowerBound = 2 := by
    have hDhi_eq : D.hi = Matrix.diagonal ![4, 7] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dhi]
    have hdiag_le : ∀ i : Fin 2, (![(2 : ℝ), 5]) i ≤ (![(4 : ℝ), 7]) i := fun i ↦ by
      fin_cases i <;> norm_num
    have hD_eq : D = ⟨Matrix.diagonal ![2, 5], Matrix.diagonal ![4, 7], fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simpa using hdiag_le i
        · simp [hij]⟩ := by
      ext i j <;> simp [hDlo_eq, hDhi_eq]
    rw [hD_eq, gershgorinLowerBound_diagonal_eq hdiag_le,
      Matrix.IsHermitian.minEigenvalue_diagonal, finTwo_inf'_eq]
    norm_num
  -- Step 2: Compute the three EM bounds (`E = 0`, `E = diag(rad)`, `E = rad`) and the MK bound.
  have hmodMid_eq : D.modMid = D.lo := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [D, Dlo, Dhi]
  have hmodRad_eq : D.modRad = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [D, Dlo, Dhi]
  have hEM0 : hsymD.isHermitian_modMid.minEigenvalue - D.modRad.realSpectralRadius = 2 := by
    rw [hsymD.isHermitian_modMid.minEigenvalue_congr hmodMid_eq hsymD.isHermitian_lo,
      hmodRad_eq, realSpectralRadius_zero, sub_zero, hDlo_eig]
  have hmid_eq : D.mid = Matrix.diagonal ![3, 6] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [D, Dlo, Dhi]
  have hmid_eig : hsymD.isHermitian_mid.minEigenvalue = 3 := by
    rw [hsymD.isHermitian_mid.minEigenvalue_congr hmid_eq (Matrix.isHermitian_diagonal ![3, 6]),
      Matrix.IsHermitian.minEigenvalue_diagonal, finTwo_inf'_eq]
    norm_num
  have hrad_eq : D.rad = Matrix.of ![![1, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [D, Dlo, Dhi]
  have hrad_rho : D.rad.realSpectralRadius = 1 := by
    rw [hrad_eq, finTwo_symm_nonneg_realSpectralRadius 1 0 1 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hmodMid_rad_eq : D.modMid + D.rad = D.mid := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [D, Dlo, Dhi]
  have hmodRad_rad_eq : D.modRad + D.rad = D.rad := by
    rw [hmodRad_eq, zero_add]
  have hwid_eq : D.hi - D.lo = Matrix.of ![![2, 0], ![0, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [D, Dlo, Dhi]
  have hwid_rho : (D.hi - D.lo).realSpectralRadius = 2 := by
    rw [hwid_eq, finTwo_symm_nonneg_realSpectralRadius 2 0 2 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hsymD, D.mem_lo, hDlo_eig, hGGN, hEM0, ?_, ?_, ?_⟩
  · rw [hmid_eig, hrad_rho]; norm_num
  · rw [(hsymD.isHermitian_modMid.add hsymD.isHermitian_rad).minEigenvalue_congr
      hmodMid_rad_eq hsymD.isHermitian_mid, hmid_eig, hmodRad_rad_eq, hrad_rho]
    norm_num
  · rw [hDlo_eig, hwid_rho]; norm_num

end Witnesses

end IntervalMatrix

end

end NumericalAnalysis
