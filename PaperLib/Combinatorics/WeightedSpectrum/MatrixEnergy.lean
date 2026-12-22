module

public import PaperLib.Combinatorics.SimpleGraph.Energy

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Matrix Energy, Spectral Integrality, Small-Matrix Energy Formulas, and Rank-One Rigidity

This module develops characteristic-polynomial matrix energy, real Hermitian matrix energy,
integral-spectrum predicates, small-matrix energy identities for `2 × 2` and `3 × 3` real matrices,
and spectral rigidity for zero-diagonal matrices with two eigenvalues (a simple eigenvalue and one
rank-one perturbation of a scalar matrix), bridging cleanly to `SimpleGraph.energy` and
`SimpleGraph.IsIntegral` on top of `PaperLib.Combinatorics.SimpleGraph.Energy`,
`PaperLib.Combinatorics.SimpleGraph.Spectrum`, `Mathlib.Analysis.Matrix.Spectrum`, and
`TauCeti.Analysis.Matrix.Eigenvalues.Basic`.

## Main declarations

- **Characteristic-polynomial and Hermitian matrix energy**:
  `Matrix.charpolyEnergy`, `Matrix.charpolyEnergy_def`, `Matrix.charpolyEnergy_nonneg`,
  `Matrix.charpolyEnergy_zero`, `Matrix.charpolyEnergy_eq_of_charpoly_eq`,
  `Matrix.charpolyEnergy_reindex`, `Matrix.sum_map_abs_roots_X_sub_C_pow`,
  `Matrix.sum_map_abs_roots_X_add_C_pow`, `Matrix.sum_abs_roots_mul`,
  `Matrix.sum_abs_roots_prod_X_add_C_pow`, `Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul`,
  `Matrix.charpolyEnergy_eq_add_of_charpoly_eq_charpoly_mul`, `Matrix.IsHermitian.energy`,
  `Matrix.IsHermitian.energy_def`, `Matrix.IsHermitian.energy_eq_sum_eigenvalues₀`,
  `Matrix.IsHermitian.energy_eq_charpolyEnergy`, `Matrix.IsHermitian.energy_nonneg`,
  `Matrix.IsHermitian.energy_zero`, `Matrix.IsHermitian.charpoly_smul_eq`,
  `Matrix.IsHermitian.energy_smul`, `Matrix.IsHermitian.energy_neg`,
  `Matrix.IsHermitian.energy_reindex`.
- **Spectral integrality and simple-graph bridge**:
  `Matrix.HasIntegralSpectrum`, `Matrix.hasIntegralSpectrum_iff`,
  `Matrix.hasIntegralSpectrum_iff_of_charpoly_eq`, `Matrix.hasIntegralSpectrum_reindex_iff`,
  `Matrix.IsHermitian.HasIntegralEigenvalues`, `Matrix.IsHermitian.hasIntegralEigenvalues_iff`,
  `Matrix.IsHermitian.hasIntegralSpectrum_iff_hasIntegralEigenvalues`,
  `Matrix.hasIntegralSpectrum_diagonal_one_neg_one`,
  `Matrix.not_hasIntegralSpectrum_diagonal_half_zero`,
  `Matrix.IsHermitian.hasIntegralEigenvalues_diagonal_one_neg_one`,
  `Matrix.IsHermitian.not_hasIntegralEigenvalues_diagonal_half_zero`,
  `SimpleGraph.energy_eq_isHermitian_energy`, `SimpleGraph.energy_eq_charpolyEnergy`,
  `SimpleGraph.IsIntegral`, `SimpleGraph.isIntegral_def`, `SimpleGraph.isIntegral_iff`,
  `SimpleGraph.isIntegral_iff_forall_adjEigenvalues`, `SimpleGraph.Iso.isIntegral_iff`,
  `SimpleGraph.isIntegral_top_fin_two`, `SimpleGraph.not_isIntegral_pathGraph_three`.
- **Small-matrix energy formulas (`2 × 2` and `3 × 3`)**:
  `Matrix.twoByTwoZeroDiag`, `Matrix.twoByTwoZeroDiag_def`,
  `Matrix.twoByTwoZeroDiag_apply_zero_zero`, `Matrix.twoByTwoZeroDiag_apply_zero_one`,
  `Matrix.twoByTwoZeroDiag_apply_one_zero`, `Matrix.twoByTwoZeroDiag_apply_one_one`,
  `Matrix.twoByTwoPosRoot`, `Matrix.twoByTwoPosRoot_def`,
  `Matrix.twoByTwoNegRoot`, `Matrix.twoByTwoNegRoot_def`,
  `Matrix.charpoly_twoByTwoZeroDiag`, `Matrix.charpoly_twoByTwoZeroDiag_eq_mul`,
  `Matrix.twoByTwoPosRoot_pos`, `Matrix.twoByTwoNegRoot_neg`,
  `Matrix.charpolyEnergy_twoByTwoZeroDiag`, `Matrix.charpolyEnergy_two_by_two_of_det_lt_zero`,
  `Matrix.charpolyEnergy_eq_two_mul_sub_sum_of_charpoly_eq_cubic`,
  `Matrix.charpolyEnergy_eq_two_mul_sub_trace_of_charpoly_eq_cubic`,
  `Matrix.cubic_root_signs_of_vieta`, `Matrix.lt_root_of_eval_cubic_neg`.
- **Two-eigenvalue rank-one zero-diagonal spectral rigidity**:
  `Matrix.mul_sq_eq_neg_of_rank_one_zero_diag`,
  `Matrix.add_sub_one_mul_eq_zero_of_rank_one_zero_diag`,
  `Matrix.snd_eigenvalue_eq_neg_div_of_rank_one_zero_diag`,
  `Matrix.sq_eq_one_div_of_rank_one_zero_diag`,
  `Matrix.offDiag_eq_div_of_rank_one_zero_diag_of_nonneg`,
  `Matrix.offDiag_eq_div_of_rank_one_zero_diag_of_pos`,
  `Matrix.eq_of_sqrt_mul_eq_const`, `Matrix.eq_of_mul_symm_weight_eq_const`.

## References

* Monu Kadyan, Bikash Bhattacharjya, *Integral Mixed Circulant Graphs*, arXiv:2106.01261 (2021)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Polynomial

/-! ### 1. Characteristic-Polynomial Matrix Energy and Hermitian Matrix Energy -/

namespace Matrix

section CharpolyEnergy

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The **characteristic-polynomial energy** of a real square matrix `M`, defined as the sum of
the absolute values of the real roots of `M.charpoly` counted with algebraic multiplicity. -/
noncomputable def charpolyEnergy (M : Matrix n n ℝ) : ℝ :=
  (M.charpoly.roots.map abs).sum

/-- Definitional expansion of `Matrix.charpolyEnergy`. -/
theorem charpolyEnergy_def (M : Matrix n n ℝ) :
    M.charpolyEnergy = (M.charpoly.roots.map abs).sum :=
  rfl

/-- The characteristic-polynomial energy of any real square matrix is nonnegative. -/
theorem charpolyEnergy_nonneg (M : Matrix n n ℝ) : 0 ≤ M.charpolyEnergy := by
  rw [charpolyEnergy_def]
  refine Multiset.sum_nonneg fun x hx ↦ ?_
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
  exact abs_nonneg r

/-- The zero matrix has characteristic-polynomial energy `0`. -/
@[simp]
theorem charpolyEnergy_zero : (0 : Matrix n n ℝ).charpolyEnergy = 0 := by
  rw [charpolyEnergy_def, charpoly_zero, Polynomial.roots_X_pow, Multiset.map_nsmul,
    Multiset.sum_nsmul]
  simp

/-- Matrices with equal characteristic polynomials have equal characteristic-polynomial energy. -/
theorem charpolyEnergy_eq_of_charpoly_eq {M : Matrix n n ℝ} {N : Matrix m m ℝ}
    (h : M.charpoly = N.charpoly) :
    M.charpolyEnergy = N.charpolyEnergy := by
  rw [charpolyEnergy_def, charpolyEnergy_def, h]

/-- Reindexing a real square matrix along an equivalence preserves its characteristic-polynomial
energy. -/
theorem charpolyEnergy_reindex (e : n ≃ m) (M : Matrix n n ℝ) :
    (Matrix.reindex e e M).charpolyEnergy = M.charpolyEnergy :=
  charpolyEnergy_eq_of_charpoly_eq (charpoly_reindex e M)

/-- The sum of absolute values of the roots of `(X - C a) ^ k` in `ℝ[X]` equals `k * |a|`. -/
theorem sum_map_abs_roots_X_sub_C_pow (a : ℝ) (k : ℕ) :
    (((Polynomial.X - Polynomial.C a) ^ k).roots.map abs).sum = (k : ℝ) * |a| := by
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul]

/-- The sum of absolute values of the roots of `(X + C a) ^ k` in `ℝ[X]` equals `k * |a|`. -/
theorem sum_map_abs_roots_X_add_C_pow (a : ℝ) (k : ℕ) :
    (((Polynomial.X + Polynomial.C a) ^ k).roots.map abs).sum = (k : ℝ) * |a| := by
  have h : Polynomial.X + Polynomial.C a = Polynomial.X - Polynomial.C (-a) := by
    rw [map_neg, sub_neg_eq_add]
  rw [h, sum_map_abs_roots_X_sub_C_pow, abs_neg]

/-- For nonzero real polynomials `p` and `q`, the sum of absolute values of the roots of `p * q`
equals the sum of those for `p` and `q`. -/
theorem sum_abs_roots_mul {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ((p * q).roots.map abs).sum = (p.roots.map abs).sum + (q.roots.map abs).sum := by
  rw [Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.map_add, Multiset.sum_add]

/-- The sum of absolute values of the roots of a finite product `∏ i ∈ s, (X + C (a i)) ^ k i`
in `ℝ[X]` equals `∑ i ∈ s, (k i : ℝ) * |a i|`. -/
theorem sum_abs_roots_prod_X_add_C_pow {ι : Type*} (s : Finset ι) (a : ι → ℝ) (k : ι → ℕ) :
    ((∏ i ∈ s, (Polynomial.X + Polynomial.C (a i)) ^ k i).roots.map abs).sum =
      ∑ i ∈ s, (k i : ℝ) * |a i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfactor : ((Polynomial.X + Polynomial.C (a i)) ^ k i).Monic :=
      (Polynomial.monic_X_add_C (a i)).pow (k i)
    have hprod : (∏ j ∈ s, (Polynomial.X + Polynomial.C (a j)) ^ k j).Monic :=
      Polynomial.monic_prod_of_monic s _ fun j _ ↦ (Polynomial.monic_X_add_C (a j)).pow (k j)
    rw [Finset.prod_insert hi, sum_abs_roots_mul hfactor.ne_zero hprod.ne_zero,
      sum_map_abs_roots_X_add_C_pow, ih, Finset.sum_insert hi]

/-- If `M.charpoly = p * q` with both factors nonzero, then `M.charpolyEnergy` splits additively
into the sums of absolute values of the roots of `p` and `q`. -/
theorem charpolyEnergy_eq_add_of_charpoly_eq_mul {M : Matrix n n ℝ} {p q : ℝ[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (h : M.charpoly = p * q) :
    M.charpolyEnergy = (p.roots.map abs).sum + (q.roots.map abs).sum := by
  rw [charpolyEnergy_def, h, sum_abs_roots_mul hp hq]

/-- If `M.charpoly = N.charpoly * q` with `q ≠ 0`, then `M.charpolyEnergy` equals
`N.charpolyEnergy` plus the sum of absolute values of the roots of `q`. -/
theorem charpolyEnergy_eq_add_of_charpoly_eq_charpoly_mul {M : Matrix n n ℝ} {N : Matrix m m ℝ}
    {q : ℝ[X]} (hq : q ≠ 0) (h : M.charpoly = N.charpoly * q) :
    M.charpolyEnergy = N.charpolyEnergy + (q.roots.map abs).sum := by
  rw [charpolyEnergy_eq_add_of_charpoly_eq_mul N.charpoly_monic.ne_zero hq h, charpolyEnergy_def]

end CharpolyEnergy

section HermitianEnergy

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The **energy** of a real Hermitian matrix `A`, defined as the sum of the absolute values of
its real eigenvalues `∑ i, |hA.eigenvalues i|`. -/
noncomputable def IsHermitian.energy {A : Matrix n n ℝ} (hA : A.IsHermitian) : ℝ :=
  ∑ i : n, |hA.eigenvalues i|

/-- Definitional expansion of `Matrix.IsHermitian.energy`. -/
theorem IsHermitian.energy_def {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    hA.energy = ∑ i : n, |hA.eigenvalues i| :=
  rfl

/-- The energy of a real Hermitian matrix equals the sum of absolute values of its sorted
eigenvalues `hA.eigenvalues₀`. -/
theorem IsHermitian.energy_eq_sum_eigenvalues₀ {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    hA.energy = ∑ i : Fin (Fintype.card n), |hA.eigenvalues₀ i| := by
  rw [energy_def]
  refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
    fun i ↦ ?_).symm
  rw [hA.eigenvalues_apply_equivOfCardEq]

/-- For a real Hermitian matrix, its eigenvalue energy coincides with its characteristic-polynomial
energy. -/
theorem IsHermitian.energy_eq_charpolyEnergy {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    hA.energy = A.charpolyEnergy := by
  rw [charpolyEnergy_def, hA.roots_charpoly_eq_eigenvalues, Multiset.map_map, energy_def,
    Finset.sum_eq_multiset_sum]
  rfl

/-- The energy of any real Hermitian matrix is nonnegative. -/
theorem IsHermitian.energy_nonneg {A : Matrix n n ℝ} (hA : A.IsHermitian) : 0 ≤ hA.energy :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The zero Hermitian matrix has energy `0`. -/
@[simp]
theorem IsHermitian.energy_zero : (isHermitian_zero : (0 : Matrix n n ℝ).IsHermitian).energy = 0 :=
  by rw [energy_eq_charpolyEnergy, charpolyEnergy_zero]

/-- Scaling a real Hermitian matrix `A` by `c : ℝ` scales its characteristic polynomial roots by
`c`: `(c • A).charpoly = ∏ i, (X - C (c * hA.eigenvalues i))`. -/
theorem IsHermitian.charpoly_smul_eq {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (c * hA.eigenvalues i)) := by
  have hdiag : c • A =
      Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (diagonal fun i ↦ c * hA.eigenvalues i) := by
    have hspec := congrArg (c • ·) hA.spectral_theorem
    simpa only [← map_smul, ← diagonal_smul, RCLike.ofReal_real_eq_id, Function.id_comp,
      Pi.smul_def, smul_eq_mul] using hspec
  conv_lhs => rw [hdiag, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]
  simp [charpoly_diagonal]

/-- Scaling a real Hermitian matrix `A` by `c : ℝ` scales its energy by `|c|`. -/
theorem IsHermitian.energy_smul {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (hA.smul (IsSelfAdjoint.all c)).energy = |c| * hA.energy := by
  rw [energy_eq_charpolyEnergy, charpolyEnergy_def, hA.charpoly_smul_eq c]
  have hne : ∏ i : n, (Polynomial.X - Polynomial.C (c * hA.eigenvalues i)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [Polynomial.roots_prod _ _ hne]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
    Function.comp_def, abs_mul]
  rw [← Finset.sum_eq_multiset_sum, ← Finset.mul_sum, energy_def]

/-- Negating a real Hermitian matrix preserves its energy. -/
theorem IsHermitian.energy_neg {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    hA.neg.energy = hA.energy := by
  have hneg : (-A) = (-1 : ℝ) • A := by simp
  have h := hA.energy_smul (-1)
  have hcast : (hA.smul (IsSelfAdjoint.all (-1 : ℝ))).energy = hA.neg.energy := by
    rw [energy_eq_charpolyEnergy, energy_eq_charpolyEnergy, ← hneg]
  rw [hcast, abs_neg, abs_one, one_mul] at h
  exact h

/-- Reindexing a real Hermitian matrix along an equivalence preserves its energy. -/
@[simp]
theorem IsHermitian.energy_reindex {A : Matrix n n ℝ} (hA : A.IsHermitian) (e : n ≃ m) :
    (hA.reindex e).energy = hA.energy := by
  rw [energy_eq_charpolyEnergy, energy_eq_charpolyEnergy, charpolyEnergy_reindex]

end HermitianEnergy

section IntegralSpectrum

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- A real square matrix `M` has **integral spectrum** if every real root of its characteristic
polynomial is an integer. -/
def HasIntegralSpectrum (M : Matrix n n ℝ) : Prop :=
  ∀ r ∈ M.charpoly.roots, ∃ k : ℤ, r = (k : ℝ)

/-- Characterizing `Matrix.HasIntegralSpectrum` via roots of `M.charpoly`. -/
@[simp]
theorem hasIntegralSpectrum_iff (M : Matrix n n ℝ) :
    M.HasIntegralSpectrum ↔ ∀ r ∈ M.charpoly.roots, ∃ k : ℤ, r = (k : ℝ) :=
  Iff.rfl

/-- Matrices with equal characteristic polynomials agree on `Matrix.HasIntegralSpectrum`. -/
theorem hasIntegralSpectrum_iff_of_charpoly_eq {M : Matrix n n ℝ} {N : Matrix m m ℝ}
    (h : M.charpoly = N.charpoly) :
    M.HasIntegralSpectrum ↔ N.HasIntegralSpectrum := by
  simp only [hasIntegralSpectrum_iff, h]

/-- Reindexing a real square matrix preserves `Matrix.HasIntegralSpectrum`. -/
theorem hasIntegralSpectrum_reindex_iff (e : n ≃ m) (M : Matrix n n ℝ) :
    (Matrix.reindex e e M).HasIntegralSpectrum ↔ M.HasIntegralSpectrum :=
  hasIntegralSpectrum_iff_of_charpoly_eq (charpoly_reindex e M)

/-- A real Hermitian matrix `A` has **integral eigenvalues** if every eigenvalue `hA.eigenvalues i`
is an integer. -/
def IsHermitian.HasIntegralEigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) : Prop :=
  ∀ i : n, ∃ k : ℤ, hA.eigenvalues i = (k : ℝ)

/-- Characterizing `Matrix.IsHermitian.HasIntegralEigenvalues` entrywise on `hA.eigenvalues`. -/
@[simp]
theorem IsHermitian.hasIntegralEigenvalues_iff {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    hA.HasIntegralEigenvalues ↔ ∀ i : n, ∃ k : ℤ, hA.eigenvalues i = (k : ℝ) :=
  Iff.rfl

/-- For a real Hermitian matrix, having integral spectrum is equivalent to having integral
eigenvalues. -/
theorem IsHermitian.hasIntegralSpectrum_iff_hasIntegralEigenvalues {A : Matrix n n ℝ}
    (hA : A.IsHermitian) :
    A.HasIntegralSpectrum ↔ hA.HasIntegralEigenvalues := by
  rw [hasIntegralSpectrum_iff, hasIntegralEigenvalues_iff, hA.roots_charpoly_eq_eigenvalues]
  simp

/-- Positive non-vacuity witness on the nontrivial index type `Fin 2`: the diagonal matrix
`diag(1, -1)` has integral spectrum. -/
theorem hasIntegralSpectrum_diagonal_one_neg_one :
    (diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1)).HasIntegralSpectrum := by
  rw [hasIntegralSpectrum_iff, charpoly_diagonal]
  have hne : ∏ i : Fin 2, (Polynomial.X - Polynomial.C (if i = 0 then (1 : ℝ) else -1)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [Polynomial.roots_prod _ _ hne]
  intro r hr
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.mem_map,
    Finset.mem_val, Finset.mem_univ, true_and] at hr
  obtain ⟨i, rfl⟩ := hr
  fin_cases i
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

/-- Negative witness on the nontrivial index type `Fin 2`: the diagonal matrix `diag(1/2, 0)` does
not have integral spectrum. -/
theorem not_hasIntegralSpectrum_diagonal_half_zero :
    ¬ (diagonal (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 0)).HasIntegralSpectrum := by
  rw [hasIntegralSpectrum_iff, charpoly_diagonal]
  have hne : ∏ i : Fin 2, (Polynomial.X - Polynomial.C (if i = 0 then (1 / 2 : ℝ) else 0)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [Polynomial.roots_prod _ _ hne]
  intro h
  have hmem : (1 / 2 : ℝ) ∈
      Finset.univ.val.bind fun i : Fin 2 ↦
        (Polynomial.X - Polynomial.C (if i = 0 then (1 / 2 : ℝ) else 0)).roots := by
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.mem_map,
      Finset.mem_val, Finset.mem_univ, true_and]
    exact ⟨0, by simp⟩
  obtain ⟨k, hk⟩ := h (1 / 2) hmem
  have h2k : (2 * k : ℤ) = 1 := by
    have : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- Positive witness for `Matrix.IsHermitian.HasIntegralEigenvalues` on `Fin 2`: the real
Hermitian diagonal matrix `diag(1, -1)` has integral eigenvalues. -/
theorem IsHermitian.hasIntegralEigenvalues_diagonal_one_neg_one :
    (isHermitian_diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1)).HasIntegralEigenvalues :=
  (isHermitian_diagonal _).hasIntegralSpectrum_iff_hasIntegralEigenvalues.mp
    hasIntegralSpectrum_diagonal_one_neg_one

/-- Negative witness for `Matrix.IsHermitian.HasIntegralEigenvalues` on `Fin 2`: the real
Hermitian diagonal matrix `diag(1/2, 0)` does not have integral eigenvalues. -/
theorem IsHermitian.not_hasIntegralEigenvalues_diagonal_half_zero :
    ¬ (isHermitian_diagonal
        (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 0)).HasIntegralEigenvalues :=
  fun h ↦ not_hasIntegralSpectrum_diagonal_half_zero
    ((isHermitian_diagonal _).hasIntegralSpectrum_iff_hasIntegralEigenvalues.mpr h)

end IntegralSpectrum

end Matrix

/-! ### 2. Bridge to `SimpleGraph.energy` and `SimpleGraph.IsIntegral` -/

namespace SimpleGraph

section GraphBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph energy `G.energy` equals the Hermitian matrix energy of `G.adjMatrix ℝ`. -/
theorem energy_eq_isHermitian_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy = G.isHermitian_adjMatrix_real.energy := by
  rw [energy_def, adjEigenvalues_def, G.isHermitian_adjMatrix_real.energy_eq_sum_eigenvalues₀]

/-- The graph energy `G.energy` equals the characteristic-polynomial energy of `G.adjMatrix ℝ`. -/
theorem energy_eq_charpolyEnergy (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy = (G.adjMatrix ℝ).charpolyEnergy := by
  rw [G.energy_eq_isHermitian_energy, G.isHermitian_adjMatrix_real.energy_eq_charpolyEnergy]

/-- A finite simple graph `G` is **integral** if the real adjacency matrix `G.adjMatrix ℝ` has
integral spectrum, i.e., all eigenvalues of `G` are integers. -/
def IsIntegral (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (G.adjMatrix ℝ).HasIntegralSpectrum

/-- Definitional expansion of `SimpleGraph.IsIntegral` in terms of `Matrix.HasIntegralSpectrum`. -/
theorem isIntegral_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsIntegral ↔ (G.adjMatrix ℝ).HasIntegralSpectrum :=
  Iff.rfl

/-- Characterizing `SimpleGraph.IsIntegral` via the roots of `(G.adjMatrix ℝ).charpoly`. -/
@[simp]
theorem isIntegral_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsIntegral ↔ ∀ r ∈ (G.adjMatrix ℝ).charpoly.roots, ∃ k : ℤ, r = (k : ℝ) :=
  Iff.rfl

/-- A finite simple graph `G` is integral if and only if every ordered real adjacency eigenvalue
`G.adjEigenvalues i` is an integer. -/
theorem isIntegral_iff_forall_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsIntegral ↔ ∀ i : Fin (Fintype.card V), ∃ k : ℤ, G.adjEigenvalues i = (k : ℝ) := by
  rw [isIntegral_iff, G.roots_charpoly_adjMatrix_real]
  simp

/-- Isomorphic finite simple graphs agree on `SimpleGraph.IsIntegral`. -/
theorem Iso.isIntegral_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.IsIntegral ↔ H.IsIntegral :=
  Matrix.hasIntegralSpectrum_iff_of_charpoly_eq (e.charpoly_adjMatrix_eq ℝ)

/-- Positive witness for `SimpleGraph.IsIntegral`: the complete graph `K₂` on `Fin 2` has
eigenvalues `1` and `-1`, hence is integral. -/
theorem isIntegral_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsIntegral := by
  have hcp : ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), adjMatrix_apply, top_adj,
      ne_eq, not_true_eq_false, ↓reduceIte, zero_ne_one, not_false_eq_true, one_ne_zero]
    simp only [map_zero, map_one, sub_zero, map_neg]
    ring
  rw [isIntegral_iff, hcp,
    Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero (-1))),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  intro r hr
  simp only [Multiset.mem_add, Multiset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩

/-- Negative witness for `SimpleGraph.IsIntegral`: the path graph `P₃ = pathGraph 3` has
eigenvalues `√2, 0, -√2`, hence is not integral. -/
theorem not_isIntegral_pathGraph_three : ¬ (pathGraph 3).IsIntegral := by
  have hcp : ((pathGraph 3).adjMatrix ℝ).charpoly = Polynomial.X ^ 3 - 2 * Polynomial.X := by
    rw [charpoly_adjMatrix_pathGraph_add_two ℝ 1, charpoly_adjMatrix_pathGraph_add_two ℝ 0,
      charpoly_adjMatrix_pathGraph_one, charpoly_adjMatrix_pathGraph_zero]
    ring
  intro h
  have hmem : Real.sqrt 2 ∈ ((pathGraph 3).adjMatrix ℝ).charpoly.roots := by
    rw [Polynomial.mem_roots ((pathGraph 3).adjMatrix ℝ).charpoly_monic.ne_zero, Polynomial.IsRoot,
      hcp]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring,
      Real.sq_sqrt (by norm_num)]
    ring
  obtain ⟨k, hk⟩ := h (Real.sqrt 2) hmem
  exact irrational_sqrt_two.ne_int k hk

end GraphBridge

end SimpleGraph

/-! ### 3. Small-Matrix Energy Formulas (`2 × 2` and `3 × 3`) -/

namespace Matrix

section SmallMatrixEnergy

/-- The `2 × 2` real matrix with `(0, 0)`-entry `0`, `(0, 1)`-entry `b`, `(1, 0)`-entry `c`,
and `(1, 1)`-entry `d`. -/
def twoByTwoZeroDiag (b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else b) else (if j = 0 then c else d)

/-- Definitional expansion of `Matrix.twoByTwoZeroDiag`. -/
theorem twoByTwoZeroDiag_def (b c d : ℝ) :
    twoByTwoZeroDiag b c d =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else b) else (if j = 0 then c else d) :=
  rfl

/-- The `(0, 0)`-entry of `Matrix.twoByTwoZeroDiag b c d` is `0`. -/
@[simp, grind =]
theorem twoByTwoZeroDiag_apply_zero_zero (b c d : ℝ) : twoByTwoZeroDiag b c d 0 0 = 0 := by
  simp [twoByTwoZeroDiag_def]

/-- The `(0, 1)`-entry of `Matrix.twoByTwoZeroDiag b c d` is `b`. -/
@[simp, grind =]
theorem twoByTwoZeroDiag_apply_zero_one (b c d : ℝ) : twoByTwoZeroDiag b c d 0 1 = b := by
  simp [twoByTwoZeroDiag_def]

/-- The `(1, 0)`-entry of `Matrix.twoByTwoZeroDiag b c d` is `c`. -/
@[simp, grind =]
theorem twoByTwoZeroDiag_apply_one_zero (b c d : ℝ) : twoByTwoZeroDiag b c d 1 0 = c := by
  simp [twoByTwoZeroDiag_def]

/-- The `(1, 1)`-entry of `Matrix.twoByTwoZeroDiag b c d` is `d`. -/
@[simp, grind =]
theorem twoByTwoZeroDiag_apply_one_one (b c d : ℝ) : twoByTwoZeroDiag b c d 1 1 = d := by
  simp [twoByTwoZeroDiag_def]

/-- The larger quadratic root `(d + √(d² + 4bc)) / 2` of `X² - d X - bc`. -/
noncomputable def twoByTwoPosRoot (b c d : ℝ) : ℝ :=
  (d + Real.sqrt (d ^ 2 + 4 * b * c)) / 2

/-- Definitional expansion of `Matrix.twoByTwoPosRoot`. -/
theorem twoByTwoPosRoot_def (b c d : ℝ) :
    twoByTwoPosRoot b c d = (d + Real.sqrt (d ^ 2 + 4 * b * c)) / 2 :=
  rfl

/-- The smaller quadratic root `(d - √(d² + 4bc)) / 2` of `X² - d X - bc`. -/
noncomputable def twoByTwoNegRoot (b c d : ℝ) : ℝ :=
  (d - Real.sqrt (d ^ 2 + 4 * b * c)) / 2

/-- Definitional expansion of `Matrix.twoByTwoNegRoot`. -/
theorem twoByTwoNegRoot_def (b c d : ℝ) :
    twoByTwoNegRoot b c d = (d - Real.sqrt (d ^ 2 + 4 * b * c)) / 2 :=
  rfl

/-- The characteristic polynomial of `Matrix.twoByTwoZeroDiag b c d` is
`X ^ 2 - C d * X - C (b * c)`. -/
theorem charpoly_twoByTwoZeroDiag (b c d : ℝ) :
    (twoByTwoZeroDiag b c d).charpoly =
      Polynomial.X ^ 2 - Polynomial.C d * Polynomial.X - Polynomial.C (b * c) := by
  rw [charpoly, det_fin_two]
  simp only [charmatrix_apply_eq,
    charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    twoByTwoZeroDiag_apply_zero_zero, twoByTwoZeroDiag_apply_zero_one,
    twoByTwoZeroDiag_apply_one_zero, twoByTwoZeroDiag_apply_one_one,
    map_zero, sub_zero, map_mul]
  ring

/-- When the discriminant `d ^ 2 + 4 * b * c` is nonnegative, `(twoByTwoZeroDiag b c d).charpoly`
factors over `ℝ` into `(X - C (twoByTwoPosRoot b c d)) * (X - C (twoByTwoNegRoot b c d))`. -/
theorem charpoly_twoByTwoZeroDiag_eq_mul {b c d : ℝ} (h : 0 ≤ d ^ 2 + 4 * b * c) :
    (twoByTwoZeroDiag b c d).charpoly =
      (Polynomial.X - Polynomial.C (twoByTwoPosRoot b c d)) *
        (Polynomial.X - Polynomial.C (twoByTwoNegRoot b c d)) := by
  rw [charpoly_twoByTwoZeroDiag]
  have hsum : twoByTwoPosRoot b c d + twoByTwoNegRoot b c d = d := by
    rw [twoByTwoPosRoot_def, twoByTwoNegRoot_def]
    ring
  have hprod : twoByTwoPosRoot b c d * twoByTwoNegRoot b c d = -(b * c) := by
    rw [twoByTwoPosRoot_def, twoByTwoNegRoot_def]
    have hsq : Real.sqrt (d ^ 2 + 4 * b * c) ^ 2 = d ^ 2 + 4 * b * c := Real.sq_sqrt h
    nlinarith
  have hpoly :
      (Polynomial.X - Polynomial.C (twoByTwoPosRoot b c d)) *
          (Polynomial.X - Polynomial.C (twoByTwoNegRoot b c d)) =
        Polynomial.X ^ 2 -
          Polynomial.C (twoByTwoPosRoot b c d + twoByTwoNegRoot b c d) * Polynomial.X +
          Polynomial.C (twoByTwoPosRoot b c d * twoByTwoNegRoot b c d) := by
    simp only [map_add, map_mul]
    ring
  rw [hpoly, hsum, hprod, map_neg, sub_eq_add_neg]

/-- When `0 < b * c`, the larger root `twoByTwoPosRoot b c d` is strictly positive. -/
theorem twoByTwoPosRoot_pos {b c d : ℝ} (hbc : 0 < b * c) :
    0 < twoByTwoPosRoot b c d := by
  rw [twoByTwoPosRoot_def]
  have hlt : |d| < Real.sqrt (d ^ 2 + 4 * b * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg d) (by linarith)
  linarith [neg_abs_le d]

/-- When `0 < b * c`, the smaller root `twoByTwoNegRoot b c d` is strictly negative. -/
theorem twoByTwoNegRoot_neg {b c d : ℝ} (hbc : 0 < b * c) :
    twoByTwoNegRoot b c d < 0 := by
  rw [twoByTwoNegRoot_def]
  have hlt : |d| < Real.sqrt (d ^ 2 + 4 * b * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg d) (by linarith)
  linarith [le_abs_self d]

/-- When `0 < b * c`, the characteristic-polynomial energy of `twoByTwoZeroDiag b c d` equals
`√(d ^ 2 + 4 * b * c)`. -/
theorem charpolyEnergy_twoByTwoZeroDiag {b c d : ℝ} (hbc : 0 < b * c) :
    (twoByTwoZeroDiag b c d).charpolyEnergy = Real.sqrt (d ^ 2 + 4 * b * c) := by
  have hdisc : 0 ≤ d ^ 2 + 4 * b * c := by nlinarith [sq_nonneg d]
  rw [charpolyEnergy_eq_add_of_charpoly_eq_mul
    (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    (charpoly_twoByTwoZeroDiag_eq_mul hdisc),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Multiset.map_singleton, Multiset.map_singleton,
    Multiset.sum_singleton, Multiset.sum_singleton,
    abs_of_pos (twoByTwoPosRoot_pos hbc), abs_of_neg (twoByTwoNegRoot_neg hbc),
    twoByTwoPosRoot_def, twoByTwoNegRoot_def]
  ring

/-- Any `2 × 2` real matrix `M` with strictly negative determinant has characteristic-polynomial
energy `√(M.trace ^ 2 - 4 * M.det)`. -/
theorem charpolyEnergy_two_by_two_of_det_lt_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det < 0) :
    M.charpolyEnergy = Real.sqrt (M.trace ^ 2 - 4 * M.det) := by
  have hcp : M.charpoly = (twoByTwoZeroDiag 1 (-M.det) M.trace).charpoly := by
    rw [charpoly_twoByTwoZeroDiag, charpoly, det_fin_two, det_fin_two, trace_fin_two]
    simp only [charmatrix_apply_eq,
      charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      one_mul, map_neg, map_sub, map_add, map_mul]
    ring
  rw [charpolyEnergy_eq_of_charpoly_eq hcp,
    charpolyEnergy_twoByTwoZeroDiag (by linarith : (0 : ℝ) < 1 * -M.det)]
  congr 1
  ring

/-- If a real matrix `M` has cubic characteristic polynomial
`(X - C r₁) * (X - C r₂) * (X - C r₃)` with `0 ≤ r₁`, `r₂ ≤ 0`, and `r₃ ≤ 0`, then
`M.charpolyEnergy = 2 * r₁ - (r₁ + r₂ + r₃)`. -/
theorem charpolyEnergy_eq_two_mul_sub_sum_of_charpoly_eq_cubic
    {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} {r₁ r₂ r₃ : ℝ}
    (h : M.charpoly =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃))
    (hr₁ : 0 ≤ r₁) (hr₂ : r₂ ≤ 0) (hr₃ : r₃ ≤ 0) :
    M.charpolyEnergy = 2 * r₁ - (r₁ + r₂ + r₃) := by
  have h12 : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂)
  rw [charpolyEnergy_eq_add_of_charpoly_eq_mul h12 (Polynomial.X_sub_C_ne_zero r₃) h,
    sum_abs_roots_mul (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Multiset.map_singleton, Multiset.map_singleton, Multiset.map_singleton,
    Multiset.sum_singleton, Multiset.sum_singleton, Multiset.sum_singleton,
    abs_of_nonneg hr₁, abs_of_nonpos hr₂, abs_of_nonpos hr₃]
  ring

/-- If a real matrix `M` has cubic characteristic polynomial
`(X - C r₁) * (X - C r₂) * (X - C r₃)` with `0 ≤ r₁`, `r₂ ≤ 0`, and `r₃ ≤ 0`, then
`M.charpolyEnergy = 2 * r₁ - M.trace`. -/
theorem charpolyEnergy_eq_two_mul_sub_trace_of_charpoly_eq_cubic
    {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} {r₁ r₂ r₃ : ℝ}
    (h : M.charpoly =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃))
    (hr₁ : 0 ≤ r₁) (hr₂ : r₂ ≤ 0) (hr₃ : r₃ ≤ 0) :
    M.charpolyEnergy = 2 * r₁ - M.trace := by
  have hsplits : M.charpoly.Splits := by
    rw [h]
    exact ((Polynomial.Splits.X_sub_C r₁).mul (Polynomial.Splits.X_sub_C r₂)).mul
      (Polynomial.Splits.X_sub_C r₃)
  have h12 : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂)
  have htrace : M.trace = r₁ + r₂ + r₃ := by
    rw [trace_eq_sum_roots_charpoly_of_splits hsplits, h,
      Polynomial.roots_mul (mul_ne_zero h12 (Polynomial.X_sub_C_ne_zero r₃)),
      Polynomial.roots_mul h12,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp [add_assoc]
  rw [charpolyEnergy_eq_two_mul_sub_sum_of_charpoly_eq_cubic h hr₁ hr₂ hr₃, htrace]

/-- Vieta root-sign criterion for three ordered real roots `r₁ ≥ r₂ ≥ r₃`: if
`r₁ * r₂ * r₃ > 0` and `r₁ * r₂ + r₁ * r₃ + r₂ * r₃ < 0`, then `r₁ > 0` and `r₂, r₃ < 0`. -/
theorem cubic_root_signs_of_vieta {r₁ r₂ r₃ : ℝ} (h₂₁ : r₂ ≤ r₁) (h₃₂ : r₃ ≤ r₂)
    (hprod : 0 < r₁ * r₂ * r₃) (hpair : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ < 0) :
    0 < r₁ ∧ r₂ < 0 ∧ r₃ < 0 := by
  have hr₃_neg : r₃ < 0 := by
    by_contra h
    push Not at h
    nlinarith
  have hr₂_neg : r₂ < 0 := by
    by_contra h
    push Not at h
    have h12 : 0 ≤ r₁ * r₂ := by nlinarith
    have hprod_nonpos : r₁ * r₂ * r₃ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h12 hr₃_neg.le
    linarith
  have hr₁_pos : 0 < r₁ := by
    have h23 : 0 < r₂ * r₃ := mul_pos_of_neg_of_neg hr₂_neg hr₃_neg
    nlinarith
  exact ⟨hr₁_pos, hr₂_neg, hr₃_neg⟩

/-- If `r₂ < 0`, `r₃ < 0`, and a nonnegative real number `x` satisfies
`((X - C r₁) * (X - C r₂) * (X - C r₃)).eval x < 0`, then `x < r₁`. -/
theorem lt_root_of_eval_cubic_neg {r₁ r₂ r₃ x : ℝ} (hr₂ : r₂ < 0) (hr₃ : r₃ < 0)
    (hx : 0 ≤ x)
    (heval : ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃)).eval x < 0) :
    x < r₁ := by
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at heval
  have h2 : 0 < x - r₂ := by linarith
  have h3 : 0 < x - r₃ := by linarith
  have h23 : 0 < (x - r₂) * (x - r₃) := mul_pos h2 h3
  have hmul : (x - r₁) * ((x - r₂) * (x - r₃)) < 0 := by linarith
  have h1 : x - r₁ < 0 := by nlinarith
  linarith

end SmallMatrixEnergy

/-! ### 4. Two-Eigenvalue Rank-One Zero-Diagonal Spectral Rigidity -/

section RankOneRigidity

private lemma exists_ne_ne_of_three_le {t : ℕ} (ht : 3 ≤ t) (i j : Fin t) :
    ∃ k : Fin t, k ≠ i ∧ k ≠ j := by
  have hcard : 0 < (((Finset.univ : Finset (Fin t)).erase i).erase j).card := by
    have h1 : ((Finset.univ : Finset (Fin t)).erase i).card = t - 1 := by simp
    have h2 : ((Finset.univ : Finset (Fin t)).erase i).card - 1 ≤
        (((Finset.univ : Finset (Fin t)).erase i).erase j).card :=
      Finset.pred_card_le_card_erase
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
  exact ⟨k, hk.2, hk.1⟩

/-- If a zero-diagonal real matrix `S` has the rank-one spectral form
`S i j = μ * δ_{ij} + (r - μ) * v i * v j`, then `(r - μ) * v i ^ 2 = -μ` for every `i`. -/
theorem mul_sq_eq_neg_of_rank_one_zero_diag {t : ℕ} {S : Matrix (Fin t) (Fin t) ℝ}
    {μ r : ℝ} {v : Fin t → ℝ}
    (hdiag : ∀ i, S i i = 0)
    (hS : ∀ i j, S i j = μ * (if i = j then 1 else 0) + (r - μ) * v i * v j) (i : Fin t) :
    (r - μ) * v i ^ 2 = -μ := by
  have hi := hS i i
  simp only [hdiag i, ↓reduceIte, mul_one] at hi
  linarith [show (r - μ) * v i * v i = (r - μ) * v i ^ 2 by ring]

/-- If a zero-diagonal real matrix `S : Matrix (Fin t) (Fin t) ℝ` satisfies
`S i j = μ * δ_{ij} + (r - μ) * v i * v j` with unit vector `∑ i, v i ^ 2 = 1`, then
`r + ((t : ℝ) - 1) * μ = 0`. -/
theorem add_sub_one_mul_eq_zero_of_rank_one_zero_diag {t : ℕ} {S : Matrix (Fin t) (Fin t) ℝ}
    {μ r : ℝ} {v : Fin t → ℝ}
    (hdiag : ∀ i, S i i = 0)
    (hS : ∀ i j, S i j = μ * (if i = j then 1 else 0) + (r - μ) * v i * v j)
    (hv : ∑ i : Fin t, v i ^ 2 = 1) :
    r + ((t : ℝ) - 1) * μ = 0 := by
  have hsum : ∑ i : Fin t, (r - μ) * v i ^ 2 = ∑ _i : Fin t, (-μ) :=
    Finset.sum_congr rfl fun i _ ↦ mul_sq_eq_neg_of_rank_one_zero_diag hdiag hS i
  rw [← Finset.mul_sum, hv, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  linarith

/-- For `2 ≤ t`, the repeated eigenvalue `μ` of a zero-diagonal rank-one spectral matrix satisfies
`μ = -r / ((t : ℝ) - 1)`. -/
theorem snd_eigenvalue_eq_neg_div_of_rank_one_zero_diag {t : ℕ} (ht : 2 ≤ t)
    {S : Matrix (Fin t) (Fin t) ℝ} {μ r : ℝ} {v : Fin t → ℝ}
    (hdiag : ∀ i, S i i = 0)
    (hS : ∀ i j, S i j = μ * (if i = j then 1 else 0) + (r - μ) * v i * v j)
    (hv : ∑ i : Fin t, v i ^ 2 = 1) :
    μ = -r / ((t : ℝ) - 1) := by
  have hrel := add_sub_one_mul_eq_zero_of_rank_one_zero_diag hdiag hS hv
  have ht1 : (t : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  rw [eq_div_iff ht1]
  linarith

/-- Under the zero-diagonal rank-one spectral hypotheses with `r ≠ μ`, every coordinate of the unit
eigenvector `v` satisfies `v i ^ 2 = 1 / (t : ℝ)`. -/
theorem sq_eq_one_div_of_rank_one_zero_diag {t : ℕ} {S : Matrix (Fin t) (Fin t) ℝ}
    {μ r : ℝ} {v : Fin t → ℝ}
    (hdiag : ∀ i, S i i = 0)
    (hS : ∀ i j, S i j = μ * (if i = j then 1 else 0) + (r - μ) * v i * v j)
    (hv : ∑ i : Fin t, v i ^ 2 = 1) (hrμ : r ≠ μ) (i : Fin t) :
    v i ^ 2 = 1 / (t : ℝ) := by
  have hrel := add_sub_one_mul_eq_zero_of_rank_one_zero_diag hdiag hS hv
  have hsq := mul_sq_eq_neg_of_rank_one_zero_diag hdiag hS i
  have hdiff : r - μ = -((t : ℝ) * μ) := by linarith
  have hne : -((t : ℝ) * μ) ≠ 0 := by
    rw [← hdiff]
    exact sub_ne_zero.mpr hrμ
  have ht_ne : (t : ℝ) ≠ 0 := fun ht0 ↦ hne (by simp [ht0])
  have hμ_ne : μ ≠ 0 := fun hμ0 ↦ hne (by simp [hμ0])
  rw [hdiff] at hsq
  have htv : (t : ℝ) * v i ^ 2 = 1 := by
    have : (-μ) * ((t : ℝ) * v i ^ 2) = (-μ) * 1 := by linarith
    exact mul_left_cancel₀ (neg_ne_zero.mpr hμ_ne) this
  rw [eq_div_iff ht_ne]
  linarith

/-- If `2 ≤ t` and the unit eigenvector `v` is entrywise nonnegative, then every off-diagonal
entry of a zero-diagonal rank-one spectral matrix equals `r / ((t : ℝ) - 1)`. -/
theorem offDiag_eq_div_of_rank_one_zero_diag_of_nonneg {t : ℕ} (ht : 2 ≤ t)
    {S : Matrix (Fin t) (Fin t) ℝ} {μ r : ℝ} {v : Fin t → ℝ}
    (hdiag : ∀ i, S i i = 0)
    (hS : ∀ i j, S i j = μ * (if i = j then 1 else 0) + (r - μ) * v i * v j)
    (hv : ∑ i : Fin t, v i ^ 2 = 1) (hv_nonneg : ∀ i, 0 ≤ v i)
    {i j : Fin t} (hij : i ≠ j) :
    S i j = r / ((t : ℝ) - 1) := by
  have hμ := snd_eigenvalue_eq_neg_div_of_rank_one_zero_diag ht hdiag hS hv
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have ht1_ne : (t : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  by_cases hrμ : r = μ
  · have hrel := add_sub_one_mul_eq_zero_of_rank_one_zero_diag hdiag hS hv
    have hr0 : r = 0 := by
      have : (t : ℝ) * r = 0 := by
        rw [← hrμ] at hrel
        linarith
      exact (mul_eq_zero.mp this).resolve_left ht_pos.ne'
    simp only [hS i j, hij, ↓reduceIte, hrμ, sub_self, mul_zero, zero_mul, add_zero]
    rw [← hrμ, hr0, zero_div]
  · have hvi : v i = Real.sqrt (1 / (t : ℝ)) := by
      rw [← Real.sqrt_sq (hv_nonneg i),
        sq_eq_one_div_of_rank_one_zero_diag hdiag hS hv hrμ i]
    have hvj : v j = Real.sqrt (1 / (t : ℝ)) := by
      rw [← Real.sqrt_sq (hv_nonneg j),
        sq_eq_one_div_of_rank_one_zero_diag hdiag hS hv hrμ j]
    simp only [hS i j, hij, ↓reduceIte, mul_zero, zero_add]
    rw [hvi, hvj, mul_assoc, Real.mul_self_sqrt (by positivity), hμ]
    field_simp [ht_pos.ne', ht1_ne]
    ring

/-- If `3 ≤ t` and every off-diagonal entry of a zero-diagonal rank-one spectral matrix `S` is
strictly positive, then every off-diagonal entry equals `r / ((t : ℝ) - 1)`. -/
theorem offDiag_eq_div_of_rank_one_zero_diag_of_pos {t : ℕ} (ht : 3 ≤ t)
    {S : Matrix (Fin t) (Fin t) ℝ} {μ r : ℝ} {v : Fin t → ℝ}
    (hdiag : ∀ i, S i i = 0)
    (hS : ∀ i j, S i j = μ * (if i = j then 1 else 0) + (r - μ) * v i * v j)
    (hv : ∑ i : Fin t, v i ^ 2 = 1) (hpos : ∀ i j, i ≠ j → 0 < S i j)
    {i j : Fin t} (hij : i ≠ j) :
    S i j = r / ((t : ℝ) - 1) := by
  have ht2 : 2 ≤ t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have ht1_ne : (t : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hSij : S i j = (r - μ) * (v i * v j) := by
    simp only [hS i j, hij, ↓reduceIte, mul_zero, zero_add, mul_assoc]
  have hrμ : r ≠ μ := by
    intro heq
    have h0 := hpos i j hij
    rw [hSij, heq, sub_self, zero_mul] at h0
    exact lt_irrefl 0 h0
  obtain ⟨k, hki, hkj⟩ := exists_ne_ne_of_three_le ht i j
  have hSjk : S j k = (r - μ) * (v j * v k) := by
    simp only [hS j k, hkj.symm, ↓reduceIte, mul_zero, zero_add, mul_assoc]
  have hSki : S k i = (r - μ) * (v k * v i) := by
    simp only [hS k i, hki, ↓reduceIte, mul_zero, zero_add, mul_assoc]
  have hcycle : 0 < S i j * S j k * S k i :=
    mul_pos (mul_pos (hpos i j hij) (hpos j k hkj.symm)) (hpos k i hki)
  have hvi_sq := sq_eq_one_div_of_rank_one_zero_diag hdiag hS hv hrμ i
  have hvj_sq := sq_eq_one_div_of_rank_one_zero_diag hdiag hS hv hrμ j
  have hvk_sq := sq_eq_one_div_of_rank_one_zero_diag hdiag hS hv hrμ k
  have hprod_sq_pos : 0 < (v i * v j * v k) ^ 2 := by
    have : (v i * v j * v k) ^ 2 = v i ^ 2 * v j ^ 2 * v k ^ 2 := by ring
    rw [this, hvi_sq, hvj_sq, hvk_sq]
    positivity
  have hcube_pos : 0 < (r - μ) ^ 3 := by
    have hfac : S i j * S j k * S k i = (r - μ) ^ 3 * (v i * v j * v k) ^ 2 := by
      rw [hSij, hSjk, hSki]
      ring
    rw [hfac] at hcycle
    exact pos_of_mul_pos_left hcycle hprod_sq_pos.le
  have hdiff_pos : 0 < r - μ := by
    by_contra h
    push Not at h
    have : (r - μ) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (r - μ)]
    linarith
  have hvij_pos : 0 < v i * v j := by
    have := hpos i j hij
    rw [hSij] at this
    exact pos_of_mul_pos_right this hdiff_pos.le
  have hvij_eq : v i * v j = 1 / (t : ℝ) := by
    have hsq : (v i * v j) ^ 2 = (1 / (t : ℝ)) ^ 2 := by
      calc (v i * v j) ^ 2 = v i ^ 2 * v j ^ 2 := by ring
        _ = (1 / (t : ℝ)) * (1 / (t : ℝ)) := by rw [hvi_sq, hvj_sq]
        _ = (1 / (t : ℝ)) ^ 2 := by ring
    nlinarith [hvij_pos, show (0 : ℝ) < 1 / (t : ℝ) by positivity]
  have hμ := snd_eigenvalue_eq_neg_div_of_rank_one_zero_diag ht2 hdiag hS hv
  rw [hSij, hvij_eq, hμ]
  field_simp [ht_pos.ne', ht1_ne]
  ring

/-- If `3 ≤ t` and a positive vector `p : Fin t → ℝ` has constant off-diagonal geometric mean
`√(p i * p j) = c` for all `i ≠ j`, then `p` is constant. -/
theorem eq_of_sqrt_mul_eq_const {t : ℕ} (ht : 3 ≤ t) {p : Fin t → ℝ} {c : ℝ}
    (hp : ∀ i, 0 < p i) (h : ∀ i j, i ≠ j → Real.sqrt (p i * p j) = c) (i j : Fin t) :
    p i = p j := by
  by_cases hij : i = j
  · exact congrArg p hij
  · obtain ⟨k, hki, hkj⟩ := exists_ne_ne_of_three_le ht i j
    have heq : Real.sqrt (p i * p k) = Real.sqrt (p j * p k) :=
      (h i k hki.symm).trans (h j k hkj.symm).symm
    have hmul : p i * p k = p j * p k := by
      have hsq := congrArg (· ^ 2) heq
      rwa [Real.sq_sqrt (mul_pos (hp i) (hp k)).le,
        Real.sq_sqrt (mul_pos (hp j) (hp k)).le] at hsq
    exact mul_right_cancel₀ (hp k).ne' hmul

/-- If a matrix `M` satisfies `M i j = p j * w i j = c` for all `i ≠ j` with symmetric nonzero
off-diagonal weights `w i j = w j i ≠ 0`, then `p` is constant. -/
theorem eq_of_mul_symm_weight_eq_const {ι R : Type*} [MulZeroClass R] [IsRightCancelMulZero R]
    {M : Matrix ι ι R} {p : ι → R} {w : ι → ι → R} {c : R}
    (hM : ∀ i j, i ≠ j → M i j = p j * w i j)
    (hw_symm : ∀ i j, i ≠ j → w i j = w j i)
    (hw_ne : ∀ i j, i ≠ j → w i j ≠ 0)
    (hconst : ∀ i j, i ≠ j → M i j = c) (i j : ι) :
    p i = p j := by
  by_cases hij : i = j
  · exact congrArg p hij
  · have h1 : p j * w i j = c := (hM i j hij).symm.trans (hconst i j hij)
    have h2 : p i * w j i = c := (hM j i (Ne.symm hij)).symm.trans (hconst j i (Ne.symm hij))
    rw [← hw_symm i j hij] at h2
    exact mul_right_cancel₀ (hw_ne i j hij) (h2.trans h1.symm)

end RankOneRigidity

end Matrix
