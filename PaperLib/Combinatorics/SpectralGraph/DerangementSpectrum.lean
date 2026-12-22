module

public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.Combinatorics.SpectralGraph.CayleySpectrum
public import PaperLib.RepresentationTheory.Symmetric.YoungIdempotent
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

import PaperLib.Combinatorics.Young.CorePartition
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Combinatorics.Young.Corner
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.StandardTableau.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Fun
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Path
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Skew
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Spectrum and Extremal Eigenvalues of the Derangement Graph

This module develops the spectral theory of the **derangement Cayley graph**
`SimpleGraph.rightCayley (derangements (Fin n))` under standard Lean axioms, proving the
**Renteln / Ku--Wong least-eigenvalue theorem** (Renteln 2007, Theorem 7.1; Ku--Wong 2007,
Theorem 1.2): for $n \ge 2$, the least adjacency eigenvalue of the derangement graph on
$\mathfrak{S}_n$ is $-D_n / (n - 1)$ (attained at $(n - 1, 1)$), while the greatest eigenvalue is
$D_n$ (attained at $(n)$).

The proof combines: (1) $\det(J_n - I_n) = (-1)^{n - 1}(n - 1)$ for the alternating sign sum
`Equiv.Perm.sum_derangements_sign`; (2) exact normalized Cayley character values on `(n)`,
`(n - 1, 1)`, and `(1^n)` plus `SimpleGraph.abs_le_of_isRegularOfDegree_of_mem_adjSpectrum`;
and (3) the Parseval sum $\sum_{\lambda \vdash n} (f^\lambda)^2 \eta_\lambda(0)^2 = n! D_n$
with the branching lower bound $f^\lambda \ge n - 1$ ($n \ge 5$, $\lambda \notin \{(n), (1^n)\}$)
and $n! \le 3 D_n$ ($n \ge 3$).

## Main declarations

- `Equiv.Perm.sum_derangements_sign`, `Equiv.Perm.sum_derangements_sign_of_pos`:
  exact evaluation of $\sum_{\sigma \in D_n} \mathrm{sgn}(\sigma)$.
- `SimpleGraph.abs_le_of_isRegularOfDegree_of_mem_adjSpectrum`:
  every adjacency eigenvalue of a $d$-regular finite graph satisfies $|\theta| \le d$.
- `SimpleGraph.re_normalCayleyCharVal_derangements_indiscrete`,
  `SimpleGraph.re_normalCayleyCharVal_derangements_singletonSecondRow`,
  `SimpleGraph.re_normalCayleyCharVal_derangements_ones`:
  exact derangement eigenvalues for `(n)`, `(n - 1, 1)`, and `(1^n)`.
- `SimpleGraph.renteln_derangement_eigenval_ge`,
  `SimpleGraph.neg_numDerangements_div_le_of_mem_adjSpectrum_rightCayley_derangements`,
  `SimpleGraph.isLeast_adjSpectrum_rightCayley_derangements`,
  `SimpleGraph.re_normalCayleyCharVal_derangements_le_numDerangements`,
  `SimpleGraph.isGreatest_adjSpectrum_rightCayley_derangements`:
  the Renteln / Ku--Wong least- and greatest-eigenvalue theorems.
- `SimpleGraph.renteln_derangement_two_and_three_witness`,
  `SimpleGraph.not_abs_normalCayleyCharVal_derangements_le_at_three_ones`:
  exact $n = 2, 3$ witnesses and one-sidedness of the lower bound at $n = 3$ on $(1^3)$.

## References

* Mahdi Ebrahimi, *A hook formula for eigenvalues of k-point fixing graph*, arXiv:2302.00929
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Nat Pointwise

/-! ### 1. Signed Derangement Sum via $\det(J_n - I_n)$ -/

namespace Equiv.Perm

private def derangementDetMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private theorem det_derangementDetMatrix_eq_sum_sign (n : ℕ) :
    (derangementDetMatrix n).det =
      ∑ σ ∈ (derangements (Fin n)).toFinset, (Equiv.Perm.sign σ : ℤ) := by
  classical
  rw [Matrix.det_apply']
  simp only [Int.cast_id]
  trans ∑ σ : Equiv.Perm (Fin n),
      if σ ∈ (derangements (Fin n)).toFinset then (Equiv.Perm.sign σ : ℤ) else 0
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : σ ∈ (derangements (Fin n)).toFinset
    · have hder : σ ∈ derangements (Fin n) := Set.mem_toFinset.mp hσ
      have hprod : ∏ i : Fin n, derangementDetMatrix n (σ i) i = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp [derangementDetMatrix, hder i]
      rw [ite_eq_left hσ, hprod, mul_one]
    · have hnot : ¬ ∀ i : Fin n, σ i ≠ i := fun h ↦ hσ (Set.mem_toFinset.mpr h)
      push Not at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      have hzero : ∏ i : Fin n, derangementDetMatrix n (σ i) i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [derangementDetMatrix, hi₀])
      rw [ite_eq_right hσ, hzero, mul_zero]
  · rw [← Finset.sum_filter]
    congr 1
    ext σ
    simp

private theorem det_derangementDetMatrix_succ (m : ℕ) :
    (derangementDetMatrix (m + 1)).det = (-1 : ℤ) ^ m * (m : ℤ) := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i ≠ 0 ∧ j = 0 then -1 else 0
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j ≠ 0 then 1 else 0
  have hL : L.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij
    have hne : i ≠ j := hij.ne
    have hj0 : j ≠ 0 := fun hj ↦ by rw [hj] at hij; exact Nat.not_lt_zero _ hij
    simp [L, hne, hj0]
  have hU : U.IsUpperTriangular := fun i j hij ↦ by
    change j < i at hij
    have hne : i ≠ j := hij.ne'
    have hi0 : i ≠ 0 := fun hi ↦ by rw [hi] at hij; exact Nat.not_lt_zero _ hij
    simp [U, hne, hi0]
  have hdetL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    exact Finset.prod_eq_one fun i _ ↦ by simp [U]
  let A := derangementDetMatrix (m + 1)
  have hLA_zero : ∀ j : Fin (m + 1), (L * A) 0 j = A 0 j := fun j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [L]
    · intro k _ hk; simp [L, hk.symm]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hLA_succ : ∀ i : Fin (m + 1), i ≠ 0 → ∀ j : Fin (m + 1),
      (L * A) i j = if j = 0 then 1 else if i = j then -1 else 0 := fun i hi j ↦ by
    rw [Matrix.mul_apply]
    have hsum : ∑ k : Fin (m + 1), L i k * A k j = L i 0 * A 0 j + L i i * A i j := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ L i k * A k j) (Finset.mem_univ 0),
        ← Finset.add_sum_erase _ (fun k ↦ L i k * A k j)
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase 0).erase i, L i k * A k j = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
          simp [L, hki, hk0]
      rw [hrest, add_zero, add_comm]
    rw [hsum]
    have hL0 : L i 0 = -1 := by simp [L, hi]
    have hLi : L i i = 1 := by simp [L]
    rw [hL0, hLi]
    by_cases hj0 : j = 0
    · subst hj0; simp [A, derangementDetMatrix, hi]
    · by_cases hij : i = j
      · subst hij; dsimp [A, derangementDetMatrix]
        simp [hi, Ne.symm hi]
      · dsimp [A, derangementDetMatrix]
        simp [hj0, Ne.symm hj0, hij]
  have hM_zero : ∀ j : Fin (m + 1), (U * (L * A)) 0 j = if j = 0 then (m : ℤ) else 0 := fun j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hU0 : U 0 0 = 1 := by simp [U]
    have hUk : ∀ k : Fin m, U 0 k.succ = 1 := fun k ↦ by
      simp [U, (Fin.succ_ne_zero k).symm, Fin.succ_ne_zero k]
    simp_rw [hU0, hUk, one_mul, hLA_zero]
    by_cases hj0 : j = 0
    · subst hj0
      have hA00 : A 0 0 = 0 := by simp [A, derangementDetMatrix]
      have hterm : ∀ k : Fin m, (L * A) k.succ 0 = 1 := fun k ↦ by
        rw [hLA_succ k.succ (Fin.succ_ne_zero k) 0]; simp
      simp_rw [hA00, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, zero_add, ite_true]
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
      have hA0j : A 0 j'.succ = 1 := by simp [A, derangementDetMatrix, (Fin.succ_ne_zero j').symm]
      have hsum_k : ∑ k : Fin m, (L * A) k.succ j'.succ = -1 := by
        rw [Finset.sum_eq_single j']
        · rw [hLA_succ j'.succ (Fin.succ_ne_zero j') j'.succ]
          simp [Fin.succ_ne_zero j']
        · intro k _ hkj
          rw [hLA_succ k.succ (Fin.succ_ne_zero k) j'.succ]
          have hne : k.succ ≠ j'.succ := fun h ↦ hkj (Fin.succ_injective _ h)
          simp [Fin.succ_ne_zero j', hne]
        · intro h; exact absurd (Finset.mem_univ j') h
      rw [ite_eq_right (Fin.succ_ne_zero j'), hA0j, hsum_k]; ring
  have hM_succ : ∀ i : Fin (m + 1), i ≠ 0 → ∀ j : Fin (m + 1),
      (U * (L * A)) i j = (L * A) i j := fun i hi j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · have hUi : U i i = 1 := by simp [U]
      rw [hUi, one_mul]
    · intro k _ hki
      simp [U, hki.symm, hi]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hM_lower : (U * (L * A)).IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij
    by_cases hi0 : i = 0
    · subst hi0
      rw [hM_zero j, ite_eq_right hij.ne']
    · rw [hM_succ i hi0 j, hLA_succ i hi0 j]
      have hj0 : j ≠ 0 := fun hj ↦ by rw [hj] at hij; exact Nat.not_lt_zero _ hij
      rw [ite_eq_right hj0, ite_eq_right hij.ne]
  have hdetM : (U * (L * A)).det = (-1 : ℤ) ^ m * (m : ℤ) := by
    rw [Matrix.det_of_isLowerTriangular (U * (L * A)) hM_lower, Fin.prod_univ_succ, hM_zero 0,
      ite_eq_left rfl]
    have hdiag : ∀ k : Fin m, (U * (L * A)) k.succ k.succ = -1 := fun k ↦ by
      rw [hM_succ k.succ (Fin.succ_ne_zero k) k.succ,
        hLA_succ k.succ (Fin.succ_ne_zero k) k.succ]
      simp [Fin.succ_ne_zero k]
    simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [← hdetM]
  change A.det = (U * (L * A)).det
  rw [Matrix.det_mul, Matrix.det_mul, hdetU, hdetL, one_mul, one_mul]

/-- Exact signed sum over derangements in $\mathfrak{S}_n$:
$$\sum_{\sigma \in D_n} \mathrm{sgn}(\sigma) =
  \begin{cases} 1 & n = 0, \\ (-1)^{n - 1} (n - 1) & n \ge 1. \end{cases}$$ -/
theorem sum_derangements_sign (n : ℕ) :
    ∑ σ ∈ (derangements (Fin n)).toFinset, (Equiv.Perm.sign σ : ℤ) =
      if n = 0 then 1 else (-1 : ℤ) ^ (n - 1) * ((n - 1 : ℕ) : ℤ) := by
  rw [← det_derangementDetMatrix_eq_sum_sign]
  cases n with
  | zero => simp [Matrix.det_isEmpty]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one, det_derangementDetMatrix_succ]

/-- For $n \ge 1$, the alternating signed sum of derangements in $\mathfrak{S}_n$ equals
$(-1)^{n - 1} (n - 1)$. -/
theorem sum_derangements_sign_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ∑ σ ∈ (derangements (Fin n)).toFinset, (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^ (n - 1) * ((n - 1 : ℕ) : ℤ) := by
  rw [sum_derangements_sign, ite_eq_right (by omega)]

end Equiv.Perm

/-! ### 2. Regular Graph Spectral Bounds and Derangement Cayley Eigenvalues -/

namespace SimpleGraph

/-- Every real adjacency eigenvalue $\theta$ of a $d$-regular finite simple graph satisfies
$|\theta| \le d$. -/
theorem abs_le_of_isRegularOfDegree_of_mem_adjSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {θ : ℝ} (hθ : θ ∈ G.adjSpectrum) : |θ| ≤ (d : ℝ) := by
  rw [G.adjSpectrum_def, Multiset.mem_map] at hθ
  obtain ⟨i, -, rfl⟩ := hθ
  have : Nonempty V := Fintype.card_pos_iff.mp i.pos
  exact (G.abs_adjEigenvalues_le i).trans_eq hreg.largestEigenvalue_eq

private lemma one_notMem_derangements_fin {n : ℕ} (hn : 1 ≤ n) :
    (1 : Equiv.Perm (Fin n)) ∉ derangements (Fin n) := by
  intro h
  exact h ⟨0, hn⟩ rfl

private lemma derangements_inv_eq_self (n : ℕ) :
    (derangements (Fin n))⁻¹ = derangements (Fin n) := by
  ext σ
  simp only [Set.mem_inv, Equiv.Perm.mem_derangements_iff_fixedPointCount_eq_zero,
    Equiv.Perm.fixedPointCount_inv]

private lemma derangements_conj_mem {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ derangements (Fin n)) (τ : Equiv.Perm (Fin n)) :
    τ * σ * τ⁻¹ ∈ derangements (Fin n) := by
  rw [Equiv.Perm.mem_derangements_iff_fixedPointCount_eq_zero] at hσ ⊢
  rw [Equiv.Perm.fixedPointCount_conj, hσ]

private lemma card_derangements_fin (n : ℕ) :
    (derangements (Fin n)).toFinset.card = numDerangements n := by
  rw [← Equiv.Perm.rencontres_zero, Equiv.Perm.card_rencontres_zero, Fintype.card_fin]

private lemma natCard_derangements_fin (n : ℕ) :
    Nat.card (derangements (Fin n)) = numDerangements n := by
  rw [← Set.coe_toFinset (derangements (Fin n)), Nat.card_coe_set_eq, Set.ncard_coe_finset,
    card_derangements_fin]

private lemma filter_mem_derangements_eq_toFinset (n : ℕ) :
    @Finset.filter (Equiv.Perm (Fin n)) (· ∈ derangements (Fin n))
      (fun _ ↦ Classical.propDecidable _) Finset.univ = (derangements (Fin n)).toFinset := by
  ext σ; simp

private lemma spechtChar_singletonSecondRow_of_mem_derangements {m : ℕ}
    {σ : Equiv.Perm (Fin (m + 2))} (hσ : σ ∈ derangements (Fin (m + 2))) :
    TauCeti.spechtChar (TauCeti.Nat.Partition.singletonSecondRow m) σ = -1 := by
  have h : ((TauCeti.spechtChar (TauCeti.Nat.Partition.singletonSecondRow m) σ : ℤ) : ℚ) =
      (-1 : ℚ) := by
    rw [TauCeti.spechtChar_cast, ← FDRep.character_ρ, ← Representation.char_iso
        (TauCeti.standardRepresentationEquivSpechtModuleSingletonSecondRow m),
      TauCeti.char_standardRepresentation, TauCeti.char_ofMulAction]
    have hemp : IsEmpty {x : Fin (m + 2) // σ • x = x} := ⟨fun ⟨x, hx⟩ ↦ hσ x hx⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_sub]
  exact_mod_cast h

/-- On the trivial partition `(n)`, the normalized derangement Cayley character value equals
$D_n$. -/
theorem re_normalCayleyCharVal_derangements_indiscrete (n : ℕ) :
    (normalCayleyCharVal (derangements (Fin n))
      (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)).ρ).re = (numDerangements n : ℝ) := by
  classical
  rw [normalCayleyCharVal_eq_sum_div_finrank]; dsimp only
  rw [filter_mem_derangements_eq_toFinset, TauCeti.finrank_spechtModuleℂ,
    TauCeti.finrank_spechtModule_indiscrete]
  have hsum : ∑ g ∈ (derangements (Fin n)).toFinset,
      Representation.character (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)).ρ g =
      ((numDerangements n : ℝ) : ℂ) := by
    have hterm : ∀ g ∈ (derangements (Fin n)).toFinset,
        Representation.character (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)).ρ g =
          (1 : ℂ) := fun g _ ↦ by
      rw [FDRep.character_ρ, TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_indiscrete,
        Int.cast_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_derangements_fin, nsmul_eq_mul, mul_one,
      Complex.ofReal_natCast]
  rw [hsum, Nat.cast_one, div_one, Complex.ofReal_re]

/-- On the standard partition `(m + 1, 1)` of `m + 2`, the normalized derangement Cayley character
value equals $-D_{m + 2} / (m + 1)$. -/
theorem re_normalCayleyCharVal_derangements_singletonSecondRow (m : ℕ) :
    (normalCayleyCharVal (derangements (Fin (m + 2)))
      (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.singletonSecondRow m)).ρ).re =
      -((numDerangements (m + 2) : ℝ) / ((m : ℝ) + 1)) := by
  classical
  rw [normalCayleyCharVal_eq_sum_div_finrank]; dsimp only
  rw [filter_mem_derangements_eq_toFinset, TauCeti.finrank_spechtModuleℂ,
    TauCeti.finrank_spechtModule_singletonSecondRow]
  have hsum : ∑ g ∈ (derangements (Fin (m + 2))).toFinset,
      Representation.character
        (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.singletonSecondRow m)).ρ g =
      -(numDerangements (m + 2) : ℂ) := by
    have hterm : ∀ g ∈ (derangements (Fin (m + 2))).toFinset,
        Representation.character
          (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.singletonSecondRow m)).ρ g = (-1 : ℂ) :=
      fun g hg ↦ by
        rw [FDRep.character_ρ, TauCeti.character_spechtModuleℂ_intCast,
          spechtChar_singletonSecondRow_of_mem_derangements (Set.mem_toFinset.mp hg)]
        norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_derangements_fin, nsmul_eq_mul,
      mul_neg_one]
  have hdiv : (-(numDerangements (m + 2) : ℂ)) / ((m + 1 : ℕ) : ℂ) =
      ((-((numDerangements (m + 2) : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsum, hdiv, Complex.ofReal_re]

/-- On the sign partition `(1^n)`, the normalized derangement Cayley character value equals $1$
for $n = 0$ and $(-1)^{n - 1} (n - 1)$ for $n \ge 1$. -/
theorem re_normalCayleyCharVal_derangements_ones (n : ℕ) :
    (normalCayleyCharVal (derangements (Fin n))
      (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.ones n)).ρ).re =
      if n = 0 then 1 else (-1 : ℝ) ^ (n - 1) * ((n - 1 : ℕ) : ℝ) := by
  classical
  rw [normalCayleyCharVal_eq_sum_div_finrank]; dsimp only
  rw [filter_mem_derangements_eq_toFinset, TauCeti.finrank_spechtModuleℂ,
    TauCeti.finrank_spechtModule_ones, Nat.cast_one, div_one]
  have hsum : ∑ g ∈ (derangements (Fin n)).toFinset,
      Representation.character (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.ones n)).ρ g =
      (((∑ g ∈ (derangements (Fin n)).toFinset, (Equiv.Perm.sign g : ℤ) : ℤ) : ℝ) : ℂ) := by
    rw [Int.cast_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [FDRep.character_ρ, TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_ones,
      Complex.ofReal_intCast]
  rw [hsum, Complex.ofReal_re, Equiv.Perm.sum_derangements_sign]
  split_ifs <;> simp

/-- Every normalized derangement Cayley character value is bounded above by $D_n$. -/
theorem re_normalCayleyCharVal_derangements_le_numDerangements {n : ℕ} (lam : n.Partition) :
    (normalCayleyCharVal (derangements (Fin n)) (TauCeti.spechtModuleℂ lam).ρ).re ≤
      (numDerangements n : ℝ) := by
  classical
  rcases lt_or_ge n 2 with hn | hn
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · have hlam : lam = Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
      rw [hlam, re_normalCayleyCharVal_derangements_indiscrete]
    · have hlam : lam = Nat.Partition.indiscrete 1 := Subsingleton.elim _ _
      rw [hlam, re_normalCayleyCharVal_derangements_indiscrete]
  · let S := derangements (Fin n)
    let _ : DecidableRel (rightCayley S).Adj := Classical.decRel _
    have hreg : (rightCayley S).IsRegularOfDegree (numDerangements n) := by
      rw [← natCard_derangements_fin n]
      exact isRegularOfDegree_rightCayley S (one_notMem_derangements_fin (by omega))
        (derangements_inv_eq_self n)
    have hirr : Representation.IsIrreducible (TauCeti.spechtModuleℂ lam).ρ :=
      FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ lam)
    have hmem : (normalCayleyCharVal S (TauCeti.spechtModuleℂ lam).ρ).re ∈
        (rightCayley S).adjSpectrum :=
      normalCayleyCharVal_re_mem_adjSpectrum_of_isIrreducible
        (one_notMem_derangements_fin (by omega)) (derangements_inv_eq_self n)
        (fun _ hs τ ↦ derangements_conj_mem hs τ) (TauCeti.spechtModuleℂ lam).ρ
    exact (abs_le.mp (abs_le_of_isRegularOfDegree_of_mem_adjSpectrum hreg hmem)).2

/-! ### 3. Trace Parseval Identity, Branching Dimension Bounds & Renteln's Theorem -/

private lemma sum_sq_derangements_eigenvals {n : ℕ} (hn : 2 ≤ n) :
    ∑ lam : n.Partition,
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2 : ℝ) *
          ((normalCayleyCharVal (derangements (Fin n)) (TauCeti.spechtModuleℂ lam).ρ).re) ^ 2 =
      (n ! * numDerangements n : ℝ) := by
  classical
  let S := derangements (Fin n)
  let G := rightCayley S
  let _ : DecidableRel G.Adj := Classical.decRel _
  have h1 : (1 : Equiv.Perm (Fin n)) ∉ S := one_notMem_derangements_fin (by omega)
  have hSymm : S⁻¹ = S := derangements_inv_eq_self n
  have hConj : ∀ s ∈ S, ∀ t : Equiv.Perm (Fin n), t * s * t⁻¹ ∈ S :=
    fun _ hs t ↦ derangements_conj_mem hs t
  have hreg : G.IsRegularOfDegree (numDerangements n) := by
    rw [← natCard_derangements_fin n]
    exact isRegularOfDegree_rightCayley S h1 hSymm
  have hspec_sq : (G.adjSpectrum.map (· ^ 2)).sum = (n ! * numDerangements n : ℝ) := by
    rw [G.sum_map_sq_adjSpectrum]
    have h2e : 2 * G.edgeFinset.card = n ! * numDerangements n := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      simp_rw [hreg _, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        smul_eq_mul]
    exact_mod_cast h2e
  have hind : Pairwise fun lam μ : n.Partition ↦
      IsEmpty (Representation.Equiv (TauCeti.spechtModuleℂ lam).ρ (TauCeti.spechtModuleℂ μ).ρ) :=
    fun _ _ hne ↦ ⟨fun e ↦ hne (TauCeti.spechtModuleℂ_character_injective
      (Representation.char_iso e))⟩
  have hcard : Nat.card n.Partition = Nat.card (ConjClasses (Equiv.Perm (Fin n))) :=
    Nat.card_congr (TauCeti.partitionEquivConjClasses n)
  have hirr : ∀ lam : n.Partition, Representation.IsIrreducible (TauCeti.spechtModuleℂ lam).ρ :=
    fun lam ↦ FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ lam)
  have hspec := adjSpectrum_rightCayley h1 hSymm hConj
    (fun lam : n.Partition ↦ (TauCeti.spechtModuleℂ lam).ρ) hind hcard
  have hsum_mult : (G.adjSpectrum.map (· ^ 2)).sum =
      ∑ lam : n.Partition,
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2 : ℝ) *
          ((normalCayleyCharVal S (TauCeti.spechtModuleℂ lam).ρ).re) ^ 2 := by
    rw [hspec]
    change (Multiset.map (· ^ 2)
      (∑ lam : n.Partition, (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2) •
        {(normalCayleyCharVal S (TauCeti.spechtModuleℂ lam).ρ).re})).sum = _
    rw [Finset.sum_eq_multiset_sum]
    have hmap_sum : ∀ s : Finset n.Partition,
        (Multiset.map (· ^ 2) (∑ lam ∈ s,
          (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2) •
            {(normalCayleyCharVal S (TauCeti.spechtModuleℂ lam).ρ).re})).sum =
          ∑ lam ∈ s, (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2 : ℝ) *
            ((normalCayleyCharVal S (TauCeti.spechtModuleℂ lam).ρ).re) ^ 2 := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih,
          Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton,
          nsmul_eq_mul, Nat.cast_pow]
    rw [← Finset.sum_eq_multiset_sum]
    exact hmap_sum Finset.univ
  rw [← hsum_mult, hspec_sq]

private lemma numDerangements_two : numDerangements 2 = 1 := by
  have h := numDerangements_add_two 0
  rw [show (0 + 2 : ℕ) = 2 from rfl, show (0 + 1 : ℕ) = 1 from rfl,
    numDerangements_zero, numDerangements_one] at h
  omega

private lemma numDerangements_three : numDerangements 3 = 2 := by
  have h := numDerangements_add_two 1
  rw [show (1 + 2 : ℕ) = 3 from rfl, show (1 + 1 : ℕ) = 2 from rfl,
    numDerangements_one, numDerangements_two] at h
  omega

private lemma numDerangements_four : numDerangements 4 = 9 := by
  have h := numDerangements_add_two 2
  rw [show (2 + 2 : ℕ) = 4 from rfl, show (2 + 1 : ℕ) = 3 from rfl,
    numDerangements_two, numDerangements_three] at h
  omega

private lemma factorial_add_three_le_three_mul_numDerangements {n : ℕ} (hn : 4 ≤ n) :
    n ! + 3 ≤ 3 * numDerangements n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [numDerangements_four]; norm_num
  | succ k hk ih =>
    have hsucc := numDerangements_succ k
    have hpos : (numDerangements (k + 1) : ℤ) ≥ 0 := Int.natCast_nonneg _
    have hpow : (-1 : ℤ) ^ k ≤ 1 := by
      rcases Nat.even_or_odd k with he | ho
      · rw [he.neg_one_pow]
      · rw [ho.neg_one_pow]; norm_num
    have ihz : (k ! : ℤ) + 3 ≤ 3 * (numDerangements k : ℤ) := by exact_mod_cast ih
    have hk4 : (4 : ℤ) ≤ k := by exact_mod_cast hk
    have hineq : ((k + 1)! : ℤ) + 3 ≤ 3 * (numDerangements (k + 1) : ℤ) := by
      rw [hsucc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      nlinarith
    exact_mod_cast hineq

private lemma factorial_le_three_mul_numDerangements {n : ℕ} (hn : 3 ≤ n) :
    n ! ≤ 3 * numDerangements n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [numDerangements_three]; norm_num
  · have := factorial_add_three_le_three_mul_numDerangements (by omega : 4 ≤ n)
    omega

private lemma sq_sub_one_le_numDerangements {n : ℕ} (hn : 4 ≤ n) :
    (n - 1) ^ 2 ≤ numDerangements n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [numDerangements_four]; norm_num
  · have h5 : 5 ≤ n := hgt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h5
    have hfac : 3 * (k + 5 - 1) ^ 2 ≤ (k + 5)! := by
      have hge6 : 6 ≤ (k + 5 - 2)! := by
        calc 6 = 3 ! := by norm_num
          _ ≤ (k + 5 - 2)! := Nat.factorial_le (by omega)
      have hstep1 : 3 * (k + 5 - 1) ≤ (k + 5) * (k + 5 - 2)! := by
        calc 3 * (k + 5 - 1) ≤ 6 * (k + 5) := by omega
          _ = (k + 5) * 6 := by ring
          _ ≤ (k + 5) * (k + 5 - 2)! := Nat.mul_le_mul_left _ hge6
      have hstep2 : (k + 5)! = (k + 5) * (k + 4) * (k + 3)! := by
        rw [show k + 5 = (k + 4) + 1 by omega, Nat.factorial_succ,
          show k + 4 = (k + 3) + 1 by omega, Nat.factorial_succ]
        ring
      rw [show k + 5 - 2 = k + 3 by omega] at hstep1
      rw [show k + 5 - 1 = k + 4 by omega] at hstep1 ⊢
      rw [hstep2, sq]
      calc 3 * ((k + 4) * (k + 4)) = (3 * (k + 4)) * (k + 4) := by ring
        _ ≤ ((k + 5) * (k + 3)!) * (k + 4) := Nat.mul_le_mul_right _ hstep1
        _ = (k + 5) * (k + 4) * (k + 3)! := by ring
    have h3D := factorial_le_three_mul_numDerangements (by omega : 3 ≤ k + 5)
    omega

private lemma mem_zero_zero_of_card_pos {μ : YoungDiagram} (hμ : 0 < μ.card) : (0, 0) ∈ μ := by
  by_contra h
  have hemp : μ.cells = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
    h (μ.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) ((YoungDiagram.mem_cells _).mp hc))
  have hzero : μ.card = 0 := by change μ.cells.card = 0; rw [hemp, Finset.card_empty]
  omega

private lemma one_le_standardCount (d : YoungDiagram) : 1 ≤ TauCeti.standardCount d := by
  rw [← TauCeti.ofPartition_shapePartition d, ← TauCeti.finrank_spechtModule]
  exact TauCeti.finrank_spechtModule_pos (R := ℚ) _

private lemma exists_two_corners_or_rectangle {μ : YoungDiagram} (hμ : 0 < μ.card) :
    (∃ c₁ c₂, c₁ ≠ c₂ ∧ μ.IsCorner c₁ ∧ μ.IsCorner c₂) ∨
      (∀ i j, (i, j) ∈ μ ↔ i < μ.colLen 0 ∧ j < μ.rowLen 0) := by
  have h00 : (0, 0) ∈ μ := mem_zero_zero_of_card_pos hμ
  set H := μ.colLen 0
  set W := μ.rowLen 0
  have hH : 0 < H := YoungDiagram.mem_iff_lt_colLen.mp h00
  have hW : 0 < W := YoungDiagram.mem_iff_lt_rowLen.mp h00
  have hw1 : 1 ≤ μ.rowLen (H - 1) :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  have hh2 : 1 ≤ μ.colLen (W - 1) :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  let c₁ : ℕ × ℕ := (H - 1, μ.rowLen (H - 1) - 1)
  let c₂ : ℕ × ℕ := (μ.colLen (W - 1) - 1, W - 1)
  have hc₁ : μ.IsCorner c₁ := (YoungDiagram.isCorner_def μ c₁).mpr
    ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega),
     fun hr ↦ by have := YoungDiagram.mem_iff_lt_rowLen.mp hr; dsimp [c₁] at this; omega,
     fun hb ↦ by
       have hcol := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) hb)
       change c₁.1 + 1 < H at hcol
       dsimp [c₁] at hcol
       omega⟩
  have hc₂ : μ.IsCorner c₂ := (YoungDiagram.isCorner_def μ c₂).mpr
    ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega),
     fun hr ↦ by
       have hrow := YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl hr)
       change c₂.2 + 1 < W at hrow
       dsimp [c₂] at hrow
       omega,
     fun hb ↦ by have := YoungDiagram.mem_iff_lt_colLen.mp hb; dsimp [c₂] at this; omega⟩
  by_cases hne : c₁ ≠ c₂
  · exact Or.inl ⟨c₁, c₂, hne, hc₁, hc₂⟩
  · right
    rw [not_ne_iff] at hne
    have h1 := congrArg Prod.fst hne
    have h2 := congrArg Prod.snd hne
    dsimp [c₁, c₂] at h1 h2
    have hcorner : (H - 1, W - 1) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    intro i j
    refine ⟨fun hmem ↦ ⟨?_, ?_⟩, fun ⟨hi, hj⟩ ↦ μ.up_left_mem (by omega) (by omega) hcorner⟩
    · exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hmem)
        (μ.colLen_anti 0 j (Nat.zero_le j))
    · exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hmem)
        (μ.rowLen_anti 0 i (Nat.zero_le i))

private lemma eq_horizontal_or_vertical_of_le_one {μ : YoungDiagram} (h : μ.card ≤ 1) :
    μ = YoungDiagram.horizontal μ.card ∨ μ = YoungDiagram.vertical μ.card := by
  left
  refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
  rw [YoungDiagram.mem_horizontal]
  refine ⟨fun hij ↦ ?_, fun ⟨hi0, hj⟩ ↦ ?_⟩
  · have hsub : ({(0, 0), (i, j)} : Finset (ℕ × ℕ)) ⊆ μ.cells := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (YoungDiagram.mem_cells _).mpr (μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij)
      · exact (YoungDiagram.mem_cells _).mpr hij
    have hcard := Finset.card_le_card hsub
    change ({(0, 0), (i, j)} : Finset (ℕ × ℕ)).card ≤ μ.card at hcard
    by_cases heq : (0, 0) = (i, j)
    · rw [Prod.ext_iff] at heq
      have hpos : 0 < μ.card := Finset.card_pos.mpr ⟨(i, j), (YoungDiagram.mem_cells _).mpr hij⟩
      omega
    · rw [Finset.card_pair heq] at hcard; omega
  · have h00 : (0, 0) ∈ μ := mem_zero_zero_of_card_pos (by omega)
    have hi : i = 0 := hi0
    have hj0 : j = 0 := by omega
    rw [hi, hj0]; exact h00

private lemma sum_pair_erase_le (μ : YoungDiagram) {c₁ c₂ : ℕ × ℕ} (hne : c₁ ≠ c₂)
    (hc₁ : μ.IsCorner c₁) (hc₂ : μ.IsCorner c₂) :
    TauCeti.standardCount (μ.erase c₁) + TauCeti.standardCount (μ.erase c₂) ≤
      ∑ c ∈ μ.corners, TauCeti.standardCount (μ.erase c) := by
  have hpair : ({c₁, c₂} : Finset (ℕ × ℕ)) ⊆ μ.corners := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact YoungDiagram.mem_corners.mpr ‹_›
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun c ↦ TauCeti.standardCount (μ.erase c)) hpair (fun _ _ _ ↦ Nat.zero_le _)
  rwa [Finset.sum_pair hne] at hle

private lemma standardCount_ge_two_of_ne_horizontal_vertical :
    ∀ k : ℕ, ∀ μ : YoungDiagram, μ.card = k → 3 ≤ k →
      μ ≠ YoungDiagram.horizontal k → μ ≠ YoungDiagram.vertical k → 2 ≤ TauCeti.standardCount μ
  | 0, _, hcard, hk, _, _ => by omega
  | 1, _, hcard, hk, _, _ => by omega
  | 2, _, hcard, hk, _, _ => by omega
  | k + 1, μ, hcard, hk, hh, hv => by
    have hpos : 0 < μ.card := by omega
    rw [TauCeti.standardCount_eq_sum_corners hpos]
    rcases exists_two_corners_or_rectangle hpos with ⟨c₁, c₂, hne, hc₁, hc₂⟩ | hrect
    · have hsum_ge := sum_pair_erase_le μ hne hc₁ hc₂
      have h1 := one_le_standardCount (μ.erase c₁)
      have h2 := one_le_standardCount (μ.erase c₂)
      omega
    · set H := μ.colLen 0
      set W := μ.rowLen 0
      have h00 : (0, 0) ∈ μ := mem_zero_zero_of_card_pos hpos
      have hHpos : 0 < H := YoungDiagram.mem_iff_lt_colLen.mp h00
      have hWpos : 0 < W := YoungDiagram.mem_iff_lt_rowLen.mp h00
      have hcells : μ.cells = Finset.range H ×ˢ Finset.range W := by
        ext ⟨i, j⟩
        rw [YoungDiagram.mem_cells, hrect, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have hHW : H * W = k + 1 := by
        have := congrArg Finset.card hcells
        change μ.card = (Finset.range H ×ˢ Finset.range W).card at this
        rw [Finset.card_product, Finset.card_range, Finset.card_range] at this
        omega
      have hH2 : 2 ≤ H := by
        by_contra hH1
        have hHeq : H = 1 := by omega
        apply hh
        refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
        rw [hrect, YoungDiagram.mem_horizontal]
        have : W = k + 1 := by nlinarith
        omega
      have hW2 : 2 ≤ W := by
        by_contra hW1
        have hWeq : W = 1 := by omega
        apply hv
        refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
        rw [hrect, YoungDiagram.mem_vertical]
        have : H = k + 1 := by nlinarith
        omega
      let c0 : ℕ × ℕ := (H - 1, W - 1)
      have hc0 : μ.IsCorner c0 := (YoungDiagram.isCorner_def μ c0).mpr
        ⟨(hrect _ _).mpr ⟨by omega, by omega⟩,
         fun hr ↦ by have := (hrect _ _).mp hr; dsimp [c0] at this; omega,
         fun hb ↦ by have := (hrect _ _).mp hb; dsimp [c0] at this; omega⟩
      have hle_c0 : TauCeti.standardCount (μ.erase c0) ≤
          ∑ c ∈ μ.corners, TauCeti.standardCount (μ.erase c) :=
        Finset.single_le_sum (f := fun c ↦ TauCeti.standardCount (μ.erase c))
          (fun _ _ ↦ Nat.zero_le _) (YoungDiagram.mem_corners.mpr hc0)
      let ν := μ.erase c0
      have hν_card : ν.card = k := by
        have := hc0.card_erase
        change (μ.erase c0).card = k
        omega
      have hc0_ne_01 : c0 ≠ (0, 1) := by simp [c0, Prod.ext_iff]; omega
      have hc0_ne_10 : c0 ≠ (1, 0) := by simp [c0, Prod.ext_iff]; omega
      have h01_ν : (0, 1) ∈ ν := hc0.mem_erase_iff.mpr
        ⟨(hrect 0 1).mpr ⟨by omega, by omega⟩, hc0_ne_01.symm⟩
      have h10_ν : (1, 0) ∈ ν := hc0.mem_erase_iff.mpr
        ⟨(hrect 1 0).mpr ⟨by omega, by omega⟩, hc0_ne_10.symm⟩
      have hν_nh : ν ≠ YoungDiagram.horizontal k := fun h ↦ by
        rw [h, YoungDiagram.mem_horizontal] at h10_ν; omega
      have hν_nv : ν ≠ YoungDiagram.vertical k := fun h ↦ by
        rw [h, YoungDiagram.mem_vertical] at h01_ν; omega
      have hν_ge : 2 ≤ TauCeti.standardCount ν := by
        rcases eq_or_lt_of_le hk with hk3 | hk3
        · have : H * W = 3 := by omega
          nlinarith
        · exact standardCount_ge_two_of_ne_horizontal_vertical k ν hν_card (by omega) hν_nh hν_nv
      exact hν_ge.trans hle_c0

private lemma eq_horizontal_or_singletonSecondRow_of_erase_eq_horizontal {n : ℕ} (hn : 2 ≤ n)
    {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c)
    (heq : μ.erase c = YoungDiagram.horizontal n) :
    μ = YoungDiagram.horizontal (n + 1) ∨
      μ = YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow (n - 1)) := by
  have hcells : μ.cells = insert c (YoungDiagram.horizontal n).cells := by
    have := hc.cells_erase
    rw [heq] at this
    exact (Finset.insert_erase ((YoungDiagram.mem_cells _).mpr hc.mem)).symm.trans
      (congrArg (insert c) this.symm)
  have hmem : ∀ x : ℕ × ℕ, x ∈ μ ↔ x = c ∨ (x.1 = 0 ∧ x.2 < n) := fun x ↦ by
    rw [← YoungDiagram.mem_cells, hcells, Finset.mem_insert, YoungDiagram.mem_cells,
      YoungDiagram.mem_horizontal]
  have hc_not : c ∉ YoungDiagram.horizontal n := fun h ↦
    YoungDiagram.notMem_erase (heq ▸ h)
  rcases Nat.eq_zero_or_pos c.1 with hc1 | hc1
  · have hcn : n ≤ c.2 := by
      by_contra hlt
      exact hc_not (YoungDiagram.mem_horizontal.mpr ⟨hc1, lt_of_not_ge hlt⟩)
    have hc_eq : c = (0, n) := by
      by_contra hne
      have hlt : n < c.2 := by
        rcases eq_or_lt_of_le hcn with he | hlt
        · exact absurd (Prod.ext hc1 he.symm) hne
        · exact hlt
      have h0n : (0, n) ∈ μ := μ.up_left_mem (Nat.zero_le _) hlt.le hc.mem
      rcases (hmem (0, n)).mp h0n with h0c | ⟨_, hnn⟩
      · exact hne h0c.symm
      · omega
    left
    refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
    rw [hmem, hc_eq, YoungDiagram.mem_horizontal, Prod.ext_iff]
    omega
  · have hc1_eq : c.1 = 1 := by
      have hup : (c.1 - 1, c.2) ∈ μ := μ.up_left_mem (Nat.sub_le _ _) le_rfl hc.mem
      rcases (hmem _).mp hup with he | ⟨h0, _⟩
      · have := congrArg Prod.fst he; dsimp at this; omega
      · omega
    have hc2_eq : c.2 = 0 := by
      by_contra h2
      have hup : (1, c.2 - 1) ∈ μ := μ.up_left_mem hc1_eq.symm.le (Nat.sub_le _ _) hc.mem
      rcases (hmem _).mp hup with he | ⟨h0, _⟩
      · have := congrArg Prod.snd he; dsimp at this; omega
      · omega
    have hc_eq : c = (1, 0) := Prod.ext hc1_eq hc2_eq
    right
    have hrow0 : (YoungDiagram.ofPartition
        (TauCeti.Nat.Partition.singletonSecondRow (n - 1))).rowLen 0 = n := by
      rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
      change n - 1 + 1 = n; omega
    have hrow1 : (YoungDiagram.ofPartition
        (TauCeti.Nat.Partition.singletonSecondRow (n - 1))).rowLen 1 = 1 :=
      YoungDiagram.rowLen_ofPartition_singletonSecondRow_one (n - 1)
    have hrow2 : ∀ i, 2 ≤ i → (YoungDiagram.ofPartition
        (TauCeti.Nat.Partition.singletonSecondRow (n - 1))).rowLen i = 0 := fun i hi ↦
      Nat.eq_zero_of_le_zero ((YoungDiagram.rowLen_anti _ 2 i hi).trans_eq
        (YoungDiagram.rowLen_ofPartition_singletonSecondRow_two (n - 1)))
    refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
    rw [hmem, hc_eq, Prod.ext_iff, YoungDiagram.mem_iff_lt_rowLen]
    dsimp only
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
    · rw [hrow0]; omega
    · rw [hrow1]; omega
    · rw [hrow2 i hi2]; omega

private lemma singletonSecondRow_standardCount {n : ℕ} (hn : 2 ≤ n)
    {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c)
    (he : μ.erase c = YoungDiagram.horizontal n ∨ μ.erase c = YoungDiagram.vertical n)
    (hh : μ ≠ YoungDiagram.horizontal (n + 1)) (hv : μ ≠ YoungDiagram.vertical (n + 1)) :
    TauCeti.standardCount μ = n := by
  rcases he with heh | hev
  · rcases eq_horizontal_or_singletonSecondRow_of_erase_eq_horizontal hn hc heh with rfl | rfl
    · exact absurd rfl hh
    · rw [← TauCeti.finrank_spechtModule, TauCeti.finrank_spechtModule_singletonSecondRow]
      omega
  · have hvt : μ.transpose.erase c.swap = YoungDiagram.horizontal n := by
      rw [YoungDiagram.erase_transpose, Prod.swap_swap, hev, YoungDiagram.transpose_vertical]
    have hct : μ.transpose.IsCorner c.swap := YoungDiagram.isCorner_transpose.mpr hc
    rcases eq_horizontal_or_singletonSecondRow_of_erase_eq_horizontal hn hct hvt with ht | ht
    · have hmv : μ = YoungDiagram.vertical (n + 1) := by
        rw [← YoungDiagram.transpose_transpose μ, ht, YoungDiagram.transpose_horizontal]
      exact absurd hmv hv
    · rw [← TauCeti.standardCount_transpose μ, ht, ← TauCeti.finrank_spechtModule,
        TauCeti.finrank_spechtModule_singletonSecondRow]
      omega

private lemma standardCount_ge_card_sub_one :
    ∀ n : ℕ, 5 ≤ n → ∀ μ : YoungDiagram, μ.card = n →
      μ ≠ YoungDiagram.horizontal n → μ ≠ YoungDiagram.vertical n →
      n - 1 ≤ TauCeti.standardCount μ
  | 0, hn, _, _, _, _ => by omega
  | 1, hn, _, _, _, _ => by omega
  | 2, hn, _, _, _, _ => by omega
  | 3, hn, _, _, _, _ => by omega
  | 4, hn, _, _, _, _ => by omega
  | 5, _, μ, hcard, hh, hv => by
    have hpos : 0 < μ.card := by omega
    rw [TauCeti.standardCount_eq_sum_corners hpos]
    rcases exists_two_corners_or_rectangle hpos with ⟨c₁, c₂, hne, hc₁, hc₂⟩ | hrect
    · have hsum_ge := sum_pair_erase_le μ hne hc₁ hc₂
      by_cases he1 : μ.erase c₁ = YoungDiagram.horizontal 4 ∨ μ.erase c₁ = YoungDiagram.vertical 4
      · rw [← TauCeti.standardCount_eq_sum_corners hpos,
          singletonSecondRow_standardCount (by decide) hc₁ he1 hh hv]
      · push Not at he1
        by_cases he2 :
            μ.erase c₂ = YoungDiagram.horizontal 4 ∨ μ.erase c₂ = YoungDiagram.vertical 4
        · rw [← TauCeti.standardCount_eq_sum_corners hpos,
            singletonSecondRow_standardCount (by decide) hc₂ he2 hh hv]
        · push Not at he2
          have g1 := standardCount_ge_two_of_ne_horizontal_vertical 4 _
            (by have := hc₁.card_erase; omega) (by decide) he1.1 he1.2
          have g2 := standardCount_ge_two_of_ne_horizontal_vertical 4 _
            (by have := hc₂.card_erase; omega) (by decide) he2.1 he2.2
          omega
    · set H := μ.colLen 0
      set W := μ.rowLen 0
      have h00 : (0, 0) ∈ μ := mem_zero_zero_of_card_pos hpos
      have hHpos : 0 < H := YoungDiagram.mem_iff_lt_colLen.mp h00
      have hWpos : 0 < W := YoungDiagram.mem_iff_lt_rowLen.mp h00
      have hcells : μ.cells = Finset.range H ×ˢ Finset.range W := by
        ext ⟨i, j⟩
        rw [YoungDiagram.mem_cells, hrect, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have hHW : H * W = 5 := by
        have := congrArg Finset.card hcells
        change μ.card = (Finset.range H ×ˢ Finset.range W).card at this
        rw [Finset.card_product, Finset.card_range, Finset.card_range] at this
        omega
      have h5 : (H = 1 ∧ W = 5) ∨ (H = 5 ∧ W = 1) := by
        have hleH : H ≤ 5 := by nlinarith
        have hleW : W ≤ 5 := by nlinarith
        rcases (by omega : H = 1 ∨ H = 2 ∨ H = 3 ∨ H = 4 ∨ H = 5) with hH | hH | hH | hH | hH
        · left; refine ⟨hH, by rw [hH, one_mul] at hHW; exact hHW⟩
        · rw [hH] at hHW; omega
        · rw [hH] at hHW; omega
        · rw [hH] at hHW; omega
        · right; refine ⟨hH, by rw [hH] at hHW; omega⟩
      rcases h5 with ⟨hH, hW⟩ | ⟨hH, hW⟩
      · exfalso; apply hh
        refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
        rw [hrect, YoungDiagram.mem_horizontal, hH, hW]; dsimp only; omega
      · exfalso; apply hv
        refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
        rw [hrect, YoungDiagram.mem_vertical, hH, hW]; dsimp only; omega
  | k + 6, _, μ, hcard, hh, hv => by
    let n := k + 5
    change μ.card = n + 1 at hcard
    change μ ≠ YoungDiagram.horizontal (n + 1) at hh
    change μ ≠ YoungDiagram.vertical (n + 1) at hv
    change n + 1 - 1 ≤ TauCeti.standardCount μ
    have hn5 : 5 ≤ n := by omega
    have hpos : 0 < μ.card := by omega
    rw [TauCeti.standardCount_eq_sum_corners hpos]
    rcases exists_two_corners_or_rectangle hpos with ⟨c₁, c₂, hne, hc₁, hc₂⟩ | hrect
    · have hsum_ge := sum_pair_erase_le μ hne hc₁ hc₂
      by_cases he1 : μ.erase c₁ = YoungDiagram.horizontal n ∨ μ.erase c₁ = YoungDiagram.vertical n
      · rw [← TauCeti.standardCount_eq_sum_corners hpos,
          singletonSecondRow_standardCount (by omega) hc₁ he1 hh hv]
        omega
      · push Not at he1
        by_cases he2 :
            μ.erase c₂ = YoungDiagram.horizontal n ∨ μ.erase c₂ = YoungDiagram.vertical n
        · rw [← TauCeti.standardCount_eq_sum_corners hpos,
            singletonSecondRow_standardCount (by omega) hc₂ he2 hh hv]
          omega
        · push Not at he2
          have g1 := standardCount_ge_card_sub_one n hn5 (μ.erase c₁)
            (by have := hc₁.card_erase; omega) he1.1 he1.2
          have g2 := standardCount_ge_card_sub_one n hn5 (μ.erase c₂)
            (by have := hc₂.card_erase; omega) he2.1 he2.2
          omega
    · set H := μ.colLen 0
      set W := μ.rowLen 0
      have h00 : (0, 0) ∈ μ := mem_zero_zero_of_card_pos hpos
      have hcells : μ.cells = Finset.range H ×ˢ Finset.range W := by
        ext ⟨i, j⟩
        rw [YoungDiagram.mem_cells, hrect, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have hHW : H * W = n + 1 := by
        have := congrArg Finset.card hcells
        change μ.card = (Finset.range H ×ˢ Finset.range W).card at this
        rw [Finset.card_product, Finset.card_range, Finset.card_range] at this
        omega
      have hHpos : 0 < H := YoungDiagram.mem_iff_lt_colLen.mp h00
      have hWpos : 0 < W := YoungDiagram.mem_iff_lt_rowLen.mp h00
      have hH2 : 2 ≤ H := by
        by_contra hH1
        have hHeq : H = 1 := by omega
        apply hh
        refine SetLike.ext fun ⟨i, j⟩ ↦ ?_; rw [hrect, YoungDiagram.mem_horizontal]
        have : W = n + 1 := by nlinarith
        omega
      have hW2 : 2 ≤ W := by
        by_contra hW1
        have hWeq : W = 1 := by omega
        apply hv
        refine SetLike.ext fun ⟨i, j⟩ ↦ ?_; rw [hrect, YoungDiagram.mem_vertical]
        have : H = n + 1 := by nlinarith
        omega
      let c0 : ℕ × ℕ := (H - 1, W - 1)
      have hc0 : μ.IsCorner c0 := (YoungDiagram.isCorner_def μ c0).mpr
        ⟨(hrect _ _).mpr ⟨by omega, by omega⟩,
         fun hr ↦ by have := (hrect _ _).mp hr; dsimp [c0] at this; omega,
         fun hb ↦ by have := (hrect _ _).mp hb; dsimp [c0] at this; omega⟩
      have hle_c0 : TauCeti.standardCount (μ.erase c0) ≤
          ∑ c ∈ μ.corners, TauCeti.standardCount (μ.erase c) :=
        Finset.single_le_sum (f := fun c ↦ TauCeti.standardCount (μ.erase c))
          (fun _ _ ↦ Nat.zero_le _) (YoungDiagram.mem_corners.mpr hc0)
      let ν := μ.erase c0
      have hν_card : ν.card = n := by
        have := hc0.card_erase
        change (μ.erase c0).card = n
        omega
      have hc0_ne_d1 : c0 ≠ (H - 2, W - 1) := by simp [c0, Prod.ext_iff]; omega
      have hc0_ne_d2 : c0 ≠ (H - 1, W - 2) := by simp [c0, Prod.ext_iff]; omega
      let d₁ : ℕ × ℕ := (H - 2, W - 1)
      let d₂ : ℕ × ℕ := (H - 1, W - 2)
      have hd1_ν : ν.IsCorner d₁ := (YoungDiagram.isCorner_def ν d₁).mpr
        ⟨hc0.mem_erase_iff.mpr ⟨(hrect _ _).mpr ⟨by omega, by omega⟩, hc0_ne_d1.symm⟩,
         fun hr ↦ by
           have := (hrect _ _).mp (YoungDiagram.mem_of_mem_erase hr); dsimp [d₁] at this; omega,
         fun hb ↦ by
           have heq : (d₁.1 + 1, d₁.2) = c0 := Prod.ext (by dsimp [d₁, c0]; omega) rfl
           rw [heq] at hb
           exact YoungDiagram.notMem_erase hb⟩
      have hd2_ν : ν.IsCorner d₂ := (YoungDiagram.isCorner_def ν d₂).mpr
        ⟨hc0.mem_erase_iff.mpr ⟨(hrect _ _).mpr ⟨by omega, by omega⟩, hc0_ne_d2.symm⟩,
         fun hr ↦ by
           have heq : (d₂.1, d₂.2 + 1) = c0 := Prod.ext rfl (by dsimp [d₂, c0]; omega)
           rw [heq] at hr
           exact YoungDiagram.notMem_erase hr,
         fun hb ↦ by
           have := (hrect _ _).mp (YoungDiagram.mem_of_mem_erase hb); dsimp [d₂] at this; omega⟩
      have hd_ne : d₁ ≠ d₂ := by simp [d₁, d₂, Prod.ext_iff]; omega
      have hν_pos : 0 < ν.card := by omega
      have hsum_ν : TauCeti.standardCount (ν.erase d₁) + TauCeti.standardCount (ν.erase d₂) ≤
          TauCeti.standardCount ν := by
        rw [TauCeti.standardCount_eq_sum_corners hν_pos]
        exact sum_pair_erase_le ν hd_ne hd1_ν hd2_ν
      have hle_ν : TauCeti.standardCount ν ≤
          ∑ c ∈ μ.corners, TauCeti.standardCount (μ.erase c) := hle_c0
      have hsum_ge := hsum_ν.trans hle_ν
      have h6_or_7 : n + 1 = 6 ∨ 7 ≤ n + 1 := by omega
      rcases h6_or_7 with hn6 | hn7
      · have h23 : (H = 2 ∧ W = 3) ∨ (H = 3 ∧ W = 2) := by
          have hleH : H ≤ 6 := by nlinarith
          rcases (by omega : H = 2 ∨ H = 3 ∨ H = 4 ∨ H = 5 ∨ H = 6) with
            hH | hH | hH | hH | hH
          · left; exact ⟨hH, by rw [hH] at hHW; omega⟩
          · right; exact ⟨hH, by rw [hH] at hHW; omega⟩
          · rw [hH] at hHW; omega
          · rw [hH] at hHW; omega
          · rw [hH] at hHW; omega
        rcases h23 with ⟨hH, hW⟩ | ⟨hH, hW⟩
        · have hν₁_card : (ν.erase d₁).card = 4 := by
            have := hd1_ν.card_erase
            change (ν.erase d₁).card + 1 = ν.card at this
            omega
          have hν₂_card : (ν.erase d₂).card = 4 := by
            have := hd2_ν.card_erase
            change (ν.erase d₂).card + 1 = ν.card at this
            omega
          have h10_1 : (1, 0) ∈ ν.erase d₁ := hd1_ν.mem_erase_iff.mpr
            ⟨hc0.mem_erase_iff.mpr ⟨(hrect _ _).mpr ⟨by omega, by omega⟩, by
              simp [c0, hH, hW]⟩, by simp [d₁, hH, hW]⟩
          have h01_1 : (0, 1) ∈ ν.erase d₁ := hd1_ν.mem_erase_iff.mpr
            ⟨hc0.mem_erase_iff.mpr ⟨(hrect _ _).mpr ⟨by omega, by omega⟩, by
              simp [c0, hH, hW]⟩, by simp [d₁, hH, hW]⟩
          have hg1 : 2 ≤ TauCeti.standardCount (ν.erase d₁) :=
            standardCount_ge_two_of_ne_horizontal_vertical 4 _ hν₁_card (by decide)
              (fun h ↦ by rw [h, YoungDiagram.mem_horizontal] at h10_1; omega)
              (fun h ↦ by rw [h, YoungDiagram.mem_vertical] at h01_1; omega)
          have hr1 : (ν.erase d₂).rowLen 1 = 1 := by
            have hmem10 : (1, 0) ∈ ν.erase d₂ := hd2_ν.mem_erase_iff.mpr
              ⟨hc0.mem_erase_iff.mpr ⟨(hrect _ _).mpr ⟨by omega, by omega⟩,
                by simp [c0, hH, hW]⟩, by simp [d₂, hH, hW]⟩
            have hnot11 : (1, 1) ∉ ν.erase d₂ := fun hm ↦
              (hd2_ν.mem_erase_iff.mp hm).2 (by simp [d₂, hH, hW])
            have := YoungDiagram.mem_iff_lt_rowLen.mp hmem10
            have := mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot11
            omega
          have hr2 : (ν.erase d₂).rowLen 2 = 0 := by
            by_contra hne
            have hmem20 : (2, 0) ∈ ν.erase d₂ :=
              YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
            have := (hrect _ _).mp (YoungDiagram.mem_of_mem_erase
              (YoungDiagram.mem_of_mem_erase hmem20))
            omega
          have hg2 : TauCeti.standardCount (ν.erase d₂) = 3 := by
            rw [← TauCeti.finrank_spechtSubrepresentation,
              TauCeti.finrank_spechtSubrepresentation_of_rowLen hr1 hr2, hν₂_card]
          omega
        · have hν₁_card : (ν.erase d₁).card = 4 := by
            have := hd1_ν.card_erase
            change (ν.erase d₁).card + 1 = ν.card at this
            omega
          have hν₂_card : (ν.erase d₂).card = 4 := by
            have := hd2_ν.card_erase
            change (ν.erase d₂).card + 1 = ν.card at this
            omega
          have h10_2 : (1, 0) ∈ ν.erase d₂ := hd2_ν.mem_erase_iff.mpr
            ⟨hc0.mem_erase_iff.mpr ⟨(hrect _ _).mpr ⟨by omega, by omega⟩, by
              simp [c0, hH, hW]⟩, by simp [d₂, hH, hW]⟩
          have h01_2 : (0, 1) ∈ ν.erase d₂ := hd2_ν.mem_erase_iff.mpr
            ⟨hc0.mem_erase_iff.mpr ⟨(hrect _ _).mpr ⟨by omega, by omega⟩, by
              simp [c0, hH, hW]⟩, by simp [d₂, hH, hW]⟩
          have hg2 : 2 ≤ TauCeti.standardCount (ν.erase d₂) :=
            standardCount_ge_two_of_ne_horizontal_vertical 4 _ hν₂_card (by decide)
              (fun h ↦ by rw [h, YoungDiagram.mem_horizontal] at h10_2; omega)
              (fun h ↦ by rw [h, YoungDiagram.mem_vertical] at h01_2; omega)
          have hr1 : (ν.erase d₁).transpose.rowLen 1 = 1 := by
            have hmem10 : (1, 0) ∈ (ν.erase d₁).transpose := YoungDiagram.mem_transpose.mpr
              (hd1_ν.mem_erase_iff.mpr ⟨hc0.mem_erase_iff.mpr
                ⟨(hrect _ _).mpr ⟨by omega, by omega⟩, by simp [c0, hH, hW]⟩,
                by simp [d₁, hH, hW]⟩)
            have hnot11 : (1, 1) ∉ (ν.erase d₁).transpose := fun hm ↦
              (hd1_ν.mem_erase_iff.mp (YoungDiagram.mem_transpose.mp hm)).2
                (by simp [d₁, hH, hW])
            have := YoungDiagram.mem_iff_lt_rowLen.mp hmem10
            have := mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot11
            omega
          have hr2 : (ν.erase d₁).transpose.rowLen 2 = 0 := by
            by_contra hne
            have hmem20 : (0, 2) ∈ ν.erase d₁ := YoungDiagram.mem_transpose.mp
              (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
            have := (hrect _ _).mp (YoungDiagram.mem_of_mem_erase
              (YoungDiagram.mem_of_mem_erase hmem20))
            omega
          have hg1 : TauCeti.standardCount (ν.erase d₁) = 3 := by
            rw [← TauCeti.standardCount_transpose,
              ← TauCeti.finrank_spechtSubrepresentation,
              TauCeti.finrank_spechtSubrepresentation_of_rowLen hr1 hr2,
              YoungDiagram.card_transpose, hν₁_card]
          omega
      · have hc0_11 : c0 ≠ (1, 1) := by
          simp only [c0, Prod.ext_iff, ne_eq, not_and]; intro h1 h2
          have hH2' : H = 2 := by omega
          have hW2' : W = 2 := by omega
          rw [hH2', hW2'] at hHW; omega
        have hd1_11 : d₁ ≠ (1, 1) := by
          simp only [d₁, Prod.ext_iff, ne_eq, not_and]; intro h1 h2
          have hH3 : H = 3 := by omega
          have hW2' : W = 2 := by omega
          rw [hH3, hW2'] at hHW; omega
        have hd2_11 : d₂ ≠ (1, 1) := by
          simp only [d₂, Prod.ext_iff, ne_eq, not_and]; intro h1 h2
          have hH2' : H = 2 := by omega
          have hW3 : W = 3 := by omega
          rw [hH2', hW3] at hHW; omega
        have h11_1 : (1, 1) ∈ ν.erase d₁ := hd1_ν.mem_erase_iff.mpr
          ⟨hc0.mem_erase_iff.mpr ⟨(hrect _ _).mpr ⟨by omega, by omega⟩, hc0_11.symm⟩, hd1_11.symm⟩
        have h11_2 : (1, 1) ∈ ν.erase d₂ := hd2_ν.mem_erase_iff.mpr
          ⟨hc0.mem_erase_iff.mpr ⟨(hrect _ _).mpr ⟨by omega, by omega⟩, hc0_11.symm⟩, hd2_11.symm⟩
        have hν₁_card : (ν.erase d₁).card = n - 1 := by
          have := hd1_ν.card_erase
          change (ν.erase d₁).card + 1 = ν.card at this
          omega
        have hν₂_card : (ν.erase d₂).card = n - 1 := by
          have := hd2_ν.card_erase
          change (ν.erase d₂).card + 1 = ν.card at this
          omega
        have hg1 := standardCount_ge_card_sub_one (n - 1) (by omega) (ν.erase d₁) hν₁_card
          (fun h ↦ by rw [h, YoungDiagram.mem_horizontal] at h11_1; omega)
          (fun h ↦ by rw [h, YoungDiagram.mem_vertical] at h11_1; omega)
        have hg2 := standardCount_ge_card_sub_one (n - 1) (by omega) (ν.erase d₂) hν₂_card
          (fun h ↦ by rw [h, YoungDiagram.mem_horizontal] at h11_2; omega)
          (fun h ↦ by rw [h, YoungDiagram.mem_vertical] at h11_2; omega)
        omega

private lemma finrank_spechtModuleℂ_four_conjStd :
    Module.finrank ℂ
      (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.singletonSecondRow 2).conjugate) = 3 := by
  rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule,
    YoungDiagram.ofPartition_conjugate, TauCeti.standardCount_transpose,
    ← TauCeti.finrank_spechtModule, TauCeti.finrank_spechtModule_singletonSecondRow]

private lemma re_normalCayleyCharVal_derangements_four_conjStd :
    (normalCayleyCharVal (derangements (Fin 4))
      (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.singletonSecondRow 2).conjugate).ρ).re =
      1 := by
  classical
  let stdT := (TauCeti.Nat.Partition.singletonSecondRow 2).conjugate
  rw [normalCayleyCharVal_eq_sum_div_finrank]; dsimp only
  rw [filter_mem_derangements_eq_toFinset, finrank_spechtModuleℂ_four_conjStd]
  have hsum4 : ∑ g ∈ (derangements (Fin 4)).toFinset,
      Representation.character (TauCeti.spechtModuleℂ stdT).ρ g = (3 : ℂ) := by
    have hterm : ∀ g ∈ (derangements (Fin 4)).toFinset,
        Representation.character (TauCeti.spechtModuleℂ stdT).ρ g =
          ((-(Equiv.Perm.sign g : ℤ) : ℤ) : ℂ) := fun g hg ↦ by
      rw [FDRep.character_ρ, TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_conjugate,
        spechtChar_singletonSecondRow_of_mem_derangements (Set.mem_toFinset.mp hg)]
      push_cast; ring
    have hsumZ : ∑ g ∈ (derangements (Fin 4)).toFinset, -(Equiv.Perm.sign g : ℤ) = 3 := by
      rw [Finset.sum_neg_distrib, Equiv.Perm.sum_derangements_sign_of_pos (by decide)]
      norm_num
    rw [Finset.sum_congr rfl hterm, ← Int.cast_sum, hsumZ]
    norm_num
  rw [hsum4]
  norm_num

/-- **Renteln / Ku--Wong theorem** (Renteln 2007, Theorem 7.1; Ku--Wong 2007, Theorem 1.2):
for every integer $n \ge 2$ and every partition $\lambda \vdash n$, the normalized derangement
Cayley character value is bounded below by $-D_n / (n - 1)$. Proved under standard Lean axioms.
-/
theorem renteln_derangement_eigenval_ge {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition) :
    -((numDerangements n : ℝ) / ((n : ℝ) - 1)) ≤
      (normalCayleyCharVal (derangements (Fin n)) (TauCeti.spechtModuleℂ lam).ρ).re := by
  let eig : n.Partition → ℝ := fun μ ↦
    (normalCayleyCharVal (derangements (Fin n)) (TauCeti.spechtModuleℂ μ).ρ).re
  change -((numDerangements n : ℝ) / ((n : ℝ) - 1)) ≤ eig lam
  have hsum := sum_sq_derangements_eigenvals hn
  have hterm_nn : ∀ μ : n.Partition,
      0 ≤ (Module.finrank ℂ (TauCeti.spechtModuleℂ μ) ^ 2 : ℝ) * (eig μ) ^ 2 := fun μ ↦ by
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let ind := Nat.Partition.indiscrete (m + 2)
  let std := TauCeti.Nat.Partition.singletonSecondRow m
  have hind_std : ind ≠ std := fun h ↦ by
    have := congrArg (fun μ : (m + 2).Partition ↦ (YoungDiagram.ofPartition μ).rowLen 0) h
    rw [YoungDiagram.ofPartition_indiscrete_eq_horizontal, YoungDiagram.rowLen_horizontal_zero,
      YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow] at this
    simp at this
  have hcontrib_ind :
      (Module.finrank ℂ (TauCeti.spechtModuleℂ ind) ^ 2 : ℝ) * (eig ind) ^ 2 =
        (numDerangements (m + 2) : ℝ) ^ 2 := by
    rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule_indiscrete, Nat.cast_one,
      one_pow, one_mul]
    simp [eig, ind, re_normalCayleyCharVal_derangements_indiscrete]
  have hcontrib_std :
      (Module.finrank ℂ (TauCeti.spechtModuleℂ std) ^ 2 : ℝ) * (eig std) ^ 2 =
        (numDerangements (m + 2) : ℝ) ^ 2 := by
    rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule_singletonSecondRow]
    have hval : eig std = -((numDerangements (m + 2) : ℝ) / ((m : ℝ) + 1)) :=
      re_normalCayleyCharVal_derangements_singletonSecondRow m
    rw [hval]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hm1]
  rcases eq_or_ne lam ind with rfl | hlam_ind
  · dsimp only [eig, ind]; rw [re_normalCayleyCharVal_derangements_indiscrete]
    have hD : (0 : ℝ) ≤ numDerangements (m + 2) := Nat.cast_nonneg _
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h_eq : -((numDerangements (m + 2) : ℝ) / (((m + 2 : ℕ) : ℝ) - 1)) =
        -((numDerangements (m + 2) : ℝ) / ((m : ℝ) + 1)) := by
      push_cast; ring
    rw [h_eq]
    linarith [neg_nonpos.mpr (div_nonneg hD hm1.le), hD]
  · rcases eq_or_ne lam std with rfl | hlam_std
    · simp only [eig, std, re_normalCayleyCharVal_derangements_singletonSecondRow]
      push_cast; ring_nf; exact le_rfl
    · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | rfl | hm3
      · have hsub : ({ind, std, lam} : Finset (2 : ℕ).Partition) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun μ _ _ ↦ hterm_nn μ)
        rw [Finset.sum_insert (by simp [hind_std, hlam_ind.symm]),
          Finset.sum_insert (by simp [hlam_std.symm]), Finset.sum_singleton, hcontrib_ind,
          hcontrib_std] at hle
        change _ = (2 ! * numDerangements 2 : ℝ) at hsum
        rw [hsum, numDerangements_two] at hle
        have hdim_pos : (0 : ℝ) < (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) := by
          rw [TauCeti.finrank_spechtModuleℂ]
          exact_mod_cast TauCeti.finrank_spechtModule_pos (R := ℚ) lam
        have hzero :
            (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2 : ℝ) * (eig lam) ^ 2 ≤ 0 := by
          norm_num at hle; linarith
        have hsq0 : (eig lam) ^ 2 ≤ 0 :=
          nonpos_of_mul_nonpos_right hzero (sq_pos_of_pos hdim_pos)
        have he0 : eig lam = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
        rw [he0, numDerangements_two]; norm_num
      · let ones3 := TauCeti.Nat.Partition.ones 3
        by_cases hlam_ones : lam = ones3
        · subst hlam_ones
          change -((numDerangements 3 : ℝ) / ((3 : ℝ) - 1)) ≤
            (normalCayleyCharVal (derangements (Fin 3)) (TauCeti.spechtModuleℂ ones3).ρ).re
          rw [re_normalCayleyCharVal_derangements_ones, numDerangements_three]
          norm_num
        · have hind_o : ind ≠ ones3 := fun h ↦ by
            have := congrArg (fun μ : (3 : ℕ).Partition ↦ (YoungDiagram.ofPartition μ).rowLen 0) h
            rw [YoungDiagram.ofPartition_indiscrete_eq_horizontal,
              YoungDiagram.ofPartition_ones_eq_vertical, YoungDiagram.rowLen_horizontal_zero,
              YoungDiagram.rowLen_vertical] at this
            simp at this
          have hstd_o : std ≠ ones3 := fun h ↦ by
            have := congrArg (fun μ : (3 : ℕ).Partition ↦ (YoungDiagram.ofPartition μ).rowLen 0) h
            rw [YoungDiagram.ofPartition_ones_eq_vertical, YoungDiagram.rowLen_vertical,
              YoungDiagram.rowLen_ofPartition,
              TauCeti.Nat.Partition.sort_parts_singletonSecondRow] at this
            simp at this
          have hcontrib_o :
              (Module.finrank ℂ (TauCeti.spechtModuleℂ ones3) ^ 2 : ℝ) * (eig ones3) ^ 2 = 4 := by
            rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule_ones, Nat.cast_one,
              one_pow, one_mul]
            have : eig ones3 = 2 := by
              change (normalCayleyCharVal (derangements (Fin 3))
                (TauCeti.spechtModuleℂ ones3).ρ).re = 2
              rw [re_normalCayleyCharVal_derangements_ones]; norm_num
            rw [this]; norm_num
          have hsub : ({ind, std, ones3, lam} : Finset (3 : ℕ).Partition) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun μ _ _ ↦ hterm_nn μ)
          rw [Finset.sum_insert (by simp [hind_std, hind_o, hlam_ind.symm]),
            Finset.sum_insert (by simp [hstd_o, hlam_std.symm]),
            Finset.sum_insert (by simp [Ne.symm hlam_ones]), Finset.sum_singleton,
            hcontrib_ind, hcontrib_std, hcontrib_o] at hle
          change _ = (3 ! * numDerangements 3 : ℝ) at hsum
          rw [hsum, numDerangements_three] at hle
          have hdim_pos : (0 : ℝ) < (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) := by
            rw [TauCeti.finrank_spechtModuleℂ]
            exact_mod_cast TauCeti.finrank_spechtModule_pos (R := ℚ) lam
          have hzero :
              (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2 : ℝ) * (eig lam) ^ 2 ≤ 0 := by
            norm_num at hle; linarith
          have hsq0 : (eig lam) ^ 2 ≤ 0 :=
            nonpos_of_mul_nonpos_right hzero (sq_pos_of_pos hdim_pos)
          have he0 : eig lam = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
          rw [he0, numDerangements_three]; norm_num
      · let ones4 := TauCeti.Nat.Partition.ones 4
        let stdT := std.conjugate
        by_cases hlam_ones : lam = ones4
        · subst hlam_ones
          change -((numDerangements 4 : ℝ) / ((4 : ℝ) - 1)) ≤
            (normalCayleyCharVal (derangements (Fin 4)) (TauCeti.spechtModuleℂ ones4).ρ).re
          rw [re_normalCayleyCharVal_derangements_ones, numDerangements_four]; norm_num
        · by_cases hlam_stdT : lam = stdT
          · subst hlam_stdT
            change -((numDerangements 4 : ℝ) / ((4 : ℝ) - 1)) ≤
              (normalCayleyCharVal (derangements (Fin 4)) (TauCeti.spechtModuleℂ stdT).ρ).re
            rw [re_normalCayleyCharVal_derangements_four_conjStd, numDerangements_four]; norm_num
          · have hrow_ind : (YoungDiagram.ofPartition ind).rowLen 0 = 4 := by
              rw [YoungDiagram.ofPartition_indiscrete_eq_horizontal,
                YoungDiagram.rowLen_horizontal_zero]
            have hrow_std : (YoungDiagram.ofPartition std).rowLen 0 = 3 := by
              rw [YoungDiagram.rowLen_ofPartition,
                TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
              rfl
            have hrow_stdT : (YoungDiagram.ofPartition stdT).rowLen 0 = 2 := by
              rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
                YoungDiagram.colLen_zero_ofPartition,
                TauCeti.Nat.Partition.singletonSecondRow_parts]
              decide
            have hrow_ones : (YoungDiagram.ofPartition ones4).rowLen 0 = 1 := by
              rw [YoungDiagram.ofPartition_ones_eq_vertical, YoungDiagram.rowLen_vertical]; simp
            have hne_is : ind ≠ stdT := fun h ↦ by
              have := congrArg (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0) h; omega
            have hne_io : ind ≠ ones4 := fun h ↦ by
              have := congrArg (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0) h; omega
            have hne_ss : std ≠ stdT := fun h ↦ by
              have := congrArg (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0) h; omega
            have hne_so : std ≠ ones4 := fun h ↦ by
              have := congrArg (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0) h; omega
            have hne_sto : stdT ≠ ones4 := fun h ↦ by
              have := congrArg (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0) h; omega
            have hcontrib_o :
                (Module.finrank ℂ (TauCeti.spechtModuleℂ ones4) ^ 2 : ℝ) * (eig ones4) ^ 2 = 9 := by
              rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule_ones, Nat.cast_one,
                one_pow, one_mul]
              have : eig ones4 = -3 := by
                change (normalCayleyCharVal (derangements (Fin 4))
                  (TauCeti.spechtModuleℂ ones4).ρ).re = -3
                rw [re_normalCayleyCharVal_derangements_ones]; norm_num
              rw [this]; norm_num
            have hcontrib_sT :
                (Module.finrank ℂ (TauCeti.spechtModuleℂ stdT) ^ 2 : ℝ) * (eig stdT) ^ 2 = 9 := by
              rw [finrank_spechtModuleℂ_four_conjStd]
              change _ ^ 2 * (normalCayleyCharVal (derangements (Fin 4))
                (TauCeti.spechtModuleℂ stdT).ρ).re ^ 2 = _
              rw [re_normalCayleyCharVal_derangements_four_conjStd]; norm_num
            have hsub : ({ind, std, stdT, ones4, lam} : Finset (4 : ℕ).Partition) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun μ _ _ ↦ hterm_nn μ)
            rw [Finset.sum_insert (by simp [hind_std, hne_is, hne_io, hlam_ind.symm]),
              Finset.sum_insert (by simp [hne_ss, hne_so, hlam_std.symm]),
              Finset.sum_insert (by simp [hne_sto, Ne.symm hlam_stdT]),
              Finset.sum_insert (by simp [Ne.symm hlam_ones]),
              Finset.sum_singleton, hcontrib_ind, hcontrib_std, hcontrib_sT, hcontrib_o] at hle
            change _ = (4 ! * numDerangements 4 : ℝ) at hsum
            rw [hsum, numDerangements_four] at hle
            have hdim2 : (2 : ℝ) ≤ (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) := by
              rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule]
              have hsc : 2 ≤ TauCeti.standardCount (YoungDiagram.ofPartition lam) :=
                standardCount_ge_two_of_ne_horizontal_vertical 4 _
                  (YoungDiagram.card_ofPartition lam) (by decide)
                  (fun h ↦ hlam_ind (YoungDiagram.ofPartition_injective
                    (h.trans (YoungDiagram.ofPartition_indiscrete_eq_horizontal 4).symm)))
                  (fun h ↦ hlam_ones (YoungDiagram.ofPartition_injective
                    (h.trans (YoungDiagram.ofPartition_ones_eq_vertical 4).symm)))
              exact_mod_cast hsc
            have hsq_le : 4 * (eig lam) ^ 2 ≤ 36 := by
              norm_num at hle
              have h4d : (4 : ℝ) ≤ (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2 : ℝ) := by
                nlinarith
              nlinarith [sq_nonneg (eig lam)]
            have habs : |eig lam| ≤ 3 := by
              have hsq3 : (eig lam) ^ 2 ≤ (3 : ℝ) ^ 2 := by norm_num; linarith
              exact (sq_le_sq.mp hsq3).trans_eq (by norm_num)
            have hneg : -3 ≤ eig lam := (abs_le.mp habs).1
            rw [numDerangements_four]; norm_num; exact hneg
      · let onesN := TauCeti.Nat.Partition.ones (m + 2)
        by_cases hlam_ones : lam = onesN
        · subst hlam_ones
          change -((numDerangements (m + 2) : ℝ) / ((m + 2 : ℕ) - 1)) ≤
            (normalCayleyCharVal (derangements (Fin (m + 2)))
              (TauCeti.spechtModuleℂ onesN).ρ).re
          rw [re_normalCayleyCharVal_derangements_ones, ite_eq_right (by omega),
            show m + 2 - 1 = m + 1 by omega]
          have hsq : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (numDerangements (m + 2) : ℝ) := by
            exact_mod_cast sq_sub_one_le_numDerangements (by omega : 4 ≤ m + 2)
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hpow : -(((m + 1 : ℕ) : ℝ)) ≤ (-1 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) := by
            rcases Nat.even_or_odd (m + 1) with he | ho
            · rw [he.neg_one_pow, one_mul]; push_cast; linarith
            · rw [ho.neg_one_pow, neg_one_mul]
          have hdiv : -((numDerangements (m + 2) : ℝ) / ((m : ℝ) + 1)) ≤
              -(((m + 1 : ℕ) : ℝ)) := by
            rw [neg_le_neg_iff, le_div_iff₀ hm1_pos]
            push_cast at hsq ⊢
            nlinarith
          calc -((numDerangements (m + 2) : ℝ) / ((m + 2 : ℕ) - 1))
              = -((numDerangements (m + 2) : ℝ) / ((m : ℝ) + 1)) := by push_cast; ring
            _ ≤ -(((m + 1 : ℕ) : ℝ)) := hdiv
            _ ≤ (-1 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) := hpow
        · have hsub : ({ind, std, lam} : Finset (m + 2).Partition) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun μ _ _ ↦ hterm_nn μ)
          rw [Finset.sum_insert (by simp [hind_std, hlam_ind.symm]),
            Finset.sum_insert (by simp [hlam_std.symm]), Finset.sum_singleton, hcontrib_ind,
            hcontrib_std] at hle
          have h3D : ((m + 2)! : ℝ) ≤ 3 * (numDerangements (m + 2) : ℝ) := by
            exact_mod_cast factorial_le_three_mul_numDerangements (by omega : 3 ≤ m + 2)
          have hterm_le : (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2 : ℝ) * (eig lam) ^ 2 ≤
              (numDerangements (m + 2) : ℝ) ^ 2 := by
            nlinarith
          have hdim : (m : ℝ) + 1 ≤ (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) := by
            rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule]
            have hsc := standardCount_ge_card_sub_one (m + 2) (by omega)
              (YoungDiagram.ofPartition lam) (YoungDiagram.card_ofPartition lam)
              (fun h ↦ hlam_ind (YoungDiagram.ofPartition_injective
                (h.trans (YoungDiagram.ofPartition_indiscrete_eq_horizontal (m + 2)).symm)))
              (fun h ↦ hlam_ones (YoungDiagram.ofPartition_injective
                (h.trans (YoungDiagram.ofPartition_ones_eq_vertical (m + 2)).symm)))
            have hsc' : m + 1 ≤ TauCeti.standardCount (YoungDiagram.ofPartition lam) := by omega
            exact_mod_cast hsc'
          have hsq : (((m : ℝ) + 1) * eig lam) ^ 2 ≤ (numDerangements (m + 2) : ℝ) ^ 2 := by
            have h1 : (((m : ℝ) + 1) ^ 2 : ℝ) ≤
                (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2 : ℝ) := by
              nlinarith
            calc (((m : ℝ) + 1) * eig lam) ^ 2
                = ((m : ℝ) + 1) ^ 2 * (eig lam) ^ 2 := by ring
              _ ≤ (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2 : ℝ) * (eig lam) ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
              _ ≤ (numDerangements (m + 2) : ℝ) ^ 2 := hterm_le
          have habs : |((m : ℝ) + 1) * eig lam| ≤ (numDerangements (m + 2) : ℝ) :=
            (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (Nat.cast_nonneg _))
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          rw [abs_mul, abs_of_pos hm1_pos, ← le_div_iff₀' hm1_pos] at habs
          have hneg : -((numDerangements (m + 2) : ℝ) / ((m : ℝ) + 1)) ≤ eig lam :=
            (abs_le.mp habs).1
          calc -((numDerangements (m + 2) : ℝ) / (((m + 2 : ℕ) : ℝ) - 1))
              = -((numDerangements (m + 2) : ℝ) / ((m : ℝ) + 1)) := by push_cast; ring
            _ ≤ eig lam := hneg

/-- Every eigenvalue $\theta$ of the derangement Cayley graph on $\mathfrak{S}_n$ ($n \ge 2$)
satisfies $-D_n / (n - 1) \le \theta$. -/
theorem neg_numDerangements_div_le_of_mem_adjSpectrum_rightCayley_derangements {n : ℕ}
    (hn : 2 ≤ n) [DecidableRel (rightCayley (derangements (Fin n))).Adj] {θ : ℝ}
    (hθ : θ ∈ (rightCayley (derangements (Fin n))).adjSpectrum) :
    -((numDerangements n : ℝ) / ((n : ℝ) - 1)) ≤ θ := by
  have hind : Pairwise fun lam μ : n.Partition ↦
      IsEmpty (Representation.Equiv (TauCeti.spechtModuleℂ lam).ρ (TauCeti.spechtModuleℂ μ).ρ) :=
    fun _ _ hne ↦ ⟨fun e ↦ hne (TauCeti.spechtModuleℂ_character_injective
      (Representation.char_iso e))⟩
  have hcard : Nat.card n.Partition = Nat.card (ConjClasses (Equiv.Perm (Fin n))) :=
    Nat.card_congr (TauCeti.partitionEquivConjClasses n)
  have hirr : ∀ lam : n.Partition, Representation.IsIrreducible (TauCeti.spechtModuleℂ lam).ρ :=
    fun lam ↦ FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ lam)
  obtain ⟨lam, rfl⟩ := (mem_adjSpectrum_rightCayley_iff
    (one_notMem_derangements_fin (by omega)) (derangements_inv_eq_self n)
    (fun _ hs τ ↦ derangements_conj_mem hs τ)
    (fun lam : n.Partition ↦ (TauCeti.spechtModuleℂ lam).ρ) hind hcard θ).mp hθ
  exact renteln_derangement_eigenval_ge hn lam

/-- For every integer $n \ge 2$, the least adjacency eigenvalue of the derangement graph
`SimpleGraph.rightCayley (derangements (Fin n))` is $-D_n / (n - 1)$. -/
theorem isLeast_adjSpectrum_rightCayley_derangements {n : ℕ} (hn : 2 ≤ n)
    [DecidableRel (rightCayley (derangements (Fin n))).Adj] :
    IsLeast {θ : ℝ | θ ∈ (rightCayley (derangements (Fin n))).adjSpectrum}
      (-((numDerangements n : ℝ) / ((n : ℝ) - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨?_, fun θ hθ ↦
    neg_numDerangements_div_le_of_mem_adjSpectrum_rightCayley_derangements hn hθ⟩
  let _ := FDRep.isIrreducible_of_simple
    (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.singletonSecondRow m))
  have hmem := normalCayleyCharVal_re_mem_adjSpectrum_of_isIrreducible
    (one_notMem_derangements_fin (by omega)) (derangements_inv_eq_self (m + 2))
    (fun _ hs τ ↦ derangements_conj_mem hs τ)
    (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.singletonSecondRow m)).ρ
  rw [re_normalCayleyCharVal_derangements_singletonSecondRow] at hmem
  have h_eq : -((numDerangements (m + 2) : ℝ) / (((m + 2 : ℕ) : ℝ) - 1)) =
      -((numDerangements (m + 2) : ℝ) / ((m : ℝ) + 1)) := by
    push_cast; ring
  change _ ∈ (rightCayley (derangements (Fin (m + 2)))).adjSpectrum
  rwa [h_eq]

/-- For every integer $n \ge 2$, the greatest adjacency eigenvalue of the derangement graph
`SimpleGraph.rightCayley (derangements (Fin n))` is $D_n$. -/
theorem isGreatest_adjSpectrum_rightCayley_derangements {n : ℕ} (hn : 2 ≤ n)
    [DecidableRel (rightCayley (derangements (Fin n))).Adj] :
    IsGreatest {θ : ℝ | θ ∈ (rightCayley (derangements (Fin n))).adjSpectrum}
      (numDerangements n : ℝ) := by
  refine ⟨?_, fun θ hθ ↦ ?_⟩
  · let _ := FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n))
    have hmem := normalCayleyCharVal_re_mem_adjSpectrum_of_isIrreducible
      (one_notMem_derangements_fin (by omega)) (derangements_inv_eq_self n)
      (fun _ hs τ ↦ derangements_conj_mem hs τ)
      (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)).ρ
    rwa [re_normalCayleyCharVal_derangements_indiscrete] at hmem
  · have hreg : (rightCayley (derangements (Fin n))).IsRegularOfDegree (numDerangements n) := by
      rw [← natCard_derangements_fin n]
      exact isRegularOfDegree_rightCayley _ (one_notMem_derangements_fin (by omega))
        (derangements_inv_eq_self n)
    exact (abs_le.mp (abs_le_of_isRegularOfDegree_of_mem_adjSpectrum hreg hθ)).2

/-! ### 4. Witnesses and One-Sidedness of Renteln's Bound -/

/-- Concrete witnesses for $n = 2$ and $n = 3$ under standard Lean axioms:
the derangement graph spectrum has least element $-1$ for both $n = 2$ and $n = 3$. -/
theorem renteln_derangement_two_and_three_witness :
    (let _ : DecidableRel (rightCayley (derangements (Fin 2))).Adj := Classical.decRel _
     IsLeast {θ : ℝ | θ ∈ (rightCayley (derangements (Fin 2))).adjSpectrum} (-1)) ∧
    (let _ : DecidableRel (rightCayley (derangements (Fin 3))).Adj := Classical.decRel _
     IsLeast {θ : ℝ | θ ∈ (rightCayley (derangements (Fin 3))).adjSpectrum} (-1)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    let _ : DecidableRel (rightCayley (derangements (Fin 2))).Adj := Classical.decRel _
    have h2 := isLeast_adjSpectrum_rightCayley_derangements (n := 2) (by decide)
    rw [numDerangements_two] at h2
    norm_num at h2
    exact h2
  · dsimp only
    let _ : DecidableRel (rightCayley (derangements (Fin 3))).Adj := Classical.decRel _
    have h3 := isLeast_adjSpectrum_rightCayley_derangements (n := 3) (by decide)
    rw [numDerangements_three] at h3
    norm_num at h3
    exact h3

/-- **One-sidedness of Renteln's bound**: at $n = 3$, the sign partition $(1^3)$ yields eigenvalue
$+2$, so $|\eta_{(1^3)}(0)| = 2 > 1 = D_3 / (3 - 1)$; hence Renteln's bound holds only as a lower
bound $-D_n / (n - 1) \le \theta$ rather than an absolute-value bound $|\theta| \le D_n / (n - 1)$.
-/
theorem not_abs_normalCayleyCharVal_derangements_le_at_three_ones :
    ((numDerangements 3 : ℝ) / ((3 : ℝ) - 1)) <
      |(normalCayleyCharVal (derangements (Fin 3))
        (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.ones 3)).ρ).re| := by
  rw [re_normalCayleyCharVal_derangements_ones, numDerangements_three]
  norm_num

end SimpleGraph

end
