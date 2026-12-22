/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.NonnegativeSpectrum.RadoPerturbation

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Constant-Row-Sum Nonnegative Matrices, Johnson Normalization, and the SJC Lemma

This module develops constant-row-sum nonnegative matrices, the spectral-realizability
predicate `Matrix.IsNonnegSpectrum`, the Johnson / Julio–Marijuán–Pisonero–Soto similarity
normalization to constant row sums, and the Soto–Julio–Collao (SJC) diagonal realization
lemma:

1. **Constant-row-sum matrices (`Matrix.IsConstRowSum`)**: definition, eigenvector
   characterization `A *ᵥ 1 = α • 1`, closure under `0`, `1`, `+`, `-`, `•`, `*`, `^`,
   `fromBlocks`, `reindex`, and Perron-root identification `perronRoot A = α` for nonnegative
   matrices.
2. **Nonnegative spectra (`Matrix.IsNonnegSpectrum`)**: cardinality, complex-conjugate
   invariance (`Λ.map star = Λ`), nonnegative real trace, and Perron spectral-radius
   membership (`IsNonnegSpectrum.exists_perron_mem`).
3. **Johnson / Julio–Marijuán–Pisonero–Soto theorem
   (`Matrix.exists_isConstRowSum_charpoly_eq_of_nonneg`)**: every entrywise nonnegative
   `n × n` real matrix `A` has the same characteristic polynomial as an entrywise nonnegative
   matrix `B` with constant row sum `perronRoot A`.
4. **SJC Lemma (`Matrix.exists_nonneg_diag_and_col_ge_of_nonnegSpectrum`)** and exact
   diagonal-realizability characterization `Matrix.isRealizableWithDiag_iff`: if
   `((β : ℂ) ::ₘ S)` is realized by a nonnegative matrix with `β = -S.sum.re ≥ 0` dominating
   `‖z‖` for `z ∈ S`, then any `ω ≥ 0` summing to `lam₁ + S.sum.re` is realized as the diagonal
   of an entrywise nonnegative matrix `A` with `ω j ≤ A i j` and spectrum `(lam₁ : ℂ) ::ₘ S`.
5. **Concrete `Fin 3` Johnson and SJC witnesses**: reducible Johnson normalization and
   necessity of `0 ≤ ω i` in the SJC lemma.

## Main declarations

* `Matrix.IsConstRowSum`, `Matrix.isConstRowSum_def`, `Matrix.isConstRowSum_iff`,
  `Matrix.IsConstRowSum.rowSum_eq`, `Matrix.isConstRowSum_zero`, `Matrix.isConstRowSum_one`,
  `Matrix.IsConstRowSum.add`, `Matrix.IsConstRowSum.smul`, `Matrix.IsConstRowSum.neg`,
  `Matrix.IsConstRowSum.sub`, `Matrix.IsConstRowSum.mul`, `Matrix.isConstRowSum_iff_mulVec_one`,
  `Matrix.IsConstRowSum.mulVec_one`, `Matrix.IsConstRowSum.pow`,
  `Matrix.IsConstRowSum.fromBlocks`, `Matrix.IsConstRowSum.fromBlocks_zero`,
  `Matrix.isConstRowSum_reindex_iff`, `Matrix.IsConstRowSum.nonneg`,
  `Matrix.IsConstRowSum.perronRoot_eq`.
* `Matrix.IsNonnegSpectrum`, `Matrix.isNonnegSpectrum_def`, `Matrix.isNonnegSpectrum_iff`,
  `Matrix.IsNonnegSpectrum.card_eq`, `Matrix.IsNonnegSpectrum.map_star`,
  `Matrix.IsNonnegSpectrum.sum_nonneg`, `Matrix.IsNonnegSpectrum.exists_perron_mem`,
  `Matrix.isNonnegSpectrum_zero`, `Matrix.isNonnegSpectrum_singleton`,
  `Matrix.IsNonnegSpectrum.add`.
* `Matrix.exists_isConstRowSum_charpoly_eq_of_nonneg`,
  `Matrix.IsNonnegSpectrum.exists_isConstRowSum`.
* `Matrix.exists_nonneg_diag_and_col_ge_of_nonnegSpectrum`, `Matrix.isRealizableWithDiag_iff`,
  `Matrix.isRealizableWithDiag_col_ge_iff`.
* `Matrix.johnson_fin_three_witness`, `Matrix.sjc_sharpness_omega_nonneg_counterexample`.

## References

* Ana I. Julio, Oscar Rojo, Ricardo L. Soto, *Centrosymmetric nonnegative realization of
  spectra*, arXiv:1902.09354 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix NNReal ENNReal Polynomial

namespace Matrix

/-! ### 1. Constant-Row-Sum Matrices -/

section ConstRowSumBasic

variable {n R : Type*} [Fintype n]

section AddCommMonoid

variable [AddCommMonoid R]

/-- A square matrix `A` has constant row sum `α` if every row of `A` sums to `α`. -/
def IsConstRowSum (A : Matrix n n R) (α : R) : Prop := ∀ i, ∑ j, A i j = α

/-- Definitional expansion of `Matrix.IsConstRowSum`. -/
theorem isConstRowSum_def (A : Matrix n n R) (α : R) :
    IsConstRowSum A α ↔ ∀ i, ∑ j, A i j = α := Iff.rfl

/-- Characterization of `Matrix.IsConstRowSum`. -/
@[simp, grind =]
theorem isConstRowSum_iff (A : Matrix n n R) (α : R) :
    IsConstRowSum A α ↔ ∀ i, ∑ j, A i j = α := Iff.rfl

/-- Row-sum extraction from `Matrix.IsConstRowSum`. -/
theorem IsConstRowSum.rowSum_eq {A : Matrix n n R} {α : R} (h : IsConstRowSum A α) (i : n) :
    ∑ j, A i j = α := h i

/-- The zero matrix has constant row sum `0`. -/
theorem isConstRowSum_zero : IsConstRowSum (0 : Matrix n n R) 0 := fun _ ↦ by simp

/-- Sums of constant-row-sum matrices have constant row sum equal to the sum. -/
theorem IsConstRowSum.add {A B : Matrix n n R} {α β : R} (hA : IsConstRowSum A α)
    (hB : IsConstRowSum B β) : IsConstRowSum (A + B) (α + β) := fun i ↦ by
  simp only [Matrix.add_apply, Finset.sum_add_distrib, hA i, hB i]

/-- Scalar multiples of constant-row-sum matrices have scaled constant row sum. -/
theorem IsConstRowSum.smul {M : Type*} [DistribSMul M R] (c : M) {A : Matrix n n R} {α : R}
    (hA : IsConstRowSum A α) : IsConstRowSum (c • A) (c • α) := fun i ↦ by
  simp only [Matrix.smul_apply, ← Finset.smul_sum, hA i]

end AddCommMonoid

section AddCommGroup
variable [AddCommGroup R]

/-- Negation negates the constant row sum. -/
theorem IsConstRowSum.neg {A : Matrix n n R} {α : R} (hA : IsConstRowSum A α) :
    IsConstRowSum (-A) (-α) := fun i ↦ by
  simp only [Matrix.neg_apply, Finset.sum_neg_distrib, hA i]

/-- Differences of constant-row-sum matrices have constant row sum equal to the difference. -/
theorem IsConstRowSum.sub {A B : Matrix n n R} {α β : R} (hA : IsConstRowSum A α)
    (hB : IsConstRowSum B β) : IsConstRowSum (A - B) (α - β) := fun i ↦ by
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hA i, hB i]

end AddCommGroup

section NonUnitalNonAssocSemiring
variable [NonUnitalNonAssocSemiring R]

/-- Products of constant-row-sum matrices have constant row sum equal to the product. -/
theorem IsConstRowSum.mul {A B : Matrix n n R} {α β : R} (hA : IsConstRowSum A α)
    (hB : IsConstRowSum B β) : IsConstRowSum (A * B) (α * β) := fun i ↦ by
  simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hB _, ← Finset.sum_mul, hA i]

end NonUnitalNonAssocSemiring

section NonAssocSemiring
variable [NonAssocSemiring R]

/-- A matrix has constant row sum `α` if and only if the all-ones vector is an `α`-eigenvector. -/
theorem isConstRowSum_iff_mulVec_one (A : Matrix n n R) (α : R) :
    IsConstRowSum A α ↔ A *ᵥ 1 = α • 1 := by
  simp only [isConstRowSum_iff, funext_iff, mulVec, dotProduct, Pi.one_apply, mul_one,
    Pi.smul_apply, smul_eq_mul]

/-- The all-ones vector is an `α`-eigenvector of any matrix with constant row sum `α`. -/
theorem IsConstRowSum.mulVec_one {A : Matrix n n R} {α : R} (hA : IsConstRowSum A α) :
    A *ᵥ 1 = α • 1 := (isConstRowSum_iff_mulVec_one A α).mp hA

/-- The identity matrix has constant row sum `1`. -/
theorem isConstRowSum_one [DecidableEq n] : IsConstRowSum (1 : Matrix n n R) 1 := fun i ↦ by
  simp [Matrix.one_apply]

end NonAssocSemiring

section Semiring
variable [DecidableEq n] [Semiring R]

/-- Powers of constant-row-sum matrices have constant row sum equal to the power. -/
theorem IsConstRowSum.pow {A : Matrix n n R} {α : R} (hA : IsConstRowSum A α) (k : ℕ) :
    IsConstRowSum (A ^ k) (α ^ k) := by
  induction k with
  | zero => simpa using isConstRowSum_one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hA

end Semiring

end ConstRowSumBasic

section ConstRowSumBlocks

/-- Closure of `IsConstRowSum` under `Matrix.fromBlocks` when both block rows sum to `α`. -/
theorem IsConstRowSum.fromBlocks {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    {A₁₁ : Matrix m m R} {A₁₂ : Matrix m n R} {A₂₁ : Matrix n m R} {A₂₂ : Matrix n n R}
    {α₁₁ α₁₂ α₂₁ α₂₂ α : R} (h₁₁ : IsConstRowSum A₁₁ α₁₁)
    (h₁₂ : ∀ i, ∑ j, A₁₂ i j = α₁₂) (h₂₁ : ∀ i, ∑ j, A₂₁ i j = α₂₁)
    (h₂₂ : IsConstRowSum A₂₂ α₂₂) (hsum₁ : α₁₁ + α₁₂ = α) (hsum₂ : α₂₁ + α₂₂ = α) :
    IsConstRowSum (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) α := by
  rintro (i | i)
  · simp [Fintype.sum_sum_type, h₁₁ i, h₁₂ i, hsum₁]
  · simp [Fintype.sum_sum_type, h₂₁ i, h₂₂ i, hsum₂]

/-- Block-diagonal closure of `IsConstRowSum` under `Matrix.fromBlocks`. -/
theorem IsConstRowSum.fromBlocks_zero {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    {A₁₁ : Matrix m m R} {A₂₂ : Matrix n n R} {α : R} (h₁₁ : IsConstRowSum A₁₁ α)
    (h₂₂ : IsConstRowSum A₂₂ α) : IsConstRowSum (Matrix.fromBlocks A₁₁ 0 0 A₂₂) α :=
  IsConstRowSum.fromBlocks h₁₁ (fun _ ↦ by simp) (fun _ ↦ by simp) h₂₂ (add_zero α)
    (zero_add α)

/-- Simultaneous row-column reindexing preserves `IsConstRowSum`. -/
theorem isConstRowSum_reindex_iff {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (e : m ≃ n) (A : Matrix m m R) (α : R) :
    IsConstRowSum (A.reindex e e) α ↔ IsConstRowSum A α := by
  simp only [isConstRowSum_iff, reindex_apply, submatrix_apply]
  have hsum (x : n) : ∑ j : n, A (e.symm x) (e.symm j) = ∑ j : m, A (e.symm x) j :=
    e.symm.sum_comp fun j ↦ A (e.symm x) j
  simp_rw [hsum]
  exact ⟨fun h i ↦ by simpa using h (e i), fun h i ↦ h (e.symm i)⟩

/-- On a nonempty index type, a nonnegative matrix with constant row sum `α` has `0 ≤ α`. -/
theorem IsConstRowSum.nonneg {n R : Type*} [Fintype n] [Nonempty n] [AddCommMonoid R]
    [PartialOrder R] [IsOrderedAddMonoid R] {A : Matrix n n R} {α : R}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : IsConstRowSum A α) : 0 ≤ α := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact (Finset.sum_nonneg fun j _ ↦ hA i₀ j).trans_eq (hrow i₀)

/-- On a nonempty finite index type, a nonnegative real matrix with constant row sum `α` has
`perronRoot A = α`. -/
theorem IsConstRowSum.perronRoot_eq {n : Type*} [Fintype n] [Nonempty n] {A : Matrix n n ℝ}
    {α : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hrow : IsConstRowSum A α) : perronRoot A = α := by
  have hspec : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal α :=
    spectralRadius_eq_of_mulVec_eq_smul hA (fun _ ↦ zero_lt_one) hrow.mulVec_one
  rw [perronRoot_def, hspec, ENNReal.toReal_ofReal (hrow.nonneg hA)]

end ConstRowSumBlocks

/-! ### 2. Nonnegative Matrix Spectra -/

section NonnegSpectrum

private lemma charpoly_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
  charpoly_map M Complex.ofRealHom

/-- A multiset `Λ : Multiset ℂ` is a nonnegative spectrum of order `n` if it is the multiset of
complex eigenvalues (roots of the characteristic polynomial) of an entrywise nonnegative
`n × n` real matrix. -/
def IsNonnegSpectrum {n : ℕ} (Λ : Multiset ℂ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, 0 ≤ A i j) ∧ (A.map Complex.ofReal).charpoly.roots = Λ

/-- Definitional expansion of `Matrix.IsNonnegSpectrum`. -/
theorem isNonnegSpectrum_def {n : ℕ} (Λ : Multiset ℂ) :
    IsNonnegSpectrum (n := n) Λ ↔
      ∃ A : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, 0 ≤ A i j) ∧ (A.map Complex.ofReal).charpoly.roots = Λ :=
  Iff.rfl

/-- Characterization of `Matrix.IsNonnegSpectrum`. -/
@[simp, grind =]
theorem isNonnegSpectrum_iff {n : ℕ} (Λ : Multiset ℂ) :
    IsNonnegSpectrum (n := n) Λ ↔
      ∃ A : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, 0 ≤ A i j) ∧ (A.map Complex.ofReal).charpoly.roots = Λ :=
  Iff.rfl

/-- Any nonnegative spectrum of order `n` has cardinality `n`. -/
theorem IsNonnegSpectrum.card_eq {n : ℕ} {Λ : Multiset ℂ} (h : IsNonnegSpectrum (n := n) Λ) :
    Λ.card = n := by
  obtain ⟨A, -, rfl⟩ := h
  rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]

private lemma roots_map_star_of_map_ofReal {p : ℝ[X]} (hp : p ≠ 0) :
    (p.map Complex.ofRealHom).roots.map star = (p.map Complex.ofRealHom).roots := by
  let q : ℂ[X] := p.map Complex.ofRealHom
  have hq0 : q ≠ 0 := fun h ↦ hp (Polynomial.map_injective Complex.ofRealHom
    Complex.ofReal_injective (by simpa [q] using h))
  have hqsplit : q = Polynomial.C q.leadingCoeff *
      (q.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    (IsAlgClosed.splits q).eq_prod_roots
  have hmap_self : q.map (starRingEnd ℂ) = q := by
    rw [Polynomial.map_map]; congr 1; ext x; simp
  have hmap_prod : (q.map (starRingEnd ℂ)).roots = q.roots.map star := by
    conv_lhs => rw [hqsplit]
    have hl0 : (starRingEnd ℂ) q.leadingCoeff ≠ 0 := by
      simp [Polynomial.leadingCoeff_ne_zero.mpr hq0]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    have hprod_eq : (q.roots.map ((Polynomial.map (starRingEnd ℂ)) ∘
        fun a ↦ Polynomial.X - Polynomial.C a)).prod =
        ((q.roots.map star).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.map_map]; congr 1
      exact Multiset.map_congr rfl fun a _ ↦ by simp [RCLike.star_def]
    rw [hprod_eq, Polynomial.roots_C_mul _ hl0, Polynomial.roots_multiset_prod_X_sub_C]
  rw [← hmap_prod, hmap_self]

/-- Every nonnegative spectrum is closed under complex conjugation. -/
theorem IsNonnegSpectrum.map_star {n : ℕ} {Λ : Multiset ℂ} (h : IsNonnegSpectrum (n := n) Λ) :
    Λ.map star = Λ := by
  obtain ⟨A, -, rfl⟩ := h
  rw [charpoly_map_ofReal]
  exact roots_map_star_of_map_ofReal (charpoly_monic A).ne_zero

/-- The sum of eigenvalues in a nonnegative spectrum is real and nonnegative. -/
theorem IsNonnegSpectrum.sum_nonneg {n : ℕ} {Λ : Multiset ℂ} (h : IsNonnegSpectrum (n := n) Λ) :
    0 ≤ Λ.sum.re ∧ Λ.sum.im = 0 := by
  obtain ⟨A, hA, rfl⟩ := h
  have htr : (A.map Complex.ofReal).charpoly.roots.sum = (A.trace : ℂ) := by
    rw [← trace_eq_sum_roots_charpoly]; simp [trace]
  rw [htr, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.sum_nonneg fun i _ ↦ hA i i, rfl⟩

private lemma perronRoot_spec_of_nonneg {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    (perronRoot A : ℂ) ∈ (A.map Complex.ofReal).charpoly.roots ∧
      ∀ z ∈ (A.map Complex.ofReal).charpoly.roots, ‖z‖ ≤ perronRoot A := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  obtain ⟨r, hr0, hspec_r, v, -, hv_ne, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA
  have hρ_eq : perronRoot A = r := by
    rw [perronRoot_def, hspec_r, ENNReal.toReal_ofReal hr0]
  have hvc : (Complex.ofReal ∘ v) ≠ 0 := fun h0 ↦
    hv_ne (funext fun i ↦ Complex.ofReal_injective (congrFun h0 i))
  have hAvc : (A.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ v) = (r : ℂ) • (Complex.ofReal ∘ v) := by
    ext i; simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hAv i)
  have hr_spec : (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨Complex.ofReal ∘ v, hvc, hAvc⟩
  have hr_mem : (perronRoot A : ℂ) ∈ (A.map Complex.ofReal).charpoly.roots := by
    rw [hρ_eq, Polynomial.mem_roots (charpoly_monic _).ne_zero]
    exact mem_spectrum_iff_isRoot_charpoly.mp hr_spec
  refine ⟨hr_mem, fun z hz ↦ ?_⟩
  have hz_spec : z ∈ spectrum ℂ (A.map Complex.ofReal) :=
    mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hz)
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (perronRoot A) := by
    rw [← hρ_eq] at hspec_r
    rw [← hspec_r, spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z hz_spec le_rfl
  rwa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)] at hle

/-- **Perron spectral-radius membership**: for `0 < n`, every nonnegative spectrum `Λ` of order
`n` contains a nonnegative real eigenvalue `ρ` (witnessed by `perronRoot A`) dominating the
modulus of every eigenvalue in `Λ`. -/
theorem IsNonnegSpectrum.exists_perron_mem {n : ℕ} {Λ : Multiset ℂ} (hn : 0 < n)
    (h : IsNonnegSpectrum (n := n) Λ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (ρ : ℂ) ∈ Λ ∧ ∀ z ∈ Λ, ‖z‖ ≤ ρ := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨perronRoot A, perronRoot_nonneg A, perronRoot_spec_of_nonneg hn hA⟩

/-- The empty multiset is a nonnegative spectrum of order `0`. -/
theorem isNonnegSpectrum_zero : IsNonnegSpectrum (n := 0) 0 :=
  ⟨0, fun i _ ↦ isEmptyElim i, by simp⟩

/-- Any nonnegative real singleton `{(c : ℂ)}` is a nonnegative spectrum of order `1`. -/
theorem isNonnegSpectrum_singleton {c : ℝ} (hc : 0 ≤ c) :
    IsNonnegSpectrum (n := 1) {(c : ℂ)} := by
  refine ⟨of fun _ _ ↦ c, fun _ _ ↦ hc, ?_⟩
  have hchar : (of fun _ _ : Fin 1 ↦ (c : ℂ)).charpoly = Polynomial.X - Polynomial.C (c : ℂ) := by
    rw [charpoly, det_fin_one]; simp [charmatrix_apply_eq]
  rw [show ((of fun _ _ : Fin 1 ↦ c).map Complex.ofReal) =
      of fun _ _ : Fin 1 ↦ (c : ℂ) from rfl, hchar, Polynomial.roots_X_sub_C]

/-- The union (multiset sum) of two nonnegative spectra is a nonnegative spectrum. -/
theorem IsNonnegSpectrum.add {n₁ n₂ : ℕ} {Λ₁ Λ₂ : Multiset ℂ}
    (h₁ : IsNonnegSpectrum (n := n₁) Λ₁) (h₂ : IsNonnegSpectrum (n := n₂) Λ₂) :
    IsNonnegSpectrum (n := n₁ + n₂) (Λ₁ + Λ₂) := by
  obtain ⟨A₁, hA₁, rfl⟩ := h₁
  obtain ⟨A₂, hA₂, rfl⟩ := h₂
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let B : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ := (fromBlocks A₁ 0 0 A₂).reindex e e
  refine ⟨B, fun i j ↦ ?_, ?_⟩
  · cases he1 : e.symm i <;> cases he2 : e.symm j <;> simp [B, he1, he2, hA₁, hA₂]
  · have hmap : B.map Complex.ofReal =
        (fromBlocks (A₁.map Complex.ofReal) 0 0 (A₂.map Complex.ofReal)).reindex e e := by
      ext i j; cases he1 : e.symm i <;> cases he2 : e.symm j <;> simp [B, he1, he2]
    rw [hmap, charpoly_reindex, charpoly_fromBlocks_zero₁₂,
      Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero)]

end NonnegSpectrum

/-! ### 3. Johnson / Julio–Marijuán–Pisonero–Soto Constant-Row-Sum Realization -/

section JohnsonTheorem

private lemma perronRoot_eq_of_charpoly_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hchar : A.charpoly = B.charpoly) : perronRoot A = perronRoot B := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedRing (Matrix κ κ ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix κ κ ℂ) := Matrix.linftyOpNormedAlgebra
  have hcharC : (A.map Complex.ofReal).charpoly = (B.map Complex.ofReal).charpoly := by
    rw [charpoly_map_ofReal, charpoly_map_ofReal, hchar]
  have hspec : spectrum ℂ (A.map Complex.ofReal) = spectrum ℂ (B.map Complex.ofReal) := by
    ext z; simp only [mem_spectrum_iff_isRoot_charpoly, hcharC]
  have hrad : spectralRadius ℂ (A.map Complex.ofReal) =
      spectralRadius ℂ (B.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]
  rw [perronRoot_def, perronRoot_def]
  exact congrArg ENNReal.toReal hrad

private lemma perronRoot_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (A : Matrix ι ι ℝ) : perronRoot (A.reindex e e) = perronRoot A := by
  classical
  exact perronRoot_eq_of_charpoly_eq (charpoly_reindex e A)

private lemma perronRoot_fromBlocks_zero₂₁ {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A₁ : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (A₂ : Matrix κ κ ℝ) :
    perronRoot (fromBlocks A₁ C 0 A₂) = max (perronRoot A₁) (perronRoot A₂) := by
  classical
  let _ : NormedRing (Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedRing (Matrix κ κ ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix κ κ ℂ) := Matrix.linftyOpNormedAlgebra
  have hchar : ((fromBlocks A₁ C 0 A₂).map Complex.ofReal).charpoly =
      (A₁.map Complex.ofReal).charpoly * (A₂.map Complex.ofReal).charpoly := by
    rw [charpoly_map_ofReal, charpoly_fromBlocks_zero₂₁, Polynomial.map_mul,
      ← charpoly_map_ofReal, ← charpoly_map_ofReal]
  have hspec : spectrum ℂ ((fromBlocks A₁ C 0 A₂).map Complex.ofReal) =
      spectrum ℂ (A₁.map Complex.ofReal) ∪ spectrum ℂ (A₂.map Complex.ofReal) := by
    ext z; simp [mem_spectrum_iff_isRoot_charpoly, hchar]
  have hrad : spectralRadius ℂ ((fromBlocks A₁ C 0 A₂).map Complex.ofReal) =
      max (spectralRadius ℂ (A₁.map Complex.ofReal))
        (spectralRadius ℂ (A₂.map Complex.ofReal)) := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
      hspec, iSup_union]
  have heq : ENNReal.ofReal (perronRoot (fromBlocks A₁ C 0 A₂)) =
      ENNReal.ofReal (max (perronRoot A₁) (perronRoot A₂)) := by
    rw [spectralRadius_map_ofReal_eq_ofReal_perronRoot, hrad,
      ← spectralRadius_map_ofReal_eq_ofReal_perronRoot A₁,
      ← spectralRadius_map_ofReal_eq_ofReal_perronRoot A₂, ENNReal.ofReal_max]
  exact (ENNReal.ofReal_eq_ofReal_iff (perronRoot_nonneg _)
    (le_max_of_le_left (perronRoot_nonneg A₁))).mp heq

private lemma pow_pos_of_reflTransGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {x y : ι}
    (hxy : Relation.ReflTransGen (fun u v ↦ 0 < A u v) x y) :
    ∃ m : ℕ, 0 < (A ^ m) x y := by
  induction hxy with
  | refl => exact ⟨0, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 1, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (pow_apply_nonneg hA m x l) (hA l c))
      ⟨b, Finset.mem_univ b, mul_pos hm hbc⟩

private lemma exists_proper_closed_subset_of_not_isIrreducible {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) (hnirr : ¬ A.IsIrreducible) :
    ∃ (m₁ m₂ : ℕ) (e : Fin m₁ ⊕ Fin m₂ ≃ Fin n),
      0 < m₁ ∧ 0 < m₂ ∧ m₁ + m₂ = n ∧
        ∀ (i : Fin m₂) (j : Fin m₁), A (e (Sum.inr i)) (e (Sum.inl j)) = 0 := by
  classical
  have hpart : ∃ P : Fin n → Prop,
      (∃ i, P i) ∧ (∃ j, ¬ P j) ∧ ∀ i j, P i → ¬ P j → A i j = 0 := by
    by_cases hzero : ∃ i₀ : Fin n, ∀ j : Fin n, A i₀ j = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      let j₀ : Fin n := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hj₀ : j₀ ≠ i₀ := by
        dsimp [j₀]; split_ifs with h0 <;> intro heq <;> simp [← heq] at h0
      exact ⟨(· = i₀), ⟨i₀, rfl⟩, ⟨j₀, hj₀⟩, fun i j hi _ ↦ hi ▸ hi₀ j⟩
    · push Not at hzero
      rw [isIrreducible_iff_forall_hasAccess hA] at hnirr
      push Not at hnirr
      obtain ⟨i₀, j₀, hno⟩ := hnirr
      obtain ⟨k₀, hk₀⟩ := hzero i₀
      have hk₀_pos : 0 < A i₀ k₀ := lt_of_le_of_ne (hA i₀ k₀) hk₀.symm
      let P : Fin n → Prop := fun x ↦ Relation.ReflTransGen (fun u v ↦ 0 < A u v) k₀ x
      refine ⟨P, ⟨k₀, Relation.ReflTransGen.refl⟩, ⟨j₀, fun hkj ↦ hno ?_⟩, fun i j hi hj ↦ ?_⟩
      · obtain ⟨m, hm⟩ := pow_pos_of_reflTransGen hA hkj
        refine ⟨m + 1, by omega, ?_⟩
        rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hA i₀ l) (pow_apply_nonneg hA m l j₀))
          ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀_pos hm⟩
      · exact le_antisymm (le_of_not_gt fun hpos ↦ hj (Relation.ReflTransGen.tail hi hpos))
          (hA i j)
  obtain ⟨P, ⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩, hclosed⟩ := hpart
  let m₁ := Fintype.card {x : Fin n // ¬ P x}
  let m₂ := Fintype.card {x : Fin n // P x}
  let e : Fin m₁ ⊕ Fin m₂ ≃ Fin n :=
    ((Fintype.equivFin _).symm.sumCongr (Fintype.equivFin _).symm).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl P))
  have hsum : m₁ + m₂ = n := by
    simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e
  exact ⟨m₁, m₂, e, Fintype.card_pos_iff.mpr ⟨⟨j₁, hj₁⟩⟩,
    Fintype.card_pos_iff.mpr ⟨⟨i₁, hi₁⟩⟩, hsum, fun i j ↦ hclosed _ _
      ((Fintype.equivFin {x : Fin n // P x}).symm i).property
      ((Fintype.equivFin {x : Fin n // ¬ P x}).symm j).property⟩

private lemma exists_constRowSum_of_block_pair {n m₁ m₂ : ℕ} (hm₂ : 0 < m₂)
    (hsum : m₁ + m₂ = n) (B₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (B₂ : Matrix (Fin m₂) (Fin m₂) ℝ) {ρ₁ ρ₂ : ℝ} (hB₁nn : ∀ i j, 0 ≤ B₁ i j)
    (hB₂nn : ∀ i j, 0 ≤ B₂ i j) (hB₁row : IsConstRowSum B₁ ρ₁)
    (hB₂row : IsConstRowSum B₂ ρ₂) (hle : ρ₁ ≤ ρ₂) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ B i j) ∧ IsConstRowSum B ρ₂ ∧ B.charpoly = B₁.charpoly * B₂.charpoly := by
  let D : Matrix (Fin m₁) (Fin m₂) ℝ := fun _ _ ↦ (ρ₂ - ρ₁) / (m₂ : ℝ)
  let Bblk : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ := fromBlocks B₁ D 0 B₂
  let e : Fin m₁ ⊕ Fin m₂ ≃ Fin n := finSumFinEquiv.trans (finCongr hsum)
  have hm₂_ne : (m₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂.ne'
  have hBblknn : ∀ i j, 0 ≤ Bblk i j := by
    rintro (i | i) (j | j)
    · exact hB₁nn i j
    · exact div_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg m₂)
    · simp [Bblk]
    · exact hB₂nn i j
  have hDrow : ∀ i : Fin m₁, ∑ j : Fin m₂, D i j = ρ₂ - ρ₁ := fun i ↦ by
    simp only [D, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm₂_ne]
  have hBblkrow : IsConstRowSum Bblk ρ₂ :=
    IsConstRowSum.fromBlocks hB₁row hDrow (fun _ ↦ by simp) hB₂row (add_sub_cancel ρ₁ ρ₂)
      (zero_add ρ₂)
  refine ⟨Bblk.reindex e e, fun i j ↦ hBblknn _ _,
    (isConstRowSum_reindex_iff e Bblk ρ₂).mpr hBblkrow, ?_⟩
  rw [charpoly_reindex, charpoly_fromBlocks_zero₂₁]

/-- **Johnson / Julio–Marijuán–Pisonero–Soto theorem**: every entrywise nonnegative `n × n` real
matrix `A` has the same characteristic polynomial (hence the same complex eigenvalues with
multiplicities) as an entrywise nonnegative matrix `B` with constant row sum `perronRoot A`. -/
theorem exists_isConstRowSum_charpoly_eq_of_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ B i j) ∧ IsConstRowSum B (perronRoot A) ∧ B.charpoly = A.charpoly := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · obtain rfl : n = 0 := by omega
      exact ⟨A, hA, fun i ↦ Fin.elim0 i, rfl⟩
    · refine ⟨A, hA, ?_, rfl⟩
      have hrow : IsConstRowSum A (A 0 0) := fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; simp
      rwa [hrow.perronRoot_eq hA]
    · by_cases hirr : A.IsIrreducible
      · have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        obtain ⟨r, hr, v, hv, hAv⟩ := hirr.exists_mulVec_eq_smul
        have hρ : perronRoot A = r := perronRoot_eq_of_isIrreducible_mulVec hirr hr.le hv hAv
        let Dinv : Matrix (Fin n) (Fin n) ℝ := diagonal fun i ↦ (v i)⁻¹
        let D : Matrix (Fin n) (Fin n) ℝ := diagonal v
        let B : Matrix (Fin n) (Fin n) ℝ := Dinv * A * D
        have hBnn : ∀ i j, 0 ≤ B i j := fun i j ↦ by
          simp only [B, Dinv, D, diagonal_mul, mul_diagonal]
          exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hv i).le) (hA i j)) (hv j).le
        have hBrow : IsConstRowSum B (perronRoot A) := fun i ↦ by
          have hrow_i : ∑ j, A i j * v j = r * v i := by
            simpa [mulVec, dotProduct] using congrFun hAv i
          calc ∑ j, B i j = ∑ j, (v i)⁻¹ * (A i j * v j) :=
              Finset.sum_congr rfl fun j _ ↦ by simp [B, Dinv, D, mul_assoc]
            _ = (v i)⁻¹ * ∑ j, A i j * v j := (Finset.mul_sum _ _ _).symm
            _ = perronRoot A := by
                rw [hrow_i, hρ, mul_left_comm, inv_mul_cancel₀ (hv i).ne', mul_one]
        have hDinvD : D * Dinv = 1 := by
          rw [diagonal_mul_diagonal]
          exact (congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (hv i).ne')).trans diagonal_one
        have hBchar : B.charpoly = A.charpoly := by
          rw [charpoly_mul_comm, ← Matrix.mul_assoc, hDinvD, Matrix.one_mul]
        exact ⟨B, hBnn, hBrow, hBchar⟩
      · obtain ⟨m₁, m₂, e, hm₁, hm₂, hsum, hzero⟩ :=
          exists_proper_closed_subset_of_not_isIrreducible hn2 hA hirr
        let M := A.reindex e.symm e.symm
        let A₁ := M.toBlocks₁₁; let C := M.toBlocks₁₂; let A₂ := M.toBlocks₂₂
        have hM_eq : M = fromBlocks A₁ C 0 A₂ := by
          ext (i | i) (j | j) <;> try rfl
          simpa [M] using hzero i j
        obtain ⟨B₁, hB₁nn, hB₁row, hB₁char⟩ := ih m₁ (by omega) A₁ (fun i j ↦ hA _ _)
        obtain ⟨B₂, hB₂nn, hB₂row, hB₂char⟩ := ih m₂ (by omega) A₂ (fun i j ↦ hA _ _)
        have hAchar : A.charpoly = A₁.charpoly * A₂.charpoly := by
          rw [← charpoly_reindex e.symm A]
          change M.charpoly = A₁.charpoly * A₂.charpoly
          rw [hM_eq, charpoly_fromBlocks_zero₂₁]
        have hAρ : perronRoot A = max (perronRoot A₁) (perronRoot A₂) := by
          rw [← perronRoot_reindex e.symm A]
          change perronRoot M = max (perronRoot A₁) (perronRoot A₂)
          rw [hM_eq, perronRoot_fromBlocks_zero₂₁]
        rw [hAρ, hAchar]
        rcases le_total (perronRoot A₁) (perronRoot A₂) with hle | hle
        · obtain ⟨B, hBnn, hBrow, hBchar⟩ :=
            exists_constRowSum_of_block_pair hm₂ hsum B₁ B₂ hB₁nn hB₂nn hB₁row hB₂row hle
          rw [max_eq_right hle]; rw [hB₁char, hB₂char] at hBchar
          exact ⟨B, hBnn, hBrow, hBchar⟩
        · have hsum' : m₂ + m₁ = n := by omega
          obtain ⟨B, hBnn, hBrow, hBchar⟩ :=
            exists_constRowSum_of_block_pair hm₁ hsum' B₂ B₁ hB₂nn hB₁nn hB₂row hB₁row hle
          rw [max_eq_left hle]; rw [hB₁char, hB₂char, mul_comm] at hBchar
          exact ⟨B, hBnn, hBrow, hBchar⟩

/-- Every nonnegative spectrum of positive order `n` is realized by an entrywise nonnegative
matrix with constant row sum equal to its Perron root. -/
theorem IsNonnegSpectrum.exists_isConstRowSum {n : ℕ} {Λ : Multiset ℂ} (hn : 0 < n)
    (h : IsNonnegSpectrum (n := n) Λ) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, ∃ ρ : ℝ,
      0 ≤ ρ ∧ (∀ i j, 0 ≤ B i j) ∧ IsConstRowSum B ρ ∧
        (B.map Complex.ofReal).charpoly.roots = Λ ∧ ∀ z ∈ Λ, ‖z‖ ≤ ρ := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨B, hBnn, hBrow, hBchar⟩ := exists_isConstRowSum_charpoly_eq_of_nonneg A hA
  have hBcharC : (B.map Complex.ofReal).charpoly = (A.map Complex.ofReal).charpoly := by
    rw [charpoly_map_ofReal, charpoly_map_ofReal, hBchar]
  obtain ⟨-, hdom⟩ := perronRoot_spec_of_nonneg hn hA
  exact ⟨B, perronRoot A, perronRoot_nonneg A, hBnn, hBrow, by rw [hBcharC], hdom⟩

end JohnsonTheorem

/-! ### 4. SJC Lemma and Diagonal Realizability Equivalence -/

section SJCLemma

private lemma perronRoot_eq_of_charpoly_roots_cons {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} {S : Multiset ℂ} (hβ : 0 ≤ β)
    (hdom : ∀ z ∈ S, ‖z‖ ≤ β) (hroots : (A.map Complex.ofReal).charpoly.roots = (β : ℂ) ::ₘ S) :
    perronRoot A = β := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have hspec : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal β := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
    · have hz_roots : z ∈ (A.map Complex.ofReal).charpoly.roots := by
        rw [Polynomial.mem_roots (charpoly_monic _).ne_zero]
        exact mem_spectrum_iff_isRoot_charpoly.mp hz
      rw [hroots, Multiset.mem_cons] at hz_roots
      rw [← ofReal_norm]
      rcases hz_roots with rfl | hzS
      · simp [Complex.norm_real, Real.norm_of_nonneg hβ]
      · exact ENNReal.ofReal_le_ofReal (hdom z hzS)
    · have hβ_spec : (β : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) :=
        mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots
          (by rw [hroots]; exact Multiset.mem_cons_self _ _))
      refine le_iSup₂_of_le (β : ℂ) hβ_spec ?_
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hβ]
  rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hβ]

private lemma nonneg_neg_sum_re_of_dom {S : Multiset ℂ} (hdom : ∀ z ∈ S, ‖z‖ ≤ -S.sum.re) :
    0 ≤ -S.sum.re := by
  by_cases hS : S = 0
  · simp [hS]
  · obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hS
    exact (norm_nonneg z).trans (hdom z hz)

private lemma trace_eq_real_sum_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.trace : ℂ) = (A.map Complex.ofReal).charpoly.roots.sum := by
  rw [← trace_eq_sum_roots_charpoly]; simp [trace]

/-- **Soto–Julio–Collao (SJC) Lemma**: if `(((-S.sum.re : ℂ)) ::ₘ S)` is a nonnegative spectrum
of order `n` with `‖z‖ ≤ -S.sum.re` for every `z ∈ S`, then every nonnegative diagonal vector
`ω : Fin n → ℝ` summing to `lam₁ + S.sum.re` is realized as the diagonal of an entrywise
nonnegative matrix `A` with `ω j ≤ A i j` for all `i, j` and spectrum `(lam₁ : ℂ) ::ₘ S`. -/
theorem exists_nonneg_diag_and_col_ge_of_nonnegSpectrum {n : ℕ} {S : Multiset ℂ}
    {lam₁ : ℝ} {ω : Fin n → ℝ}
    (hS : IsNonnegSpectrum (n := n) ((-S.sum.re : ℂ) ::ₘ S))
    (hdom : ∀ z ∈ S, ‖z‖ ≤ -S.sum.re)
    (hω_nonneg : ∀ i, 0 ≤ ω i) (hω_sum : ∑ i, ω i = lam₁ + S.sum.re) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, ω j ≤ A i j) ∧ (∀ i, A i i = ω i) ∧
        (A.map Complex.ofReal).charpoly.roots = (lam₁ : ℂ) ::ₘ S := by
  have hcard : S.card + 1 = n := by simpa using hS.card_eq
  have hn : 0 < n := by omega
  have hβ : 0 ≤ -S.sum.re := nonneg_neg_sum_re_of_dom hdom
  obtain ⟨A₀, hA₀, hA₀roots⟩ := hS
  have hA₀roots' : (A₀.map Complex.ofReal).charpoly.roots = ((-S.sum.re : ℝ) : ℂ) ::ₘ S := by
    simpa using hA₀roots
  have hρ : perronRoot A₀ = -S.sum.re :=
    perronRoot_eq_of_charpoly_roots_cons hβ hdom hA₀roots'
  obtain ⟨B, hBnn, hBrow, hBchar⟩ := exists_isConstRowSum_charpoly_eq_of_nonneg A₀ hA₀
  rw [hρ] at hBrow
  have hBroots : (B.map Complex.ofReal).charpoly.roots = ((-S.sum.re : ℝ) : ℂ) ::ₘ S := by
    rw [charpoly_map_ofReal, hBchar, ← charpoly_map_ofReal, hA₀roots']
  have hBtrace : B.trace = 0 := by
    have htr := trace_eq_real_sum_roots B
    rw [hBroots, Multiset.sum_cons] at htr
    simpa using congrArg Complex.re htr
  have hBdiag : ∀ i : Fin n, B i i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hBnn j j).mp (by simpa [trace] using hBtrace)
      i (Finset.mem_univ i)
  let v : Fin n → ℝ := fun _ ↦ 1
  have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hn⟩)
  have hroots := brauer_charpoly_roots_map_ofReal_eq_cons B v (-S.sum.re) ω hv_ne
    hBrow.mulVec_one hBroots
  have hvω : ((-S.sum.re + v ⬝ᵥ ω : ℝ) : ℂ) = (lam₁ : ℂ) :=
    congrArg Complex.ofReal (by simp only [v, dotProduct, one_mul, hω_sum]; ring)
  rw [← Complex.ofReal_add, hvω] at hroots
  refine ⟨B + vecMulVec v ω, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, hroots⟩
  · simpa [vecMulVec_apply, v] using add_nonneg (hBnn i j) (hω_nonneg j)
  · simpa [vecMulVec_apply, v] using add_le_add (hBnn i j) (le_refl (ω j))
  · simp [vecMulVec_apply, v, hBdiag i]

/-- **Exact diagonal realizability equivalence under the SJC hypotheses**: a diagonal vector
`ω : Fin n → ℝ` is the diagonal of an entrywise nonnegative matrix with spectrum `(lam₁ : ℂ) ::ₘ S`
if and only if `∀ i, 0 ≤ ω i` and `∑ i, ω i = lam₁ + S.sum.re`. -/
theorem isRealizableWithDiag_iff {n : ℕ} {S : Multiset ℂ} {lam₁ : ℝ} {ω : Fin n → ℝ}
    (hS : IsNonnegSpectrum (n := n) ((-S.sum.re : ℂ) ::ₘ S))
    (hdom : ∀ z ∈ S, ‖z‖ ≤ -S.sum.re) :
    (∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = ω i) ∧
        (A.map Complex.ofReal).charpoly.roots = (lam₁ : ℂ) ::ₘ S) ↔
      (∀ i, 0 ≤ ω i) ∧ ∑ i, ω i = lam₁ + S.sum.re := by
  constructor
  · rintro ⟨A, hAnn, hAdiag, hAroots⟩
    refine ⟨fun i ↦ hAdiag i ▸ hAnn i i, ?_⟩
    have htr := trace_eq_real_sum_roots A
    rw [hAroots, Multiset.sum_cons] at htr
    simpa [trace, hAdiag] using congrArg Complex.re htr
  · rintro ⟨hωnn, hωsum⟩
    obtain ⟨A, hAnn, -, hAdiag, hAroots⟩ :=
      exists_nonneg_diag_and_col_ge_of_nonnegSpectrum hS hdom hωnn hωsum
    exact ⟨A, hAnn, hAdiag, hAroots⟩

/-- Strengthened diagonal realizability equivalence additionally guaranteeing `ω j ≤ A i j`. -/
theorem isRealizableWithDiag_col_ge_iff {n : ℕ} {S : Multiset ℂ} {lam₁ : ℝ} {ω : Fin n → ℝ}
    (hS : IsNonnegSpectrum (n := n) ((-S.sum.re : ℂ) ::ₘ S))
    (hdom : ∀ z ∈ S, ‖z‖ ≤ -S.sum.re) :
    (∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, ω j ≤ A i j) ∧ (∀ i, A i i = ω i) ∧
        (A.map Complex.ofReal).charpoly.roots = (lam₁ : ℂ) ::ₘ S) ↔
      (∀ i, 0 ≤ ω i) ∧ ∑ i, ω i = lam₁ + S.sum.re := by
  constructor
  · rintro ⟨A, hAnn, -, hAdiag, hAroots⟩
    exact (isRealizableWithDiag_iff hS hdom).mp ⟨A, hAnn, hAdiag, hAroots⟩
  · rintro ⟨hωnn, hωsum⟩
    obtain ⟨A, hAnn, hAge, hAdiag, hAroots⟩ :=
      exists_nonneg_diag_and_col_ge_of_nonnegSpectrum hS hdom hωnn hωsum
    exact ⟨A, hAnn, hAge, hAdiag, hAroots⟩

end SJCLemma

/-! ### 5. Concrete `Fin 3` Johnson and SJC Witnesses -/

section Witnesses

private lemma charpoly_fin_three_eq {K : Type*} [CommRing K] (A : Matrix (Fin 3) (Fin 3) K) :
    A.charpoly =
      (Polynomial.X - Polynomial.C (A 0 0)) *
        ((Polynomial.X - Polynomial.C (A 1 1)) * (Polynomial.X - Polynomial.C (A 2 2)) -
          Polynomial.C (A 1 2 * A 2 1)) -
      Polynomial.C (A 0 1) *
        (Polynomial.C (A 1 0) * (Polynomial.X - Polynomial.C (A 2 2)) +
          Polynomial.C (A 1 2 * A 2 0)) -
      Polynomial.C (A 0 2) *
        (Polynomial.C (A 1 0 * A 2 1) +
          Polynomial.C (A 2 0) * (Polynomial.X - Polynomial.C (A 1 1))) := by
  rw [charpoly, det_fin_three]
  simp only [charmatrix_apply_eq, charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1), map_mul]
  ring


/-- **Concrete `Fin 3` witness for the Johnson / Julio–Marijuán–Pisonero–Soto theorem**:
the reducible matrix `A = [[2, 1, 3], [1, 2, 3], [0, 0, 1]]` has unequal row sums `(6, 6, 1)`
and `perronRoot A = 3`, while `B = [[1, 1, 1], [0, 2, 1], [0, 1, 2]]` is nonnegative with
`IsConstRowSum B 3` and `B.charpoly = A.charpoly = (X - 1)^2 * (X - 3)`. -/
theorem johnson_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := of ![![2, 1, 3], ![1, 2, 3], ![0, 0, 1]]
    let B : Matrix (Fin 3) (Fin 3) ℝ := of ![![1, 1, 1], ![0, 2, 1], ![0, 1, 2]]
    (∀ i j, 0 ≤ A i j) ∧ (¬ ∃ α : ℝ, IsConstRowSum A α) ∧
      perronRoot A = 3 ∧ (∀ i j, 0 ≤ B i j) ∧ IsConstRowSum B 3 ∧
        B.charpoly = A.charpoly := by
  intro A B
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [B]
  have hnot : ¬ ∃ α : ℝ, IsConstRowSum A α := by
    rintro ⟨α, hα⟩
    have h0 := hα 0; have h2 := hα 2; simp [A, Fin.sum_univ_three] at h0 h2; linarith
  have hBrow : IsConstRowSum B 3 := fun i ↦ by
    fin_cases i <;> simp [B, Fin.sum_univ_three] <;> norm_num
  have hAchar : A.charpoly =
      (Polynomial.X - Polynomial.C 1) ^ 2 * (Polynomial.X - Polynomial.C 3) := by
    rw [charpoly_fin_three_eq]; simp [A, map_ofNat]; ring
  have hBchar : B.charpoly =
      (Polynomial.X - Polynomial.C 1) ^ 2 * (Polynomial.X - Polynomial.C 3) := by
    rw [charpoly_fin_three_eq]; simp [B, map_ofNat]; ring
  have hchar : B.charpoly = A.charpoly := hBchar.trans hAchar.symm
  have hρ : perronRoot A = 3 := by
    rw [← perronRoot_eq_of_charpoly_eq hchar]; exact hBrow.perronRoot_eq hBnn
  exact ⟨hAnn, hnot, hρ, hBnn, hBrow, hchar⟩


/-- **Sharpness counterexample for `0 ≤ ω i` in the SJC Lemma (`Fin 3`)**: for `S = {-1, -1}`,
`β = 2`, `lam₁ = 3`, and `ω = ![2, 0, -1]`, every hypothesis of
`Matrix.exists_nonneg_diag_and_col_ge_of_nonnegSpectrum` except `∀ i, 0 ≤ ω i` holds, yet no
entrywise nonnegative matrix `A : Matrix (Fin 3) (Fin 3) ℝ` can realize diagonal `ω`. -/
theorem sjc_sharpness_omega_nonneg_counterexample :
    let S : Multiset ℂ := {(-1 : ℂ), -1}
    let ω : Fin 3 → ℝ := ![2, 0, -1]
    IsNonnegSpectrum (n := 3) ((-S.sum.re : ℂ) ::ₘ S) ∧
      (∀ z ∈ S, ‖z‖ ≤ -S.sum.re) ∧ -S.sum.re ≤ (3 : ℝ) ∧
      ∑ i, ω i = (3 : ℝ) + S.sum.re ∧ (∃ i, ω i < 0) ∧
      ¬ ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = ω i) ∧
          (A.map Complex.ofReal).charpoly.roots = (3 : ℂ) ::ₘ S := by
  intro S ω
  have hSre : -S.sum.re = 2 := by simp [S]; norm_num
  have hSreC : (-S.sum.re : ℂ) = 2 := by exact_mod_cast hSre
  have hspec : IsNonnegSpectrum (n := 3) ((-S.sum.re : ℂ) ::ₘ S) := by
    let B : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦ if i = j then 0 else 1
    refine ⟨B, fun i j ↦ by dsimp [B]; split_ifs <;> norm_num, ?_⟩
    have hBchar : B.charpoly =
        (Polynomial.X - Polynomial.C 2) * (Polynomial.X + Polynomial.C 1) ^ 2 := by
      rw [charpoly_fin_three_eq]; simp [B, map_ofNat]; ring
    rw [hSreC, charpoly_map_ofReal, hBchar]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    have hm : (Polynomial.X - Polynomial.C (2 : ℂ)) *
        (Polynomial.X + Polynomial.C (1 : ℂ)) ^ 2 ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero 2 fun h0 ↦ by
        have := congrArg (Polynomial.eval 0) h0; simp at this)
    rw [Polynomial.roots_mul hm, Polynomial.roots_X_sub_C, Polynomial.roots_pow,
      show (Polynomial.X + Polynomial.C (1 : ℂ)) = Polynomial.X - Polynomial.C (-1) by
        simp [sub_eq_add_neg],
      Polynomial.roots_X_sub_C, two_nsmul]
    simp only [S, Multiset.insert_eq_cons, Multiset.singleton_add]
  have hdom : ∀ z ∈ S, ‖z‖ ≤ -S.sum.re := fun z hz ↦ by
    rw [hSre]
    simp only [S, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> norm_num
  have hsum : ∑ i, ω i = (3 : ℝ) + S.sum.re := by
    have : S.sum.re = -2 := by simp [S]; norm_num
    rw [this, Fin.sum_univ_three]; norm_num [ω]
  refine ⟨hspec, hdom, by linarith, hsum, ⟨2, by norm_num [ω]⟩, ?_⟩
  rintro ⟨A, hAnn, hAdiag, -⟩
  have h22 : 0 ≤ A 2 2 := hAnn 2 2
  rw [hAdiag 2] at h22
  norm_num [ω] at h22


end Witnesses

end Matrix
