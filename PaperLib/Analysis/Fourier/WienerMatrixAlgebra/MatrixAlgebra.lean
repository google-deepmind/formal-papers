/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.WienerMatrixAlgebra.BochnerPhillips
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Baskakov--Sjöstrand Wiener Matrix Algebra on $\ell^2(\mathbb{Z})$

This module develops the Baskakov--Sjöstrand Wiener matrix algebra $W(\mathbb{Z})$ of bi-infinite
complex matrices `A : ℤ → ℤ → ℂ` admitting an absolutely summable Toeplitz majorant
(`WienerMatrix.IsWienerMatrix`), its bounded Hilbert-space operator representation
`IsWienerMatrix.toL2CLM` on $\ell^2(\mathbb{Z}, \mathbb{C})$, the spectral-invariance /
inverse-closedness theorem `IsWienerMatrix.inv_of_isUnit` (proved via Bochner--Phillips inversion
for $A(\mathbb{T}, \mathcal{B}(\ell^2(\mathbb{Z})))$), $\ell^\infty(\mathbb{Z})$ injectivity
`IsWienerMatrix.eq_zero_of_mul_ellInfty_eq_zero`, the Hilbert-space coercivity criterion
`IsWienerMatrix.isUnit_toL2CLM_of_coercive`, and positive/negative tridiagonal witnesses.

## Main declarations

* `WienerMatrix.IsWienerMatrix`, `WienerMatrix.wOne`, `WienerMatrix.wMul`,
  `WienerMatrix.wConjTranspose`: Wiener matrix class and unital $\star$-algebra operations.
* `WienerMatrix.IsWienerMatrix.toL2CLM`, `WienerMatrix.IsWienerMatrix.toL2CLM_apply`,
  `WienerMatrix.IsWienerMatrix.toL2CLM_inner_single`,
  `WienerMatrix.IsWienerMatrix.toL2CLM_mul`,
  `WienerMatrix.IsWienerMatrix.toL2CLM_conjTranspose`: bounded action on $\ell^2(\mathbb{Z})$
  via Schur's test.
* `WienerMatrix.IsWienerMatrix.isUnit_toL2CLM_of_coercive`:
  invertibility from uniform Hilbert-space coercivity.
* `WienerMatrix.IsWienerMatrix.inv_of_isUnit`: Baskakov--Sjöstrand inverse-closedness theorem.
* `WienerMatrix.IsWienerMatrix.eq_zero_of_mul_ellInfty_eq_zero`: $\ell^\infty(\mathbb{Z})$
  injectivity from $\ell^2(\mathbb{Z})$ invertibility.
* `WienerMatrix.posTridiagMatrix`, `WienerMatrix.isUnit_posTridiagMatrix`,
  `WienerMatrix.negLaplacianMatrix`, `WienerMatrix.not_isUnit_negLaplacianMatrix`: separating
  tridiagonal witnesses.

## References

* Alexander Ulanovskii, Ilya Zlotnikov, *Periodic Non-uniqueness Sets for Shift-invariant Spaces
  and Parity-Based Obstructions to the Frame Property for Gabor Systems*, arXiv:2606.31450
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace WienerMatrix

/-- The complex sequence Hilbert space $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
abbrev Ell2 : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-! ### Wiener matrix algebra $W(\mathbb{Z})$ -/

/-- A bi-infinite complex matrix `A : ℤ → ℤ → ℂ` belongs to the Baskakov--Sjöstrand Wiener
matrix algebra $W(\mathbb{Z})$ if it is dominated entrywise by a nonnegative summable Toeplitz
majorant `d : ℤ → ℝ`, i.e., `‖A i j‖ ≤ d (i - j)` for all `i, j : ℤ`. -/
def IsWienerMatrix (A : ℤ → ℤ → ℂ) : Prop :=
  ∃ d : ℤ → ℝ, (∀ k : ℤ, 0 ≤ d k) ∧ Summable d ∧ ∀ i j : ℤ, ‖A i j‖ ≤ d (i - j)

/-- Definitional equation for `WienerMatrix.IsWienerMatrix`. -/
theorem isWienerMatrix_def (A : ℤ → ℤ → ℂ) :
    IsWienerMatrix A =
      (∃ d : ℤ → ℝ, (∀ k : ℤ, 0 ≤ d k) ∧ Summable d ∧ ∀ i j : ℤ, ‖A i j‖ ≤ d (i - j)) := (rfl)

/-- Characterization of `WienerMatrix.IsWienerMatrix`. -/
@[simp, grind =]
theorem isWienerMatrix_iff {A : ℤ → ℤ → ℂ} :
    IsWienerMatrix A ↔
      ∃ d : ℤ → ℝ, (∀ k : ℤ, 0 ≤ d k) ∧ Summable d ∧ ∀ i j : ℤ, ‖A i j‖ ≤ d (i - j) := Iff.rfl

/-- Identity matrix on `ℤ × ℤ`. -/
def wOne : ℤ → ℤ → ℂ := fun i j ↦ if i = j then 1 else 0

/-- Formal matrix product on `ℤ × ℤ`. -/
def wMul (A B : ℤ → ℤ → ℂ) : ℤ → ℤ → ℂ := fun i j ↦ ∑' k : ℤ, A i k * B k j

/-- Conjugate transpose of a matrix on `ℤ × ℤ`. -/
def wConjTranspose (A : ℤ → ℤ → ℂ) : ℤ → ℤ → ℂ := fun i j ↦ star (A j i)

theorem wOne_def : wOne = fun i j : ℤ ↦ if i = j then (1 : ℂ) else 0 := (rfl)

theorem wMul_def (A B : ℤ → ℤ → ℂ) : wMul A B = fun i j ↦ ∑' k : ℤ, A i k * B k j := (rfl)

theorem wConjTranspose_def (A : ℤ → ℤ → ℂ) : wConjTranspose A = fun i j ↦ star (A j i) := (rfl)

@[simp, grind =] theorem wOne_apply (i j : ℤ) : wOne i j = if i = j then 1 else 0 := (rfl)

@[simp, grind =] theorem wMul_apply (A B : ℤ → ℤ → ℂ) (i j : ℤ) :
    wMul A B i j = ∑' k : ℤ, A i k * B k j := (rfl)

@[simp, grind =] theorem wConjTranspose_apply (A : ℤ → ℤ → ℂ) (i j : ℤ) :
    wConjTranspose A i j = star (A j i) := (rfl)

theorem isWienerMatrix_zero : IsWienerMatrix (0 : ℤ → ℤ → ℂ) :=
  ⟨0, fun _ ↦ le_rfl, summable_zero, fun _ _ ↦ by simp⟩

theorem isWienerMatrix_one : IsWienerMatrix wOne := by
  refine ⟨fun k ↦ if k = 0 then 1 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num,
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable, fun i j ↦ ?_⟩
  by_cases h : i = j
  · subst h; simp
  · simp [h, sub_ne_zero.2 h]

theorem IsWienerMatrix.add {A B : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A) (hB : IsWienerMatrix B) :
    IsWienerMatrix (A + B) := by
  rcases hA with ⟨d₁, hd₁0, hd₁s, hd₁⟩; rcases hB with ⟨d₂, hd₂0, hd₂s, hd₂⟩
  exact ⟨d₁ + d₂, fun k ↦ add_nonneg (hd₁0 k) (hd₂0 k), hd₁s.add hd₂s, fun i j ↦
    (norm_add_le (A i j) (B i j)).trans (add_le_add (hd₁ i j) (hd₂ i j))⟩

theorem IsWienerMatrix.neg {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A) : IsWienerMatrix (-A) := by
  rcases hA with ⟨d, hd0, hds, hd⟩
  exact ⟨d, hd0, hds, fun i j ↦ by simpa using hd i j⟩

theorem IsWienerMatrix.sub {A B : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A) (hB : IsWienerMatrix B) :
    IsWienerMatrix (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

theorem IsWienerMatrix.smul {A : ℤ → ℤ → ℂ} (c : ℂ) (hA : IsWienerMatrix A) :
    IsWienerMatrix (c • A) := by
  rcases hA with ⟨d, hd0, hds, hd⟩
  refine ⟨fun k ↦ ‖c‖ * d k, fun k ↦ mul_nonneg (norm_nonneg _) (hd0 k), hds.mul_left _,
    fun i j ↦ ?_⟩
  simpa [norm_mul] using mul_le_mul_of_nonneg_left (hd i j) (norm_nonneg c)

theorem IsWienerMatrix.conjTranspose {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A) :
    IsWienerMatrix (wConjTranspose A) := by
  rcases hA with ⟨d, hd0, hds, hd⟩
  refine ⟨fun k ↦ d (-k), fun k ↦ hd0 (-k), (Equiv.neg ℤ).summable_iff.2 hds, fun i j ↦ ?_⟩
  simpa [wConjTranspose_apply, neg_sub] using hd j i

theorem IsWienerMatrix.bounded_entry {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i j : ℤ, ‖A i j‖ ≤ M := by
  rcases hA with ⟨d, hd0, hds, hd⟩
  exact ⟨∑' k : ℤ, d k, tsum_nonneg hd0, fun i j ↦
    (hd i j).trans (hds.le_tsum (i - j) fun k _ ↦ hd0 k)⟩

theorem IsWienerMatrix.summable_row {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A) (i : ℤ) :
    Summable fun j : ℤ ↦ ‖A i j‖ := by
  rcases hA with ⟨d, hd0, hds, hd⟩
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hd i j)
    ((Equiv.subLeft i).summable_iff.2 hds)

theorem IsWienerMatrix.summable_col {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A) (j : ℤ) :
    Summable fun i : ℤ ↦ ‖A i j‖ := by
  rcases hA with ⟨d, hd0, hds, hd⟩
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ hd i j)
    ((Equiv.subRight j).summable_iff.2 hds)

theorem IsWienerMatrix.summable_mul {A B : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A)
    (hB : IsWienerMatrix B) (i j : ℤ) : Summable fun k : ℤ ↦ A i k * B k j := by
  obtain ⟨M, _, hM⟩ := hB.bounded_entry
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((hA.summable_row i).mul_right M)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hM k j) (norm_nonneg _))

theorem IsWienerMatrix.mul {A B : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A) (hB : IsWienerMatrix B) :
    IsWienerMatrix (wMul A B) := by
  rcases hA with ⟨d₁, hd₁0, hd₁s, hd₁⟩; rcases hB with ⟨d₂, hd₂0, hd₂s, hd₂⟩
  let d : ℤ → ℝ := fun m ↦ ∑' r : ℤ, d₁ r * d₂ (m - r)
  have hsum_d : Summable d :=
    (DiscreteConvolution.hasSum_tsum_mul_sub hd₁s.norm hd₂s.norm).summable
  refine ⟨d, fun m ↦ tsum_nonneg fun r ↦ mul_nonneg (hd₁0 r) (hd₂0 _), hsum_d, fun i j ↦ ?_⟩
  have hterm (k : ℤ) : ‖A i k * B k j‖ ≤ d₁ (i - k) * d₂ (k - j) :=
    (norm_mul_le _ _).trans (mul_le_mul (hd₁ i k) (hd₂ k j) (norm_nonneg _) (hd₁0 _))
  have hre : (∑' k : ℤ, d₁ (i - k) * d₂ (k - j)) = d (i - j) := by
    have h1 := (Equiv.subLeft i).tsum_eq (fun r : ℤ ↦ d₁ r * d₂ ((i - j) - r))
    have heq : (fun k : ℤ ↦ d₁ (i - k) * d₂ (k - j)) =
        fun k : ℤ ↦ d₁ (i - k) * d₂ ((i - j) - (i - k)) := by
      ext k; congr 2; ring
    rw [heq]; exact h1
  have hsumm0 : Summable fun r : ℤ ↦ d₁ r * d₂ ((i - j) - r) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (hd₁0 _) (hd₂0 _))
      (fun r ↦ mul_le_mul_of_nonneg_left (hd₂s.le_tsum _ fun _ _ ↦ hd₂0 _) (hd₁0 r))
      (hd₁s.mul_right (∑' s, d₂ s))
  have hsumm : Summable fun k : ℤ ↦ d₁ (i - k) * d₂ (k - j) := by
    refine ((Equiv.subLeft i).summable_iff.2 hsumm0).congr fun k ↦ ?_
    change d₁ (i - k) * d₂ ((i - j) - (i - k)) = d₁ (i - k) * d₂ (k - j)
    congr 2; ring
  have hnorm_sum : Summable fun k : ℤ ↦ ‖A i k * B k j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsumm
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans <|
    (Summable.tsum_le_tsum hterm hnorm_sum hsumm).trans_eq hre

/-! ### Bounded action on $\ell^2(\mathbb{Z})$ via Schur's test -/

private theorem hasSum_norm_sq_ell2 (u : Ell2) : HasSum (fun i : ℤ ↦ ‖u i‖ ^ 2) (‖u‖ ^ 2) := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : (0 : ℝ) < ((2 : ℕ) : ENNReal).toReal) u

private theorem tsum_norm_sq_ell2 (u : Ell2) : (∑' i : ℤ, ‖u i‖ ^ 2) = ‖u‖ ^ 2 :=
  (hasSum_norm_sq_ell2 u).tsum_eq

private theorem summable_norm_sq_ell2 (u : Ell2) : Summable fun i : ℤ ↦ ‖u i‖ ^ 2 :=
  (hasSum_norm_sq_ell2 u).summable

theorem IsWienerMatrix.summable_apply {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A) (u : Ell2)
    (i : ℤ) : Summable fun j : ℤ ↦ A i j * u j := by
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm two_ne_zero u j) (norm_nonneg _)))
    ((hA.summable_row i).mul_right ‖u‖)

private theorem schur_bound {A : ℤ → ℤ → ℂ} {d : ℤ → ℝ} (hd0 : ∀ k : ℤ, 0 ≤ d k)
    (hds : Summable d) (hd : ∀ i j : ℤ, ‖A i j‖ ≤ d (i - j)) (u : Ell2) :
    (Summable fun i : ℤ ↦ ‖∑' j : ℤ, A i j * u j‖ ^ 2) ∧
      (∑' i : ℤ, ‖∑' j : ℤ, A i j * u j‖ ^ 2) ≤ (∑' m : ℤ, d m) ^ 2 * ‖u‖ ^ 2 := by
  let S : ℝ := ∑' m : ℤ, d m
  have hS0 : 0 ≤ S := tsum_nonneg hd0
  have hrow_sq (i : ℤ) : ‖∑' j : ℤ, A i j * u j‖ ^ 2 ≤ S * ∑' m : ℤ, d m * ‖u (i - m)‖ ^ 2 := by
    have hsum_A : Summable fun j : ℤ ↦ ‖A i j * u j‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (((Equiv.subLeft i).summable_iff.2 hds).mul_right ‖u‖)
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hd i j) (lp.norm_apply_le_norm two_ne_zero u j) (norm_nonneg _) (hd0 _))
    have hsum_m : Summable fun m : ℤ ↦ d m * ‖u (i - m)‖ :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hd0 m) (norm_nonneg _))
        (fun m ↦ mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm two_ne_zero u _) (hd0 m))
        (hds.mul_right ‖u‖)
    have hsum_m2 : Summable fun m : ℤ ↦ d m * ‖u (i - m)‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hd0 m) (sq_nonneg _))
        (fun m ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm two_ne_zero u _) 2) (hd0 m))
        (hds.mul_right (‖u‖ ^ 2))
    have h1 : ‖∑' j : ℤ, A i j * u j‖ ≤ ∑' m : ℤ, d m * ‖u (i - m)‖ := by
      have hle : ∀ j : ℤ, ‖A i j * u j‖ ≤ d (i - j) * ‖u j‖ := fun j ↦
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hd i j) (norm_nonneg _))
      have hsum_A' : Summable fun j : ℤ ↦ d (i - j) * ‖u j‖ :=
        ((Equiv.subLeft i).summable_iff.2 hsum_m).congr fun j ↦ by simp
      have hre : (∑' j : ℤ, d (i - j) * ‖u j‖) = ∑' m : ℤ, d m * ‖u (i - m)‖ := by
        have h := (Equiv.subLeft i).tsum_eq fun m : ℤ ↦ d m * ‖u (i - m)‖
        simpa [sub_sub_cancel] using h
      exact (norm_tsum_le_tsum_norm hsum_A).trans
        ((Summable.tsum_le_tsum hle hsum_A hsum_A').trans_eq hre)
    have hcs_fin (t : Finset ℤ) :
        (∑ m ∈ t, d m * ‖u (i - m)‖) ^ 2 ≤ S * ∑' m : ℤ, d m * ‖u (i - m)‖ ^ 2 := by
      have hsq : (∑ m ∈ t, d m * ‖u (i - m)‖) ^ 2 =
          (∑ m ∈ t, Real.sqrt (d m) * (Real.sqrt (d m) * ‖u (i - m)‖)) ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hd0 m)]
      have hle := hsq ▸ Finset.sum_mul_sq_le_sq_mul_sq t
        (fun m ↦ Real.sqrt (d m)) (fun m ↦ Real.sqrt (d m) * ‖u (i - m)‖)
      have hL : (∑ m ∈ t, Real.sqrt (d m) ^ 2) ≤ S :=
        (Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (hd0 m)).trans_le
          (hds.sum_le_tsum t fun _ _ ↦ hd0 _)
      have hR : (∑ m ∈ t, (Real.sqrt (d m) * ‖u (i - m)‖) ^ 2) ≤
          ∑' m : ℤ, d m * ‖u (i - m)‖ ^ 2 := by
        have heq : (∑ m ∈ t, (Real.sqrt (d m) * ‖u (i - m)‖) ^ 2) =
            ∑ m ∈ t, d m * ‖u (i - m)‖ ^ 2 :=
          Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, Real.sq_sqrt (hd0 m)]
        exact heq.trans_le (hsum_m2.sum_le_tsum t fun m _ ↦ mul_nonneg (hd0 m) (sq_nonneg _))
      exact hle.trans (mul_le_mul hL hR (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS0)
    have hcs : (∑' m : ℤ, d m * ‖u (i - m)‖) ^ 2 ≤ S * ∑' m : ℤ, d m * ‖u (i - m)‖ ^ 2 :=
      le_of_tendsto (hsum_m.hasSum.pow 2) (Eventually.of_forall hcs_fin)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
  have hfin_s (s : Finset ℤ) : (∑ i ∈ s, ‖∑' j : ℤ, A i j * u j‖ ^ 2) ≤ S ^ 2 * ‖u‖ ^ 2 := by
    have h1s : (∑ i ∈ s, ‖∑' j : ℤ, A i j * u j‖ ^ 2) ≤
        S * ∑ i ∈ s, ∑' m : ℤ, d m * ‖u (i - m)‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hrow_sq i
    have hswap : (∑ i ∈ s, ∑' m : ℤ, d m * ‖u (i - m)‖ ^ 2) =
        ∑' m : ℤ, d m * ∑ i ∈ s, ‖u (i - m)‖ ^ 2 := by
      rw [← Summable.tsum_finsetSum fun i _ ↦ Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (hd0 m) (sq_nonneg _))
        (fun m ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm two_ne_zero u _) 2) (hd0 m))
        (hds.mul_right (‖u‖ ^ 2))]
      exact tsum_congr fun m ↦ (Finset.mul_sum s (fun i ↦ ‖u (i - m)‖ ^ 2) (d m)).symm
    have hcol (m : ℤ) : (∑ i ∈ s, ‖u (i - m)‖ ^ 2) ≤ ‖u‖ ^ 2 := by
      have hinj : Function.Injective fun i : ℤ ↦ i - m := sub_left_injective
      rw [← Finset.sum_image (f := fun j : ℤ ↦ ‖u j‖ ^ 2) (fun x _ y _ hxy ↦ hinj hxy)]
      exact ((summable_norm_sq_ell2 u).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq
        (tsum_norm_sq_ell2 u)
    have hcol_sum : Summable fun m : ℤ ↦ d m * ∑ i ∈ s, ‖u (i - m)‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (hd0 _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (fun m ↦ mul_le_mul_of_nonneg_left (hcol m) (hd0 m)) (hds.mul_right (‖u‖ ^ 2))
    have h2s : (∑' m : ℤ, d m * ∑ i ∈ s, ‖u (i - m)‖ ^ 2) ≤ S * ‖u‖ ^ 2 :=
      (Summable.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_left (hcol m) (hd0 m)) hcol_sum
        (hds.mul_right (‖u‖ ^ 2))).trans_eq (by rw [tsum_mul_right])
    exact h1s.trans ((mul_le_mul_of_nonneg_left (hswap ▸ h2s) hS0).trans_eq (by ring))
  have hsum_all := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_s
  exact ⟨hsum_all, le_of_tendsto hsum_all.hasSum (Eventually.of_forall hfin_s)⟩

theorem IsWienerMatrix.memℓp_apply {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A) (u : Ell2) :
    Memℓp (fun i : ℤ ↦ ∑' j : ℤ, A i j * u j) 2 := by
  rcases hA with ⟨d, hd0, hds, hd⟩
  refine memℓp_gen ?_
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (schur_bound hd0 hds hd u).1

/-- Continuous linear operator on $\ell^2(\mathbb{Z})$ induced by a Wiener matrix `A`. -/
def IsWienerMatrix.toL2CLM {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A) : Ell2 →L[ℂ] Ell2 :=
  let d := hA.choose
  let hd0 := hA.choose_spec.1
  let hds := hA.choose_spec.2.1
  let hd := hA.choose_spec.2.2
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ ∑' j : ℤ, A i j * u j, hA.memℓp_apply u⟩
      map_add' := fun u v ↦ by
        ext i; simp only [FunLike.coe_add, Pi.add_apply, mul_add]
        exact (hA.summable_apply u i).tsum_add (hA.summable_apply v i)
      map_smul' := fun c u ↦ by
        ext i
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]
        exact (hA.summable_apply u i).tsum_const_smul c }
    (∑' m : ℤ, d m) fun u ↦ by
      have hL : ‖(⟨fun i ↦ ∑' j : ℤ, A i j * u j, hA.memℓp_apply u⟩ : Ell2)‖ ^ 2 =
          ∑' i : ℤ, ‖∑' j : ℤ, A i j * u j‖ ^ 2 := by
        simpa using (tsum_norm_sq_ell2 ⟨fun i ↦ ∑' j : ℤ, A i j * u j, hA.memℓp_apply u⟩).symm
      have hsq : ‖(⟨fun i ↦ ∑' j : ℤ, A i j * u j, hA.memℓp_apply u⟩ : Ell2)‖ ^ 2 ≤
          ((∑' m : ℤ, d m) * ‖u‖) ^ 2 := by
        rw [mul_pow]; exact hL ▸ (schur_bound hd0 hds hd u).2
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (tsum_nonneg hd0) (norm_nonneg u))).1 hsq

@[simp, grind =] theorem IsWienerMatrix.toL2CLM_apply {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A)
    (u : Ell2) (i : ℤ) : (hA.toL2CLM u) i = ∑' j : ℤ, A i j * u j := (rfl)

theorem IsWienerMatrix.norm_toL2CLM_le {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A)
    {d : ℤ → ℝ} (hd0 : ∀ k : ℤ, 0 ≤ d k) (hds : Summable d)
    (hd : ∀ i j : ℤ, ‖A i j‖ ≤ d (i - j)) :
    ‖hA.toL2CLM‖ ≤ ∑' m : ℤ, d m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg hd0) fun u ↦ ?_
  have hL : ‖hA.toL2CLM u‖ ^ 2 = ∑' i : ℤ, ‖∑' j : ℤ, A i j * u j‖ ^ 2 := by
    rw [← tsum_norm_sq_ell2 (hA.toL2CLM u)]
    exact tsum_congr fun i ↦ by rw [hA.toL2CLM_apply]
  have hsq : ‖hA.toL2CLM u‖ ^ 2 ≤ ((∑' m : ℤ, d m) * ‖u‖) ^ 2 := by
    rw [mul_pow]; exact hL ▸ (schur_bound hd0 hds hd u).2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (tsum_nonneg hd0) (norm_nonneg u))).1 hsq

@[simp] theorem IsWienerMatrix.toL2CLM_inner_single {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A)
    (i j : ℤ) :
    ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1,
      hA.toL2CLM (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ = A i j := by
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, hA.toL2CLM_apply,
    tsum_eq_single j (fun k hk ↦ by rw [lp.single_apply, Pi.single_eq_of_ne hk, mul_zero])]
  simp

theorem CLM_eq_of_inner_single_eq {S T : Ell2 →L[ℂ] Ell2}
    (h : ∀ i j : ℤ,
      ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1, S (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ =
      ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1, T (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ) :
    S = T := by
  ext u i
  have hcol (j : ℤ) :
      S (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1) = T (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1) := by
    ext k
    have hk := h k j
    rwa [lp.inner_single_left, lp.inner_single_left, RCLike.inner_apply, RCLike.inner_apply,
      map_one, mul_one, mul_one] at hk
  have hu : HasSum (fun j : ℤ ↦ u j • lp.single (E := fun _ : ℤ ↦ ℂ) 2 j (1 : ℂ)) u :=
    (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top u).congr_fun fun j ↦ by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
  have hS : S u = ∑' j : ℤ, u j • S (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1) := by
    simpa only [map_smul] using (hu.mapL S).tsum_eq.symm
  have hT : T u = ∑' j : ℤ, u j • T (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1) := by
    simpa only [map_smul] using (hu.mapL T).tsum_eq.symm
  rw [hS, hT]; simp_rw [hcol]

theorem IsWienerMatrix.toL2CLM_one : isWienerMatrix_one.toL2CLM = 1 := by
  refine CLM_eq_of_inner_single_eq fun i j ↦ ?_
  change _ = ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1, lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1⟫_ℂ
  rw [isWienerMatrix_one.toL2CLM_inner_single, lp.inner_single_left, RCLike.inner_apply,
    map_one, mul_one, lp.single_apply, Pi.single_apply, wOne_apply]

theorem IsWienerMatrix.toL2CLM_mul {A B : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A)
    (hB : IsWienerMatrix B) : (hA.mul hB).toL2CLM = hA.toL2CLM * hB.toL2CLM := by
  refine CLM_eq_of_inner_single_eq fun i j ↦ ?_
  change _ = ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1,
    hA.toL2CLM (hB.toL2CLM (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1))⟫_ℂ
  rw [(hA.mul hB).toL2CLM_inner_single, wMul_apply, lp.inner_single_left, RCLike.inner_apply,
    map_one, mul_one, hA.toL2CLM_apply]
  refine tsum_congr fun k ↦ ?_
  rw [hB.toL2CLM_apply, tsum_eq_single j
    (fun m hm ↦ by rw [lp.single_apply, Pi.single_eq_of_ne hm, mul_zero])]
  simp

theorem IsWienerMatrix.toL2CLM_conjTranspose {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A) :
    hA.conjTranspose.toL2CLM = ContinuousLinearMap.adjoint hA.toL2CLM := by
  refine CLM_eq_of_inner_single_eq fun i j ↦ ?_
  rw [hA.conjTranspose.toL2CLM_inner_single, wConjTranspose_apply,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, hA.toL2CLM_inner_single]
  rfl

/-! ### Coercivity criterion and Baskakov--Sjöstrand theorem -/

theorem IsWienerMatrix.isUnit_toL2CLM_of_coercive {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ u : Ell2, c * ‖u‖ ^ 2 ≤ (⟪u, hA.toL2CLM u⟫_ℂ).re) :
    IsUnit hA.toL2CLM :=
  ContinuousLinearMap.isUnit_of_coercive hA.toL2CLM hc fun u ↦ by
    simpa [inner_re_symm] using hcoer u

private def diagPhaseFun (θ : ℝ) (u : Ell2) : Ell2 :=
  ⟨fun i ↦ Complex.exp (2 * Real.pi * Complex.I * i * θ) * u i, by
    refine memℓp_gen ?_
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, show ∀ i : ℤ,
      ‖Complex.exp (2 * Real.pi * Complex.I * i * θ)‖ = 1 by
        intro i
        rw [show (2 * Real.pi * Complex.I * i * θ : ℂ) =
          ((2 * Real.pi * i * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I], one_mul] using summable_norm_sq_ell2 u⟩

private def diagPhase (θ : ℝ) : Ell2 →L[ℂ] Ell2 :=
  LinearMap.mkContinuous
    { toFun := diagPhaseFun θ
      map_add' := fun u v ↦ by
        ext i; change _ = (diagPhaseFun θ u) i + (diagPhaseFun θ v) i
        simp [diagPhaseFun, mul_add]
      map_smul' := fun c u ↦ by
        ext i; change _ = c * (diagPhaseFun θ u) i
        simp [diagPhaseFun, mul_left_comm] }
    1 fun u ↦ by
      change ‖diagPhaseFun θ u‖ ≤ 1 * ‖u‖
      have hsq : ‖diagPhaseFun θ u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← tsum_norm_sq_ell2, ← tsum_norm_sq_ell2 u]
        refine tsum_congr fun i ↦ ?_
        change ‖Complex.exp (2 * Real.pi * Complex.I * i * θ) * u i‖ ^ 2 = ‖u i‖ ^ 2
        rw [norm_mul, show (2 * Real.pi * Complex.I * i * θ : ℂ) =
          ((2 * Real.pi * i * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).1 hsq.le

@[simp] private theorem diagPhase_apply (θ : ℝ) (u : Ell2) (i : ℤ) :
    (diagPhase θ u) i = Complex.exp (2 * Real.pi * Complex.I * i * θ) * u i := (rfl)

private theorem diagPhase_mul_neg (θ : ℝ) : diagPhase θ * diagPhase (-θ) = 1 := by
  ext u i
  change (diagPhase θ (diagPhase (-θ) u)) i = u i
  rw [diagPhase_apply, diagPhase_apply, ← mul_assoc, ← Complex.exp_add]
  simp

private theorem diagPhase_neg_mul (θ : ℝ) : diagPhase (-θ) * diagPhase θ = 1 := by
  ext u i
  change (diagPhase (-θ) (diagPhase θ u)) i = u i
  rw [diagPhase_apply, diagPhase_apply, ← mul_assoc, ← Complex.exp_add]
  simp

/-- **Baskakov--Sjöstrand inverse-closedness theorem**: if a Wiener matrix `A` defines an
invertible bounded operator on $\ell^2(\mathbb{Z}, \mathbb{C})$, then its inverse operator is
represented by a Wiener matrix `B` satisfying `wMul A B = wOne` and `wMul B A = wOne`. -/
theorem IsWienerMatrix.inv_of_isUnit {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A)
    (hu : IsUnit hA.toL2CLM) :
    ∃ B : ℤ → ℤ → ℂ, IsWienerMatrix B ∧ wMul A B = wOne ∧ wMul B A = wOne := by
  obtain ⟨d, hd0, hds, hd⟩ := id hA
  let diagMat (m : ℤ) : ℤ → ℤ → ℂ := fun i j ↦ if i - j = m then A i j else 0
  have hdiag (m : ℤ) : IsWienerMatrix (diagMat m) :=
    ⟨fun k ↦ if k = m then d m else 0,
      fun k ↦ by dsimp only; split_ifs <;> [exact hd0 m; exact le_rfl],
      (hasSum_ite_eq m (d m)).summable, fun i j ↦ by
        dsimp only [diagMat]; split_ifs with hij
        · rw [← hij]; exact hd i j
        · simp⟩
  let diagOp (m : ℤ) : Ell2 →L[ℂ] Ell2 := (hdiag m).toL2CLM
  have hdiag_norm (m : ℤ) : ‖diagOp m‖ ≤ d m := by
    have h := (hdiag m).norm_toL2CLM_le (d := fun k ↦ if k = m then d m else 0)
      (fun k ↦ by split_ifs <;> [exact hd0 m; exact le_rfl])
      (hasSum_ite_eq m (d m)).summable
      fun i j ↦ by
        dsimp only [diagMat]; split_ifs with hij
        · rw [← hij]; exact hd i j
        · simp
    simpa [tsum_ite_eq] using h
  have hdiag_sum : Summable fun m : ℤ ↦ ‖diagOp m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiag_norm hds
  have hF_eq (θ : ℝ) : diagPhase θ * hA.toL2CLM * diagPhase (-θ) =
      ∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • diagOp m := by
    refine CLM_eq_of_inner_single_eq fun i j ↦ ?_
    have hL : ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1,
        (diagPhase θ * hA.toL2CLM * diagPhase (-θ))
          (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ =
        Complex.exp (2 * Real.pi * Complex.I * (i - j : ℤ) * θ) * A i j := by
      have hphase_single : diagPhase (-θ) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1) =
          Complex.exp (2 * Real.pi * Complex.I * j * (-θ)) •
            lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1 := by
        ext k; by_cases hk : k = j <;> simp [hk, lp.single_apply]
      change ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1,
        diagPhase θ (hA.toL2CLM (diagPhase (-θ) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)))⟫_ℂ = _
      rw [hphase_single, map_smul, map_smul, inner_smul_right, lp.inner_single_left,
        RCLike.inner_apply, map_one, mul_one, diagPhase_apply]
      have hAi : (hA.toL2CLM (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)) i = A i j := by
        have h := hA.toL2CLM_inner_single i j
        rwa [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] at h
      rw [hAi, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hR : ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1,
        (∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • diagOp m)
          (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ =
        Complex.exp (2 * Real.pi * Complex.I * (i - j : ℤ) * θ) * A i j := by
      have hsum_op : Summable fun m : ℤ ↦
          Complex.exp (2 * Real.pi * Complex.I * m * θ) • diagOp m := Summable.of_norm <| by
        refine hdiag_sum.congr fun m ↦ ?_
        rw [norm_smul, show (2 * Real.pi * Complex.I * m * θ : ℂ) =
          ((2 * Real.pi * m * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      let Φ : (Ell2 →L[ℂ] Ell2) →L[ℂ] ℂ :=
        (innerSL ℂ (lp.single (E := fun _ : ℤ ↦ ℂ) 2 i (1 : ℂ))).comp
          (ContinuousLinearMap.apply ℂ Ell2 (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1))
      have hΦ := (hsum_op.hasSum.mapL Φ).tsum_eq
      have hΦ_eq : Φ (∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • diagOp m) =
          ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1,
            (∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • diagOp m)
              (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ := rfl
      rw [← hΦ_eq, ← hΦ]
      have hterm (m : ℤ) : Φ (Complex.exp (2 * Real.pi * Complex.I * m * θ) • diagOp m) =
          if m = i - j then Complex.exp (2 * Real.pi * Complex.I * m * θ) * A i j else 0 := by
        change ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1,
          (Complex.exp (2 * Real.pi * Complex.I * m * θ) • diagOp m)
            (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ = _
        rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_right]
        dsimp only [diagOp]
        rw [(hdiag m).toL2CLM_inner_single]
        dsimp only [diagMat]
        by_cases h : m = i - j
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hterm, tsum_ite_eq]
    rw [hL, hR]
  have hu_op : ∀ θ : ℝ,
      IsUnit (∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • diagOp m) := by
    intro θ; rw [← hF_eq θ]
    have hp1 : IsUnit (diagPhase θ) :=
      ⟨⟨diagPhase θ, diagPhase (-θ), diagPhase_mul_neg θ, diagPhase_neg_mul θ⟩, rfl⟩
    have hp2 : IsUnit (diagPhase (-θ)) :=
      ⟨⟨diagPhase (-θ), diagPhase θ, diagPhase_neg_mul θ, diagPhase_mul_neg θ⟩, rfl⟩
    exact (hp1.mul hu).mul hp2
  obtain ⟨b, hb_sum, hb_inv⟩ := AddCircle.bochnerPhillips_inv diagOp hdiag_sum hu_op
  obtain ⟨u, hu_eq⟩ := hu
  let T_inv : Ell2 →L[ℂ] Ell2 := (u⁻¹ : (Ell2 →L[ℂ] Ell2)ˣ)
  have hT_left : T_inv * hA.toL2CLM = 1 := by rw [← hu_eq]; exact u.inv_mul
  have hT_right : hA.toL2CLM * T_inv = 1 := by rw [← hu_eq]; exact u.mul_inv
  have hF_inv_eq (θ : ℝ) :
      (∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • b m) =
        diagPhase θ * T_inv * diagPhase (-θ) := by
    let Gθ : Ell2 →L[ℂ] Ell2 := ∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • b m
    change Gθ = _
    have hmul : (diagPhase θ * hA.toL2CLM * diagPhase (-θ)) * Gθ = 1 := by
      rw [hF_eq θ]; exact (hb_inv θ).1
    have h1 : hA.toL2CLM * (diagPhase (-θ) * Gθ * diagPhase θ) = 1 := calc
      hA.toL2CLM * (diagPhase (-θ) * Gθ * diagPhase θ)
          = (diagPhase (-θ) * diagPhase θ) * hA.toL2CLM * (diagPhase (-θ) * Gθ * diagPhase θ) := by
            rw [diagPhase_neg_mul, one_mul]
      _ = diagPhase (-θ) * ((diagPhase θ * hA.toL2CLM * diagPhase (-θ)) * Gθ) * diagPhase θ := by
            simp only [mul_assoc]
      _ = diagPhase (-θ) * 1 * diagPhase θ := by rw [hmul]
      _ = 1 := by rw [mul_one, diagPhase_neg_mul]
    have huniq : T_inv = diagPhase (-θ) * Gθ * diagPhase θ := calc
      T_inv = T_inv * (hA.toL2CLM * (diagPhase (-θ) * Gθ * diagPhase θ)) := by rw [h1, mul_one]
      _ = (T_inv * hA.toL2CLM) * (diagPhase (-θ) * Gθ * diagPhase θ) := by rw [← mul_assoc]
      _ = diagPhase (-θ) * Gθ * diagPhase θ := by rw [hT_left, one_mul]
    calc Gθ = (diagPhase θ * diagPhase (-θ)) * Gθ * (diagPhase θ * diagPhase (-θ)) := by
          rw [diagPhase_mul_neg, one_mul, mul_one]
      _ = diagPhase θ * (diagPhase (-θ) * Gθ * diagPhase θ) * diagPhase (-θ) := by
          simp only [mul_assoc]
      _ = diagPhase θ * T_inv * diagPhase (-θ) := by rw [← huniq]
  let B : ℤ → ℤ → ℂ := fun i j ↦
    ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1, T_inv (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ
  have hsingle_norm (k : ℤ) : ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ)‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have hB_entry (i j : ℤ) : B i j =
      ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1,
        b (i - j) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ := by
    let coeff : ℤ → ℂ := fun m ↦
      ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1, b m (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ
    have hcoeff_norm (m : ℤ) : ‖coeff m‖ ≤ ‖b m‖ := calc
      ‖⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1, b m (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ‖
          ≤ ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 i (1 : ℂ)‖ *
              ‖b m (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖b m‖ * ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 j (1 : ℂ)‖) := by
          rw [hsingle_norm]; exact mul_le_mul_of_nonneg_left ((b m).le_opNorm _) zero_le_one
      _ = ‖b m‖ := by rw [hsingle_norm, mul_one, one_mul]
    have hcoeff_sum : Summable fun m : ℤ ↦ ‖coeff m‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hcoeff_norm hb_sum
    let β : DiscreteConvolution.AddLpOneAlgebra ℤ :=
      DiscreteConvolution.AddLpOneAlgebra.toConv ⟨coeff, memℓp_gen (by simpa using hcoeff_sum)⟩
    have hsyn_eq : AddCircle.fourierSynthesis 1 β =
        AddCircle.fourierSynthesis 1
          (DiscreteConvolution.AddLpOneAlgebra.single (i - j) (B i j)) := by
      ext θc
      induction θc using QuotientAddGroup.induction_on with | _ θ =>
      rw [AddCircle.fourierSynthesis_apply, AddCircle.fourierSynthesis_single,
        smul_apply, smul_eq_mul]
      have hL_sum : Summable fun m : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * m * θ) • b m :=
        Summable.of_norm <| hb_sum.congr fun m ↦ by
          rw [norm_smul, show (2 * Real.pi * Complex.I * m * θ : ℂ) =
            ((2 * Real.pi * m * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
      let Φ : (Ell2 →L[ℂ] Ell2) →L[ℂ] ℂ :=
        (innerSL ℂ (lp.single (E := fun _ : ℤ ↦ ℂ) 2 i (1 : ℂ))).comp
          (ContinuousLinearMap.apply ℂ Ell2 (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1))
      have hΦ_eval : Φ (∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • b m) =
          ∑' m : ℤ, coeff m * AddCircle.fourier m (θ : UnitAddCircle) := by
        rw [← (hL_sum.hasSum.mapL Φ).tsum_eq]
        refine tsum_congr fun m ↦ ?_
        change ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1,
          (Complex.exp (2 * Real.pi * Complex.I * m * θ) • b m)
            (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ = _
        rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_right, mul_comm,
          AddCircle.fourier_coe_apply]
        simp [coeff]
      have hR_eval : Φ (diagPhase θ * T_inv * diagPhase (-θ)) =
          B i j * AddCircle.fourier (i - j) (θ : UnitAddCircle) := by
        have hphase_single : diagPhase (-θ) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1) =
            Complex.exp (2 * Real.pi * Complex.I * j * (-θ)) •
              lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1 := by
          ext k; by_cases hk : k = j <;> simp [hk, lp.single_apply]
        have hBi : (T_inv (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)) i = B i j := by
          dsimp only [B]
          rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
        change ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1,
          diagPhase θ (T_inv (diagPhase (-θ) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)))⟫_ℂ = _
        rw [hphase_single, map_smul, map_smul, inner_smul_right, lp.inner_single_left,
          RCLike.inner_apply, map_one, mul_one, diagPhase_apply, hBi, AddCircle.fourier_coe_apply,
          ← mul_assoc, ← Complex.exp_add, mul_comm _ (B i j)]
        simp only [Complex.ofReal_one, div_one, Int.cast_sub]; congr 2; ring
      have hβ : β.ofConv = coeff := rfl
      rw [hβ, ← hΦ_eval, hF_inv_eq θ, hR_eval]
    have hfc := congrArg
      (fun f : C(UnitAddCircle, ℂ) ↦ AddCircle.fourierCoeff (f : UnitAddCircle → ℂ) (i - j)) hsyn_eq
    rw [AddCircle.fourierCoeff_fourierSynthesis, AddCircle.fourierCoeff_fourierSynthesis,
      DiscreteConvolution.AddLpOneAlgebra.ofConv_single_self] at hfc
    exact hfc.symm
  have hB : IsWienerMatrix B := by
    refine ⟨fun m ↦ ‖b m‖, fun _ ↦ norm_nonneg _, hb_sum, fun i j ↦ ?_⟩
    rw [hB_entry i j]
    calc ‖⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1,
            b (i - j) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ‖
        ≤ ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 i (1 : ℂ)‖ *
            ‖b (i - j) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖b (i - j)‖ * ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 j (1 : ℂ)‖) := by
          rw [hsingle_norm]; exact mul_le_mul_of_nonneg_left ((b (i - j)).le_opNorm _) zero_le_one
      _ = ‖b (i - j)‖ := by rw [hsingle_norm, mul_one, one_mul]
  have hB_op : hB.toL2CLM = T_inv := CLM_eq_of_inner_single_eq fun i j ↦
    hB.toL2CLM_inner_single i j
  have hAB : wMul A B = wOne := by
    ext i j
    have h1 := congrArg
      (fun S : Ell2 →L[ℂ] Ell2 ↦
        ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1, S (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ)
      ((hA.toL2CLM_mul hB).trans (by rw [hB_op, hT_right, ← IsWienerMatrix.toL2CLM_one]))
    rwa [(hA.mul hB).toL2CLM_inner_single, isWienerMatrix_one.toL2CLM_inner_single] at h1
  have hBA : wMul B A = wOne := by
    ext i j
    have h1 := congrArg
      (fun S : Ell2 →L[ℂ] Ell2 ↦
        ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 i 1, S (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j 1)⟫_ℂ)
      ((hB.toL2CLM_mul hA).trans (by rw [hB_op, hT_left, ← IsWienerMatrix.toL2CLM_one]))
    rwa [(hB.mul hA).toL2CLM_inner_single, isWienerMatrix_one.toL2CLM_inner_single] at h1
  exact ⟨B, hB, hAB, hBA⟩

/-- **$\ell^\infty(\mathbb{Z})$ injectivity**: if a Wiener matrix `A` is invertible on
$\ell^2(\mathbb{Z}, \mathbb{C})$, then `A x = 0` for a bounded sequence `x ∈ ℓ^∞(ℤ)` implies
`x = 0`. -/
theorem IsWienerMatrix.eq_zero_of_mul_ellInfty_eq_zero {A : ℤ → ℤ → ℂ} (hA : IsWienerMatrix A)
    (hu : IsUnit hA.toL2CLM) (x : ℤ → ℂ) (hx_bdd : ∃ M : ℝ, ∀ j : ℤ, ‖x j‖ ≤ M)
    (hAx : ∀ i : ℤ, (∑' j : ℤ, A i j * x j) = 0) : ∀ i : ℤ, x i = 0 := by
  obtain ⟨B, hB, _, hBA⟩ := hA.inv_of_isUnit hu
  obtain ⟨M, hM⟩ := hx_bdd
  have hM0 : 0 ≤ M := (norm_nonneg (x 0)).trans (hM 0)
  obtain ⟨dA, hdA0, hdAs, hdA⟩ := id hA
  obtain ⟨dB, hdB0, hdBs, hdB⟩ := id hB
  intro i
  let F : ℤ × ℤ → ℂ := fun p ↦ B i p.1 * (A p.1 p.2 * x p.2)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (i - p.1, p.1 - p.2), fun q ↦ (i - q.1, i - q.1 - q.2),
      fun _ ↦ by ext <;> dsimp <;> ring, fun _ ↦ by ext <;> dsimp <;> ring⟩
  have hF_sum : Summable F := by
    refine e.symm.summable_iff.1 (Summable.of_norm <| Summable.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) ((hdBs.mul_of_nonneg hdAs hdB0 hdA0).mul_right M))
    change ‖B i (i - q.1) * (A (i - q.1) (i - q.1 - q.2) * x (i - q.1 - q.2))‖ ≤
      dB q.1 * dA q.2 * M
    calc ‖B i (i - q.1) * (A (i - q.1) (i - q.1 - q.2) * x (i - q.1 - q.2))‖
        ≤ ‖B i (i - q.1)‖ * (‖A (i - q.1) (i - q.1 - q.2)‖ * ‖x (i - q.1 - q.2)‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ dB (i - (i - q.1)) * (dA ((i - q.1) - (i - q.1 - q.2)) * M) :=
          mul_le_mul (hdB _ _) (mul_le_mul (hdA _ _) (hM _) (norm_nonneg _) (hdA0 _))
            (by positivity) (hdB0 _)
      _ = dB q.1 * dA q.2 * M := by
          rw [show i - (i - q.1) = q.1 by ring, show (i - q.1) - (i - q.1 - q.2) = q.2 by ring]
          ring
  have h1 : (∑' k : ℤ, B i k * (∑' j : ℤ, A k j * x j)) = 0 := by simp [hAx]
  have h2 : (∑' k : ℤ, B i k * (∑' j : ℤ, A k j * x j)) =
      ∑' j : ℤ, (∑' k : ℤ, B i k * A k j) * x j := by
    have hleft : (∑' k : ℤ, B i k * (∑' j : ℤ, A k j * x j)) = ∑' p : ℤ × ℤ, F p := by
      rw [hF_sum.tsum_prod' fun k ↦ hF_sum.comp_injective (Prod.mk_right_injective k)]
      refine tsum_congr fun k ↦ ?_
      have hsj : Summable fun j : ℤ ↦ A k j * x j :=
        Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun j ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hM j) (norm_nonneg _)))
          ((hA.summable_row k).mul_right M)
      exact (hsj.tsum_mul_left (B i k)).symm
    have hright : (∑' p : ℤ × ℤ, F p) = ∑' j : ℤ, (∑' k : ℤ, B i k * A k j) * x j := by
      have hswap := (Equiv.prodComm ℤ ℤ).tsum_eq F
      have hcomm : Summable fun q : ℤ × ℤ ↦ F ((Equiv.prodComm ℤ ℤ) q) :=
        (Equiv.prodComm ℤ ℤ).summable_iff.2 hF_sum
      rw [← hswap, hcomm.tsum_prod' fun j ↦ hcomm.comp_injective (Prod.mk_right_injective j)]
      refine tsum_congr fun j ↦ ?_
      have heq : (fun k : ℤ ↦ F ((Equiv.prodComm ℤ ℤ) (j, k))) =
          fun k : ℤ ↦ (B i k * A k j) * x j := by
        ext k; simp only [Equiv.prodComm_apply, Prod.swap, F, mul_assoc]
      rw [heq]; exact (hB.summable_mul hA i j).tsum_mul_right (x j)
    exact hleft.trans hright
  have h3 : (∑' j : ℤ, (∑' k : ℤ, B i k * A k j) * x j) = x i := by
    have hrow (j : ℤ) : (∑' k : ℤ, B i k * A k j) = wOne i j := congrFun (congrFun hBA i) j
    simp_rw [hrow]
    rw [tsum_eq_single i (fun j hj ↦ by simp [wOne_apply, hj.symm])]
    simp [wOne_apply]
  exact (h1.symm.trans (h2.trans h3)).symm

/-! ### Separating tridiagonal witnesses -/

/-- Strictly diagonally dominant tridiagonal matrix `4 I + S + S⁻¹`. -/
def posTridiagMatrix : ℤ → ℤ → ℂ :=
  fun i j ↦ if i = j then 4 else if i - j = 1 ∨ j - i = 1 then 1 else 0

/-- Discrete negative 1D Laplacian matrix `2 I - S - S⁻¹`. -/
def negLaplacianMatrix : ℤ → ℤ → ℂ :=
  fun i j ↦ if i = j then 2 else if i - j = 1 ∨ j - i = 1 then -1 else 0

theorem isWienerMatrix_posTridiagMatrix : IsWienerMatrix posTridiagMatrix := by
  refine ⟨fun k ↦ if |k| ≤ 1 then 4 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num,
    summable_of_ne_finset_zero (s := Finset.Icc (-1 : ℤ) 1) (fun k hk ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      rw [ite_eq_right_iff]; intro h; exact absurd (abs_le.1 h)
        (not_and_or.2 (hk.imp not_le.2 not_le.2))),
    fun i j ↦ ?_⟩
  dsimp only [posTridiagMatrix]
  by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : i - j = 1 ∨ j - i = 1
    · have hle : |i - j| ≤ 1 := by rcases h2 with h | h <;> rw [abs_le] <;> omega
      simp [h1, h2, hle]
    · simp only [h1, ite_false, h2, norm_zero]; split_ifs <;> norm_num

theorem isUnit_posTridiagMatrix : IsUnit isWienerMatrix_posTridiagMatrix.toL2CLM := by
  refine isWienerMatrix_posTridiagMatrix.isUnit_toL2CLM_of_coercive
    (c := 2) (by norm_num) fun u ↦ ?_
  have hT (i : ℤ) : (isWienerMatrix_posTridiagMatrix.toL2CLM u) i =
      4 * u i + u (i - 1) + u (i + 1) := by
    rw [isWienerMatrix_posTridiagMatrix.toL2CLM_apply]
    have hsupp : ∀ j ∉ ({i - 1, i, i + 1} : Finset ℤ), posTridiagMatrix i j * u j = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h0 : posTridiagMatrix i j = 0 := by
        dsimp only [posTridiagMatrix]; split_ifs <;> first | rfl | omega
      rw [h0, zero_mul]
    rw [tsum_eq_sum hsupp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    have h_m1 : posTridiagMatrix i (i - 1) = 1 := by
      dsimp only [posTridiagMatrix]; split_ifs <;> first | rfl | omega
    have h_0 : posTridiagMatrix i i = 4 := by dsimp only [posTridiagMatrix]; simp
    have h_p1 : posTridiagMatrix i (i + 1) = 1 := by
      dsimp only [posTridiagMatrix]; split_ifs <;> first | rfl | omega
    rw [h_m1, h_0, h_p1]; ring
  have hsum : HasSum (fun i : ℤ ↦ ⟪u i, (isWienerMatrix_posTridiagMatrix.toL2CLM u) i⟫_ℂ)
      ⟪u, isWienerMatrix_posTridiagMatrix.toL2CLM u⟫_ℂ := lp.hasSum_inner _ _
  have hre : HasSum (fun i : ℤ ↦ (⟪u i, (isWienerMatrix_posTridiagMatrix.toL2CLM u) i⟫_ℂ).re)
      (⟪u, isWienerMatrix_posTridiagMatrix.toL2CLM u⟫_ℂ).re := by
    simpa using hsum.mapL Complex.reCLM
  have hterm (i : ℤ) : 4 * ‖u i‖ ^ 2 - (‖u i‖ ^ 2 + ‖u (i - 1)‖ ^ 2 / 2 + ‖u (i + 1)‖ ^ 2 / 2) ≤
      (⟪u i, (isWienerMatrix_posTridiagMatrix.toL2CLM u) i⟫_ℂ).re := by
    rw [hT i, RCLike.inner_apply, mul_comm _ ((starRingEnd ℂ) (u i))]
    have hm : (starRingEnd ℂ) (u i) * (u i : ℂ) = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; rfl
    have hmul : (starRingEnd ℂ) (u i) * (4 * u i) = ((4 * ‖u i‖ ^ 2 : ℝ) : ℂ) := by
      rw [show (4 : ℂ) * u i = ((4 : ℝ) : ℂ) * u i by norm_num, mul_left_comm, hm,
        ← Complex.ofReal_mul]
    have h1 : (starRingEnd ℂ) (u i) * (4 * u i + u (i - 1) + u (i + 1)) =
        ((4 * ‖u i‖ ^ 2 : ℝ) : ℂ) + (starRingEnd ℂ) (u i) * u (i - 1) +
          (starRingEnd ℂ) (u i) * u (i + 1) := by
      linear_combination hmul
    rw [h1, Complex.add_re, Complex.add_re, Complex.ofReal_re]
    have hb1 : -(‖u i‖ ^ 2 / 2 + ‖u (i - 1)‖ ^ 2 / 2) ≤ ((starRingEnd ℂ) (u i) * u (i - 1)).re := by
      have hab : ‖(starRingEnd ℂ) (u i) * u (i - 1)‖ ≤ ‖u i‖ * ‖u (i - 1)‖ := by
        rw [norm_mul, Complex.norm_conj]
      have hre_abs : |((starRingEnd ℂ) (u i) * u (i - 1)).re| ≤ ‖u i‖ * ‖u (i - 1)‖ :=
        (Complex.abs_re_le_norm _).trans hab
      nlinarith [(abs_le.1 hre_abs).1, sq_nonneg (‖u i‖ - ‖u (i - 1)‖)]
    have hb2 : -(‖u i‖ ^ 2 / 2 + ‖u (i + 1)‖ ^ 2 / 2) ≤ ((starRingEnd ℂ) (u i) * u (i + 1)).re := by
      have hab : ‖(starRingEnd ℂ) (u i) * u (i + 1)‖ ≤ ‖u i‖ * ‖u (i + 1)‖ := by
        rw [norm_mul, Complex.norm_conj]
      have hre_abs : |((starRingEnd ℂ) (u i) * u (i + 1)).re| ≤ ‖u i‖ * ‖u (i + 1)‖ :=
        (Complex.abs_re_le_norm _).trans hab
      nlinarith [(abs_le.1 hre_abs).1, sq_nonneg (‖u i‖ - ‖u (i + 1)‖)]
    linarith
  have hs0 : Summable fun i : ℤ ↦ ‖u i‖ ^ 2 := summable_norm_sq_ell2 u
  have hs_m1 : Summable fun i : ℤ ↦ ‖u (i - 1)‖ ^ 2 := (Equiv.subRight 1).summable_iff.2 hs0
  have hs_p1 : Summable fun i : ℤ ↦ ‖u (i + 1)‖ ^ 2 := (Equiv.addRight 1).summable_iff.2 hs0
  have hsum_lb : Summable fun i : ℤ ↦
      4 * ‖u i‖ ^ 2 - (‖u i‖ ^ 2 + ‖u (i - 1)‖ ^ 2 / 2 + ‖u (i + 1)‖ ^ 2 / 2) :=
    (hs0.mul_left 4).sub ((hs0.add (hs_m1.div_const 2)).add (hs_p1.div_const 2))
  have hm1_eq : (∑' x : ℤ, ‖u (x - 1)‖ ^ 2) = ∑' j : ℤ, ‖u j‖ ^ 2 :=
    (Equiv.subRight 1).tsum_eq (fun j ↦ ‖u j‖ ^ 2)
  have hp1_eq : (∑' x : ℤ, ‖u (x + 1)‖ ^ 2) = ∑' j : ℤ, ‖u j‖ ^ 2 :=
    (Equiv.addRight 1).tsum_eq (fun j ↦ ‖u j‖ ^ 2)
  have htsum_lb : (∑' i : ℤ,
      (4 * ‖u i‖ ^ 2 - (‖u i‖ ^ 2 + ‖u (i - 1)‖ ^ 2 / 2 + ‖u (i + 1)‖ ^ 2 / 2))) =
      2 * ‖u‖ ^ 2 := by
    rw [(hs0.mul_left 4).tsum_sub ((hs0.add (hs_m1.div_const 2)).add (hs_p1.div_const 2)),
      tsum_mul_left, (hs0.add (hs_m1.div_const 2)).tsum_add (hs_p1.div_const 2),
      hs0.tsum_add (hs_m1.div_const 2), tsum_div_const, tsum_div_const, hm1_eq, hp1_eq,
      tsum_norm_sq_ell2]
    ring
  have hle := hsum_lb.tsum_le_tsum hterm hre.summable
  rw [htsum_lb, hre.tsum_eq] at hle; exact hle

theorem isWienerMatrix_negLaplacianMatrix : IsWienerMatrix negLaplacianMatrix := by
  refine ⟨fun k ↦ if |k| ≤ 1 then 2 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num,
    summable_of_ne_finset_zero (s := Finset.Icc (-1 : ℤ) 1) (fun k hk ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      rw [ite_eq_right_iff]; intro h; exact absurd (abs_le.1 h)
        (not_and_or.2 (hk.imp not_le.2 not_le.2))),
    fun i j ↦ ?_⟩
  dsimp only [negLaplacianMatrix]
  by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : i - j = 1 ∨ j - i = 1
    · have hle : |i - j| ≤ 1 := by rcases h2 with h | h <;> rw [abs_le] <;> omega
      simp [h1, h2, hle]
    · simp only [h1, ite_false, h2, norm_zero]; split_ifs <;> norm_num

theorem not_isUnit_negLaplacianMatrix : ¬ IsUnit isWienerMatrix_negLaplacianMatrix.toL2CLM := by
  rintro ⟨u, hu_eq⟩
  let invT : Ell2 →L[ℂ] Ell2 := (u⁻¹ : (Ell2 →L[ℂ] Ell2)ˣ)
  obtain ⟨N, hN⟩ := exists_nat_gt ((8 * ‖invT‖) ^ 2)
  let Npos : ℕ := max N 1
  have hNpos_gt : ((8 * ‖invT‖) ^ 2) < (Npos : ℝ) :=
    hN.trans_le (by exact_mod_cast le_max_left N 1)
  let vN : Ell2 := ∑ k ∈ Finset.Ico (0 : ℤ) Npos, lp.single (E := fun _ : ℤ ↦ ℂ) 2 k 1
  have hvN_apply (i : ℤ) : vN i = if 0 ≤ i ∧ i < Npos then 1 else 0 := by
    dsimp only [vN]
    rw [FunLike.coe_sum, Finset.sum_apply]
    by_cases hi : i ∈ Finset.Ico (0 : ℤ) Npos
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [lp.single_apply, hki.symm])
        (fun h ↦ absurd hi h)]
      simp [Finset.mem_Ico.1 hi]
    · simp only [Finset.mem_Ico] at hi
      rw [ite_eq_right (fun h ↦ absurd h hi)]
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [lp.single_apply, show i ≠ k by rintro rfl; exact hi (Finset.mem_Ico.1 hk)]
  have hvN_zero {k : ℤ} (hk : ¬(0 ≤ k ∧ k < Npos)) : vN k = 0 := by
    rw [hvN_apply]; by_cases h : 0 ≤ k ∧ k < Npos
    · exact absurd h hk
    · simp [h]
  have hvN_one {k : ℤ} (hk : 0 ≤ k ∧ k < Npos) : vN k = 1 := by
    rw [hvN_apply]; by_cases h : 0 ≤ k ∧ k < Npos
    · simp [h]
    · exact absurd hk h
  have hvN_norm_sq : ‖vN‖ ^ 2 = (Npos : ℝ) := by
    rw [← tsum_norm_sq_ell2 vN]
    have hzero : ∀ i ∉ Finset.Ico (0 : ℤ) Npos, ‖vN i‖ ^ 2 = 0 := fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; rw [hvN_zero hi, norm_zero, sq, mul_zero]
    rw [tsum_eq_sum hzero]
    have hones : ∀ i ∈ Finset.Ico (0 : ℤ) Npos, ‖vN i‖ ^ 2 = 1 := fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; rw [hvN_one hi, norm_one, one_pow]
    rw [Finset.sum_congr rfl hones, Finset.sum_const, Int.card_Ico, sub_zero,
      Int.toNat_natCast, nsmul_eq_mul, mul_one]
  have hTvN (i : ℤ) : (isWienerMatrix_negLaplacianMatrix.toL2CLM vN) i =
      2 * vN i - vN (i - 1) - vN (i + 1) := by
    rw [isWienerMatrix_negLaplacianMatrix.toL2CLM_apply]
    have hsupp : ∀ j ∉ ({i - 1, i, i + 1} : Finset ℤ), negLaplacianMatrix i j * vN j = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h0 : negLaplacianMatrix i j = 0 := by
        dsimp only [negLaplacianMatrix]; split_ifs <;> first | rfl | omega
      rw [h0, zero_mul]
    rw [tsum_eq_sum hsupp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    have h_m1 : negLaplacianMatrix i (i - 1) = -1 := by
      dsimp only [negLaplacianMatrix]; split_ifs <;> first | rfl | omega
    have h_0 : negLaplacianMatrix i i = 2 := by dsimp only [negLaplacianMatrix]; simp
    have h_p1 : negLaplacianMatrix i (i + 1) = -1 := by
      dsimp only [negLaplacianMatrix]; split_ifs <;> first | rfl | omega
    rw [h_m1, h_0, h_p1]; ring
  let bdry : Finset ℤ := {-1, 0, (Npos : ℤ) - 1, (Npos : ℤ)}
  have hTvN_zero : ∀ i ∉ bdry, ‖(isWienerMatrix_negLaplacianMatrix.toL2CLM vN) i‖ ^ 2 = 0 := by
    intro i hi
    simp only [bdry, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [hTvN i]
    rcases lt_or_gt_of_ne hi.2.1 with h0 | h0
    · rw [hvN_zero (by omega), hvN_zero (by omega), hvN_zero (by omega)]; simp
    · rcases lt_or_gt_of_ne hi.2.2.2 with hN_lt | hN_gt
      · rw [hvN_one (by omega), hvN_one (by omega), hvN_one (by omega)]; norm_num
      · rw [hvN_zero (by omega), hvN_zero (by omega), hvN_zero (by omega)]; simp
  have hTvN_entry (i : ℤ) : ‖(isWienerMatrix_negLaplacianMatrix.toL2CLM vN) i‖ ^ 2 ≤ 16 := by
    have h4 : ‖(isWienerMatrix_negLaplacianMatrix.toL2CLM vN) i‖ ≤ 4 := by
      rw [hTvN i]
      have hv_le (k : ℤ) : ‖vN k‖ ≤ 1 := by rw [hvN_apply]; split_ifs <;> norm_num
      calc ‖2 * vN i - vN (i - 1) - vN (i + 1)‖
          ≤ ‖2 * vN i - vN (i - 1)‖ + ‖vN (i + 1)‖ := norm_sub_le _ _
        _ ≤ (‖2 * vN i‖ + ‖vN (i - 1)‖) + ‖vN (i + 1)‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ (2 * 1 + 1) + 1 := by
            rw [norm_mul, Complex.norm_ofNat]; gcongr <;> exact hv_le _
        _ = 4 := by norm_num
    nlinarith [norm_nonneg ((isWienerMatrix_negLaplacianMatrix.toL2CLM vN) i)]
  have hTvN_norm : ‖isWienerMatrix_negLaplacianMatrix.toL2CLM vN‖ ≤ 8 := by
    have hsq : ‖isWienerMatrix_negLaplacianMatrix.toL2CLM vN‖ ^ 2 ≤ 8 ^ 2 := by
      rw [← tsum_norm_sq_ell2, tsum_eq_sum hTvN_zero]
      calc (∑ i ∈ bdry, ‖(isWienerMatrix_negLaplacianMatrix.toL2CLM vN) i‖ ^ 2)
          ≤ ∑ _i ∈ bdry, (16 : ℝ) := Finset.sum_le_sum fun i _ ↦ hTvN_entry i
        _ = (bdry.card : ℝ) * 16 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * 16 := by
            gcongr
            exact_mod_cast (Finset.card_insert_le _ _).trans
              (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
                (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
        _ = 8 ^ 2 := by norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
  have hv_le_inv : ‖vN‖ ≤ 8 * ‖invT‖ := calc
    ‖vN‖ = ‖invT (isWienerMatrix_negLaplacianMatrix.toL2CLM vN)‖ := by
      have h := congrArg (fun S : Ell2 →L[ℂ] Ell2 ↦ ‖S vN‖) u.inv_mul
      simpa [invT, hu_eq] using h.symm
    _ ≤ ‖invT‖ * ‖isWienerMatrix_negLaplacianMatrix.toL2CLM vN‖ := invT.le_opNorm _
    _ ≤ ‖invT‖ * 8 := mul_le_mul_of_nonneg_left hTvN_norm (norm_nonneg _)
    _ = 8 * ‖invT‖ := mul_comm _ _
  have hcontra : (Npos : ℝ) ≤ (8 * ‖invT‖) ^ 2 := by
    rw [← hvN_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hv_le_inv 2
  linarith

end WienerMatrix
