/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Restricted Additive and Multiplicative Schwarz Iterations and Aitken Acceleration

Finite-dimensional matrix algebra for non-overlapping and overlapping restricted additive Schwarz
(RAS) and two-subdomain restricted multiplicative Schwarz (RMS) iterations, pure linear error
propagation, exact one-step Aitken acceleration of convergent or divergent stationary iterations,
and lower-bidiagonal block multi-step systems with forward-substitution Duhamel inverses. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

- `Matrix.aitkenAccel`: one-step Aitken linear acceleration `(1 - P)⁻¹ *ᵥ (x₁ - P *ᵥ x₀)`.
- `Matrix.indexRestrict`, `Matrix.pouRestrict`, `Matrix.coordProj`: index restriction,
  partition-of-unity restriction, and coordinate projection matrices.
- `Matrix.subdomainMatrix`, `Matrix.couplingMatrix`: local subdomain and external-coupling blocks.
- `Matrix.rasSubdomainOp`, `Matrix.rasErrorOp`, `Matrix.rasStep`: RAS subdomain and global
  iteration operators.
- `Matrix.rmsErrorOp`, `Matrix.rmsStep`: two-subdomain RMS error operator and iteration step.
- `Matrix.blockLowerBidiag`: `(m + 1) × (m + 1)` lower-bidiagonal multi-step block matrix.

## Main results

- **Aitken acceleration & pure linear error law**: `Matrix.affineStep_iterate_sub_fixed`,
  `Matrix.aitkenAccel_eq_fixed`, `Matrix.aitkenAccel_iterate_eq_fixed`.
- **Two-subdomain RAS/RMS theory**: `Matrix.rasStep_fixed`, `Matrix.rasStep_sub_fixed`,
  `Matrix.rasSubdomainOp_sq_eq_zero`, `Matrix.rmsErrorOp_eq_add_mul`,
  `Matrix.rasErrorOp_sq_eq_add`, `Matrix.rmsErrorOp_pow_succ`, `Matrix.rmsStep_fixed`,
  `Matrix.rmsStep_sub_fixed`, `Matrix.rasErrorOp_eigenvalue_sq_rmsErrorOp`,
  `Matrix.rmsErrorOp_eigenvalue_of_mul`, `Matrix.rasErrorOp_eigenvalue_of_sq_mul`.
- **Block lower-bidiagonal multi-step systems**: `Matrix.blockLowerBidiag_mulVec_zero`,
  `Matrix.blockLowerBidiag_mulVec_succ`, `Matrix.det_blockLowerBidiag`,
  `Matrix.isUnit_blockLowerBidiag_iff`, `Matrix.blockLowerBidiag_duhamel`.
- **Divergent iteration example**: `Matrix.exists_aitkenAccel_divergent_fin_two`.

## References

* X.-C. Cai and M. Sarkis, "A restricted additive Schwarz preconditioner for general sparse linear
  systems", *SIAM J. Sci. Comput.* **21** (1999), no. 2, 792–797.
* A. Toselli and O. B. Widlund, *Domain Decomposition Methods — Algorithms and Theory*, Springer
  Series in Computational Mathematics 34, Springer-Verlag, Berlin, 2005.
* Y. Saad, *Iterative Methods for Sparse Linear Systems* (2003), Society for Industrial and Applied
  Mathematics (SIAM), Philadelphia, PA, Chapter 14, ISBN 978-0-89871-534-7.
* Héléna Schourick, Damien Tromeur-Dervout, Laurent Chedot, *Aitken-Schwarz heterogeneous Domain
  Decomposition for EMT-TS Simulation*, arXiv:2102.02507 (2021) (source licensed under CC BY
  4.0).

## Tags

domain decomposition, restricted additive Schwarz, restricted multiplicative Schwarz,
Aitken acceleration, block bidiagonal matrix
-/

public section

namespace Matrix

/-! ### 1. Pure Linear Error Law and Exact Aitken Acceleration -/

section AitkenAcceleration

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- One-step Aitken linear acceleration `(1 - P)⁻¹ *ᵥ (x₁ - P *ᵥ x₀)` from two consecutive iterates
`x₀` and `x₁` of an affine iteration with error propagation matrix `P`. -/
@[expose] noncomputable def aitkenAccel (P : Matrix I I R) (x₀ x₁ : I → R) : I → R :=
  (1 - P)⁻¹ *ᵥ (x₁ - P *ᵥ x₀)

/-- Definitional expansion of `Matrix.aitkenAccel`. -/
theorem aitkenAccel_def (P : Matrix I I R) (x₀ x₁ : I → R) :
    aitkenAccel P x₀ x₁ = (1 - P)⁻¹ *ᵥ (x₁ - P *ᵥ x₀) := rfl

@[simp, grind =]
theorem aitkenAccel_zero_op (x₀ x₁ : I → R) :
    aitkenAccel (0 : Matrix I I R) x₀ x₁ = x₁ := by
  simp [aitkenAccel_def]

@[simp, grind =]
theorem aitkenAccel_self (P : Matrix I I R) (hP : IsUnit (1 - P)) (x : I → R) :
    aitkenAccel P x x = x := by
  have hdet : IsUnit (1 - P).det := (isUnit_iff_isUnit_det _).mp hP
  rw [aitkenAccel_def, show x - P *ᵥ x = (1 - P) *ᵥ x by rw [sub_mulVec, one_mulVec],
    mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- Pure linear error propagation for any affine iteration `x ↦ P *ᵥ x + c` with fixed point
`xStar`: after `p` steps, `T^[p] x₀ - xStar = P ^ p *ᵥ (x₀ - xStar)`. -/
theorem affineStep_iterate_sub_fixed (P : Matrix I I R) (c xStar x₀ : I → R)
    (hfix : P *ᵥ xStar + c = xStar) :
    ∀ p : ℕ, (fun x ↦ P *ᵥ x + c)^[p] x₀ - xStar = P ^ p *ᵥ (x₀ - xStar)
  | 0 => by simp
  | p + 1 => by
    rw [Function.iterate_succ_apply', pow_succ', ← mulVec_mulVec,
      ← affineStep_iterate_sub_fixed P c xStar x₀ hfix p, mulVec_sub]
    nth_rw 1 [← hfix]
    abel

/-- Exact one-step Aitken acceleration: if `P *ᵥ xStar + c = xStar` and `1 - P` is invertible, then
`aitkenAccel P x₀ (P *ᵥ x₀ + c) = xStar` for every initial vector `x₀` (regardless of whether `P`
is convergent or divergent). -/
theorem aitkenAccel_eq_fixed (P : Matrix I I R) (c xStar x₀ : I → R)
    (hfix : P *ᵥ xStar + c = xStar) (hunit : IsUnit (1 - P)) :
    aitkenAccel P x₀ (P *ᵥ x₀ + c) = xStar := by
  have hdet : IsUnit (1 - P).det := (isUnit_iff_isUnit_det _).mp hunit
  have hc : (P *ᵥ x₀ + c) - P *ᵥ x₀ = (1 - P) *ᵥ xStar := by
    rw [add_sub_cancel_left, sub_mulVec, one_mulVec]
    nth_rw 1 [← hfix]
    abel
  rw [aitkenAccel_def, hc, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- Exact Aitken acceleration from any two consecutive iterates `x^p` and `x^{p+1}` of an affine
fixed-point iteration `x ↦ P *ᵥ x + c`. -/
theorem aitkenAccel_iterate_eq_fixed (P : Matrix I I R) (c xStar x₀ : I → R)
    (hfix : P *ᵥ xStar + c = xStar) (hunit : IsUnit (1 - P)) (p : ℕ) :
    aitkenAccel P ((fun x ↦ P *ᵥ x + c)^[p] x₀) ((fun x ↦ P *ᵥ x + c)^[p + 1] x₀) = xStar := by
  rw [Function.iterate_succ_apply']
  exact aitkenAccel_eq_fixed P c xStar _ hfix hunit

end AitkenAcceleration

/-! ### 2. Index Restriction Matrices and Two-Subdomain RAS / RMS Operators -/

section IndexRestrictionDefs

variable {I R : Type*} [DecidableEq I] [CommRing R]

/-- Index restriction matrix `R_S : Matrix {i // i ∈ S} I R` picking out coordinates in `S`. -/
@[expose] def indexRestrict (S : Finset I) : Matrix {i // i ∈ S} I R :=
  of fun (i : {i // i ∈ S}) (j : I) ↦ if (i : I) = j then 1 else 0

/-- Definitional expansion of `Matrix.indexRestrict`. -/
theorem indexRestrict_def (S : Finset I) :
    (indexRestrict S : Matrix {i // i ∈ S} I R) =
      of fun (i : {i // i ∈ S}) (j : I) ↦ if (i : I) = j then 1 else 0 := rfl

@[simp, grind =]
theorem indexRestrict_apply (S : Finset I) (i : {i // i ∈ S}) (j : I) :
    (indexRestrict S : Matrix {i // i ∈ S} I R) i j = if (i : I) = j then 1 else 0 := rfl

@[simp, grind =]
theorem indexRestrict_transpose_mulVec (S : Finset I) (y : {i // i ∈ S} → R) (j : I) :
    ((indexRestrict S : Matrix {i // i ∈ S} I R)ᵀ *ᵥ y) j =
      if h : j ∈ S then y ⟨j, h⟩ else 0 := by
  simp only [mulVec, dotProduct, transpose_apply, indexRestrict_apply]
  by_cases hj : j ∈ S
  · rw [dite_eq_left_of_eq_true (eq_true hj), Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have hne : (b : I) ≠ j := fun h ↦ hb (Subtype.ext h)
      simp [hne]
    · simp
  · rw [dite_eq_right_of_eq_false (eq_false hj)]
    exact Finset.sum_eq_zero fun b _ ↦ by
      have hne : (b : I) ≠ j := fun h ↦ hj (h ▸ b.property)
      simp [hne]

/-- Partition-of-unity restriction matrix `\widetilde{R}_{W, O} : Matrix {i // i ∈ W} I R` that
keeps entries in the owned subset `O ⊆ W` and zeros out overlap coordinates `W \ O`. -/
@[expose] def pouRestrict (W O : Finset I) : Matrix {i // i ∈ W} I R :=
  of fun (i : {i // i ∈ W}) (j : I) ↦ if (i : I) = j ∧ j ∈ O then 1 else 0

/-- Definitional expansion of `Matrix.pouRestrict`. -/
theorem pouRestrict_def (W O : Finset I) :
    (pouRestrict W O : Matrix {i // i ∈ W} I R) =
      of fun (i : {i // i ∈ W}) (j : I) ↦ if (i : I) = j ∧ j ∈ O then 1 else 0 := rfl

@[simp, grind =]
theorem pouRestrict_apply (W O : Finset I) (i : {i // i ∈ W}) (j : I) :
    (pouRestrict W O : Matrix {i // i ∈ W} I R) i j =
      if (i : I) = j ∧ j ∈ O then 1 else 0 := rfl

@[simp, grind =]
theorem pouRestrict_transpose_mulVec (W O : Finset I) (hOW : O ⊆ W)
    (y : {i // i ∈ W} → R) (j : I) :
    ((pouRestrict W O : Matrix {i // i ∈ W} I R)ᵀ *ᵥ y) j =
      if h : j ∈ O then y ⟨j, hOW h⟩ else 0 := by
  simp only [mulVec, dotProduct, transpose_apply, pouRestrict_apply]
  by_cases hj : j ∈ O
  · rw [dite_eq_left_of_eq_true (eq_true hj), Finset.sum_eq_single ⟨j, hOW hj⟩]
    · simp [hj]
    · intro b _ hb
      have hne : (b : I) ≠ j := fun h ↦ hb (Subtype.ext h)
      simp [hne]
    · simp
  · rw [dite_eq_right_of_eq_false (eq_false hj)]
    exact Finset.sum_eq_zero fun b _ ↦ by simp [hj]

/-- Coordinate diagonal projection matrix `\Pi_O : Matrix I I R` onto `O : Finset I`. -/
@[expose] def coordProj (O : Finset I) : Matrix I I R :=
  diagonal fun i ↦ if i ∈ O then 1 else 0

/-- Definitional expansion of `Matrix.coordProj`. -/
theorem coordProj_def (O : Finset I) :
    (coordProj O : Matrix I I R) = diagonal fun i ↦ if i ∈ O then 1 else 0 := rfl

/-- Product identity `\widetilde{R}_{W, O}ᵀ * R_W = \Pi_O` whenever `O ⊆ W`. -/
theorem pouRestrict_transpose_mul_indexRestrict (W O : Finset I) (hOW : O ⊆ W) :
    (pouRestrict W O : Matrix {i // i ∈ W} I R)ᵀ * indexRestrict W = coordProj O := by
  ext i j
  rw [Matrix.mul_apply, coordProj_def, diagonal_apply]
  simp only [transpose_apply, pouRestrict_apply, indexRestrict_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ O
    · simp only [↓reduceIte, hi]
      rw [Finset.sum_eq_single (⟨i, hOW hi⟩ : {k // k ∈ W})]
      · simp
      · intro b _ hb
        have hne : (b : I) ≠ i := fun h ↦ hb (Subtype.ext h)
        simp [hne]
      · simp
    · simp only [↓reduceIte, hi]
      exact Finset.sum_eq_zero fun b _ ↦ by simp
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun b _ ↦ by
      by_cases hbi : (b : I) = i
      · have hbj : (b : I) ≠ j := hbi ▸ hij
        simp [hbj]
      · simp [hbi]

end IndexRestrictionDefs

section IndexRestrictions

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

@[simp, grind =]
theorem indexRestrict_mulVec (S : Finset I) (x : I → R) (i : {i // i ∈ S}) :
    ((indexRestrict S : Matrix {i // i ∈ S} I R) *ᵥ x) i = x i.val := by
  simp [mulVec, dotProduct]

@[simp, grind =]
theorem coordProj_mulVec (O : Finset I) (x : I → R) (j : I) :
    ((coordProj O : Matrix I I R) *ᵥ x) j = if j ∈ O then x j else 0 := by
  by_cases hj : j ∈ O <;> simp [coordProj_def, mulVec_diagonal, hj]

/-- Idempotence `\Pi_O * \Pi_O = \Pi_O`. -/
@[simp, grind =]
theorem coordProj_mul_self (O : Finset I) :
    (coordProj O : Matrix I I R) * coordProj O = coordProj O := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ O <;> simp [coordProj_def, hi]
  · simp [coordProj_def, hij]

/-- Disjointness `\Pi_{O_1} * \Pi_{O_2} = 0` when `O_1` and `O_2` are disjoint. -/
theorem coordProj_mul_coordProj_of_disjoint (O₁ O₂ : Finset I) (hdisj : Disjoint O₁ O₂) :
    (coordProj O₁ : Matrix I I R) * coordProj O₂ = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ O₁
    · have hi2 : i ∉ O₂ := Finset.disjoint_left.mp hdisj hi
      simp [coordProj_def, hi, hi2]
    · simp [coordProj_def, hi]
  · simp [coordProj_def, hij]

/-- Orthogonal vanishing `R_E * \widetilde{R}_{W, O}ᵀ = 0` whenever `E` and `O` are disjoint. -/
theorem indexRestrict_mul_pouRestrict_transpose_eq_zero (E W O : Finset I) (hdisj : Disjoint E O) :
    (indexRestrict E : Matrix {i // i ∈ E} I R) *
      (pouRestrict W O : Matrix {i // i ∈ W} I R)ᵀ = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [indexRestrict_apply, transpose_apply, pouRestrict_apply]
  by_cases hik : (i : I) = k
  · have hkO : k ∉ O := Finset.disjoint_left.mp hdisj (hik ▸ i.property)
    simp [hkO]
  · simp [hik]

/-- Orthogonal vanishing `R_E * \Pi_O = 0` whenever `E` and `O` are disjoint. -/
theorem indexRestrict_mul_coordProj_eq_zero (E O : Finset I) (hdisj : Disjoint E O) :
    (indexRestrict E : Matrix {i // i ∈ E} I R) * (coordProj O : Matrix I I R) = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [indexRestrict_apply, coordProj_def, diagonal_apply]
  by_cases hik : (i : I) = k
  · have hkO : k ∉ O := Finset.disjoint_left.mp hdisj (hik ▸ i.property)
    by_cases hkj : k = j
    · subst hkj; simp [hkO]
    · simp [hkj]
  · simp [hik]

/-- Partition-of-unity sum `\Pi_{O_1} + \Pi_{O_2} = 1` for a disjoint cover `O_1 ∪ O_2 = univ`. -/
theorem coordProj_add_coordProj_eq_one (O₁ O₂ : Finset I)
    (hdisj : Disjoint O₁ O₂) (hcover : O₁ ∪ O₂ = Finset.univ) :
    (coordProj O₁ : Matrix I I R) + coordProj O₂ = 1 := by
  ext i j
  rw [Matrix.add_apply, coordProj_def, coordProj_def, diagonal_apply, diagonal_apply,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hmem : i ∈ O₁ ∪ O₂ := by rw [hcover]; exact Finset.mem_univ i
    rcases Finset.mem_union.mp hmem with h1 | h2
    · have h2 : i ∉ O₂ := Finset.disjoint_left.mp hdisj h1
      simp [h1, h2]
    · have h1 : i ∉ O₁ := Finset.disjoint_right.mp hdisj h2
      simp [h1, h2]
  · simp [hij]

private lemma indexRestrict_mul_mul_indexRestrict_transpose_apply
    (H : Matrix I I R) (W E : Finset I) (i : {i // i ∈ W}) (j : {j // j ∈ E}) :
    ((indexRestrict W : Matrix {i // i ∈ W} I R) * H *
      (indexRestrict E : Matrix {j // j ∈ E} I R)ᵀ) i j = H i.val j.val := by
  rw [Matrix.mul_apply]
  trans ∑ l : I, H i.val l * (if (j : I) = l then (1 : R) else 0)
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_apply, transpose_apply, indexRestrict_apply]
    congr 1
    rw [Finset.sum_eq_single i.val]
    · simp
    · intro k _ hki
      have hne : (i : I) ≠ k := fun h ↦ hki h.symm
      simp [hne]
    · simp
  · rw [Finset.sum_eq_single j.val]
    · simp
    · intro l _ hlj
      have hne : (j : I) ≠ l := fun h ↦ hlj h.symm
      simp [hne]
    · simp

/-- Local subdomain matrix `A_W = R_W * H * R_Wᵀ`. -/
@[expose] def subdomainMatrix (H : Matrix I I R) (W : Finset I) :
    Matrix {i // i ∈ W} {i // i ∈ W} R :=
  indexRestrict W * H * (indexRestrict W)ᵀ

/-- Definitional expansion of `Matrix.subdomainMatrix`. -/
theorem subdomainMatrix_def (H : Matrix I I R) (W : Finset I) :
    subdomainMatrix H W = indexRestrict W * H * (indexRestrict W)ᵀ := rfl

@[simp, grind =]
theorem subdomainMatrix_apply (H : Matrix I I R) (W : Finset I)
    (i j : {i // i ∈ W}) :
    subdomainMatrix H W i j = H i.val j.val :=
  indexRestrict_mul_mul_indexRestrict_transpose_apply H W W i j

/-- External-to-subdomain coupling matrix `C_{W, E} = R_W * H * R_Eᵀ`. -/
@[expose] def couplingMatrix (H : Matrix I I R) (W E : Finset I) :
    Matrix {i // i ∈ W} {j // j ∈ E} R :=
  indexRestrict W * H * (indexRestrict E)ᵀ

/-- Definitional expansion of `Matrix.couplingMatrix`. -/
theorem couplingMatrix_def (H : Matrix I I R) (W E : Finset I) :
    couplingMatrix H W E = indexRestrict W * H * (indexRestrict E)ᵀ := rfl

@[simp, grind =]
theorem couplingMatrix_apply (H : Matrix I I R) (W E : Finset I)
    (i : {i // i ∈ W}) (j : {j // j ∈ E}) :
    couplingMatrix H W E i j = H i.val j.val :=
  indexRestrict_mul_mul_indexRestrict_transpose_apply H W E i j

/-- Restricted block-row identity: if `E` is disjoint from `W` and contains all external columns
`j ∉ W` with `H k j ≠ 0` (`k ∈ W`), then
`A_W *ᵥ (R_W *ᵥ x) + C_{W, E} *ᵥ (R_E *ᵥ x) = R_W *ᵥ (H *ᵥ x)`. -/
theorem subdomainMatrix_mulVec_add_couplingMatrix_mulVec
    (H : Matrix I I R) (W E : Finset I) (hdisj : Disjoint W E)
    (hext : ∀ k ∈ W, ∀ j ∉ W, H k j ≠ 0 → j ∈ E) (x : I → R) :
    subdomainMatrix H W *ᵥ (indexRestrict W *ᵥ x) +
      couplingMatrix H W E *ᵥ (indexRestrict E *ᵥ x) =
      indexRestrict W *ᵥ (H *ᵥ x) := by
  ext ⟨k, hk⟩
  rw [Pi.add_apply, indexRestrict_mulVec]
  have h1 : (subdomainMatrix H W *ᵥ (indexRestrict W *ᵥ x)) ⟨k, hk⟩ =
      ∑ j ∈ W, H k j * x j := by
    rw [mulVec, dotProduct]
    simpa [subdomainMatrix_apply, indexRestrict_mulVec] using
      Finset.sum_coe_sort W (fun j ↦ H k j * x j)
  have h2 : (couplingMatrix H W E *ᵥ (indexRestrict E *ᵥ x)) ⟨k, hk⟩ =
      ∑ j ∈ E, H k j * x j := by
    rw [mulVec, dotProduct]
    simpa [couplingMatrix_apply, indexRestrict_mulVec] using
      Finset.sum_coe_sort E (fun j ↦ H k j * x j)
  rw [h1, h2, ← Finset.sum_union hdisj, mulVec, dotProduct]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hjW : j ∉ W := fun h ↦ hj (Finset.mem_union_left _ h)
  have hjE : j ∉ E := fun h ↦ hj (Finset.mem_union_right _ h)
  have hH0 : H k j = 0 := by
    by_contra hne
    exact hjE (hext k hk j hjW hne)
  rw [hH0, zero_mul]

/-- Subdomain error propagation operator `P_i = -\widetilde{R}_{W, O}ᵀ * A_W⁻¹ * C_{W, E} * R_E`. -/
@[expose] noncomputable def rasSubdomainOp (H : Matrix I I R) (W O E : Finset I) : Matrix I I R :=
  -((pouRestrict W O)ᵀ * (subdomainMatrix H W)⁻¹ * couplingMatrix H W E * indexRestrict E)

/-- Definitional expansion of `Matrix.rasSubdomainOp`. -/
theorem rasSubdomainOp_def (H : Matrix I I R) (W O E : Finset I) :
    rasSubdomainOp H W O E =
      -((pouRestrict W O)ᵀ * (subdomainMatrix H W)⁻¹ * couplingMatrix H W E * indexRestrict E) :=
  rfl

/-- Nilpotency `P_i ^ 2 = 0` of a single subdomain RAS error operator when `E` is disjoint from
the owned subset `O`. -/
theorem rasSubdomainOp_sq_eq_zero (H : Matrix I I R) (W O E : Finset I)
    (hdisj : Disjoint E O) :
    rasSubdomainOp H W O E * rasSubdomainOp H W O E = 0 := by
  rw [rasSubdomainOp_def, neg_mul_neg]
  have h0 : (indexRestrict E : Matrix {i // i ∈ E} I R) *
      (pouRestrict W O : Matrix {i // i ∈ W} I R)ᵀ = 0 :=
    indexRestrict_mul_pouRestrict_transpose_eq_zero (R := R) E W O hdisj
  have hmid : (indexRestrict E : Matrix {i // i ∈ E} I R) *
      ((pouRestrict W O : Matrix {i // i ∈ W} I R)ᵀ * (subdomainMatrix H W)⁻¹ *
        couplingMatrix H W E * indexRestrict E) = (0 : Matrix {i // i ∈ E} I R) := by
    rw [Matrix.mul_assoc (pouRestrict W O)ᵀ, Matrix.mul_assoc (pouRestrict W O)ᵀ,
      ← Matrix.mul_assoc (indexRestrict E), h0, Matrix.zero_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hmid,
    Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]

/-- Orthogonality `P_i * \Pi_O = 0` when `E` is disjoint from `O`. -/
theorem rasSubdomainOp_mul_coordProj_eq_zero (H : Matrix I I R) (W O E : Finset I)
    (hdisj : Disjoint E O) :
    rasSubdomainOp H W O E * coordProj O = 0 := by
  rw [rasSubdomainOp_def, neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    indexRestrict_mul_coordProj_eq_zero E O hdisj, Matrix.mul_zero, Matrix.mul_zero,
    Matrix.mul_zero, neg_zero]

/-- Range support: `\Pi_O * P_i = P_i`. -/
theorem coordProj_mul_rasSubdomainOp (H : Matrix I I R) (W O E : Finset I) :
    coordProj O * rasSubdomainOp H W O E = rasSubdomainOp H W O E := by
  rw [rasSubdomainOp_def, mul_neg]
  congr 1
  simp only [← Matrix.mul_assoc]
  congr 3
  ext i j
  rw [Matrix.mul_apply, transpose_apply, pouRestrict_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hi : i ∈ O <;> simp [coordProj_def, hi]
  · intro k _ hki
    simp [coordProj_def, hki.symm]
  · simp

/-- Two-subdomain Restricted Additive Schwarz (RAS) error operator `P_RAS = P_1 + P_2`. -/
@[expose] noncomputable def rasErrorOp (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I) :
    Matrix I I R :=
  rasSubdomainOp H W₁ O₁ E₁ + rasSubdomainOp H W₂ O₂ E₂

/-- Definitional expansion of `Matrix.rasErrorOp`. -/
theorem rasErrorOp_def (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I) :
    rasErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ =
      rasSubdomainOp H W₁ O₁ E₁ + rasSubdomainOp H W₂ O₂ E₂ := rfl

/-- One step of the two-subdomain Restricted Additive Schwarz (RAS) iteration for `H *ᵥ x = b`. -/
@[expose] noncomputable def rasStep (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I)
    (b x : I → R) : I → R :=
  (pouRestrict W₁ O₁)ᵀ *ᵥ ((subdomainMatrix H W₁)⁻¹ *ᵥ
      (indexRestrict W₁ *ᵥ b - couplingMatrix H W₁ E₁ *ᵥ (indexRestrict E₁ *ᵥ x))) +
  (pouRestrict W₂ O₂)ᵀ *ᵥ ((subdomainMatrix H W₂)⁻¹ *ᵥ
      (indexRestrict W₂ *ᵥ b - couplingMatrix H W₂ E₂ *ᵥ (indexRestrict E₂ *ᵥ x)))

/-- Definitional expansion of `Matrix.rasStep`. -/
theorem rasStep_def (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I) (b x : I → R) :
    rasStep H W₁ O₁ E₁ W₂ O₂ E₂ b x =
      (pouRestrict W₁ O₁)ᵀ *ᵥ ((subdomainMatrix H W₁)⁻¹ *ᵥ
          (indexRestrict W₁ *ᵥ b - couplingMatrix H W₁ E₁ *ᵥ (indexRestrict E₁ *ᵥ x))) +
      (pouRestrict W₂ O₂)ᵀ *ᵥ ((subdomainMatrix H W₂)⁻¹ *ᵥ
          (indexRestrict W₂ *ᵥ b - couplingMatrix H W₂ E₂ *ᵥ (indexRestrict E₂ *ᵥ x))) := rfl

/-- Affine representation of `Matrix.rasStep`:
`rasStep H ... b x = rasErrorOp H ... *ᵥ x + rasStep H ... b 0`. -/
theorem rasStep_eq_affine (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I) (b x : I → R) :
    rasStep H W₁ O₁ E₁ W₂ O₂ E₂ b x =
      rasErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ x + rasStep H W₁ O₁ E₁ W₂ O₂ E₂ b 0 := by
  rw [rasStep_def, rasStep_def, rasErrorOp_def, add_mulVec, rasSubdomainOp_def, rasSubdomainOp_def]
  simp only [mulVec_zero, sub_zero, mulVec_sub, neg_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  abel

private lemma subdomain_update_exact (H : Matrix I I R) (W O E : Finset I)
    (hOW : O ⊆ W) (hWE : Disjoint W E)
    (hext : ∀ k ∈ W, ∀ j ∉ W, H k j ≠ 0 → j ∈ E)
    (hA : IsUnit (subdomainMatrix H W)) (b xStar : I → R) (hsol : H *ᵥ xStar = b) :
    (pouRestrict W O)ᵀ *ᵥ ((subdomainMatrix H W)⁻¹ *ᵥ
      (indexRestrict W *ᵥ b - couplingMatrix H W E *ᵥ (indexRestrict E *ᵥ xStar))) =
      coordProj O *ᵥ xStar := by
  have hsub : indexRestrict W *ᵥ b - couplingMatrix H W E *ᵥ (indexRestrict E *ᵥ xStar) =
      subdomainMatrix H W *ᵥ (indexRestrict W *ᵥ xStar) := by
    rw [← hsol, ← subdomainMatrix_mulVec_add_couplingMatrix_mulVec H W E hWE hext xStar,
      add_sub_cancel_right]
  have hinv : (subdomainMatrix H W)⁻¹ *ᵥ (subdomainMatrix H W *ᵥ (indexRestrict W *ᵥ xStar)) =
      indexRestrict W *ᵥ xStar := by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA), one_mulVec]
  rw [hsub, hinv, mulVec_mulVec, pouRestrict_transpose_mul_indexRestrict W O hOW]

/-- Every exact solution `H *ᵥ xStar = b` is a fixed point of the two-subdomain RAS iteration. -/
theorem rasStep_fixed (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I)
    (hO₁W₁ : O₁ ⊆ W₁) (hO₂W₂ : O₂ ⊆ W₂)
    (hOdisj : Disjoint O₁ O₂) (hOcover : O₁ ∪ O₂ = Finset.univ)
    (hW₁E₁ : Disjoint W₁ E₁) (hW₂E₂ : Disjoint W₂ E₂)
    (hext₁ : ∀ k ∈ W₁, ∀ j ∉ W₁, H k j ≠ 0 → j ∈ E₁)
    (hext₂ : ∀ k ∈ W₂, ∀ j ∉ W₂, H k j ≠ 0 → j ∈ E₂)
    (hA₁ : IsUnit (subdomainMatrix H W₁)) (hA₂ : IsUnit (subdomainMatrix H W₂))
    (b xStar : I → R) (hsol : H *ᵥ xStar = b) :
    rasStep H W₁ O₁ E₁ W₂ O₂ E₂ b xStar = xStar := by
  rw [rasStep_def,
    subdomain_update_exact H W₁ O₁ E₁ hO₁W₁ hW₁E₁ hext₁ hA₁ b xStar hsol,
    subdomain_update_exact H W₂ O₂ E₂ hO₂W₂ hW₂E₂ hext₂ hA₂ b xStar hsol,
    ← add_mulVec, coordProj_add_coordProj_eq_one O₁ O₂ hOdisj hOcover, one_mulVec]

/-- Pure linear error recurrence `rasStep ... b x - xStar = P_RAS *ᵥ (x - xStar)` for RAS. -/
theorem rasStep_sub_fixed (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I)
    (hO₁W₁ : O₁ ⊆ W₁) (hO₂W₂ : O₂ ⊆ W₂)
    (hOdisj : Disjoint O₁ O₂) (hOcover : O₁ ∪ O₂ = Finset.univ)
    (hW₁E₁ : Disjoint W₁ E₁) (hW₂E₂ : Disjoint W₂ E₂)
    (hext₁ : ∀ k ∈ W₁, ∀ j ∉ W₁, H k j ≠ 0 → j ∈ E₁)
    (hext₂ : ∀ k ∈ W₂, ∀ j ∉ W₂, H k j ≠ 0 → j ∈ E₂)
    (hA₁ : IsUnit (subdomainMatrix H W₁)) (hA₂ : IsUnit (subdomainMatrix H W₂))
    (b xStar x : I → R) (hsol : H *ᵥ xStar = b) :
    rasStep H W₁ O₁ E₁ W₂ O₂ E₂ b x - xStar =
      rasErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ (x - xStar) := by
  have hfix := rasStep_fixed H W₁ O₁ E₁ W₂ O₂ E₂ hO₁W₁ hO₂W₂ hOdisj hOcover hW₁E₁ hW₂E₂
    hext₁ hext₂ hA₁ hA₂ b xStar hsol
  rw [rasStep_eq_affine] at hfix ⊢
  rw [mulVec_sub]
  nth_rw 1 [← hfix]
  abel

/-- Two-subdomain Restricted Multiplicative Schwarz (RMS) error operator
`P_RMS = P_1 + P_2 * (P_1 + \Pi_{O_2})`. -/
@[expose] noncomputable def rmsErrorOp (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I) :
    Matrix I I R :=
  rasSubdomainOp H W₁ O₁ E₁ +
    rasSubdomainOp H W₂ O₂ E₂ * (rasSubdomainOp H W₁ O₁ E₁ + coordProj O₂)

/-- Definitional expansion of `Matrix.rmsErrorOp`. -/
theorem rmsErrorOp_def (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I) :
    rmsErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ =
      rasSubdomainOp H W₁ O₁ E₁ +
        rasSubdomainOp H W₂ O₂ E₂ * (rasSubdomainOp H W₁ O₁ E₁ + coordProj O₂) := rfl

/-- One step of the two-subdomain Restricted Multiplicative Schwarz (RMS) iteration: update
subdomain 1 on `O₁` while keeping `O₂`, then update subdomain 2 using the intermediate iterate. -/
@[expose] noncomputable def rmsStep (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I)
    (b x : I → R) : I → R :=
  let x₁ := (pouRestrict W₁ O₁)ᵀ *ᵥ ((subdomainMatrix H W₁)⁻¹ *ᵥ
      (indexRestrict W₁ *ᵥ b - couplingMatrix H W₁ E₁ *ᵥ (indexRestrict E₁ *ᵥ x)))
  let xHalf := x₁ + coordProj O₂ *ᵥ x
  x₁ + (pouRestrict W₂ O₂)ᵀ *ᵥ ((subdomainMatrix H W₂)⁻¹ *ᵥ
      (indexRestrict W₂ *ᵥ b - couplingMatrix H W₂ E₂ *ᵥ (indexRestrict E₂ *ᵥ xHalf)))

/-- Definitional expansion of `Matrix.rmsStep`. -/
theorem rmsStep_def (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I) (b x : I → R) :
    rmsStep H W₁ O₁ E₁ W₂ O₂ E₂ b x =
      let x₁ := (pouRestrict W₁ O₁)ᵀ *ᵥ ((subdomainMatrix H W₁)⁻¹ *ᵥ
          (indexRestrict W₁ *ᵥ b - couplingMatrix H W₁ E₁ *ᵥ (indexRestrict E₁ *ᵥ x)))
      let xHalf := x₁ + coordProj O₂ *ᵥ x
      x₁ + (pouRestrict W₂ O₂)ᵀ *ᵥ ((subdomainMatrix H W₂)⁻¹ *ᵥ
          (indexRestrict W₂ *ᵥ b - couplingMatrix H W₂ E₂ *ᵥ (indexRestrict E₂ *ᵥ xHalf))) := rfl

/-- Simplification `P_RMS = P_1 + P_2 * P_1` whenever `E₂` is disjoint from `O₂`. -/
theorem rmsErrorOp_eq_add_mul (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I)
    (hE₂O₂ : Disjoint E₂ O₂) :
    rmsErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ =
      rasSubdomainOp H W₁ O₁ E₁ + rasSubdomainOp H W₂ O₂ E₂ * rasSubdomainOp H W₁ O₁ E₁ := by
  rw [rmsErrorOp_def, Matrix.mul_add,
    rasSubdomainOp_mul_coordProj_eq_zero H W₂ O₂ E₂ hE₂O₂, add_zero]

/-- Two-subdomain square identity `P_RAS ^ 2 = P_1 * P_2 + P_2 * P_1` when `E_i ∩ O_i = ∅`. -/
theorem rasErrorOp_sq_eq_add (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I)
    (hE₁O₁ : Disjoint E₁ O₁) (hE₂O₂ : Disjoint E₂ O₂) :
    rasErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ ^ 2 =
      rasSubdomainOp H W₁ O₁ E₁ * rasSubdomainOp H W₂ O₂ E₂ +
      rasSubdomainOp H W₂ O₂ E₂ * rasSubdomainOp H W₁ O₁ E₁ := by
  rw [sq, rasErrorOp_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    rasSubdomainOp_sq_eq_zero H W₁ O₁ E₁ hE₁O₁,
    rasSubdomainOp_sq_eq_zero H W₂ O₂ E₂ hE₂O₂, zero_add, add_zero]

/-- Power formula `P_RMS ^ (k + 1) = P_1 * (P_2 * P_1)^k + (P_2 * P_1)^(k + 1)` when
`E₁ ∩ O₁ = ∅` and `E₂ ∩ O₂ = ∅`. -/
theorem rmsErrorOp_pow_succ (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I)
    (hE₁O₁ : Disjoint E₁ O₁) (hE₂O₂ : Disjoint E₂ O₂) :
    ∀ k : ℕ, rmsErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ ^ (k + 1) =
      rasSubdomainOp H W₁ O₁ E₁ * (rasSubdomainOp H W₂ O₂ E₂ * rasSubdomainOp H W₁ O₁ E₁) ^ k +
      (rasSubdomainOp H W₂ O₂ E₂ * rasSubdomainOp H W₁ O₁ E₁) ^ (k + 1)
  | 0 => by
    simp only [Nat.zero_add, pow_one, pow_zero, Matrix.mul_one]
    exact rmsErrorOp_eq_add_mul H W₁ O₁ E₁ W₂ O₂ E₂ hE₂O₂
  | k + 1 => by
    set P₁ := rasSubdomainOp H W₁ O₁ E₁
    set P₂ := rasSubdomainOp H W₂ O₂ E₂
    have hP₁ : P₁ * P₁ = 0 := rasSubdomainOp_sq_eq_zero H W₁ O₁ E₁ hE₁O₁
    have hrms : rmsErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ = P₁ + P₂ * P₁ :=
      rmsErrorOp_eq_add_mul H W₁ O₁ E₁ W₂ O₂ E₂ hE₂O₂
    rw [pow_succ, rmsErrorOp_pow_succ H W₁ O₁ E₁ W₂ O₂ E₂ hE₁O₁ hE₂O₂ k, hrms]
    have h1 : P₁ * (P₂ * P₁) ^ k * P₁ = 0 := by
      cases k with
      | zero => simp [hP₁]
      | succ m =>
        rw [pow_succ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hP₁,
          Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    have h2 : (P₂ * P₁) ^ (k + 1) * P₁ = 0 := by
      rw [pow_succ, Matrix.mul_assoc, Matrix.mul_assoc, hP₁, Matrix.mul_zero, Matrix.mul_zero]
    have h3 : P₁ * (P₂ * P₁) ^ k * (P₂ * P₁) = P₁ * (P₂ * P₁) ^ (k + 1) := by
      rw [pow_succ, Matrix.mul_assoc]
    have h4 : (P₂ * P₁) ^ (k + 1) * (P₂ * P₁) = (P₂ * P₁) ^ (k + 2) :=
      (pow_succ (P₂ * P₁) (k + 1)).symm
    change (P₁ * (P₂ * P₁) ^ k + (P₂ * P₁) ^ (k + 1)) * (P₁ + P₂ * P₁) =
      P₁ * (P₂ * P₁) ^ (k + 1) + (P₂ * P₁) ^ (k + 2)
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h3, h4, zero_add, zero_add]

/-- Affine representation of `Matrix.rmsStep`:
`rmsStep H ... b x = rmsErrorOp H ... *ᵥ x + rmsStep H ... b 0`. -/
theorem rmsStep_eq_affine (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I) (b x : I → R) :
    rmsStep H W₁ O₁ E₁ W₂ O₂ E₂ b x =
      rmsErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ x + rmsStep H W₁ O₁ E₁ W₂ O₂ E₂ b 0 := by
  rw [rmsStep_def, rmsStep_def, rmsErrorOp_def]
  dsimp only
  simp only [mulVec_zero, sub_zero, add_zero, mulVec_add, mulVec_sub, add_mulVec,
    rasSubdomainOp_def, neg_mulVec, mulVec_mulVec, Matrix.mul_add, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- Every exact solution `H *ᵥ xStar = b` is a fixed point of the two-subdomain RMS iteration. -/
theorem rmsStep_fixed (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I)
    (hO₁W₁ : O₁ ⊆ W₁) (hO₂W₂ : O₂ ⊆ W₂)
    (hOdisj : Disjoint O₁ O₂) (hOcover : O₁ ∪ O₂ = Finset.univ)
    (hW₁E₁ : Disjoint W₁ E₁) (hW₂E₂ : Disjoint W₂ E₂)
    (hext₁ : ∀ k ∈ W₁, ∀ j ∉ W₁, H k j ≠ 0 → j ∈ E₁)
    (hext₂ : ∀ k ∈ W₂, ∀ j ∉ W₂, H k j ≠ 0 → j ∈ E₂)
    (hA₁ : IsUnit (subdomainMatrix H W₁)) (hA₂ : IsUnit (subdomainMatrix H W₂))
    (b xStar : I → R) (hsol : H *ᵥ xStar = b) :
    rmsStep H W₁ O₁ E₁ W₂ O₂ E₂ b xStar = xStar := by
  have h1 := subdomain_update_exact H W₁ O₁ E₁ hO₁W₁ hW₁E₁ hext₁ hA₁ b xStar hsol
  have hhalf : coordProj O₁ *ᵥ xStar + coordProj O₂ *ᵥ xStar = xStar := by
    rw [← add_mulVec, coordProj_add_coordProj_eq_one O₁ O₂ hOdisj hOcover, one_mulVec]
  have h2 := subdomain_update_exact H W₂ O₂ E₂ hO₂W₂ hW₂E₂ hext₂ hA₂ b xStar hsol
  rw [rmsStep_def]
  dsimp only
  rw [h1, hhalf, h2, hhalf]

/-- Pure linear error recurrence `rmsStep ... b x - xStar = P_RMS *ᵥ (x - xStar)` for RMS. -/
theorem rmsStep_sub_fixed (H : Matrix I I R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I)
    (hO₁W₁ : O₁ ⊆ W₁) (hO₂W₂ : O₂ ⊆ W₂)
    (hOdisj : Disjoint O₁ O₂) (hOcover : O₁ ∪ O₂ = Finset.univ)
    (hW₁E₁ : Disjoint W₁ E₁) (hW₂E₂ : Disjoint W₂ E₂)
    (hext₁ : ∀ k ∈ W₁, ∀ j ∉ W₁, H k j ≠ 0 → j ∈ E₁)
    (hext₂ : ∀ k ∈ W₂, ∀ j ∉ W₂, H k j ≠ 0 → j ∈ E₂)
    (hA₁ : IsUnit (subdomainMatrix H W₁)) (hA₂ : IsUnit (subdomainMatrix H W₂))
    (b xStar x : I → R) (hsol : H *ᵥ xStar = b) :
    rmsStep H W₁ O₁ E₁ W₂ O₂ E₂ b x - xStar =
      rmsErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ (x - xStar) := by
  have hfix := rmsStep_fixed H W₁ O₁ E₁ W₂ O₂ E₂ hO₁W₁ hO₂W₂ hOdisj hOcover hW₁E₁ hW₂E₂
    hext₁ hext₂ hA₁ hA₂ b xStar hsol
  rw [rmsStep_eq_affine] at hfix ⊢
  rw [mulVec_sub]
  nth_rw 1 [← hfix]
  abel

end IndexRestrictions

/-! ### 3. Exact RAS–RMS Spectral Square Correspondence over a Field -/

section SpectralSquare

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

private lemma coordProj_mulVec_eq_self_of_mul_rasSubdomainOp
    (H : Matrix I I K) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I)
    {c : K} (hc : c ≠ 0) {u : I → K}
    (heig : (rasSubdomainOp H W₂ O₂ E₂ * rasSubdomainOp H W₁ O₁ E₁) *ᵥ u = c • u) :
    coordProj O₂ *ᵥ u = u := by
  have h := congrArg (coordProj O₂ *ᵥ ·) heig
  rw [mulVec_mulVec, ← Matrix.mul_assoc, coordProj_mul_rasSubdomainOp, heig, mulVec_smul] at h
  exact (smul_right_injective (I → K) hc h).symm

private lemma rasSubdomainOp_mulVec_add_smul_ne_zero
    (H : Matrix I I K) (W₁ O₁ E₁ O₂ : Finset I) (hOdisj : Disjoint O₁ O₂)
    {c : K} (hc : c ≠ 0) {u : I → K} (hu : u ≠ 0) (huO₂ : coordProj O₂ *ᵥ u = u) :
    rasSubdomainOp H W₁ O₁ E₁ *ᵥ u + c • u ≠ 0 := by
  intro hw0
  have hproj := congrArg (coordProj O₂ *ᵥ ·) hw0
  have hdisj : (coordProj O₂ : Matrix I I K) * coordProj O₁ = 0 :=
    coordProj_mul_coordProj_of_disjoint O₂ O₁ hOdisj.symm
  rw [mulVec_add, mulVec_mulVec, ← coordProj_mul_rasSubdomainOp H W₁ O₁ E₁, ← Matrix.mul_assoc,
    hdisj, Matrix.zero_mul, zero_mulVec, zero_add, mulVec_smul, huO₂, mulVec_zero] at hproj
  exact hu ((smul_eq_zero.mp hproj).resolve_left hc)

/-- Every nonzero eigenvalue `mu` of `P_2 * P_1` is an eigenvalue of `P_RMS = P_1 + P_2 * P_1`. -/
theorem rmsErrorOp_eigenvalue_of_mul (H : Matrix I I K) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I)
    (hOdisj : Disjoint O₁ O₂) (hE₁O₁ : Disjoint E₁ O₁) (hE₂O₂ : Disjoint E₂ O₂)
    {mu : K} (hmu : mu ≠ 0) {u : I → K} (hu : u ≠ 0)
    (heig : (rasSubdomainOp H W₂ O₂ E₂ * rasSubdomainOp H W₁ O₁ E₁) *ᵥ u = mu • u) :
    ∃ w : I → K, w ≠ 0 ∧ rmsErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ w = mu • w := by
  set P₁ := rasSubdomainOp H W₁ O₁ E₁
  set P₂ := rasSubdomainOp H W₂ O₂ E₂
  have hP₁_sq : P₁ * P₁ = 0 := rasSubdomainOp_sq_eq_zero H W₁ O₁ E₁ hE₁O₁
  have hu_O₂ : coordProj O₂ *ᵥ u = u :=
    coordProj_mulVec_eq_self_of_mul_rasSubdomainOp H W₁ O₁ E₁ W₂ O₂ E₂ hmu heig
  have hP₂P₁P₁ : (P₂ * P₁) *ᵥ (P₁ *ᵥ u) = 0 := by
    rw [mulVec_mulVec, Matrix.mul_assoc, hP₁_sq, Matrix.mul_zero, zero_mulVec]
  refine ⟨P₁ *ᵥ u + mu • u,
    rasSubdomainOp_mulVec_add_smul_ne_zero H W₁ O₁ E₁ O₂ hOdisj hmu hu hu_O₂, ?_⟩
  rw [rmsErrorOp_eq_add_mul H W₁ O₁ E₁ W₂ O₂ E₂ hE₂O₂]
  change (P₁ + P₂ * P₁) *ᵥ (P₁ *ᵥ u + mu • u) = mu • (P₁ *ᵥ u + mu • u)
  rw [add_mulVec, mulVec_add, mulVec_add, mulVec_mulVec, hP₁_sq, zero_mulVec, zero_add,
    mulVec_smul, hP₂P₁P₁, zero_add, mulVec_smul, heig, smul_add]

/-- Every nonzero eigenvalue `lam` of `P_RAS = P_1 + P_2` squares to an eigenvalue `lam ^ 2` of
`P_2 * P_1` and of `P_RMS = P_1 + P_2 * P_1`. -/
theorem rasErrorOp_eigenvalue_sq_rmsErrorOp (H : Matrix I I K) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I)
    (hOdisj : Disjoint O₁ O₂) (hOcover : O₁ ∪ O₂ = Finset.univ)
    (hE₁O₁ : Disjoint E₁ O₁) (hE₂O₂ : Disjoint E₂ O₂)
    {lam : K} (hlam : lam ≠ 0) {v : I → K} (hv : v ≠ 0)
    (heig : rasErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ v = lam • v) :
    ∃ u : I → K, u ≠ 0 ∧
      (rasSubdomainOp H W₂ O₂ E₂ * rasSubdomainOp H W₁ O₁ E₁) *ᵥ u = (lam ^ 2) • u ∧
      ∃ w : I → K, w ≠ 0 ∧ rmsErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ w = (lam ^ 2) • w := by
  set P₁ := rasSubdomainOp H W₁ O₁ E₁
  set P₂ := rasSubdomainOp H W₂ O₂ E₂
  -- Step 1: Project `(P₁ + P₂) *ᵥ v = lam • v` onto `O₁` and `O₂`.
  have hP₁_proj : coordProj O₁ * P₁ = P₁ := coordProj_mul_rasSubdomainOp H W₁ O₁ E₁
  have hP₂_proj : coordProj O₂ * P₂ = P₂ := coordProj_mul_rasSubdomainOp H W₂ O₂ E₂
  have hproj_disj₁₂ : (coordProj O₁ : Matrix I I K) * coordProj O₂ = 0 :=
    coordProj_mul_coordProj_of_disjoint O₁ O₂ hOdisj
  have hproj_disj₂₁ : (coordProj O₂ : Matrix I I K) * coordProj O₁ = 0 :=
    coordProj_mul_coordProj_of_disjoint O₂ O₁ hOdisj.symm
  have hP₁_part : P₁ *ᵥ v = lam • (coordProj O₁ *ᵥ v) := by
    have h := congrArg (coordProj O₁ *ᵥ ·) heig
    rw [rasErrorOp_def] at h
    change coordProj O₁ *ᵥ ((P₁ + P₂) *ᵥ v) = coordProj O₁ *ᵥ (lam • v) at h
    rw [add_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec,
      hP₁_proj, ← hP₂_proj, ← Matrix.mul_assoc, hproj_disj₁₂, Matrix.zero_mul,
      zero_mulVec, add_zero, mulVec_smul] at h
    exact h
  have hP₂_part : P₂ *ᵥ v = lam • (coordProj O₂ *ᵥ v) := by
    have h := congrArg (coordProj O₂ *ᵥ ·) heig
    rw [rasErrorOp_def] at h
    change coordProj O₂ *ᵥ ((P₁ + P₂) *ᵥ v) = coordProj O₂ *ᵥ (lam • v) at h
    rw [add_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec,
      hP₂_proj, ← hP₁_proj, ← Matrix.mul_assoc, hproj_disj₂₁, Matrix.zero_mul,
      zero_mulVec, zero_add, mulVec_smul] at h
    exact h
  -- Step 2: Decompose `v = Π_{O₁} v + Π_{O₂} v` and obtain the alternating relations.
  have hdecomp : coordProj O₁ *ᵥ v + coordProj O₂ *ᵥ v = v := by
    rw [← add_mulVec, coordProj_add_coordProj_eq_one O₁ O₂ hOdisj hOcover, one_mulVec]
  have hP₁_O₁ : P₁ *ᵥ (coordProj O₁ *ᵥ v) = 0 := by
    rw [mulVec_mulVec, rasSubdomainOp_mul_coordProj_eq_zero H W₁ O₁ E₁ hE₁O₁, zero_mulVec]
  have hP₂_O₂ : P₂ *ᵥ (coordProj O₂ *ᵥ v) = 0 := by
    rw [mulVec_mulVec, rasSubdomainOp_mul_coordProj_eq_zero H W₂ O₂ E₂ hE₂O₂, zero_mulVec]
  have hP₁v₂ : P₁ *ᵥ (coordProj O₂ *ᵥ v) = lam • (coordProj O₁ *ᵥ v) := by
    have h := congrArg (P₁ *ᵥ ·) hdecomp
    rw [mulVec_add, hP₁_O₁, zero_add] at h
    exact h.trans hP₁_part
  have hP₂v₁ : P₂ *ᵥ (coordProj O₁ *ᵥ v) = lam • (coordProj O₂ *ᵥ v) := by
    have h := congrArg (P₂ *ᵥ ·) hdecomp
    rw [mulVec_add, hP₂_O₂, add_zero] at h
    exact h.trans hP₂_part
  -- Step 3: Show `u = Π_{O₂} v` is a nonzero `lam ^ 2`-eigenvector of `P₂ * P₁`
  -- and lift it to `P_RMS`.
  set u := coordProj O₂ *ᵥ v
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hv₁0 : coordProj O₁ *ᵥ v = 0 := by
      have h := hP₁v₂
      rw [hu0, mulVec_zero] at h
      exact (smul_eq_zero.mp h.symm).resolve_left hlam
    apply hv
    rw [← hdecomp, hv₁0, hu0, add_zero]
  have hu_eig : (P₂ * P₁) *ᵥ u = (lam ^ 2) • u := by
    rw [← mulVec_mulVec, hP₁v₂, mulVec_smul, hP₂v₁, smul_smul, sq]
  exact ⟨u, hu_ne, hu_eig,
    rmsErrorOp_eigenvalue_of_mul H W₁ O₁ E₁ W₂ O₂ E₂ hOdisj hE₁O₁ hE₂O₂
      (pow_ne_zero 2 hlam) hu_ne hu_eig⟩

/-- Every square root `lam` of a nonzero eigenvalue `mu` of `P_2 * P_1` is an eigenvalue of
`P_RAS = P_1 + P_2`. -/
theorem rasErrorOp_eigenvalue_of_sq_mul (H : Matrix I I K) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset I)
    (hOdisj : Disjoint O₁ O₂) (hE₁O₁ : Disjoint E₁ O₁) (hE₂O₂ : Disjoint E₂ O₂)
    {lam : K} (hlam : lam ≠ 0) {u : I → K} (hu : u ≠ 0)
    (heig : (rasSubdomainOp H W₂ O₂ E₂ * rasSubdomainOp H W₁ O₁ E₁) *ᵥ u = (lam ^ 2) • u) :
    ∃ v : I → K, v ≠ 0 ∧ rasErrorOp H W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ v = lam • v := by
  set P₁ := rasSubdomainOp H W₁ O₁ E₁
  set P₂ := rasSubdomainOp H W₂ O₂ E₂
  have hP₁_sq : P₁ * P₁ = 0 := rasSubdomainOp_sq_eq_zero H W₁ O₁ E₁ hE₁O₁
  have hu_O₂ : coordProj O₂ *ᵥ u = u :=
    coordProj_mulVec_eq_self_of_mul_rasSubdomainOp H W₁ O₁ E₁ W₂ O₂ E₂ (pow_ne_zero 2 hlam) heig
  have hP₂_u : P₂ *ᵥ u = 0 := by
    rw [← hu_O₂, mulVec_mulVec, rasSubdomainOp_mul_coordProj_eq_zero H W₂ O₂ E₂ hE₂O₂, zero_mulVec]
  refine ⟨P₁ *ᵥ u + lam • u,
    rasSubdomainOp_mulVec_add_smul_ne_zero H W₁ O₁ E₁ O₂ hOdisj hlam hu hu_O₂, ?_⟩
  rw [rasErrorOp_def]
  change (P₁ + P₂) *ᵥ (P₁ *ᵥ u + lam • u) = lam • (P₁ *ᵥ u + lam • u)
  rw [add_mulVec, mulVec_add, mulVec_add, mulVec_mulVec, hP₁_sq, zero_mulVec,
    zero_add, mulVec_smul, mulVec_mulVec, heig, mulVec_smul, hP₂_u, smul_zero, add_zero,
    smul_add, smul_smul, ← sq]

end SpectralSquare

/-! ### 4. Lower-Bidiagonal Block Multi-Step Systems and Forward Substitution -/

section BlockLowerBidiagDefs

variable {d R : Type*} [DecidableEq d] [CommRing R]

/-- The `(m + 1) × (m + 1)` block lower-bidiagonal multi-step matrix on `Fin (m + 1) × d` with
`(0, 0)` block `1`, diagonal blocks `H` at `(j + 1, j + 1)`, and subdiagonal blocks `-Θ` at
`(j + 1, j)` (`0 ≤ j < m`). -/
@[expose] def blockLowerBidiag (m : ℕ) (H Θ : Matrix d d R) :
    Matrix (Fin (m + 1) × d) (Fin (m + 1) × d) R :=
  of fun p q ↦
    if p.1 = q.1 then
      if p.1.val = 0 then (1 : Matrix d d R) p.2 q.2 else H p.2 q.2
    else if p.1.val = q.1.val + 1 then -Θ p.2 q.2
    else 0

/-- Definitional expansion of `Matrix.blockLowerBidiag`. -/
theorem blockLowerBidiag_def (m : ℕ) (H Θ : Matrix d d R) :
    blockLowerBidiag m H Θ =
      of fun p q ↦
        if p.1 = q.1 then
          if p.1.val = 0 then (1 : Matrix d d R) p.2 q.2 else H p.2 q.2
        else if p.1.val = q.1.val + 1 then -Θ p.2 q.2
        else 0 := rfl

@[simp, grind =]
theorem blockLowerBidiag_apply_zero (m : ℕ) (H Θ : Matrix d d R) (i j : d) :
    blockLowerBidiag m H Θ (0, i) (0, j) = (1 : Matrix d d R) i j := by
  simp [blockLowerBidiag_def]

@[simp, grind =]
theorem blockLowerBidiag_apply_diag_succ (m : ℕ) (H Θ : Matrix d d R) (k : Fin m) (i j : d) :
    blockLowerBidiag m H Θ (k.succ, i) (k.succ, j) = H i j := by
  simp [blockLowerBidiag_def]

@[simp, grind =]
theorem blockLowerBidiag_apply_subdiag (m : ℕ) (H Θ : Matrix d d R) (k : Fin m) (i j : d) :
    blockLowerBidiag m H Θ (k.succ, i) (k.castSucc, j) = -Θ i j := by
  have hne : k.succ ≠ k.castSucc := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp [blockLowerBidiag_def, hne]

/-- Block lower-triangularity of `blockLowerBidiag m H Θ` under `OrderDual.toDual ∘ Prod.fst`. -/
theorem blockLowerBidiag_blockTriangular (m : ℕ) (H Θ : Matrix d d R) :
    (blockLowerBidiag m H Θ).BlockTriangular (fun p : Fin (m + 1) × d ↦ OrderDual.toDual p.1) := by
  intro p q hpq
  have hlt : p.1 < q.1 := OrderDual.toDual_lt_toDual.mp hpq
  have hne : p.1 ≠ q.1 := ne_of_lt hlt
  have hne2 : p.1.val ≠ q.1.val + 1 := by omega
  simp [blockLowerBidiag_def, hne, hne2]

end BlockLowerBidiagDefs

section BlockLowerBidiagonal

variable {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R]

/-- Top block row of `blockLowerBidiag m H Θ *ᵥ w` equals `w 0`. -/
theorem blockLowerBidiag_mulVec_zero (m : ℕ) (H Θ : Matrix d d R)
    (w : Fin (m + 1) × d → R) (i : d) :
    (blockLowerBidiag m H Θ *ᵥ w) (0, i) = w (0, i) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp only [blockLowerBidiag_apply_zero]
    exact congrFun (one_mulVec (fun j ↦ w (0, j))) i
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (0 : Fin (m + 1)) ≠ b := hb.symm
    simp [blockLowerBidiag_def, hne]
  · simp

/-- Block row `k.succ` of `blockLowerBidiag m H Θ *ᵥ w` equals
`H *ᵥ (fun j ↦ w (k.succ, j)) - Θ *ᵥ (fun j ↦ w (k.castSucc, j))`. -/
theorem blockLowerBidiag_mulVec_succ (m : ℕ) (H Θ : Matrix d d R)
    (w : Fin (m + 1) × d → R) (k : Fin m) (i : d) :
    (blockLowerBidiag m H Θ *ᵥ w) (k.succ, i) =
      (H *ᵥ fun j ↦ w (k.succ, j)) i - (Θ *ᵥ fun j ↦ w (k.castSucc, j)) i := by
  have hne : k.castSucc ≠ k.succ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_add k.castSucc k.succ hne]
  · simp only [blockLowerBidiag_apply_subdiag, blockLowerBidiag_apply_diag_succ, neg_mul,
      Finset.sum_neg_distrib]
    ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 : k.succ ≠ b := hb.2.symm
    have h3 : (k : ℕ) ≠ (b : ℕ) := by
      intro heq
      apply hb.1
      exact Fin.ext (by simp [heq])
    simp [blockLowerBidiag_def, h1, h3]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact determinant identity `det (blockLowerBidiag m H Θ) = (det H) ^ m`. -/
theorem det_blockLowerBidiag (m : ℕ) (H Θ : Matrix d d R) :
    (blockLowerBidiag m H Θ).det = H.det ^ m := by
  by_cases hne : Nonempty d
  · -- Step 1: Apply block-triangular determinant factorization along `OrderDual.toDual ∘ Prod.fst`.
    have htri := blockLowerBidiag_blockTriangular m H Θ
    rw [htri.det]
    have himg : Finset.image (fun p : Fin (m + 1) × d ↦ OrderDual.toDual p.1) Finset.univ =
        Finset.univ := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      obtain ⟨i₀⟩ := hne
      exact ⟨(OrderDual.ofDual a, i₀), rfl⟩
    rw [himg]
    -- Step 2: Reindex each diagonal block to `d` and evaluate its determinant.
    have hprod : ∏ k : (Fin (m + 1))ᵒᵈ,
        ((blockLowerBidiag m H Θ).toSquareBlock
          (fun p : Fin (m + 1) × d ↦ OrderDual.toDual p.1) k).det =
        ∏ k : Fin (m + 1), if k.val = 0 then (1 : R) else H.det := by
      refine Fintype.prod_equiv (OrderDual.ofDual) _ _ fun k ↦ ?_
      set j : Fin (m + 1) := OrderDual.ofDual k
      let e : {p : Fin (m + 1) × d // OrderDual.toDual p.1 = k} ≃ d :=
        { toFun := fun p ↦ p.val.2
          invFun := fun i ↦ ⟨(j, i), rfl⟩
          left_inv := fun ⟨⟨p1, p2⟩, hp⟩ ↦ by
            apply Subtype.ext
            exact Prod.ext (show j = p1 from (show p1 = j from hp).symm) rfl
          right_inv := fun _ ↦ rfl }
      have hmat : ((blockLowerBidiag m H Θ).toSquareBlock
          (fun p : Fin (m + 1) × d ↦ OrderDual.toDual p.1) k).reindex e e =
          if j.val = 0 then (1 : Matrix d d R) else H := by
        ext a b
        rw [reindex_apply, submatrix_apply, toSquareBlock_def]
        change blockLowerBidiag m H Θ (j, a) (j, b) =
          (if j.val = 0 then (1 : Matrix d d R) else H) a b
        rw [blockLowerBidiag_def, of_apply]
        by_cases hj : j.val = 0 <;> simp [hj]
      rw [← det_reindex_self e, hmat]
      by_cases hj : j.val = 0 <;> simp [hj]
    rw [hprod, Fin.prod_univ_succ]
    simp
  · have : IsEmpty d := not_nonempty_iff.mp hne
    have : IsEmpty (Fin (m + 1) × d) := inferInstance
    simp [det_isEmpty]

/-- Invertibility criterion for `blockLowerBidiag m H Θ` when `m ≥ 1`: invertible iff `H` is. -/
theorem isUnit_blockLowerBidiag_iff {m : ℕ} (hm : 1 ≤ m) (H Θ : Matrix d d R) :
    IsUnit (blockLowerBidiag m H Θ) ↔ IsUnit H := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_blockLowerBidiag]
  refine ⟨fun h ↦ ?_, fun h ↦ h.pow m⟩
  have hm0 : m ≠ 0 := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  rw [pow_succ] at h
  exact isUnit_of_mul_isUnit_right h

/-- Exact forward-substitution Duhamel expansion for `blockLowerBidiag m H Θ *ᵥ w = r`:
when `H` is invertible, letting `M = H⁻¹ * Θ`, every block `w (k, ·)` equals
`M ^ k.1 *ᵥ r₀ + ∑ j : Fin k.1, M ^ (k.1 - 1 - j.1) *ᵥ (H⁻¹ *ᵥ r_{j+1})`. -/
theorem blockLowerBidiag_duhamel (m : ℕ) (H Θ : Matrix d d R) (hH : IsUnit H)
    (w r : Fin (m + 1) × d → R) (heq : blockLowerBidiag m H Θ *ᵥ w = r) :
    ∀ k : Fin (m + 1),
      (fun i ↦ w (k, i)) =
        (H⁻¹ * Θ) ^ k.val *ᵥ (fun i ↦ r (0, i)) +
        ∑ j : Fin k.val,
          (H⁻¹ * Θ) ^ (k.val - 1 - j.val) *ᵥ (H⁻¹ *ᵥ fun i ↦ r (⟨j.val + 1, by omega⟩, i)) := by
  -- Step 1: Extract the initial block `w₀ = r₀` and forward recurrence
  -- `w_{t+1} = M w_t + H⁻¹ r_{t+1}`.
  have hdet : IsUnit H.det := (isUnit_iff_isUnit_det _).mp hH
  have h0 : (fun i ↦ w (0, i)) = fun i ↦ r (0, i) := by
    ext i
    rw [← blockLowerBidiag_mulVec_zero m H Θ w i, heq]
  have hstep : ∀ t : Fin m,
      (fun i ↦ w (t.succ, i)) =
        (H⁻¹ * Θ) *ᵥ (fun i ↦ w (t.castSucc, i)) + H⁻¹ *ᵥ (fun i ↦ r (t.succ, i)) := by
    intro t
    have hrow : H *ᵥ (fun i ↦ w (t.succ, i)) =
        Θ *ᵥ (fun i ↦ w (t.castSucc, i)) + (fun i ↦ r (t.succ, i)) := by
      ext i
      have h := congrFun heq (t.succ, i)
      rw [blockLowerBidiag_mulVec_succ] at h
      rw [Pi.add_apply, ← h]
      abel
    calc
      (fun i ↦ w (t.succ, i)) = (H⁻¹ * H) *ᵥ (fun i ↦ w (t.succ, i)) := by
        rw [nonsing_inv_mul _ hdet, one_mulVec]
      _ = H⁻¹ *ᵥ (H *ᵥ (fun i ↦ w (t.succ, i))) := by rw [mulVec_mulVec]
      _ = H⁻¹ *ᵥ (Θ *ᵥ (fun i ↦ w (t.castSucc, i)) + fun i ↦ r (t.succ, i)) := by rw [hrow]
      _ = (H⁻¹ * Θ) *ᵥ (fun i ↦ w (t.castSucc, i)) + H⁻¹ *ᵥ (fun i ↦ r (t.succ, i)) := by
        rw [mulVec_add, mulVec_mulVec]
  -- Step 2: Unroll the recurrence by induction on `k : Fin (m + 1)`.
  intro k
  induction k using Fin.induction with
  | zero =>
    have hempty : (∑ j : Fin (0 : Fin (m + 1)).val,
        (H⁻¹ * Θ) ^ ((0 : Fin (m + 1)).val - 1 - j.val) *ᵥ
          (H⁻¹ *ᵥ fun i ↦ r (⟨j.val + 1, by omega⟩, i))) = 0 := by
      exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
    rw [hempty, add_zero, Fin.val_zero, pow_zero, one_mulVec]
    exact h0
  | succ t ih =>
    rw [hstep t, ih, mulVec_add, mulVec_mulVec, ← pow_succ', mulVec_sum]
    have hrhs : (∑ j : Fin (t.succ : Fin (m + 1)).val,
        (H⁻¹ * Θ) ^ ((t.succ : Fin (m + 1)).val - 1 - j.val) *ᵥ
          (H⁻¹ *ᵥ fun i ↦ r (⟨j.val + 1, by omega⟩, i))) =
      (∑ j : Fin t.val,
        (H⁻¹ * Θ) ^ (t.val - j.val) *ᵥ (H⁻¹ *ᵥ fun i ↦ r (⟨j.val + 1, by omega⟩, i))) +
      H⁻¹ *ᵥ fun i ↦ r (t.succ, i) := by
      have hcast : ∀ f : Fin (t.val + 1) → d → R,
          (∑ j : Fin (t.val + 1), f j) = (∑ j : Fin t.val, f j.castSucc) + f (Fin.last t.val) :=
        fun f ↦ Fin.sum_univ_castSucc f
      convert hcast (fun j ↦ (H⁻¹ * Θ) ^ (t.val - j.val) *ᵥ
        (H⁻¹ *ᵥ fun i ↦ r (⟨j.val + 1, by omega⟩, i))) using 1
      · simp
      · simp [Fin.succ]
    rw [hrhs, add_assoc]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_mulVec, ← pow_succ']
    have hjlt : j.val < t.val := j.isLt
    have hval : t.castSucc.val = t.val := Fin.val_castSucc t
    have hexp : t.castSucc.val - 1 - j.val + 1 = t.val - j.val := by omega
    rw [hexp]

end BlockLowerBidiagonal

/-! ### 5. Divergent Stationary Iteration Example -/

/-- Concrete example on `Fin 2`: a stationary affine iteration whose error operator `P` has
spectral radius `2 > 1` (so unaccelerated iterates diverge geometrically), yet `1 - P` is
invertible and one-step Aitken acceleration recovers the exact fixed point. -/
theorem exists_aitkenAccel_divergent_fin_two :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (c xStar x₀ : Fin 2 → ℝ),
      P *ᵥ xStar + c = xStar ∧ IsUnit (1 - P) ∧
      aitkenAccel P x₀ (P *ᵥ x₀ + c) = xStar ∧
      ∀ p : ℕ, ((fun x ↦ P *ᵥ x + c)^[p] x₀ - xStar) 0 = (2 : ℝ) ^ p := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, -2]
  let c : Fin 2 → ℝ := ![-1, 3]
  let xStar : Fin 2 → ℝ := ![1, 1]
  let x₀ : Fin 2 → ℝ := ![2, 1]
  have hfix : P *ᵥ xStar + c = xStar := by
    ext i
    fin_cases i <;> simp [P, c, xStar, mulVec_diagonal] <;> norm_num
  have hunit : IsUnit (1 - P) := by
    rw [isUnit_iff_isUnit_det]
    have hdet : (1 - P).det = -3 := by
      rw [det_fin_two]
      simp [P]
      norm_num
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨P, c, xStar, x₀, hfix, hunit, aitkenAccel_eq_fixed P c xStar x₀ hfix hunit, fun p ↦ ?_⟩
  rw [affineStep_iterate_sub_fixed P c xStar x₀ hfix p]
  have hPpow : P ^ p = diagonal ![(2 : ℝ) ^ p, (-2 : ℝ) ^ p] := by
    have h := diagonal_pow (![(2 : ℝ), -2]) p
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, h]
  rw [hPpow, mulVec_diagonal]
  simp [x₀, xStar]
  norm_num

end Matrix
