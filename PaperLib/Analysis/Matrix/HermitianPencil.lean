/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.Analysis.Matrix.HermitianInverse

/-!
# Hermitian Definite Matrix Pencils and Generalized Rayleigh Quotient Minimization

For finite Hermitian matrices `A` and positive-definite matrices `B` over an `RCLike` scalar field
`𝕜` (`ℝ` or `ℂ`), this module develops generalized eigenpairs `A *ᵥ v = μ • (B *ᵥ v)`, the
generalized Rayleigh quotient `Matrix.pencilRayleigh A B v`, the variational smallest generalized
eigenvalue `Matrix.minPencilEigenvalue A B`, equivalence of Rayleigh minimizers and minimal
generalized eigenvectors, reduction to standard Hermitian `minEigenvalue` under `B = C * Cᴴ`,
and concrete `Fin 2` complex examples.

## Main declarations

- **Generalized eigenpairs**: `Matrix.IsHermitianPencilEigenpair`,
  `Matrix.isHermitianPencilEigenpair_def`, `Matrix.isHermitianPencilEigenpair_iff`,
  `Matrix.IsHermitianPencilEigenpair.ne_zero`, `Matrix.IsHermitianPencilEigenpair.mulVec_eq`,
  `Matrix.IsHermitianPencilEigenpair.smul`,
  `Matrix.isHermitianPencilEigenpair_conjTranspose_mul_mul_iff`,
  `Matrix.IsHermitianPencilEigenpair.im_eq_zero`,
  `Matrix.IsHermitianPencilEigenpair.ofReal_re_eq`,
  `Matrix.IsHermitianPencilEigenpair.re_eq_pencilRayleigh`,
  `Matrix.IsHermitianPencilEigenpair.eq_ofReal_pencilRayleigh`.
- **Generalized Rayleigh quotient**: `Matrix.pencilRayleigh`, `Matrix.pencilRayleigh_def`,
  `Matrix.pencilRayleigh_zero`, `Matrix.pencilRayleigh_smul`, `Matrix.pencilRayleigh_neg`,
  `Matrix.pencilRayleigh_conjTranspose_mul_mul`, `Matrix.pencilRayleigh_congruence`,
  `Matrix.pencilRayleigh_diagonal_one`, `Matrix.pencilRayleigh_diagonal_one_single`.
- **Smallest generalized eigenvalue and variational characterization**:
  `Matrix.minPencilEigenvalue`, `Matrix.minPencilEigenvalue_def`,
  `Matrix.bddBelow_range_pencilRayleigh_of_congruence`,
  `Matrix.exists_min_pencilEigenvalue_of_congruence`,
  `Matrix.minPencilEigenvalue_eq_sInf_of_congruence`,
  `Matrix.IsHermitian.bddBelow_range_pencilRayleigh`,
  `Matrix.IsHermitian.minPencilEigenvalue_le_pencilRayleigh`,
  `Matrix.IsHermitian.exists_isHermitianPencilEigenpair_minPencilEigenvalue`,
  `Matrix.IsHermitian.pencilRayleigh_eq_minPencilEigenvalue_iff`,
  `Matrix.IsHermitian.isLeast_pencilEigenvalues_minPencilEigenvalue`,
  `Matrix.IsHermitian.minPencilEigenvalue_eq_sInf_eigenvalues`,
  `Matrix.isHermitianPencilEigenpair_iff_mul_conjTranspose`,
  `Matrix.minPencilEigenvalue_eq_minEigenvalue_of_mul_conjTranspose`,
  `Matrix.IsHermitian.minPencilEigenvalue_one`.

## References

* Maria Laura Battagliola, Oscar Peralta, *Least-Variable Harmonic Matrix-Exponential
  Distributions*, arXiv:2609.14612 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Matrix

/-! ### 1. Generalized Rayleigh Quotient and Generalized Eigenpairs -/

section GeneralizedRayleigh

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- Generalized Rayleigh quotient of `(A, B)` at `v`:
`RCLike.re (star v ⬝ᵥ (A *ᵥ v)) / RCLike.re (star v ⬝ᵥ (B *ᵥ v))`. -/
@[expose]
def pencilRayleigh (A B : Matrix n n 𝕜) (v : n → 𝕜) : ℝ :=
  RCLike.re (star v ⬝ᵥ (A *ᵥ v)) / RCLike.re (star v ⬝ᵥ (B *ᵥ v))

/-- Unfolded definition of `Matrix.pencilRayleigh`. -/
theorem pencilRayleigh_def (A B : Matrix n n 𝕜) (v : n → 𝕜) :
    pencilRayleigh A B v = RCLike.re (star v ⬝ᵥ (A *ᵥ v)) / RCLike.re (star v ⬝ᵥ (B *ᵥ v)) := rfl

@[simp, grind =]
theorem pencilRayleigh_zero (A B : Matrix n n 𝕜) : pencilRayleigh A B 0 = 0 := by
  simp [pencilRayleigh_def]

private lemma re_star_smul_dotProduct_mulVec (M : Matrix n n 𝕜) (c : 𝕜) (v : n → 𝕜) :
    RCLike.re (star (c • v) ⬝ᵥ (M *ᵥ (c • v))) = ‖c‖ ^ 2 * RCLike.re (star v ⬝ᵥ (M *ᵥ v)) := by
  have hmul : star c * c = ((‖c‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, hmul, RCLike.re_ofReal_mul]

/-- The generalized Rayleigh quotient is invariant under nonzero scalar rescaling. -/
theorem pencilRayleigh_smul (A B : Matrix n n 𝕜) (v : n → 𝕜) {c : 𝕜} (hc : c ≠ 0) :
    pencilRayleigh A B (c • v) = pencilRayleigh A B v := by
  simp only [pencilRayleigh_def, re_star_smul_dotProduct_mulVec]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))

@[simp]
theorem pencilRayleigh_neg (A B : Matrix n n 𝕜) (v : n → 𝕜) :
    pencilRayleigh A B (-v) = pencilRayleigh A B v := by
  rw [← neg_one_smul 𝕜 v]
  exact pencilRayleigh_smul A B v (neg_ne_zero.mpr one_ne_zero)

/-- Congruence pullback identity
`pencilRayleigh (Pᴴ * A * P) (Pᴴ * B * P) y = pencilRayleigh A B (P *ᵥ y)`. -/
theorem pencilRayleigh_conjTranspose_mul_mul (A B P : Matrix n n 𝕜) (y : n → 𝕜) :
    pencilRayleigh (Pᴴ * A * P) (Pᴴ * B * P) y = pencilRayleigh A B (P *ᵥ y) := by
  have hquad : ∀ M : Matrix n n 𝕜,
      star y ⬝ᵥ ((Pᴴ * M * P) *ᵥ y) = star (P *ᵥ y) ⬝ᵥ (M *ᵥ (P *ᵥ y)) := fun M ↦ by
    rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [pencilRayleigh_def, hquad]

/-- **Congruence invariance of the generalized Rayleigh quotient** under any invertible `P`. -/
theorem pencilRayleigh_congruence [DecidableEq n] {A B P : Matrix n n 𝕜} (hP : IsUnit P)
    (v : n → 𝕜) :
    pencilRayleigh (Pᴴ * A * P) (Pᴴ * B * P) (P⁻¹ *ᵥ v) = pencilRayleigh A B v := by
  rw [pencilRayleigh_conjTranspose_mul_mul, mulVec_mulVec,
    mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP), one_mulVec]

/-- Weighted-average formula for the Rayleigh quotient of `(diagonal (RCLike.ofReal ∘ d), 1)`. -/
theorem pencilRayleigh_diagonal_one [DecidableEq n] (d : n → ℝ) (y : n → 𝕜) :
    pencilRayleigh (diagonal (RCLike.ofReal ∘ d)) 1 y =
      (∑ i, d i * ‖y i‖ ^ 2) / (∑ i, ‖y i‖ ^ 2) := by
  have hre : ∀ (r : ℝ) (z : 𝕜), RCLike.re (star z * ((r : 𝕜) * z)) = r * ‖z‖ ^ 2 := fun r z ↦ by
    calc RCLike.re (star z * ((r : 𝕜) * z)) = RCLike.re ((r : 𝕜) * (star z * z)) := by ring_nf
      _ = r * RCLike.re (star z * z) := RCLike.re_ofReal_mul _ _
      _ = r * ‖z‖ ^ 2 := by
            rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hnum : RCLike.re (star y ⬝ᵥ (diagonal (RCLike.ofReal ∘ d) *ᵥ y)) =
      ∑ i, d i * ‖y i‖ ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Function.comp_apply, Pi.star_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hre (d i) (y i)
  have hden : RCLike.re (star y ⬝ᵥ ((1 : Matrix n n 𝕜) *ᵥ y)) = ∑ i, ‖y i‖ ^ 2 := by
    simp only [one_mulVec, dotProduct, Pi.star_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [RCLike.ofReal_one, one_mul, one_mul] using hre 1 (y i)
  rw [pencilRayleigh_def, hnum, hden]

@[simp]
theorem pencilRayleigh_diagonal_one_single [DecidableEq n] (d : n → ℝ) (j : n) :
    pencilRayleigh (diagonal (RCLike.ofReal ∘ d)) (1 : Matrix n n 𝕜) (Pi.single j (1 : 𝕜)) =
      d j := by
  rw [pencilRayleigh_diagonal_one,
    Finset.sum_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp),
    Finset.sum_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]
  simp

end GeneralizedRayleigh

section GeneralizedEigenpairs

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- `IsHermitianPencilEigenpair A B μ v` holds when `v ≠ 0` and `A *ᵥ v = μ • (B *ᵥ v)`. -/
@[expose]
def IsHermitianPencilEigenpair (A B : Matrix n n 𝕜) (μ : 𝕜) (v : n → 𝕜) : Prop :=
  PaperLib.Matrix.IsPencilEigenpair A B μ v

/-- Unfolded definition of `Matrix.IsHermitianPencilEigenpair`. -/
theorem isHermitianPencilEigenpair_def (A B : Matrix n n 𝕜) (μ : 𝕜) (v : n → 𝕜) :
    IsHermitianPencilEigenpair A B μ v = (v ≠ 0 ∧ A *ᵥ v = μ • (B *ᵥ v)) :=
  PaperLib.Matrix.isPencilEigenpair_def A B μ v

@[grind =]
theorem isHermitianPencilEigenpair_iff {A B : Matrix n n 𝕜} {μ : 𝕜} {v : n → 𝕜} :
    IsHermitianPencilEigenpair A B μ v ↔ v ≠ 0 ∧ A *ᵥ v = μ • (B *ᵥ v) :=
  PaperLib.Matrix.isPencilEigenpair_iff

/-- Nonzero eigenvector projection of `Matrix.IsHermitianPencilEigenpair`. -/
theorem IsHermitianPencilEigenpair.ne_zero {A B : Matrix n n 𝕜} {μ : 𝕜} {v : n → 𝕜}
    (h : IsHermitianPencilEigenpair A B μ v) : v ≠ 0 :=
  PaperLib.Matrix.IsPencilEigenpair.ne_zero h

/-- Generalized eigenvalue equation projection of `Matrix.IsHermitianPencilEigenpair`. -/
theorem IsHermitianPencilEigenpair.mulVec_eq {A B : Matrix n n 𝕜} {μ : 𝕜} {v : n → 𝕜}
    (h : IsHermitianPencilEigenpair A B μ v) : A *ᵥ v = μ • (B *ᵥ v) :=
  PaperLib.Matrix.IsPencilEigenpair.mulVec_eq h

/-- Generalized eigenpairs are preserved under nonzero scalar multiplication of the eigenvector. -/
theorem IsHermitianPencilEigenpair.smul {A B : Matrix n n 𝕜} {μ : 𝕜} {v : n → 𝕜}
    (h : IsHermitianPencilEigenpair A B μ v) {c : 𝕜} (hc : c ≠ 0) :
    IsHermitianPencilEigenpair A B μ (c • v) :=
  PaperLib.Matrix.IsPencilEigenpair.smul h hc

/-- Congruence covariance of generalized eigenpairs under an invertible matrix `P`. -/
theorem isHermitianPencilEigenpair_conjTranspose_mul_mul_iff [DecidableEq n]
    {A B P : Matrix n n 𝕜} (hP : IsUnit P) (μ : 𝕜) (y : n → 𝕜) :
    IsHermitianPencilEigenpair (Pᴴ * A * P) (Pᴴ * B * P) μ y ↔
      IsHermitianPencilEigenpair A B μ (P *ᵥ y) := by
  have hP_inj := mulVec_injective_of_isUnit hP
  have hPH_inj := mulVec_injective_of_isUnit ((isUnit_conjTranspose P).mpr hP)
  simp only [isHermitianPencilEigenpair_iff, Matrix.mul_assoc, ← mulVec_mulVec]
  constructor
  · rintro ⟨hy, heq⟩
    refine ⟨fun h0 ↦ hy (hP_inj (h0.trans (mulVec_zero P).symm)), ?_⟩
    rw [← mulVec_smul] at heq
    exact hPH_inj heq
  · rintro ⟨hPy, heq⟩
    exact ⟨fun hy ↦ hPy (by rw [hy, mulVec_zero]), by rw [← mulVec_smul, heq]⟩

private lemma star_dotProduct_mulVec_posDef {B : Matrix n n 𝕜} (hB : B.PosDef) {v : n → 𝕜}
    (hv : v ≠ 0) :
    0 < RCLike.re (star v ⬝ᵥ (B *ᵥ v)) ∧
      ((RCLike.re (star v ⬝ᵥ (B *ᵥ v)) : ℝ) : 𝕜) = star v ⬝ᵥ (B *ᵥ v) :=
  ⟨hB.re_dotProduct_pos hv,
    by simpa [hB.isHermitian.im_star_dotProduct_mulVec_self v] using
      RCLike.re_add_im (star v ⬝ᵥ (B *ᵥ v))⟩

/-- Any generalized eigenvalue of a Hermitian matrix `A` relative to a positive-definite `B`
has zero imaginary part. -/
theorem IsHermitianPencilEigenpair.im_eq_zero {A B : Matrix n n 𝕜} {μ : 𝕜} {v : n → 𝕜}
    (h : IsHermitianPencilEigenpair A B μ v) (hA : A.IsHermitian) (hB : B.PosDef) :
    RCLike.im μ = 0 := by
  have himA : RCLike.im (star v ⬝ᵥ (A *ᵥ v)) = 0 := hA.im_star_dotProduct_mulVec_self v
  obtain ⟨hposB, hrealB⟩ := star_dotProduct_mulVec_posDef hB h.ne_zero
  rw [h.mulVec_eq, dotProduct_smul, smul_eq_mul, ← hrealB, RCLike.im_mul_ofReal] at himA
  exact (mul_eq_zero.mp himA).resolve_right hposB.ne'

/-- **Reality of generalized eigenvalues**: when `A` is Hermitian and `B` is positive definite,
every generalized eigenvalue `μ` satisfies `(RCLike.ofReal (RCLike.re μ) : 𝕜) = μ`. -/
theorem IsHermitianPencilEigenpair.ofReal_re_eq {A B : Matrix n n 𝕜} {μ : 𝕜} {v : n → 𝕜}
    (h : IsHermitianPencilEigenpair A B μ v) (hA : A.IsHermitian) (hB : B.PosDef) :
    (RCLike.ofReal (RCLike.re μ) : 𝕜) = μ := by
  simpa [h.im_eq_zero hA hB] using RCLike.re_add_im μ

/-- **Generalized Rayleigh quotient identity**: when `B` is positive definite and
`IsHermitianPencilEigenpair A B μ v`, `RCLike.re μ = pencilRayleigh A B v`. -/
theorem IsHermitianPencilEigenpair.re_eq_pencilRayleigh {A B : Matrix n n 𝕜} {μ : 𝕜} {v : n → 𝕜}
    (h : IsHermitianPencilEigenpair A B μ v) (hB : B.PosDef) :
    RCLike.re μ = pencilRayleigh A B v := by
  obtain ⟨hposB, hrealB⟩ := star_dotProduct_mulVec_posDef hB h.ne_zero
  have hre : RCLike.re (star v ⬝ᵥ (A *ᵥ v)) =
      RCLike.re μ * RCLike.re (star v ⬝ᵥ (B *ᵥ v)) := by
    rw [h.mulVec_eq, dotProduct_smul, smul_eq_mul, ← hrealB, RCLike.re_mul_ofReal, RCLike.ofReal_re]
  rw [pencilRayleigh_def, hre, mul_div_cancel_right₀ _ hposB.ne']

/-- Exact scalar formula `μ = RCLike.ofReal (pencilRayleigh A B v)` for a Hermitian definite
pencil eigenpair. -/
theorem IsHermitianPencilEigenpair.eq_ofReal_pencilRayleigh {A B : Matrix n n 𝕜} {μ : 𝕜}
    {v : n → 𝕜} (h : IsHermitianPencilEigenpair A B μ v) (hA : A.IsHermitian) (hB : B.PosDef) :
    μ = RCLike.ofReal (pencilRayleigh A B v) := by
  rw [← h.ofReal_re_eq hA hB, h.re_eq_pencilRayleigh hB]

end GeneralizedEigenpairs

/-! ### 2. Smallest Generalized Eigenvalue and Variational Characterization -/

section MinPencilEigenvalue

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- Variational smallest generalized eigenvalue of `(A, B)`: the infimum of
`Matrix.pencilRayleigh A B v` over all nonzero vectors `v : n → 𝕜`. -/
@[expose]
def minPencilEigenvalue (A B : Matrix n n 𝕜) : ℝ :=
  sInf (Set.range fun v : {v : n → 𝕜 // v ≠ 0} ↦ pencilRayleigh A B v.val)

/-- Unfolded definition of `Matrix.minPencilEigenvalue`. -/
theorem minPencilEigenvalue_def (A B : Matrix n n 𝕜) :
    minPencilEigenvalue A B =
      sInf (Set.range fun v : {v : n → 𝕜 // v ≠ 0} ↦ pencilRayleigh A B v.val) := rfl

private lemma rayleighRange_eq_of_congruence [DecidableEq n] {A B P : Matrix n n 𝕜} {d : n → ℝ}
    (hP : IsUnit P) (hPBP : Pᴴ * B * P = 1) (hPAP : Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d)) :
    (Set.range fun v : {v : n → 𝕜 // v ≠ 0} ↦ pencilRayleigh A B v.val) =
      Set.range fun y : {y : n → 𝕜 // y ≠ 0} ↦
        pencilRayleigh (diagonal (RCLike.ofReal ∘ d)) 1 y.val := by
  have hP_inj := mulVec_injective_of_isUnit hP
  have hP_det := (isUnit_iff_isUnit_det P).mp hP
  ext r
  constructor
  · rintro ⟨⟨v, hv⟩, rfl⟩
    refine ⟨⟨P⁻¹ *ᵥ v, fun h0 ↦ hv ?_⟩, ?_⟩
    · rw [← one_mulVec v, ← mul_nonsing_inv P hP_det, ← mulVec_mulVec, h0, mulVec_zero]
    · dsimp only; rw [← pencilRayleigh_congruence hP v, hPAP, hPBP]
  · rintro ⟨⟨y, hy⟩, rfl⟩
    refine ⟨⟨P *ᵥ y, fun h0 ↦ hy (hP_inj (h0.trans (mulVec_zero P).symm))⟩, ?_⟩
    dsimp only; rw [← pencilRayleigh_conjTranspose_mul_mul A B P y, hPAP, hPBP]

private lemma sum_norm_sq_pos {y : n → 𝕜} (hy : y ≠ 0) : 0 < ∑ i : n, ‖y i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

private lemma le_pencilRayleigh_diagonal_one [DecidableEq n] {d : n → ℝ} {m : ℝ}
    (hm : ∀ i, m ≤ d i) {y : n → 𝕜} (hy : y ≠ 0) :
    m ≤ pencilRayleigh (diagonal (RCLike.ofReal ∘ d)) 1 y := by
  rw [pencilRayleigh_diagonal_one, le_div_iff₀ (sum_norm_sq_pos hy), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)

/-- Under simultaneous congruence `Pᴴ * B * P = 1`, `Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d)`
with invertible `P`, the generalized Rayleigh quotient range is bounded below. -/
theorem bddBelow_range_pencilRayleigh_of_congruence [DecidableEq n]
    {A B P : Matrix n n 𝕜} {d : n → ℝ} (hP : IsUnit P) (hPBP : Pᴴ * B * P = 1)
    (hPAP : Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d)) :
    BddBelow (Set.range fun v : {v : n → 𝕜 // v ≠ 0} ↦ pencilRayleigh A B v.val) := by
  rw [rayleighRange_eq_of_congruence hP hPBP hPAP]
  rcases isEmpty_or_nonempty n with _ | _
  · exact ⟨0, by rintro _ ⟨⟨y, hy⟩, rfl⟩; exact absurd (Subsingleton.elim y 0) hy⟩
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
    exact ⟨d j₀, by
      rintro _ ⟨⟨y, hy⟩, rfl⟩; exact le_pencilRayleigh_diagonal_one (fun i ↦ hj₀ i (by simp)) hy⟩

/-- Under simultaneous congruence `Pᴴ * B * P = 1`, `Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d)`
on a nonempty index type, `minPencilEigenvalue A B` equals `sInf (Set.range d)` and is attained at
some `j₀ : n`. -/
theorem exists_min_pencilEigenvalue_of_congruence [DecidableEq n] [Nonempty n]
    {A B P : Matrix n n 𝕜} {d : n → ℝ} (hP : IsUnit P) (hPBP : Pᴴ * B * P = 1)
    (hPAP : Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d)) :
    ∃ j₀ : n, minPencilEigenvalue A B = d j₀ ∧
      minPencilEigenvalue A B = sInf (Set.range d) ∧ ∀ i, d j₀ ≤ d i := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have hle : ∀ i, d j₀ ≤ d i := fun i ↦ hj₀ i (Finset.mem_univ i)
  have hleast_d : IsLeast (Set.range d) (d j₀) := ⟨⟨j₀, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hle i⟩
  have hleast_R :
      IsLeast (Set.range fun v : {v : n → 𝕜 // v ≠ 0} ↦ pencilRayleigh A B v.val) (d j₀) := by
    rw [rayleighRange_eq_of_congruence hP hPBP hPAP]
    exact ⟨⟨⟨Pi.single j₀ 1, by simp⟩, pencilRayleigh_diagonal_one_single d j₀⟩,
      by rintro _ ⟨⟨y, hy⟩, rfl⟩; exact le_pencilRayleigh_diagonal_one hle hy⟩
  exact ⟨j₀, hleast_R.csInf_eq, hleast_R.csInf_eq.trans hleast_d.csInf_eq.symm, hle⟩

/-- Under simultaneous congruence `Pᴴ * B * P = 1`, `Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d)`
on a nonempty index type, `minPencilEigenvalue A B = sInf (Set.range d)`. -/
theorem minPencilEigenvalue_eq_sInf_of_congruence [DecidableEq n] [Nonempty n]
    {A B P : Matrix n n 𝕜} {d : n → ℝ} (hP : IsUnit P) (hPBP : Pᴴ * B * P = 1)
    (hPAP : Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d)) :
    minPencilEigenvalue A B = sInf (Set.range d) :=
  let ⟨_, _, hinf, _⟩ := exists_min_pencilEigenvalue_of_congruence hP hPBP hPAP
  hinf

/-- The generalized Rayleigh quotient range is bounded below whenever `A` is Hermitian and `B` is
positive definite. -/
theorem IsHermitian.bddBelow_range_pencilRayleigh {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    BddBelow (Set.range fun v : {v : n → 𝕜 // v ≠ 0} ↦ pencilRayleigh A B v.val) := by
  classical
  obtain ⟨P, d, hVd, hP⟩ := PaperLib.Matrix.PosDef.exists_isHermitianPencilEigenbasis hB hA
  obtain ⟨hPBP, hPAP⟩ := PaperLib.Matrix.isHermitianPencilEigenbasis_iff.mp hVd
  exact bddBelow_range_pencilRayleigh_of_congruence hP hPBP hPAP

/-- **Variational lower bound**: for Hermitian `A` and positive-definite `B`,
`minPencilEigenvalue A B ≤ pencilRayleigh A B v` for every nonzero `v`. -/
theorem IsHermitian.minPencilEigenvalue_le_pencilRayleigh {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) {v : n → 𝕜} (hv : v ≠ 0) :
    minPencilEigenvalue A B ≤ pencilRayleigh A B v :=
  csInf_le (hA.bddBelow_range_pencilRayleigh hB) ⟨⟨v, hv⟩, rfl⟩

private lemma isHermitianPencilEigenpair_of_congruence_minimizer [DecidableEq n]
    {A B P : Matrix n n 𝕜} {d : n → ℝ} (hP : IsUnit P) (hPBP : Pᴴ * B * P = 1)
    (hPAP : Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d)) (hle : ∀ i, minPencilEigenvalue A B ≤ d i)
    {v : n → 𝕜} (hv : v ≠ 0) (heq : pencilRayleigh A B v = minPencilEigenvalue A B) :
    IsHermitianPencilEigenpair A B (RCLike.ofReal (minPencilEigenvalue A B)) v := by
  set μ₀ : ℝ := minPencilEigenvalue A B
  have hP_det := (isUnit_iff_isUnit_det P).mp hP
  let y : n → 𝕜 := P⁻¹ *ᵥ v
  have hv_eq : P *ᵥ y = v := by rw [mulVec_mulVec, mul_nonsing_inv P hP_det, one_mulVec]
  have hy : y ≠ 0 := fun h0 ↦ hv (by rw [← hv_eq, h0, mulVec_zero])
  have hray : pencilRayleigh (diagonal (RCLike.ofReal ∘ d)) 1 y = μ₀ := by
    rw [← hPAP, ← hPBP, pencilRayleigh_congruence hP v, heq]
  rw [pencilRayleigh_diagonal_one, div_eq_iff (sum_norm_sq_pos hy).ne', Finset.mul_sum] at hray
  have hsum_zero : ∑ i : n, (d i - μ₀) * ‖y i‖ ^ 2 = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]; exact hray
  have hterm_zero : ∀ i : n, (d i - μ₀) * ‖y i‖ ^ 2 = 0 := fun i ↦
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hle j)) (sq_nonneg _)).mp hsum_zero) i (Finset.mem_univ i)
  have heig_diag : (diagonal (RCLike.ofReal ∘ d)) *ᵥ y = (RCLike.ofReal μ₀ : 𝕜) • (1 *ᵥ y) := by
    ext i
    simp only [mulVec_diagonal, Function.comp_apply, Pi.smul_apply, one_mulVec, smul_eq_mul]
    rcases mul_eq_zero.mp (hterm_zero i) with hdiff | hyn
    · rw [sub_eq_zero.mp hdiff]
    · simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hyn)]
  rw [← hPAP, ← hPBP] at heig_diag
  rw [← hv_eq]
  exact (isHermitianPencilEigenpair_conjTranspose_mul_mul_iff hP _ y).mp ⟨hy, heig_diag⟩

/-- **Attainment of the smallest generalized eigenvalue**: for Hermitian `A` and positive-definite
`B` on a nonempty finite type, there exists a generalized eigenvector `v ≠ 0` with generalized
eigenvalue `RCLike.ofReal (minPencilEigenvalue A B)` attaining the Rayleigh infimum. -/
theorem IsHermitian.exists_isHermitianPencilEigenpair_minPencilEigenvalue [Nonempty n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    ∃ v : n → 𝕜, v ≠ 0 ∧
      IsHermitianPencilEigenpair A B (RCLike.ofReal (minPencilEigenvalue A B)) v ∧
        pencilRayleigh A B v = minPencilEigenvalue A B := by
  classical
  obtain ⟨P, d, hVd, hP⟩ := PaperLib.Matrix.PosDef.exists_isHermitianPencilEigenbasis hB hA
  obtain ⟨hPBP, hPAP⟩ := PaperLib.Matrix.isHermitianPencilEigenbasis_iff.mp hVd
  obtain ⟨j₀, hj₀_eq, _, _⟩ := exists_min_pencilEigenvalue_of_congruence hP hPBP hPAP
  have hv_pair : IsHermitianPencilEigenpair (Pᴴ * A * P) (Pᴴ * B * P)
      (RCLike.ofReal (minPencilEigenvalue A B)) (Pi.single j₀ 1) := by
    refine ⟨by simp, ?_⟩
    rw [hPAP, hPBP, hj₀_eq]
    ext i
    simp only [mulVec_diagonal, Function.comp_apply, Pi.smul_apply, one_mulVec, smul_eq_mul,
      Pi.single_apply]
    split_ifs with h <;> simp [h]
  rw [isHermitianPencilEigenpair_conjTranspose_mul_mul_iff hP] at hv_pair
  exact ⟨_, hv_pair.ne_zero, hv_pair,
    (hv_pair.re_eq_pencilRayleigh hB).symm.trans (RCLike.ofReal_re _)⟩

/-- **Equivalence of Rayleigh minimizers and minimal generalized eigenvectors**: for Hermitian `A`,
positive-definite `B`, and any `v ≠ 0`, `v` minimizes `pencilRayleigh A B` iff `v` is a
generalized eigenvector for `RCLike.ofReal (minPencilEigenvalue A B)`. -/
theorem IsHermitian.pencilRayleigh_eq_minPencilEigenvalue_iff [Nonempty n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) {v : n → 𝕜} (hv : v ≠ 0) :
    pencilRayleigh A B v = minPencilEigenvalue A B ↔
      IsHermitianPencilEigenpair A B (RCLike.ofReal (minPencilEigenvalue A B)) v := by
  classical
  refine ⟨fun heq ↦ ?_, fun hp ↦ (hp.re_eq_pencilRayleigh hB).symm.trans (RCLike.ofReal_re _)⟩
  obtain ⟨P, d, hVd, hP⟩ := PaperLib.Matrix.PosDef.exists_isHermitianPencilEigenbasis hB hA
  obtain ⟨hPBP, hPAP⟩ := PaperLib.Matrix.isHermitianPencilEigenbasis_iff.mp hVd
  obtain ⟨j₀, hj₀_eq, _, hj₀_le⟩ := exists_min_pencilEigenvalue_of_congruence hP hPBP hPAP
  exact isHermitianPencilEigenpair_of_congruence_minimizer hP hPBP hPAP
    (fun i ↦ hj₀_eq.symm ▸ hj₀_le i) hv heq

/-- **Least generalized eigenvalue**: `minPencilEigenvalue A B` is the least real generalized
eigenvalue of `(A, B)` when `A` is Hermitian and `B` is positive definite. -/
theorem IsHermitian.isLeast_pencilEigenvalues_minPencilEigenvalue [Nonempty n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    IsLeast { μ : ℝ | ∃ v, IsHermitianPencilEigenpair A B (RCLike.ofReal μ) v }
      (minPencilEigenvalue A B) := by
  refine ⟨?_, fun μ ⟨v, hv⟩ ↦ ?_⟩
  · obtain ⟨v, _, hv, _⟩ := hA.exists_isHermitianPencilEigenpair_minPencilEigenvalue hB
    exact ⟨v, hv⟩
  · have hμ : μ = pencilRayleigh A B v := by
      simpa only [RCLike.ofReal_re] using hv.re_eq_pencilRayleigh hB
    exact hμ ▸ hA.minPencilEigenvalue_le_pencilRayleigh hB hv.ne_zero

/-- `minPencilEigenvalue A B` equals the infimum of all real generalized eigenvalues of `(A, B)`
when `A` is Hermitian and `B` is positive definite. -/
theorem IsHermitian.minPencilEigenvalue_eq_sInf_eigenvalues [Nonempty n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    minPencilEigenvalue A B =
      sInf { μ : ℝ | ∃ v, IsHermitianPencilEigenpair A B (RCLike.ofReal μ) v } :=
  (hA.isLeast_pencilEigenvalues_minPencilEigenvalue hB).csInf_eq.symm

/-- **Standard eigenpair reduction** under a factorization `B = C * Cᴴ` with invertible `C`: for
`v ≠ 0`, `IsHermitianPencilEigenpair A B μ v` holds iff `Cᴴ *ᵥ v` is an eigenvector of
`C⁻¹ * A * (C⁻¹)ᴴ` with eigenvalue `μ`. -/
theorem isHermitianPencilEigenpair_iff_mul_conjTranspose [DecidableEq n] {A B C : Matrix n n 𝕜}
    (hB_fac : B = C * Cᴴ) (hC : IsUnit C) (μ : 𝕜) {v : n → 𝕜} (hv : v ≠ 0) :
    IsHermitianPencilEigenpair A B μ v ↔
      (C⁻¹ * A * (C⁻¹)ᴴ) *ᵥ (Cᴴ *ᵥ v) = μ • (Cᴴ *ᵥ v) := by
  have hC_det := (isUnit_iff_isUnit_det C).mp hC
  have hinvH : (C⁻¹)ᴴ * Cᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv C hC_det, conjTranspose_one]
  have hundo : (C⁻¹ * A * (C⁻¹)ᴴ) *ᵥ (Cᴴ *ᵥ v) = C⁻¹ *ᵥ (A *ᵥ v) := by
    calc (C⁻¹ * A * (C⁻¹)ᴴ) *ᵥ (Cᴴ *ᵥ v)
        = ((C⁻¹ * A) * ((C⁻¹)ᴴ * Cᴴ)) *ᵥ v := by rw [mulVec_mulVec, Matrix.mul_assoc]
      _ = C⁻¹ *ᵥ (A *ᵥ v) := by rw [hinvH, Matrix.mul_one, ← mulVec_mulVec]
  rw [isHermitianPencilEigenpair_iff, hundo]
  refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun heq ↦ ⟨hv, ?_⟩⟩
  · calc C⁻¹ *ᵥ (A *ᵥ v)
        = μ • (((C⁻¹ * C) * Cᴴ) *ᵥ v) := by
            rw [heq, hB_fac, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc]
      _ = μ • (Cᴴ *ᵥ v) := by rw [nonsing_inv_mul C hC_det, Matrix.one_mul]
  · have h1 := congr_arg (C *ᵥ ·) heq
    rw [mulVec_mulVec, mul_nonsing_inv C hC_det, one_mulVec, mulVec_smul, mulVec_mulVec,
      ← hB_fac] at h1
    exact h1

/-- **Smallest eigenvalue reduction** under `B = C * Cᴴ` with invertible `C`:
`minPencilEigenvalue A B` coincides with `hRed.minEigenvalue` for `C⁻¹ * A * (C⁻¹)ᴴ`. -/
theorem minPencilEigenvalue_eq_minEigenvalue_of_mul_conjTranspose [DecidableEq n] [Nonempty n]
    {A B C : Matrix n n 𝕜} (hB_fac : B = C * Cᴴ) (hC : IsUnit C)
    (hRed : (C⁻¹ * A * (C⁻¹)ᴴ).IsHermitian) :
    minPencilEigenvalue A B = hRed.minEigenvalue := by
  have hC_det := (isUnit_iff_isUnit_det C).mp hC
  have hinv_unit : IsUnit C⁻¹ := isUnit_nonsing_inv_iff.mpr hC
  let U : Matrix n n 𝕜 := (hRed.eigenvectorUnitary : Matrix n n 𝕜)
  have hU_unit : IsUnit U :=
    ⟨⟨U, Uᴴ, Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩, rfl⟩
  let P : Matrix n n 𝕜 := (C⁻¹)ᴴ * U
  have hP_unit : IsUnit P := ((isUnit_conjTranspose C⁻¹).mpr hinv_unit).mul hU_unit
  have hPBP : Pᴴ * B * P = 1 := by
    have hinv_r : Cᴴ * (C⁻¹)ᴴ = 1 := by
      rw [← conjTranspose_mul, nonsing_inv_mul C hC_det, conjTranspose_one]
    calc Pᴴ * B * P = Uᴴ * ((C⁻¹ * C) * (Cᴴ * (C⁻¹)ᴴ)) * U := by
          simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, hB_fac, Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [nonsing_inv_mul C hC_det, hinv_r, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := Unitary.coe_star_mul_self hRed.eigenvectorUnitary
  have hPAP : Pᴴ * A * P = diagonal (RCLike.ofReal ∘ hRed.eigenvalues) := by
    calc Pᴴ * A * P = Uᴴ * (C⁻¹ * A * (C⁻¹)ᴴ) * U := by
          simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = diagonal (RCLike.ofReal ∘ hRed.eigenvalues) := by
          simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
            star_eq_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc] using
            hRed.conjStarAlgAut_star_eigenvectorUnitary
  rw [minPencilEigenvalue_eq_sInf_of_congruence hP_unit hPBP hPAP,
    ← hRed.minEigenvalue_eq_sInf_range]

/-- At `B = 1`, `minPencilEigenvalue A 1` coincides with `hA.minEigenvalue`. -/
theorem IsHermitian.minPencilEigenvalue_one [DecidableEq n] [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : minPencilEigenvalue A 1 = hA.minEigenvalue := by
  have hRed : ((1 : Matrix n n 𝕜)⁻¹ * A * ((1 : Matrix n n 𝕜)⁻¹)ᴴ).IsHermitian := by
    simpa only [inv_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using hA
  rw [minPencilEigenvalue_eq_minEigenvalue_of_mul_conjTranspose (C := 1) (by simp) isUnit_one hRed]
  exact hRed.minEigenvalue_congr (by simp) hA

end MinPencilEigenvalue

/-! ### 3. Nontrivial `Fin 2` Complex Hermitian and Sharpness Witnesses -/

section Witnesses

private lemma finTwo_isHermitian_of {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : star (A 0 0) = A 0 0) (h11 : star (A 1 1) = A 1 1) (h01 : star (A 1 0) = A 0 1) :
    A.IsHermitian := by
  refine IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp
  · exact h00
  · exact h01
  · change star (A 0 1) = A 1 0; rw [← h01, star_star]
  · exact h11

private lemma complex_ofReal_re_I_ne : (RCLike.ofReal (RCLike.re Complex.I) : ℂ) ≠ Complex.I :=
  fun h ↦ by simpa using congr_arg Complex.im h

/- **Nontrivial `2 × 2` complex Hermitian definite pencil witness**: for the non-commuting
non-diagonal complex matrices `A = [[2, I], [-I, 0]]` and `B = [[2, I], [-I, 2]]`, `A` is Hermitian,
`B` is positive definite, `v = ![1, 2 * I]` is a minimizing generalized eigenvector with eigenvalue
`-1 / 3`, and `minPencilEigenvalue A B = -1 / 3`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 else Complex.I) else (if j = 0 then -Complex.I else 0)
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 else Complex.I) else (if j = 0 then -Complex.I else 2)
    let v : Fin 2 → ℂ := ![1, 2 * Complex.I]
    A.IsHermitian ∧ B.PosDef ∧ A * B ≠ B * A ∧
      IsHermitianPencilEigenpair A B (RCLike.ofReal (-1 / 3)) v ∧
      minPencilEigenvalue A B = -1 / 3 ∧ pencilRayleigh A B v = -1 / 3 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else Complex.I) else (if j = 0 then -Complex.I else 0)
  set B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else Complex.I) else (if j = 0 then -Complex.I else 2)
  set v : Fin 2 → ℂ := ![1, 2 * Complex.I]
  have hA00 : A 0 0 = 2 := rfl; have hA01 : A 0 1 = Complex.I := rfl
  have hA10 : A 1 0 = -Complex.I := rfl; have hA11 : A 1 1 = 0 := rfl
  have hB00 : B 0 0 = 2 := rfl; have hB01 : B 0 1 = Complex.I := rfl
  have hB10 : B 1 0 = -Complex.I := rfl; have hB11 : B 1 1 = 2 := rfl
  have hA : A.IsHermitian := finTwo_isHermitian_of
    (by rw [hA00]; simp) (by rw [hA11]; simp) (by rw [hA10, hA01]; simp)
  have hBH : B.IsHermitian := finTwo_isHermitian_of
    (by rw [hB00]; simp) (by rw [hB11]; simp) (by rw [hB10, hB01]; simp)
  have hB : B.PosDef := hBH.posDef_fin_two_iff_trace_pos_and_det_pos.mpr
    ⟨by rw [trace_fin_two, hB00, hB11]; norm_num,
      by rw [det_fin_two, hB00, hB01, hB10, hB11]; norm_num [Complex.I_mul_I]⟩
  have hnc : A * B ≠ B * A := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      hA00, hA01, hA11, hB00, hB01, hB11] at h01
    have him := congr_arg Complex.im h01; norm_num at him
  have hv : IsHermitianPencilEigenpair A B (RCLike.ofReal (-1 / 3)) v := by
    refine ⟨fun h0 ↦ by simpa [v] using congr_fun h0 0, ?_⟩
    ext i
    fin_cases i <;> dsimp
    · simp only [mulVec, dotProduct, Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hA00, hA01, hB00, hB01]; norm_num [Complex.I_mul_I]; ring_nf; simp [Complex.I_sq]
    · simp only [mulVec, dotProduct, Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hA10, hA11, hB10, hB11]; norm_num; ring
  have hray_v : pencilRayleigh A B v = -1 / 3 :=
    (hv.re_eq_pencilRayleigh hB).symm.trans (RCLike.ofReal_re _)
  have hlow : ∀ x : Fin 2 → ℂ, x ≠ 0 → -1 / 3 ≤ pencilRayleigh A B x := fun x hx ↦ by
    have hquad : 3 * RCLike.re (star x ⬝ᵥ (A *ᵥ x)) + RCLike.re (star x ⬝ᵥ (B *ᵥ x)) =
        2 * ‖2 * x 0 + Complex.I * x 1‖ ^ 2 := by
      have hid : 3 * (star x ⬝ᵥ (A *ᵥ x)) + star x ⬝ᵥ (B *ᵥ x) =
          2 * (star (2 * x 0 + Complex.I * x 1) * (2 * x 0 + Complex.I * x 1)) := by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, hA00, hA01, hA10, hA11,
          hB00, hB01, hB10, hB11, Pi.star_apply, RCLike.star_def, map_add, map_mul,
          Complex.conj_I, map_ofNat]
        ring_nf; simp only [Complex.I_sq]; ring
      have hre := congr_arg RCLike.re hid
      have hrhs : RCLike.re
          (2 * (star (2 * x 0 + Complex.I * x 1) * (2 * x 0 + Complex.I * x 1))) =
          2 * ‖2 * x 0 + Complex.I * x 1‖ ^ 2 := by
        rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
          show (2 : ℂ) = RCLike.ofReal 2 by norm_num, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      rw [hrhs, map_add, show (3 : ℂ) = RCLike.ofReal 3 by norm_num, RCLike.re_ofReal_mul] at hre
      exact hre
    have hnn : 0 ≤ 3 * RCLike.re (star x ⬝ᵥ (A *ᵥ x)) + RCLike.re (star x ⬝ᵥ (B *ᵥ x)) := by
      rw [hquad]; positivity
    rw [pencilRayleigh_def, le_div_iff₀ (hB.re_dotProduct_pos hx)]
    linarith
  exact ⟨hA, hB, hnc, hv,
    IsLeast.csInf_eq ⟨⟨⟨v, hv.ne_zero⟩, hray_v⟩, by rintro _ ⟨⟨x, hx⟩, rfl⟩; exact hlow x hx⟩,
    hray_v⟩

/- **Indefinite metric sharpness witness**: for Hermitian invertible `B = diagonal ![1, -1]`,
`pencilRayleigh 1 B` is not bounded below on nonzero vectors, and `(A₀, B)` with
`A₀ = [[0, 1], [1, 0]]` admits the non-real generalized eigenvalue `Complex.I`. -/
example :
    let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
    let A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
    B.IsHermitian ∧ IsUnit B ∧ ¬ B.PosDef ∧
      ¬ BddBelow (Set.range fun v : {v : Fin 2 → ℂ // v ≠ 0} ↦ pencilRayleigh 1 B v.val) ∧
      A₀.IsHermitian ∧ IsHermitianPencilEigenpair A₀ B Complex.I ![1, Complex.I] ∧
      (RCLike.ofReal (RCLike.re Complex.I) : ℂ) ≠ Complex.I := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  set A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hA00 : A₀ 0 0 = 0 := rfl; have hA01 : A₀ 0 1 = 1 := rfl
  have hA10 : A₀ 1 0 = 1 := rfl; have hA11 : A₀ 1 1 = 0 := rfl
  have hBH : B.IsHermitian := isHermitian_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> simp [IsSelfAdjoint]
  have hBunit : IsUnit B := (isUnit_iff_isUnit_det B).mpr (by simp [B])
  have hBnot : ¬ B.PosDef := fun hB ↦ by
    have h1 := hB.re_dotProduct_pos (x := ![0, (1 : ℂ)]) (fun h0 ↦ by simpa using congr_fun h0 1)
    simp [B, mulVec_diagonal, dotProduct, Fin.sum_univ_two] at h1
    norm_num at h1
  have hnotBdd :
      ¬ BddBelow (Set.range fun v : {v : Fin 2 → ℂ // v ≠ 0} ↦ pencilRayleigh 1 B v.val) := by
    rintro ⟨M, hM⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (-M)
    let vk : Fin 2 → ℂ := ![(k : ℂ), ((k : ℂ) + 1)]
    have hvk_ne : vk ≠ 0 := fun h0 ↦ by
      have h1 := congr_fun h0 1
      simp only [vk, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at h1
      have hre := congr_arg Complex.re h1; norm_num at hre; linarith
    have hray_k : pencilRayleigh 1 B vk =
        -(((k : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2) / (2 * (k : ℝ) + 1)) := by
      have hnum : RCLike.re (star vk ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ vk)) =
          (k : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2 := by
        simp [vk, one_mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hden : RCLike.re (star vk ⬝ᵥ (B *ᵥ vk)) = -(2 * (k : ℝ) + 1) := by
        simp [B, vk, mulVec_diagonal, dotProduct, Fin.sum_univ_two]; ring
      rw [pencilRayleigh_def, hnum, hden, div_neg]
    have hle := hM ⟨⟨vk, hvk_ne⟩, rfl⟩
    dsimp only at hle; rw [hray_k] at hle
    have hlt : (k : ℝ) < ((k : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2) / (2 * (k : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hA₀ : A₀.IsHermitian := finTwo_isHermitian_of
    (by rw [hA00]; simp) (by rw [hA11]; simp) (by rw [hA10, hA01]; simp)
  have hpair : IsHermitianPencilEigenpair A₀ B Complex.I ![1, Complex.I] := by
    refine ⟨fun h0 ↦ by simpa using congr_fun h0 0, ?_⟩
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01, B]
    · simp [mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11, B]
  exact ⟨hBH, hBunit, hBnot, hnotBdd, hA₀, hpair, complex_ofReal_re_I_ne⟩

/- **Non-Hermitian `A` sharpness witness**: for the real skew-symmetric matrix
`A = [[0, 1], [-1, 0]]` and positive-definite `B = 1`, `(A, 1)` admits the non-real generalized
eigenvalue `Complex.I`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    ¬ A.IsHermitian ∧ (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef ∧
      IsHermitianPencilEigenpair A 1 Complex.I ![1, Complex.I] ∧
      (RCLike.ofReal (RCLike.re Complex.I) : ℂ) ≠ Complex.I := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hA00 : A 0 0 = 0 := rfl; have hA01 : A 0 1 = 1 := rfl
  have hA10 : A 1 0 = -1 := rfl; have hA11 : A 1 1 = 0 := rfl
  have hnotH : ¬ A.IsHermitian := fun hA ↦ by
    have h01 := hA.apply 0 1; rw [hA10, hA01] at h01; norm_num at h01
  have hpair : IsHermitianPencilEigenpair A 1 Complex.I ![1, Complex.I] := by
    refine ⟨fun h0 ↦ by simpa using congr_fun h0 0, ?_⟩
    ext i
    fin_cases i
    · simp [one_mulVec, mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01]
    · simp [one_mulVec, mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11]
  exact ⟨hnotH, PosDef.one, hpair, complex_ofReal_re_I_ne⟩

end Witnesses

end Matrix
