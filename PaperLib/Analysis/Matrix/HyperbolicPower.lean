/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.WeakLogMajorization
public import PaperLib.Analysis.Matrix.BlockMajorization
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.HermitianInverse
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Hyperbolic Matrices, Matrix Exponential Bijection, and Real Powers

For finite square matrices over `[RCLike 𝕜]` ($\mathbb{R}$ or $\mathbb{C}$), this module develops
the spectral theory of real-spectrum diagonalizable matrices ($\mathbb{D}_n$,
`Matrix.IsRealSpecDiag`) and hyperbolic matrices ($\mathbb{H}_n$, `Matrix.IsPosSpecDiag`):

1. **Real-spectrum diagonalizable and hyperbolic matrices**: definitions, conjugation invariance,
   Hermitian and positive-definite containment, invertibility, determinant positivity, and
   block-diagonal closure.
2. **Sorted real spectrum (`IsRealSpecDiag.eigenvalues₀`, `IsPosSpecDiag.eigenvalues₀`)**:
   well-definedness independent of diagonalizing basis via characteristic-polynomial root
   multiplicities, agreement with `Matrix.IsHermitian.eigenvalues₀`, and similarity invariance.
3. **Exponential bijection $\exp : \mathbb{D}_n \to \mathbb{H}_n$ (`exp_bijOn_isRealSpecDiag`)**:
   surjectivity via diagonal exponentials and injectivity via Lagrange polynomial interpolation on
   the combined real eigenvalue spectrum, yielding `Matrix.hyperbolicLog` and its uniqueness API.
4. **Real powers $X^p$ ($p \in \mathbb{R}$) of hyperbolic matrices (`Matrix.hyperbolicPow`)**:
   `hyperbolicPow X p = exp (p • hyperbolicLog X)`, explicit similarity formula, group laws
   (`hyperbolicPow_zero`, `hyperbolicPow_one`, `hyperbolicPow_neg_one`, `hyperbolicPow_add`,
   `hyperbolicPow_mul`, `hyperbolicPow_natCast`, `hyperbolicPow_intCast`), conjugation equivariance,
   determinant formulas, and block-diagonal commutation.
5. **Positive-definite products and block-inverse weak log-majorization**:
   `Matrix.PosDef.rpow_half_posDef`, `Matrix.PosDef.isPosSpecDiag_mul` ($A B \in \mathbb{H}_n$ for
   $A, B > 0$), `Matrix.PosDef.eigenvalues₀_diagSigmaBlock_inv_mul_weaklyLogSubmajorizedBy`
   ($\lambda(\bigoplus_k C_k^{-1} D_k) \prec_{w\,\log} \lambda(C^{-1} D)$),
   `Matrix.PosDef.prod_det_one_add_hyperbolicPow_inv_mul_le`
   ($\prod_k \det(I + (C_k^{-1} D_k)^p) \le \det(I + (C^{-1} D)^p)$ for $p \ge 0$),
   and Wang–Xi–Zhang block dominance `Matrix.PosDef.eigenvalues₀_sigmaBlock_inv_mul_le`.

## Main declarations

* `Matrix.IsRealSpecDiag`, `Matrix.isRealSpecDiag_iff`, `Matrix.IsPosSpecDiag`,
  `Matrix.isPosSpecDiag_iff`, `Matrix.IsHermitian.isRealSpecDiag`, `Matrix.PosDef.isPosSpecDiag`,
  `Matrix.IsPosSpecDiag.isUnit`, `Matrix.IsPosSpecDiag.det_re_pos`.
* `Matrix.IsRealSpecDiag.eigenvalues₀`, `Matrix.IsPosSpecDiag.eigenvalues₀`,
  `Matrix.IsRealSpecDiag.eigenvalues₀_eq_of_conj_diagonal`,
  `Matrix.IsHermitian.isRealSpecDiag_eigenvalues₀_eq`.
* `Matrix.IsRealSpecDiag.exp_isPosSpecDiag`, `Matrix.IsRealSpecDiag.exp_injOn`,
  `Matrix.exp_bijOn_isRealSpecDiag`, `Matrix.IsPosSpecDiag.existsUnique_isRealSpecDiag_exp`.
* `Matrix.hyperbolicLog`, `Matrix.hyperbolicLog_def`, `Matrix.IsPosSpecDiag.exp_hyperbolicLog`,
  `Matrix.IsRealSpecDiag.hyperbolicLog_exp`, `Matrix.IsPosSpecDiag.hyperbolicLog_eq_of_exp_eq`,
  `Matrix.IsPosSpecDiag.hyperbolicLog_conj_diagonal`.
* `Matrix.hyperbolicPow`, `Matrix.hyperbolicPow_def`,
  `Matrix.IsPosSpecDiag.hyperbolicPow_eq_conj_diagonal`,
  `Matrix.IsPosSpecDiag.isPosSpecDiag_hyperbolicPow`, `Matrix.IsPosSpecDiag.hyperbolicPow_zero`,
  `Matrix.IsPosSpecDiag.hyperbolicPow_one`, `Matrix.IsPosSpecDiag.hyperbolicPow_neg_one`,
  `Matrix.IsPosSpecDiag.hyperbolicPow_add`, `Matrix.IsPosSpecDiag.hyperbolicPow_mul`,
  `Matrix.IsPosSpecDiag.hyperbolicPow_natCast`, `Matrix.IsPosSpecDiag.hyperbolicPow_intCast`,
  `Matrix.IsPosSpecDiag.hyperbolicPow_conj`, `Matrix.IsPosSpecDiag.det_one_add_hyperbolicPow`,
  `Matrix.IsPosSpecDiag.blockDiagonal'`, `Matrix.IsPosSpecDiag.blockDiagonal'_hyperbolicPow`.
* `Matrix.PosDef.rpow_half_posDef`, `Matrix.PosDef.isPosSpecDiag_mul`,
  `Matrix.PosDef.isPosSpecDiag_inv_mul`,
  `Matrix.PosDef.eigenvalues₀_diagSigmaBlock_inv_mul_weaklyLogSubmajorizedBy`,
  `Matrix.PosDef.prod_det_one_add_hyperbolicPow_inv_mul_le`,
  `Matrix.PosDef.eigenvalues₀_sigmaBlock_inv_mul_le`.

## References

* Tin-Yau Tam, Pingping Zhang, *Weak log majorization and determinantal inequalities*,
  arXiv:1611.05108 (2016) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Matrix NormedSpace Unitary
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-! ### 1. Real-Spectrum Diagonalizable and Hyperbolic Matrices -/

section Definitions

/-- A square matrix `Y` over `𝕜` is real-spectrum diagonalizable (`Y ∈ 𝔻_n`) if it is similar
over `𝕜` to a diagonal matrix with real diagonal entries. -/
@[expose] def IsRealSpecDiag (Y : Matrix n n 𝕜) : Prop :=
  ∃ (S : Matrix n n 𝕜) (d : n → ℝ), IsUnit S.det ∧ Y = S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹

theorem isRealSpecDiag_iff (Y : Matrix n n 𝕜) :
    Y.IsRealSpecDiag ↔
      ∃ (S : Matrix n n 𝕜) (d : n → ℝ), IsUnit S.det ∧ Y = S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹ :=
  Iff.rfl

/-- A square matrix `X` over `𝕜` is hyperbolic (`X ∈ ℍ_n`) if it is similar over `𝕜` to a
diagonal matrix with strictly positive real diagonal entries. -/
@[expose] def IsPosSpecDiag (X : Matrix n n 𝕜) : Prop :=
  ∃ (S : Matrix n n 𝕜) (d : n → ℝ),
    IsUnit S.det ∧ (∀ i, 0 < d i) ∧ X = S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹

theorem isPosSpecDiag_iff (X : Matrix n n 𝕜) :
    X.IsPosSpecDiag ↔
      ∃ (S : Matrix n n 𝕜) (d : n → ℝ),
        IsUnit S.det ∧ (∀ i, 0 < d i) ∧ X = S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹ :=
  Iff.rfl

theorem IsPosSpecDiag.isRealSpecDiag {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) :
    X.IsRealSpecDiag :=
  let ⟨S, d, hS, _, hEq⟩ := hX
  ⟨S, d, hS, hEq⟩

theorem isRealSpecDiag_diagonal (d : n → ℝ) :
    (diagonal (fun i ↦ (d i : 𝕜))).IsRealSpecDiag :=
  ⟨1, d, by simp, by simp⟩

theorem isPosSpecDiag_diagonal {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal (fun i ↦ (d i : 𝕜))).IsPosSpecDiag :=
  ⟨1, d, by simp, hd, by simp⟩

theorem IsRealSpecDiag.conj {Y : Matrix n n 𝕜} (hY : Y.IsRealSpecDiag)
    (P : Matrix n n 𝕜) (hP : IsUnit P.det) :
    (P * Y * P⁻¹).IsRealSpecDiag := by
  obtain ⟨S, d, hS, rfl⟩ := hY
  have hPS : IsUnit (P * S).det := by rw [det_mul]; exact hP.mul hS
  refine ⟨P * S, d, hPS, ?_⟩
  rw [Matrix.mul_inv_rev P S]
  simp only [Matrix.mul_assoc]

theorem IsPosSpecDiag.conj {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag)
    (P : Matrix n n 𝕜) (hP : IsUnit P.det) :
    (P * X * P⁻¹).IsPosSpecDiag := by
  obtain ⟨S, d, hS, hd, rfl⟩ := hX
  have hPS : IsUnit (P * S).det := by rw [det_mul]; exact hP.mul hS
  refine ⟨P * S, d, hPS, hd, ?_⟩
  rw [Matrix.mul_inv_rev P S]
  simp only [Matrix.mul_assoc]

theorem IsRealSpecDiag.smul {Y : Matrix n n 𝕜} (hY : Y.IsRealSpecDiag) (c : ℝ) :
    (c • Y).IsRealSpecDiag := by
  obtain ⟨S, d, hS, rfl⟩ := hY
  refine ⟨S, fun i ↦ c * d i, hS, ?_⟩
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij, RCLike.real_smul_eq_coe_mul]

private lemma isUnit_unitary_coe (U : unitaryGroup n 𝕜) : IsUnit (U : Matrix n n 𝕜) :=
  (Group.isUnit U).map (Submonoid.subtype _)

private lemma isUnit_det_unitary_coe (U : unitaryGroup n 𝕜) :
    IsUnit (U : Matrix n n 𝕜).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_unitary_coe U)

private lemma spectral_theorem_inv {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
      (hA.eigenvectorUnitary : Matrix n n 𝕜)⁻¹ := by
  have hspec := hA.spectral_theorem
  rw [conjStarAlgAut_apply] at hspec
  change A = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
    diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
    star (hA.eigenvectorUnitary : Matrix n n 𝕜) at hspec
  have hUinv : ((hA.eigenvectorUnitary : Matrix n n 𝕜))⁻¹ =
      star (hA.eigenvectorUnitary : Matrix n n 𝕜) :=
    Matrix.inv_eq_right_inv (by simp)
  rwa [← hUinv] at hspec

/-- Every Hermitian matrix over `𝕜` is real-spectrum diagonalizable. -/
theorem IsHermitian.isRealSpecDiag {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.IsRealSpecDiag :=
  ⟨hA.eigenvectorUnitary, hA.eigenvalues, isUnit_det_unitary_coe _, spectral_theorem_inv hA⟩

/-- Every positive definite matrix over `𝕜` is hyperbolic. -/
theorem PosDef.isPosSpecDiag {A : Matrix n n 𝕜} (hA : A.PosDef) :
    A.IsPosSpecDiag :=
  ⟨hA.isHermitian.eigenvectorUnitary, hA.isHermitian.eigenvalues,
    isUnit_det_unitary_coe _, fun i ↦ hA.eigenvalues_pos i,
    spectral_theorem_inv hA.isHermitian⟩

theorem IsPosSpecDiag.isUnit {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) : IsUnit X := by
  obtain ⟨S, d, hS, hd, rfl⟩ := hX
  have hU : IsUnit S := (Matrix.isUnit_iff_isUnit_det _).mpr hS
  have hD : IsUnit (diagonal (fun i ↦ (d i : 𝕜))) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr <| by
      rw [det_diagonal]
      exact IsUnit.prod_iff.mpr fun i _ ↦ Ne.isUnit (RCLike.ofReal_ne_zero.mpr (hd i).ne')
  exact (hU.mul hD).mul ((Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [det_nonsing_inv]; exact hS.ringInverse)

theorem IsPosSpecDiag.det_re_pos {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) :
    0 < RCLike.re X.det := by
  obtain ⟨S, d, hS, hd, rfl⟩ := hX
  have hS_ne : S.det ≠ 0 := hS.ne_zero
  have hdet : (S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹).det =
      ((∏ i : n, d i : ℝ) : 𝕜) := by
    rw [det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv, mul_comm (S.det * _),
      ← mul_assoc, inv_mul_cancel₀ hS_ne, one_mul, det_diagonal, RCLike.ofReal_prod]
  rw [hdet, RCLike.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hd i

end Definitions

/-! ### 2. Canonical Sorted Real Spectrum of `IsRealSpecDiag` and `IsPosSpecDiag` -/

section SortedSpectrum

private lemma conj_diagonal_charpoly (S : Matrix n n 𝕜) (hS : IsUnit S.det) (d : n → ℝ) :
    (S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C (d i : 𝕜)) := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hS, Matrix.one_mul,
    Matrix.charpoly_diagonal]

private lemma card_filter_rel_eq {N : ℕ} {f g : Fin N → ℝ} (r : ℝ → ℝ → Prop) [DecidableRel r]
    (hcard : ∀ x : ℝ, #{i : Fin N | f i = x} = #{i : Fin N | g i = x}) (x : ℝ) :
    #{i : Fin N | r x (f i)} = #{i : Fin N | r x (g i)} := by
  let s : Finset ℝ := (univ.image f ∪ univ.image g).filter (r x)
  have hsplit : ∀ u : Fin N → ℝ, univ.image u ⊆ univ.image f ∪ univ.image g →
      #{i : Fin N | r x (u i)} = ∑ y ∈ s, #{i : Fin N | u i = y} := fun u hsub ↦ by
    have hpart : (univ.filter fun i : Fin N ↦ r x (u i)) =
        s.biUnion fun y ↦ univ.filter fun i : Fin N ↦ u i = y := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, s]
      exact ⟨fun hxi ↦ ⟨u i, ⟨hsub (mem_image_of_mem u (mem_univ i)), hxi⟩, rfl⟩,
        fun ⟨y, ⟨_, hxy⟩, hiy⟩ ↦ hiy ▸ hxy⟩
    rw [hpart, Finset.card_biUnion]
    intro y _ z _ hyz
    exact Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      hyz ((mem_filter.mp hi1).2.symm.trans (mem_filter.mp hi2).2)
  rw [hsplit f subset_union_left, hsplit g subset_union_right]
  exact Finset.sum_congr rfl fun y _ ↦ hcard y

private lemma antitone_eq_of_card_eq {N : ℕ} {f g : Fin N → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hcard : ∀ x : ℝ, #{i : Fin N | f i = x} = #{i : Fin N | g i = x}) :
    f = g := by
  ext k
  set x := f k
  have hle_eq : #{i : Fin N | x ≤ f i} = #{i : Fin N | x ≤ g i} :=
    card_filter_rel_eq (· ≤ ·) hcard x
  have hlt_eq : #{i : Fin N | x < f i} = #{i : Fin N | x < g i} :=
    card_filter_rel_eq (· < ·) hcard x
  have hk_le : k.val < #{i : Fin N | x ≤ f i} :=
    (Tuple.lt_card_ge_iff_apply_ge_of_antitone hf).mpr le_rfl
  have hk_lt : ¬ (k.val < #{i : Fin N | x < f i}) := by
    rw [Tuple.lt_card_gt_iff_apply_gt_of_antitone hf]
    exact lt_irrefl x
  rw [hle_eq, Tuple.lt_card_ge_iff_apply_ge_of_antitone hg] at hk_le
  rw [hlt_eq, Tuple.lt_card_gt_iff_apply_gt_of_antitone hg] at hk_lt
  exact le_antisymm hk_le (not_lt.mp hk_lt)

omit [Fintype n] [DecidableEq n] in
private lemma rootMultiplicity_prod_linear (s : Finset n) (f : n → 𝕜) (z : 𝕜) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).rootMultiplicity z =
      ∑ i ∈ s, (Polynomial.X - Polynomial.C (f i)).rootMultiplicity z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      rw [Finset.prod_insert his, Finset.sum_insert his,
        Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _)),
        ih]

private lemma decSort_eq_of_conj_diagonal_eq {S₁ S₂ : Matrix n n 𝕜} {d₁ d₂ : n → ℝ}
    (hS₁ : IsUnit S₁.det) (hS₂ : IsUnit S₂.det)
    (heq : S₁ * diagonal (fun i ↦ (d₁ i : 𝕜)) * S₁⁻¹ =
      S₂ * diagonal (fun i ↦ (d₂ i : 𝕜)) * S₂⁻¹) :
    TauCeti.decSort (d₁ ∘ (Fintype.equivFin n).symm) =
      TauCeti.decSort (d₂ ∘ (Fintype.equivFin n).symm) := by
  refine antitone_eq_of_card_eq (TauCeti.decSort_antitone _) (TauCeti.decSort_antitone _)
    fun x ↦ ?_
  have hpoly : (∏ i : n, (Polynomial.X - Polynomial.C (d₁ i : 𝕜))) =
      ∏ i : n, (Polynomial.X - Polynomial.C (d₂ i : 𝕜)) := by
    rw [← conj_diagonal_charpoly S₁ hS₁ d₁, ← conj_diagonal_charpoly S₂ hS₂ d₂, heq]
  have hroot : (∏ i : n, (Polynomial.X - Polynomial.C (d₁ i : 𝕜))).rootMultiplicity (x : 𝕜) =
      (∏ i : n, (Polynomial.X - Polynomial.C (d₂ i : 𝕜))).rootMultiplicity (x : 𝕜) :=
    congrArg (fun p : Polynomial 𝕜 ↦ p.rootMultiplicity (x : 𝕜)) hpoly
  have hmult : ∀ d : n → ℝ,
      (∏ i : n, (Polynomial.X - Polynomial.C (d i : 𝕜))).rootMultiplicity (x : 𝕜) =
        #{i : Fin (Fintype.card n) | TauCeti.decSort (d ∘ (Fintype.equivFin n).symm) i = x} :=
    fun d ↦ by
      rw [rootMultiplicity_prod_linear univ (fun i ↦ (d i : 𝕜)) (x : 𝕜)]
      have hterm : ∀ i : n,
          (Polynomial.X - Polynomial.C (d i : 𝕜)).rootMultiplicity (x : 𝕜) =
            if d i = x then 1 else 0 := fun i ↦ by
        rw [Polynomial.rootMultiplicity_X_sub_C]
        by_cases hix : d i = x
        · simp [hix]
        · have hcne : (x : 𝕜) ≠ (d i : 𝕜) := fun h ↦ hix (RCLike.ofReal_injective h.symm)
          simp [hix, hcne]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_boole, Nat.cast_id]
      have hcard1 : #{i : n | d i = x} = #{i : Fin (Fintype.card n) |
          (d ∘ (Fintype.equivFin n).symm) i = x} :=
        Finset.card_equiv (Fintype.equivFin n) fun i ↦ by simp
      rw [hcard1]
      obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (d ∘ (Fintype.equivFin n).symm)
      rw [hσ]
      exact (Finset.card_equiv σ fun i ↦ by simp).symm
  rw [← hmult d₁, ← hmult d₂, hroot]

private lemma decSort_comp_perm_eq {N : ℕ} {u : Fin N → ℝ} (hu : Antitone u)
    (σ : Equiv.Perm (Fin N)) :
    TauCeti.decSort (u ∘ σ) = u := by
  rw [TauCeti.decSort_comp_perm, TauCeti.decSort_eq_self_of_antitone hu]

/-- Canonical nonincreasing tuple of real eigenvalues of a real-spectrum diagonalizable matrix
`Y : Matrix n n 𝕜`. -/
@[expose] def IsRealSpecDiag.eigenvalues₀ {Y : Matrix n n 𝕜} (hY : Y.IsRealSpecDiag) :
    Fin (Fintype.card n) → ℝ :=
  TauCeti.decSort ((Classical.choose (Classical.choose_spec hY)) ∘ (Fintype.equivFin n).symm)

/-- Canonical nonincreasing tuple of positive eigenvalues of a hyperbolic matrix
`X : Matrix n n 𝕜`. -/
@[expose] def IsPosSpecDiag.eigenvalues₀ {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) :
    Fin (Fintype.card n) → ℝ :=
  hX.isRealSpecDiag.eigenvalues₀

theorem IsRealSpecDiag.eigenvalues₀_antitone {Y : Matrix n n 𝕜} (hY : Y.IsRealSpecDiag) :
    Antitone hY.eigenvalues₀ :=
  TauCeti.decSort_antitone _

theorem IsPosSpecDiag.eigenvalues₀_antitone {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) :
    Antitone hX.eigenvalues₀ :=
  hX.isRealSpecDiag.eigenvalues₀_antitone

theorem IsRealSpecDiag.eigenvalues₀_eq_of_conj_diagonal {Y : Matrix n n 𝕜}
    (hY : Y.IsRealSpecDiag) {S : Matrix n n 𝕜} {d : n → ℝ}
    (hS : IsUnit S.det) (hEq : Y = S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹) :
    hY.eigenvalues₀ = TauCeti.decSort (d ∘ (Fintype.equivFin n).symm) := by
  obtain ⟨hS₀, hEq₀⟩ := Classical.choose_spec (Classical.choose_spec hY)
  exact decSort_eq_of_conj_diagonal_eq hS₀ hS (hEq₀.symm.trans hEq)

theorem IsPosSpecDiag.eigenvalues₀_eq_of_conj_diagonal {X : Matrix n n 𝕜}
    (hX : X.IsPosSpecDiag) {S : Matrix n n 𝕜} {d : n → ℝ}
    (hS : IsUnit S.det) (hEq : X = S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹) :
    hX.eigenvalues₀ = TauCeti.decSort (d ∘ (Fintype.equivFin n).symm) :=
  hX.isRealSpecDiag.eigenvalues₀_eq_of_conj_diagonal hS hEq

theorem IsPosSpecDiag.eigenvalues₀_pos {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag)
    (i : Fin (Fintype.card n)) : 0 < hX.eigenvalues₀ i := by
  obtain ⟨S, d, hS, hd, hEq⟩ := hX
  have hX' : X.IsPosSpecDiag := ⟨S, d, hS, hd, hEq⟩
  rw [hX'.eigenvalues₀_eq_of_conj_diagonal hS hEq, TauCeti.decSort_eq_comp_sortDesc]
  exact hd _

theorem IsHermitian.isRealSpecDiag_eigenvalues₀_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.isRealSpecDiag.eigenvalues₀ = hA.eigenvalues₀ := by
  rw [hA.isRealSpecDiag.eigenvalues₀_eq_of_conj_diagonal (isUnit_det_unitary_coe _)
    (spectral_theorem_inv hA)]
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let σ : Equiv.Perm (Fin (Fintype.card n)) := (Fintype.equivFin n).symm.trans e.symm
  have hcomp : (hA.eigenvalues ∘ (Fintype.equivFin n).symm) = hA.eigenvalues₀ ∘ σ := by
    ext i
    have h0 := (hA.eigenvalues_apply_equivOfCardEq (e.symm ((Fintype.equivFin n).symm i))).symm
    rw [e.apply_symm_apply] at h0
    exact h0
  rw [hcomp]
  exact decSort_comp_perm_eq hA.eigenvalues₀_antitone σ

theorem IsRealSpecDiag.eigenvalues₀_conj {Y : Matrix n n 𝕜} (hY : Y.IsRealSpecDiag)
    (P : Matrix n n 𝕜) (hP : IsUnit P.det) :
    (hY.conj P hP).eigenvalues₀ = hY.eigenvalues₀ := by
  obtain ⟨S, d, hS, rfl⟩ := hY
  have hY' : (S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹).IsRealSpecDiag := ⟨S, d, hS, rfl⟩
  have hPS : IsUnit (P * S).det := by rw [det_mul]; exact hP.mul hS
  have heq : P * (S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹) * P⁻¹ =
      (P * S) * diagonal (fun i ↦ (d i : 𝕜)) * (P * S)⁻¹ := by
    rw [Matrix.mul_inv_rev P S]
    simp only [Matrix.mul_assoc]
  rw [(hY'.conj P hP).eigenvalues₀_eq_of_conj_diagonal hPS heq,
    hY'.eigenvalues₀_eq_of_conj_diagonal hS rfl]

theorem IsPosSpecDiag.eigenvalues₀_conj {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag)
    (P : Matrix n n 𝕜) (hP : IsUnit P.det) :
    (hX.conj P hP).eigenvalues₀ = hX.eigenvalues₀ :=
  hX.isRealSpecDiag.eigenvalues₀_conj P hP

end SortedSpectrum

/-! ### 3. Bijectivity of `exp : 𝔻_n → ℍ_n` and Hyperbolic Logarithm -/

section ExponentialBijection

private lemma ofReal_real_exp (x : ℝ) :
    ((Real.exp x : ℝ) : 𝕜) = NormedSpace.exp (x : 𝕜) := by
  rw [Real.exp_eq_exp_ℝ, ← NormedSpace.algebraMap_exp_comm]

private lemma exp_conj_diagonal (S : Matrix n n 𝕜) (hS : IsUnit S.det) (d : n → ℝ) :
    NormedSpace.exp (S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹) =
      S * diagonal (fun i ↦ (Real.exp (d i) : 𝕜)) * S⁻¹ := by
  have hU : IsUnit S := (Matrix.isUnit_iff_isUnit_det _).mpr hS
  rw [Matrix.exp_conj S _ hU, Matrix.exp_diagonal]
  congr 2
  ext i j
  simp only [diagonal_apply]
  split_ifs with hij
  · subst hij; simp [ofReal_real_exp]
  · simp

/-- The matrix exponential maps `IsRealSpecDiag` (`𝔻_n`) into `IsPosSpecDiag` (`ℍ_n`). -/
theorem IsRealSpecDiag.exp_isPosSpecDiag {Y : Matrix n n 𝕜} (hY : Y.IsRealSpecDiag) :
    (NormedSpace.exp Y).IsPosSpecDiag := by
  obtain ⟨S, d, hS, rfl⟩ := hY
  exact ⟨S, fun i ↦ Real.exp (d i), hS, fun i ↦ Real.exp_pos (d i), exp_conj_diagonal S hS d⟩

private def conjAlgHom (S : Matrix n n 𝕜) (hS : IsUnit S.det) :
    Matrix n n 𝕜 →ₐ[ℝ] Matrix n n 𝕜 where
  toFun M := S * M * S⁻¹
  map_one' := by simp [Matrix.mul_nonsing_inv S hS]
  map_mul' X Y := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S⁻¹ S (Y * S⁻¹), Matrix.nonsing_inv_mul S hS, Matrix.one_mul]
  map_zero' := by simp
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.mul_nonsing_inv S hS]

private def diagonalRealAlgHom : (n → ℝ) →ₐ[ℝ] Matrix n n 𝕜 where
  toFun v := diagonal (fun i ↦ (v i : 𝕜))
  map_one' := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  map_mul' u v := by
    ext i j
    rw [diagonal_mul_diagonal]
    simp
  map_zero' := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  map_add' u v := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  commutes' r := by
    ext i j
    change diagonal (fun _ : n ↦ (r : 𝕜)) i j = diagonal (fun _ : n ↦ algebraMap ℝ 𝕜 r) i j
    rw [Algebra.algebraMap_eq_smul_one]
    simp [RCLike.real_smul_eq_coe_mul]

private lemma aeval_conj_diagonal_exp (S : Matrix n n 𝕜) (hS : IsUnit S.det) (d : n → ℝ)
    (Q : Polynomial ℝ)
    (hQ : ∀ i : n, Polynomial.eval (Real.exp (d i)) Q = d i) :
    Polynomial.aeval (S * diagonal (fun i ↦ (Real.exp (d i) : 𝕜)) * S⁻¹) Q =
      S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹ := by
  have h1 : S * diagonal (fun i ↦ (Real.exp (d i) : 𝕜)) * S⁻¹ =
      conjAlgHom S hS (diagonalRealAlgHom (n := n) (𝕜 := 𝕜) (fun i ↦ Real.exp (d i))) := rfl
  rw [h1, Polynomial.aeval_algHom_apply (conjAlgHom S hS),
    Polynomial.aeval_algHom_apply (diagonalRealAlgHom (n := n) (𝕜 := 𝕜))]
  have harg : Polynomial.aeval (fun i ↦ Real.exp (d i)) Q = d := by
    ext i
    simp only [Polynomial.aeval_pi, AlgHom.pi_apply, Polynomial.coe_aeval_eq_eval, hQ]
  rw [harg]
  rfl

/-- **Injectivity of `exp` on `𝔻_n`**: two real-spectrum diagonalizable matrices with the same
exponential are equal. -/
theorem IsRealSpecDiag.exp_injOn :
    Set.InjOn (NormedSpace.exp : Matrix n n 𝕜 → Matrix n n 𝕜) {Y | Y.IsRealSpecDiag} := by
  rintro Y₁ ⟨S₁, d₁, hS₁, rfl⟩ Y₂ ⟨S₂, d₂, hS₂, rfl⟩ hexp
  rw [exp_conj_diagonal S₁ hS₁ d₁, exp_conj_diagonal S₂ hS₂ d₂] at hexp
  let s : Finset ℝ := univ.image d₁ ∪ univ.image d₂
  let Q : Polynomial ℝ := Lagrange.interpolate s Real.exp id
  have hQ₁ : ∀ i : n, Polynomial.eval (Real.exp (d₁ i)) Q = d₁ i := fun i ↦
    Lagrange.eval_interpolate_at_node id Real.exp_injective.injOn
      (mem_union_left _ (mem_image_of_mem d₁ (mem_univ i)))
  have hQ₂ : ∀ i : n, Polynomial.eval (Real.exp (d₂ i)) Q = d₂ i := fun i ↦
    Lagrange.eval_interpolate_at_node id Real.exp_injective.injOn
      (mem_union_right _ (mem_image_of_mem d₂ (mem_univ i)))
  calc S₁ * diagonal (fun i ↦ (d₁ i : 𝕜)) * S₁⁻¹
      = Polynomial.aeval (S₁ * diagonal (fun i ↦ (Real.exp (d₁ i) : 𝕜)) * S₁⁻¹) Q :=
          (aeval_conj_diagonal_exp S₁ hS₁ d₁ Q hQ₁).symm
    _ = Polynomial.aeval (S₂ * diagonal (fun i ↦ (Real.exp (d₂ i) : 𝕜)) * S₂⁻¹) Q := by
          rw [hexp]
    _ = S₂ * diagonal (fun i ↦ (d₂ i : 𝕜)) * S₂⁻¹ :=
          aeval_conj_diagonal_exp S₂ hS₂ d₂ Q hQ₂

/-- **Bijectivity of `exp : 𝔻_n → ℍ_n`**: the matrix exponential is a bijection from
real-spectrum diagonalizable matrices onto hyperbolic matrices. -/
theorem exp_bijOn_isRealSpecDiag :
    Set.BijOn (NormedSpace.exp : Matrix n n 𝕜 → Matrix n n 𝕜)
      {Y | Y.IsRealSpecDiag} {X | X.IsPosSpecDiag} := by
  refine ⟨fun _ hY ↦ hY.exp_isPosSpecDiag, IsRealSpecDiag.exp_injOn, ?_⟩
  rintro X ⟨S, d, hS, hd, rfl⟩
  refine ⟨S * diagonal (fun i ↦ (Real.log (d i) : 𝕜)) * S⁻¹, ⟨S, fun i ↦ Real.log (d i), hS, rfl⟩,
    ?_⟩
  rw [exp_conj_diagonal S hS (fun i ↦ Real.log (d i))]
  congr 2
  ext i j
  simp only [diagonal_apply]
  split_ifs with hij
  · subst hij; rw [Real.exp_log (hd i)]
  · rfl

theorem IsPosSpecDiag.existsUnique_isRealSpecDiag_exp {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) :
    ∃! Y : Matrix n n 𝕜, Y.IsRealSpecDiag ∧ NormedSpace.exp Y = X := by
  obtain ⟨Y, hY, hexp⟩ := exp_bijOn_isRealSpecDiag.surjOn hX
  exact ⟨Y, ⟨hY, hexp⟩, fun Y' ⟨hY', hexp'⟩ ↦
    IsRealSpecDiag.exp_injOn hY' hY (hexp'.trans hexp.symm)⟩

/-- The canonical real-spectrum logarithm `hyperbolicLog X ∈ 𝔻_n` of a hyperbolic matrix
`X ∈ ℍ_n`, defined as the unique `Y ∈ 𝔻_n` with `exp Y = X`. -/
@[expose] def hyperbolicLog (X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  by classical exact if hX : X.IsPosSpecDiag then
    Classical.choose hX.existsUnique_isRealSpecDiag_exp else 0

theorem hyperbolicLog_def (X : Matrix n n 𝕜) :
    hyperbolicLog X =
      by classical exact if hX : X.IsPosSpecDiag then
        Classical.choose hX.existsUnique_isRealSpecDiag_exp else 0 := by
  rfl

theorem IsPosSpecDiag.isRealSpecDiag_hyperbolicLog {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) :
    (hyperbolicLog X).IsRealSpecDiag := by
  classical
  rw [hyperbolicLog_def]
  split_ifs
  exact (Classical.choose_spec hX.existsUnique_isRealSpecDiag_exp).1.1

@[simp]
theorem IsPosSpecDiag.exp_hyperbolicLog {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) :
    NormedSpace.exp (hyperbolicLog X) = X := by
  classical
  rw [hyperbolicLog_def]
  split_ifs
  exact (Classical.choose_spec hX.existsUnique_isRealSpecDiag_exp).1.2

theorem IsPosSpecDiag.hyperbolicLog_eq_of_exp_eq {X Y : Matrix n n 𝕜} (hX : X.IsPosSpecDiag)
    (hY : Y.IsRealSpecDiag) (hexp : NormedSpace.exp Y = X) :
    hyperbolicLog X = Y := by
  classical
  rw [hyperbolicLog_def]
  split_ifs
  exact ((Classical.choose_spec hX.existsUnique_isRealSpecDiag_exp).2 Y ⟨hY, hexp⟩).symm

@[simp]
theorem IsRealSpecDiag.hyperbolicLog_exp {Y : Matrix n n 𝕜} (hY : Y.IsRealSpecDiag) :
    hyperbolicLog (NormedSpace.exp Y) = Y :=
  hY.exp_isPosSpecDiag.hyperbolicLog_eq_of_exp_eq hY rfl

theorem IsPosSpecDiag.hyperbolicLog_conj_diagonal {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag)
    {S : Matrix n n 𝕜} {d : n → ℝ} (hS : IsUnit S.det) (hd : ∀ i, 0 < d i)
    (hEq : X = S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹) :
    hyperbolicLog X = S * diagonal (fun i ↦ (Real.log (d i) : 𝕜)) * S⁻¹ := by
  refine hX.hyperbolicLog_eq_of_exp_eq ⟨S, fun i ↦ Real.log (d i), hS, rfl⟩ ?_
  rw [exp_conj_diagonal S hS (fun i ↦ Real.log (d i)), hEq]
  congr 2
  ext i j
  simp only [diagonal_apply]
  split_ifs with hij
  · subst hij; rw [Real.exp_log (hd i)]
  · rfl

end ExponentialBijection

/-! ### 4. Real Powers `X^p` (`p ∈ ℝ`) of Hyperbolic Matrices -/

section HyperbolicPow

/-- The real power `hyperbolicPow X p = exp (p • hyperbolicLog X)` of a hyperbolic matrix `X`
for `p : ℝ`. -/
@[expose] def hyperbolicPow (X : Matrix n n 𝕜) (p : ℝ) : Matrix n n 𝕜 :=
  NormedSpace.exp (p • hyperbolicLog X)

theorem hyperbolicPow_def (X : Matrix n n 𝕜) (p : ℝ) :
    hyperbolicPow X p = NormedSpace.exp (p • hyperbolicLog X) := rfl

theorem IsPosSpecDiag.hyperbolicPow_eq_conj_diagonal {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag)
    {S : Matrix n n 𝕜} {d : n → ℝ} (hS : IsUnit S.det) (hd : ∀ i, 0 < d i)
    (hEq : X = S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹) (p : ℝ) :
    hyperbolicPow X p = S * diagonal (fun i ↦ ((d i ^ p : ℝ) : 𝕜)) * S⁻¹ := by
  rw [hyperbolicPow_def, hX.hyperbolicLog_conj_diagonal hS hd hEq]
  have hsmul : p • (S * diagonal (fun i ↦ (Real.log (d i) : 𝕜)) * S⁻¹) =
      S * diagonal (fun i ↦ ((p * Real.log (d i) : ℝ) : 𝕜)) * S⁻¹ := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij, RCLike.real_smul_eq_coe_mul]
  rw [hsmul, exp_conj_diagonal S hS]
  congr 2
  ext i j
  simp only [diagonal_apply]
  split_ifs with hij
  · subst hij; rw [mul_comm, ← Real.rpow_def_of_pos (hd i)]
  · rfl

theorem IsPosSpecDiag.isPosSpecDiag_hyperbolicPow {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag)
    (p : ℝ) : (hyperbolicPow X p).IsPosSpecDiag := by
  obtain ⟨S, d, hS, hd, hEq⟩ := hX
  have hX' : X.IsPosSpecDiag := ⟨S, d, hS, hd, hEq⟩
  exact ⟨S, fun i ↦ d i ^ p, hS, fun i ↦ Real.rpow_pos_of_pos (hd i) p,
    hX'.hyperbolicPow_eq_conj_diagonal hS hd hEq p⟩

@[simp]
theorem hyperbolicPow_zero (X : Matrix n n 𝕜) :
    hyperbolicPow X 0 = 1 := by
  rw [hyperbolicPow_def, zero_smul, NormedSpace.exp_zero]

@[simp]
theorem IsPosSpecDiag.hyperbolicPow_one {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) :
    hyperbolicPow X 1 = X := by
  rw [hyperbolicPow_def, one_smul, hX.exp_hyperbolicLog]

theorem IsPosSpecDiag.hyperbolicPow_neg_one {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) :
    hyperbolicPow X (-1) = X⁻¹ := by
  rw [hyperbolicPow_def, neg_one_smul, Matrix.exp_neg, hX.exp_hyperbolicLog]

theorem IsPosSpecDiag.hyperbolicPow_add {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) (p q : ℝ) :
    hyperbolicPow X (p + q) = hyperbolicPow X p * hyperbolicPow X q := by
  obtain ⟨S, d, hS, hd, hEq⟩ := hX
  have hX' : X.IsPosSpecDiag := ⟨S, d, hS, hd, hEq⟩
  rw [hX'.hyperbolicPow_eq_conj_diagonal hS hd hEq (p + q),
    hX'.hyperbolicPow_eq_conj_diagonal hS hd hEq p,
    hX'.hyperbolicPow_eq_conj_diagonal hS hd hEq q]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S⁻¹ S (diagonal _ * S⁻¹), Matrix.nonsing_inv_mul S hS, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _) (diagonal _) S⁻¹, diagonal_mul_diagonal]
  congr 2
  ext i j
  simp only [diagonal_apply]
  split_ifs with hij
  · subst hij; rw [Real.rpow_add (hd i), RCLike.ofReal_mul]
  · rfl

theorem IsPosSpecDiag.hyperbolicPow_mul {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) (p q : ℝ) :
    hyperbolicPow (hyperbolicPow X p) q = hyperbolicPow X (p * q) := by
  obtain ⟨S, d, hS, hd, hEq⟩ := hX
  have hX' : X.IsPosSpecDiag := ⟨S, d, hS, hd, hEq⟩
  have hXp : (hyperbolicPow X p).IsPosSpecDiag := hX'.isPosSpecDiag_hyperbolicPow p
  rw [hXp.hyperbolicPow_eq_conj_diagonal hS (fun i ↦ Real.rpow_pos_of_pos (hd i) p)
      (hX'.hyperbolicPow_eq_conj_diagonal hS hd hEq p) q,
    hX'.hyperbolicPow_eq_conj_diagonal hS hd hEq (p * q)]
  congr 2
  ext i j
  simp only [diagonal_apply]
  split_ifs with hij
  · subst hij; rw [← Real.rpow_mul (hd i).le]
  · rfl

theorem IsPosSpecDiag.hyperbolicPow_natCast {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) (m : ℕ) :
    hyperbolicPow X m = X ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, hX.hyperbolicPow_add, ih, hX.hyperbolicPow_one, pow_succ]

theorem IsPosSpecDiag.hyperbolicPow_intCast {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag) (z : ℤ) :
    hyperbolicPow X z = X ^ z := by
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · simp [hX.hyperbolicPow_natCast]
  · have hX_det : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
    have hpow : hyperbolicPow X (-(m : ℝ)) = (hyperbolicPow X m)⁻¹ := by
      refine (Matrix.inv_eq_right_inv ?_).symm
      rw [← hX.hyperbolicPow_add, add_neg_cancel, hyperbolicPow_zero]
    rw [Int.cast_neg, Int.cast_natCast, hpow, hX.hyperbolicPow_natCast, Matrix.zpow_neg hX_det,
      zpow_natCast]

theorem IsPosSpecDiag.hyperbolicPow_conj {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag)
    (P : Matrix n n 𝕜) (hP : IsUnit P.det) (p : ℝ) :
    hyperbolicPow (P * X * P⁻¹) p = P * hyperbolicPow X p * P⁻¹ := by
  obtain ⟨S, d, hS, hd, rfl⟩ := hX
  have hX' : (S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹).IsPosSpecDiag := ⟨S, d, hS, hd, rfl⟩
  have hPS : IsUnit (P * S).det := by rw [det_mul]; exact hP.mul hS
  have heq : P * (S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹) * P⁻¹ =
      (P * S) * diagonal (fun i ↦ (d i : 𝕜)) * (P * S)⁻¹ := by
    rw [Matrix.mul_inv_rev P S]
    simp only [Matrix.mul_assoc]
  rw [(hX'.conj P hP).hyperbolicPow_eq_conj_diagonal hPS hd heq p,
    hX'.hyperbolicPow_eq_conj_diagonal hS hd rfl p, Matrix.mul_inv_rev P S]
  simp only [Matrix.mul_assoc]

theorem IsPosSpecDiag.eigenvalues₀_hyperbolicPow_of_nonneg {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag)
    {p : ℝ} (hp : 0 ≤ p) :
    (hX.isPosSpecDiag_hyperbolicPow p).eigenvalues₀ = fun i ↦ hX.eigenvalues₀ i ^ p := by
  obtain ⟨S, d, hS, hd, rfl⟩ := hX
  have hX' : (S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹).IsPosSpecDiag := ⟨S, d, hS, hd, rfl⟩
  rw [(hX'.isPosSpecDiag_hyperbolicPow p).eigenvalues₀_eq_of_conj_diagonal hS
    (hX'.hyperbolicPow_eq_conj_diagonal hS hd rfl p),
    hX'.eigenvalues₀_eq_of_conj_diagonal hS rfl]
  let v : Fin (Fintype.card n) → ℝ := d ∘ (Fintype.equivFin n).symm
  let σ : Equiv.Perm (Fin (Fintype.card n)) := Tuple.sortDesc v
  have hv_dec : v ∘ σ = TauCeti.decSort v := (TauCeti.decSort_eq_comp_sortDesc v).symm
  let w : Fin (Fintype.card n) → ℝ := (fun t : ℝ ↦ t ^ p) ∘ v
  have hanti_pow : Antitone (w ∘ σ) := by
    intro a b hab
    have hb_pos : 0 < (v ∘ σ) b := by simp [v, hd]
    have hba : (v ∘ σ) b ≤ (v ∘ σ) a := by
      simpa only [hv_dec] using TauCeti.decSort_antitone v hab
    exact Real.rpow_le_rpow hb_pos.le hba hp
  rw [show ((fun i ↦ d i ^ p) ∘ (Fintype.equivFin n).symm) = w from rfl,
    TauCeti.decSort_eq_comp_sortDesc]
  refine (Tuple.unique_antitone (Tuple.antitone_sortDesc w) hanti_pow).trans ?_
  ext i
  exact congrArg (· ^ p) (congrFun hv_dec i)

theorem IsPosSpecDiag.det_one_add_hyperbolicPow {X : Matrix n n 𝕜} (hX : X.IsPosSpecDiag)
    (p : ℝ) :
    (1 + hyperbolicPow X p).det =
      ∏ i : Fin (Fintype.card n), ((1 + hX.eigenvalues₀ i ^ p : ℝ) : 𝕜) := by
  obtain ⟨S, d, hS, hd, rfl⟩ := hX
  have hX' : (S * diagonal (fun i ↦ (d i : 𝕜)) * S⁻¹).IsPosSpecDiag := ⟨S, d, hS, hd, rfl⟩
  rw [hX'.hyperbolicPow_eq_conj_diagonal hS hd rfl p]
  have h1 : (1 : Matrix n n 𝕜) = S * diagonal (fun _ ↦ (1 : 𝕜)) * S⁻¹ := by
    simp [Matrix.mul_nonsing_inv S hS]
  have hsum : S * diagonal (fun _ ↦ (1 : 𝕜)) * S⁻¹ +
      S * diagonal (fun i ↦ ((d i ^ p : ℝ) : 𝕜)) * S⁻¹ =
      S * diagonal (fun i ↦ ((1 + d i ^ p : ℝ) : 𝕜)) * S⁻¹ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_add]
    congr 1
    rw [← Matrix.add_mul]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h1, hsum]
  have hS_ne : S.det ≠ 0 := hS.ne_zero
  have hdet : (S * diagonal (fun i ↦ ((1 + d i ^ p : ℝ) : 𝕜)) * S⁻¹).det =
      ∏ i : n, ((1 + d i ^ p : ℝ) : 𝕜) := by
    rw [det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv, mul_comm (S.det * _),
      ← mul_assoc, inv_mul_cancel₀ hS_ne, one_mul, det_diagonal]
  rw [hdet, hX'.eigenvalues₀_eq_of_conj_diagonal hS rfl, TauCeti.decSort_eq_comp_sortDesc]
  let v : Fin (Fintype.card n) → ℝ := d ∘ (Fintype.equivFin n).symm
  have hprod1 : (∏ i : n, ((1 + d i ^ p : ℝ) : 𝕜)) =
      ∏ j : Fin (Fintype.card n), ((1 + v j ^ p : ℝ) : 𝕜) :=
    Fintype.prod_equiv (Fintype.equivFin n)
      (fun i ↦ ((1 + d i ^ p : ℝ) : 𝕜))
      (fun j ↦ ((1 + v j ^ p : ℝ) : 𝕜))
      (fun i ↦ by simp [v])
  rw [hprod1]
  exact (Fintype.prod_equiv (Tuple.sortDesc v) _ _ fun _ ↦ rfl).symm

private lemma diagonal_sigma_eq_blockDiagonal' {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ k, DecidableEq (α k)] (f : ∀ k : ι, α k → 𝕜) :
    diagonal (fun q : Σ k : ι, α k ↦ f q.1 q.2) =
      Matrix.blockDiagonal' (fun k ↦ diagonal (f k)) := by
  ext ⟨k, i⟩ ⟨l, j⟩
  rw [diagonal_apply, blockDiagonal'_apply]
  by_cases hkl : k = l
  · subst hkl; simp [diagonal_apply]
  · have hne : (⟨k, i⟩ : Σ m, α m) ≠ ⟨l, j⟩ := fun h ↦ hkl (congrArg Sigma.fst h)
    simp [hkl, hne]

private lemma det_blockDiagonal'_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    (X : ∀ k : ι, Matrix (α k) (α k) 𝕜) :
    (Matrix.blockDiagonal' X).det = ∏ k : ι, (X k).det := by
  classical
  have hbd : Matrix.diagSigmaBlock (Matrix.blockDiagonal' X) = Matrix.blockDiagonal' X := by
    rw [Matrix.diagSigmaBlock_def]
    congr 1; funext k; ext i j; simp
  rw [← hbd, Matrix.det_diagSigmaBlock]
  refine Finset.prod_congr rfl fun k _ ↦ congrArg Matrix.det ?_
  ext i j; simp

private lemma blockDiagonal'_mul_inv_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {S : ∀ k : ι, Matrix (α k) (α k) 𝕜} (hS : ∀ k, IsUnit (S k).det) :
    (Matrix.blockDiagonal' S)⁻¹ = Matrix.blockDiagonal' (fun k ↦ (S k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.blockDiagonal'_mul]
  have h1 : (fun k ↦ S k * (S k)⁻¹) = (1 : ∀ k, Matrix (α k) (α k) 𝕜) :=
    funext fun k ↦ Matrix.mul_nonsing_inv (S k) (hS k)
  rw [h1]
  exact Matrix.blockDiagonal'_one

theorem IsPosSpecDiag.blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {X : ∀ k : ι, Matrix (α k) (α k) 𝕜} (hX : ∀ k : ι, (X k).IsPosSpecDiag) :
    (Matrix.blockDiagonal' X).IsPosSpecDiag := by
  choose S d hS hd hEq using hX
  let SBlk : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜 := Matrix.blockDiagonal' S
  let dBlk : (Σ k : ι, α k) → ℝ := fun q ↦ d q.1 q.2
  have hSBlk : IsUnit SBlk.det := by
    rw [det_blockDiagonal'_eq]
    exact IsUnit.prod_iff.mpr fun k _ ↦ hS k
  refine ⟨SBlk, dBlk, hSBlk, fun q ↦ hd q.1 q.2, ?_⟩
  rw [blockDiagonal'_mul_inv_eq_one hS,
    diagonal_sigma_eq_blockDiagonal' (fun k i ↦ (d k i : 𝕜)),
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1; funext k; exact hEq k

theorem IsPosSpecDiag.blockDiagonal'_hyperbolicPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {X : ∀ k : ι, Matrix (α k) (α k) 𝕜} (hX : ∀ k : ι, (X k).IsPosSpecDiag) (p : ℝ) :
    hyperbolicPow (Matrix.blockDiagonal' X) p =
      Matrix.blockDiagonal' (fun k ↦ hyperbolicPow (X k) p) := by
  choose S d hS hd hEq using hX
  let SBlk : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜 := Matrix.blockDiagonal' S
  let dBlk : (Σ k : ι, α k) → ℝ := fun q ↦ d q.1 q.2
  have hSBlk : IsUnit SBlk.det := by
    rw [det_blockDiagonal'_eq]
    exact IsUnit.prod_iff.mpr fun k _ ↦ hS k
  have hdBlk : ∀ q, 0 < dBlk q := fun q ↦ hd q.1 q.2
  have hSBlk_inv : SBlk⁻¹ = Matrix.blockDiagonal' (fun k ↦ (S k)⁻¹) :=
    blockDiagonal'_mul_inv_eq_one hS
  have hBlkEq : Matrix.blockDiagonal' X =
      SBlk * diagonal (fun q ↦ (dBlk q : 𝕜)) * SBlk⁻¹ := by
    rw [hSBlk_inv, diagonal_sigma_eq_blockDiagonal' (fun k i ↦ (d k i : 𝕜)),
      ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1; funext k; exact hEq k
  have hHyp : (Matrix.blockDiagonal' X).IsPosSpecDiag := ⟨SBlk, dBlk, hSBlk, hdBlk, hBlkEq⟩
  rw [hHyp.hyperbolicPow_eq_conj_diagonal hSBlk hdBlk hBlkEq p, hSBlk_inv,
    diagonal_sigma_eq_blockDiagonal' (fun k i ↦ ((d k i ^ p : ℝ) : 𝕜)),
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1
  funext k
  have hXk : (X k).IsPosSpecDiag := ⟨S k, d k, hS k, hd k, hEq k⟩
  exact (hXk.hyperbolicPow_eq_conj_diagonal (hS k) (hd k) (hEq k) p).symm

end HyperbolicPow

/-! ### 5. Positive-Definite Products and Block-Inverse Weak Log-Majorization -/

section PosDefProductsAndMajorization

/-- For any positive definite matrix `A`, `A ^ (1 / 2 : ℝ)` is positive definite. -/
theorem PosDef.rpow_half_posDef {A : Matrix n n 𝕜} (hA : A.PosDef) :
    (A ^ (1 / 2 : ℝ)).PosDef :=
  isStrictlyPositive_iff_posDef.mp (hA.isStrictlyPositive.rpow A (1 / 2))

/-- If `A` and `B` are positive definite matrices over `𝕜`, then `A * B` is hyperbolic. -/
theorem PosDef.isPosSpecDiag_mul {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (A * B).IsPosSpecDiag := by
  let R := CFC.sqrt B
  have hR_pos : R.PosDef := by
    rw [show R = B ^ (1 / 2 : ℝ) from CFC.sqrt_eq_rpow]
    exact hB.rpow_half_posDef
  have hR_unit : IsUnit R := hR_pos.isUnit
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR_unit
  have hR_herm : Rᴴ = R := hR_pos.isHermitian.eq
  have hR_sq : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hRB : B * R⁻¹ = R := by
    rw [← hR_sq, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_det, Matrix.mul_one]
  let M := R * A * R
  have hM_pos : M.PosDef := by
    have hconj := (hR_unit.posDef_star_right_conjugate_iff (x := A)).mpr hA
    simpa only [M, Matrix.star_eq_conjTranspose, hR_herm] using hconj
  have hsim : R * (A * B) * R⁻¹ = M := by
    calc R * (A * B) * R⁻¹ = R * A * (B * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hRB]
  have hAB_eq : A * B = R⁻¹ * M * R := by
    calc A * B = (R⁻¹ * R) * (A * B) * (R⁻¹ * R) := by
          rw [Matrix.nonsing_inv_mul R hR_det, Matrix.one_mul, Matrix.mul_one]
      _ = R⁻¹ * (R * (A * B) * R⁻¹) * R := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * M * R := by rw [hsim]
  have hRinv_det : IsUnit (R⁻¹).det := by rw [det_nonsing_inv]; exact hR_det.ringInverse
  have hMinv : (R⁻¹)⁻¹ = R := Matrix.nonsing_inv_nonsing_inv R hR_det
  simpa only [hMinv, ← hAB_eq] using hM_pos.isPosSpecDiag.conj R⁻¹ hRinv_det

/-- If `C` and `D` are positive definite matrices over `𝕜`, then `C⁻¹ * D` is hyperbolic. -/
theorem PosDef.isPosSpecDiag_inv_mul {C D : Matrix n n 𝕜} (hC : C.PosDef) (hD : D.PosDef) :
    (C⁻¹ * D).IsPosSpecDiag :=
  hC.inv.isPosSpecDiag_mul hD

private lemma posDef_eigenvalues₀_pos {M : Matrix n n 𝕜} (hM : M.PosDef)
    (i : Fin (Fintype.card n)) : 0 < hM.isHermitian.eigenvalues₀ i := by
  simpa only [hM.isHermitian.eigenvalues_apply_equivOfCardEq] using
    hM.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i)

private lemma sigmaBlock_posSemidef {ι : Type*} {α : ι → Type*}
    {D : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜} (hD : D.PosSemidef) (k : ι) :
    (Matrix.sigmaBlock D k k).PosSemidef :=
  hD.submatrix (Sigma.mk k)

private lemma sigmaBlock_blockDiagonal'_mul_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, Fintype (α k)]
    (A : ∀ k : ι, Matrix (α k) (α k) 𝕜) (C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜) (k : ι) :
    Matrix.sigmaBlock (Matrix.blockDiagonal' A * C * Matrix.blockDiagonal' A) k k =
      A k * Matrix.sigmaBlock C k k * A k := by
  classical
  ext i j
  simp only [sigmaBlock_apply, Matrix.mul_apply, blockDiagonal'_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k
    (fun l _ hlk ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hlk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  · rw [Finset.sum_eq_single k
      (fun r _ hrk ↦ Finset.sum_eq_zero fun c _ ↦ by
        by_cases hkr : k = r
        · exact absurd hkr.symm hrk
        · simp [hkr])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    exact Finset.sum_congr rfl fun c _ ↦ by simp
  · simp

private lemma isPosSpecDiag_eigenvalues₀_eq_of_conj_posDef {X M : Matrix n n 𝕜}
    (hX : X.IsPosSpecDiag) (hM : M.PosDef) {R : Matrix n n 𝕜}
    (hR : IsUnit R.det) (hconj : R * X * R⁻¹ = M) :
    hX.eigenvalues₀ = hM.isHermitian.eigenvalues₀ := by
  have h1 := (hX.conj R hR).isRealSpecDiag.eigenvalues₀_eq_of_conj_diagonal
    (d := hM.isHermitian.eigenvalues)
    (isUnit_det_unitary_coe hM.isHermitian.eigenvectorUnitary)
    (hconj.trans (spectral_theorem_inv hM.isHermitian))
  have h2 := hM.isHermitian.isRealSpecDiag.eigenvalues₀_eq_of_conj_diagonal
    (d := hM.isHermitian.eigenvalues)
    (isUnit_det_unitary_coe hM.isHermitian.eigenvectorUnitary)
    (spectral_theorem_inv hM.isHermitian)
  rw [hM.isHermitian.isRealSpecDiag_eigenvalues₀_eq] at h2
  exact (hX.eigenvalues₀_conj R hR).symm.trans (h1.trans h2.symm)

/-- **Block-inverse product weak log-majorization**: for `C > 0` and block-diagonal `D = ⨁ k, D k`
with `D k > 0`, the sorted positive eigenvalues of `⨁ k, C_k⁻¹ * D_k` are weakly log-majorized
by those of `C⁻¹ * D`. -/
theorem PosDef.eigenvalues₀_diagSigmaBlock_inv_mul_weaklyLogSubmajorizedBy
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)]
    {C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜} (hC : C.PosDef)
    {D : ∀ k : ι, Matrix (α k) (α k) 𝕜} (hD : ∀ k : ι, (D k).PosDef) :
    Convex.WeaklyLogSubmajorizedBy
      (IsPosSpecDiag.blockDiagonal' (𝕜 := 𝕜)
        (fun k ↦ (hC.sigmaBlock k).isPosSpecDiag_inv_mul (hD k))).eigenvalues₀
      (hC.isPosSpecDiag_inv_mul ((posDef_blockDiagonal'_iff_posDef D).mpr hD)).eigenvalues₀ := by
  let Rk : ∀ k : ι, Matrix (α k) (α k) 𝕜 := fun k ↦ CFC.sqrt (D k)
  have hRk_pos : ∀ k, (Rk k).PosDef := fun k ↦ by
    rw [show Rk k = D k ^ (1 / 2 : ℝ) from CFC.sqrt_eq_rpow]
    exact (hD k).rpow_half_posDef
  have hRk_unit : ∀ k, IsUnit (Rk k) := fun k ↦ (hRk_pos k).isUnit
  have hRk_det : ∀ k, IsUnit (Rk k).det := fun k ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hRk_unit k)
  have hRk_sq : ∀ k, Rk k * Rk k = D k := fun k ↦
    CFC.sqrt_mul_sqrt_self (D k) (hD k).posSemidef.nonneg
  let Qk : ∀ k : ι, Matrix (α k) (α k) 𝕜 := fun k ↦ (Rk k)⁻¹
  have hQk_pos : ∀ k, (Qk k).PosDef := fun k ↦ (hRk_pos k).inv
  have hQk_unit : ∀ k, IsUnit (Qk k) := fun k ↦ (hQk_pos k).isUnit
  have hQk_det : ∀ k, IsUnit (Qk k).det := fun k ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hQk_unit k)
  have hQk_herm : ∀ k, (Qk k)ᴴ = Qk k := fun k ↦ (hQk_pos k).isHermitian.eq
  let Q : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜 := Matrix.blockDiagonal' Qk
  let R : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜 := Matrix.blockDiagonal' Rk
  have hQ_pos : Q.PosDef := (posDef_blockDiagonal'_iff_posDef Qk).mpr hQk_pos
  have hQ_unit : IsUnit Q := hQ_pos.isUnit
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ_unit
  have hQ_herm : Qᴴ = Q := hQ_pos.isHermitian.eq
  have hR_pos : R.PosDef := (posDef_blockDiagonal'_iff_posDef Rk).mpr hRk_pos
  have hR_unit : IsUnit R := hR_pos.isUnit
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR_unit
  have hQ_inv : Q⁻¹ = R := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun k ↦ Qk k * Rk k) = (1 : ∀ k, Matrix (α k) (α k) 𝕜) :=
      funext fun k ↦ Matrix.nonsing_inv_mul (Rk k) (hRk_det k)
    rw [h1]
    exact Matrix.blockDiagonal'_one
  have hR_inv : R⁻¹ = Q := by rw [← hQ_inv, Matrix.nonsing_inv_nonsing_inv Q hQ_det]
  let Dfull : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜 := Matrix.blockDiagonal' D
  have hDfull_pos : Dfull.PosDef := (posDef_blockDiagonal'_iff_posDef D).mpr hD
  have hDQ : Dfull * Q = R := by
    rw [← Matrix.blockDiagonal'_mul]
    congr 1; funext k
    rw [← hRk_sq k, Matrix.mul_assoc, Matrix.mul_nonsing_inv (Rk k) (hRk_det k), Matrix.mul_one]
  let M : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜 := Q * C * Q
  have hM_pos : M.PosDef := by
    have hconj := (hQ_unit.posDef_star_right_conjugate_iff (x := C)).mpr hC
    simpa only [M, Matrix.star_eq_conjTranspose, hQ_herm] using hconj
  have hC_unit : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  have hM_inv : M⁻¹ = R * C⁻¹ * R := by
    refine Matrix.inv_eq_right_inv ?_
    calc (Q * C * Q) * (R * C⁻¹ * R)
        = Q * C * (Q * R) * C⁻¹ * R := by simp only [Matrix.mul_assoc]
      _ = Q * (C * C⁻¹) * R := by
          rw [← hQ_inv, Matrix.mul_nonsing_inv Q hQ_det, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Q * R := by rw [Matrix.mul_nonsing_inv C hC_unit, Matrix.mul_one]
      _ = 1 := by rw [← hQ_inv, Matrix.mul_nonsing_inv Q hQ_det]
  have hrhs_conj : R * (C⁻¹ * Dfull) * R⁻¹ = M⁻¹ := by
    calc R * (C⁻¹ * Dfull) * R⁻¹ = R * C⁻¹ * (Dfull * Q) := by
          rw [hR_inv]; simp only [Matrix.mul_assoc]
      _ = M⁻¹ := by rw [hDQ, hM_inv]
  have hrhs_hyp : (C⁻¹ * Dfull).IsPosSpecDiag := hC.isPosSpecDiag_inv_mul hDfull_pos
  have hrhs_eig : hrhs_hyp.eigenvalues₀ = hM_pos.inv.isHermitian.eigenvalues₀ :=
    isPosSpecDiag_eigenvalues₀_eq_of_conj_posDef hrhs_hyp hM_pos.inv hR_det hrhs_conj
  let L : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜 :=
    Matrix.blockDiagonal' (fun k ↦ (Matrix.sigmaBlock C k k)⁻¹ * D k)
  have hlhs_hyp : L.IsPosSpecDiag :=
    IsPosSpecDiag.blockDiagonal' (fun k ↦ (hC.sigmaBlock k).isPosSpecDiag_inv_mul (hD k))
  have hBD_pos : (Matrix.diagSigmaBlock M).PosDef := hM_pos.diagSigmaBlock
  have hBD_inv_eq : (Matrix.diagSigmaBlock M)⁻¹ = R * L * R⁻¹ := by
    rw [hM_pos.diagSigmaBlock_inv, hR_inv, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1; funext k
    have hMk : Matrix.sigmaBlock M k k = Qk k * Matrix.sigmaBlock C k k * Qk k :=
      sigmaBlock_blockDiagonal'_mul_blockDiagonal' Qk C k
    have hCk_unit : IsUnit (Matrix.sigmaBlock C k k).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hC.sigmaBlock k).isUnit
    have hMk_inv : (Matrix.sigmaBlock M k k)⁻¹ =
        Rk k * (Matrix.sigmaBlock C k k)⁻¹ * Rk k := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hMk]
      calc (Qk k * Matrix.sigmaBlock C k k * Qk k) * (Rk k * (Matrix.sigmaBlock C k k)⁻¹ * Rk k)
          = Qk k * Matrix.sigmaBlock C k k * (Qk k * Rk k) *
              (Matrix.sigmaBlock C k k)⁻¹ * Rk k := by simp only [Matrix.mul_assoc]
        _ = Qk k * (Matrix.sigmaBlock C k k * (Matrix.sigmaBlock C k k)⁻¹) * Rk k := by
            rw [Matrix.nonsing_inv_mul (Rk k) (hRk_det k), Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Qk k * Rk k := by
            rw [Matrix.mul_nonsing_inv (Matrix.sigmaBlock C k k) hCk_unit, Matrix.mul_one]
        _ = 1 := Matrix.nonsing_inv_mul (Rk k) (hRk_det k)
    have hDkQk : D k * Qk k = Rk k := by
      rw [← hRk_sq k, Matrix.mul_assoc, Matrix.mul_nonsing_inv (Rk k) (hRk_det k), Matrix.mul_one]
    calc (Matrix.sigmaBlock M k k)⁻¹
        = Rk k * (Matrix.sigmaBlock C k k)⁻¹ * Rk k := hMk_inv
      _ = Rk k * ((Matrix.sigmaBlock C k k)⁻¹ * D k) * Qk k := by
          rw [← hDkQk]; simp only [Matrix.mul_assoc]
  have hlhs_eig : hlhs_hyp.eigenvalues₀ = hBD_pos.inv.isHermitian.eigenvalues₀ :=
    isPosSpecDiag_eigenvalues₀_eq_of_conj_posDef hlhs_hyp hBD_pos.inv hR_det hBD_inv_eq.symm
  rw [hlhs_eig, hrhs_eig]
  have hbd_inv_fn : hBD_pos.inv.isHermitian.eigenvalues₀ =
      fun i : Fin (Fintype.card (Σ k : ι, α k)) ↦
        (hBD_pos.isHermitian.eigenvalues₀ (Fin.revPerm i))⁻¹ := by
    ext i
    rw [hBD_pos.eigenvalues₀_inv i, IsHermitian.eigenvaluesInc_def]
    rfl
  have hm_inv_fn : hM_pos.inv.isHermitian.eigenvalues₀ =
      fun i : Fin (Fintype.card (Σ k : ι, α k)) ↦
        (hM_pos.isHermitian.eigenvalues₀ (Fin.revPerm i))⁻¹ := by
    ext i
    rw [hM_pos.eigenvalues₀_inv i, IsHermitian.eigenvaluesInc_def]
    rfl
  rw [hbd_inv_fn, hm_inv_fn]
  have hmaj : TauCeti.MajorizedBy
      (hBD_pos.isHermitian.eigenvalues₀ ∘ Fin.revPerm)
      (hM_pos.isHermitian.eigenvalues₀ ∘ Fin.revPerm) :=
    (hM_pos.isHermitian.eigenvalues₀_diagSigmaBlock_majorizedBy.comp_perm_left
      Fin.revPerm).comp_perm_right Fin.revPerm
  exact Convex.WeaklyLogSubmajorizedBy.inv_of_majorizedBy hmaj
    (fun i ↦ posDef_eigenvalues₀_pos hBD_pos _) (fun i ↦ posDef_eigenvalues₀_pos hM_pos _)

/-- **Generalized Matic determinantal inequality**: for `C > 0` and block-diagonal `D = ⨁ k, D k`
with `D k > 0`, for every real `p ≥ 0`,
`∏ k, det (1 + (C_k⁻¹ * D_k)^p) ≤ det (1 + (C⁻¹ * D)^p)`. -/
theorem PosDef.prod_det_one_add_hyperbolicPow_inv_mul_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)]
    {C : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜} (hC : C.PosDef)
    {D : ∀ k : ι, Matrix (α k) (α k) 𝕜} (hD : ∀ k : ι, (D k).PosDef)
    {p : ℝ} (hp : 0 ≤ p) :
    ∏ k : ι, (1 + hyperbolicPow ((Matrix.sigmaBlock C k k)⁻¹ * D k) p).det ≤
      (1 + hyperbolicPow (C⁻¹ * Matrix.blockDiagonal' D) p).det := by
  have hlog := hC.eigenvalues₀_diagSigmaBlock_inv_mul_weaklyLogSubmajorizedBy hD
  have hprod_real := hlog.prod_one_add_rpow_le hp
  let Xk : ∀ k : ι, Matrix (α k) (α k) 𝕜 := fun k ↦ (Matrix.sigmaBlock C k k)⁻¹ * D k
  have hXk : ∀ k : ι, (Xk k).IsPosSpecDiag :=
    fun k ↦ (hC.sigmaBlock k).isPosSpecDiag_inv_mul (hD k)
  have hXblk : (Matrix.blockDiagonal' Xk).IsPosSpecDiag := IsPosSpecDiag.blockDiagonal' hXk
  have hXfull : (C⁻¹ * Matrix.blockDiagonal' D).IsPosSpecDiag :=
    hC.isPosSpecDiag_inv_mul ((posDef_blockDiagonal'_iff_posDef D).mpr hD)
  have hdet_blk :
      (1 + hyperbolicPow (Matrix.blockDiagonal' Xk) p).det =
        ∏ k : ι, (1 + hyperbolicPow (Xk k) p).det := by
    rw [IsPosSpecDiag.blockDiagonal'_hyperbolicPow hXk p]
    have h1 : (1 : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜) =
        Matrix.blockDiagonal' (1 : ∀ k, Matrix (α k) (α k) 𝕜) :=
      (Matrix.blockDiagonal'_one).symm
    rw [h1, ← Matrix.blockDiagonal'_add, det_blockDiagonal'_eq]
    rfl
  have hdet_lhs :
      (∏ k : ι, (1 + hyperbolicPow (Xk k) p).det) =
        ((∏ i : Fin (Fintype.card (Σ k : ι, α k)),
          (1 + hXblk.eigenvalues₀ i ^ p : ℝ) : ℝ) : 𝕜) := by
    rw [← hdet_blk, hXblk.det_one_add_hyperbolicPow p, RCLike.ofReal_prod]
  have hdet_rhs :
      (1 + hyperbolicPow (C⁻¹ * Matrix.blockDiagonal' D) p).det =
        ((∏ i : Fin (Fintype.card (Σ k : ι, α k)),
          (1 + hXfull.eigenvalues₀ i ^ p : ℝ) : ℝ) : 𝕜) := by
    rw [hXfull.det_one_add_hyperbolicPow p, RCLike.ofReal_prod]
  rw [hdet_lhs, hdet_rhs, RCLike.le_iff_re_im]
  simp only [RCLike.ofReal_re, RCLike.ofReal_im, and_true]
  exact hprod_real

/-- For `C > 0` and `D ≥ 0`, `C⁻¹ * D` is real-spectrum diagonalizable with sorted eigenvalues
matching those of `(CFC.sqrt C)⁻¹ * D * (CFC.sqrt C)⁻¹`. -/
theorem PosDef.isRealSpecDiag_inv_mul_of_posSemidef {C D : Matrix n n 𝕜}
    (hC : C.PosDef) (hD : D.PosSemidef) :
    (C⁻¹ * D).IsRealSpecDiag ∧
      ∀ (h : (C⁻¹ * D).IsRealSpecDiag),
        h.eigenvalues₀ =
          ((hD.conjTranspose_mul_mul_same (CFC.sqrt C)⁻¹).isHermitian).eigenvalues₀ ∧
          ∀ i, 0 ≤ h.eigenvalues₀ i := by
  let R := CFC.sqrt C
  have hR_pos : R.PosDef := by
    rw [show R = C ^ (1 / 2 : ℝ) from CFC.sqrt_eq_rpow]
    exact hC.rpow_half_posDef
  have hR_unit : IsUnit R := hR_pos.isUnit
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR_unit
  have hRinv_herm : (R⁻¹)ᴴ = R⁻¹ := hR_pos.inv.isHermitian.eq
  have hR_sq : R * R = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hC_inv : C⁻¹ = R⁻¹ * R⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc C * (R⁻¹ * R⁻¹) = (R * R) * (R⁻¹ * R⁻¹) := by rw [hR_sq]
      _ = R * (R * R⁻¹) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv R hR_det, Matrix.mul_one, Matrix.mul_nonsing_inv R hR_det]
  let M := (R⁻¹)ᴴ * D * R⁻¹
  have hM_psd : M.PosSemidef := hD.conjTranspose_mul_mul_same R⁻¹
  have hsim : C⁻¹ * D = R⁻¹ * M * R := by
    calc C⁻¹ * D = R⁻¹ * (R⁻¹ * D * (R⁻¹ * R)) := by
          rw [hC_inv, Matrix.nonsing_inv_mul R hR_det, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = R⁻¹ * ((R⁻¹)ᴴ * D * R⁻¹) * R := by
          rw [hRinv_herm]; simp only [Matrix.mul_assoc]
  have hRinv_det : IsUnit (R⁻¹).det := by rw [det_nonsing_inv]; exact hR_det.ringInverse
  have hRinv_inv : (R⁻¹)⁻¹ = R := Matrix.nonsing_inv_nonsing_inv R hR_det
  have hdiag : (C⁻¹ * D).IsRealSpecDiag := by
    simpa only [hsim, hRinv_inv] using hM_psd.isHermitian.isRealSpecDiag.conj R⁻¹ hRinv_det
  refine ⟨hdiag, fun h ↦ ?_⟩
  have heig : h.eigenvalues₀ = hM_psd.isHermitian.eigenvalues₀ := by
    have hconj := hM_psd.isHermitian.isRealSpecDiag.eigenvalues₀_conj R⁻¹ hRinv_det
    rw [hM_psd.isHermitian.isRealSpecDiag_eigenvalues₀_eq] at hconj
    have hsame : (hM_psd.isHermitian.isRealSpecDiag.conj R⁻¹ hRinv_det).eigenvalues₀ =
        h.eigenvalues₀ := by
      let S₀ := Classical.choose h
      let d₀ := Classical.choose (Classical.choose_spec h)
      obtain ⟨hS₀, hEq₀⟩ := Classical.choose_spec (Classical.choose_spec h)
      exact (hM_psd.isHermitian.isRealSpecDiag.conj R⁻¹ hRinv_det).eigenvalues₀_eq_of_conj_diagonal
        (d := d₀) hS₀ (by simpa only [← hsim, hRinv_inv] using hEq₀)
    exact hsame.symm.trans hconj
  refine ⟨heig, fun i ↦ ?_⟩
  rw [heig]
  exact hM_psd.eigenvalues₀_nonneg i

/-- **Wang–Xi–Zhang block dominance**: for `C > 0` and `D ≥ 0` partitioned along `Σ k : ι, α k`,
the `j`-th largest eigenvalue of `C_k⁻¹ * D_k` is at most the `j`-th largest eigenvalue of
`C⁻¹ * D`. -/
theorem PosDef.eigenvalues₀_sigmaBlock_inv_mul_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)]
    {C D : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜} (hC : C.PosDef) (hD : D.PosSemidef)
    (k : ι)
    (hk : ((Matrix.sigmaBlock C k k)⁻¹ * Matrix.sigmaBlock D k k).IsRealSpecDiag)
    (hfull : (C⁻¹ * D).IsRealSpecDiag)
    (hcard : Fintype.card (α k) ≤ Fintype.card (Σ l : ι, α l))
    (j : Fin (Fintype.card (α k))) :
    hk.eigenvalues₀ j ≤ hfull.eigenvalues₀ (Fin.castLE hcard j) := by
  let Ck := Matrix.sigmaBlock C k k
  let Dk := Matrix.sigmaBlock D k k
  have hCk : Ck.PosDef := hC.sigmaBlock k
  have hDk : Dk.PosSemidef := sigmaBlock_posSemidef hD k
  obtain ⟨_, hhk⟩ := hCk.isRealSpecDiag_inv_mul_of_posSemidef hDk
  obtain ⟨_, hhfull⟩ := hC.isRealSpecDiag_inv_mul_of_posSemidef hD
  rw [(hhk hk).1, (hhfull hfull).1]
  let R := CFC.sqrt C
  let Rk := CFC.sqrt Ck
  have hR_pos : R.PosDef := by
    rw [show R = C ^ (1 / 2 : ℝ) from CFC.sqrt_eq_rpow]
    exact hC.rpow_half_posDef
  have hRk_pos : Rk.PosDef := by
    rw [show Rk = Ck ^ (1 / 2 : ℝ) from CFC.sqrt_eq_rpow]
    exact hCk.rpow_half_posDef
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR_pos.isUnit
  have hRk_det : IsUnit Rk.det := (Matrix.isUnit_iff_isUnit_det _).mp hRk_pos.isUnit
  have hR_herm : Rᴴ = R := hR_pos.isHermitian.eq
  have hRinv_herm : (R⁻¹)ᴴ = R⁻¹ := hR_pos.inv.isHermitian.eq
  have hRkinv_herm : (Rk⁻¹)ᴴ = Rk⁻¹ := hRk_pos.inv.isHermitian.eq
  have hR_sq : R * R = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hRk_sq : Rk * Rk = Ck := CFC.sqrt_mul_sqrt_self Ck hCk.posSemidef.nonneg
  let Ek : Matrix (Σ l : ι, α l) (α k) 𝕜 :=
    Matrix.of fun p b ↦ if h : p.1 = k then (if h ▸ p.2 = b then 1 else 0) else 0
  have hEk_mul : ∀ A : Matrix (Σ l : ι, α l) (Σ l : ι, α l) 𝕜,
      Ekᴴ * A * Ek = Matrix.sigmaBlock A k k := fun A ↦ by
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, Ek, Matrix.of_apply, sigmaBlock_apply,
      Fintype.sum_sigma]
    rw [Finset.sum_eq_single k
      (fun l _ hlk ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hlk])
      (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem)]
    rw [Finset.sum_eq_single b
      (fun q _ hqb ↦ by simp [hqb])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    rw [Finset.sum_eq_single k
      (fun l _ hlk ↦ Finset.sum_eq_zero fun q _ ↦ by
        by_cases h : l = k
        · exact absurd h hlk
        · simp [h])
      (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem)]
    rw [Finset.sum_eq_single a
      (fun q _ hqa ↦ by simp [hqa])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp
  let V : Matrix (Σ l : ι, α l) (α k) 𝕜 := R * Ek * Rk⁻¹
  have hVhV : Vᴴ * V = 1 := by
    calc Vᴴ * V
        = (Rk⁻¹)ᴴ * Ekᴴ * (Rᴴ * R) * Ek * Rk⁻¹ := by
            simp only [V, conjTranspose_mul, Matrix.mul_assoc]
      _ = Rk⁻¹ * (Ekᴴ * C * Ek) * Rk⁻¹ := by
          rw [hRkinv_herm, hR_herm, hR_sq]; simp only [Matrix.mul_assoc]
      _ = Rk⁻¹ * (Rk * Rk) * Rk⁻¹ := by rw [hEk_mul C, hRk_sq]
      _ = (Rk⁻¹ * Rk) * (Rk * Rk⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul Rk hRk_det, Matrix.mul_nonsing_inv Rk hRk_det, Matrix.mul_one]
  let M := (R⁻¹)ᴴ * D * R⁻¹
  let Mk := (Rk⁻¹)ᴴ * Dk * Rk⁻¹
  have hM_herm : M.IsHermitian := (hD.conjTranspose_mul_mul_same R⁻¹).isHermitian
  have hMk_herm : Mk.IsHermitian := (hDk.conjTranspose_mul_mul_same Rk⁻¹).isHermitian
  have hVhMV : Vᴴ * M * V = Mk := by
    calc Vᴴ * M * V
        = (Rk⁻¹)ᴴ * Ekᴴ * (Rᴴ * (R⁻¹)ᴴ) * D * (R⁻¹ * R) * Ek * Rk⁻¹ := by
            simp only [V, M, conjTranspose_mul, Matrix.mul_assoc]
      _ = Rk⁻¹ * Ekᴴ * (R * R⁻¹) * D * (R⁻¹ * R) * Ek * Rk⁻¹ := by
          rw [hRkinv_herm, hR_herm, hRinv_herm]
      _ = Rk⁻¹ * (Ekᴴ * D * Ek) * Rk⁻¹ := by
          rw [Matrix.mul_nonsing_inv R hR_det, Matrix.nonsing_inv_mul R hR_det,
            Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Mk := by rw [hEk_mul D]; dsimp only [Mk, Dk]; rw [hRkinv_herm]
  have hVhV' : Vᴴ * V = (1 : Matrix (α k) (α k) 𝕜)ᴴ * 1 := by simp [hVhV]
  have hone : ∀ x : EuclideanSpace 𝕜 (α k),
      (1 : Matrix (α k) (α k) 𝕜).toEuclideanLin x = x := fun x ↦ by
    ext i; simp
  let ιMap : EuclideanSpace 𝕜 (α k) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Σ l : ι, α l) :=
    ⟨V.toEuclideanLin, fun x ↦ by
      have hn := Matrix.norm_toEuclideanLin_eq_of_conjTranspose_mul_self_eq hVhV' x
      rwa [hone x] at hn⟩
  have hquad : ∀ x : EuclideanSpace 𝕜 (α k),
      ⟪Mk.toEuclideanLin x, x⟫_𝕜 = ⟪M.toEuclideanLin (ιMap x), ιMap x⟫_𝕜 := fun x ↦ by
    calc ⟪Mk.toEuclideanLin x, x⟫_𝕜
        = ⟪(Vᴴ * M * V).toEuclideanLin x, x⟫_𝕜 := by rw [hVhMV]
      _ = ⟪(Vᴴ * (M * V)).toEuclideanLin x, x⟫_𝕜 := by rw [Matrix.mul_assoc]
      _ = ⟪Vᴴ.toEuclideanLin ((M * V).toEuclideanLin x), x⟫_𝕜 := by
            rw [Matrix.mul_toEuclideanLin_apply]
      _ = ⟪(M * V).toEuclideanLin x, V.toEuclideanLin x⟫_𝕜 :=
            (Matrix.inner_toEuclideanLin_eq_inner_conjTranspose V
              ((M * V).toEuclideanLin x) x).symm
      _ = ⟪M.toEuclideanLin (ιMap x), ιMap x⟫_𝕜 := by
            rw [Matrix.mul_toEuclideanLin_apply]; rfl
  have hinter :=
    (isSymmetric_toEuclideanLin_iff.mpr hM_herm).eigenvalues_le_eigenvalues_of_isometry
      (isSymmetric_toEuclideanLin_iff.mpr hMk_herm)
      finrank_euclideanSpace finrank_euclideanSpace ιMap hquad hcard j
  rw [Matrix.IsHermitian.eigenvalues₀, Matrix.IsHermitian.eigenvalues₀]
  exact hinter

/-- Positive-definite specialization of `PosDef.eigenvalues₀_sigmaBlock_inv_mul_le`:
for `C > 0` and `D > 0` partitioned along `Σ k : ι, α k`, the `j`-th largest eigenvalue of the
hyperbolic matrix `C_k⁻¹ * D_k` is at most that of `C⁻¹ * D`. -/
theorem PosDef.eigenvalues₀_sigmaBlock_inv_mul_le_of_posDef
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)]
    {C D : Matrix (Σ k : ι, α k) (Σ k : ι, α k) 𝕜} (hC : C.PosDef) (hD : D.PosDef)
    (k : ι) (hcard : Fintype.card (α k) ≤ Fintype.card (Σ l : ι, α l))
    (j : Fin (Fintype.card (α k))) :
    ((hC.sigmaBlock k).isPosSpecDiag_inv_mul (hD.sigmaBlock k)).eigenvalues₀ j ≤
      (hC.isPosSpecDiag_inv_mul hD).eigenvalues₀ (Fin.castLE hcard j) :=
  hC.eigenvalues₀_sigmaBlock_inv_mul_le hD.posSemidef k _ _ hcard j

end PosDefProductsAndMajorization

end Matrix
