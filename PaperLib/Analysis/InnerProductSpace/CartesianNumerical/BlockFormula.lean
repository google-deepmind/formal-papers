module

public import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockIdentities

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Hirzallah–Kittaneh–Shebrawi Off-Diagonal Block Numerical-Radius Identity

This module supplements `PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockIdentities`
with Cartesian part and modulus-square identities, explicit Cartesian slices of off-diagonal
Hilbert block operators, and the Hirzallah–Kittaneh–Shebrawi numerical-radius identity
`(blockOp 0 T (S†) 0).numericalRadius = (1 / 2) * sSup (Set.range fun θ ↦ ‖T + exp (θ * I) • S‖)`,
together with the unit-block specialization `numericalRadius_blockOp_one_one`.

## Main results

* `PaperLib.ContinuousLinearMap.realPart_eq_half_add_adjoint`,
  `PaperLib.ContinuousLinearMap.imaginaryPart_eq_neg_I_div_two_sub_adjoint`,
  `PaperLib.ContinuousLinearMap.modulus_sq_eq_adjoint_comp_self`: Cartesian part and modulus square
  identities.
* `PaperLib.ContinuousLinearMap.cartesianSlice_blockOp_offDiag`,
  `PaperLib.ContinuousLinearMap.norm_cartesianSlice_blockOp_offDiag`: explicit Cartesian slice and
  slice norm of `blockOp 0 T (S†) 0`.
* `PaperLib.ContinuousLinearMap.bddAbove_range_norm_add_exp_mul_I`,
  `PaperLib.ContinuousLinearMap.two_mul_numericalRadius_blockOp_eq_sSup`,
  `PaperLib.ContinuousLinearMap.numericalRadius_blockOp_eq_half_sSup`,
  `PaperLib.ContinuousLinearMap.numericalRadius_blockOp_one_one`: Hirzallah–Kittaneh–Shebrawi block
  numerical-radius identity and unit-block specialization.

## References

* Fuad Kittaneh, *A numerical radius inequality and an estimate for the numerical radius of the
  Frobenius companion matrix*, Studia Math. 158 (2003), no. 1, 11–17,
  DOI `10.4064/sm158-1-2`.
* Omar Hirzallah, Fuad Kittaneh, and Khalid Shebrawi, *Numerical radius inequalities for certain
  $2 \times 2$ operator matrices*, Integral Equations Operator Theory 71 (2011), no. 1, 129–147.
* Amer Abu-Omar and Fuad Kittaneh, *Numerical radius inequalities for $n \times n$ operator
  matrices*, Linear Algebra Appl. 468 (2015), 18–26, DOI `10.1016/j.laa.2013.09.049`.
* Mojtaba Bakherad and Khalid Shebrawi, *Upper bounds for numerical radius inequalities involving
  off-diagonal operator matrices*, Ann. Funct. Anal. 9 (2018), no. 3, 297–309,
  DOI `10.1215/20088752-2017-0029`.
* Rajendra Bhatia, *Matrix Analysis*, Springer, 1997, DOI `10.1007/978-1-4612-0653-8`.
* Zameddin I. Ismailov, Pembe Ipek Al, Hamid Reza Moradi, Mohammad Sababheh, *A new collection
  of $n-$tuple operator inequalities*, arXiv:2602.14463 (2026) (source licensed under CC BY
  4.0).
-/

public section

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

namespace PaperLib.ContinuousLinearMap

section CartesianAndModulus

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The real part `(ℜ T : E →L[ℂ] E)` equals `(1 / 2 : ℂ) • (T + T†)`. -/
lemma realPart_eq_half_add_adjoint (T : E →L[ℂ] E) :
    (ℜ T : E →L[ℂ] E) = (1 / 2 : ℂ) • (T + T†) := by
  rw [realPart_apply_coe, star_eq_adjoint, ← Complex.coe_smul]
  congr 1
  norm_num

/-- The imaginary part `(ℑ T : E →L[ℂ] E)` equals `(-(Complex.I / 2)) • (T - T†)`. -/
lemma imaginaryPart_eq_neg_I_div_two_sub_adjoint (T : E →L[ℂ] E) :
    (ℑ T : E →L[ℂ] E) = (-(Complex.I / 2)) • (T - T†) := by
  rw [imaginaryPart_apply_coe, star_eq_adjoint, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- The square of the operator modulus `T.modulus` equals `T† ∘L T`. -/
lemma modulus_sq_eq_adjoint_comp_self (T : E →L[ℂ] F) :
    T.modulus ^ 2 = T† ∘L T := by
  rw [sq, _root_.ContinuousLinearMap.mul_def, modulus_comp_modulus]

end CartesianAndModulus

section HirzallahKittanehShebrawi

/-- The range of `θ ↦ ‖T + exp (θ * I) • S‖` is bounded above by `‖T‖ + ‖S‖`. -/
lemma bddAbove_range_norm_add_exp_mul_I {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T S : E →L[ℂ] F) :
    BddAbove (Set.range fun θ : ℝ ↦ ‖T + Complex.exp (θ * Complex.I) • S‖) := by
  refine ⟨‖T‖ + ‖S‖, ?_⟩
  rintro _ ⟨θ, rfl⟩
  calc ‖T + Complex.exp (θ * Complex.I) • S‖
      ≤ ‖T‖ + ‖Complex.exp (θ * Complex.I) • S‖ := norm_add_le _ _
    _ = ‖T‖ + ‖S‖ := by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma star_exp_mul_I (θ : ℝ) :
    star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

private lemma star_exp_neg_mul_I (θ : ℝ) :
    star (Complex.exp (-(θ * Complex.I))) = Complex.exp (θ * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

private lemma norm_exp_neg_mul_I (θ : ℝ) :
    ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
  rw [show -(↑θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma adjoint_smul_complex {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (c : ℂ) (A : X →L[ℂ] Y) :
    (c • A)† = star c • A† :=
  LinearIsometryEquiv.map_smulₛₗ _root_.ContinuousLinearMap.adjoint c A

/-- The Cartesian slice at angle `θ` of the off-diagonal block operator `[[0, T], [S†, 0]]`
equals `[[0, A], [A†, 0]]` where
`A = (1 / 2 : ℂ) • (exp (-θ * I) • T + exp (θ * I) • S)`. -/
theorem cartesianSlice_blockOp_offDiag (T S : E →L[ℂ] F) (θ : ℝ) :
    cartesianSlice (blockOp (0 : F →L[ℂ] F) T (S†) (0 : E →L[ℂ] E)) θ =
      blockOp (0 : F →L[ℂ] F)
        ((1 / 2 : ℂ) • (Complex.exp (-(θ * Complex.I)) • T + Complex.exp (θ * Complex.I) • S))
        (((1 / 2 : ℂ) •
          (Complex.exp (-(θ * Complex.I)) • T + Complex.exp (θ * Complex.I) • S))†)
        (0 : E →L[ℂ] E) := by
  set M : WithLp 2 (F × E) →L[ℂ] WithLp 2 (F × E) :=
    blockOp (0 : F →L[ℂ] F) T (S†) (0 : E →L[ℂ] E)
  set c : ℂ := Complex.exp (-(θ * Complex.I))
  have hcM : c • M = blockOp (0 : F →L[ℂ] F) (c • T) (c • S†) (0 : E →L[ℂ] E) := by
    simp [M, ← blockOp_smul]
  have hcM_adj : (c • M)† =
      blockOp (0 : F →L[ℂ] F) (Complex.exp (θ * Complex.I) • S)
        (Complex.exp (θ * Complex.I) • T†) (0 : E →L[ℂ] E) := by
    rw [adjoint_smul_complex, star_exp_neg_mul_I]
    simp [M, ← blockOp_smul]
  rw [← realPart_exp_neg_mul_I_smul, realPart_eq_half_add_adjoint]
  change (1 / 2 : ℂ) • (c • M + (c • M)†) = _
  rw [hcM_adj, hcM, ← blockOp_add, ← blockOp_smul]
  dsimp only [c]
  simp only [add_zero, smul_zero, map_add, adjoint_smul_complex,
    star_exp_neg_mul_I, star_exp_mul_I]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf, add_comm (Complex.exp (θ * Complex.I) • T†)]

/-- Operator norm of the Cartesian slice at angle `θ` of `[[0, T], [S†, 0]]`:
`‖cartesianSlice (blockOp 0 T (S†) 0) θ‖ = (1 / 2) * ‖T + exp ((2 * θ : ℝ) * I) • S‖`. -/
theorem norm_cartesianSlice_blockOp_offDiag (T S : E →L[ℂ] F) (θ : ℝ) :
    ‖cartesianSlice (blockOp (0 : F →L[ℂ] F) T (S†) (0 : E →L[ℂ] E)) θ‖ =
      (1 / 2) * ‖T + Complex.exp ((2 * θ : ℝ) * Complex.I) • S‖ := by
  rw [cartesianSlice_blockOp_offDiag, opNorm_blockOp_offDiag_adjoint]
  have hexp : Complex.exp (-(θ * Complex.I)) * Complex.exp ((2 * θ : ℝ) * Complex.I) =
      Complex.exp (θ * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hfactor : Complex.exp (-(θ * Complex.I)) • T + Complex.exp (θ * Complex.I) • S =
      Complex.exp (-(θ * Complex.I)) • (T + Complex.exp ((2 * θ : ℝ) * Complex.I) • S) := by
    rw [smul_add, smul_smul, hexp]
  rw [hfactor, norm_smul, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
    norm_exp_neg_mul_I, one_mul]

/-- **Hirzallah–Kittaneh–Shebrawi block numerical-radius identity**:
`2 * (blockOp 0 T (S†) 0).numericalRadius = sSup (Set.range fun θ ↦ ‖T + exp (θ * I) • S‖)`. -/
theorem two_mul_numericalRadius_blockOp_eq_sSup (T S : E →L[ℂ] F) :
    2 * (blockOp (0 : F →L[ℂ] F) T (S†) (0 : E →L[ℂ] E)).numericalRadius =
      sSup (Set.range fun θ : ℝ ↦ ‖T + Complex.exp (θ * Complex.I) • S‖) := by
  set M : WithLp 2 (F × E) →L[ℂ] WithLp 2 (F × E) :=
    blockOp (0 : F →L[ℂ] F) T (S†) (0 : E →L[ℂ] E)
  set B : Set ℝ := Set.range fun θ : ℝ ↦ ‖T + Complex.exp (θ * Complex.I) • S‖
  have hB_nonneg : 0 ≤ sSup B :=
    Real.sSup_nonneg (by rintro _ ⟨θ, rfl⟩; exact norm_nonneg _)
  refine le_antisymm ?_ ?_
  · have hhalf : M.numericalRadius ≤ sSup B / 2 := by
      rw [numericalRadius_eq_sSup_norm_cartesianSlice]
      refine Real.sSup_le ?_ (div_nonneg hB_nonneg zero_le_two)
      rintro _ ⟨φ, rfl⟩
      dsimp only
      rw [norm_cartesianSlice_blockOp_offDiag]
      have hle : ‖T + Complex.exp ((2 * φ : ℝ) * Complex.I) • S‖ ≤ sSup B :=
        le_csSup (bddAbove_range_norm_add_exp_mul_I T S) ⟨2 * φ, rfl⟩
      linarith
    linarith
  · refine Real.sSup_le ?_ (mul_nonneg zero_le_two M.numericalRadius_nonneg)
    rintro _ ⟨θ, rfl⟩
    dsimp only
    have hθ : ‖T + Complex.exp (θ * Complex.I) • S‖ = 2 * ‖cartesianSlice M (θ / 2)‖ := by
      rw [norm_cartesianSlice_blockOp_offDiag]
      have h2 : (2 * (θ / 2) : ℝ) = θ := by ring
      rw [h2]
      ring
    rw [hθ]
    exact mul_le_mul_of_nonneg_left (norm_cartesianSlice_le_numericalRadius M (θ / 2)) zero_le_two

/-- Half-supremum form of the Hirzallah–Kittaneh–Shebrawi block numerical-radius identity:
`(blockOp 0 T (S†) 0).numericalRadius = (1 / 2) * sSup (Set.range fun θ ↦ ‖T + exp (θ * I) • S‖)`.
-/
theorem numericalRadius_blockOp_eq_half_sSup (T S : E →L[ℂ] F) :
    (blockOp (0 : F →L[ℂ] F) T (S†) (0 : E →L[ℂ] E)).numericalRadius =
      (1 / 2) * sSup (Set.range fun θ : ℝ ↦ ‖T + Complex.exp (θ * Complex.I) • S‖) := by
  rw [← two_mul_numericalRadius_blockOp_eq_sSup]
  ring

/-- On every nontrivial complete complex Hilbert space `E`, `[[0, 1], [1†, 0]]` has numerical
radius `1`. -/
theorem numericalRadius_blockOp_one_one [Nontrivial E] :
    (blockOp (0 : E →L[ℂ] E) 1 ((1 : E →L[ℂ] E)†) 0).numericalRadius = 1 := by
  rw [adjoint_one, numericalRadius_blockOp_offDiag_self, numericalRadius_one]

end HirzallahKittanehShebrawi

end PaperLib.ContinuousLinearMap
