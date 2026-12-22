module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.KatoInequality

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Cartesian Numerical Slices, Radius Formulae, and Off-Diagonal Block Bounds

This module develops the one-parameter Cartesian slice family
`cartesianSlice T θ = cos θ • (ℜ T : E →L[ℂ] E) + sin θ • (ℑ T : E →L[ℂ] E)`
for bounded linear operators `T : E →L[ℂ] E` on a complete complex Hilbert space `E`:
linearity, adjoint and unitary conjugation laws, phase rotation (`ℜ (exp (-θ * I) • T)`),
continuity and periodicity, the Cartesian square identity
`(ℜ T)^2 + (ℑ T)^2 = (1 / 2) • (T† ∘L T + T ∘L T†)`, the Cartesian supremum characterization of
`T.numericalRadius`, Kittaneh's bound `T.numericalRadius ^ 2 ≤ ‖(ℜ T)^2 + (ℑ T)^2‖`,
and the Kittaneh–Moslehian–Yamazaki off-diagonal block inequalities
`‖T + S‖ ≤ 2 * (blockOp 0 T (S†) 0).numericalRadius ≤ ‖T‖ + ‖S‖` with general sharpness
witnesses.

## Main definitions

* `PaperLib.ContinuousLinearMap.cartesianSlice`: one-parameter Cartesian slice at angle `θ`.

## Main results

* `PaperLib.ContinuousLinearMap.cartesianSlice_def`,
  `PaperLib.ContinuousLinearMap.cartesianSlice_apply`: unfolding and evaluation.
* `PaperLib.ContinuousLinearMap.isSelfAdjoint_cartesianSlice`,
  `PaperLib.ContinuousLinearMap.cartesianSlice_adjoint`,
  `PaperLib.ContinuousLinearMap.cartesianSlice_exp_mul_I_smul`,
  `PaperLib.ContinuousLinearMap.cartesianSlice_smul_eq_norm_smul`,
  `PaperLib.ContinuousLinearMap.cartesianSlice_adjoint_comp_comp`,
  `PaperLib.ContinuousLinearMap.norm_cartesianSlice_unitary_conj`: algebraic, phase, and unitary
  laws.
* `PaperLib.ContinuousLinearMap.continuous_cartesianSlice`,
  `PaperLib.ContinuousLinearMap.continuous_norm_cartesianSlice`,
  `PaperLib.ContinuousLinearMap.periodic_cartesianSlice`,
  `PaperLib.ContinuousLinearMap.periodic_pi_norm_cartesianSlice`,
  `PaperLib.ContinuousLinearMap.realPart_sq_add_imaginaryPart_sq`,
  `PaperLib.ContinuousLinearMap.norm_realPart_sq_add_imaginaryPart_sq`: regularity, periodicity,
  and square identities.
* `PaperLib.ContinuousLinearMap.norm_cartesianSlice_le_numericalRadius`,
  `PaperLib.ContinuousLinearMap.numericalRadius_eq_sSup_norm_cartesianSlice`,
  `PaperLib.ContinuousLinearMap.numericalRadius_eq_sSup_Icc_norm_cartesianSlice`,
  `PaperLib.ContinuousLinearMap.numericalRadius_sq_le_norm_realPart_sq_add_imaginaryPart_sq`:
  Cartesian numerical-radius representation and Kittaneh bound.
* `PaperLib.ContinuousLinearMap.norm_add_le_two_mul_numericalRadius_blockOp`,
  `PaperLib.ContinuousLinearMap.two_mul_numericalRadius_blockOp_le_norm_add_norm`,
  `PaperLib.ContinuousLinearMap.cartesianSlice_blockOp_one_zero_apply`,
  `PaperLib.ContinuousLinearMap.norm_cartesianSlice_blockOp_one_zero`,
  `PaperLib.ContinuousLinearMap.numericalRadius_blockOp_one_zero`,
  `PaperLib.ContinuousLinearMap.norm_two_mul_one_eq_two_mul_numericalRadius_blockOp_one_one`,
  `PaperLib.ContinuousLinearMap.two_mul_numericalRadius_blockOp_one_zero_eq_norm_add_norm`:
  Kittaneh–Moslehian–Yamazaki block inequalities and general sharpness witnesses.

## References

* Fuad Kittaneh, *A numerical radius inequality and an estimate for the numerical radius of the
  Frobenius companion matrix*, Studia Math. 158 (2003), no. 1, 11–17,
  DOI `10.4064/sm158-1-2`.
* Amer Abu-Omar and Fuad Kittaneh, *Numerical radius inequalities for $n \times n$ operator
  matrices*, Linear Algebra Appl. 468 (2015), 18–26, DOI `10.1016/j.laa.2013.09.049`.
* Mojtaba Bakherad and Khalid Shebrawi, *Upper bounds for numerical radius inequalities involving
  off-diagonal operator matrices*, Ann. Funct. Anal. 9 (2018), no. 3, 297–309,
  DOI `10.1215/20088752-2017-0029`.
* Rajendra Bhatia, *Matrix Analysis*, Springer, 1997, DOI `10.1007/978-1-4612-0653-8`.
* Wasim Audeh, Fuad Kittaneh, Hamid Reza Moradi, Satyajit Sahoo, *The $L^2$-Cartesian Numerical
  Radii of Hilbert Space Operators*, arXiv:2610.04844 (2026) (source licensed under CC BY 4.0).
-/

public section

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

namespace PaperLib.ContinuousLinearMap

section CartesianSlice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Cartesian slice `A_θ(T) = cos θ • (ℜ T : E →L[ℂ] E) + sin θ • (ℑ T : E →L[ℂ] E)`
at angle `θ : ℝ`. -/
noncomputable def cartesianSlice (T : E →L[ℂ] E) (θ : ℝ) : E →L[ℂ] E :=
  Real.cos θ • (ℜ T : E →L[ℂ] E) + Real.sin θ • (ℑ T : E →L[ℂ] E)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.cartesianSlice`. -/
lemma cartesianSlice_def (T : E →L[ℂ] E) (θ : ℝ) :
    cartesianSlice T θ = Real.cos θ • (ℜ T : E →L[ℂ] E) + Real.sin θ • (ℑ T : E →L[ℂ] E) := by
  rfl

/-- Pointwise evaluation of a Cartesian slice. -/
@[simp, grind =] lemma cartesianSlice_apply (T : E →L[ℂ] E) (θ : ℝ) (x : E) :
    cartesianSlice T θ x =
      Real.cos θ • (ℜ T : E →L[ℂ] E) x + Real.sin θ • (ℑ T : E →L[ℂ] E) x := by
  rfl

/-- Every Cartesian slice `cartesianSlice T θ` is self-adjoint. -/
lemma isSelfAdjoint_cartesianSlice (T : E →L[ℂ] E) (θ : ℝ) :
    IsSelfAdjoint (cartesianSlice T θ) := by
  rw [cartesianSlice_def]
  exact (IsSelfAdjoint.smul (star_trivial (Real.cos θ)) (ℜ T).property).add
    (IsSelfAdjoint.smul (star_trivial (Real.sin θ)) (ℑ T).property)

/-- The Cartesian slice of the zero operator vanishes identically. -/
@[simp] lemma cartesianSlice_zero (θ : ℝ) :
    cartesianSlice (0 : E →L[ℂ] E) θ = 0 := by
  simp [cartesianSlice_def]

/-- At angle `0`, the Cartesian slice of `T` is its real part `ℜ T`. -/
@[simp] lemma cartesianSlice_zero_angle (T : E →L[ℂ] E) :
    cartesianSlice T 0 = (ℜ T : E →L[ℂ] E) := by
  simp [cartesianSlice_def]

/-- At angle `π / 2`, the Cartesian slice of `T` is its imaginary part `ℑ T`. -/
@[simp] lemma cartesianSlice_pi_div_two (T : E →L[ℂ] E) :
    cartesianSlice T (Real.pi / 2) = (ℑ T : E →L[ℂ] E) := by
  simp [cartesianSlice_def]

/-- Cartesian slicing is additive in the operator `T`. -/
lemma cartesianSlice_add (S T : E →L[ℂ] E) (θ : ℝ) :
    cartesianSlice (S + T) θ = cartesianSlice S θ + cartesianSlice T θ := by
  rw [cartesianSlice_def, cartesianSlice_def, cartesianSlice_def, map_add, map_add]
  change Real.cos θ • ((ℜ S : E →L[ℂ] E) + (ℜ T : E →L[ℂ] E)) +
      Real.sin θ • ((ℑ S : E →L[ℂ] E) + (ℑ T : E →L[ℂ] E)) =
    (Real.cos θ • (ℜ S : E →L[ℂ] E) + Real.sin θ • (ℑ S : E →L[ℂ] E)) +
      (Real.cos θ • (ℜ T : E →L[ℂ] E) + Real.sin θ • (ℑ T : E →L[ℂ] E))
  rw [smul_add, smul_add]
  abel

/-- Cartesian slicing commutes with negation in `T`. -/
lemma cartesianSlice_neg (T : E →L[ℂ] E) (θ : ℝ) :
    cartesianSlice (-T) θ = -cartesianSlice T θ := by
  rw [cartesianSlice_def, cartesianSlice_def, map_neg, map_neg]
  change Real.cos θ • (-(ℜ T : E →L[ℂ] E)) + Real.sin θ • (-(ℑ T : E →L[ℂ] E)) =
    -(Real.cos θ • (ℜ T : E →L[ℂ] E) + Real.sin θ • (ℑ T : E →L[ℂ] E))
  rw [smul_neg, smul_neg, neg_add]

/-- Cartesian slicing preserves subtraction in `T`. -/
lemma cartesianSlice_sub (S T : E →L[ℂ] E) (θ : ℝ) :
    cartesianSlice (S - T) θ = cartesianSlice S θ - cartesianSlice T θ := by
  rw [sub_eq_add_neg, cartesianSlice_add, cartesianSlice_neg, ← sub_eq_add_neg]

/-- Cartesian slicing commutes with real scalar multiplication. -/
lemma cartesianSlice_smul_real (r θ : ℝ) (T : E →L[ℂ] E) :
    cartesianSlice (r • T) θ = r • cartesianSlice T θ := by
  rw [cartesianSlice_def, cartesianSlice_def, LinearMap.map_smul, LinearMap.map_smul]
  change Real.cos θ • (r • (ℜ T : E →L[ℂ] E)) + Real.sin θ • (r • (ℑ T : E →L[ℂ] E)) =
    r • (Real.cos θ • (ℜ T : E →L[ℂ] E) + Real.sin θ • (ℑ T : E →L[ℂ] E))
  rw [smul_add, smul_comm (Real.cos θ) r, smul_comm (Real.sin θ) r]

/-- Taking the adjoint negates the angle in `cartesianSlice`. -/
lemma cartesianSlice_adjoint (T : E →L[ℂ] E) (θ : ℝ) :
    cartesianSlice (T†) θ = cartesianSlice T (-θ) := by
  have hre : (ℜ (T†) : E →L[ℂ] E) = (ℜ T : E →L[ℂ] E) := by
    rw [realPart_apply_coe, realPart_apply_coe, star_eq_adjoint, star_eq_adjoint,
      adjoint_adjoint, add_comm]
  have him : (ℑ (T†) : E →L[ℂ] E) = -(ℑ T : E →L[ℂ] E) := by
    rw [imaginaryPart_apply_coe, imaginaryPart_apply_coe, star_eq_adjoint, star_eq_adjoint,
      adjoint_adjoint, ← neg_sub T (T†), smul_neg, smul_neg]
  simp only [cartesianSlice_def, hre, him, Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]

/-- Half-period negation of Cartesian slices: `A_{θ + π}(T) = -A_θ(T)`. -/
lemma cartesianSlice_pi_add (T : E →L[ℂ] E) (θ : ℝ) :
    cartesianSlice T (θ + Real.pi) = -cartesianSlice T θ := by
  simp only [cartesianSlice_def, Real.cos_add_pi, Real.sin_add_pi, neg_smul]
  abel

/-- Full-period invariance of Cartesian slices: `A_{θ + 2π}(T) = A_θ(T)`. -/
lemma cartesianSlice_add_two_pi (T : E →L[ℂ] E) (θ : ℝ) :
    cartesianSlice T (θ + 2 * Real.pi) = cartesianSlice T θ := by
  simp only [cartesianSlice_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Rotating `T` by `exp (-θ * I)` has real part equal to the Cartesian slice
`cartesianSlice T θ`. -/
lemma realPart_exp_neg_mul_I_smul (T : E →L[ℂ] E) (θ : ℝ) :
    (ℜ (Complex.exp (-(θ * Complex.I)) • T) : E →L[ℂ] E) = cartesianSlice T θ := by
  have hexp : Complex.exp (-(θ * Complex.I)) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [show -(↑θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [cartesianSlice_def, realPart_smul]
  change (Complex.exp (-(θ * Complex.I))).re • (ℜ T : E →L[ℂ] E) -
      (Complex.exp (-(θ * Complex.I))).im • (ℑ T : E →L[ℂ] E) =
    Real.cos θ • (ℜ T : E →L[ℂ] E) + Real.sin θ • (ℑ T : E →L[ℂ] E)
  rw [hexp]
  have hre : (Real.cos θ - Real.sin θ * Complex.I).re = Real.cos θ := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have him : (Real.cos θ - Real.sin θ * Complex.I).im = -Real.sin θ := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [hre, him, neg_smul, sub_neg_eq_add]

/-- Rotating `T` by `exp (φ * I)` shifts the Cartesian slice angle by `-φ`. -/
lemma cartesianSlice_exp_mul_I_smul (T : E →L[ℂ] E) (φ θ : ℝ) :
    cartesianSlice (Complex.exp (φ * Complex.I) • T) θ = cartesianSlice T (θ - φ) := by
  rw [← realPart_exp_neg_mul_I_smul, ← realPart_exp_neg_mul_I_smul, smul_smul,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf

/-- Scaling `T` by any complex scalar `c` scales its Cartesian slice norm-wise and shifts angle
by `-c.arg`. -/
lemma cartesianSlice_smul_eq_norm_smul (c : ℂ) (T : E →L[ℂ] E) (θ : ℝ) :
    cartesianSlice (c • T) θ = ‖c‖ • cartesianSlice T (θ - c.arg) := by
  by_cases hc : c = 0
  · subst hc
    simp
  · have hc_eq : c = ‖c‖ • Complex.exp ((c.arg : ℂ) * Complex.I) := by
      rw [Complex.real_smul, Complex.exp_mul_I]
      exact (Complex.norm_mul_cos_add_sin_mul_I c).symm
    conv_lhs => rw [hc_eq, smul_assoc, cartesianSlice_smul_real, cartesianSlice_exp_mul_I_smul]

/-- Compression along any `X : F →L[ℂ] E` commutes with Cartesian slicing. -/
lemma cartesianSlice_adjoint_comp_comp {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (X : F →L[ℂ] E) (T : E →L[ℂ] E) (θ : ℝ) :
    cartesianSlice (X† ∘L T ∘L X) θ = X† ∘L cartesianSlice T θ ∘L X := by
  have hre : (ℜ (X† ∘L T ∘L X) : F →L[ℂ] F) = X† ∘L (ℜ T : E →L[ℂ] E) ∘L X := by
    rw [realPart_apply_coe, realPart_apply_coe, ← Complex.coe_smul, ← Complex.coe_smul]
    simp only [star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_smul, smul_comp, comp_add,
      add_comp, comp_assoc]
  have him : (ℑ (X† ∘L T ∘L X) : F →L[ℂ] F) = X† ∘L (ℑ T : E →L[ℂ] E) ∘L X := by
    rw [imaginaryPart_apply_coe, imaginaryPart_apply_coe, ← Complex.coe_smul, ← Complex.coe_smul]
    simp only [star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_smul, smul_comp, comp_sub,
      sub_comp, comp_assoc]
  simp only [cartesianSlice_def, hre, him, comp_add, add_comp, comp_smul, smul_comp]

/-- Unitary conjugation preserves the norm of every Cartesian slice. -/
lemma norm_cartesianSlice_unitary_conj (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E))
    (T : E →L[ℂ] E) (θ : ℝ) :
    ‖cartesianSlice (U† ∘L T ∘L U) θ‖ = ‖cartesianSlice T θ‖ := by
  rw [cartesianSlice_adjoint_comp_comp, ← star_eq_adjoint,
    ← _root_.ContinuousLinearMap.mul_def, ← _root_.ContinuousLinearMap.mul_def]
  have hstar : star U ∈ unitary (E →L[ℂ] E) := by
    rw [Unitary.mem_iff] at hU ⊢
    simpa [star_star, and_comm] using hU
  rw [CStarRing.norm_mem_unitary_mul _ hstar, CStarRing.norm_mul_mem_unitary _ hU]

/-- The map `θ ↦ cartesianSlice T θ` is continuous on `ℝ`. -/
lemma continuous_cartesianSlice (T : E →L[ℂ] E) :
    Continuous (cartesianSlice T) := by
  rw [show cartesianSlice T = fun θ ↦
      Real.cos θ • (ℜ T : E →L[ℂ] E) + Real.sin θ • (ℑ T : E →L[ℂ] E) from
    funext (cartesianSlice_def T)]
  exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

/-- The slice norm `θ ↦ ‖cartesianSlice T θ‖` is continuous on `ℝ`. -/
lemma continuous_norm_cartesianSlice (T : E →L[ℂ] E) :
    Continuous (fun θ : ℝ ↦ ‖cartesianSlice T θ‖) :=
  (continuous_cartesianSlice T).norm

/-- The Cartesian slice `θ ↦ cartesianSlice T θ` is `2π`-periodic. -/
lemma periodic_cartesianSlice (T : E →L[ℂ] E) :
    Function.Periodic (cartesianSlice T) (2 * Real.pi) :=
  cartesianSlice_add_two_pi T

/-- The slice norm `θ ↦ ‖cartesianSlice T θ‖` is `π`-periodic. -/
lemma periodic_pi_norm_cartesianSlice (T : E →L[ℂ] E) :
    Function.Periodic (fun θ : ℝ ↦ ‖cartesianSlice T θ‖) Real.pi := fun θ ↦ by
  dsimp only
  rw [cartesianSlice_pi_add, norm_neg]

/-- The slice norm `θ ↦ ‖cartesianSlice T θ‖` is `2π`-periodic. -/
lemma periodic_two_pi_norm_cartesianSlice (T : E →L[ℂ] E) :
    Function.Periodic (fun θ : ℝ ↦ ‖cartesianSlice T θ‖) (2 * Real.pi) := fun θ ↦ by
  dsimp only
  rw [cartesianSlice_add_two_pi]

/-- Because `cartesianSlice T θ` is self-adjoint,
`‖cartesianSlice T θ ^ 2‖ = ‖cartesianSlice T θ‖ ^ 2`. -/
lemma norm_cartesianSlice_sq (T : E →L[ℂ] E) (θ : ℝ) :
    ‖cartesianSlice T θ ^ 2‖ = ‖cartesianSlice T θ‖ ^ 2 := by
  rw [sq, (isSelfAdjoint_cartesianSlice T θ).norm_mul_self]

/-- Cartesian square identity:
`(ℜ T : E →L[ℂ] E) ^ 2 + (ℑ T : E →L[ℂ] E) ^ 2 = (1 / 2 : ℝ) • (T† ∘L T + T ∘L T†)`. -/
lemma realPart_sq_add_imaginaryPart_sq (T : E →L[ℂ] E) :
    (ℜ T : E →L[ℂ] E) ^ 2 + (ℑ T : E →L[ℂ] E) ^ 2 =
      (1 / 2 : ℝ) • (T† ∘L T + T ∘L T†) := by
  have hT : T = (ℜ T : E →L[ℂ] E) + Complex.I • (ℑ T : E →L[ℂ] E) :=
    (realPart_add_I_smul_imaginaryPart T).symm
  have hTstar : T† = (ℜ T : E →L[ℂ] E) - Complex.I • (ℑ T : E →L[ℂ] E) := by
    have h1 : star T = star ((ℜ T : E →L[ℂ] E) + Complex.I • (ℑ T : E →L[ℂ] E)) := congrArg star hT
    simpa [star_eq_adjoint, (ℜ T).property.star_eq,
        (ℑ T).property.star_eq, star_smul, Complex.star_def,
      sub_eq_add_neg] using h1
  set H : E →L[ℂ] E := (ℜ T : E →L[ℂ] E)
  set K : E →L[ℂ] E := (ℑ T : E →L[ℂ] E)
  have hmul : T† ∘L T + T ∘L T† = (2 : ℝ) • (H ^ 2 + K ^ 2) := by
    rw [hTstar, hT, ← _root_.ContinuousLinearMap.mul_def, ← _root_.ContinuousLinearMap.mul_def]
    simp only [sub_mul, mul_sub, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_add,
      smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sq, two_smul, sub_neg_eq_add]
    abel
  rw [hmul, smul_smul]
  norm_num

/-- Norm form of the Cartesian square identity:
`‖(ℜ T : E →L[ℂ] E) ^ 2 + (ℑ T : E →L[ℂ] E) ^ 2‖ = (1 / 2) * ‖T† ∘L T + T ∘L T†‖`. -/
lemma norm_realPart_sq_add_imaginaryPart_sq (T : E →L[ℂ] E) :
    ‖(ℜ T : E →L[ℂ] E) ^ 2 + (ℑ T : E →L[ℂ] E) ^ 2‖ = (1 / 2) * ‖T† ∘L T + T ∘L T†‖ := by
  rw [realPart_sq_add_imaginaryPart_sq, norm_smul, Real.norm_of_nonneg (by positivity)]

end CartesianSlice

section CartesianNumericalRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Every Cartesian slice has operator norm bounded above by `T.numericalRadius`. -/
lemma norm_cartesianSlice_le_numericalRadius (T : E →L[ℂ] E) (θ : ℝ) :
    ‖cartesianSlice T θ‖ ≤ T.numericalRadius := by
  rw [← realPart_exp_neg_mul_I_smul T θ, T.numericalRadius_eq_sSup_norm_realPart]
  refine le_csSup ?_ ⟨Complex.exp (-(θ * Complex.I)), ?_, rfl⟩
  · refine ⟨‖T‖, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    rw [realPart_apply_coe, star_eq_adjoint, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 : ℝ)⁻¹ * ‖c • T + (c • T)†‖
        ≤ (2 : ℝ)⁻¹ * (‖c • T‖ + ‖(c • T)†‖) := by gcongr; exact norm_add_le _ _
      _ = ‖T‖ := by
          rw [LinearIsometryEquiv.norm_map, norm_smul, hc, one_mul]; ring
  · rw [show -(↑θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

/-- The range of `θ ↦ ‖cartesianSlice T θ‖` is bounded above. -/
lemma bddAbove_range_norm_cartesianSlice (T : E →L[ℂ] E) :
    BddAbove (Set.range fun θ : ℝ ↦ ‖cartesianSlice T θ‖) :=
  ⟨T.numericalRadius, by rintro _ ⟨θ, rfl⟩; exact norm_cartesianSlice_le_numericalRadius T θ⟩

/-- **Cartesian characterization of the numerical radius**:
`T.numericalRadius = sSup (Set.range fun θ ↦ ‖cartesianSlice T θ‖)`. -/
theorem numericalRadius_eq_sSup_norm_cartesianSlice (T : E →L[ℂ] E) :
    T.numericalRadius = sSup (Set.range fun θ : ℝ ↦ ‖cartesianSlice T θ‖) := by
  refine le_antisymm ?_ ?_
  · rw [T.numericalRadius_eq_sSup_norm_realPart]
    refine Real.sSup_le ?_ (Real.sSup_nonneg (by rintro _ ⟨θ, rfl⟩; exact norm_nonneg _))
    rintro _ ⟨c, hc, rfl⟩
    have hc_eq : Complex.exp (-((-Complex.arg c : ℝ) * Complex.I)) = c := by
      rw [show -((-Complex.arg c : ℝ) * Complex.I) = (Complex.arg c : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I]
      have hnorm := Complex.norm_mul_cos_add_sin_mul_I c
      rwa [hc, Complex.ofReal_one, one_mul] at hnorm
    refine le_csSup (bddAbove_range_norm_cartesianSlice T) ⟨-Complex.arg c, ?_⟩
    dsimp only
    rw [← realPart_exp_neg_mul_I_smul T (-Complex.arg c), hc_eq]
  · refine Real.sSup_le ?_ T.numericalRadius_nonneg
    rintro _ ⟨θ, rfl⟩
    exact norm_cartesianSlice_le_numericalRadius T θ

/-- Compact-interval Cartesian formula for the numerical radius:
`T.numericalRadius = sSup ((fun θ ↦ ‖cartesianSlice T θ‖) '' Set.Icc 0 (2 * Real.pi))`. -/
theorem numericalRadius_eq_sSup_Icc_norm_cartesianSlice (T : E →L[ℂ] E) :
    T.numericalRadius =
      sSup ((fun θ : ℝ ↦ ‖cartesianSlice T θ‖) '' Set.Icc 0 (2 * Real.pi)) := by
  have himage : (fun θ : ℝ ↦ ‖cartesianSlice T θ‖) '' Set.Icc 0 (2 * Real.pi) =
      Set.range fun θ : ℝ ↦ ‖cartesianSlice T θ‖ := by
    refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
    rintro _ ⟨θ, rfl⟩
    obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ :=
      (periodic_two_pi_norm_cartesianSlice T).exists_mem_Ico₀ Real.two_pi_pos θ
    exact ⟨θ₀, Set.Ico_subset_Icc_self hθ₀_mem, hθ₀_eq.symm⟩
  rw [himage, numericalRadius_eq_sSup_norm_cartesianSlice]

/-- **Kittaneh's Cartesian square bound**:
`T.numericalRadius ^ 2 ≤ ‖(ℜ T : E →L[ℂ] E) ^ 2 + (ℑ T : E →L[ℂ] E) ^ 2‖`. -/
theorem numericalRadius_sq_le_norm_realPart_sq_add_imaginaryPart_sq (T : E →L[ℂ] E) :
    T.numericalRadius ^ 2 ≤ ‖(ℜ T : E →L[ℂ] E) ^ 2 + (ℑ T : E →L[ℂ] E) ^ 2‖ := by
  have h := T.numericalRadius_le_sqrt_half_norm_modulus_sq_add
  rw [← smul_add] at h
  have hsq : T.numericalRadius ^ 2 ≤ (√‖(1 / 2 : ℝ) • (T† ∘L T + T ∘L T†)‖) ^ 2 :=
    pow_le_pow_left₀ T.numericalRadius_nonneg h 2
  rw [Real.sq_sqrt (norm_nonneg _), ← realPart_sq_add_imaginaryPart_sq T] at hsq
  exact hsq

end CartesianNumericalRadius

section KittanehMoslehianYamazaki

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Kittaneh–Moslehian–Yamazaki lower block inequality**:
for any bounded operators `T, S : E →L[ℂ] F`,
`‖T + S‖ ≤ 2 * (blockOp (0 : F →L[ℂ] F) T (S†) (0 : E →L[ℂ] E)).numericalRadius`. -/
theorem norm_add_le_two_mul_numericalRadius_blockOp (T S : E →L[ℂ] F) :
    ‖T + S‖ ≤
      2 * (blockOp (0 : F →L[ℂ] F) T (S†) (0 : E →L[ℂ] E)).numericalRadius := by
  set M : WithLp 2 (F × E) →L[ℂ] WithLp 2 (F × E) :=
    blockOp (0 : F →L[ℂ] F) T (S†) (0 : E →L[ℂ] E)
  refine opNorm_le_bound (T + S) (mul_nonneg zero_le_two M.numericalRadius_nonneg) fun x ↦ ?_
  by_cases hx0 : x = 0
  · simp [hx0]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let u : E := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ hxpos.ne']
  have hunit : ‖(T + S) u‖ ≤ 2 * M.numericalRadius := by
    by_cases hTu : (T + S) u = 0
    · rw [hTu, norm_zero]
      exact mul_nonneg zero_le_two M.numericalRadius_nonneg
    have hTupos : 0 < ‖(T + S) u‖ := norm_pos_iff.mpr hTu
    let v : F := ((‖(T + S) u‖⁻¹ : ℝ) : ℂ) • (T + S) u
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hTupos.ne']
    let z : WithLp 2 (F × E) := ((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (v, u)
    have hz : ‖z‖ = 1 := by
      have hzsq : ‖z‖ ^ 2 = 1 := by
        rw [norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 2)),
          mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, hv, hu]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by rw [hzsq, one_pow])
    have hinner : 2 * ⟪z, M z⟫_ℂ = ⟪v, T u⟫_ℂ + conj ⟪v, S u⟫_ℂ := by
      have hcoef : (2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
        rw [mul_assoc, ← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
        push_cast
        ring
      have hquad : ⟪WithLp.toLp 2 (v, u), M (WithLp.toLp 2 (v, u))⟫_ℂ =
          ⟪v, T u⟫_ℂ + conj ⟪v, S u⟫_ℂ := by
        rw [inner_blockOp_apply]
        simp [adjoint_inner_right, inner_conj_symm]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hquad, ← mul_assoc,
        ← mul_assoc, hcoef, one_mul]
    have hre_inner : RCLike.re (2 * ⟪z, M z⟫_ℂ) = ‖(T + S) u‖ := by
      change (2 * ⟪z, M z⟫_ℂ).re = ‖(T + S) u‖
      rw [hinner, Complex.add_re, Complex.conj_re, ← Complex.add_re, ← inner_add_right,
        ← add_apply, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
        ← RCLike.re_to_complex, inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hTupos.ne', one_mul]
    calc ‖(T + S) u‖
        = RCLike.re (2 * ⟪z, M z⟫_ℂ) := hre_inner.symm
      _ ≤ ‖2 * ⟪z, M z⟫_ℂ‖ := RCLike.re_le_norm _
      _ = 2 * ‖⟪z, M z⟫_ℂ‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ ≤ 2 * M.numericalRadius := by
          gcongr
          simpa [hz] using M.norm_inner_apply_self_le_numericalRadius z
  calc ‖(T + S) x‖
      = ‖x‖ * ‖(T + S) u‖ := by
          conv_lhs =>
            rw [show x = (‖x‖ : ℂ) • u by
              rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hxpos.ne',
                Complex.ofReal_one, one_smul],
              map_smul, norm_smul, Complex.norm_real, norm_norm]
    _ ≤ ‖x‖ * (2 * M.numericalRadius) := mul_le_mul_of_nonneg_left hunit (norm_nonneg x)
    _ = 2 * M.numericalRadius * ‖x‖ := mul_comm _ _

/-- **Kittaneh–Moslehian–Yamazaki upper block inequality**:
for any bounded operators `T, S : E →L[ℂ] F`,
`2 * (blockOp (0 : F →L[ℂ] F) T (S†) (0 : E →L[ℂ] E)).numericalRadius ≤ ‖T‖ + ‖S‖`. -/
theorem two_mul_numericalRadius_blockOp_le_norm_add_norm (T S : E →L[ℂ] F) :
    2 * (blockOp (0 : F →L[ℂ] F) T (S†) (0 : E →L[ℂ] E)).numericalRadius ≤ ‖T‖ + ‖S‖ := by
  set M : WithLp 2 (F × E) →L[ℂ] WithLp 2 (F × E) :=
    blockOp (0 : F →L[ℂ] F) T (S†) (0 : E →L[ℂ] E)
  rw [show ‖T‖ + ‖S‖ = 2 * ((‖T‖ + ‖S‖) / 2) by ring]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [numericalRadius_le_iff (by positivity)]
  intro z hz
  have hzsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, hz, one_pow]
  have ham : ‖z.fst‖ * ‖z.snd‖ ≤ 1 / 2 := by
    nlinarith [sq_nonneg (‖z.fst‖ - ‖z.snd‖)]
  have hinner : ⟪z, M z⟫_ℂ = ⟪z.fst, T z.snd⟫_ℂ + ⟪z.snd, (S†) z.fst⟫_ℂ := by
    rw [inner_blockOp_apply]
    simp
  calc ‖⟪z, M z⟫_ℂ‖
      ≤ ‖⟪z.fst, T z.snd⟫_ℂ‖ + ‖⟪z.snd, (S†) z.fst⟫_ℂ‖ := by
          rw [hinner]; exact norm_add_le _ _
    _ ≤ ‖z.fst‖ * ‖T z.snd‖ + ‖z.snd‖ * ‖(S†) z.fst‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖z.fst‖ * (‖T‖ * ‖z.snd‖) + ‖z.snd‖ * (‖S‖ * ‖z.fst‖) := by
          gcongr
          · exact T.le_opNorm _
          · simpa [LinearIsometryEquiv.norm_map] using (S†).le_opNorm z.fst
    _ = (‖T‖ + ‖S‖) * (‖z.fst‖ * ‖z.snd‖) := by ring
    _ ≤ (‖T‖ + ‖S‖) * (1 / 2) := mul_le_mul_of_nonneg_left ham (by positivity)
    _ = (‖T‖ + ‖S‖) / 2 := by ring

/-- Pointwise evaluation of the Cartesian slice of `[[0, I], [0, 0]]` on `E ⊕ E`. -/
lemma cartesianSlice_blockOp_one_zero_apply (θ : ℝ) (x : WithLp 2 (E × E)) :
    cartesianSlice (blockOp (0 : E →L[ℂ] E) (1 : E →L[ℂ] E) 0 0) θ x =
      WithLp.toLp 2 (((1 / 2 : ℂ) * Complex.exp (-(θ * Complex.I))) • x.snd,
        ((1 / 2 : ℂ) * Complex.exp (θ * Complex.I)) • x.fst) := by
  set M : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) :=
    blockOp (0 : E →L[ℂ] E) (1 : E →L[ℂ] E) 0 0
  have hre_apply : ∀ y : WithLp 2 (E × E),
      (ℜ M : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) y =
        WithLp.toLp 2 ((1 / 2 : ℂ) • y.snd, (1 / 2 : ℂ) • y.fst) := fun y ↦ by
    rw [realPart_apply_coe, ← Complex.coe_smul, star_eq_adjoint]
    simp only [M, adjoint_blockOp, LinearIsometryEquiv.map_zero, adjoint_one]
    apply WithLp.ofLp_injective 2
    ext <;> simp [one_div]
  have him_apply : ∀ y : WithLp 2 (E × E),
      (ℑ M : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) y =
        WithLp.toLp 2 ((-(Complex.I / 2)) • y.snd, (Complex.I / 2) • y.fst) := fun y ↦ by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul, star_eq_adjoint]
    simp only [M, adjoint_blockOp, LinearIsometryEquiv.map_zero, adjoint_one]
    apply WithLp.ofLp_injective 2
    ext <;> simp [div_eq_mul_inv, smul_smul]
  have hexp_neg : Complex.exp (-(θ * Complex.I)) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [show -(↑θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hexp_pos : Complex.exp (θ * Complex.I) = Real.cos θ + Real.sin θ * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [cartesianSlice_apply, hre_apply, him_apply]
  apply WithLp.ofLp_injective 2
  ext
  · change Real.cos θ • ((1 / 2 : ℂ) • x.snd) + Real.sin θ • ((-(Complex.I / 2)) • x.snd) =
      ((1 / 2 : ℂ) * Complex.exp (-(θ * Complex.I))) • x.snd
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, ← add_smul, hexp_neg]
    congr 1
    ring
  · change Real.cos θ • ((1 / 2 : ℂ) • x.fst) + Real.sin θ • ((Complex.I / 2) • x.fst) =
      ((1 / 2 : ℂ) * Complex.exp (θ * Complex.I)) • x.fst
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, ← add_smul, hexp_pos]
    congr 1
    ring

/-- On every nontrivial complete complex Hilbert space `E`, every Cartesian slice of
`[[0, I], [0, 0]]` has operator norm `1 / 2`. -/
@[simp] lemma norm_cartesianSlice_blockOp_one_zero [Nontrivial E] (θ : ℝ) :
    ‖cartesianSlice (blockOp (0 : E →L[ℂ] E) (1 : E →L[ℂ] E) 0 0) θ‖ = 1 / 2 := by
  set M : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) :=
    blockOp (0 : E →L[ℂ] E) (1 : E →L[ℂ] E) 0 0
  have hnorm_apply : ∀ x : WithLp 2 (E × E), ‖cartesianSlice M θ x‖ = (1 / 2) * ‖x‖ := fun x ↦ by
    have hsq : ‖cartesianSlice M θ x‖ ^ 2 = ((1 / 2) * ‖x‖) ^ 2 := by
      rw [cartesianSlice_blockOp_one_zero_apply, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, norm_mul,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
        show ‖Complex.exp (-(θ * Complex.I))‖ = 1 by
          rw [show -(↑θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I],
        show ‖Complex.exp (θ * Complex.I)‖ = 1 by rw [Complex.norm_exp_ofReal_mul_I],
        mul_one, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  refine le_antisymm (opNorm_le_bound _ (by norm_num) fun x ↦ (hnorm_apply x).le) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : WithLp 2 (E × E) := WithLp.toLp 2 (v, 0)
  have hxne : x ≠ 0 := fun h0 ↦ hv <| by
    have hf := congrArg (fun z : WithLp 2 (E × E) ↦ z.fst) h0
    simpa [x] using hf
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
  have hle := (cartesianSlice M θ).le_opNorm x
  rw [hnorm_apply] at hle
  exact le_of_mul_le_mul_right hle hxpos

/-- On every nontrivial complete complex Hilbert space `E`, `[[0, I], [0, 0]]` has numerical radius
`1 / 2`. -/
@[simp] lemma numericalRadius_blockOp_one_zero [Nontrivial E] :
    (blockOp (0 : E →L[ℂ] E) (1 : E →L[ℂ] E) 0 0).numericalRadius = 1 / 2 := by
  rw [numericalRadius_eq_sSup_norm_cartesianSlice]
  have hconst : (Set.range fun θ : ℝ ↦
      ‖cartesianSlice (blockOp (0 : E →L[ℂ] E) (1 : E →L[ℂ] E) 0 0) θ‖) = {1 / 2} := by
    ext y
    simp
  rw [hconst, csSup_singleton]

/-- General sharpness of `norm_add_le_two_mul_numericalRadius_blockOp` on any nontrivial Hilbert
space: taking `T = S = 1` gives `‖1 + 1‖ = 2 * w([[0, 1], [1†, 0]]) = ‖1‖ + ‖1‖`. -/
theorem norm_two_mul_one_eq_two_mul_numericalRadius_blockOp_one_one [Nontrivial E] :
    ‖(1 : E →L[ℂ] E) + 1‖ =
        2 * (blockOp (0 : E →L[ℂ] E) 1 ((1 : E →L[ℂ] E)†) 0).numericalRadius ∧
      2 * (blockOp (0 : E →L[ℂ] E) 1 ((1 : E →L[ℂ] E)†) 0).numericalRadius =
        ‖(1 : E →L[ℂ] E)‖ + ‖(1 : E →L[ℂ] E)‖ := by
  have hlo := norm_add_le_two_mul_numericalRadius_blockOp (1 : E →L[ℂ] E) 1
  have hhi := two_mul_numericalRadius_blockOp_le_norm_add_norm (1 : E →L[ℂ] E) 1
  have hnorm2 : ‖(1 : E →L[ℂ] E) + 1‖ = 2 := by
    rw [← two_smul ℂ (1 : E →L[ℂ] E), norm_smul, norm_one]
    norm_num
  have hsum : ‖(1 : E →L[ℂ] E)‖ + ‖(1 : E →L[ℂ] E)‖ = 2 := by
    rw [norm_one]
    norm_num
  exact ⟨by linarith, by linarith⟩

/-- General sharpness of `two_mul_numericalRadius_blockOp_le_norm_add_norm` on any nontrivial
Hilbert space: taking `T = 1` and `S = 0` gives `2 * w([[0, 1], [0†, 0]]) = ‖1‖ + ‖0‖`. -/
theorem two_mul_numericalRadius_blockOp_one_zero_eq_norm_add_norm [Nontrivial E] :
    2 * (blockOp (0 : E →L[ℂ] E) 1 ((0 : E →L[ℂ] E)†) 0).numericalRadius =
      ‖(1 : E →L[ℂ] E)‖ + ‖(0 : E →L[ℂ] E)‖ := by
  simp

end KittanehMoslehianYamazaki

end PaperLib.ContinuousLinearMap
