module

public import PaperLib.NumberTheory.Height.Resultant
public import PaperLib.NumberTheory.NumberField.RootDiscriminant
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.NumberTheory.Height.Absolute
public import TauCeti.NumberTheory.Height.House
public import TauCeti.NumberTheory.NumberField.Index.Basic

import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Invariants
import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# Mahler's Discriminant–Measure Inequality, Root Discriminants, and Generator Heights

This module establishes unconditional archimedean and arithmetic inequalities connecting polynomial
discriminants, Mahler measures, Weil heights of integral primitive elements, and root discriminants
of algebraic number fields:
* scaled Vandermonde Hadamard bounds in $\mathbb{C}^d$ with sharpness at antipodal unit roots;
* Mahler's 1964 discriminant–measure inequality $|\mathrm{disc}(P)| \le d^d M(P)^{2 d - 2}$ over
  $\mathbb{C}$ and $\mathbb{Z}$, its Landau supremum-norm corollary, and minimal-polynomial bounds;
* Silverman's index-refined discriminant–measure–height bounds and explicit Weil height lower
  bounds for integral primitive elements $\theta \in \mathcal{O}_K$;
* Minkowski's root-discriminant lower bound `PaperLib.NumberField.minkowskiRootDiscrBound`, uniform
  lower bounds on `NumberField.rootDiscr`, and relative-discriminant tower monotonicity across
  $L / K$;
* explicit evaluations on $\mathbb{Q}(\sqrt{5})$ at the golden ratio.

## Main declarations

* `PaperLib.Polynomial.prod_norm_sub_sq_le_pow_mul_prod_max_one_pow`,
  `PaperLib.Polynomial.norm_prod_sub_sq_le_pow_mul_prod_max_one_pow`,
  `PaperLib.Polynomial.prod_norm_sub_sq_antipodal_two`
* `PaperLib.Polynomial.abs_discr_le_natDegree_pow_mul_mahlerMeasure_pow`,
  `PaperLib.Polynomial.abs_discr_le_natDegree_pow_mul_supNorm_pow`
* `PaperLib.mahlerMeasure_pow_two_mul_sub_two_eq_absMulHeight₁_pow`,
  `PaperLib.abs_discr_primitiveMinpoly_le_mahlerMeasure`,
  `PaperLib.abs_discr_primitiveMinpoly_le_absMulHeight₁`,
  `PaperLib.abs_discr_minpoly_int_le_mahlerMeasure`,
  `PaperLib.abs_discr_minpoly_int_le_absMulHeight₁`
* `PaperLib.NumberField.IntegralPrimitiveElement.natDegree_minpoly_rat`,
  `PaperLib.NumberField.IntegralPrimitiveElement.index_sq_mul_abs_discr`,
  `PaperLib.NumberField.IntegralPrimitiveElement.index_sq_mul_abs_discr_le_mahlerMeasure`,
  `PaperLib.NumberField.IntegralPrimitiveElement.index_sq_mul_abs_discr_le_absMulHeight₁`,
  `PaperLib.NumberField.IntegralPrimitiveElement.abs_discr_le_mahlerMeasure`,
  `PaperLib.NumberField.IntegralPrimitiveElement.abs_discr_le_absMulHeight₁`,
  `PaperLib.NumberField.IntegralPrimitiveElement.abs_discr_le_two_mul_house_pow`,
  `PaperLib.NumberField.IntegralPrimitiveElement.rpow_div_le_absMulHeight₁`,
  `PaperLib.NumberField.IntegralPrimitiveElement.log_index_sq_mul_abs_discr_sub_le_absLogHeight₁`,
  `PaperLib.NumberField.IntegralPrimitiveElement.log_abs_discr_sub_le_logHeight₁`,
  `PaperLib.NumberField.IntegralPrimitiveElement.absLogHeight₁_pos_of_pow_lt_abs_discr`,
  `PaperLib.NumberField.IntegralPrimitiveElement.rpow_abs_discr_div_four_le_absMulHeight₁`,
  `PaperLib.NumberField.IntegralPrimitiveElement.log_abs_discr_div_four_le_absLogHeight₁`
* `PaperLib.NumberField.minkowskiRootDiscrBound`,
  `PaperLib.NumberField.minkowskiRootDiscrBound_le_rootDiscr`,
  `PaperLib.NumberField.rootDiscr_eq_mul_rpow_relDiscr`,
  `PaperLib.NumberField.rootDiscr_eq_and_relDiscr_self` (together with
  `NumberField.one_le_rootDiscr`, `NumberField.one_lt_rootDiscr_of_one_lt_finrank`,
  `NumberField.rootDiscr_pow_finrank`, `NumberField.rpow_four_div_nine_mul_le_rootDiscr`,
  `NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr`, `NumberField.rootDiscr_le_of_tower`,
  `NumberField.rootDiscr_eq_iff_relDiscr_eq_top` from
  `PaperLib.NumberTheory.NumberField.RootDiscriminant`)
* `PaperLib.NumberField.Sqrt5.mahlerMeasure_eq_goldenRatio`,
  `PaperLib.NumberField.Sqrt5.mahler_bound_eq_six_add_two_sqrt_five`,
  `PaperLib.NumberField.Sqrt5.rootDiscr_eq_sqrt_five`

## References

* Wayne Aitken, Kimberly Ayers, Hanson Smith, *General Boyd-Lawton Theorems with Multivariable
  Limits*, arXiv:2508.05910 (2025) (source licensed under CC BY 4.0).
-/

public section

open Polynomial NumberField Height Module
open scoped NumberField IntermediateField

/-! ### Scaled Vandermonde Hadamard Inequality and Mahler's Polynomial Bound -/

namespace PaperLib.Polynomial

/-- **Scaled Vandermonde Hadamard inequality.** For any $d \in \mathbb{N}$ and complex numbers
$r_0, \dots, r_{d - 1} \in \mathbb{C}$, the product of squared pairwise distances satisfies
$\prod_{i < j} \|r_i - r_j\|^2 \le d^d \prod_i \max(1, \|r_i\|)^{2 d - 2}$, where in $\mathbb{N}$
the truncated difference $2 d - 2$ equals $0$ for $d \le 1$ and $0^0 = 1$. -/
theorem prod_norm_sub_sq_le_pow_mul_prod_max_one_pow (d : ℕ) (r : Fin d → ℂ) :
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖r i - r j‖ ^ 2 ≤
      (d : ℝ) ^ d * ∏ i : Fin d, max 1 ‖r i‖ ^ (2 * d - 2) := by
  rcases le_or_gt d 1 with hd | hd
  · have hexp : 2 * d - 2 = 0 := by omega
    have hEmpty : ∀ i : Fin d, Finset.Ioi i = ∅ := by
      intro i; ext j
      simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false]; omega
    simp only [hEmpty, Finset.prod_empty, Finset.prod_const_one, hexp, pow_zero, mul_one]
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> norm_num
  · set m : Fin d → ℝ := fun i ↦ max 1 ‖r i‖
    have hm_ge : ∀ i, 1 ≤ m i := fun i ↦ le_max_left 1 ‖r i‖
    have hm_pos : ∀ i, 0 < m i := fun i ↦ zero_lt_one.trans_le (hm_ge i)
    set s : Fin d → ℂ := fun i ↦ (((m i ^ (d - 1) : ℝ)⁻¹ : ℝ) : ℂ)
    set w : Fin d → EuclideanSpace ℂ (Fin d) := fun k ↦
      WithLp.toLp 2 (fun i ↦ s i * r i ^ (k : ℕ))
    have hw_norm : ∀ k : Fin d, ‖w k‖ ^ 2 ≤ (d : ℝ) := by
      intro k; rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖(w k).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have h1 : ‖(w k).ofLp i‖ ≤ 1 := by
              simp only [w, s, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
                abs_of_pos (pow_pos (hm_pos i) _), norm_pow]
              rw [inv_mul_le_iff₀ (pow_pos (hm_pos i) _), mul_one]
              exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖r i‖) (k : ℕ)).trans
                (pow_le_pow_right₀ (hm_ge i) (by omega))
            nlinarith [norm_nonneg ((w k).ofLp i)]
        _ = (d : ℝ) := by simp
    have hgram := Matrix.re_det_gram_le_pow (𝕜 := ℂ) (D := (d : ℝ)) hw_norm
    rw [Fintype.card_fin] at hgram
    set b := EuclideanSpace.basisFun (Fin d) ℂ
    have hre : RCLike.re (Matrix.gram ℂ w).det = ‖b.toBasis.det w‖ ^ 2 := by
      rw [b.det_gram_eq_norm_det_sq w, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hmat : b.toBasis.toMatrix w = Matrix.diagonal s * Matrix.vandermonde r := by
      ext i k
      simp [b, w, Module.Basis.toMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.vandermonde_apply]
    have hdet_w : ‖b.toBasis.det w‖ ^ 2 =
        (∏ i : Fin d, m i ^ (2 * d - 2))⁻¹ *
          ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖r i - r j‖ ^ 2 := by
      rw [Module.Basis.det_apply, hmat, Matrix.det_mul, Matrix.det_diagonal,
        Matrix.det_vandermonde, norm_mul, mul_pow]
      congr 1
      · rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [s, Complex.norm_real, Real.norm_eq_abs, abs_inv,
          abs_of_pos (pow_pos (hm_pos i) _), inv_pow, ← pow_mul]
        congr 2; omega
      · rw [norm_prod, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [norm_prod, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [norm_sub_rev]
    rw [hre, hdet_w] at hgram
    have hprod_pos : 0 < ∏ i : Fin d, m i ^ (2 * d - 2) :=
      Finset.prod_pos fun i _ ↦ pow_pos (hm_pos i) _
    rwa [inv_mul_le_iff₀ hprod_pos, mul_comm] at hgram

/-- Norm-of-product form of the scaled Vandermonde Hadamard inequality in $\mathbb{C}^d$:
$\|\prod_{i < j} (r_i - r_j)^2\| \le d^d \prod_i \max(1, \|r_i\|)^{2 d - 2}$. -/
theorem norm_prod_sub_sq_le_pow_mul_prod_max_one_pow (d : ℕ) (r : Fin d → ℂ) :
    ‖∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖ ≤
      (d : ℝ) ^ d * ∏ i : Fin d, max 1 ‖r i‖ ^ (2 * d - 2) := by
  simpa only [norm_prod, norm_pow] using prod_norm_sub_sq_le_pow_mul_prod_max_one_pow d r

/-- Sharpness of the scaled Vandermonde Hadamard inequality at $d = 2$ for antipodal unit roots
$(1, -1) \in \mathbb{C}^2$, where both sides equal $4$. -/
theorem prod_norm_sub_sq_antipodal_two :
    (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, ‖(![1, -1] : Fin 2 → ℂ) i - ![1, -1] j‖ ^ 2) = 4 ∧
      ((2 : ℝ) ^ 2 * ∏ i : Fin 2, max 1 ‖(![1, -1] : Fin 2 → ℂ) i‖ ^ (2 * 2 - 2)) = 4 := by
  refine ⟨?_, by rw [Fin.prod_univ_two]; norm_num⟩
  rw [Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
    show Finset.Ioi (1 : Fin 2) = ∅ by decide, Finset.prod_singleton, Finset.prod_empty, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (1 : ℂ) - -1 = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
  norm_num

/-- **Mahler's discriminant–measure inequality for integer polynomials.** Every polynomial
$f \in \mathbb{Z}[X]$ of positive degree $d = \deg(f) \ge 1$ satisfies
$|\mathrm{disc}(f)| \le d^d M(f_{\mathbb{C}})^{2 d - 2}$. -/
theorem abs_discr_le_natDegree_pow_mul_mahlerMeasure_pow {f : ℤ[X]} (hd : 1 ≤ f.natDegree) :
    |(f.discr : ℝ)| ≤
      (f.natDegree : ℝ) ^ f.natDegree *
        (f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * f.natDegree - 2) := by
  have hdeg : (f.map (Int.castRingHom ℂ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective f
  have hdiscr : (f.map (Int.castRingHom ℂ)).discr = (f.discr : ℂ) := by
    simpa using discr_map_of_natDegree_eq (Int.castRingHom ℂ) hdeg
  have h := norm_discr_le_natDegree_pow_mul_mahlerMeasure_pow (f := f.map (Int.castRingHom ℂ))
    (hdeg ▸ hd)
  rwa [hdeg, hdiscr, Complex.norm_intCast] at h

/-- **Mahler–Landau discriminant supremum-norm inequality.** Every integer polynomial
$f \in \mathbb{Z}[X]$ of positive degree $d = \deg(f) \ge 1$ satisfies
$|\mathrm{disc}(f)| \le d^d (d + 1)^{d - 1} \|f\|_\infty^{2 d - 2}$. -/
theorem abs_discr_le_natDegree_pow_mul_supNorm_pow {f : ℤ[X]} (hd : 1 ≤ f.natDegree) :
    |(f.discr : ℝ)| ≤
      (f.natDegree : ℝ) ^ f.natDegree * (f.natDegree + 1 : ℝ) ^ (f.natDegree - 1) *
        f.supNorm ^ (2 * f.natDegree - 2) := by
  set fC : ℂ[X] := f.map (Int.castRingHom ℂ)
  have hdeg : fC.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective f
  have hlandau : fC.mahlerMeasure ≤ Real.sqrt (f.natDegree + 1) * f.supNorm := by
    simpa [fC, hdeg] using fC.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
  have hexp : 2 * f.natDegree - 2 = 2 * (f.natDegree - 1) := by omega
  calc |(f.discr : ℝ)|
      ≤ (f.natDegree : ℝ) ^ f.natDegree * fC.mahlerMeasure ^ (2 * f.natDegree - 2) :=
        abs_discr_le_natDegree_pow_mul_mahlerMeasure_pow hd
    _ ≤ (f.natDegree : ℝ) ^ f.natDegree *
          (Real.sqrt (f.natDegree + 1) * f.supNorm) ^ (2 * f.natDegree - 2) := by
        gcongr
        exact fC.mahlerMeasure_nonneg
    _ = (f.natDegree : ℝ) ^ f.natDegree * (f.natDegree + 1 : ℝ) ^ (f.natDegree - 1) *
          f.supNorm ^ (2 * f.natDegree - 2) := by
        rw [mul_pow, hexp, pow_mul, Real.sq_sqrt (by positivity)]
        ring

end PaperLib.Polynomial

/-! ### Mahler's Discriminant Bound for Minimal Polynomials of Algebraic Numbers -/

namespace PaperLib

section AlgebraicNumbers

open TauCeti (mahlerMeasure mahlerMeasure_eq_absMulHeight₁_pow primitiveMinpoly
  natDegree_primitiveMinpoly mahlerMeasure_def primitiveMinpoly_eq_minpoly_int)

variable {F : Type*} [Field F] [CharZero F]

/-- Relating the $(2 d - 2)$-th power of the Mahler measure $M(\alpha)$ of an element $\alpha$ of
a characteristic-zero field to the $2 d (d - 1)$-th power of its absolute multiplicative Weil height
$H(\alpha)$, where $d = \deg(\mu_{\mathbb{Q}, \alpha})$ (including transcendental $\alpha$, where
$d = 0$ and both sides equal $1$). -/
theorem mahlerMeasure_pow_two_mul_sub_two_eq_absMulHeight₁_pow (α : F) :
    mahlerMeasure α ^ (2 * (minpoly ℚ α).natDegree - 2) =
      absMulHeight₁ α ^ (2 * (minpoly ℚ α).natDegree * ((minpoly ℚ α).natDegree - 1)) := by
  rcases Nat.eq_zero_or_pos (minpoly ℚ α).natDegree with hd0 | hd
  · simp [hd0]
  · have hexp : (minpoly ℚ α).natDegree * (2 * (minpoly ℚ α).natDegree - 2) =
        2 * (minpoly ℚ α).natDegree * ((minpoly ℚ α).natDegree - 1) := by
      rw [show 2 * (minpoly ℚ α).natDegree - 2 = 2 * ((minpoly ℚ α).natDegree - 1) by omega]; ring
    rw [mahlerMeasure_eq_absMulHeight₁_pow, ← pow_mul, hexp]

/-- **Mahler's discriminant bound for primitive minimal polynomials.** For an algebraic element
$\alpha$ over $\mathbb{Q}$ in a field $F$ of characteristic zero with rational degree
$d = [\mathbb{Q}(\alpha) : \mathbb{Q}] \ge 1$ and primitive minimal polynomial
$F_\alpha \in \mathbb{Z}[X]$, one has $|\mathrm{disc}(F_\alpha)| \le d^d M(\alpha)^{2 d - 2}$. -/
theorem abs_discr_primitiveMinpoly_le_mahlerMeasure {α : F} (hα : IsAlgebraic ℚ α) :
    |((primitiveMinpoly α).discr : ℝ)| ≤
      ((minpoly ℚ α).natDegree : ℝ) ^ (minpoly ℚ α).natDegree *
        mahlerMeasure α ^ (2 * (minpoly ℚ α).natDegree - 2) := by
  have hd : 1 ≤ (primitiveMinpoly α).natDegree := by
    rw [natDegree_primitiveMinpoly]
    exact minpoly.natDegree_pos hα.isIntegral
  have h := PaperLib.Polynomial.abs_discr_le_natDegree_pow_mul_mahlerMeasure_pow hd
  rwa [natDegree_primitiveMinpoly, ← mahlerMeasure_def] at h

/-- **Mahler's discriminant–height bound for primitive minimal polynomials.** For an algebraic
element $\alpha$ over $\mathbb{Q}$ in a field $F$ of characteristic zero of degree
$d = [\mathbb{Q}(\alpha) : \mathbb{Q}] \ge 1$, the primitive minimal polynomial $F_\alpha$
satisfies $|\mathrm{disc}(F_\alpha)| \le d^d H(\alpha)^{2 d (d - 1)}$. -/
theorem abs_discr_primitiveMinpoly_le_absMulHeight₁ {α : F} (hα : IsAlgebraic ℚ α) :
    |((primitiveMinpoly α).discr : ℝ)| ≤
      ((minpoly ℚ α).natDegree : ℝ) ^ (minpoly ℚ α).natDegree *
        absMulHeight₁ α ^ (2 * (minpoly ℚ α).natDegree * ((minpoly ℚ α).natDegree - 1)) := by
  rw [← mahlerMeasure_pow_two_mul_sub_two_eq_absMulHeight₁_pow]
  exact abs_discr_primitiveMinpoly_le_mahlerMeasure hα

/-- **Mahler's discriminant–measure bound for algebraic integers.** For an element $\alpha \in F$
integral over $\mathbb{Z}$ of degree $d = [\mathbb{Q}(\alpha) : \mathbb{Q}] \ge 1$, its monic
integer minimal polynomial $\mu_{\mathbb{Z}, \alpha}$ satisfies
$|\mathrm{disc}(\mu_{\mathbb{Z}, \alpha})| \le d^d M(\alpha)^{2 d - 2}$. -/
theorem abs_discr_minpoly_int_le_mahlerMeasure {α : F} (hα : IsIntegral ℤ α) :
    |((minpoly ℤ α).discr : ℝ)| ≤
      ((minpoly ℚ α).natDegree : ℝ) ^ (minpoly ℚ α).natDegree *
        mahlerMeasure α ^ (2 * (minpoly ℚ α).natDegree - 2) := by
  rw [← primitiveMinpoly_eq_minpoly_int hα]
  exact abs_discr_primitiveMinpoly_le_mahlerMeasure (hα.tower_top (A := ℚ)).isAlgebraic

/-- **Mahler's discriminant–height bound for algebraic integers.** For an element $\alpha \in F$
integral over $\mathbb{Z}$ of degree $d = [\mathbb{Q}(\alpha) : \mathbb{Q}] \ge 1$, its monic
integer minimal polynomial $\mu_{\mathbb{Z}, \alpha}$ satisfies
$|\mathrm{disc}(\mu_{\mathbb{Z}, \alpha})| \le d^d H(\alpha)^{2 d (d - 1)}$. -/
theorem abs_discr_minpoly_int_le_absMulHeight₁ {α : F} (hα : IsIntegral ℤ α) :
    |((minpoly ℤ α).discr : ℝ)| ≤
      ((minpoly ℚ α).natDegree : ℝ) ^ (minpoly ℚ α).natDegree *
        absMulHeight₁ α ^ (2 * (minpoly ℚ α).natDegree * ((minpoly ℚ α).natDegree - 1)) := by
  rw [← mahlerMeasure_pow_two_mul_sub_two_eq_absMulHeight₁_pow]
  exact abs_discr_minpoly_int_le_mahlerMeasure hα

end AlgebraicNumbers

end PaperLib

/-! ### Silverman's Generator Height Lower Bounds from Field Discriminants -/

namespace PaperLib.NumberField.IntegralPrimitiveElement

section Silverman

open TauCeti.NumberField (IntegralPrimitiveElement)

variable {K : Type*} [Field K] [NumberField K]

/-- The rational minimal polynomial of an integral primitive element $\theta \in \mathcal{O}_K$ has
degree equal to $[K : \mathbb{Q}]$. -/
theorem natDegree_minpoly_rat (θ : IntegralPrimitiveElement K) :
    (minpoly ℚ (θ.val : K)).natDegree = finrank ℚ K :=
  (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ.val : K)).mp
    ((IntermediateField.adjoin_eq_top_iff_of_isAlgebraic fun x _ ↦
      IsAlgebraic.of_finite ℚ x).mpr θ.property)

/-- Absolute-value form of the index–discriminant identity over $\mathbb{R}$: for an integral
primitive element $\theta \in \mathcal{O}_K$ of index $m = [\mathcal{O}_K : \mathbb{Z}[\theta]]$,
one has $m^2 |d_K| = |\mathrm{disc}(\mu_{\mathbb{Z}, \theta})|$. -/
theorem index_sq_mul_abs_discr (θ : IntegralPrimitiveElement K) :
    (θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| = |((minpoly ℤ θ.val).discr : ℝ)| := by
  have h := congrArg (fun z : ℤ ↦ |(z : ℝ)|) θ.discr_minpoly_eq_index_sq_mul_discr
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul,
    abs_of_nonneg (sq_nonneg (θ.index : ℝ))] using h.symm

/-- **Index-refined Mahler discriminant–measure bound.** For an integral primitive element
$\theta \in \mathcal{O}_K$ of a number field $K$ of degree $d = [K : \mathbb{Q}]$, one has
$[\mathcal{O}_K : \mathbb{Z}[\theta]]^2 |d_K| \le d^d M(\theta)^{2 d - 2}$. -/
theorem index_sq_mul_abs_discr_le_mahlerMeasure (θ : IntegralPrimitiveElement K) :
    (θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| ≤
      (finrank ℚ K : ℝ) ^ finrank ℚ K *
        TauCeti.mahlerMeasure (θ.val : K) ^ (2 * finrank ℚ K - 2) := by
  rw [index_sq_mul_abs_discr θ, ← RingOfIntegers.minpoly_coe θ.val, ← natDegree_minpoly_rat θ]
  exact PaperLib.abs_discr_minpoly_int_le_mahlerMeasure θ.val.isIntegral_coe

/-- **Index-refined Silverman discriminant–height bound.** For an integral primitive element
$\theta \in \mathcal{O}_K$ of a number field $K$ of degree $d = [K : \mathbb{Q}]$, one has
$[\mathcal{O}_K : \mathbb{Z}[\theta]]^2 |d_K| \le d^d H(\theta)^{2 d (d - 1)}$. -/
theorem index_sq_mul_abs_discr_le_absMulHeight₁ (θ : IntegralPrimitiveElement K) :
    (θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| ≤
      (finrank ℚ K : ℝ) ^ finrank ℚ K *
        absMulHeight₁ (θ.val : K) ^ (2 * finrank ℚ K * (finrank ℚ K - 1)) := by
  rw [← natDegree_minpoly_rat θ,
    ← PaperLib.mahlerMeasure_pow_two_mul_sub_two_eq_absMulHeight₁_pow (θ.val : K),
    natDegree_minpoly_rat θ]
  exact index_sq_mul_abs_discr_le_mahlerMeasure θ

/-- Discriminant–Mahler bound $|d_K| \le d^d M(\theta)^{2 d - 2}$ for any integral primitive element
$\theta \in \mathcal{O}_K$ of a number field $K$ of degree $d = [K : \mathbb{Q}]$. -/
theorem abs_discr_le_mahlerMeasure (θ : IntegralPrimitiveElement K) :
    |(NumberField.discr K : ℝ)| ≤
      (finrank ℚ K : ℝ) ^ finrank ℚ K *
        TauCeti.mahlerMeasure (θ.val : K) ^ (2 * finrank ℚ K - 2) := by
  have h1 : (1 : ℝ) ≤ (θ.index : ℝ) ^ 2 := by
    have hpos : (1 : ℝ) ≤ (θ.index : ℝ) := by exact_mod_cast θ.index_pos
    nlinarith
  exact (le_mul_of_one_le_left (abs_nonneg _) h1).trans
    (index_sq_mul_abs_discr_le_mahlerMeasure θ)

/-- Discriminant–height bound $|d_K| \le d^d H(\theta)^{2 d (d - 1)}$ for any integral primitive
element $\theta \in \mathcal{O}_K$ of a number field $K$ of degree $d = [K : \mathbb{Q}]$. -/
theorem abs_discr_le_absMulHeight₁ (θ : IntegralPrimitiveElement K) :
    |(NumberField.discr K : ℝ)| ≤
      (finrank ℚ K : ℝ) ^ finrank ℚ K *
        absMulHeight₁ (θ.val : K) ^ (2 * finrank ℚ K * (finrank ℚ K - 1)) := by
  have h1 : (1 : ℝ) ≤ (θ.index : ℝ) ^ 2 := by
    have hpos : (1 : ℝ) ≤ (θ.index : ℝ) := by exact_mod_cast θ.index_pos
    nlinarith
  exact (le_mul_of_one_le_left (abs_nonneg _) h1).trans
    (index_sq_mul_abs_discr_le_absMulHeight₁ θ)

/-- **House discriminant bound.** For any integral primitive element $\theta \in \mathcal{O}_K$ of a
number field $K$ of degree $d = [K : \mathbb{Q}]$, one has
$|d_K| \le d^d (2 \cdot \mathrm{house}(\theta))^{2 d (d - 1)}$. -/
theorem abs_discr_le_two_mul_house_pow (θ : IntegralPrimitiveElement K) :
    |(NumberField.discr K : ℝ)| ≤
      (finrank ℚ K : ℝ) ^ finrank ℚ K *
        (2 * NumberField.house (θ.val : K)) ^ (2 * finrank ℚ K * (finrank ℚ K - 1)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := K))) with hd1 | hd2
  · rw [← hd1, NumberField.discr_eq_one_of_finrank_eq_one hd1.symm]; norm_num
  · have hθ0 : (θ.val : K) ≠ 0 := by
      intro h0
      have hdeg := natDegree_minpoly_rat θ
      rw [h0, minpoly.zero, natDegree_X] at hdeg; omega
    have h1 : 1 ≤ NumberField.house (θ.val : K) :=
      NumberField.one_le_house_of_isIntegral θ.val.isIntegral_coe hθ0
    have hlc : (TauCeti.primitiveMinpoly (θ.val : K)).leadingCoeff = 1 := by
      rw [TauCeti.primitiveMinpoly_eq_minpoly_int θ.val.isIntegral_coe]
      exact (minpoly.monic θ.val.isIntegral_coe).leadingCoeff
    have hmahler : TauCeti.mahlerMeasure (θ.val : K) ≤
        (2 * NumberField.house (θ.val : K)) ^ finrank ℚ K := by
      calc TauCeti.mahlerMeasure (θ.val : K)
          ≤ (TauCeti.primitiveMinpoly (θ.val : K)).leadingCoeff *
              max 1 (TauCeti.house (θ.val : K)) ^ (minpoly ℚ (θ.val : K)).natDegree :=
            TauCeti.mahlerMeasure_le_leadingCoeff_mul_max_one_house_pow (θ.val : K)
        _ = NumberField.house (θ.val : K) ^ finrank ℚ K := by
            rw [hlc, Int.cast_one, one_mul, TauCeti.house_eq_numberField_house,
              max_eq_right h1, natDegree_minpoly_rat θ]
        _ ≤ (2 * NumberField.house (θ.val : K)) ^ finrank ℚ K := by gcongr; linarith
    have hexp : finrank ℚ K * (2 * finrank ℚ K - 2) = 2 * finrank ℚ K * (finrank ℚ K - 1) := by
      rw [show 2 * finrank ℚ K - 2 = 2 * (finrank ℚ K - 1) by omega]; ring
    calc |(NumberField.discr K : ℝ)|
        ≤ (finrank ℚ K : ℝ) ^ finrank ℚ K *
            TauCeti.mahlerMeasure (θ.val : K) ^ (2 * finrank ℚ K - 2) :=
          abs_discr_le_mahlerMeasure θ
      _ ≤ (finrank ℚ K : ℝ) ^ finrank ℚ K *
            ((2 * NumberField.house (θ.val : K)) ^ finrank ℚ K) ^ (2 * finrank ℚ K - 2) := by
          gcongr; exact zero_le_one.trans (TauCeti.one_le_mahlerMeasure _)
      _ = (finrank ℚ K : ℝ) ^ finrank ℚ K *
            (2 * NumberField.house (θ.val : K)) ^ (2 * finrank ℚ K * (finrank ℚ K - 1)) := by
          rw [← pow_mul, hexp]

/-- **Silverman's multiplicative Weil height lower bound.** In any number field $K$ of degree
$d = [K : \mathbb{Q}] \ge 2$, every integral primitive element $\theta \in \mathcal{O}_K$ of index
$m = [\mathcal{O}_K : \mathbb{Z}[\theta]]$ satisfies
$(m^2 |d_K| / d^d)^{1 / (2 d (d - 1))} \le H(\theta)$. -/
theorem rpow_div_le_absMulHeight₁ (θ : IntegralPrimitiveElement K) (hd : 2 ≤ finrank ℚ K) :
    ((θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| /
        (finrank ℚ K : ℝ) ^ finrank ℚ K) ^
      (1 / (2 * (finrank ℚ K : ℝ) * (finrank ℚ K - 1))) ≤
      absMulHeight₁ (θ.val : K) := by
  set d := finrank ℚ K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hexp_nat_pos : 0 < 2 * d * (d - 1) := by
    have : 1 ≤ d - 1 := by omega
    positivity
  have hexp_eq : ((2 * d * (d - 1) : ℕ) : ℝ) = 2 * (d : ℝ) * ((d : ℝ) - 1) := by
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    push_cast [hd1]; ring
  have hdiv_le : (θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| / (d : ℝ) ^ d ≤
      absMulHeight₁ (θ.val : K) ^ (2 * d * (d - 1)) := by
    rw [div_le_iff₀ (pow_pos hd_pos d), mul_comm (absMulHeight₁ _ ^ _)]
    exact index_sq_mul_abs_discr_le_absMulHeight₁ θ
  have hH_nonneg : 0 ≤ absMulHeight₁ (θ.val : K) :=
    zero_le_one.trans (one_le_absMulHeight₁ _)
  have hexp_pos : (0 : ℝ) < 2 * (d : ℝ) * ((d : ℝ) - 1) := by
    rw [← hexp_eq]; exact_mod_cast hexp_nat_pos
  calc ((θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| / (d : ℝ) ^ d) ^
          (1 / (2 * (d : ℝ) * ((d : ℝ) - 1)))
      ≤ (absMulHeight₁ (θ.val : K) ^ (2 * d * (d - 1))) ^
          (1 / (2 * (d : ℝ) * ((d : ℝ) - 1))) :=
        Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
    _ = absMulHeight₁ (θ.val : K) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hH_nonneg, hexp_eq, one_div,
          mul_inv_cancel₀ hexp_pos.ne', Real.rpow_one]

/-- **Silverman's absolute logarithmic Weil height lower bound.** In any number field $K$ of degree
$d = [K : \mathbb{Q}] \ge 2$, every integral primitive element $\theta \in \mathcal{O}_K$ of index
$m = [\mathcal{O}_K : \mathbb{Z}[\theta]]$ satisfies
$\frac{\log(m^2 |d_K|) - d \log d}{2 d (d - 1)} \le h(\theta)$. -/
theorem log_index_sq_mul_abs_discr_sub_le_absLogHeight₁ (θ : IntegralPrimitiveElement K)
    (hd : 2 ≤ finrank ℚ K) :
    (Real.log ((θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)|) -
        finrank ℚ K * Real.log (finrank ℚ K)) /
      (2 * finrank ℚ K * (finrank ℚ K - 1)) ≤
      absLogHeight₁ (θ.val : K) := by
  set d := finrank ℚ K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (θ.index : ℝ) := by exact_mod_cast θ.index_pos
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hnum_pos : 0 < (θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| := by positivity
  have hpow := rpow_div_le_absMulHeight₁ θ hd
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hnum_pos (pow_pos hd_pos d)) _) hpow
  rw [Real.log_rpow (div_pos hnum_pos (pow_pos hd_pos d)),
    Real.log_div hnum_pos.ne' (pow_pos hd_pos d).ne', Real.log_pow] at hlog
  simpa [absLogHeight₁, div_eq_inv_mul, mul_comm] using hlog

/-- **Silverman's relative logarithmic Weil height lower bound.** In any number field $K$ of degree
$d = [K : \mathbb{Q}] \ge 2$, every integral primitive element $\theta \in \mathcal{O}_K$ satisfies
$\frac{\log|d_K| - d \log d}{2(d - 1)} \le h_K(\theta)$. -/
theorem log_abs_discr_sub_le_logHeight₁ (θ : IntegralPrimitiveElement K)
    (hd : 2 ≤ finrank ℚ K) :
    (Real.log |(NumberField.discr K : ℝ)| - finrank ℚ K * Real.log (finrank ℚ K)) /
        (2 * (finrank ℚ K - 1)) ≤
      logHeight₁ (θ.val : K) := by
  set d := finrank ℚ K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (θ.index : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (θ.index : ℝ) := by exact_mod_cast θ.index_pos
    nlinarith
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hlog_m : Real.log |(NumberField.discr K : ℝ)| ≤
      Real.log ((θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)|) :=
    Real.log_le_log hdiscr_pos (le_mul_of_one_le_left hdiscr_pos.le hm1)
  have hd2_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < 2 * ((d : ℝ) - 1) := by linarith
  have hden_pos : (0 : ℝ) < 2 * (d : ℝ) * ((d : ℝ) - 1) := by
    rw [show 2 * (d : ℝ) * ((d : ℝ) - 1) = (d : ℝ) * (2 * ((d : ℝ) - 1)) by ring]
    exact mul_pos hd_pos hd1_pos
  have h1 := log_index_sq_mul_abs_discr_sub_le_absLogHeight₁ θ hd
  rw [absLogHeight₁_eq_div] at h1
  have h2 : (Real.log |(NumberField.discr K : ℝ)| - d * Real.log d) /
        (2 * (d : ℝ) * ((d : ℝ) - 1)) ≤
      logHeight₁ (θ.val : K) / (d : ℝ) :=
    (div_le_div_of_nonneg_right (sub_le_sub_right hlog_m _) hden_pos.le).trans h1
  rw [div_le_div_iff₀ hden_pos hd_pos] at h2
  rw [div_le_iff₀ hd1_pos]
  nlinarith

/-- Whenever $d = [K : \mathbb{Q}] \ge 2$ and $|d_K| > d^d$, every integral primitive element
$\theta \in \mathcal{O}_K$ satisfies $h(\theta) > 0$ from the field discriminant alone. -/
theorem absLogHeight₁_pos_of_pow_lt_abs_discr (θ : IntegralPrimitiveElement K)
    (hd : 2 ≤ finrank ℚ K)
    (hgt : (finrank ℚ K : ℝ) ^ finrank ℚ K < |(NumberField.discr K : ℝ)|) :
    0 < absLogHeight₁ (θ.val : K) := by
  set d := finrank ℚ K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (θ.index : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (θ.index : ℝ) := by exact_mod_cast θ.index_pos
    nlinarith
  have hlt : (d : ℝ) ^ d < (θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| :=
    hgt.trans_le (le_mul_of_one_le_left (abs_nonneg _) hm1)
  have hlog : (d : ℝ) * Real.log d <
      Real.log ((θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)|) := by
    rw [← Real.log_pow]; exact Real.log_lt_log (pow_pos hd_pos d) hlt
  have hd2_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_pos : (0 : ℝ) < 2 * (d : ℝ) * ((d : ℝ) - 1) := by
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity
  exact (div_pos (sub_pos.mpr hlog) hden_pos).trans_le
    (log_index_sq_mul_abs_discr_sub_le_absLogHeight₁ θ hd)

/-- Quadratic specialization ($[K : \mathbb{Q}] = 2$) of Silverman's multiplicative Weil height
lower bound: $(|d_K| / 4)^{1/4} \le H(\theta)$ for every integral primitive element
$\theta \in \mathcal{O}_K$. -/
theorem rpow_abs_discr_div_four_le_absMulHeight₁ (θ : IntegralPrimitiveElement K)
    (hd : finrank ℚ K = 2) :
    (|(NumberField.discr K : ℝ)| / 4) ^ (1 / 4 : ℝ) ≤ absMulHeight₁ (θ.val : K) := by
  have hm1 : (1 : ℝ) ≤ (θ.index : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (θ.index : ℝ) := by exact_mod_cast θ.index_pos
    nlinarith
  calc (|(NumberField.discr K : ℝ)| / 4) ^ (1 / 4 : ℝ)
      ≤ ((θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| / 4) ^ (1 / 4 : ℝ) := by
        gcongr; exact le_mul_of_one_le_left (abs_nonneg _) hm1
    _ = ((θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| /
          (finrank ℚ K : ℝ) ^ finrank ℚ K) ^
        (1 / (2 * (finrank ℚ K : ℝ) * (finrank ℚ K - 1))) := by rw [hd]; norm_num
    _ ≤ absMulHeight₁ (θ.val : K) := rpow_div_le_absMulHeight₁ θ (by omega)

/-- Quadratic specialization ($[K : \mathbb{Q}] = 2$) of Silverman's absolute logarithmic Weil
height lower bound: $\frac{1}{4} \log(|d_K| / 4) \le h(\theta)$ for every integral primitive
element $\theta \in \mathcal{O}_K$. -/
theorem log_abs_discr_div_four_le_absLogHeight₁ (θ : IntegralPrimitiveElement K)
    (hd : finrank ℚ K = 2) :
    Real.log (|(NumberField.discr K : ℝ)| / 4) / 4 ≤ absLogHeight₁ (θ.val : K) := by
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hpos : 0 < |(NumberField.discr K : ℝ)| / 4 := div_pos hdiscr_pos (by norm_num)
  have h := Real.log_le_log (Real.rpow_pos_of_pos hpos _)
    (rpow_abs_discr_div_four_le_absMulHeight₁ θ hd)
  rw [Real.log_rpow hpos] at h
  simpa [absLogHeight₁, div_eq_inv_mul, mul_comm] using h

end Silverman

end PaperLib.NumberField.IntegralPrimitiveElement

/-! ### Root Discriminants, Minkowski Lower Bounds, and Tower Monotonicity -/

namespace PaperLib.NumberField

/-- **Minkowski root-discriminant lower bound.** For integers $d \ge 1$ and $s \ge 0$,
$B_{\mathrm{rd}}(d, s) := d^2 / \bigl((4 / \pi)^{2 s / d} (d!)^{2 / d}\bigr)$. -/
noncomputable def minkowskiRootDiscrBound (d s : ℕ) : ℝ :=
  (d : ℝ) ^ 2 / ((4 / Real.pi) ^ (2 * (s : ℝ) / d) * (d.factorial : ℝ) ^ (2 / (d : ℝ)))

/-- Defining formula for `PaperLib.NumberField.minkowskiRootDiscrBound`. -/
theorem minkowskiRootDiscrBound_def (d s : ℕ) :
    minkowskiRootDiscrBound d s =
      (d : ℝ) ^ 2 / ((4 / Real.pi) ^ (2 * (s : ℝ) / d) * (d.factorial : ℝ) ^ (2 / (d : ℝ))) := by
  rw [minkowskiRootDiscrBound]

/-- At degree $d = 1$ with $s = 0$ complex places, the Minkowski root-discriminant lower bound
evaluates to $1$. -/
@[simp]
theorem minkowskiRootDiscrBound_one_zero : minkowskiRootDiscrBound 1 0 = 1 := by
  simp [minkowskiRootDiscrBound_def]

/-- For every positive degree $d \ge 1$ and $s \in \mathbb{N}$, the Minkowski root-discriminant
bound $B_{\mathrm{rd}}(d, s)$ is strictly positive. -/
theorem minkowskiRootDiscrBound_pos {d : ℕ} (hd : 1 ≤ d) (s : ℕ) :
    0 < minkowskiRootDiscrBound d s := by
  rw [minkowskiRootDiscrBound_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpi : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hfact : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast d.factorial_pos
  positivity

section RootDiscrProps

variable (K : Type*) [Field K] [NumberField K]

/-- **Exact Minkowski root-discriminant lower bound.** For any number field $K$ of degree
$d = [K : \mathbb{Q}]$ with $r_2$ complex places, one has
$B_{\mathrm{rd}}(d, r_2) \le \mathrm{rd}_K$. -/
theorem minkowskiRootDiscrBound_le_rootDiscr :
    minkowskiRootDiscrBound (finrank ℚ K) (InfinitePlace.nrComplexPlaces K) ≤ rootDiscr K := by
  rw [minkowskiRootDiscrBound_def]
  exact minkowski_bound_le_rootDiscr K

end RootDiscrProps

section Tower

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **Root-discriminant tower identity.** For any extension $L / K$ of algebraic number fields,
$\mathrm{rd}_L = \mathrm{rd}_K \cdot
\mathrm{N}_{K/\mathbb{Q}}(\mathfrak{d}_{L/K})^{1 / [L : \mathbb{Q}]}$. -/
theorem rootDiscr_eq_mul_rpow_relDiscr :
    rootDiscr L =
      rootDiscr K *
        (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) : ℝ) ^ (1 / (finrank ℚ L : ℝ)) := by
  rw [rootDiscr_eq_mul_relRootDiscr K L, relRootDiscr_def, one_div]

end Tower

/-- Trivial-extension witness for the unramified root-discriminant equality criterion: for every
number field $K$, $\mathfrak{d}_{K/K} = \mathcal{O}_K$ and $\mathrm{rd}_K = \mathrm{rd}_K$. -/
theorem rootDiscr_eq_and_relDiscr_self (K : Type*) [Field K] [NumberField K] :
    TauCeti.relDiscr (𝓞 K) (𝓞 K) = ⊤ ∧ rootDiscr K = rootDiscr K :=
  ⟨TauCeti.relDiscr_self, rfl⟩

end PaperLib.NumberField

/-! ### Sharpness and Comparison Witnesses on $\mathbb{Q}$ and $\mathbb{Q}(\sqrt{5})$ -/

namespace PaperLib.NumberField.Sqrt5

section Witnesses

open TauCeti.NumberField (IntegralPrimitiveElement)
open TauCeti.NumberField.Sqrt5

private lemma mahlerMeasure_X_sq_sub_X_sub_one :
    ((X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure = Real.goldenRatio := by
  have hroots := TauCeti.aroots_X_sq_sub_X_sub_one
  rw [aroots_def, algebraMap_int_eq] at hroots
  have hlead : ((X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).leadingCoeff = 1 :=
    ((by monicity! : (X ^ 2 - X - 1 : ℤ[X]).Monic).map _).leadingCoeff
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hlead, hroots]
  have hψ : ‖(Real.goldenConj : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨Real.neg_one_lt_goldenConj.le, Real.goldenConj_neg.le.trans zero_le_one⟩
  have hφ : ‖(Real.goldenRatio : ℂ)‖ = Real.goldenRatio := by
    rw [Complex.norm_real, Real.norm_of_nonneg Real.goldenRatio_pos.le]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, hφ, max_eq_right Real.one_lt_goldenRatio.le,
    max_eq_left hψ, norm_one, one_mul, mul_one]

private lemma minpoly_int_goldenRatio : minpoly ℤ Real.goldenRatio = X ^ 2 - X - 1 := by
  have hP : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
  have haeval : aeval Real.goldenRatio (X ^ 2 - X - 1 : ℤ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]; linear_combination Real.goldenRatio_sq
  have hint : IsIntegral ℤ Real.goldenRatio := ⟨X ^ 2 - X - 1, hP, haeval⟩
  have hdeg : (X ^ 2 - X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hirr : Real.goldenRatio ∉ (algebraMap ℤ ℝ).range := by
    rintro ⟨n, hn⟩; exact Real.goldenRatio_irrational.ne_int n (by simpa using hn.symm)
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hP
    (minpoly.isIntegrallyClosed_dvd hint haeval) ?_).symm
  rw [hdeg]; exact (minpoly.two_le_natDegree_iff hint).mpr hirr

/-- For a root $\theta \in \mathcal{O}_K$ of $X^2 - X - 1$ in a characteristic-zero field $K$, its
Mahler measure $M(\theta)$ equals the golden ratio $\varphi = (1 + \sqrt{5}) / 2$. -/
theorem mahlerMeasure_eq_goldenRatio {K : Type*} [Field K] [CharZero K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) :
    TauCeti.mahlerMeasure (θ : K) = Real.goldenRatio := by
  rw [TauCeti.mahlerMeasure_def, TauCeti.primitiveMinpoly_eq_minpoly_int θ.isIntegral_coe,
    RingOfIntegers.minpoly_coe, hmin, mahlerMeasure_X_sq_sub_X_sub_one]

section NumberFieldWitnesses

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- On $K = \mathbb{Q}(\sqrt{5})$ presented by a root $\theta \in \mathcal{O}_K$ of $X^2 - X - 1$,
the index-refined discriminant product $m^2 |d_K|$ equals $5$, while Mahler's upper bound
$d^d M(\theta)^{2 d - 2} = 4 \varphi^2$ evaluates to $6 + 2 \sqrt{5} > 5$. -/
theorem mahler_bound_eq_six_add_two_sqrt_five (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    let ϑ : IntegralPrimitiveElement K := ⟨θ, hgen⟩
    (ϑ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| = 5 ∧
      (finrank ℚ K : ℝ) ^ finrank ℚ K *
          TauCeti.mahlerMeasure (θ : K) ^ (2 * finrank ℚ K - 2) =
        6 + 2 * Real.sqrt 5 ∧
      (5 : ℝ) < 6 + 2 * Real.sqrt 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [index_eq_one hmin hgen, discr_eq_five hmin hgen]; norm_num
  · rw [finrank_eq_two hmin hgen, mahlerMeasure_eq_goldenRatio hmin]
    calc (2 : ℝ) ^ 2 * Real.goldenRatio ^ (2 * 2 - 2)
        = 4 * Real.goldenRatio ^ 2 := by norm_num
      _ = 4 * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
      _ = 6 + 2 * Real.sqrt 5 := by rw [Real.goldenRatio]; ring
  · linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]

/-- The root discriminant of $\mathbb{Q}(\sqrt{5})$ is $\sqrt{5}$. -/
theorem rootDiscr_eq_sqrt_five (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    rootDiscr K = Real.sqrt 5 := by
  rw [rootDiscr_def, discr_eq_five hmin hgen, finrank_eq_two hmin hgen, Real.sqrt_eq_rpow]
  norm_num

end NumberFieldWitnesses

/-- **Concrete $\mathbb{Q}(\sqrt{5})$ non-vacuity and ramification witness.** Realizing
$K = \mathbb{Q}(\varphi) \subseteq \mathbb{R}$ via the golden ratio $\varphi = (1 + \sqrt{5})/2$
produces an algebraic number field $K$ of degree $2$ and discriminant $5 > 2^2$ with an integral
primitive element $\theta$ of minimal polynomial $X^2 - X - 1$, index $1$, Mahler measure
$\varphi$, positive logarithmic height $h(\theta) > 0$, and strictly larger root discriminant
$\mathrm{rd}_{\mathbb{Q}} = 1 < \sqrt{5} = \mathrm{rd}_K$ (so $\mathfrak{d}_{K/\mathbb{Q}} \ne
\mathbb{Z}$). -/
private theorem exists_numberField_witness :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (θ : IntegralPrimitiveElement K),
      minpoly ℤ θ.val = X ^ 2 - X - 1 ∧
      finrank ℚ K = 2 ∧
      NumberField.discr K = 5 ∧
      θ.index = 1 ∧
      TauCeti.mahlerMeasure (θ.val : K) = Real.goldenRatio ∧
      0 < absLogHeight₁ (θ.val : K) ∧
      rootDiscr K = Real.sqrt 5 ∧
      rootDiscr ℚ < rootDiscr K ∧
      TauCeti.relDiscr (𝓞 ℚ) (𝓞 K) ≠ ⊤ := by
  have hint : IsIntegral ℤ Real.goldenRatio := ⟨X ^ 2 - X - 1, by monicity!, by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]; linear_combination Real.goldenRatio_sq⟩
  let K : IntermediateField ℚ ℝ := ℚ⟮Real.goldenRatio⟯
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint.tower_top
  have : NumberField K := {}
  let genK : K := IntermediateField.AdjoinSimple.gen ℚ Real.goldenRatio
  have hgenK_int : IsIntegral ℤ genK := by
    rwa [← isIntegral_algHom_iff ((IsScalarTower.toAlgHom ℚ K ℝ).restrictScalars ℤ)
      (algebraMap K ℝ).injective]
  let θ₀ : 𝓞 K := ⟨genK, hgenK_int⟩
  have hgen : Algebra.adjoin ℚ {(θ₀ : K)} = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic fun x _ ↦
      IsAlgebraic.of_finite ℚ x).mp (IntermediateField.adjoin_adjoinSimple_gen_eq_top _)
  let θ : IntegralPrimitiveElement K := ⟨θ₀, hgen⟩
  have hmin : minpoly ℤ θ.val = X ^ 2 - X - 1 := by
    have h2 : minpoly ℤ ((algebraMap K ℝ) genK) = minpoly ℤ genK :=
      minpoly.algHom_eq ((IsScalarTower.toAlgHom ℚ K ℝ).restrictScalars ℤ)
        (algebraMap K ℝ).injective genK
    rw [← RingOfIntegers.minpoly_coe θ.val]
    change minpoly ℤ genK = _
    rw [← h2, IntermediateField.AdjoinSimple.algebraMap_gen, minpoly_int_goldenRatio]
  have hd2 : finrank ℚ K = 2 := finrank_eq_two hmin hgen
  have hdiscr5 : NumberField.discr K = 5 := discr_eq_five hmin hgen
  have hrd : rootDiscr K = Real.sqrt 5 := rootDiscr_eq_sqrt_five hmin hgen
  have hrd_lt : rootDiscr ℚ < rootDiscr K := by
    rw [rootDiscr_rat, hrd]
    exact Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hram : TauCeti.relDiscr (𝓞 ℚ) (𝓞 K) ≠ ⊤ := fun htop ↦
    hrd_lt.ne' ((NumberField.rootDiscr_eq_iff_relDiscr_eq_top (K := ℚ) (L := K)).mpr htop)
  exact ⟨K, inferInstance, inferInstance, θ, hmin, hd2, hdiscr5, index_eq_one hmin hgen,
    mahlerMeasure_eq_goldenRatio hmin,
    PaperLib.NumberField.IntegralPrimitiveElement.absLogHeight₁_pos_of_pow_lt_abs_discr θ
      (by omega) (by rw [hd2, hdiscr5]; norm_num),
    hrd, hrd_lt, hram⟩

end Witnesses

end PaperLib.NumberField.Sqrt5

end
