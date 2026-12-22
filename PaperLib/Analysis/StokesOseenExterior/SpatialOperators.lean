module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Three-Dimensional Spatial Operators, Weak Hessians, Sobolev Norms, and General-$d$ Derivatives

This module provides 3D matrix/Hessian carriers and algebraic operators, weak spatial velocity
gradients and Hessians, classical differential operators, solenoidal compactly supported curl bump
fields, $W^{1,q}$ / $W^{-1,q}$ Sobolev norms, zero-mean compatibility, and general-$d$ Euclidean
partial and weak derivatives with non-degenerate positive and negative witnesses.

## Main declarations

* `MeasureTheory.HasComplexMultiIndexWeakDeriv.setIntegral_mul_eq`: complex weak-derivative
  integration-by-parts identity against real smooth compactly supported test functions.
* `TauCeti.PDE.Mat3C`, `TauCeti.PDE.Hess3C`, `TauCeti.PDE.gradCol`, `TauCeti.PDE.divOfGrad`,
  `TauCeti.PDE.laplacianOfHess`, `TauCeti.PDE.crossE1Vec3C`, `TauCeti.PDE.crossE1Euclid3`,
  `TauCeti.PDE.directionalConvect`, `TauCeti.PDE.rotationalDriftVal`: 3D tensor carriers and
  algebraic operators with `@[simp]` APIs, norm bounds, skew-symmetry, and continuity/measurability.
* `TauCeti.PDE.HasWeakSpatialGradVec`, `TauCeti.PDE.HasWeakSpatialHessVec`,
  `TauCeti.PDE.classicalGradVec3C`, `TauCeti.PDE.classicalHessVec3C`, `TauCeti.PDE.curlBumpVec3`,
  `TauCeti.PDE.divOfGrad_classicalGrad_curlBumpVec3`,
  `TauCeti.PDE.isSmoothCompactVec3TestOn_curlBumpVec3`,
  `TauCeti.PDE.hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn`,
  `TauCeti.PDE.memLp_of_isSmoothCompactVec3TestOn_lp`,
  `TauCeti.PDE.setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn`: 3D weak gradients
  and Hessians, solenoidal compactly supported test fields, and $L^q$ regularity.
* `TauCeti.PDE.sobolevW1qNormOn`, `TauCeti.PDE.negSobolevNormOn`, `TauCeti.PDE.IsZeroMeanOn`:
  first-order $W^{1,q}$ norm, dual $W^{-1,q}$ seminorm, and zero-mean compatibility predicate.
* `TauCeti.PDE.partialDerivEuc`, `TauCeti.PDE.multiIndexPartialDerivEuc`,
  `TauCeti.PDE.complexMultiIndexPartialDeriv`, `TauCeti.PDE.IsSmoothCompactSupportedEucOn`,
  `TauCeti.PDE.HasEuclideanMultiIndexWeakDeriv`, `TauCeti.PDE.HasEuclideanWeakHessScalar`:
  general-$d$ Euclidean partial derivatives, multi-index weak derivatives, and weak scalar Hessians
  with non-degenerate positive and negative witnesses.

## References

* Johannes Gründler, Moritz Maibaum, Philipp Petersen, *Certified and accurate computation of
  function space norms of deep neural networks*, arXiv:2603.06431 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

/-- Complex weak derivative integration-by-parts identity against a real test function
$\varphi \in C_c^\infty(\Omega; \mathbb{R})$. -/
theorem HasComplexMultiIndexWeakDeriv.setIntegral_mul_eq {Ω : Set Euclid3} {α : Fin 3 → ℕ}
    {u w : Euclid3 → ℂ} (h : HasComplexMultiIndexWeakDeriv Ω α u w)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Ω φ) :
    ∫ x in Ω, u x * (multiIndexPartialDeriv α φ x : ℂ) =
      (-1 : ℂ) ^ multiIndexAbs α * ∫ x in Ω, w x * (φ x : ℂ) := by
  have hdφ := hφ.multiIndexPartialDeriv α
  have hint {f g : Euclid3 → ℝ} (hf : LocallyIntegrableOn f Ω volume)
      (hg : IsSmoothCompactSupportedOn Ω g) :
      Integrable (fun x : Euclid3 ↦ ((f x * g x : ℝ) : ℂ)) (volume.restrict Ω) :=
    Complex.ofRealCLM.integrable_comp
      (hf.integrable_smul_right_of_hasCompactSupport
        hg.2.1.continuous.continuousOn hg.1 hg.2.2).integrableOn
  have hdu : (fun x ↦ u x * (multiIndexPartialDeriv α φ x : ℂ)) =
      fun x ↦ (((u x).re * multiIndexPartialDeriv α φ x : ℝ) : ℂ) +
        Complex.I * (((u x).im * multiIndexPartialDeriv α φ x : ℝ) : ℂ) := by
    ext x; apply Complex.ext <;> simp
  have hdw : (fun x ↦ w x * (φ x : ℂ)) =
      fun x ↦ (((w x).re * φ x : ℝ) : ℂ) + Complex.I * (((w x).im * φ x : ℝ) : ℂ) := by
    ext x; apply Complex.ext <;> simp
  have hcast (f : Euclid3 → ℝ) : (∫ x in Ω, (f x : ℂ)) = ((∫ x in Ω, f x : ℝ) : ℂ) :=
    integral_ofReal
  rw [hdu, hdw, integral_add (hint h.1.1 hdφ) ((hint h.2.1 hdφ).const_mul Complex.I),
    integral_add (hint h.1.2.1 hφ) ((hint h.2.2.1 hφ).const_mul Complex.I),
    integral_const_mul, integral_const_mul, hcast, hcast, hcast, hcast,
    h.1.2.2 φ hφ, h.2.2.2 φ hφ]
  push_cast; ring

end MeasureTheory

namespace TauCeti.PDE

/-! ### 3D Matrix/Hessian Carriers and Algebraic Operators -/

section SpatialAlgebra

open MeasureTheory
open scoped InnerProductSpace

/-- Complex $3 \times 3$ spatial velocity-gradient space $\mathbb{C}^{3 \times 3}$ with Frobenius
$\ell^2$ norm, where entry $(j, k)$ represents $\partial_{x_k} u_j$. -/
abbrev Mat3C : Type := EuclideanSpace ℂ (Fin 3 × Fin 3)
/-- Complex $3 \times 3 \times 3$ spatial velocity-Hessian space $\mathbb{C}^{3 \times 3 \times 3}$
with Euclidean $\ell^2$ norm, where entry $(j, k, l)$ represents
$\partial_{x_l}\partial_{x_k} u_j$. -/
abbrev Hess3C : Type := EuclideanSpace ℂ (Fin 3 × Fin 3 × Fin 3)

private lemma norm_sum_fin3_sq_le (f : Fin 3 → ℂ) :
    ‖∑ k : Fin 3, f k‖ ^ 2 ≤ 3 * ∑ k : Fin 3, ‖f k‖ ^ 2 := by
  calc ‖∑ k : Fin 3, f k‖ ^ 2
      ≤ (∑ k : Fin 3, ‖f k‖) ^ 2 := by gcongr; exact norm_sum_le Finset.univ f
    _ ≤ 3 * ∑ k : Fin 3, ‖f k‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖f k‖)

/-- Extract column $k$ ($\partial_{x_k} u \in \mathbb{C}^3$) from a gradient tensor
$Du \in \mathbb{C}^{3 \times 3}$. -/
noncomputable def gradCol (Du : Mat3C) (k : Fin 3) : Vec3C := WithLp.toLp 2 fun j ↦ Du (j, k)
/-- Definitional `WithLp.toLp 2` representation of `gradCol`. -/
lemma gradCol_def (Du : Mat3C) (k : Fin 3) :
    gradCol Du k = WithLp.toLp 2 fun j : Fin 3 ↦ Du (j, k) := rfl
/-- Coordinate evaluation of `gradCol Du k` at row $j$. -/
@[simp, grind =] lemma gradCol_apply (Du : Mat3C) (k j : Fin 3) : gradCol Du k j = Du (j, k) := rfl
/-- Column extraction of the zero gradient tensor vanishes. -/
@[simp] lemma gradCol_zero (k : Fin 3) : gradCol 0 k = 0 := by ext j; simp
/-- Additivity of `gradCol`. -/
@[simp] lemma gradCol_add (A B : Mat3C) (k : Fin 3) :
    gradCol (A + B) k = gradCol A k + gradCol B k := by ext j; simp
/-- Subtraction law for `gradCol`. -/
@[simp] lemma gradCol_sub (A B : Mat3C) (k : Fin 3) :
    gradCol (A - B) k = gradCol A k - gradCol B k := by ext j; simp
/-- Negation law for `gradCol`. -/
@[simp] lemma gradCol_neg (A : Mat3C) (k : Fin 3) : gradCol (-A) k = -gradCol A k := by ext j; simp
/-- Scalar homogeneity of `gradCol`. -/
@[simp] lemma gradCol_smul (c : ℂ) (A : Mat3C) (k : Fin 3) :
    gradCol (c • A) k = c • gradCol A k := by ext j; simp
/-- Norm bound $\|\partial_{x_k} u\| \le \|Du\|$. -/
theorem norm_gradCol_le (Du : Mat3C) (k : Fin 3) : ‖gradCol Du k‖ ≤ ‖Du‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun j _ ↦ by
    simpa [gradCol_apply] using Finset.single_le_sum (f := fun l : Fin 3 ↦ ‖Du (j, l)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
/-- Continuity of `gradCol · k`. -/
theorem continuous_gradCol (k : Fin 3) : Continuous (fun Du : Mat3C ↦ gradCol Du k) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (j, k))
/-- Measurability of `gradCol · k`. -/
theorem measurable_gradCol (k : Fin 3) : Measurable (fun Du : Mat3C ↦ gradCol Du k) :=
  (continuous_gradCol k).measurable

/-- Trace divergence $\mathrm{div}\,u = \sum_{k=0}^2 \partial_{x_k} u_k \in \mathbb{C}$. -/
noncomputable def divOfGrad (Du : Mat3C) : ℂ := ∑ k : Fin 3, Du (k, k)
/-- Definitional unfolding of `divOfGrad` as $\sum_{k=0}^2 Du_{k,k}$. -/
@[grind =] lemma divOfGrad_def (Du : Mat3C) : divOfGrad Du = ∑ k : Fin 3, Du (k, k) := rfl
/-- Trace divergence of the zero gradient tensor vanishes. -/
@[simp] lemma divOfGrad_zero : divOfGrad 0 = 0 := by simp [divOfGrad]
/-- Additivity of `divOfGrad`. -/
@[simp] lemma divOfGrad_add (A B : Mat3C) : divOfGrad (A + B) = divOfGrad A + divOfGrad B := by
  simp [divOfGrad, Finset.sum_add_distrib]
/-- Subtraction law for `divOfGrad`. -/
@[simp] lemma divOfGrad_sub (A B : Mat3C) : divOfGrad (A - B) = divOfGrad A - divOfGrad B := by
  simp [divOfGrad, Finset.sum_sub_distrib]
/-- Negation law for `divOfGrad`. -/
@[simp] lemma divOfGrad_neg (A : Mat3C) : divOfGrad (-A) = -divOfGrad A := by
  simp [divOfGrad, Finset.sum_neg_distrib]
/-- Scalar homogeneity of `divOfGrad`. -/
@[simp] lemma divOfGrad_smul (c : ℂ) (A : Mat3C) : divOfGrad (c • A) = c * divOfGrad A := by
  simp [divOfGrad, Finset.mul_sum]
/-- Frobenius Cauchy–Schwarz bound $\|\mathrm{div}\,u\| \le \sqrt{3}\,\|Du\|$. -/
theorem norm_divOfGrad_le (Du : Mat3C) : ‖divOfGrad Du‖ ≤ Real.sqrt 3 * ‖Du‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  refine (norm_sum_fin3_sq_le fun k ↦ Du (k, k)).trans ?_
  gcongr with k
  exact Finset.single_le_sum (f := fun l : Fin 3 ↦ ‖Du (k, l)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
/-- Continuity of `divOfGrad`. -/
theorem continuous_divOfGrad : Continuous divOfGrad :=
  continuous_finsetSum Finset.univ fun k _ ↦ PiLp.continuous_apply 2 _ (k, k)
/-- Measurability of `divOfGrad`. -/
theorem measurable_divOfGrad : Measurable divOfGrad := continuous_divOfGrad.measurable

/-- Vector Laplacian $\Delta u = (\sum_{k=0}^2 \partial_{x_k}^2 u_j)_{j=0}^2 \in \mathbb{C}^3$. -/
noncomputable def laplacianOfHess (D2u : Hess3C) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ ∑ k : Fin 3, D2u (j, k, k)
/-- Definitional `WithLp.toLp 2` representation of `laplacianOfHess`. -/
lemma laplacianOfHess_def (D2u : Hess3C) :
    laplacianOfHess D2u = WithLp.toLp 2 fun j : Fin 3 ↦ ∑ k : Fin 3, D2u (j, k, k) := rfl
/-- Coordinate evaluation of `laplacianOfHess` at component $j$. -/
@[simp, grind =] lemma laplacianOfHess_apply (D2u : Hess3C) (j : Fin 3) :
    laplacianOfHess D2u j = ∑ k : Fin 3, D2u (j, k, k) := rfl
/-- Vector Laplacian of the zero Hessian tensor vanishes. -/
@[simp] lemma laplacianOfHess_zero : laplacianOfHess 0 = 0 := by ext j; simp
/-- Additivity of `laplacianOfHess`. -/
@[simp] lemma laplacianOfHess_add (A B : Hess3C) :
    laplacianOfHess (A + B) = laplacianOfHess A + laplacianOfHess B := by
  ext j; simp [Finset.sum_add_distrib]
/-- Subtraction law for `laplacianOfHess`. -/
@[simp] lemma laplacianOfHess_sub (A B : Hess3C) :
    laplacianOfHess (A - B) = laplacianOfHess A - laplacianOfHess B := by
  ext j; simp [Finset.sum_sub_distrib]
/-- Negation law for `laplacianOfHess`. -/
@[simp] lemma laplacianOfHess_neg (A : Hess3C) : laplacianOfHess (-A) = -laplacianOfHess A := by
  ext j; simp [Finset.sum_neg_distrib]
/-- Scalar homogeneity of `laplacianOfHess`. -/
@[simp] lemma laplacianOfHess_smul (c : ℂ) (A : Hess3C) :
    laplacianOfHess (c • A) = c • laplacianOfHess A := by ext j; simp [Finset.mul_sum]
/-- Frobenius Cauchy–Schwarz bound $\|\Delta u\| \le \sqrt{3}\,\|D^2 u\|$. -/
theorem norm_laplacianOfHess_le (D2u : Hess3C) : ‖laplacianOfHess D2u‖ ≤ Real.sqrt 3 * ‖D2u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ (norm_sum_fin3_sq_le fun k ↦ D2u (j, k, k)).trans ?_
  gcongr
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum
    (f := fun l : Fin 3 ↦ ‖D2u (j, k, l)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
/-- Continuity of `laplacianOfHess`. -/
theorem continuous_laplacianOfHess : Continuous laplacianOfHess :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    continuous_finsetSum Finset.univ fun k _ ↦ PiLp.continuous_apply 2 _ (j, k, k))
/-- Measurability of `laplacianOfHess`. -/
theorem measurable_laplacianOfHess : Measurable laplacianOfHess :=
  continuous_laplacianOfHess.measurable

/-- Cross product $e_1 \times v = (0, -v_3, v_2) \in \mathbb{C}^3$ on `Vec3C`. -/
noncomputable def crossE1Vec3C (v : Vec3C) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ match j with | 0 => 0 | 1 => -v 2 | 2 => v 1
/-- Definitional `WithLp.toLp 2` representation of `crossE1Vec3C`. -/
lemma crossE1Vec3C_def (v : Vec3C) :
    crossE1Vec3C v = WithLp.toLp 2 fun j : Fin 3 ↦
      match j with | 0 => 0 | 1 => -v 2 | 2 => v 1 := rfl
/-- Zeroth coordinate of `crossE1Vec3C v` vanishes. -/
@[simp, grind =] lemma crossE1Vec3C_zero (v : Vec3C) : crossE1Vec3C v 0 = 0 := rfl
/-- First coordinate of `crossE1Vec3C v` equals $-v_2$. -/
@[simp, grind =] lemma crossE1Vec3C_one (v : Vec3C) : crossE1Vec3C v 1 = -v 2 := rfl
/-- Second coordinate of `crossE1Vec3C v` equals $v_1$. -/
@[simp, grind =] lemma crossE1Vec3C_two (v : Vec3C) : crossE1Vec3C v 2 = v 1 := rfl
/-- Cross product $e_1 \times 0$ in $\mathbb{C}^3$ vanishes. -/
@[simp] lemma crossE1Vec3C_zero_vec : crossE1Vec3C 0 = 0 := by ext j; fin_cases j <;> simp
/-- Additivity of `crossE1Vec3C`. -/
@[simp] lemma crossE1Vec3C_add (u v : Vec3C) :
    crossE1Vec3C (u + v) = crossE1Vec3C u + crossE1Vec3C v := by
  ext j; fin_cases j <;> simp [add_comm]
/-- Subtraction law for `crossE1Vec3C`. -/
@[simp] lemma crossE1Vec3C_sub (u v : Vec3C) :
    crossE1Vec3C (u - v) = crossE1Vec3C u - crossE1Vec3C v := by
  ext j; fin_cases j <;> simp [sub_eq_add_neg]
/-- Negation law for `crossE1Vec3C`. -/
@[simp] lemma crossE1Vec3C_neg (v : Vec3C) : crossE1Vec3C (-v) = -crossE1Vec3C v := by
  ext j; fin_cases j <;> simp
/-- Scalar homogeneity of `crossE1Vec3C`. -/
@[simp] lemma crossE1Vec3C_smul (c : ℂ) (v : Vec3C) : crossE1Vec3C (c • v) = c • crossE1Vec3C v :=
  by ext j; fin_cases j <;> simp
/-- Euclidean norm contraction $\|e_1 \times v\| \le \|v\|$ on $\mathbb{C}^3$. -/
theorem norm_crossE1Vec3C_le (v : Vec3C) : ‖crossE1Vec3C v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [crossE1Vec3C_zero, crossE1Vec3C_one, crossE1Vec3C_two, norm_zero, norm_neg]
  linarith [sq_nonneg ‖v 0‖]
/-- Skew-adjointness $\langle e_1 \times u, v \rangle_{\mathbb{C}} =
-\langle u, e_1 \times v \rangle_{\mathbb{C}}$. -/
theorem inner_crossE1Vec3C_left (u v : Vec3C) :
    ⟪crossE1Vec3C u, v⟫_ℂ = -⟪u, crossE1Vec3C v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [crossE1Vec3C_zero, crossE1Vec3C_one, crossE1Vec3C_two, RCLike.inner_apply,
    map_zero, map_neg, mul_zero, zero_mul]; ring
/-- Bilinear skew-symmetry $\sum_j u_j (e_1 \times v)_j = -\sum_j (e_1 \times u)_j v_j$. -/
theorem sum_mul_crossE1Vec3C (u v : Vec3C) :
    ∑ j : Fin 3, u j * crossE1Vec3C v j = -∑ j : Fin 3, crossE1Vec3C u j * v j := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [crossE1Vec3C_zero, crossE1Vec3C_one, crossE1Vec3C_two, mul_zero, zero_mul]; ring
/-- Continuity of `crossE1Vec3C`. -/
theorem continuous_crossE1Vec3C : Continuous crossE1Vec3C :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
    fin_cases j
    · exact continuous_const
    · exact (PiLp.continuous_apply 2 _ 2).neg
    · exact PiLp.continuous_apply 2 _ 1)
/-- Measurability of `crossE1Vec3C`. -/
theorem measurable_crossE1Vec3C : Measurable crossE1Vec3C := continuous_crossE1Vec3C.measurable

/-- Cross product $e_1 \times x = (0, -x_3, x_2) \in \mathbb{R}^3$ on `Euclid3`. -/
noncomputable def crossE1Euclid3 (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦ match j with | 0 => 0 | 1 => -x 2 | 2 => x 1
/-- Definitional `WithLp.toLp 2` representation of `crossE1Euclid3`. -/
lemma crossE1Euclid3_def (x : Euclid3) :
    crossE1Euclid3 x = WithLp.toLp 2 fun j : Fin 3 ↦
      match j with | 0 => 0 | 1 => -x 2 | 2 => x 1 := rfl
/-- Zeroth coordinate of `crossE1Euclid3 x` vanishes. -/
@[simp, grind =] lemma crossE1Euclid3_zero (x : Euclid3) : crossE1Euclid3 x 0 = 0 := rfl
/-- First coordinate of `crossE1Euclid3 x` equals $-x_2$. -/
@[simp, grind =] lemma crossE1Euclid3_one (x : Euclid3) : crossE1Euclid3 x 1 = -x 2 := rfl
/-- Second coordinate of `crossE1Euclid3 x` equals $x_1$. -/
@[simp, grind =] lemma crossE1Euclid3_two (x : Euclid3) : crossE1Euclid3 x 2 = x 1 := rfl
/-- Cross product $e_1 \times 0$ in $\mathbb{R}^3$ vanishes. -/
@[simp] lemma crossE1Euclid3_zero_vec : crossE1Euclid3 0 = 0 := by ext j; fin_cases j <;> simp
/-- Additivity of `crossE1Euclid3`. -/
@[simp] lemma crossE1Euclid3_add (x y : Euclid3) :
    crossE1Euclid3 (x + y) = crossE1Euclid3 x + crossE1Euclid3 y := by
  ext j; fin_cases j <;> simp [add_comm]
/-- Subtraction law for `crossE1Euclid3`. -/
@[simp] lemma crossE1Euclid3_sub (x y : Euclid3) :
    crossE1Euclid3 (x - y) = crossE1Euclid3 x - crossE1Euclid3 y := by
  ext j; fin_cases j <;> simp [sub_eq_add_neg]
/-- Negation law for `crossE1Euclid3`. -/
@[simp] lemma crossE1Euclid3_neg (x : Euclid3) : crossE1Euclid3 (-x) = -crossE1Euclid3 x := by
  ext j; fin_cases j <;> simp
/-- Real scalar homogeneity of `crossE1Euclid3`. -/
@[simp] lemma crossE1Euclid3_smul (c : ℝ) (x : Euclid3) :
    crossE1Euclid3 (c • x) = c • crossE1Euclid3 x := by ext j; fin_cases j <;> simp
/-- Euclidean norm contraction $\|e_1 \times x\| \le \|x\|$ on $\mathbb{R}^3$. -/
theorem norm_crossE1Euclid3_le (x : Euclid3) : ‖crossE1Euclid3 x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [crossE1Euclid3_zero, crossE1Euclid3_one, crossE1Euclid3_two, norm_zero, norm_neg]
  linarith [sq_nonneg ‖x 0‖]
/-- Skew-symmetry $\langle e_1 \times x, y \rangle_{\mathbb{R}} =
-\langle x, e_1 \times y \rangle_{\mathbb{R}}$. -/
theorem inner_crossE1Euclid3_left (x y : Euclid3) :
    ⟪crossE1Euclid3 x, y⟫_ℝ = -⟪x, crossE1Euclid3 y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [crossE1Euclid3_zero, crossE1Euclid3_one, crossE1Euclid3_two,
    RCLike.inner_apply, conj_trivial, mul_zero, zero_mul]; ring
/-- Orthogonality $\langle e_1 \times x, x \rangle_{\mathbb{R}} = 0$ on $\mathbb{R}^3$. -/
@[simp] theorem inner_crossE1Euclid3_self (x : Euclid3) : ⟪crossE1Euclid3 x, x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [crossE1Euclid3_zero, crossE1Euclid3_one, crossE1Euclid3_two, RCLike.inner_apply,
    conj_trivial, mul_zero]; ring
/-- Continuity of `crossE1Euclid3`. -/
theorem continuous_crossE1Euclid3 : Continuous crossE1Euclid3 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
    fin_cases j
    · exact continuous_const
    · exact (PiLp.continuous_apply 2 _ 2).neg
    · exact PiLp.continuous_apply 2 _ 1)
/-- Measurability of `crossE1Euclid3`. -/
theorem measurable_crossE1Euclid3 : Measurable crossE1Euclid3 :=
  continuous_crossE1Euclid3.measurable

/-- Directional convection $((w \cdot \nabla) u)_j = \sum_{k=0}^2 w_k \partial_{x_k} u_j$. -/
noncomputable def directionalConvect (w : Euclid3) (Du : Mat3C) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ ∑ k : Fin 3, (w k : ℂ) * Du (j, k)
/-- Definitional `WithLp.toLp 2` representation of `directionalConvect`. -/
lemma directionalConvect_def (w : Euclid3) (Du : Mat3C) :
    directionalConvect w Du = WithLp.toLp 2 fun j : Fin 3 ↦ ∑ k : Fin 3, (w k : ℂ) * Du (j, k) :=
  rfl
/-- Coordinate evaluation of `directionalConvect w Du` at component $j$. -/
@[simp, grind =] lemma directionalConvect_apply (w : Euclid3) (Du : Mat3C) (j : Fin 3) :
    directionalConvect w Du j = ∑ k : Fin 3, (w k : ℂ) * Du (j, k) := rfl
/-- Directional convection along the zero vector vanishes. -/
@[simp] lemma directionalConvect_zero_left (Du : Mat3C) : directionalConvect 0 Du = 0 := by
  ext j; simp
/-- Directional convection of the zero gradient tensor vanishes. -/
@[simp] lemma directionalConvect_zero_right (w : Euclid3) : directionalConvect w 0 = 0 := by
  ext j; simp
/-- Right additivity of `directionalConvect`. -/
@[simp] lemma directionalConvect_add_right (w : Euclid3) (A B : Mat3C) :
    directionalConvect w (A + B) = directionalConvect w A + directionalConvect w B := by
  ext j; simp [mul_add, Finset.sum_add_distrib]
/-- Right subtraction law for `directionalConvect`. -/
@[simp] lemma directionalConvect_sub_right (w : Euclid3) (A B : Mat3C) :
    directionalConvect w (A - B) = directionalConvect w A - directionalConvect w B := by
  ext j; simp [mul_sub, Finset.sum_sub_distrib]
/-- Right negation law for `directionalConvect`. -/
@[simp] lemma directionalConvect_neg_right (w : Euclid3) (A : Mat3C) :
    directionalConvect w (-A) = -directionalConvect w A := by
  ext j; simp [Finset.sum_neg_distrib]
/-- Right scalar homogeneity of `directionalConvect`. -/
@[simp] lemma directionalConvect_smul_right (w : Euclid3) (c : ℂ) (A : Mat3C) :
    directionalConvect w (c • A) = c • directionalConvect w A := by
  ext j; simp only [directionalConvect_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- Cauchy–Schwarz norm bound $\|(w \cdot \nabla) u\| \le \|w\|\,\|Du\|$. -/
theorem norm_directionalConvect_le (w : Euclid3) (Du : Mat3C) :
    ‖directionalConvect w Du‖ ≤ ‖w‖ * ‖Du‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  calc ∑ j : Fin 3, ‖directionalConvect w Du j‖ ^ 2
      ≤ ∑ j : Fin 3, (∑ k : Fin 3, ‖(w k : ℂ) * Du (j, k)‖) ^ 2 := by
        gcongr with j; exact norm_sum_le Finset.univ fun k ↦ (w k : ℂ) * Du (j, k)
    _ ≤ ∑ j : Fin 3, (∑ k : Fin 3, ‖w k‖ ^ 2) * ∑ k : Fin 3, ‖Du (j, k)‖ ^ 2 := by
        gcongr with j
        simpa [norm_mul, Complex.norm_real] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
            (fun k ↦ ‖w k‖) (fun k ↦ ‖Du (j, k)‖)
    _ = (∑ k : Fin 3, ‖w k‖ ^ 2) * ∑ j : Fin 3, ∑ k : Fin 3, ‖Du (j, k)‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
/-- Joint continuity of `directionalConvect`. -/
theorem continuous_directionalConvect :
    Continuous (fun p : Euclid3 × Mat3C ↦ directionalConvect p.1 p.2) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    continuous_finsetSum Finset.univ fun k _ ↦
      (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ k).comp continuous_fst)).mul
        ((PiLp.continuous_apply 2 _ (j, k)).comp continuous_snd))
/-- Joint measurability of `directionalConvect`. -/
theorem measurable_directionalConvect :
    Measurable (fun p : Euclid3 × Mat3C ↦ directionalConvect p.1 p.2) :=
  continuous_directionalConvect.measurable

/-- Pointwise rotational drift $(\mathrm{T}^{\mathrm{rot}} u)(x) =
e_1 \times u(x) - ((e_1 \times x) \cdot \nabla) u(x) \in \mathbb{C}^3$. -/
noncomputable def rotationalDriftVal (x : Euclid3) (u : Vec3C) (Du : Mat3C) : Vec3C :=
  crossE1Vec3C u - directionalConvect (crossE1Euclid3 x) Du
/-- Definitional unfolding of `rotationalDriftVal`. -/
lemma rotationalDriftVal_def (x : Euclid3) (u : Vec3C) (Du : Mat3C) :
    rotationalDriftVal x u Du = crossE1Vec3C u - directionalConvect (crossE1Euclid3 x) Du := rfl
/-- Coordinate evaluation of `rotationalDriftVal` at component $j$. -/
@[simp, grind =] lemma rotationalDriftVal_apply (x : Euclid3) (u : Vec3C) (Du : Mat3C) (j : Fin 3) :
    rotationalDriftVal x u Du j =
      crossE1Vec3C u j - directionalConvect (crossE1Euclid3 x) Du j := rfl
/-- Rotational drift of $(0, 0)$ vanishes at every $x \in \mathbb{R}^3$. -/
@[simp] lemma rotationalDriftVal_zero (x : Euclid3) : rotationalDriftVal x 0 0 = 0 := by ext j; simp
/-- Additivity of `rotationalDriftVal` in $(u, Du)$. -/
@[simp] lemma rotationalDriftVal_add (x : Euclid3) (u₁ u₂ : Vec3C) (A B : Mat3C) :
    rotationalDriftVal x (u₁ + u₂) (A + B) =
      rotationalDriftVal x u₁ A + rotationalDriftVal x u₂ B := by
  simp [rotationalDriftVal_def]; abel
/-- Subtraction law for `rotationalDriftVal` in $(u, Du)$. -/
@[simp] lemma rotationalDriftVal_sub (x : Euclid3) (u₁ u₂ : Vec3C) (A B : Mat3C) :
    rotationalDriftVal x (u₁ - u₂) (A - B) =
      rotationalDriftVal x u₁ A - rotationalDriftVal x u₂ B := by
  simp [rotationalDriftVal_def]; abel
/-- Negation law for `rotationalDriftVal` in $(u, Du)$. -/
@[simp] lemma rotationalDriftVal_neg (x : Euclid3) (u : Vec3C) (A : Mat3C) :
    rotationalDriftVal x (-u) (-A) = -rotationalDriftVal x u A := by
  simp [rotationalDriftVal_def]; abel
/-- Scalar homogeneity of `rotationalDriftVal` in $(u, Du)$. -/
@[simp] lemma rotationalDriftVal_smul (x : Euclid3) (c : ℂ) (u : Vec3C) (A : Mat3C) :
    rotationalDriftVal x (c • u) (c • A) = c • rotationalDriftVal x u A := by
  simp [rotationalDriftVal_def, smul_sub]
/-- Pointwise bound $\|\mathrm{T}^{\mathrm{rot}}(u, Du)(x)\| \le \|u\| + \|x\|\,\|Du\|$. -/
theorem norm_rotationalDriftVal_le (x : Euclid3) (u : Vec3C) (Du : Mat3C) :
    ‖rotationalDriftVal x u Du‖ ≤ ‖u‖ + ‖x‖ * ‖Du‖ :=
  (norm_sub_le _ _).trans (add_le_add (norm_crossE1Vec3C_le u)
    ((norm_directionalConvect_le _ Du).trans
      (mul_le_mul_of_nonneg_right (norm_crossE1Euclid3_le x) (norm_nonneg Du))))
/-- Joint continuity of `rotationalDriftVal`. -/
theorem continuous_rotationalDriftVal :
    Continuous (fun p : Euclid3 × Vec3C × Mat3C ↦ rotationalDriftVal p.1 p.2.1 p.2.2) :=
  (continuous_crossE1Vec3C.comp (continuous_fst.comp continuous_snd)).sub
    (continuous_directionalConvect.comp
      ((continuous_crossE1Euclid3.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
/-- Joint measurability of `rotationalDriftVal`. -/
theorem measurable_rotationalDriftVal :
    Measurable (fun p : Euclid3 × Vec3C × Mat3C ↦ rotationalDriftVal p.1 p.2.1 p.2.2) :=
  continuous_rotationalDriftVal.measurable

end SpatialAlgebra

/-! ### 3D Weak Spatial Gradients, Hessians, Classical Operators, and Sobolev Norms -/

section WeakSpatialDerivativesAndNorms

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

variable {Ω : Set Euclid3}

/-- Weak spatial velocity gradient $Du : \mathbb{R}^3 \to \mathbb{C}^{3 \times 3}$ of
$u : \mathbb{R}^3 \to \mathbb{C}^3$ on $\Omega \subseteq \mathbb{R}^3$. -/
def HasWeakSpatialGradVec (Ω : Set Euclid3) (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) : Prop :=
  ∀ j k : Fin 3, HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k)
    (fun x ↦ u x j) (fun x ↦ Du x (j, k))
/-- Entrywise weak partial derivative characterization of `HasWeakSpatialGradVec`. -/
@[simp, grind =] lemma hasWeakSpatialGradVec_iff {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} :
    HasWeakSpatialGradVec Ω u Du ↔
      ∀ j k : Fin 3, HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k)
        (fun x ↦ u x j) (fun x ↦ Du x (j, k)) := Iff.rfl
/-- Subset restriction of `HasWeakSpatialGradVec` along $\Omega_1 \subseteq \Omega_2$. -/
theorem HasWeakSpatialGradVec.mono {Ω₁ Ω₂ : Set Euclid3} {u : Euclid3 → Vec3C}
    {Du : Euclid3 → Mat3C} (h : HasWeakSpatialGradVec Ω₂ u Du) (hsub : Ω₁ ⊆ Ω₂) :
    HasWeakSpatialGradVec Ω₁ u Du := fun j k ↦ (h j k).mono hsub
/-- Invariance of `HasWeakSpatialGradVec` under almost-everywhere equality on $\Omega$. -/
theorem HasWeakSpatialGradVec.congr_ae {u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    (h : HasWeakSpatialGradVec Ω u₁ Du₁) (hu : u₁ =ᵐ[volume.restrict Ω] u₂)
    (hDu : Du₁ =ᵐ[volume.restrict Ω] Du₂) : HasWeakSpatialGradVec Ω u₂ Du₂ := fun j k ↦
  (h j k).congr_ae (hu.mono fun _ hx ↦ congrArg (fun v : Vec3C ↦ v j) hx)
    (hDu.mono fun _ hx ↦ congrArg (fun M : Mat3C ↦ M (j, k)) hx)
/-- Almost-everywhere uniqueness of weak spatial velocity gradients on an open set $\Omega$. -/
theorem HasWeakSpatialGradVec.ae_eq (hΩ : IsOpen Ω) {u : Euclid3 → Vec3C}
    {Du₁ Du₂ : Euclid3 → Mat3C} (h₁ : HasWeakSpatialGradVec Ω u Du₁)
    (h₂ : HasWeakSpatialGradVec Ω u Du₂) : Du₁ =ᵐ[volume.restrict Ω] Du₂ :=
  (ae_all_iff.mpr fun p : Fin 3 × Fin 3 ↦ (h₁ p.1 p.2).ae_eq hΩ (h₂ p.1 p.2)).mono
    fun _ hp ↦ by ext p; exact hp p
/-- Closure of `HasWeakSpatialGradVec` under addition. -/
theorem HasWeakSpatialGradVec.add {u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    (h₁ : HasWeakSpatialGradVec Ω u₁ Du₁) (h₂ : HasWeakSpatialGradVec Ω u₂ Du₂) :
    HasWeakSpatialGradVec Ω (u₁ + u₂) (Du₁ + Du₂) := fun j k ↦ (h₁ j k).add (h₂ j k)
/-- Closure of `HasWeakSpatialGradVec` under subtraction. -/
theorem HasWeakSpatialGradVec.sub {u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    (h₁ : HasWeakSpatialGradVec Ω u₁ Du₁) (h₂ : HasWeakSpatialGradVec Ω u₂ Du₂) :
    HasWeakSpatialGradVec Ω (u₁ - u₂) (Du₁ - Du₂) := fun j k ↦ (h₁ j k).sub (h₂ j k)
/-- Closure of `HasWeakSpatialGradVec` under scalar multiplication. -/
theorem HasWeakSpatialGradVec.smul (c : ℂ) {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (h : HasWeakSpatialGradVec Ω u Du) : HasWeakSpatialGradVec Ω (c • u) (c • Du) :=
  fun j k ↦ (h j k).smul c
/-- The zero velocity field has zero weak spatial gradient on every $\Omega$. -/
theorem hasWeakSpatialGradVec_zero (Ω : Set Euclid3) : HasWeakSpatialGradVec Ω 0 0 :=
  fun _ k ↦ ⟨hasMultiIndexWeakDeriv_zero_fun Ω (unitMultiIndex k),
    hasMultiIndexWeakDeriv_zero_fun Ω (unitMultiIndex k)⟩

/-- Weak spatial velocity gradient and Hessian $(Du, D^2 u)$ of $u : \mathbb{R}^3 \to \mathbb{C}^3$
on $\Omega \subseteq \mathbb{R}^3$. -/
def HasWeakSpatialHessVec (Ω : Set Euclid3) (u : Euclid3 → Vec3C)
    (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) : Prop :=
  HasWeakSpatialGradVec Ω u Du ∧
    ∀ j k l : Fin 3,
      HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k + unitMultiIndex l)
        (fun x ↦ u x j) (fun x ↦ D2u x (j, k, l)) ∧
      HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex l)
        (fun x ↦ Du x (j, k)) (fun x ↦ D2u x (j, k, l))
/-- Entrywise weak derivative characterization of `HasWeakSpatialHessVec`. -/
@[simp, grind =] lemma hasWeakSpatialHessVec_iff {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    {D2u : Euclid3 → Hess3C} :
    HasWeakSpatialHessVec Ω u Du D2u ↔
      HasWeakSpatialGradVec Ω u Du ∧
        ∀ j k l : Fin 3,
          HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k + unitMultiIndex l)
            (fun x ↦ u x j) (fun x ↦ D2u x (j, k, l)) ∧
          HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex l)
            (fun x ↦ Du x (j, k)) (fun x ↦ D2u x (j, k, l)) := Iff.rfl
/-- Subset restriction of `HasWeakSpatialHessVec` along $\Omega_1 \subseteq \Omega_2$. -/
theorem HasWeakSpatialHessVec.mono {Ω₁ Ω₂ : Set Euclid3} {u : Euclid3 → Vec3C}
    {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    (h : HasWeakSpatialHessVec Ω₂ u Du D2u) (hsub : Ω₁ ⊆ Ω₂) :
    HasWeakSpatialHessVec Ω₁ u Du D2u :=
  ⟨h.1.mono hsub, fun j k l ↦ ⟨(h.2 j k l).1.mono hsub, (h.2 j k l).2.mono hsub⟩⟩
/-- Invariance of `HasWeakSpatialHessVec` under almost-everywhere equality on $\Omega$. -/
theorem HasWeakSpatialHessVec.congr_ae {u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    {D2u₁ D2u₂ : Euclid3 → Hess3C} (h : HasWeakSpatialHessVec Ω u₁ Du₁ D2u₁)
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) (hDu : Du₁ =ᵐ[volume.restrict Ω] Du₂)
    (hD2u : D2u₁ =ᵐ[volume.restrict Ω] D2u₂) : HasWeakSpatialHessVec Ω u₂ Du₂ D2u₂ :=
  ⟨h.1.congr_ae hu hDu, fun j k l ↦
    ⟨(h.2 j k l).1.congr_ae (hu.mono fun _ hx ↦ congrArg (fun v : Vec3C ↦ v j) hx)
        (hD2u.mono fun _ hx ↦ congrArg (fun H : Hess3C ↦ H (j, k, l)) hx),
      (h.2 j k l).2.congr_ae (hDu.mono fun _ hx ↦ congrArg (fun M : Mat3C ↦ M (j, k)) hx)
        (hD2u.mono fun _ hx ↦ congrArg (fun H : Hess3C ↦ H (j, k, l)) hx)⟩⟩
/-- Almost-everywhere uniqueness of weak spatial gradient and Hessian on open $\Omega$. -/
theorem HasWeakSpatialHessVec.ae_eq (hΩ : IsOpen Ω) {u : Euclid3 → Vec3C}
    {Du₁ Du₂ : Euclid3 → Mat3C} {D2u₁ D2u₂ : Euclid3 → Hess3C}
    (h₁ : HasWeakSpatialHessVec Ω u Du₁ D2u₁) (h₂ : HasWeakSpatialHessVec Ω u Du₂ D2u₂) :
    Du₁ =ᵐ[volume.restrict Ω] Du₂ ∧ D2u₁ =ᵐ[volume.restrict Ω] D2u₂ :=
  ⟨h₁.1.ae_eq hΩ h₂.1,
    (ae_all_iff.mpr fun p : Fin 3 × Fin 3 × Fin 3 ↦
      (h₁.2 p.1 p.2.1 p.2.2).1.ae_eq hΩ (h₂.2 p.1 p.2.1 p.2.2).1).mono
      fun _ hp ↦ by ext p; exact hp p⟩
/-- Closure of `HasWeakSpatialHessVec` under addition. -/
theorem HasWeakSpatialHessVec.add {u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    {D2u₁ D2u₂ : Euclid3 → Hess3C} (h₁ : HasWeakSpatialHessVec Ω u₁ Du₁ D2u₁)
    (h₂ : HasWeakSpatialHessVec Ω u₂ Du₂ D2u₂) :
    HasWeakSpatialHessVec Ω (u₁ + u₂) (Du₁ + Du₂) (D2u₁ + D2u₂) :=
  ⟨h₁.1.add h₂.1, fun j k l ↦
    ⟨(h₁.2 j k l).1.add (h₂.2 j k l).1, (h₁.2 j k l).2.add (h₂.2 j k l).2⟩⟩
/-- Closure of `HasWeakSpatialHessVec` under subtraction. -/
theorem HasWeakSpatialHessVec.sub {u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    {D2u₁ D2u₂ : Euclid3 → Hess3C} (h₁ : HasWeakSpatialHessVec Ω u₁ Du₁ D2u₁)
    (h₂ : HasWeakSpatialHessVec Ω u₂ Du₂ D2u₂) :
    HasWeakSpatialHessVec Ω (u₁ - u₂) (Du₁ - Du₂) (D2u₁ - D2u₂) :=
  ⟨h₁.1.sub h₂.1, fun j k l ↦
    ⟨(h₁.2 j k l).1.sub (h₂.2 j k l).1, (h₁.2 j k l).2.sub (h₂.2 j k l).2⟩⟩
/-- Closure of `HasWeakSpatialHessVec` under scalar multiplication. -/
theorem HasWeakSpatialHessVec.smul (c : ℂ) {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    {D2u : Euclid3 → Hess3C} (h : HasWeakSpatialHessVec Ω u Du D2u) :
    HasWeakSpatialHessVec Ω (c • u) (c • Du) (c • D2u) :=
  ⟨h.1.smul c, fun j k l ↦ ⟨(h.2 j k l).1.smul c, (h.2 j k l).2.smul c⟩⟩
/-- The zero velocity field has zero weak spatial gradient and Hessian on every $\Omega$. -/
theorem hasWeakSpatialHessVec_zero (Ω : Set Euclid3) : HasWeakSpatialHessVec Ω 0 0 0 :=
  ⟨hasWeakSpatialGradVec_zero Ω, fun _ k l ↦
    ⟨⟨hasMultiIndexWeakDeriv_zero_fun Ω (unitMultiIndex k + unitMultiIndex l),
        hasMultiIndexWeakDeriv_zero_fun Ω (unitMultiIndex k + unitMultiIndex l)⟩,
      ⟨hasMultiIndexWeakDeriv_zero_fun Ω (unitMultiIndex l),
        hasMultiIndexWeakDeriv_zero_fun Ω (unitMultiIndex l)⟩⟩⟩

/-- Classical spatial gradient $\nabla\Phi : \mathbb{R}^3 \to \mathbb{C}^{3 \times 3}$. -/
noncomputable def classicalGradVec3C (Φ : Euclid3 → Vec3C) (x : Euclid3) : Mat3C :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
    (partialDerivReal p.2 (fun y ↦ (Φ y p.1).re) x : ℂ) +
      Complex.I * (partialDerivReal p.2 (fun y ↦ (Φ y p.1).im) x : ℂ)
/-- Definitional `WithLp.toLp 2` representation of `classicalGradVec3C`. -/
lemma classicalGradVec3C_def (Φ : Euclid3 → Vec3C) (x : Euclid3) :
    classicalGradVec3C Φ x = WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
      (partialDerivReal p.2 (fun y ↦ (Φ y p.1).re) x : ℂ) +
        Complex.I * (partialDerivReal p.2 (fun y ↦ (Φ y p.1).im) x : ℂ) := rfl
/-- Entrywise evaluation of `classicalGradVec3C Φ x` at index pair $p = (j, k)$. -/
@[simp, grind =] lemma classicalGradVec3C_apply (Φ : Euclid3 → Vec3C) (x : Euclid3)
    (p : Fin 3 × Fin 3) :
    classicalGradVec3C Φ x p =
      (partialDerivReal p.2 (fun y ↦ (Φ y p.1).re) x : ℂ) +
        Complex.I * (partialDerivReal p.2 (fun y ↦ (Φ y p.1).im) x : ℂ) := rfl
/-- The classical spatial gradient of the zero vector field vanishes identically. -/
@[simp] theorem classicalGradVec3C_zero : classicalGradVec3C 0 = 0 := by ext x p; simp

/-- Classical coordinate spatial Hessian
$\nabla^2\Phi : \mathbb{R}^3 \to \mathbb{C}^{3 \times 3 \times 3}$. -/
noncomputable def classicalHessVec3C (Φ : Euclid3 → Vec3C) (x : Euclid3) : Hess3C :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 3 × Fin 3 ↦
    let α := unitMultiIndex p.2.1 + unitMultiIndex p.2.2
    (multiIndexPartialDeriv α (fun y ↦ (Φ y p.1).re) x : ℂ) +
      Complex.I * (multiIndexPartialDeriv α (fun y ↦ (Φ y p.1).im) x : ℂ)
/-- Definitional `WithLp.toLp 2` representation of `classicalHessVec3C`. -/
lemma classicalHessVec3C_def (Φ : Euclid3 → Vec3C) (x : Euclid3) :
    classicalHessVec3C Φ x = WithLp.toLp 2 fun p : Fin 3 × Fin 3 × Fin 3 ↦
      let α := unitMultiIndex p.2.1 + unitMultiIndex p.2.2
      (multiIndexPartialDeriv α (fun y ↦ (Φ y p.1).re) x : ℂ) +
        Complex.I * (multiIndexPartialDeriv α (fun y ↦ (Φ y p.1).im) x : ℂ) := rfl
/-- Entrywise evaluation of `classicalHessVec3C Φ x` at index triple $p = (j, k, l)$. -/
@[simp, grind =] lemma classicalHessVec3C_apply (Φ : Euclid3 → Vec3C) (x : Euclid3)
    (p : Fin 3 × Fin 3 × Fin 3) :
    classicalHessVec3C Φ x p =
      (multiIndexPartialDeriv (unitMultiIndex p.2.1 + unitMultiIndex p.2.2)
        (fun y ↦ (Φ y p.1).re) x : ℂ) +
      Complex.I * (multiIndexPartialDeriv (unitMultiIndex p.2.1 + unitMultiIndex p.2.2)
        (fun y ↦ (Φ y p.1).im) x : ℂ) := rfl
/-- The classical spatial Hessian of the zero vector field vanishes identically. -/
@[simp] theorem classicalHessVec3C_zero : classicalHessVec3C 0 = 0 := by
  ext x p
  have hz : multiIndexPartialDeriv (unitMultiIndex p.2.1 + unitMultiIndex p.2.2)
      (fun _ : Euclid3 ↦ (0 : ℝ)) x = 0 := by
    rw [multiIndexPartialDeriv_add _ _ contDiff_const, multiIndexPartialDeriv_unitMultiIndex,
      multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_const]
    exact congrFun (partialDerivReal_const p.2.1 0) x
  simp [hz]

/-- Divergence-free curl bump field
$\mathbf{v}(x) = (0, \partial_{x_3}\chi(x), -\partial_{x_2}\chi(x)) = \nabla \times (\chi e_1)$. -/
noncomputable def curlBumpVec3 (χ : Euclid3 → ℝ) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 ![0, (partialDerivReal 2 χ x : ℂ), -(partialDerivReal 1 χ x : ℂ)]
/-- Definitional `WithLp.toLp 2` representation of `curlBumpVec3`. -/
lemma curlBumpVec3_def (χ : Euclid3 → ℝ) (x : Euclid3) :
    curlBumpVec3 χ x =
      WithLp.toLp 2 ![0, (partialDerivReal 2 χ x : ℂ), -(partialDerivReal 1 χ x : ℂ)] := rfl
/-- Zeroth coordinate of `curlBumpVec3 χ x` vanishes. -/
@[simp, grind =] lemma curlBumpVec3_zero (χ : Euclid3 → ℝ) (x : Euclid3) :
    curlBumpVec3 χ x 0 = 0 := rfl
/-- First coordinate of `curlBumpVec3 χ x` equals $\partial_{x_3}\chi(x)$. -/
@[simp, grind =] lemma curlBumpVec3_one (χ : Euclid3 → ℝ) (x : Euclid3) :
    curlBumpVec3 χ x 1 = (partialDerivReal 2 χ x : ℂ) := rfl
/-- Second coordinate of `curlBumpVec3 χ x` equals $-\partial_{x_2}\chi(x)$. -/
@[simp, grind =] lemma curlBumpVec3_two (χ : Euclid3 → ℝ) (x : Euclid3) :
    curlBumpVec3 χ x 2 = -(partialDerivReal 1 χ x : ℂ) := rfl
/-- The curl bump field of the zero scalar profile vanishes identically. -/
@[simp] lemma curlBumpVec3_zero_fun : curlBumpVec3 0 = 0 := by
  ext x j; fin_cases j <;> simp [Pi.zero_def]

/-- Exact pointwise divergence-freeness $\mathrm{div}(\nabla(\mathrm{curl}(\chi e_1))) = 0$ for
every smooth function $\chi \in C^\infty(\mathbb{R}^3; \mathbb{R})$. -/
theorem divOfGrad_classicalGrad_curlBumpVec3 {χ : Euclid3 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (x : Euclid3) : divOfGrad (classicalGradVec3C (curlBumpVec3 χ) x) = 0 := by
  have hcomm : partialDerivReal 1 (partialDerivReal 2 χ) x =
      partialDerivReal 2 (partialDerivReal 1 χ) x := by
    have h1 : multiIndexPartialDeriv (unitMultiIndex (1 : Fin 3) + unitMultiIndex 2) χ x =
        partialDerivReal 1 (partialDerivReal 2 χ) x := by
      rw [multiIndexPartialDeriv_add (unitMultiIndex 1) (unitMultiIndex 2) hχ,
        multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex]
    have h2 : multiIndexPartialDeriv (unitMultiIndex (2 : Fin 3) + unitMultiIndex 1) χ x =
        partialDerivReal 2 (partialDerivReal 1 χ) x := by
      rw [multiIndexPartialDeriv_add (unitMultiIndex 2) (unitMultiIndex 1) hχ,
        multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex]
    rw [← h1, ← h2, add_comm]
  have hneg : partialDerivReal 2 (fun y ↦ -partialDerivReal 1 χ y) x =
      -partialDerivReal 2 (partialDerivReal 1 χ) x := by
    rw [partialDerivReal_apply, partialDerivReal_apply, fderiv_fun_neg, neg_apply]
  have h0re : (fun y ↦ (curlBumpVec3 χ y 0).re) = fun _ ↦ 0 := by ext y; simp
  have h0im : (fun y ↦ (curlBumpVec3 χ y 0).im) = fun _ ↦ 0 := by ext y; simp
  have h1re : (fun y ↦ (curlBumpVec3 χ y 1).re) = partialDerivReal 2 χ := by ext y; simp
  have h1im : (fun y ↦ (curlBumpVec3 χ y 1).im) = fun _ ↦ 0 := by ext y; simp
  have h2re : (fun y ↦ (curlBumpVec3 χ y 2).re) = fun y ↦ -partialDerivReal 1 χ y := by
    ext y; simp
  have h2im : (fun y ↦ (curlBumpVec3 χ y 2).im) = fun _ ↦ 0 := by ext y; simp
  rw [divOfGrad_def, Fin.sum_univ_three]
  simp only [classicalGradVec3C_apply, h0re, h0im, h1re, h1im, h2re, h2im,
    partialDerivReal_const, Pi.zero_apply, hneg, hcomm, Complex.ofReal_zero, Complex.ofReal_neg]
  ring

private lemma isSmoothCompactSupportedOn_zero (Ω : Set Euclid3) :
    IsSmoothCompactSupportedOn Ω (fun _ : Euclid3 ↦ (0 : ℝ)) :=
  ⟨HasCompactSupport.zero, contDiff_const, by simp⟩

/-- For $\chi \in C_c^\infty(\Omega; \mathbb{R})$, `curlBumpVec3 χ` belongs to
`IsSmoothCompactVec3TestOn Ω`. -/
theorem isSmoothCompactVec3TestOn_curlBumpVec3 {χ : Euclid3 → ℝ}
    (hχ : IsSmoothCompactSupportedOn Ω χ) : IsSmoothCompactVec3TestOn Ω (curlBumpVec3 χ) := by
  have hz := isSmoothCompactSupportedOn_zero Ω
  intro j; fin_cases j
  · exact ⟨by simpa using hz, by simpa using hz⟩
  · refine ⟨?_, by simpa using hz⟩
    convert hχ.partialDerivReal 2 using 1; ext x; exact Complex.ofReal_re _
  · have hneg : IsSmoothCompactSupportedOn Ω (fun x ↦ -partialDerivReal 1 χ x) :=
      ⟨(hχ.partialDerivReal 1).1.neg, (hχ.partialDerivReal 1).2.1.neg,
        (tsupport_neg _).subset.trans (hχ.partialDerivReal 1).2.2⟩
    refine ⟨?_, by simpa using hz⟩
    convert hneg using 1
    ext x; exact (Complex.neg_re _).trans (congrArg Neg.neg (Complex.ofReal_re _))

/-- Every $v \in C_c^\infty(\Omega; \mathbb{C}^3)$ has weak spatial gradient `classicalGradVec3C v`
and weak spatial Hessian `classicalHessVec3C v` on $\Omega$. -/
theorem hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn {v : Euclid3 → Vec3C}
    (hv : IsSmoothCompactVec3TestOn Ω v) :
    HasWeakSpatialHessVec Ω v (classicalGradVec3C v) (classicalHessVec3C v) := by
  have hwd (α : Fin 3 → ℕ) {u : Euclid3 → ℂ} (hre : ContDiff ℝ ∞ fun x ↦ (u x).re)
      (him : ContDiff ℝ ∞ fun x ↦ (u x).im) :
      HasComplexMultiIndexWeakDeriv Ω α u
        (fun x ↦ (multiIndexPartialDeriv α (fun y ↦ (u y).re) x : ℂ) +
          Complex.I * (multiIndexPartialDeriv α (fun y ↦ (u y).im) x : ℂ)) :=
    ⟨(hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) α hre).congr_ae EventuallyEq.rfl
        (EventuallyEq.of_eq (funext fun x ↦ by simp)),
      (hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) α him).congr_ae EventuallyEq.rfl
        (EventuallyEq.of_eq (funext fun x ↦ by simp))⟩
  refine ⟨fun j k ↦ ?_, fun j k l ↦ ⟨?_, ?_⟩⟩
  · have hw := hwd (unitMultiIndex k) (hv j).1.2.1 (hv j).2.2.1
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex] at hw
    exact hw
  · exact hwd (unitMultiIndex k + unitMultiIndex l) (hv j).1.2.1 (hv j).2.2.1
  · have hre : (fun x ↦ (classicalGradVec3C v x (j, k)).re) =
        partialDerivReal k (fun y ↦ (v y j).re) := by ext x; simp
    have him : (fun x ↦ (classicalGradVec3C v x (j, k)).im) =
        partialDerivReal k (fun y ↦ (v y j).im) := by ext x; simp
    have hadd {f : Euclid3 → ℝ} (hf : ContDiff ℝ ∞ f) :
        multiIndexPartialDeriv (unitMultiIndex l) (partialDerivReal k f) =
          multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) f := by
      symm
      rw [add_comm (unitMultiIndex k) (unitMultiIndex l), multiIndexPartialDeriv_add _ _ hf,
        multiIndexPartialDeriv_unitMultiIndex k]
    have hw := hwd (unitMultiIndex l) (u := fun x ↦ classicalGradVec3C v x (j, k))
      (hre ▸ contDiff_partialDerivReal k (hv j).1.2.1)
      (him ▸ contDiff_partialDerivReal k (hv j).2.2.1)
    rw [hre, him, hadd (hv j).1.2.1, hadd (hv j).2.2.1] at hw
    exact hw

private lemma memLp_of_coord_isSmoothCompactSupportedOn {ι : Type*} [Fintype ι]
    {U : Set Euclid3} {F : Euclid3 → EuclideanSpace ℂ ι} {f g : ι → Euclid3 → ℝ}
    (hF : ∀ x i, F x i = (f i x : ℂ) + Complex.I * (g i x : ℂ))
    (hf : ∀ i, IsSmoothCompactSupportedOn Ω (f i))
    (hg : ∀ i, IsSmoothCompactSupportedOn Ω (g i)) (q : ℝ≥0∞) :
    MemLp F q (volume.restrict U) := by
  have hF_eq : F = fun x : Euclid3 ↦
      WithLp.toLp 2 fun i : ι ↦ (f i x : ℂ) + Complex.I * (g i x : ℂ) := by
    ext x i; exact hF x i
  rw [hF_eq]
  have hcont : Continuous (fun x : Euclid3 ↦
      WithLp.toLp 2 fun i : ι ↦ (f i x : ℂ) + Complex.I * (g i x : ℂ)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (Complex.continuous_ofReal.comp (hf i).2.1.continuous).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (hg i).2.1.continuous)))
  have hK : IsCompact (⋃ i : ι, tsupport (f i) ∪ tsupport (g i)) :=
    isCompact_iUnion fun i ↦ (hf i).1.isCompact.union (hg i).1.isCompact
  have hsupp : HasCompactSupport (fun x : Euclid3 ↦
      WithLp.toLp 2 fun i : ι ↦ (f i x : ℂ) + Complex.I * (g i x : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
    rw [Function.mem_support] at hx; by_contra hnot; apply hx; ext i
    simp [image_eq_zero_of_notMem_tsupport (f := f i) fun hm ↦ hnot (mem_iUnion.mpr ⟨i, Or.inl hm⟩),
      image_eq_zero_of_notMem_tsupport (f := g i) fun hm ↦ hnot (mem_iUnion.mpr ⟨i, Or.inr hm⟩)]
  exact (hcont.memLp_of_hasCompactSupport hsupp).restrict U

/-- Every $v \in C_c^\infty(\Omega; \mathbb{C}^3)$ together with its classical gradient and Hessian
belongs to $L^q(U)$ for every $q \in [0, \infty]$ and every $U \subseteq \mathbb{R}^3$. -/
theorem memLp_of_isSmoothCompactVec3TestOn_lp {U : Set Euclid3} {v : Euclid3 → Vec3C}
    (hv : IsSmoothCompactVec3TestOn Ω v) (q : ℝ≥0∞) :
    MemLp v q (volume.restrict U) ∧
      MemLp (classicalGradVec3C v) q (volume.restrict U) ∧
      MemLp (classicalHessVec3C v) q (volume.restrict U) :=
  ⟨memLp_of_coord_isSmoothCompactSupportedOn (fun x j ↦ by apply Complex.ext <;> simp)
      (fun j ↦ (hv j).1) (fun j ↦ (hv j).2) q,
    memLp_of_coord_isSmoothCompactSupportedOn (classicalGradVec3C_apply v)
      (fun jk ↦ (hv jk.1).1.partialDerivReal jk.2)
      (fun jk ↦ (hv jk.1).2.partialDerivReal jk.2) q,
    memLp_of_coord_isSmoothCompactSupportedOn (classicalHessVec3C_apply v)
      (fun jkl ↦ (hv jkl.1).1.multiIndexPartialDeriv
        (unitMultiIndex jkl.2.1 + unitMultiIndex jkl.2.2))
      (fun jkl ↦ (hv jkl.1).2.multiIndexPartialDeriv
        (unitMultiIndex jkl.2.1 + unitMultiIndex jkl.2.2)) q⟩

/-- The integral over $U \subseteq \mathbb{R}^3$ of any spatial partial derivative of
$\varphi \in C_c^\infty(U; \mathbb{R})$ vanishes. -/
theorem setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn {U : Set Euclid3}
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn U φ) (k : Fin 3) :
    ∫ x in U, partialDerivReal k φ x = 0 := by
  simpa using setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero
    k (f := fun _ ↦ (1 : ℝ)) contDiff_const hφ

/-- First-order inhomogeneous Sobolev norm $\|v\|_{1,q;U} = \|v\|_{L^q(U)} + \|Dv\|_{L^q(U)}$. -/
noncomputable def sobolevW1qNormOn (q : ℝ) (U : Set Euclid3)
    (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) : ℝ :=
  lpNorm v (ENNReal.ofReal q) (volume.restrict U) +
    lpNorm Dv (ENNReal.ofReal q) (volume.restrict U)
/-- Definitional unfolding of `sobolevW1qNormOn`. -/
lemma sobolevW1qNormOn_def (q : ℝ) (U : Set Euclid3)
    (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) :
    sobolevW1qNormOn q U v Dv =
      lpNorm v (ENNReal.ofReal q) (volume.restrict U) +
        lpNorm Dv (ENNReal.ofReal q) (volume.restrict U) := rfl
/-- Nonnegativity of `sobolevW1qNormOn`. -/
theorem sobolevW1qNormOn_nonneg (q : ℝ) (U : Set Euclid3)
    (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) : 0 ≤ sobolevW1qNormOn q U v Dv :=
  add_nonneg lpNorm_nonneg lpNorm_nonneg
/-- The $W^{1,q}(U)$ norm of $(0, 0)$ vanishes. -/
@[simp] theorem sobolevW1qNormOn_zero (q : ℝ) (U : Set Euclid3) : sobolevW1qNormOn q U 0 0 = 0 := by
  simp [sobolevW1qNormOn]
/-- The $W^{1,q}(\emptyset)$ norm vanishes. -/
@[simp] theorem sobolevW1qNormOn_empty (q : ℝ) (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) :
    sobolevW1qNormOn q ∅ v Dv = 0 := by simp [sobolevW1qNormOn]
/-- Invariance of `sobolevW1qNormOn` under simultaneous negation. -/
@[simp] theorem sobolevW1qNormOn_neg (q : ℝ) (U : Set Euclid3)
    (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) :
    sobolevW1qNormOn q U (-v) (-Dv) = sobolevW1qNormOn q U v Dv := by simp [sobolevW1qNormOn]

/-- Negative-order Sobolev dual seminorm $\|v\|_{-1,q;U}$ with conjugate exponent $q/(q-1)$. -/
noncomputable def negSobolevNormOn (q : ℝ) (U : Set Euclid3) (v : Euclid3 → Vec3C) : ℝ :=
  sSup {r : ℝ | ∃ Φ : Euclid3 → Vec3C, IsSmoothCompactVec3TestOn U Φ ∧
    sobolevW1qNormOn (q / (q - 1)) U Φ (classicalGradVec3C Φ) ≤ 1 ∧
    r = ‖∫ x in U, ∑ j : Fin 3, v x j * Φ x j‖}
/-- Definitional `sSup` unfolding of `negSobolevNormOn`. -/
lemma negSobolevNormOn_def (q : ℝ) (U : Set Euclid3) (v : Euclid3 → Vec3C) :
    negSobolevNormOn q U v =
      sSup {r : ℝ | ∃ Φ : Euclid3 → Vec3C, IsSmoothCompactVec3TestOn U Φ ∧
        sobolevW1qNormOn (q / (q - 1)) U Φ (classicalGradVec3C Φ) ≤ 1 ∧
        r = ‖∫ x in U, ∑ j : Fin 3, v x j * Φ x j‖} := rfl
private lemma isSmoothCompactVec3TestOn_zero (U : Set Euclid3) :
    IsSmoothCompactVec3TestOn U 0 := fun _ ↦
  ⟨isSmoothCompactSupportedOn_zero U, isSmoothCompactSupportedOn_zero U⟩
/-- Nonnegativity of `negSobolevNormOn`. -/
theorem negSobolevNormOn_nonneg (q : ℝ) (U : Set Euclid3) (v : Euclid3 → Vec3C) :
    0 ≤ negSobolevNormOn q U v := by
  by_cases hbdd : BddAbove {r : ℝ | ∃ Φ : Euclid3 → Vec3C, IsSmoothCompactVec3TestOn U Φ ∧
      sobolevW1qNormOn (q / (q - 1)) U Φ (classicalGradVec3C Φ) ≤ 1 ∧
      r = ‖∫ x in U, ∑ j : Fin 3, v x j * Φ x j‖}
  · exact le_csSup hbdd ⟨0, isSmoothCompactVec3TestOn_zero U, by simp, by simp⟩
  · rw [negSobolevNormOn_def, Real.sSup_of_not_bddAbove hbdd]
/-- For every $q \in \mathbb{R}$ and $U \subseteq \mathbb{R}^3$, $\|0\|_{-1,q;U} = 0$. -/
@[simp] theorem negSobolevNormOn_zero (q : ℝ) (U : Set Euclid3) :
    negSobolevNormOn q U (0 : Euclid3 → Vec3C) = 0 := by
  rw [negSobolevNormOn_def]
  suffices {r : ℝ | ∃ Φ : Euclid3 → Vec3C, IsSmoothCompactVec3TestOn U Φ ∧
      sobolevW1qNormOn (q / (q - 1)) U Φ (classicalGradVec3C Φ) ≤ 1 ∧
      r = ‖∫ x in U, ∑ j : Fin 3, (0 : Euclid3 → Vec3C) x j * Φ x j‖} = {0} by
    rw [this, csSup_singleton]
  ext r
  simp only [Pi.zero_apply, WithLp.ofLp_zero, zero_mul, Finset.sum_const_zero, integral_zero,
    norm_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, _, _, hr⟩ ↦ hr, fun hr ↦ ⟨0, isSmoothCompactVec3TestOn_zero U, by simp, hr⟩⟩

/-- Zero-integral compatibility condition $\int_U h(x)\,dx = 0$ on $U \subseteq \mathbb{R}^3$. -/
def IsZeroMeanOn (U : Set Euclid3) (h : Euclid3 → ℂ) : Prop :=
  IntegrableOn h U volume ∧ ∫ x in U, h x = 0
/-- Unfolding characterization of `IsZeroMeanOn U h`. -/
@[simp, grind =] lemma isZeroMeanOn_iff {U : Set Euclid3} {h : Euclid3 → ℂ} :
    IsZeroMeanOn U h ↔ IntegrableOn h U volume ∧ ∫ x in U, h x = 0 := Iff.rfl
/-- The zero function satisfies `IsZeroMeanOn` on every $U \subseteq \mathbb{R}^3$. -/
theorem isZeroMeanOn_zero (U : Set Euclid3) : IsZeroMeanOn U 0 :=
  ⟨integrableOn_zero, by simp⟩

end WeakSpatialDerivativesAndNorms

/-! ### General-$d$ Euclidean Partial Derivatives and Weak Derivatives -/

section EuclideanWeakDerivatives

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

variable {d : ℕ}

/-- Classical $j$-th directional partial derivative $\partial_j \varphi(x) = D\varphi(x)(e_j)$ on
$\mathbb{R}^d$. -/
noncomputable def partialDerivEuc (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)
/-- Pointwise Fréchet-derivative evaluation of `partialDerivEuc`. -/
@[simp, grind =] lemma partialDerivEuc_apply (j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDerivEuc j φ x = fderiv ℝ φ x (EuclideanSpace.single j 1) := rfl
/-- The directional partial derivative of any constant real function on $\mathbb{R}^d$ vanishes. -/
@[simp] lemma partialDerivEuc_const (j : Fin d) (c : ℝ) :
    partialDerivEuc j (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 := by ext x; simp
/-- The directional partial derivative of the zero function on $\mathbb{R}^d$ vanishes. -/
@[simp] lemma partialDerivEuc_zero (j : Fin d) :
    partialDerivEuc j (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by ext x; simp [Pi.zero_def]
/-- Order-lowering $C^m$ regularity of `partialDerivEuc` whenever $m + 1 \le n$. -/
lemma contDiff_partialDerivEuc_of_le {m n : ℕ∞ω} (j : Fin d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ n φ) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (partialDerivEuc j φ) := by
  rw [funext (partialDerivEuc_apply j φ)]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp
    (hφ.fderiv_right hmn)
/-- Smoothness preservation of `partialDerivEuc` on $C^\infty(\mathbb{R}^d; \mathbb{R})$. -/
lemma contDiff_partialDerivEuc (j : Fin d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (partialDerivEuc j φ) :=
  contDiff_partialDerivEuc_of_le j hφ (by simp)
/-- Support inclusion $\mathrm{supp}(\partial_j \varphi) \subseteq \mathrm{supp}(\varphi)$ on
$\mathbb{R}^d$. -/
lemma tsupport_partialDerivEuc_subset (j : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (partialDerivEuc j φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport φ)
  rw [Function.mem_support] at hx
  by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot])
/-- Compact support preservation under `partialDerivEuc`. -/
lemma hasCompactSupport_partialDerivEuc (j : Fin d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (partialDerivEuc j φ) :=
  HasCompactSupport.of_support_subset_isCompact hφ.isCompact
    ((subset_tsupport _).trans (tsupport_partialDerivEuc_subset j φ))

private lemma iterate_partialDerivEuc_zero (j : Fin d) :
    ∀ m : ℕ, (partialDerivEuc j)^[m] (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iterate_partialDerivEuc_zero j m]; simp
private lemma iterate_partialDerivEuc_contDiff (j : Fin d) :
    ∀ (k : ℕ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ φ →
      ContDiff ℝ ∞ ((partialDerivEuc j)^[k] φ)
  | 0, _, hφ => hφ
  | k + 1, _, hφ => by
      rw [Function.iterate_succ_apply']
      exact contDiff_partialDerivEuc j (iterate_partialDerivEuc_contDiff j k hφ)
private lemma iterate_partialDerivEuc_tsupport_subset (j : Fin d) :
    ∀ (k : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      tsupport ((partialDerivEuc j)^[k] φ) ⊆ tsupport φ
  | 0, _ => Subset.rfl
  | k + 1, φ => by
      rw [Function.iterate_succ_apply']
      exact (tsupport_partialDerivEuc_subset j _).trans
        (iterate_partialDerivEuc_tsupport_subset j k φ)
private lemma partialDerivEuc_comm (i j : Fin d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    partialDerivEuc i (partialDerivEuc j φ) = partialDerivEuc j (partialDerivEuc i φ) := by
  ext x
  have h2 : ContDiffAt ℝ 2 φ x := (hφ.of_le (by simp)).contDiffAt
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) =
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (h2.isSymmSndFDerivAt (by norm_num)).eq _ _
private lemma partialDerivEuc_comm_iterate (i j : Fin d) :
    ∀ (k : ℕ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ φ →
      partialDerivEuc i ((partialDerivEuc j)^[k] φ) =
        (partialDerivEuc j)^[k] (partialDerivEuc i φ)
  | 0, _, _ => rfl
  | k + 1, _, hφ => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← partialDerivEuc_comm_iterate i j k hφ]
      exact partialDerivEuc_comm i j (iterate_partialDerivEuc_contDiff j k hφ)
private lemma iterate_partialDerivEuc_comm (i j : Fin d) :
    ∀ (a b : ℕ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ φ →
      (partialDerivEuc i)^[a] ((partialDerivEuc j)^[b] φ) =
        (partialDerivEuc j)^[b] ((partialDerivEuc i)^[a] φ)
  | 0, _, _, _ => rfl
  | a + 1, b, _, hφ => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        iterate_partialDerivEuc_comm i j a b hφ,
        partialDerivEuc_comm_iterate i j b (iterate_partialDerivEuc_contDiff i a hφ)]

/-- Iterated multi-index partial derivative $\partial^\alpha \varphi$ on $\mathbb{R}^d$. -/
noncomputable def multiIndexPartialDerivEuc (α : Fin d → ℕ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (List.finRange d).foldl (fun h i ↦ (partialDerivEuc i)^[α i] h) φ
/-- Definitional fold representation of `multiIndexPartialDerivEuc`. -/
lemma multiIndexPartialDerivEuc_def (α : Fin d → ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiIndexPartialDerivEuc α φ =
      (List.finRange d).foldl (fun h i ↦ (partialDerivEuc i)^[α i] h) φ := rfl
private lemma foldl_partialDerivEuc_eq_self {α : Fin d → ℕ} :
    ∀ (l : List (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ), (∀ i ∈ l, α i = 0) →
      l.foldl (fun h i ↦ (partialDerivEuc i)^[α i] h) φ = φ
  | [], _, _ => rfl
  | j :: tl, φ, h0 => by
      rw [List.foldl_cons, h0 j List.mem_cons_self, Function.iterate_zero_apply]
      exact foldl_partialDerivEuc_eq_self tl φ fun i hi ↦ h0 i (List.mem_cons_of_mem j hi)
private lemma foldl_partialDerivEuc_zero (α : Fin d → ℕ) :
    ∀ l : List (Fin d),
      l.foldl (fun h i ↦ (partialDerivEuc i)^[α i] h) (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0
  | [] => rfl
  | j :: tl => by
      rw [List.foldl_cons, iterate_partialDerivEuc_zero]; exact foldl_partialDerivEuc_zero α tl
/-- Order-zero evaluation $\partial^0 \varphi = \varphi$ of `multiIndexPartialDerivEuc`. -/
@[simp] lemma multiIndexPartialDerivEuc_zero (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiIndexPartialDerivEuc 0 φ = φ :=
  foldl_partialDerivEuc_eq_self (List.finRange d) φ fun _ _ ↦ rfl
/-- Every multi-index partial derivative of the zero function on $\mathbb{R}^d$ vanishes. -/
@[simp] lemma multiIndexPartialDerivEuc_zero_fun (α : Fin d → ℕ) :
    multiIndexPartialDerivEuc α (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 :=
  foldl_partialDerivEuc_zero α (List.finRange d)
private lemma foldl_partialDerivEuc_unitMultiIndex (k : Fin d) :
    ∀ (l : List (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ), l.Nodup → k ∈ l →
      l.foldl (fun h i ↦ (partialDerivEuc i)^[unitMultiIndex k i] h) φ = partialDerivEuc k φ
  | [], _, _, hk => absurd hk List.not_mem_nil
  | j :: tl, φ, hnd, hk => by
      rw [List.nodup_cons] at hnd; rw [List.foldl_cons]
      rcases List.mem_cons.mp hk with rfl | htl
      · rw [unitMultiIndex_self, Function.iterate_one]
        exact foldl_partialDerivEuc_eq_self tl _ fun i hi ↦
          unitMultiIndex_of_ne (fun heq ↦ hnd.1 (heq ▸ hi))
      · have hne : j ≠ k := fun heq ↦ hnd.1 (heq ▸ htl)
        rw [unitMultiIndex_of_ne hne, Function.iterate_zero_apply]
        exact foldl_partialDerivEuc_unitMultiIndex k tl φ hnd.2 htl
/-- Unit multi-index evaluation $\partial^{\epsilon^{(k)}} \varphi = \partial_k \varphi$ on
$\mathbb{R}^d$. -/
@[simp] lemma multiIndexPartialDerivEuc_unitMultiIndex (k : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiIndexPartialDerivEuc (unitMultiIndex k) φ = partialDerivEuc k φ :=
  foldl_partialDerivEuc_unitMultiIndex k (List.finRange d) φ
    (List.nodup_finRange d) (List.mem_finRange k)
private lemma foldl_partialDerivEuc_contDiff (α : Fin d → ℕ) :
    ∀ (l : List (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ φ →
      ContDiff ℝ ∞ (l.foldl (fun h i ↦ (partialDerivEuc i)^[α i] h) φ)
  | [], _, hφ => hφ
  | j :: tl, _, hφ => by
      rw [List.foldl_cons]
      exact foldl_partialDerivEuc_contDiff α tl (iterate_partialDerivEuc_contDiff j (α j) hφ)
/-- Smoothness of `multiIndexPartialDerivEuc` on $C^\infty(\mathbb{R}^d; \mathbb{R})$. -/
lemma contDiff_multiIndexPartialDerivEuc (α : Fin d → ℕ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (multiIndexPartialDerivEuc α φ) :=
  foldl_partialDerivEuc_contDiff α (List.finRange d) hφ
private lemma foldl_partialDerivEuc_tsupport_subset (α : Fin d → ℕ) :
    ∀ (l : List (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      tsupport (l.foldl (fun h i ↦ (partialDerivEuc i)^[α i] h) φ) ⊆ tsupport φ
  | [], _ => Subset.rfl
  | j :: tl, φ => by
      rw [List.foldl_cons]
      exact (foldl_partialDerivEuc_tsupport_subset α tl _).trans
        (iterate_partialDerivEuc_tsupport_subset j (α j) φ)
/-- Support inclusion $\mathrm{supp}(\partial^\alpha \varphi) \subseteq \mathrm{supp}(\varphi)$. -/
lemma tsupport_multiIndexPartialDerivEuc_subset (α : Fin d → ℕ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (multiIndexPartialDerivEuc α φ) ⊆ tsupport φ :=
  foldl_partialDerivEuc_tsupport_subset α (List.finRange d) φ
/-- Compact support preservation under `multiIndexPartialDerivEuc`. -/
lemma hasCompactSupport_multiIndexPartialDerivEuc (α : Fin d → ℕ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (multiIndexPartialDerivEuc α φ) :=
  HasCompactSupport.of_support_subset_isCompact hφ.isCompact
    ((subset_tsupport _).trans (tsupport_multiIndexPartialDerivEuc_subset α φ))
private lemma foldl_partialDerivEuc_comm_iterate (α : Fin d → ℕ) (k : Fin d) (m : ℕ) :
    ∀ (l : List (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ φ →
      l.foldl (fun h i ↦ (partialDerivEuc i)^[α i] h) ((partialDerivEuc k)^[m] φ) =
        (partialDerivEuc k)^[m] (l.foldl (fun h i ↦ (partialDerivEuc i)^[α i] h) φ)
  | [], _, _ => rfl
  | j :: tl, _, hφ => by
      rw [List.foldl_cons, List.foldl_cons, iterate_partialDerivEuc_comm j k (α j) m hφ]
      exact foldl_partialDerivEuc_comm_iterate α k m tl
        (iterate_partialDerivEuc_contDiff j (α j) hφ)
private lemma foldl_partialDerivEuc_add (α β : Fin d → ℕ) :
    ∀ (l : List (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ φ →
      l.foldl (fun h i ↦ (partialDerivEuc i)^[(α + β) i] h) φ =
        l.foldl (fun h i ↦ (partialDerivEuc i)^[α i] h)
          (l.foldl (fun h i ↦ (partialDerivEuc i)^[β i] h) φ)
  | [], _, _ => rfl
  | j :: tl, _, hφ => by
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, Pi.add_apply,
        Function.iterate_add_apply,
        foldl_partialDerivEuc_add α β tl (iterate_partialDerivEuc_contDiff j (α j)
          (iterate_partialDerivEuc_contDiff j (β j) hφ)),
        foldl_partialDerivEuc_comm_iterate β j (α j) tl
          (iterate_partialDerivEuc_contDiff j (β j) hφ)]
/-- Semigroup law $\partial^{\alpha + \beta} \varphi = \partial^\alpha (\partial^\beta \varphi)$
for $\varphi \in C^\infty(\mathbb{R}^d; \mathbb{R})$. -/
theorem multiIndexPartialDerivEuc_add (α β : Fin d → ℕ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    multiIndexPartialDerivEuc (α + β) φ =
      multiIndexPartialDerivEuc α (multiIndexPartialDerivEuc β φ) :=
  foldl_partialDerivEuc_add α β (List.finRange d) hφ
/-- Every non-zero multi-index partial derivative of a constant real function vanishes. -/
theorem multiIndexPartialDerivEuc_const_of_ne_zero {α : Fin d → ℕ} (hα : α ≠ 0) (c : ℝ) :
    multiIndexPartialDerivEuc α (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, 0 < α i := by
    by_contra hall; push Not at hall; exact hα (funext fun k ↦ Nat.le_zero.mp (hall k))
  let β : Fin d → ℕ := fun k ↦ if k = i then α k - 1 else α k
  have hα_eq : α = β + unitMultiIndex i := funext fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp [β]; omega
    · simp [β, hk]
  rw [hα_eq, multiIndexPartialDerivEuc_add β (unitMultiIndex i) contDiff_const,
    multiIndexPartialDerivEuc_unitMultiIndex, partialDerivEuc_const,
    multiIndexPartialDerivEuc_zero_fun]

/-- Classical $\alpha$-th multi-index partial derivative $\partial^\alpha m(\xi)$ of
$m : \mathbb{R}^d \to \mathbb{C}$. -/
noncomputable def complexMultiIndexPartialDeriv (α : Fin d → ℕ)
    (m : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (multiIndexPartialDerivEuc α (fun y ↦ (m y).re) ξ : ℂ) +
    Complex.I * (multiIndexPartialDerivEuc α (fun y ↦ (m y).im) ξ : ℂ)
/-- Definitional unfolding of `complexMultiIndexPartialDeriv`. -/
lemma complexMultiIndexPartialDeriv_def (α : Fin d → ℕ)
    (m : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    complexMultiIndexPartialDeriv α m ξ =
      (multiIndexPartialDerivEuc α (fun y ↦ (m y).re) ξ : ℂ) +
        Complex.I * (multiIndexPartialDerivEuc α (fun y ↦ (m y).im) ξ : ℂ) := rfl
/-- Real part of `complexMultiIndexPartialDeriv`. -/
@[simp, grind =] lemma complexMultiIndexPartialDeriv_re (α : Fin d → ℕ)
    (m : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (complexMultiIndexPartialDeriv α m ξ).re =
      multiIndexPartialDerivEuc α (fun y ↦ (m y).re) ξ := by simp [complexMultiIndexPartialDeriv]
/-- Imaginary part of `complexMultiIndexPartialDeriv`. -/
@[simp, grind =] lemma complexMultiIndexPartialDeriv_im (α : Fin d → ℕ)
    (m : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (complexMultiIndexPartialDeriv α m ξ).im =
      multiIndexPartialDerivEuc α (fun y ↦ (m y).im) ξ := by simp [complexMultiIndexPartialDeriv]
/-- Order-zero evaluation $\partial^0 m(\xi) = m(\xi)$. -/
@[simp] theorem complexMultiIndexPartialDeriv_zero (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    complexMultiIndexPartialDeriv 0 m ξ = m ξ := Complex.ext (by simp) (by simp)
/-- Every non-zero multi-index partial derivative of a constant complex symbol vanishes. -/
theorem complexMultiIndexPartialDeriv_const_of_ne_zero {α : Fin d → ℕ} (hα : α ≠ 0)
    (c : ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    complexMultiIndexPartialDeriv α (fun _ ↦ c) ξ = 0 := by
  simp [complexMultiIndexPartialDeriv, multiIndexPartialDerivEuc_const_of_ne_zero hα]

/-- Real smooth compactly supported test predicate $\varphi \in C_c^\infty(\Omega; \mathbb{R})$ on
$\Omega \subseteq \mathbb{R}^d$. -/
def IsSmoothCompactSupportedEucOn (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Ω
/-- Unfolding characterization of `IsSmoothCompactSupportedEucOn`. -/
@[simp, grind =] lemma isSmoothCompactSupportedEucOn_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSmoothCompactSupportedEucOn Ω φ ↔
      HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Ω := Iff.rfl
/-- Closure of `IsSmoothCompactSupportedEucOn` under `partialDerivEuc`. -/
lemma IsSmoothCompactSupportedEucOn.partialDerivEuc {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSmoothCompactSupportedEucOn Ω φ) (j : Fin d) :
    IsSmoothCompactSupportedEucOn Ω (TauCeti.PDE.partialDerivEuc j φ) :=
  ⟨hasCompactSupport_partialDerivEuc j hφ.1, contDiff_partialDerivEuc j hφ.2.1,
    (tsupport_partialDerivEuc_subset j φ).trans hφ.2.2⟩
/-- Closure of `IsSmoothCompactSupportedEucOn` under `multiIndexPartialDerivEuc`. -/
lemma IsSmoothCompactSupportedEucOn.multiIndexPartialDerivEuc {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSmoothCompactSupportedEucOn Ω φ) (α : Fin d → ℕ) :
    IsSmoothCompactSupportedEucOn Ω (TauCeti.PDE.multiIndexPartialDerivEuc α φ) :=
  ⟨hasCompactSupport_multiIndexPartialDerivEuc α hφ.1, contDiff_multiIndexPartialDerivEuc α hφ.2.1,
    (tsupport_multiIndexPartialDerivEuc_subset α φ).trans hφ.2.2⟩

/-- Real $\alpha$-th multi-index weak derivative on $\Omega \subseteq \mathbb{R}^d$. -/
def HasEuclideanMultiIndexWeakDeriv (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : Fin d → ℕ)
    (u w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn w Ω volume ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsSmoothCompactSupportedEucOn Ω φ →
      ∫ x in Ω, u x * multiIndexPartialDerivEuc α φ x =
        (-1 : ℝ) ^ multiIndexAbs α * ∫ x in Ω, w x * φ x
/-- Distributional pairing characterization of `HasEuclideanMultiIndexWeakDeriv`. -/
@[simp, grind =] lemma hasEuclideanMultiIndexWeakDeriv_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {α : Fin d → ℕ} {u w : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasEuclideanMultiIndexWeakDeriv Ω α u w ↔
      LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn w Ω volume ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsSmoothCompactSupportedEucOn Ω φ →
          ∫ x in Ω, u x * multiIndexPartialDerivEuc α φ x =
            (-1 : ℝ) ^ multiIndexAbs α * ∫ x in Ω, w x * φ x := Iff.rfl
/-- The zero function on $\mathbb{R}^d$ has zero $\alpha$-th weak derivative on every $\Omega$. -/
lemma hasEuclideanMultiIndexWeakDeriv_zero_fun (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (α : Fin d → ℕ) : HasEuclideanMultiIndexWeakDeriv Ω α 0 0 :=
  ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ _ ↦ by simp⟩
/-- Invariance of `HasEuclideanMultiIndexWeakDeriv` under almost-everywhere equality. -/
theorem HasEuclideanMultiIndexWeakDeriv.congr_ae {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {α : Fin d → ℕ} {u₁ w₁ u₂ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasEuclideanMultiIndexWeakDeriv Ω α u₁ w₁)
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) (hw : w₁ =ᵐ[volume.restrict Ω] w₂) :
    HasEuclideanMultiIndexWeakDeriv Ω α u₂ w₂ :=
  ⟨h.1.congr hu, h.2.1.congr hw, fun φ hφ ↦
    (integral_congr_ae (hu.symm.mono fun x hx ↦
      congrArg (· * multiIndexPartialDerivEuc α φ x) hx)).trans
      ((h.2.2 φ hφ).trans (congrArg _ (integral_congr_ae (hw.mono fun x hx ↦
        congrArg (· * φ x) hx))))⟩
/-- Almost-everywhere uniqueness of real $\alpha$-th Euclidean weak derivatives on open $\Omega$. -/
theorem HasEuclideanMultiIndexWeakDeriv.ae_eq {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {α : Fin d → ℕ} {u w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : HasEuclideanMultiIndexWeakDeriv Ω α u w₁)
    (h₂ : HasEuclideanMultiIndexWeakDeriv Ω α u w₂) : w₁ =ᵐ[volume.restrict Ω] w₂ := by
  have hzero : ∀ᵐ x ∂volume, x ∈ Ω → (w₁ - w₂) x = 0 := by
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h₁.2.1.sub h₂.2.1)
      fun φ hφ_cd hφ_cs hφ_sub ↦ ?_
    have hφ : IsSmoothCompactSupportedEucOn Ω φ := ⟨hφ_cs, hφ_cd, hφ_sub⟩
    have hint_eq : (∫ x in Ω, w₁ x * φ x) = ∫ x in Ω, w₂ x * φ x :=
      mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) ((h₁.2.2 φ hφ).symm.trans (h₂.2.2 φ hφ))
    have hi₁ : IntegrableOn (fun x ↦ w₁ x * φ x) Ω volume := by
      simpa only [smul_eq_mul] using (h₁.2.1.integrable_smul_right_of_hasCompactSupport
        hφ_cd.continuous.continuousOn hφ_cs hφ_sub).integrableOn (s := Ω)
    have hi₂ : IntegrableOn (fun x ↦ w₂ x * φ x) Ω volume := by
      simpa only [smul_eq_mul] using (h₂.2.1.integrable_smul_right_of_hasCompactSupport
        hφ_cd.continuous.continuousOn hφ_cs hφ_sub).integrableOn (s := Ω)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ_sub hm)]]
    have hcongr : (fun x ↦ φ x • (w₁ - w₂) x) = fun x ↦ w₁ x * φ x - w₂ x * φ x := by
      ext x; simp [mul_sub, mul_comm]
    rw [hcongr, integral_sub hi₁ hi₂, hint_eq, sub_self]
  exact (ae_restrict_iff' hΩ.measurableSet).mpr (hzero.mono fun x hx hxΩ ↦ sub_eq_zero.mp (hx hxΩ))
/-- Every constant real function on $\mathbb{R}^d$ has zero $\alpha$-th weak derivative when
$\alpha \ne 0$. -/
theorem hasEuclideanMultiIndexWeakDeriv_const_zero_of_ne {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {α : Fin d → ℕ} (hα : α ≠ 0) (c : ℝ) :
    HasEuclideanMultiIndexWeakDeriv Ω α (fun _ ↦ c) 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, 0 < α i := by
    by_contra hall; push Not at hall; exact hα (funext fun k ↦ Nat.le_zero.mp (hall k))
  refine ⟨locallyIntegrableOn_const c, locallyIntegrableOn_const 0, fun φ hφ ↦ ?_⟩
  simp only [Pi.zero_apply, zero_mul, integral_zero, mul_zero]
  let β : Fin d → ℕ := fun k ↦ if k = i then α k - 1 else α k
  have hα_eq : α = unitMultiIndex i + β := funext fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp [β]; omega
    · simp [β, hk]
  have hg := hφ.multiIndexPartialDerivEuc β
  rw [hα_eq, multiIndexPartialDerivEuc_add (unitMultiIndex i) β hφ.2.1,
    multiIndexPartialDerivEuc_unitMultiIndex, integral_const_mul]
  have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (μ := volume) (hg.2.1.of_le (by simp)) hg.1 (EuclideanSpace.single i 1)
  have hset : ∫ x in Ω, partialDerivEuc i (multiIndexPartialDerivEuc β φ) x =
      ∫ x, partialDerivEuc i (multiIndexPartialDerivEuc β φ) x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((hg.partialDerivEuc i).2.2 hm)
  rw [hset, show (fun x ↦ partialDerivEuc i (multiIndexPartialDerivEuc β φ) x) =
    fun x ↦ fderiv ℝ (multiIndexPartialDerivEuc β φ) x (EuclideanSpace.single i 1) from rfl,
    h0, mul_zero]

/-- Weak first and second spatial derivatives $(Dv, D^2 v)$ of a complex scalar field
$v : \mathbb{R}^n \to \mathbb{C}$ on all of $\mathbb{R}^n$. -/
def HasEuclideanWeakHessScalar (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → ℂ)
    (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n))
    (D2v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n × Fin n)) : Prop :=
  (∀ j : Fin n,
    HasEuclideanMultiIndexWeakDeriv univ (unitMultiIndex j)
      (fun x ↦ (v x).re) (fun x ↦ (Dv x j).re) ∧
    HasEuclideanMultiIndexWeakDeriv univ (unitMultiIndex j)
      (fun x ↦ (v x).im) (fun x ↦ (Dv x j).im)) ∧
  ∀ j k : Fin n,
    HasEuclideanMultiIndexWeakDeriv univ (unitMultiIndex j + unitMultiIndex k)
      (fun x ↦ (v x).re) (fun x ↦ (D2v x (j, k)).re) ∧
    HasEuclideanMultiIndexWeakDeriv univ (unitMultiIndex j + unitMultiIndex k)
      (fun x ↦ (v x).im) (fun x ↦ (D2v x (j, k)).im) ∧
    HasEuclideanMultiIndexWeakDeriv univ (unitMultiIndex k)
      (fun x ↦ (Dv x j).re) (fun x ↦ (D2v x (j, k)).re) ∧
    HasEuclideanMultiIndexWeakDeriv univ (unitMultiIndex k)
      (fun x ↦ (Dv x j).im) (fun x ↦ (D2v x (j, k)).im)
/-- Definitional equivalence for `HasEuclideanWeakHessScalar`. -/
@[simp, grind =] lemma hasEuclideanWeakHessScalar_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℂ}
    {Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {D2v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n × Fin n)} :
    HasEuclideanWeakHessScalar n v Dv D2v ↔
      (∀ j : Fin n,
        HasEuclideanMultiIndexWeakDeriv univ (unitMultiIndex j)
          (fun x ↦ (v x).re) (fun x ↦ (Dv x j).re) ∧
        HasEuclideanMultiIndexWeakDeriv univ (unitMultiIndex j)
          (fun x ↦ (v x).im) (fun x ↦ (Dv x j).im)) ∧
      ∀ j k : Fin n,
        HasEuclideanMultiIndexWeakDeriv univ (unitMultiIndex j + unitMultiIndex k)
          (fun x ↦ (v x).re) (fun x ↦ (D2v x (j, k)).re) ∧
        HasEuclideanMultiIndexWeakDeriv univ (unitMultiIndex j + unitMultiIndex k)
          (fun x ↦ (v x).im) (fun x ↦ (D2v x (j, k)).im) ∧
        HasEuclideanMultiIndexWeakDeriv univ (unitMultiIndex k)
          (fun x ↦ (Dv x j).re) (fun x ↦ (D2v x (j, k)).re) ∧
        HasEuclideanMultiIndexWeakDeriv univ (unitMultiIndex k)
          (fun x ↦ (Dv x j).im) (fun x ↦ (D2v x (j, k)).im) := Iff.rfl
/-- The zero scalar field on $\mathbb{R}^n$ satisfies `HasEuclideanWeakHessScalar`. -/
theorem hasEuclideanWeakHessScalar_zero (n : ℕ) : HasEuclideanWeakHessScalar n 0 0 0 :=
  ⟨fun _ ↦ ⟨hasEuclideanMultiIndexWeakDeriv_zero_fun univ _,
      hasEuclideanMultiIndexWeakDeriv_zero_fun univ _⟩,
    fun _ _ ↦ ⟨hasEuclideanMultiIndexWeakDeriv_zero_fun univ _,
      hasEuclideanMultiIndexWeakDeriv_zero_fun univ _,
      hasEuclideanMultiIndexWeakDeriv_zero_fun univ _,
      hasEuclideanMultiIndexWeakDeriv_zero_fun univ _⟩⟩

end EuclideanWeakDerivatives

/-! ### Positive and Negative Non-Degeneracy Witnesses -/

section Witnesses

open MeasureTheory Set
open scoped ContDiff

/-- Positive solenoidal smooth compactly supported witness for `HasWeakSpatialHessVec` on any
nonempty open set $\Omega \subseteq \mathbb{R}^3$. -/
theorem exists_not_ae_zero_hasWeakSpatialHessVec {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) :
    ∃ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C),
      ¬ (u =ᵐ[volume.restrict Ω] 0) ∧ (∀ x : Euclid3, divOfGrad (Du x) = 0) ∧
      HasWeakSpatialHessVec Ω u Du D2u := by
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  refine ⟨curlBumpVec3 χ, classicalGradVec3C (curlBumpVec3 χ),
    classicalHessVec3C (curlBumpVec3 χ),
    fun hae ↦ hd_ne 2 (hae.mono fun x hx ↦ by
      have h1 : curlBumpVec3 χ x 1 = 0 := congrArg (fun v : Vec3C ↦ v 1) hx
      exact Complex.ofReal_eq_zero.mp (by simpa using h1)),
    divOfGrad_classicalGrad_curlBumpVec3 hχ.2.1,
    hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn (isSmoothCompactVec3TestOn_curlBumpVec3 hχ)⟩

/-- Negative witness for `HasWeakSpatialHessVec`: $0$ has no nonzero constant weak Hessian. -/
theorem not_hasWeakSpatialHessVec_zero_const {Ω : Set Euclid3} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ HasWeakSpatialHessVec Ω 0 0 (fun _ ↦ EuclideanSpace.single (0, 0, 0) 1) := by
  intro h
  have hae := (h.2 0 0 0).2.1.ae_eq hΩ (hasMultiIndexWeakDeriv_zero_fun Ω (unitMultiIndex 0))
  rcases hne with ⟨x₀, hx₀⟩
  have heq := Measure.eqOn_open_of_ae_eq hae hΩ continuousOn_const continuousOn_const hx₀
  simp at heq

/-- Positive witness for `HasWeakSpatialGradVec` on nonempty open $\Omega$. -/
theorem exists_not_ae_zero_hasWeakSpatialGradVec {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) :
    ∃ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C),
      ¬ (u =ᵐ[volume.restrict Ω] 0) ∧ HasWeakSpatialGradVec Ω u Du := by
  obtain ⟨u, Du, _, hu_ne, _, hhess⟩ := exists_not_ae_zero_hasWeakSpatialHessVec hΩ hne
  exact ⟨u, Du, hu_ne, hhess.1⟩

/-- Negative witness for `HasWeakSpatialGradVec`: $0$ has no nonzero constant weak gradient. -/
theorem not_hasWeakSpatialGradVec_zero_const {Ω : Set Euclid3} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ HasWeakSpatialGradVec Ω 0 (fun _ ↦ EuclideanSpace.single (0, 0) 1) :=
  fun h ↦ not_hasComplexMultiIndexWeakDeriv_zero_one hΩ hne 0
    (by simpa [PiLp.single_apply] using h 0 0)

/-- Positive witness for `IsZeroMeanOn` on any nonempty open set $U \subseteq \mathbb{R}^3$. -/
theorem exists_not_ae_zero_isZeroMeanOn {U : Set Euclid3} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ h : Euclid3 → ℂ, ¬ (h =ᵐ[volume.restrict U] 0) ∧ IsZeroMeanOn U h := by
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hU hne
  have hd0 := hχ.partialDerivReal 0
  have hint : IntegrableOn (fun x ↦ (partialDerivReal 0 χ x : ℂ)) U volume :=
    Complex.ofRealCLM.integrable_comp
      (hd0.2.1.continuous.integrable_of_hasCompactSupport hd0.1).integrableOn
  have hio : ∫ x in U, (partialDerivReal 0 χ x : ℂ) =
      Complex.ofReal (∫ x in U, partialDerivReal 0 χ x) := integral_ofReal
  refine ⟨fun x ↦ (partialDerivReal 0 χ x : ℂ),
    fun hae ↦ hd_ne 0 (hae.mono fun _ hx ↦ Complex.ofReal_eq_zero.mp hx), hint, ?_⟩
  rw [hio, setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn hχ 0, Complex.ofReal_zero]

/-- Negative witness for `IsZeroMeanOn`: constant $1$ on $B(0, 1)$ does not have zero mean. -/
theorem not_isZeroMeanOn_const_one_ball :
    ¬ IsZeroMeanOn (Metric.ball (0 : Euclid3) 1) (fun _ ↦ 1) := by
  rintro ⟨_, hzero⟩
  have hvol : 0 < (volume (Metric.ball (0 : Euclid3) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hint : ∫ _x in Metric.ball (0 : Euclid3) 1, (1 : ℂ) =
      Complex.ofReal (volume (Metric.ball (0 : Euclid3) 1)).toReal := by simp [Measure.real]
  rw [hint, Complex.ofReal_eq_zero] at hzero; linarith

/-- Positive witness for `HasEuclideanWeakHessScalar` on $\mathbb{R}^n$. -/
theorem exists_not_ae_zero_hasEuclideanWeakHessScalar (n : ℕ) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℂ)
      (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n))
      (D2v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n × Fin n)),
      ¬ (v =ᵐ[volume] 0) ∧ HasEuclideanWeakHessScalar n v Dv D2v := by
  have hu_ne (j : Fin n) : unitMultiIndex j ≠ 0 := fun h ↦ by
    have h1 := congrFun h j; simp at h1
  have hu2_ne (j k : Fin n) : unitMultiIndex j + unitMultiIndex k ≠ 0 := fun h ↦ by
    have h1 := congrFun h j; simp at h1
  refine ⟨fun _ ↦ 1, 0, 0, fun hae ↦ ?_,
    fun j ↦ ⟨hasEuclideanMultiIndexWeakDeriv_const_zero_of_ne (hu_ne j) 1,
      hasEuclideanMultiIndexWeakDeriv_zero_fun univ _⟩,
    fun j k ↦ ⟨hasEuclideanMultiIndexWeakDeriv_const_zero_of_ne (hu2_ne j k) 1,
      hasEuclideanMultiIndexWeakDeriv_zero_fun univ _,
      hasEuclideanMultiIndexWeakDeriv_zero_fun univ _,
      hasEuclideanMultiIndexWeakDeriv_zero_fun univ _⟩⟩
  exact one_ne_zero (congrFun (Measure.eq_of_ae_eq hae continuous_const continuous_const) 0)

/-- Negative witness for `HasEuclideanWeakHessScalar` on $\mathbb{R}^n$ ($n \ge 1$). -/
theorem not_hasEuclideanWeakHessScalar_const_one (n : ℕ) [NeZero n] :
    ¬ HasEuclideanWeakHessScalar n (fun _ ↦ 1) (fun _ ↦ EuclideanSpace.single 0 1) 0 := by
  intro h
  have hne : unitMultiIndex (0 : Fin n) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 0; simp at h1
  have hae := (h.1 0).1.ae_eq isOpen_univ (hasEuclideanMultiIndexWeakDeriv_const_zero_of_ne hne 1)
  rw [Measure.restrict_univ] at hae
  have h00 := congrFun (Measure.eq_of_ae_eq hae continuous_const continuous_const) 0
  simp at h00

end Witnesses

end TauCeti.PDE
