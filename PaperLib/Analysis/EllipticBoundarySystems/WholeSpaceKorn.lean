/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hilbert--Schmidt Symmetric Strain and Whole-Space Korn Inequality

Under standard Lean axioms, linear-algebraic and whole-space Sobolev foundations for Korn's second
inequality:

1. **Symmetric part and Hilbert--Schmidt norm (`symmPartOp`, `hsNormSq`)**: defines the symmetric
   part `½ (A + A*)` and squared Frobenius norm `∑ i, ‖A (b i)‖²` on finite-dimensional real inner
   product spaces, proving basis independence, adjoint invariance, orthogonal conjugation
   invariance, operator-norm comparison, rank-one formula, and quadratic sum estimates.
2. **Whole-space Korn's first inequality for compactly supported Lipschitz vector fields**:
   `integral_hsNormSq_le_two_mul_symm_of_lipschitz` embeds globally Lipschitz compactly supported
   vector fields into `W^{1,2}(H)` via `LocallyLipschitzOn.hasWeakFDerivOn`, applies density of
   test functions (`W1p.mem_w1p0Submodule_top`), and uses double integration by parts to prove
   `∫ ‖Df‖_HS² ≤ 2 ∫ ‖symmPartOp (Df)‖_HS²`.

## Main declarations

* `TauCeti.PDE.symmPartOp`, `TauCeti.PDE.hsNormSq` and their algebraic/geometric properties.
* `TauCeti.PDE.integral_hsNormSq_le_two_mul_symm_of_lipschitz`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv NNReal Topology

/-! ### Section 1: Symmetric Part and Hilbert--Schmidt Norm -/

section HsNormBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared Hilbert--Schmidt (Frobenius) norm of `A : H →L[ℝ] H` with respect to an orthonormal
basis `b`. -/
def hsNormSq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ H) (A : H →L[ℝ] H) : ℝ :=
  ∑ i : ι, ‖A (b i)‖ ^ 2

/-- `hsNormSq` is nonnegative. -/
theorem hsNormSq_nonneg {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ H) (A : H →L[ℝ] H) :
    0 ≤ hsNormSq b A :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `hsNormSq` vanishes at zero. -/
@[simp] theorem hsNormSq_zero {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ H) :
    hsNormSq b 0 = 0 := by
  simp [hsNormSq]

/-- `hsNormSq` is continuous in the operator argument. -/
theorem continuous_hsNormSq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ H) :
    Continuous (hsNormSq b) := by
  unfold hsNormSq
  fun_prop

/-- Matrix-entry expansion of `hsNormSq` via Parseval's identity. -/
theorem hsNormSq_eq_sum_inner_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (A : H →L[ℝ] H) :
    hsNormSq b A = ∑ i : ι, ∑ j : ι, ⟪A (b i), b j⟫_ℝ ^ 2 := by
  unfold hsNormSq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← b.sum_sq_inner_left (A (b i))]

/-- Operator norm squared is bounded by the squared Hilbert--Schmidt norm. -/
theorem opNorm_sq_le_hsNormSq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (A : H →L[ℝ] H) :
    ‖A‖ ^ 2 ≤ hsNormSq b A := by
  have hle : ‖A‖ ≤ Real.sqrt (hsNormSq b A) := by
    refine ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg _) fun v ↦ ?_
    have hsq : ‖A v‖ ^ 2 ≤ hsNormSq b A * ‖v‖ ^ 2 := by
      have hrepr : A v = ∑ i : ι, ⟪b i, v⟫_ℝ • A (b i) := by
        conv_lhs => rw [← b.sum_repr' v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
      have hnorm : ‖A v‖ ≤ ∑ i : ι, |⟪b i, v⟫_ℝ| * ‖A (b i)‖ := by
        rw [hrepr]
        calc ‖∑ i : ι, ⟪b i, v⟫_ℝ • A (b i)‖
            ≤ ∑ i : ι, ‖⟪b i, v⟫_ℝ • A (b i)‖ := norm_sum_le _ _
          _ = ∑ i : ι, |⟪b i, v⟫_ℝ| * ‖A (b i)‖ :=
              Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun i ↦ |⟪b i, v⟫_ℝ|) (fun i ↦ ‖A (b i)‖)
      have hsum_v : ∑ i : ι, |⟪b i, v⟫_ℝ| ^ 2 = ‖v‖ ^ 2 := by
        simp_rw [sq_abs]
        exact b.sum_sq_inner_right v
      calc ‖A v‖ ^ 2
          ≤ (∑ i : ι, |⟪b i, v⟫_ℝ| * ‖A (b i)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ ≤ (∑ i : ι, |⟪b i, v⟫_ℝ| ^ 2) * (∑ i : ι, ‖A (b i)‖ ^ 2) := hcs
        _ = ‖v‖ ^ 2 * hsNormSq b A := by rw [hsum_v]; rfl
        _ = hsNormSq b A * ‖v‖ ^ 2 := mul_comm _ _
    have hsq2 : ‖A v‖ ^ 2 ≤ (Real.sqrt (hsNormSq b A) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hsNormSq_nonneg b A)]
      exact hsq
    exact le_of_sq_le_sq hsq2 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  calc ‖A‖ ^ 2
      ≤ (Real.sqrt (hsNormSq b A)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = hsNormSq b A := Real.sq_sqrt (hsNormSq_nonneg b A)

/-- Squared Hilbert--Schmidt norm is bounded by dimension times squared operator norm. -/
theorem hsNormSq_le_card_mul_opNorm_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (A : H →L[ℝ] H) :
    hsNormSq b A ≤ (Fintype.card ι : ℝ) * ‖A‖ ^ 2 := by
  unfold hsNormSq
  calc ∑ i : ι, ‖A (b i)‖ ^ 2
      ≤ ∑ _i : ι, ‖A‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : ‖A (b i)‖ ≤ ‖A‖ := by
          simpa only [b.orthonormal.1 i, mul_one] using ContinuousLinearMap.le_opNorm A (b i)
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (Fintype.card ι : ℝ) * ‖A‖ ^ 2 := by simp

/-- Quadratic triangle inequality for `hsNormSq`. -/
theorem hsNormSq_add_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (A B : H →L[ℝ] H) :
    hsNormSq b (A + B) ≤ 2 * hsNormSq b A + 2 * hsNormSq b B := by
  unfold hsNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : ‖(A + B) (b i)‖ ≤ ‖A (b i)‖ + ‖B (b i)‖ := norm_add_le _ _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖A (b i)‖ - ‖B (b i)‖)]

/-- Cauchy--Schwarz inequality for the `hsNormSq` of a finite sum of operators. -/
theorem hsNormSq_sum_le {ι α : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (s : Finset α) (A : α → H →L[ℝ] H) :
    hsNormSq b (∑ x ∈ s, A x) ≤ (s.card : ℝ) * ∑ x ∈ s, hsNormSq b (A x) := by
  unfold hsNormSq
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : ‖(∑ x ∈ s, A x) (b i)‖ ≤ ∑ x ∈ s, ‖A x (b i)‖ := by
    rw [sum_apply]
    exact norm_sum_le _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖A x (b i)‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

end HsNormBasic

section SymmPartLinearAlgebra

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [FiniteDimensional ℝ H']

/-- The symmetric part `½ (A + A*)` of a continuous linear operator on a finite-dimensional real
inner product space. -/
def symmPartOp (A : H →L[ℝ] H) : H →L[ℝ] H :=
  (1 / 2 : ℝ) • (A + ContinuousLinearMap.adjoint A)

/-- Inner-product characterization of `symmPartOp A`. -/
theorem inner_symmPartOp (A : H →L[ℝ] H) (u v : H) :
    ⟪symmPartOp A u, v⟫_ℝ = (1 / 2 : ℝ) * (⟪A u, v⟫_ℝ + ⟪u, A v⟫_ℝ) := by
  simp only [symmPartOp, smul_apply, add_apply, inner_smul_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, conj_trivial]

/-- `symmPartOp` is additive. -/
theorem symmPartOp_add (A B : H →L[ℝ] H) :
    symmPartOp (A + B) = symmPartOp A + symmPartOp B := by
  simp only [symmPartOp, map_add, smul_add]
  abel

/-- `symmPartOp` respects scalar multiplication. -/
theorem symmPartOp_smul (c : ℝ) (A : H →L[ℝ] H) :
    symmPartOp (c • A) = c • symmPartOp A := by
  simp only [symmPartOp, map_smul, smul_add, smul_comm c (1 / 2 : ℝ)]

/-- `symmPartOp` vanishes at zero. -/
@[simp] theorem symmPartOp_zero : symmPartOp (0 : H →L[ℝ] H) = 0 := by
  simp [symmPartOp]

/-- `symmPartOp` commutes with conjugation by a linear isometry equivalence. -/
theorem symmPartOp_conj_isometry (e : H ≃ₗᵢ[ℝ] H') (A : H →L[ℝ] H) :
    symmPartOp ((e.toContinuousLinearEquiv : H →L[ℝ] H').comp
        (A.comp (e.symm.toContinuousLinearEquiv : H' →L[ℝ] H))) =
      (e.toContinuousLinearEquiv : H →L[ℝ] H').comp
        ((symmPartOp A).comp (e.symm.toContinuousLinearEquiv : H' →L[ℝ] H)) := by
  apply ContinuousLinearMap.ext; intro u
  apply ext_inner_right ℝ; intro v
  rw [inner_symmPartOp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  have h1 : ⟪e (A (e.symm u)), v⟫_ℝ = ⟪A (e.symm u), e.symm v⟫_ℝ := by
    rw [← e.inner_map_map, e.apply_symm_apply]
  have h2 : ⟪u, e (A (e.symm v))⟫_ℝ = ⟪e.symm u, A (e.symm v)⟫_ℝ := by
    rw [← e.inner_map_map, e.apply_symm_apply]
  have h3 : ⟪e (symmPartOp A (e.symm u)), v⟫_ℝ = ⟪symmPartOp A (e.symm u), e.symm v⟫_ℝ := by
    rw [← e.inner_map_map, e.apply_symm_apply]
  rw [h1, h2, h3, inner_symmPartOp]

/-- `symmPartOp` is continuous as a map `(H →L[ℝ] H) → (H →L[ℝ] H)`. -/
theorem continuous_symmPartOp : Continuous (symmPartOp (H := H)) := by
  unfold symmPartOp
  exact ((continuous_id (X := H →L[ℝ] H)).add ContinuousLinearMap.adjoint.continuous).const_smul
    (1 / 2 : ℝ)

/-- `hsNormSq` is invariant under taking the adjoint. -/
theorem hsNormSq_adjoint {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ H) (A : H →L[ℝ] H) :
    hsNormSq b (ContinuousLinearMap.adjoint A) = hsNormSq b A := by
  rw [hsNormSq_eq_sum_inner_sq, hsNormSq_eq_sum_inner_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- `hsNormSq` is independent of the choice of orthonormal basis. -/
theorem hsNormSq_eq_hsNormSq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ H) (b₂ : OrthonormalBasis ι₂ ℝ H) (A : H →L[ℝ] H) :
    hsNormSq b₁ A = hsNormSq b₂ A := by
  calc hsNormSq b₁ A
      = ∑ i : ι₁, ∑ j : ι₂, ⟪A (b₁ i), b₂ j⟫_ℝ ^ 2 := by
        unfold hsNormSq
        exact Finset.sum_congr rfl fun i _ ↦ (b₂.sum_sq_inner_left (A (b₁ i))).symm
    _ = ∑ j : ι₂, ∑ i : ι₁, ⟪ContinuousLinearMap.adjoint A (b₂ j), b₁ i⟫_ℝ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    _ = hsNormSq b₂ (ContinuousLinearMap.adjoint A) := by
        unfold hsNormSq
        exact Finset.sum_congr rfl fun j _ ↦ b₁.sum_sq_inner_left _
    _ = hsNormSq b₂ A := hsNormSq_adjoint b₂ A

omit [FiniteDimensional ℝ H] in
/-- `hsNormSq` is invariant under orthogonal conjugation by a linear isometry equivalence. -/
theorem hsNormSq_conj_isometry {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : H ≃ₗᵢ[ℝ] H') (b : OrthonormalBasis ι ℝ H) (b' : OrthonormalBasis ι' ℝ H')
    (A : H →L[ℝ] H) :
    hsNormSq b' ((e.toContinuousLinearEquiv : H →L[ℝ] H').comp
        (A.comp (e.symm.toContinuousLinearEquiv : H' →L[ℝ] H))) = hsNormSq b A := by
  rw [hsNormSq_eq_hsNormSq b' (b.map e)]
  unfold hsNormSq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [OrthonormalBasis.map_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map]

/-- The symmetric part does not increase the squared Hilbert--Schmidt norm. -/
theorem hsNormSq_symmPartOp_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (A : H →L[ℝ] H) :
    hsNormSq b (symmPartOp A) ≤ hsNormSq b A := by
  have h1 : hsNormSq b (symmPartOp A) ≤
      (1 / 2 : ℝ) * (hsNormSq b A + hsNormSq b (ContinuousLinearMap.adjoint A)) := by
    unfold hsNormSq
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpt : ‖symmPartOp A (b i)‖ ≤
        (1 / 2 : ℝ) * (‖A (b i)‖ + ‖ContinuousLinearMap.adjoint A (b i)‖) := by
      simp only [symmPartOp, smul_apply, add_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpt 2
    nlinarith [sq_nonneg (‖A (b i)‖ - ‖ContinuousLinearMap.adjoint A (b i)‖)]
  rw [hsNormSq_adjoint] at h1
  linarith

/-- Squared Hilbert--Schmidt norm of a rank-one operator `ℓ.smulRight v`. -/
theorem hsNormSq_smulRight {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (ℓ : H →L[ℝ] ℝ) (v : H) :
    hsNormSq b (ℓ.smulRight v) = ‖ℓ‖ ^ 2 * ‖v‖ ^ 2 := by
  unfold hsNormSq
  have hsum : ∑ i : ι, ‖(ℓ.smulRight v) (b i)‖ ^ 2 = (∑ i : ι, ℓ (b i) ^ 2) * ‖v‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsum]
  congr 1
  have hdual : ∀ i : ι, ℓ (b i) = ⟪(InnerProductSpace.toDual ℝ H).symm ℓ, b i⟫_ℝ := fun i ↦ by
    rw [InnerProductSpace.toDual_symm_apply]
  simp_rw [hdual]
  rw [b.sum_sq_inner_left, LinearIsometryEquiv.norm_map]

end SymmPartLinearAlgebra

/-! ### Section 2: Whole-Space Korn First Inequality for Lipschitz Vector Fields -/

section WholeSpaceKorn

private theorem two_mul_sum_symm_sq_fin {ι H : Type*} [Fintype ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (A : ι → ι → H)
    (hswap : ∀ i j : ι, ⟪A i j, A j i⟫_ℝ = ⟪A i i, A j j⟫_ℝ) :
    2 * ∑ i : ι, ∑ j : ι, ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 + ‖∑ i : ι, A i i‖ ^ 2 := by
  have hexp : ∀ i j : ι, 2 * ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖A i j‖ ^ 2 + (1 / 2 : ℝ) * ‖A j i‖ ^ 2 + ⟪A i j, A j i⟫_ℝ := fun i j ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow,
      norm_add_sq_real]
    ring
  have hsymm : ∑ i : ι, ∑ j : ι, ‖A j i‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 :=
    Finset.sum_comm
  have hdiv : ‖∑ i : ι, A i i‖ ^ 2 = ∑ i : ι, ∑ j : ι, ⟪A i i, A j j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  calc 2 * ∑ i : ι, ∑ j : ι, ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2
      = ∑ i : ι, ∑ j : ι, 2 * ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 := by
        simp_rw [Finset.mul_sum]
    _ = ∑ i : ι, ∑ j : ι,
          ((1 / 2 : ℝ) * ‖A i j‖ ^ 2 + (1 / 2 : ℝ) * ‖A j i‖ ^ 2 + ⟪A i j, A j i⟫_ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hexp i j
    _ = (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2) +
          (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, ‖A j i‖ ^ 2) +
          ∑ i : ι, ∑ j : ι, ⟪A i j, A j i⟫_ℝ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 + ∑ i : ι, ∑ j : ι, ⟪A i i, A j j⟫_ℝ := by
        rw [hsymm]
        have hcross : ∑ i : ι, ∑ j : ι, ⟪A i j, A j i⟫_ℝ =
            ∑ i : ι, ∑ j : ι, ⟪A i i, A j j⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hswap i j
        rw [hcross]; ring
    _ = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 + ‖∑ i : ι, A i i‖ ^ 2 := by rw [hdiv]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

/-- Directional partial derivative operator `u ↦ ⟪∇u, v⟫` on `W^{1,2}(H)`. -/
private def w1pTopDirDerivL (v : H) :
    W1p volume (⊤ : Opens H) 2 →L[ℝ] Lp ℝ 2 (volume.restrict ((⊤ : Opens H) : Set H)) :=
  ((innerSL ℝ v).compLpL 2 (volume.restrict ((⊤ : Opens H) : Set H))).comp W1p.gradient

private theorem w1pTopDirDerivL_apply_ae (v : H) (u : W1p volume (⊤ : Opens H) 2) :
    ∀ᵐ x ∂volume.restrict ((⊤ : Opens H) : Set H),
      w1pTopDirDerivL v u x = ⟪W1p.gradient u x, v⟫_ℝ := by
  rw [w1pTopDirDerivL, ContinuousLinearMap.comp_apply]
  filter_upwards [(innerSL ℝ v).coeFn_compLpL (W1p.gradient u)] with x hx
  rw [hx, innerSL_apply_apply, real_inner_comm]

private theorem w1pTopDirDerivL_ofTestFunctionₗ_ae (v : H) (φ : 𝓓((⊤ : Opens H), ℝ)) :
    ∀ᵐ x ∂volume.restrict ((⊤ : Opens H) : Set H),
      w1pTopDirDerivL v (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 φ) x =
        (∂_{v} φ : 𝓓((⊤ : Opens H), ℝ)) x := by
  filter_upwards [w1pTopDirDerivL_apply_ae v (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 φ),
    gradientTestFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens H)) 2 φ] with x hx1 hx2
  rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2]
  have hgrad : ⟪∇ (φ : H → ℝ) x, v⟫_ℝ = fderiv ℝ (φ : H → ℝ) x v := by
    have h := congrArg (fun L : StrongDual ℝ H ↦ L v)
      (toDual_gradient (f := (φ : H → ℝ)) (x := x))
    simpa only [InnerProductSpace.toDual_apply_apply] using h
  rw [hgrad, ← TestFunction.lineDerivOp_apply_eq_fderiv]

private theorem integral_lineDerivOp_mul_testFunction_top (α β : 𝓓((⊤ : Opens H), ℝ)) (v : H) :
    ∫ x, (∂_{v} α : 𝓓((⊤ : Opens H), ℝ)) x * β x =
      -∫ x, α x * (∂_{v} β : 𝓓((⊤ : Opens H), ℝ)) x := by
  have hweak := (hasWeakFDerivOn_testFunction (μ := volume) β).hasWeakLineDerivOn v
  have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul α
  have h1 : ∀ x, lineDeriv ℝ (α : H → ℝ) x v • β x =
      (∂_{v} α : 𝓓((⊤ : Opens H), ℝ)) x * β x := fun x ↦ by
    rw [TestFunction.lineDerivOp_apply, smul_eq_mul]
  have h2 : ∀ x, α x • innerSL ℝ (∇ (β : H → ℝ) x) v =
      α x * (∂_{v} β : 𝓓((⊤ : Opens H), ℝ)) x := fun x ↦ by
    rw [smul_eq_mul, TestFunction.lineDerivOp_apply_eq_fderiv, innerSL_apply_apply]
    have h := congrArg (fun L : StrongDual ℝ H ↦ L v)
      (toDual_gradient (f := (β : H → ℝ)) (x := x))
    have hgrad : ⟪∇ (β : H → ℝ) x, v⟫_ℝ = fderiv ℝ (β : H → ℝ) x v := by
      simpa only [InnerProductSpace.toDual_apply_apply] using h
    rw [hgrad]
  simpa only [h1, h2] using hibp

private theorem inner_w1pTopDirDerivL_swap_testFunction (v w : H)
    (φ ψ : 𝓓((⊤ : Opens H), ℝ)) :
    ⟪w1pTopDirDerivL w (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 φ),
        w1pTopDirDerivL v (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 ψ)⟫_ℝ =
      ⟪w1pTopDirDerivL v (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 φ),
        w1pTopDirDerivL w (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 ψ)⟫_ℝ := by
  have hinner_eq (a b : H) :
      ⟪w1pTopDirDerivL a (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 φ),
          w1pTopDirDerivL b (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 ψ)⟫_ℝ =
        ∫ x, (∂_{a} φ : 𝓓((⊤ : Opens H), ℝ)) x * (∂_{b} ψ : 𝓓((⊤ : Opens H), ℝ)) x := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪w1pTopDirDerivL a (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 φ) x,
          w1pTopDirDerivL b (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 ψ) x⟫_ℝ) =ᵐ[
        volume.restrict ((⊤ : Opens H) : Set H)]
        fun x ↦ (∂_{a} φ : 𝓓((⊤ : Opens H), ℝ)) x * (∂_{b} ψ : 𝓓((⊤ : Opens H), ℝ)) x := by
      filter_upwards [w1pTopDirDerivL_ofTestFunctionₗ_ae a φ,
        w1pTopDirDerivL_ofTestFunctionₗ_ae b ψ] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae, Opens.coe_top, Measure.restrict_univ]
  rw [hinner_eq w v, hinner_eq v w]
  calc ∫ x, (∂_{w} φ : 𝓓((⊤ : Opens H), ℝ)) x * (∂_{v} ψ : 𝓓((⊤ : Opens H), ℝ)) x
      = -∫ x, φ x * (∂_{w} (∂_{v} ψ) : 𝓓((⊤ : Opens H), ℝ)) x :=
        integral_lineDerivOp_mul_testFunction_top φ (∂_{v} ψ) w
    _ = -∫ x, φ x * (∂_{v} (∂_{w} ψ) : 𝓓((⊤ : Opens H), ℝ)) x := by
        rw [TestFunction.lineDerivOp_comm ψ w v]
    _ = ∫ x, (∂_{v} φ : 𝓓((⊤ : Opens H), ℝ)) x * (∂_{w} ψ : 𝓓((⊤ : Opens H), ℝ)) x :=
        (integral_lineDerivOp_mul_testFunction_top φ (∂_{w} ψ) v).symm

/-- Cross-partial `L²` inner product swap for all functions in `W^{1,2}(H)`. -/
private theorem inner_w1pTopDirDerivL_swap (v w : H)
    (u₁ u₂ : W1p volume (⊤ : Opens H) 2) :
    ⟪w1pTopDirDerivL w u₁, w1pTopDirDerivL v u₂⟫_ℝ =
      ⟪w1pTopDirDerivL v u₁, w1pTopDirDerivL w u₂⟫_ℝ := by
  have h1 : u₁ ∈ w1p0Submodule volume (⊤ : Opens H) 2 :=
    W1p.mem_w1p0Submodule_top (by norm_num) u₁
  have h2 : u₂ ∈ w1p0Submodule volume (⊤ : Opens H) 2 :=
    W1p.mem_w1p0Submodule_top (by norm_num) u₂
  have hstep1 (ψ : 𝓓((⊤ : Opens H), ℝ)) :
      ⟪w1pTopDirDerivL w u₁,
          w1pTopDirDerivL v (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 ψ)⟫_ℝ =
        ⟪w1pTopDirDerivL v u₁,
          w1pTopDirDerivL w (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 ψ)⟫_ℝ := by
    let s₁ : Set (W1p volume (⊤ : Opens H) 2) := {y₁ |
      ⟪w1pTopDirDerivL w y₁,
        w1pTopDirDerivL v (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 ψ)⟫_ℝ =
      ⟪w1pTopDirDerivL v y₁,
        w1pTopDirDerivL w (W1p.ofTestFunctionₗ volume (⊤ : Opens H) 2 ψ)⟫_ℝ}
    have hs₁ : IsClosed s₁ :=
      isClosed_eq
        (Continuous.inner (w1pTopDirDerivL w).continuous continuous_const)
        (Continuous.inner (w1pTopDirDerivL v).continuous continuous_const)
    exact w1p0Submodule_subset_of_isClosed hs₁
      (fun φ ↦ inner_w1pTopDirDerivL_swap_testFunction v w φ ψ) h1
  let s₂ : Set (W1p volume (⊤ : Opens H) 2) := {y₂ |
    ⟪w1pTopDirDerivL w u₁, w1pTopDirDerivL v y₂⟫_ℝ =
    ⟪w1pTopDirDerivL v u₁, w1pTopDirDerivL w y₂⟫_ℝ}
  have hs₂ : IsClosed s₂ :=
    isClosed_eq
      (Continuous.inner continuous_const (w1pTopDirDerivL v).continuous)
      (Continuous.inner continuous_const (w1pTopDirDerivL w).continuous)
  exact w1p0Submodule_subset_of_isClosed hs₂ hstep1 h2

/-- A bounded a.e. strongly measurable function vanishing a.e. outside a compact set lies in
`L²(H)`. -/
private theorem memLp_two_of_ae_norm_le_of_isCompact {F : Type*} [NormedAddCommGroup F]
    {g : H → F} {M : ℝ} {K : Set H} (hK : IsCompact K)
    (hmeas : AEStronglyMeasurable g volume)
    (hbd : ∀ᵐ x ∂volume, ‖g x‖ ≤ M)
    (hzero : ∀ᵐ x ∂volume, x ∉ K → g x = 0) :
    MemLp g 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint_ind : Integrable (K.indicator fun _ : H ↦ M ^ 2) volume :=
    (integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const (hs := hK.measure_lt_top.ne))
  refine hint_ind.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [hbd, hzero] with x hx_bd hx_zero
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hxK : x ∈ K
  · rw [Set.indicator_of_mem hxK]
    exact pow_le_pow_left₀ (norm_nonneg _) hx_bd 2
  · rw [Set.indicator_of_notMem hxK, hx_zero hxK, norm_zero]
    norm_num

/-- **Whole-space Korn's first inequality for compactly supported Lipschitz vector fields**:
if `f : H → H` is globally Lipschitz with compact support and has a.e. Fréchet derivative `Df`,
then `∫ ‖Df‖_HS² ≤ 2 ∫ ‖symmPartOp (Df)‖_HS²`. -/
theorem integral_hsNormSq_le_two_mul_symm_of_lipschitz
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ H)
    {f : H → H} {K : ℝ≥0} (hf_lip : LipschitzWith K f) (hf_cpt : HasCompactSupport f)
    {Df : H → H →L[ℝ] H} (hDf : ∀ᵐ x ∂volume, HasFDerivAt f (Df x) x) :
    ∫ x : H, hsNormSq b (Df x) ≤ 2 * ∫ x : H, hsNormSq b (symmPartOp (Df x)) := by
  have hDf_ae_eq : Df =ᵐ[volume] fderiv ℝ f :=
    hDf.mono fun _ hx ↦ hx.fderiv.symm
  have hDf_meas : AEStronglyMeasurable Df volume :=
    (measurable_fderiv ℝ f).aestronglyMeasurable.congr hDf_ae_eq.symm
  have hDf_norm_le : ∀ᵐ x ∂volume, ‖Df x‖ ≤ (K : ℝ) := by
    filter_upwards [hDf] with x hx
    refine ContinuousLinearMap.opNorm_le_bound (Df x) K.coe_nonneg fun v ↦ ?_
    have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (Df x v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hx' : HasFDerivAt f (Df x) (x + (0 : ℝ) • v) := by simpa using hx
      have h2 := hx'.comp_hasDerivAt 0 h1
      exact h2
    have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (f (x + t • v) - f x)‖) (𝓝[≠] 0)
        (𝓝 ‖Df x v‖) := by
      have hslope := hline.tendsto_slope_zero
      simpa [slope_def_module, zero_smul, add_zero] using hslope.norm
    refine le_of_tendsto htend (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun t ht ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    have hdist : ‖f (x + t • v) - f x‖ ≤ (K : ℝ) * ‖t • v‖ := by
      simpa [dist_eq_norm, add_sub_cancel_left] using hf_lip.dist_le_mul (x + t • v) x
    rw [norm_smul, Real.norm_eq_abs] at hdist
    calc |t|⁻¹ * ‖f (x + t • v) - f x‖
        ≤ |t|⁻¹ * ((K : ℝ) * (|t| * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 (abs_nonneg _))
      _ = (K : ℝ) * ‖v‖ := by
          have ht0 : |t| ≠ 0 := abs_ne_zero.2 ht
          field_simp [ht0]
  have hDf_zero_out : ∀ᵐ x ∂volume, x ∉ tsupport f → Df x = 0 := by
    filter_upwards [hDf] with x hx hx_not
    have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx_not
    have h0 : HasFDerivAt f (0 : H →L[ℝ] H) x :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : H) x).congr_of_eventuallyEq hev
    exact hx.unique h0
  have hcomp_w1p : ∀ i : ι, ∃ u : W1p volume (⊤ : Opens H) 2,
      W1p.gradient u =ᵐ[volume.restrict ((⊤ : Opens H) : Set H)]
        fun x ↦ (InnerProductSpace.toDual ℝ H).symm ((innerSL ℝ (b i)).comp (Df x)) := by
    intro i
    let fᵢ : H → ℝ := fun x ↦ ⟪b i, f x⟫_ℝ
    let Dᵢ : H → H →L[ℝ] ℝ := fun x ↦ (innerSL ℝ (b i)).comp (Df x)
    have hfᵢ_lip : LocallyLipschitzOn ((⊤ : Opens H) : Set H) fᵢ :=
      ((innerSL ℝ (b i)).lipschitzWith.comp hf_lip).locallyLipschitz.locallyLipschitzOn
    have hDᵢ_fderiv : ∀ᵐ x ∂volume, x ∈ ((⊤ : Opens H) : Set H) → HasFDerivAt fᵢ (Dᵢ x) x :=
      hDf.mono fun x hx _ ↦ (innerSL ℝ (b i)).hasFDerivAt.comp x hx
    have hweak : HasWeakFDerivOn volume (⊤ : Opens H) fᵢ Dᵢ :=
      hfᵢ_lip.hasWeakFDerivOn hDᵢ_fderiv
    have hfᵢ_cpt : HasCompactSupport fᵢ := hf_cpt.comp_left (inner_zero_right (b i))
    have hfᵢ_cont : Continuous fᵢ := (innerSL ℝ (b i)).continuous.comp hf_lip.continuous
    have hfᵢ_memLp : MemLp fᵢ 2 (volume.restrict ((⊤ : Opens H) : Set H)) := by
      rw [Opens.coe_top, Measure.restrict_univ]
      obtain ⟨C, hC⟩ := hfᵢ_cont.norm.bddAbove_range_of_hasCompactSupport hfᵢ_cpt.norm
      refine memLp_two_of_ae_norm_le_of_isCompact hfᵢ_cpt.isCompact
        hfᵢ_cont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hC ⟨x, rfl⟩)
        (Eventually.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport hx)
    have hDᵢ_memLp : MemLp Dᵢ 2 (volume.restrict ((⊤ : Opens H) : Set H)) := by
      rw [Opens.coe_top, Measure.restrict_univ]
      have hmeas : AEStronglyMeasurable Dᵢ volume :=
        ((ContinuousLinearMap.compL ℝ H H ℝ) (innerSL ℝ (b i))).continuous.comp_aestronglyMeasurable
          hDf_meas
      have hbd : ∀ᵐ x ∂volume, ‖Dᵢ x‖ ≤ (K : ℝ) := by
        filter_upwards [hDf_norm_le] with x hx
        have hbi : ‖innerSL ℝ (b i)‖ = 1 := by
          rw [innerSL_apply_norm, b.orthonormal.1 i]
        calc ‖(innerSL ℝ (b i)).comp (Df x)‖
            ≤ ‖innerSL ℝ (b i)‖ * ‖Df x‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖Df x‖ := by rw [hbi, one_mul]
          _ ≤ K := hx
      have hzero : ∀ᵐ x ∂volume, x ∉ tsupport f → Dᵢ x = 0 := by
        filter_upwards [hDf_zero_out] with x hx hx_not
        simp [Dᵢ, hx hx_not]
      exact memLp_two_of_ae_norm_le_of_isCompact hf_cpt.isCompact hmeas hbd hzero
    obtain ⟨u, _, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hfᵢ_memLp hDᵢ_memLp hweak
    exact ⟨u, hgrad⟩
  choose u hu_grad using hcomp_w1p
  have hpart_ae : ∀ i j : ι,
      ∀ᵐ x ∂volume.restrict ((⊤ : Opens H) : Set H),
        w1pTopDirDerivL (b j) (u i) x = ⟪Df x (b j), b i⟫_ℝ := fun i j ↦ by
    filter_upwards [w1pTopDirDerivL_apply_ae (b j) (u i), hu_grad i] with x hx1 hx2
    rw [hx1, hx2, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, real_inner_comm]
  have hnorm_grad : ∑ i : ι, ∑ j : ι, ‖w1pTopDirDerivL (b j) (u i)‖ ^ 2 =
      ∫ x : H, hsNormSq b (Df x) := by
    have hterm (i j : ι) : ‖w1pTopDirDerivL (b j) (u i)‖ ^ 2 =
        ∫ x in ((⊤ : Opens H) : Set H), ⟪Df x (b j), b i⟫_ℝ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (w1pTopDirDerivL (b j) (u i))]
      refine integral_congr_ae ?_
      filter_upwards [hpart_ae i j] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hint (i j : ι) : Integrable (fun x : H ↦ ⟪Df x (b j), b i⟫_ℝ ^ 2)
        (volume.restrict ((⊤ : Opens H) : Set H)) := by
      refine ((Lp.memLp (w1pTopDirDerivL (b j) (u i))).norm.integrable_sq).congr ?_
      filter_upwards [hpart_ae i j] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm]
    calc ∑ i : ι, ∑ j : ι, ∫ x in ((⊤ : Opens H) : Set H), ⟪Df x (b j), b i⟫_ℝ ^ 2
        = ∑ i : ι, ∫ x in ((⊤ : Opens H) : Set H), ∑ j : ι, ⟪Df x (b j), b i⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
      _ = ∫ x in ((⊤ : Opens H) : Set H), ∑ i : ι, ∑ j : ι, ⟪Df x (b j), b i⟫_ℝ ^ 2 :=
          (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j).symm
      _ = ∫ x in ((⊤ : Opens H) : Set H), hsNormSq b (Df x) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [hsNormSq_eq_sum_inner_sq, Finset.sum_comm]
      _ = ∫ x : H, hsNormSq b (Df x) := by rw [Opens.coe_top, Measure.restrict_univ]
  have hnorm_symm : ∑ i : ι, ∑ j : ι,
      ‖(1 / 2 : ℝ) • (w1pTopDirDerivL (b j) (u i) + w1pTopDirDerivL (b i) (u j))‖ ^ 2 =
      ∫ x : H, hsNormSq b (symmPartOp (Df x)) := by
    have hae_symm (i j : ι) :
        ∀ᵐ x ∂volume.restrict ((⊤ : Opens H) : Set H),
          ((1 / 2 : ℝ) • (w1pTopDirDerivL (b j) (u i) + w1pTopDirDerivL (b i) (u j))) x =
            ⟪symmPartOp (Df x) (b j), b i⟫_ℝ := by
      have hsm := Lp.coeFn_smul (1 / 2 : ℝ)
        (w1pTopDirDerivL (b j) (u i) + w1pTopDirDerivL (b i) (u j))
      have hadd := Lp.coeFn_add (w1pTopDirDerivL (b j) (u i)) (w1pTopDirDerivL (b i) (u j))
      filter_upwards [hsm, hadd, hpart_ae i j, hpart_ae j i] with x hxsm hxadd h1 h2
      rw [hxsm, Pi.smul_apply, hxadd, Pi.add_apply, h1, h2, smul_eq_mul,
        inner_symmPartOp, real_inner_comm (b j)]
    have hterm (i j : ι) :
        ‖(1 / 2 : ℝ) • (w1pTopDirDerivL (b j) (u i) + w1pTopDirDerivL (b i) (u j))‖ ^ 2 =
          ∫ x in ((⊤ : Opens H) : Set H), ⟪symmPartOp (Df x) (b j), b i⟫_ℝ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hae_symm i j] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hint (i j : ι) : Integrable (fun x : H ↦ ⟪symmPartOp (Df x) (b j), b i⟫_ℝ ^ 2)
        (volume.restrict ((⊤ : Opens H) : Set H)) := by
      have hmem := Lp.memLp
        ((1 / 2 : ℝ) • (w1pTopDirDerivL (b j) (u i) + w1pTopDirDerivL (b i) (u j)))
      refine (hmem.norm.integrable_sq).congr ?_
      filter_upwards [hae_symm i j] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm]
    calc ∑ i : ι, ∑ j : ι, ∫ x in ((⊤ : Opens H) : Set H), ⟪symmPartOp (Df x) (b j), b i⟫_ℝ ^ 2
        = ∑ i : ι, ∫ x in ((⊤ : Opens H) : Set H), ∑ j : ι, ⟪symmPartOp (Df x) (b j), b i⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
      _ = ∫ x in ((⊤ : Opens H) : Set H), ∑ i : ι, ∑ j : ι, ⟪symmPartOp (Df x) (b j), b i⟫_ℝ ^ 2 :=
          (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j).symm
      _ = ∫ x in ((⊤ : Opens H) : Set H), hsNormSq b (symmPartOp (Df x)) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [hsNormSq_eq_sum_inner_sq, Finset.sum_comm]
      _ = ∫ x : H, hsNormSq b (symmPartOp (Df x)) := by rw [Opens.coe_top, Measure.restrict_univ]
  have hident := two_mul_sum_symm_sq_fin (fun i j : ι ↦ w1pTopDirDerivL (b j) (u i))
    fun i j ↦ inner_w1pTopDirDerivL_swap (b i) (b j) (u i) (u j)
  rw [hnorm_symm, hnorm_grad] at hident
  linarith [sq_nonneg ‖∑ i : ι, w1pTopDirDerivL (b i) (u i)‖]

end WholeSpaceKorn

end TauCeti.PDE
