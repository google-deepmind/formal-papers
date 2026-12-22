/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multivariate Gaussian Integrals and Discrete Laplace's Method on Lattices

This module establishes exact multivariate Gaussian integrals for real symmetric positive-definite
matrices, multivariate Riemann-sum convergence of Gaussian lattice sums over expanding $\ell^\infty$
boxes and $\ell^2$ balls on both $\mathbb{Z}^d$ and $\mathbb{N}^d$, and a general discrete
Laplace's method for lattice sums with uniform local quadratic approximation and negligible tails.

## Main declarations

- **Multivariate Gaussian integrals**:
  `Asymptotics.integrable_exp_neg_half_quadForm_of_posDef`,
  `Asymptotics.integral_exp_neg_half_quadForm_of_posDef`,
  `Asymptotics.integrable_exp_neg_quadForm_of_posDef`,
  `Asymptotics.integral_exp_neg_quadForm_of_posDef`.
- **Scaled lattice boxes and balls on $\mathbb{Z}^d$ and $\mathbb{N}^d$**:
  `Asymptotics.intLatticeBox`, `Asymptotics.intLatticeBall`,
  `Asymptotics.natLatticeBox`, `Asymptotics.natLatticeBallPi`,
  with `_def`, `@[simp, grind =]` membership characterizations, inclusion lemmas, and exact
  $\mathbb{N}^d$-to-$\mathbb{Z}^d$ sum identification when the center lies strictly in the positive
  orthant.
- **Gaussian lattice-sum convergence**:
  `Asymptotics.tendsto_intLatticeBox_exp_neg_half_quadForm`,
  `Asymptotics.tendsto_intLatticeBall_exp_neg_half_quadForm`,
  `Asymptotics.tendsto_natLatticeBox_exp_neg_half_quadForm`,
  `Asymptotics.tendsto_natLatticeBallPi_exp_neg_half_quadForm`.
- **Discrete Laplace's method on lattices**:
  `Asymptotics.tendsto_discrete_laplace_sum_intBox`,
  `Asymptotics.tendsto_discrete_laplace_sum_intBall`,
  `Asymptotics.tendsto_discrete_laplace_sum`,
  `Asymptotics.tendsto_discrete_laplace_sum_natBall`,
  `Asymptotics.tendsto_discrete_laplace_sum_comp`.
- **Non-vacuity witnesses**:
  `Asymptotics.witnessPosDefMat2`, `Asymptotics.posDef_witnessPosDefMat2`,
  `Asymptotics.det_witnessPosDefMat2`, `Asymptotics.integral_exp_neg_half_witnessPosDefMat2`,
  `Asymptotics.tendsto_intLatticeBox_witnessPosDefMat2`.

## References

* Michelle Delcourt, Reaz Huq, Pawel Pralat, *Almost all 9-regular graphs have a modulo-5
  orientation*, arXiv:2210.12103 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators Matrix Function

namespace Asymptotics

/-! ### 1. Multivariate Gaussian Integrability and Exact Integral -/

section MultivariateGaussianIntegral

private lemma abs_det_eigenvectorUnitary_eq_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    |(hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).det| = 1 := by
  have hU : (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdet : ((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).det) ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, Matrix.det_one, ← sq] at h1
    exact h1
  rw [← sq_abs] at hdet
  nlinarith [abs_nonneg (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).det]

private lemma quadForm_mulVec_eigenvectorUnitary {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (y : Fin d → ℝ) :
    let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
    dotProduct (U.mulVec y) (A.mulVec (U.mulVec y)) =
      ∑ i : Fin d, hA.eigenvalues i * (y i) ^ 2 := by
  intro U
  have hU_trans : Uᴴ = Uᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hdiag : Uᵀ * A * U = Matrix.diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    simpa only [U, Matrix.star_eq_conjTranspose, hU_trans, RCLike.ofReal_real_eq_id,
      Function.id_comp] using h
  calc
    dotProduct (U.mulVec y) (A.mulVec (U.mulVec y))
        = dotProduct (y ᵥ* Uᵀ) (A.mulVec (U.mulVec y)) := by
          rw [Matrix.vecMul_transpose]
    _ = dotProduct y (Uᵀ.mulVec (A.mulVec (U.mulVec y))) :=
          (Matrix.dotProduct_mulVec y Uᵀ (A.mulVec (U.mulVec y))).symm
    _ = dotProduct y ((Uᵀ * A * U).mulVec y) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = dotProduct y ((Matrix.diagonal hA.eigenvalues).mulVec y) := by
          rw [hdiag]
    _ = ∑ i : Fin d, hA.eigenvalues i * (y i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

private lemma measurePreserving_eigenvectorUnitary_mulVecLin {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
    MeasurePreserving U.mulVecLin volume volume := by
  intro U
  have hdet_abs : |U.det| = 1 := abs_det_eigenvectorUnitary_eq_one hA
  have hdet_ne : LinearMap.det U.mulVecLin ≠ 0 := by
    rw [Matrix.det_mulVecLin]
    intro h0
    rw [h0, abs_zero] at hdet_abs
    norm_num at hdet_abs
  refine ⟨U.mulVecLin.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne,
    Matrix.det_mulVecLin, abs_inv, hdet_abs, inv_one, ENNReal.ofReal_one, one_smul]

private lemma integrable_exp_neg_scaled_quadForm_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : Fin d → ℝ ↦ Real.exp (-α * dotProduct x (A.mulVec x))) volume := by
  let U : Matrix (Fin d) (Fin d) ℝ := hA.isHermitian.eigenvectorUnitary
  have hdet_abs : |U.det| = 1 := abs_det_eigenvectorUnitary_eq_one hA.isHermitian
  have hdet_ne : LinearMap.det U.mulVecLin ≠ 0 := by
    rw [Matrix.det_mulVecLin]
    intro h0
    rw [h0, abs_zero] at hdet_abs
    norm_num at hdet_abs
  let e : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    (U.mulVecLin.equivOfDetNeZero hdet_ne).toContinuousLinearEquiv
  have hmp : MeasurePreserving e volume volume :=
    measurePreserving_eigenvectorUnitary_mulVecLin hA.isHermitian
  have hprod_int : Integrable
      (fun y : Fin d → ℝ ↦
        ∏ i : Fin d, Real.exp (-(α * hA.isHermitian.eigenvalues i) * (y i) ^ 2))
      volume := by
    refine Integrable.fintype_prod (𝕜 := ℝ)
      (f := fun (i : Fin d) (t : ℝ) ↦ Real.exp (-(α * hA.isHermitian.eigenvalues i) * t ^ 2))
      (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) fun i ↦ ?_
    exact integrable_exp_neg_mul_sq (mul_pos hα (hA.eigenvalues_pos i))
  have hcomp_eq : (fun y : Fin d → ℝ ↦
      Real.exp (-α * dotProduct (e y) (A.mulVec (e y)))) =
      fun y : Fin d → ℝ ↦
        ∏ i : Fin d, Real.exp (-(α * hA.isHermitian.eigenvalues i) * (y i) ^ 2) := by
    funext y
    change Real.exp (-α * dotProduct (U.mulVec y) (A.mulVec (U.mulVec y))) = _
    rw [quadForm_mulVec_eigenvectorUnitary hA.isHermitian y, ← Real.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [← hmp.integrable_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  simpa only [Function.comp_def, hcomp_eq] using hprod_int

private lemma integral_exp_neg_scaled_quadForm_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {α : ℝ} (hα : 0 < α) :
    ∫ x : Fin d → ℝ, Real.exp (-α * dotProduct x (A.mulVec x)) =
      (Real.pi / α) ^ ((d : ℝ) / 2) / Real.sqrt A.det := by
  let U : Matrix (Fin d) (Fin d) ℝ := hA.isHermitian.eigenvectorUnitary
  have hdet_abs : |U.det| = 1 := abs_det_eigenvectorUnitary_eq_one hA.isHermitian
  have hdet_ne : LinearMap.det U.mulVecLin ≠ 0 := by
    rw [Matrix.det_mulVecLin]
    intro h0
    rw [h0, abs_zero] at hdet_abs
    norm_num at hdet_abs
  let e : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    (U.mulVecLin.equivOfDetNeZero hdet_ne).toContinuousLinearEquiv
  have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
    measurePreserving_eigenvectorUnitary_mulVecLin hA.isHermitian
  have hchange :
      ∫ x : Fin d → ℝ, Real.exp (-α * dotProduct x (A.mulVec x)) =
        ∫ y : Fin d → ℝ, Real.exp (-α * dotProduct (e y) (A.mulVec (e y))) :=
    (hmp.integral_comp' (fun x : Fin d → ℝ ↦
      Real.exp (-α * dotProduct x (A.mulVec x)))).symm
  rw [hchange]
  have hrew : (fun y : Fin d → ℝ ↦ Real.exp (-α * dotProduct (e y) (A.mulVec (e y)))) =
      fun y : Fin d → ℝ ↦
        ∏ i : Fin d, Real.exp (-(α * hA.isHermitian.eigenvalues i) * (y i) ^ 2) := by
    funext y
    change Real.exp (-α * dotProduct (U.mulVec y) (A.mulVec (U.mulVec y))) = _
    rw [quadForm_mulVec_eigenvectorUnitary hA.isHermitian y, ← Real.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrew, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin d) (t : ℝ) ↦ Real.exp (-(α * hA.isHermitian.eigenvalues i) * t ^ 2))]
  simp_rw [integral_gaussian]
  have hprod_eq :
      ∏ i : Fin d, Real.sqrt (Real.pi / (α * hA.isHermitian.eigenvalues i)) =
        ∏ i : Fin d, (Real.sqrt (Real.pi / α) / Real.sqrt (hA.isHermitian.eigenvalues i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← div_div, Real.sqrt_div (div_nonneg Real.pi_pos.le hα.le)]
  rw [hprod_eq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsqrt_prod :
      ∏ i : Fin d, Real.sqrt (hA.isHermitian.eigenvalues i) = Real.sqrt A.det := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [Real.sqrt_prod Finset.univ fun i _ ↦ (hA.eigenvalues_pos i).le]
  rw [hsqrt_prod]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg Real.pi_pos.le hα.le)]
  congr 1
  ring

/-- For a real symmetric positive-definite matrix $A \in \mathbb{R}^{d \times d}$, the Gaussian
density $x \mapsto \exp(-\tfrac{1}{2} x^\top A x)$ is Lebesgue integrable on $\mathbb{R}^d$. -/
theorem integrable_exp_neg_half_quadForm_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    Integrable (fun x : Fin d → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (A.mulVec x)))
      volume :=
  integrable_exp_neg_scaled_quadForm_of_posDef hA (by norm_num : (0 : ℝ) < 1 / 2)

/-- **Multivariate Gaussian integral (normalized precision)**: for a real symmetric
positive-definite matrix $A \in \mathbb{R}^{d \times d}$,
$$\int_{\mathbb{R}^d} \exp\bigl(-\tfrac{1}{2} x^\top A x\bigr)\,\mathrm{d}x
  = \frac{(2\pi)^{d/2}}{\sqrt{\det A}}.$$ -/
theorem integral_exp_neg_half_quadForm_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    ∫ x : Fin d → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (A.mulVec x)) =
      (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det := by
  have h := integral_exp_neg_scaled_quadForm_of_posDef hA (α := 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  simpa only [hdiv] using h

/-- For a real symmetric positive-definite matrix $A \in \mathbb{R}^{d \times d}$, the unnormalized
Gaussian density $x \mapsto \exp(-x^\top A x)$ is Lebesgue integrable on $\mathbb{R}^d$. -/
theorem integrable_exp_neg_quadForm_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    Integrable (fun x : Fin d → ℝ ↦ Real.exp (-dotProduct x (A.mulVec x))) volume := by
  simpa using integrable_exp_neg_scaled_quadForm_of_posDef hA (α := 1) one_pos

/-- **Multivariate Gaussian integral (unnormalized precision)**: for a real symmetric
positive-definite matrix $A \in \mathbb{R}^{d \times d}$,
$$\int_{\mathbb{R}^d} \exp\bigl(-x^\top A x\bigr)\,\mathrm{d}x
  = \frac{\pi^{d/2}}{\sqrt{\det A}}.$$ -/
theorem integral_exp_neg_quadForm_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    ∫ x : Fin d → ℝ, Real.exp (-dotProduct x (A.mulVec x)) =
      Real.pi ^ ((d : ℝ) / 2) / Real.sqrt A.det := by
  simpa using integral_exp_neg_scaled_quadForm_of_posDef hA (α := 1) one_pos

end MultivariateGaussianIntegral

/-! ### 2. Scaled Lattice Boxes and Balls on $\mathbb{Z}^d$ and $\mathbb{N}^d$ -/

section ScaledLatticeWindows

/-- The finite set of integer lattice points $k \in \mathbb{Z}^d$ whose rescaling $k / n$ lies in
the closed $\ell^\infty$ box centered at $c \in \mathbb{R}^d$ of radius $R$, i.e.,
$\{k \in \mathbb{Z}^d : \forall i,\, |k_i / n - c_i| \le R\}$.
Returns $\emptyset$ when $n = 0$ or $R < 0$. -/
noncomputable def intLatticeBox {d : ℕ} (n : ℕ) (c : Fin d → ℝ) (R : ℝ) : Finset (Fin d → ℤ) :=
  if n = 0 ∨ R < 0 then ∅
  else
    Fintype.piFinset fun i : Fin d ↦
      Finset.Icc ⌈(n : ℝ) * (c i - R)⌉ ⌊(n : ℝ) * (c i + R)⌋

/-- Definitional unfolding of `intLatticeBox`. -/
lemma intLatticeBox_def {d : ℕ} (n : ℕ) (c : Fin d → ℝ) (R : ℝ) :
    intLatticeBox n c R =
      if n = 0 ∨ R < 0 then ∅
      else
        Fintype.piFinset fun i : Fin d ↦
          Finset.Icc ⌈(n : ℝ) * (c i - R)⌉ ⌊(n : ℝ) * (c i + R)⌋ :=
  rfl

/-- Membership characterization for `intLatticeBox`: when $n \ne 0$, a lattice point $k$ belongs to
`intLatticeBox n c R` if and only if $0 \le R$ and $|k_i / n - c_i| \le R$ for all $i$. -/
@[simp, grind =]
lemma mem_intLatticeBox_iff {d : ℕ} {n : ℕ} (hn : n ≠ 0) {c : Fin d → ℝ} {R : ℝ}
    {k : Fin d → ℤ} :
    k ∈ intLatticeBox n c R ↔ 0 ≤ R ∧ ∀ i : Fin d, |(k i : ℝ) / (n : ℝ) - c i| ≤ R := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [intLatticeBox_def]
  split_ifs with h
  · rcases h with rfl | hR
    · exact absurd rfl hn
    · simp only [Finset.notMem_empty, false_iff, not_and]
      intro hR0
      exact absurd hR0 (not_le_of_gt hR)
  · push Not at h
    obtain ⟨-, hR⟩ := h
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, Int.ceil_le, Int.le_floor, hR, true_and]
    refine forall_congr' fun i ↦ ?_
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hn_pos, div_le_iff₀ hn_pos]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- When $0 \le R$ and $n \ne 0$, `k ∈ intLatticeBox n c R` simplifies directly to the
coordinatewise $\ell^\infty$ bound. -/
lemma mem_intLatticeBox_iff_of_nonneg {d : ℕ} {n : ℕ} (hn : n ≠ 0) {c : Fin d → ℝ} {R : ℝ}
    (hR : 0 ≤ R) {k : Fin d → ℤ} :
    k ∈ intLatticeBox n c R ↔ ∀ i : Fin d, |(k i : ℝ) / (n : ℝ) - c i| ≤ R := by
  rw [mem_intLatticeBox_iff hn, and_iff_right hR]

/-- `intLatticeBox` is empty when $n = 0$. -/
@[simp]
lemma intLatticeBox_zero {d : ℕ} (c : Fin d → ℝ) (R : ℝ) :
    intLatticeBox 0 c R = ∅ := by
  simp [intLatticeBox_def]

/-- `intLatticeBox` is empty when $R < 0$. -/
lemma intLatticeBox_eq_empty_of_neg {d : ℕ} (n : ℕ) (c : Fin d → ℝ) {R : ℝ} (hR : R < 0) :
    intLatticeBox n c R = ∅ := by
  simp [intLatticeBox_def, hR]

/-- The finite set of integer lattice points $k \in \mathbb{Z}^d$ whose rescaling $k / n$ lies in
the closed Euclidean $\ell^2$ ball centered at $c \in \mathbb{R}^d$ of radius $R$, i.e.,
$\{k \in \mathbb{Z}^d : \sum_i (k_i / n - c_i)^2 \le R^2\}$.
Returns $\emptyset$ when $n = 0$ or $R < 0$. -/
noncomputable def intLatticeBall {d : ℕ} (n : ℕ) (c : Fin d → ℝ) (R : ℝ) : Finset (Fin d → ℤ) :=
  (intLatticeBox n c R).filter fun k ↦ ∑ i : Fin d, ((k i : ℝ) / (n : ℝ) - c i) ^ 2 ≤ R ^ 2

/-- Definitional unfolding of `intLatticeBall`. -/
lemma intLatticeBall_def {d : ℕ} (n : ℕ) (c : Fin d → ℝ) (R : ℝ) :
    intLatticeBall n c R =
      (intLatticeBox n c R).filter fun k ↦
        ∑ i : Fin d, ((k i : ℝ) / (n : ℝ) - c i) ^ 2 ≤ R ^ 2 :=
  rfl

/-- Every point of `intLatticeBall n c R` lies in `intLatticeBox n c R`. -/
lemma intLatticeBall_subset_intLatticeBox {d : ℕ} (n : ℕ) (c : Fin d → ℝ) (R : ℝ) :
    intLatticeBall n c R ⊆ intLatticeBox n c R :=
  Finset.filter_subset _ _

/-- Membership characterization for `intLatticeBall`: when $n \ne 0$, a lattice point $k$ belongs to
`intLatticeBall n c R` if and only if $0 \le R$ and $\sum_i (k_i / n - c_i)^2 \le R^2$. -/
@[simp, grind =]
lemma mem_intLatticeBall_iff {d : ℕ} {n : ℕ} (hn : n ≠ 0) {c : Fin d → ℝ} {R : ℝ}
    {k : Fin d → ℤ} :
    k ∈ intLatticeBall n c R ↔
      0 ≤ R ∧ ∑ i : Fin d, ((k i : ℝ) / (n : ℝ) - c i) ^ 2 ≤ R ^ 2 := by
  rw [intLatticeBall_def, Finset.mem_filter, mem_intLatticeBox_iff hn]
  constructor
  · rintro ⟨⟨hR, -⟩, hsum⟩
    exact ⟨hR, hsum⟩
  · rintro ⟨hR, hsum⟩
    refine ⟨⟨hR, fun i ↦ ?_⟩, hsum⟩
    have hsq : ((k i : ℝ) / (n : ℝ) - c i) ^ 2 ≤ R ^ 2 :=
      (Finset.single_le_sum (f := fun j : Fin d ↦ ((k j : ℝ) / (n : ℝ) - c j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hR] at hsqrt

/-- The finite set of nonnegative lattice points $k \in \mathbb{N}^d$ whose rescaling $k / n$ lies
in the closed $\ell^\infty$ box centered at $c \in \mathbb{R}^d$ of radius $R$.
Returns $\emptyset$ when $n = 0$ or $R < 0$. -/
noncomputable def natLatticeBox {d : ℕ} (n : ℕ) (c : Fin d → ℝ) (R : ℝ) : Finset (Fin d → ℕ) :=
  if n = 0 ∨ R < 0 then ∅
  else
    Fintype.piFinset fun i : Fin d ↦
      (Finset.range (⌊(n : ℝ) * (c i + R)⌋₊ + 1)).filter fun m : ℕ ↦
        |(m : ℝ) / (n : ℝ) - c i| ≤ R

/-- Definitional unfolding of `natLatticeBox`. -/
lemma natLatticeBox_def {d : ℕ} (n : ℕ) (c : Fin d → ℝ) (R : ℝ) :
    natLatticeBox n c R =
      if n = 0 ∨ R < 0 then ∅
      else
        Fintype.piFinset fun i : Fin d ↦
          (Finset.range (⌊(n : ℝ) * (c i + R)⌋₊ + 1)).filter fun m : ℕ ↦
            |(m : ℝ) / (n : ℝ) - c i| ≤ R :=
  rfl

/-- Membership characterization for `natLatticeBox`: when $n \ne 0$, a lattice point
$k \in \mathbb{N}^d$ belongs to `natLatticeBox n c R` if and only if $0 \le R$ and
$|k_i / n - c_i| \le R$ for all $i$. -/
@[simp, grind =]
lemma mem_natLatticeBox_iff {d : ℕ} {n : ℕ} (hn : n ≠ 0) {c : Fin d → ℝ} {R : ℝ}
    {k : Fin d → ℕ} :
    k ∈ natLatticeBox n c R ↔ 0 ≤ R ∧ ∀ i : Fin d, |(k i : ℝ) / (n : ℝ) - c i| ≤ R := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [natLatticeBox_def]
  split_ifs with h
  · rcases h with rfl | hR
    · exact absurd rfl hn
    · simp only [Finset.notMem_empty, false_iff, not_and]
      intro hR0
      exact absurd hR0 (not_le_of_gt hR)
  · push Not at h
    obtain ⟨-, hR⟩ := h
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_range, hR, true_and]
    refine forall_congr' fun i ↦ ?_
    simp only [and_iff_right_iff_imp]
    intro hle
    have hupper : (k i : ℝ) ≤ (n : ℝ) * (c i + R) := by
      have h2 := (abs_le.mp hle).2
      rw [sub_le_iff_le_add, div_le_iff₀ hn_pos] at h2
      linarith
    exact Nat.lt_succ_of_le (Nat.le_floor hupper)

/-- The finite set of nonnegative lattice points $k \in \mathbb{N}^d$ whose rescaling $k / n$ lies
in the closed Euclidean $\ell^2$ ball centered at $c \in \mathbb{R}^d$ of radius $R$.
(Named `natLatticeBallPi` to distinguish it from the 1D `Asymptotics.natLatticeBall` in
`PaperLib.Analysis.Asymptotics.LatticeGaussian`.) -/
noncomputable def natLatticeBallPi {d : ℕ} (n : ℕ) (c : Fin d → ℝ) (R : ℝ) : Finset (Fin d → ℕ) :=
  (natLatticeBox n c R).filter fun k ↦ ∑ i : Fin d, ((k i : ℝ) / (n : ℝ) - c i) ^ 2 ≤ R ^ 2

/-- Definitional unfolding of `natLatticeBallPi`. -/
lemma natLatticeBallPi_def {d : ℕ} (n : ℕ) (c : Fin d → ℝ) (R : ℝ) :
    natLatticeBallPi n c R =
      (natLatticeBox n c R).filter fun k ↦
        ∑ i : Fin d, ((k i : ℝ) / (n : ℝ) - c i) ^ 2 ≤ R ^ 2 :=
  rfl

/-- Every point of `natLatticeBallPi n c R` lies in `natLatticeBox n c R`. -/
lemma natLatticeBallPi_subset_natLatticeBox {d : ℕ} (n : ℕ) (c : Fin d → ℝ) (R : ℝ) :
    natLatticeBallPi n c R ⊆ natLatticeBox n c R :=
  Finset.filter_subset _ _

/-- Membership characterization for `natLatticeBallPi`: when $n \ne 0$, a lattice point
$k \in \mathbb{N}^d$ belongs to `natLatticeBallPi n c R` if and only if $0 \le R$ and
$\sum_i (k_i / n - c_i)^2 \le R^2$. -/
@[simp, grind =]
lemma mem_natLatticeBallPi_iff {d : ℕ} {n : ℕ} (hn : n ≠ 0) {c : Fin d → ℝ} {R : ℝ}
    {k : Fin d → ℕ} :
    k ∈ natLatticeBallPi n c R ↔
      0 ≤ R ∧ ∑ i : Fin d, ((k i : ℝ) / (n : ℝ) - c i) ^ 2 ≤ R ^ 2 := by
  rw [natLatticeBallPi_def, Finset.mem_filter, mem_natLatticeBox_iff hn]
  constructor
  · rintro ⟨⟨hR, -⟩, hsum⟩
    exact ⟨hR, hsum⟩
  · rintro ⟨hR, hsum⟩
    refine ⟨⟨hR, fun i ↦ ?_⟩, hsum⟩
    have hsq : ((k i : ℝ) / (n : ℝ) - c i) ^ 2 ≤ R ^ 2 :=
      (Finset.single_le_sum (f := fun j : Fin d ↦ ((k j : ℝ) / (n : ℝ) - c j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hR] at hsqrt

/-- When every coordinate $c_i$ satisfies $R < c_i$, every integer lattice point in
`intLatticeBox n c R` has nonnegative coordinates. -/
lemma nonneg_of_mem_intLatticeBox {d : ℕ} {n : ℕ} {c : Fin d → ℝ} {R : ℝ}
    (hRc : ∀ i : Fin d, R < c i) {k : Fin d → ℤ} (hk : k ∈ intLatticeBox n c R) (i : Fin d) :
    0 ≤ k i := by
  by_cases hn : n = 0
  · subst hn; simp at hk
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hle := ((mem_intLatticeBox_iff hn).mp hk).2 i
    have hlow : c i - R ≤ (k i : ℝ) / (n : ℝ) := by linarith [(abs_le.mp hle).1]
    have hpos : (0 : ℝ) < (k i : ℝ) := by
      have : 0 < (k i : ℝ) / (n : ℝ) := lt_of_lt_of_le (sub_pos.mpr (hRc i)) hlow
      exact (div_pos_iff_of_pos_right hn_pos).mp this
    exact_mod_cast hpos.le

/-- When $R < c_i$ for all $i$, the image of `natLatticeBox n c R` under the canonical embedding
$\mathbb{N}^d \hookrightarrow \mathbb{Z}^d$ equals `intLatticeBox n c R`. -/
lemma image_natLatticeBox_eq_intLatticeBox {d : ℕ} {n : ℕ} {c : Fin d → ℝ} {R : ℝ}
    (hRc : ∀ i : Fin d, R < c i) :
    (natLatticeBox n c R).image (fun k : Fin d → ℕ ↦ fun i ↦ (k i : ℤ)) =
      intLatticeBox n c R := by
  classical
  by_cases hn : n = 0
  · subst hn; simp [natLatticeBox_def, intLatticeBox_def]
  · ext z
    simp only [Finset.mem_image, mem_natLatticeBox_iff hn, mem_intLatticeBox_iff hn]
    constructor
    · rintro ⟨k, ⟨hR, hk⟩, rfl⟩
      exact ⟨hR, fun i ↦ by simpa using hk i⟩
    · rintro ⟨hR, hz⟩
      have hz_nn : ∀ i, 0 ≤ z i := fun i ↦
        nonneg_of_mem_intLatticeBox hRc ((mem_intLatticeBox_iff hn).mpr ⟨hR, hz⟩) i
      refine ⟨fun i ↦ (z i).toNat, ⟨hR, fun i ↦ ?_⟩, ?_⟩
      · have hcast : (((z i).toNat : ℕ) : ℝ) = (z i : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (hz_nn i)
        simpa [hcast] using hz i
      · funext i
        exact Int.toNat_of_nonneg (hz_nn i)

/-- When $R < c_i$ for all $i$, the image of `natLatticeBallPi n c R` under the canonical embedding
$\mathbb{N}^d \hookrightarrow \mathbb{Z}^d$ equals `intLatticeBall n c R`. -/
lemma image_natLatticeBallPi_eq_intLatticeBall {d : ℕ} {n : ℕ} {c : Fin d → ℝ} {R : ℝ}
    (hRc : ∀ i : Fin d, R < c i) :
    (natLatticeBallPi n c R).image (fun k : Fin d → ℕ ↦ fun i ↦ (k i : ℤ)) =
      intLatticeBall n c R := by
  classical
  by_cases hn : n = 0
  · subst hn; simp [natLatticeBallPi_def, natLatticeBox_def, intLatticeBall_def, intLatticeBox_def]
  · ext z
    simp only [Finset.mem_image, mem_natLatticeBallPi_iff hn, mem_intLatticeBall_iff hn]
    constructor
    · rintro ⟨k, ⟨hR, hk⟩, rfl⟩
      exact ⟨hR, by simpa using hk⟩
    · rintro ⟨hR, hz⟩
      have hz_box : z ∈ intLatticeBox n c R :=
        intLatticeBall_subset_intLatticeBox n c R ((mem_intLatticeBall_iff hn).mpr ⟨hR, hz⟩)
      have hz_nn : ∀ i, 0 ≤ z i := fun i ↦ nonneg_of_mem_intLatticeBox hRc hz_box i
      refine ⟨fun i ↦ (z i).toNat, ⟨hR, ?_⟩, ?_⟩
      · have hcast : ∀ i, (((z i).toNat : ℕ) : ℝ) = (z i : ℝ) := fun i ↦ by
          exact_mod_cast Int.toNat_of_nonneg (hz_nn i)
        simpa [hcast] using hz
      · funext i
        exact Int.toNat_of_nonneg (hz_nn i)

/-- Exact equality between a sum over `natLatticeBox n c R` and the corresponding sum over
`intLatticeBox n c R` whenever $R < c_i$ for every coordinate $i$. -/
theorem sum_natLatticeBox_eq_intLatticeBox {d : ℕ} {M : Type*} [AddCommMonoid M]
    {n : ℕ} {c : Fin d → ℝ} {R : ℝ} (hRc : ∀ i : Fin d, R < c i)
    (f : (Fin d → ℤ) → M) :
    ∑ k ∈ natLatticeBox n c R, f (fun i ↦ (k i : ℤ)) =
      ∑ k ∈ intLatticeBox n c R, f k := by
  classical
  rw [← image_natLatticeBox_eq_intLatticeBox hRc, Finset.sum_image]
  intro k₁ _ k₂ _ h
  funext i
  exact Int.ofNat.inj (congrFun h i)

/-- Exact equality between a sum over `natLatticeBallPi n c R` and the corresponding sum over
`intLatticeBall n c R` whenever $R < c_i$ for every coordinate $i$. -/
theorem sum_natLatticeBallPi_eq_intLatticeBall {d : ℕ} {M : Type*} [AddCommMonoid M]
    {n : ℕ} {c : Fin d → ℝ} {R : ℝ} (hRc : ∀ i : Fin d, R < c i)
    (f : (Fin d → ℤ) → M) :
    ∑ k ∈ natLatticeBallPi n c R, f (fun i ↦ (k i : ℤ)) =
      ∑ k ∈ intLatticeBall n c R, f k := by
  classical
  rw [← image_natLatticeBallPi_eq_intLatticeBall hRc, Finset.sum_image]
  intro k₁ _ k₂ _ h
  funext i
  exact Int.ofNat.inj (congrFun h i)

end ScaledLatticeWindows

/-! ### 3. Multivariate Gaussian Lattice-Sum Convergence (Riemann-Sum Limit) -/

section GaussianLatticeSumConvergence

private lemma exists_pos_le_quadForm_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ x : Fin d → ℝ, lam * ∑ i : Fin d, (x i) ^ 2 ≤ dotProduct x (A.mulVec x) := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨1, one_pos, fun x ↦ by simp⟩
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
    let lam : ℝ := Finset.univ.inf' hne hA.isHermitian.eigenvalues
    have hlam_pos : 0 < lam := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hA.eigenvalues_pos i
    have hlam_le : ∀ i : Fin d, lam ≤ hA.isHermitian.eigenvalues i := fun i ↦
      Finset.inf'_le hA.isHermitian.eigenvalues (Finset.mem_univ i)
    refine ⟨lam, hlam_pos, fun x ↦ ?_⟩
    let U : Matrix (Fin d) (Fin d) ℝ := hA.isHermitian.eigenvectorUnitary
    have hU_trans : Uᴴ = Uᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    have hUU : U * Uᵀ = 1 := by
      rw [← hU_trans]
      exact Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    let y : Fin d → ℝ := Uᵀ.mulVec x
    have hUy : U.mulVec y = x := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    have hnorm_eq : ∑ i : Fin d, (y i) ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
      have h1 : dotProduct y y = dotProduct x x := by
        calc
          dotProduct y y = dotProduct (Uᵀ.mulVec x) (Uᵀ.mulVec x) := rfl
          _ = dotProduct (x ᵥ* U) (Uᵀ.mulVec x) := by
            rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
          _ = dotProduct x (U.mulVec (Uᵀ.mulVec x)) :=
            (Matrix.dotProduct_mulVec x U (Uᵀ.mulVec x)).symm
          _ = dotProduct x ((U * Uᵀ).mulVec x) := by rw [Matrix.mulVec_mulVec]
          _ = dotProduct x x := by rw [hUU, Matrix.one_mulVec]
      simpa only [dotProduct, sq] using h1
    rw [← hnorm_eq, ← hUy, quadForm_mulVec_eigenvectorUnitary hA.isHermitian y, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hlam_le i) (sq_nonneg (y i))

/-- Rescaled half-open cell
$Q_{n, k} = \prod_i [(k_i - n c_i)/\sqrt{n}, (k_i + 1 - n c_i)/\sqrt{n})$. -/
private noncomputable def rescaledCell {d : ℕ} (n : ℕ) (c : Fin d → ℝ) (k : Fin d → ℤ) :
    Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦
    Set.Ico (((k i : ℝ) - (n : ℝ) * c i) / Real.sqrt n)
      (((k i : ℝ) + 1 - (n : ℝ) * c i) / Real.sqrt n)

private lemma measurableSet_rescaledCell {d : ℕ} (n : ℕ) (c : Fin d → ℝ) (k : Fin d → ℤ) :
    MeasurableSet (rescaledCell n c k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma volume_rescaledCell_lt_top {d : ℕ} {n : ℕ} (hn : n ≠ 0) (c : Fin d → ℝ)
    (k : Fin d → ℤ) :
    volume (rescaledCell n c k) < ⊤ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [rescaledCell, volume_pi_pi]
  refine ENNReal.prod_lt_top fun i _ ↦ ?_
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_lt_top

private lemma volume_real_rescaledCell {d : ℕ} {n : ℕ} (hn : n ≠ 0) (c : Fin d → ℝ)
    (k : Fin d → ℤ) :
    volume.real (rescaledCell n c k) = (n : ℝ) ^ (-(d : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hvol : volume (rescaledCell n c k) =
      ∏ _i : Fin d, ENNReal.ofReal ((Real.sqrt n)⁻¹) := by
    rw [rescaledCell, volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.volume_Ico]
    congr 1
    field_simp [hsn_pos.ne']
    ring
  rw [Measure.real, hvol, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ inv_nonneg.mpr hsn_pos.le),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr hsn_pos.le),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hn_pos.le]
  congr 1
  ring

private lemma pairwiseDisjoint_rescaledCell {d : ℕ} {n : ℕ} (hn : n ≠ 0) (c : Fin d → ℝ) :
    Pairwise (Disjoint on rescaledCell n c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  intro k₁ k₂ hne
  change Disjoint (rescaledCell n c k₁) (rescaledCell n c k₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  have h1 := hx₁ i (Set.mem_univ i)
  have h2 := hx₂ i (Set.mem_univ i)
  rw [Set.mem_Ico, div_le_iff₀ hsn_pos, lt_div_iff₀ hsn_pos] at h1 h2
  have hlt1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := by linarith
  have hlt2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := by linarith
  have hk1 : k₁ i < k₂ i + 1 := by exact_mod_cast hlt1
  have hk2 : k₂ i < k₁ i + 1 := by exact_mod_cast hlt2
  omega

private lemma mem_rescaledCell_iff_floor {d : ℕ} {n : ℕ} (hn : n ≠ 0) (c : Fin d → ℝ)
    (k : Fin d → ℤ) (x : Fin d → ℝ) :
    x ∈ rescaledCell n c k ↔ ∀ i : Fin d, k i = ⌊x i * Real.sqrt n + (n : ℝ) * c i⌋ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  simp only [rescaledCell, Set.mem_univ_pi, Set.mem_Ico]
  refine forall_congr' fun i ↦ ?_
  rw [div_le_iff₀ hsn_pos, lt_div_iff₀ hsn_pos]
  constructor
  · rintro ⟨h1, h2⟩
    exact (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
  · intro hk
    obtain ⟨h1, h2⟩ := Int.floor_eq_iff.mp hk.symm
    exact ⟨by linarith, by linarith⟩

private lemma quadForm_rescaled_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {n : ℕ} (hn : n ≠ 0)
    (c : Fin d → ℝ) (k : Fin d → ℤ) :
    (n : ℝ) *
        dotProduct (fun i ↦ (k i : ℝ) / (n : ℝ) - c i)
          (A.mulVec (fun i ↦ (k i : ℝ) / (n : ℝ) - c i)) =
      dotProduct (fun i ↦ ((k i : ℝ) - (n : ℝ) * c i) / Real.sqrt n)
        (A.mulVec (fun i ↦ ((k i : ℝ) - (n : ℝ) * c i) / Real.sqrt n)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hvec : (fun i ↦ ((k i : ℝ) - (n : ℝ) * c i) / Real.sqrt n) =
      (Real.sqrt n) • (fun i ↦ (k i : ℝ) / (n : ℝ) - c i) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [hn_pos.ne', hsn_ne]
    rw [hsq]
    ring
  rw [hvec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Real.mul_self_sqrt hn_pos.le]

/-- General Riemann-sum convergence for multivariate Gaussian lattice sums along any unbounded
scale sequence $\varphi_m \to \infty$ and any sequence of finite lattice windows
$W_m \subseteq \mathbb{Z}^d$ that eventually contain the floor lattice point of every
$x \in \mathbb{R}^d$. -/
private theorem tendsto_window_exp_neg_half_quadForm_comp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (c : Fin d → ℝ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (W : ℕ → Finset (Fin d → ℤ))
    (hW : ∀ x : Fin d → ℝ,
      ∀ᶠ m : ℕ in atTop, (fun i : Fin d ↦ ⌊x i * Real.sqrt (φ m) + (φ m : ℝ) * c i⌋) ∈ W m) :
    Tendsto
      (fun m : ℕ ↦
        (φ m : ℝ) ^ (-(d : ℝ) / 2) *
          ∑ k ∈ W m,
            Real.exp (-(φ m : ℝ) / 2 *
              dotProduct (fun i ↦ (k i : ℝ) / (φ m : ℝ) - c i)
                (A.mulVec (fun i ↦ (k i : ℝ) / (φ m : ℝ) - c i))))
      atTop (𝓝 ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)) := by
  classical
  obtain ⟨lam, hlam_pos, hlam_le⟩ := exists_pos_le_quadForm_of_posDef hA
  let g : ℕ → (Fin d → ℤ) → ℝ := fun m k ↦
    Real.exp (-(φ m : ℝ) / 2 *
      dotProduct (fun i ↦ (k i : ℝ) / (φ m : ℝ) - c i)
        (A.mulVec (fun i ↦ (k i : ℝ) / (φ m : ℝ) - c i)))
  let F : ℕ → (Fin d → ℝ) → ℝ := fun m x ↦
    if φ m = 0 then 0
    else ∑ k ∈ W m, (rescaledCell (φ m) c k).indicator (fun _ ↦ g m k) x
  let f : (Fin d → ℝ) → ℝ := fun x ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (A.mulVec x))
  let bound : (Fin d → ℝ) → ℝ := fun x ↦
    Real.exp (lam * (d : ℝ) / 2) * ∏ i : Fin d, Real.exp (-(lam / 4) * (x i) ^ 2)
  have hint_eq : ∀ m : ℕ, φ m ≠ 0 →
      ∫ x : Fin d → ℝ, F m x = (φ m : ℝ) ^ (-(d : ℝ) / 2) * ∑ k ∈ W m, g m k := by
    intro m hm
    have hF_eq : F m = fun x ↦ ∑ k ∈ W m, (rescaledCell (φ m) c k).indicator (fun _ ↦ g m k) x := by
      funext x; simp [F, hm]
    rw [hF_eq, MeasureTheory.integral_finsetSum]
    · simp_rw [integral_indicator_const _ (measurableSet_rescaledCell (φ m) c _), smul_eq_mul,
        volume_real_rescaledCell hm c _, ← Finset.mul_sum]
    · intro k _
      exact (integrableOn_const
        (hs := (volume_rescaledCell_lt_top hm c k).ne)).integrable_indicator
        (measurableSet_rescaledCell (φ m) c k)
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) volume := by
    intro m
    by_cases hm : φ m = 0
    · have h0 : F m = fun _ ↦ 0 := by funext x; simp [F, hm]
      rw [h0]; exact aestronglyMeasurable_const
    · have hF_eq : F m = fun x ↦ ∑ k ∈ W m,
          (rescaledCell (φ m) c k).indicator (fun _ ↦ g m k) x := by
        funext x; simp [F, hm]
      rw [hF_eq]
      exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        aestronglyMeasurable_const.indicator (measurableSet_rescaledCell (φ m) c k)
  have hbound_int : Integrable bound volume := by
    refine Integrable.const_mul ?_ _
    exact Integrable.fintype_prod (𝕜 := ℝ)
      (f := fun (_ : Fin d) (t : ℝ) ↦ Real.exp (-(lam / 4) * t ^ 2))
      (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) fun _ ↦
      integrable_exp_neg_mul_sq (by linarith)
  have hF_dom : ∀ m : ℕ, ∀ᵐ x : Fin d → ℝ, ‖F m x‖ ≤ bound x := by
    intro m
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hbound_nn : 0 ≤ bound x :=
      mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    by_cases hm : φ m = 0
    · simpa [F, hm] using hbound_nn
    · have hm_pos : (0 : ℝ) < (φ m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hm_ge_one : (1 : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hsm_pos : 0 < Real.sqrt (φ m) := Real.sqrt_pos.mpr hm_pos
      let k₀ : Fin d → ℤ := fun i ↦ ⌊x i * Real.sqrt (φ m) + (φ m : ℝ) * c i⌋
      have hx_mem : x ∈ rescaledCell (φ m) c k₀ :=
        (mem_rescaledCell_iff_floor hm c k₀ x).mpr fun _ ↦ rfl
      have hF_val : F m x = if k₀ ∈ W m then g m k₀ else 0 := by
        simp only [F, hm, ↓reduceIte]
        by_cases hk₀ : k₀ ∈ W m
        · simp only [hk₀, ↓reduceIte]
          rw [Finset.sum_eq_single k₀]
          · simp [hx_mem]
          · intro k _ hkne
            have hnot : x ∉ rescaledCell (φ m) c k := fun hmem ↦
              Set.disjoint_left.mp (pairwiseDisjoint_rescaledCell hm c hkne) hmem hx_mem
            simp [hnot]
          · intro hnot; exact absurd hk₀ hnot
        · simp only [hk₀, ↓reduceIte]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkne : k ≠ k₀ := fun h ↦ hk₀ (h ▸ hk)
          have hnot : x ∉ rescaledCell (φ m) c k := fun hmem ↦
            Set.disjoint_left.mp (pairwiseDisjoint_rescaledCell hm c hkne) hmem hx_mem
          simp [hnot]
      rw [hF_val]
      split_ifs with hk₀
      · have hg_nn : 0 ≤ g m k₀ := (Real.exp_pos _).le
        rw [Real.norm_of_nonneg hg_nn]
        let y : Fin d → ℝ := fun i ↦ ((k₀ i : ℝ) - (φ m : ℝ) * c i) / Real.sqrt (φ m)
        have hg_eq : g m k₀ = Real.exp (-(1 / 2 : ℝ) * dotProduct y (A.mulVec y)) := by
          dsimp only [g, y]
          congr 1
          have hq := quadForm_rescaled_eq (A := A) hm c k₀
          linarith
        rw [hg_eq]
        have hxy : ∀ i : Fin d, (x i) ^ 2 ≤ 2 * (y i) ^ 2 + 2 := by
          intro i
          have hfl1 := Int.floor_le (x i * Real.sqrt (φ m) + (φ m : ℝ) * c i)
          have hfl2 := Int.lt_floor_add_one (x i * Real.sqrt (φ m) + (φ m : ℝ) * c i)
          have hdiff : 0 ≤ x i - y i ∧ x i - y i < 1 / Real.sqrt (φ m) := by
            dsimp only [y]
            constructor
            · rw [sub_nonneg, div_le_iff₀ hsm_pos]; linarith
            · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hsm_pos]; linarith
          have hdiff_sq : (x i - y i) ^ 2 ≤ 1 := by
            have h1 : (1 / Real.sqrt (φ m)) ^ 2 ≤ 1 := by
              rw [div_pow, one_pow, Real.sq_sqrt hm_pos.le, div_le_one hm_pos]
              exact hm_ge_one
            nlinarith [hdiff.1, hdiff.2]
          have hquad : (x i) ^ 2 ≤ 2 * (y i) ^ 2 + 2 * (x i - y i) ^ 2 := by
            nlinarith [sq_nonneg (x i - 2 * y i)]
          linarith
        have hsum_ineq :
            ∑ i : Fin d, (x i) ^ 2 ≤ 2 * (∑ i : Fin d, (y i) ^ 2) + 2 * (d : ℝ) := by
          calc
            ∑ i : Fin d, (x i) ^ 2 ≤ ∑ i : Fin d, (2 * (y i) ^ 2 + 2) :=
              Finset.sum_le_sum fun i _ ↦ hxy i
            _ = 2 * (∑ i : Fin d, (y i) ^ 2) + 2 * (d : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              ring
        have hcoerc := hlam_le y
        have hbound_eq : bound x =
            Real.exp (lam * (d : ℝ) / 2 - (lam / 4) * ∑ i : Fin d, (x i) ^ 2) := by
          dsimp only [bound]
          rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
          congr 1
          ring
        rw [hbound_eq]
        exact Real.exp_le_exp.mpr (by nlinarith)
      · simpa using hbound_nn
  have hF_lim : ∀ᵐ x : Fin d → ℝ, Tendsto (fun m ↦ F m x) atTop (𝓝 (f x)) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    let y : ℕ → Fin d → ℝ := fun m i ↦
      ((⌊x i * Real.sqrt (φ m) + (φ m : ℝ) * c i⌋ : ℝ) - (φ m : ℝ) * c i) / Real.sqrt (φ m)
    have hy_tendsto : Tendsto y atTop (𝓝 x) := by
      rw [tendsto_pi_nhds]
      intro i
      have hsqrt_top : Tendsto (fun m : ℕ ↦ Real.sqrt (φ m)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp hφ
      have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / Real.sqrt (φ m)) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt_top
      have hlow : Tendsto (fun m : ℕ ↦ x i - 1 / Real.sqrt (φ m)) atTop (𝓝 (x i)) := by
        simpa using tendsto_const_nhds.sub hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [hφ.eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < (φ m : ℝ) := by exact_mod_cast hm
        have hsm_pos : 0 < Real.sqrt (φ m) := Real.sqrt_pos.mpr hm_pos
        dsimp only [y]
        have hlt := Int.lt_floor_add_one (x i * Real.sqrt (φ m) + (φ m : ℝ) * c i)
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hsm_pos]
        linarith
      · filter_upwards [hφ.eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < (φ m : ℝ) := by exact_mod_cast hm
        have hsm_pos : 0 < Real.sqrt (φ m) := Real.sqrt_pos.mpr hm_pos
        dsimp only [y]
        have hle := Int.floor_le (x i * Real.sqrt (φ m) + (φ m : ℝ) * c i)
        rw [div_le_iff₀ hsm_pos]
        linarith
    have hf_cont : Continuous f := by
      refine Real.continuous_exp.comp (continuous_const.mul ?_)
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    have hf_lim : Tendsto (fun m ↦ f (y m)) atTop (𝓝 (f x)) :=
      (hf_cont.tendsto x).comp hy_tendsto
    refine hf_lim.congr' ?_
    filter_upwards [hφ.eventually_ge_atTop 1, hW x] with m hm hmem
    have hm_ne : φ m ≠ 0 := by omega
    let k₀ : Fin d → ℤ := fun i ↦ ⌊x i * Real.sqrt (φ m) + (φ m : ℝ) * c i⌋
    have hx_mem : x ∈ rescaledCell (φ m) c k₀ :=
      (mem_rescaledCell_iff_floor hm_ne c k₀ x).mpr fun _ ↦ rfl
    have hF_val : F m x = g m k₀ := by
      simp only [F, hm_ne, ↓reduceIte]
      rw [Finset.sum_eq_single k₀]
      · simp [hx_mem]
      · intro k _ hkne
        have hnot : x ∉ rescaledCell (φ m) c k := fun hmem' ↦
          Set.disjoint_left.mp (pairwiseDisjoint_rescaledCell hm_ne c hkne) hmem' hx_mem
        simp [hnot]
      · intro hnot; exact absurd hmem hnot
    rw [hF_val]
    dsimp only [f, g, y]
    congr 1
    have hq := quadForm_rescaled_eq (A := A) hm_ne c k₀
    linarith
  have hdom_conv : Tendsto (fun m : ℕ ↦ ∫ x : Fin d → ℝ, F m x) atTop (𝓝 (∫ x, f x)) :=
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_dom hF_lim
  rw [integral_exp_neg_half_quadForm_of_posDef hA] at hdom_conv
  refine hdom_conv.congr' ?_
  filter_upwards [hφ.eventually_ge_atTop 1] with m hm
  exact hint_eq m (by omega)

private lemma eventually_floor_mem_intLatticeBox {d : ℕ} (c : Fin d → ℝ) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {R : ℕ → ℝ}
    (hR : Tendsto (fun m : ℕ ↦ Real.sqrt (φ m) * R m) atTop atTop) (x : Fin d → ℝ) :
    ∀ᶠ m : ℕ in atTop,
      (fun i : Fin d ↦ ⌊x i * Real.sqrt (φ m) + (φ m : ℝ) * c i⌋) ∈
        intLatticeBox (φ m) c (R m) := by
  let M : ℝ := ∑ i : Fin d, |x i| + 1
  have hM_pos : 0 < M :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  filter_upwards [hφ.eventually_ge_atTop 1, hR.eventually_ge_atTop M] with m hm hRM
  have hm_ne : φ m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (φ m : ℝ) := by exact_mod_cast hm
  have hsm_pos : 0 < Real.sqrt (φ m) := Real.sqrt_pos.mpr hm_pos
  have hR_nonneg : 0 ≤ R m :=
    ((mul_pos_iff_of_pos_left hsm_pos).mp (lt_of_lt_of_le hM_pos hRM)).le
  rw [mem_intLatticeBox_iff hm_ne]
  refine ⟨hR_nonneg, fun i ↦ ?_⟩
  have hfl1 := Int.floor_le (x i * Real.sqrt (φ m) + (φ m : ℝ) * c i)
  have hfl2 := Int.lt_floor_add_one (x i * Real.sqrt (φ m) + (φ m : ℝ) * c i)
  have hxi_le : |x i| + 1 ≤ M := by
    have hsingle : |x i| ≤ ∑ j : Fin d, |x j| :=
      Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hdiff_le : |(⌊x i * Real.sqrt (φ m) + (φ m : ℝ) * c i⌋ : ℝ) - (φ m : ℝ) * c i| ≤
      (|x i| + 1) * Real.sqrt (φ m) := by
    have hsm_ge_one : 1 ≤ Real.sqrt (φ m) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
    rw [abs_le]
    have hax : -|x i| ≤ x i ∧ x i ≤ |x i| := ⟨neg_abs_le _, le_abs_self _⟩
    constructor <;> nlinarith
  have hdiv_eq : (⌊x i * Real.sqrt (φ m) + (φ m : ℝ) * c i⌋ : ℝ) / (φ m : ℝ) - c i =
      ((⌊x i * Real.sqrt (φ m) + (φ m : ℝ) * c i⌋ : ℝ) - (φ m : ℝ) * c i) / (φ m : ℝ) := by
    field_simp [hm_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
  have hsq : Real.sqrt (φ m) * Real.sqrt (φ m) = (φ m : ℝ) := Real.mul_self_sqrt hm_pos.le
  calc
    |(⌊x i * Real.sqrt (φ m) + (φ m : ℝ) * c i⌋ : ℝ) - (φ m : ℝ) * c i|
        ≤ (|x i| + 1) * Real.sqrt (φ m) := hdiff_le
    _ ≤ M * Real.sqrt (φ m) := mul_le_mul_of_nonneg_right hxi_le hsm_pos.le
    _ ≤ (Real.sqrt (φ m) * R m) * Real.sqrt (φ m) := mul_le_mul_of_nonneg_right hRM hsm_pos.le
    _ = R m * (φ m : ℝ) := by nlinarith [hsq]

/-- **Multivariate Gaussian lattice-sum convergence on $\mathbb{Z}^d$ $\ell^\infty$ boxes**:
for a real symmetric positive-definite matrix $A \in \mathbb{R}^{d \times d}$, any center
$c \in \mathbb{R}^d$, and any radius sequence $R_n$ satisfying $\sqrt{n}\, R_n \to \infty$,
$$n^{-d/2} \sum_{k \in \mathrm{intLatticeBox}(n, c, R_n)}
  \exp\!\left(-\frac{n}{2} (k / n - c)^\top A (k / n - c)\right)
  \xrightarrow[n \to \infty]{} \frac{(2\pi)^{d/2}}{\sqrt{\det A}}.$$ -/
theorem tendsto_intLatticeBox_exp_neg_half_quadForm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (c : Fin d → ℝ) {R : ℕ → ℝ}
    (hR : Tendsto (fun n : ℕ ↦ Real.sqrt n * R n) atTop atTop) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ (-(d : ℝ) / 2) *
          ∑ k ∈ intLatticeBox n c (R n),
            Real.exp (-(n : ℝ) / 2 *
              dotProduct (fun i ↦ (k i : ℝ) / (n : ℝ) - c i)
                (A.mulVec (fun i ↦ (k i : ℝ) / (n : ℝ) - c i))))
      atTop (𝓝 ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)) :=
  tendsto_window_exp_neg_half_quadForm_comp hA c tendsto_id
    (fun n ↦ intLatticeBox n c (R n)) (eventually_floor_mem_intLatticeBox c tendsto_id hR)

/-- **Multivariate Gaussian lattice-sum convergence on $\mathbb{Z}^d$ $\ell^2$ balls**:
for a real symmetric positive-definite matrix $A \in \mathbb{R}^{d \times d}$, any center
$c \in \mathbb{R}^d$, and any radius sequence $R_n$ satisfying $\sqrt{n}\, R_n \to \infty$,
$$n^{-d/2} \sum_{k \in \mathrm{intLatticeBall}(n, c, R_n)}
  \exp\!\left(-\frac{n}{2} (k / n - c)^\top A (k / n - c)\right)
  \xrightarrow[n \to \infty]{} \frac{(2\pi)^{d/2}}{\sqrt{\det A}}.$$ -/
theorem tendsto_intLatticeBall_exp_neg_half_quadForm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (c : Fin d → ℝ) {R : ℕ → ℝ}
    (hR : Tendsto (fun n : ℕ ↦ Real.sqrt n * R n) atTop atTop) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ (-(d : ℝ) / 2) *
          ∑ k ∈ intLatticeBall n c (R n),
            Real.exp (-(n : ℝ) / 2 *
              dotProduct (fun i ↦ (k i : ℝ) / (n : ℝ) - c i)
                (A.mulVec (fun i ↦ (k i : ℝ) / (n : ℝ) - c i))))
      atTop (𝓝 ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)) := by
  refine tendsto_window_exp_neg_half_quadForm_comp hA c tendsto_id
    (fun n ↦ intLatticeBall n c (R n)) fun x ↦ ?_
  let M : ℝ := Real.sqrt (∑ i : Fin d, (|x i| + 1) ^ 2) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  filter_upwards [eventually_ge_atTop 1, hR.eventually_ge_atTop M] with n hn hRM
  have hn_ne : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsn_ge_one : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hR_nonneg : 0 ≤ R n :=
    ((mul_pos_iff_of_pos_left hsn_pos).mp (lt_of_lt_of_le hM_pos hRM)).le
  rw [mem_intLatticeBall_iff hn_ne]
  refine ⟨hR_nonneg, ?_⟩
  have hterm : ∀ i : Fin d,
      ((⌊x i * Real.sqrt n + (n : ℝ) * c i⌋ : ℝ) / (n : ℝ) - c i) ^ 2 ≤
        (|x i| + 1) ^ 2 / (n : ℝ) := by
    intro i
    have hfl1 := Int.floor_le (x i * Real.sqrt n + (n : ℝ) * c i)
    have hfl2 := Int.lt_floor_add_one (x i * Real.sqrt n + (n : ℝ) * c i)
    have hax : -|x i| ≤ x i ∧ x i ≤ |x i| := ⟨neg_abs_le _, le_abs_self _⟩
    have habs : |(⌊x i * Real.sqrt n + (n : ℝ) * c i⌋ : ℝ) - (n : ℝ) * c i| ≤
        (|x i| + 1) * Real.sqrt n := by
      rw [abs_le]
      constructor <;> nlinarith
    have hdiv_eq : (⌊x i * Real.sqrt n + (n : ℝ) * c i⌋ : ℝ) / (n : ℝ) - c i =
        ((⌊x i * Real.sqrt n + (n : ℝ) * c i⌋ : ℝ) - (n : ℝ) * c i) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hdiv_eq, div_pow, ← sq_abs, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    have hsq1 : |(⌊x i * Real.sqrt n + (n : ℝ) * c i⌋ : ℝ) - (n : ℝ) * c i| ^ 2 ≤
        ((|x i| + 1) * Real.sqrt n) ^ 2 := by
      nlinarith [abs_nonneg ((⌊x i * Real.sqrt n + (n : ℝ) * c i⌋ : ℝ) - (n : ℝ) * c i)]
    have hsq2 : ((|x i| + 1) * Real.sqrt n) ^ 2 = (|x i| + 1) ^ 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
    nlinarith [hsq1, hsq2]
  have hsum_le :
      ∑ i : Fin d, ((⌊x i * Real.sqrt n + (n : ℝ) * c i⌋ : ℝ) / (n : ℝ) - c i) ^ 2 ≤
        (∑ i : Fin d, (|x i| + 1) ^ 2) / (n : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  refine hsum_le.trans ?_
  rw [div_le_iff₀ hn_pos]
  have hS_nn : 0 ≤ ∑ i : Fin d, (|x i| + 1) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM_sq : ∑ i : Fin d, (|x i| + 1) ^ 2 ≤ M ^ 2 := by
    have h1 : Real.sqrt (∑ i : Fin d, (|x i| + 1) ^ 2) ≤ M := by linarith
    have h2 : (Real.sqrt (∑ i : Fin d, (|x i| + 1) ^ 2)) ^ 2 ≤ M ^ 2 := by
      nlinarith [Real.sqrt_nonneg (∑ i : Fin d, (|x i| + 1) ^ 2)]
    rwa [Real.sq_sqrt hS_nn] at h2
  have hRM_sq : M ^ 2 ≤ (Real.sqrt n * R n) ^ 2 := by nlinarith
  have hrhs : (Real.sqrt n * R n) ^ 2 = R n ^ 2 * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
  linarith

/-- **Multivariate Gaussian lattice-sum convergence on $\mathbb{N}^d$ $\ell^\infty$ boxes**:
when the center $c$ lies in the open positive orthant ($c_i > 0$ for all $i$) and $R_n \to 0$ with
$\sqrt{n}\, R_n \to \infty$, the normalized Gaussian sum over `natLatticeBox n c (R n)` converges
to $(2\pi)^{d/2} / \sqrt{\det A}$. -/
theorem tendsto_natLatticeBox_exp_neg_half_quadForm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {c : Fin d → ℝ} (hc : ∀ i : Fin d, 0 < c i) {R : ℕ → ℝ}
    (hR0 : Tendsto R atTop (𝓝 0))
    (hR : Tendsto (fun n : ℕ ↦ Real.sqrt n * R n) atTop atTop) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ (-(d : ℝ) / 2) *
          ∑ k ∈ natLatticeBox n c (R n),
            Real.exp (-(n : ℝ) / 2 *
              dotProduct (fun i ↦ (k i : ℝ) / (n : ℝ) - c i)
                (A.mulVec (fun i ↦ (k i : ℝ) / (n : ℝ) - c i))))
      atTop (𝓝 ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)) := by
  refine (tendsto_intLatticeBox_exp_neg_half_quadForm hA c hR).congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i : Fin d, R n < c i := by
    rw [Filter.eventually_all]
    intro i
    exact hR0.eventually (Iio_mem_nhds (hc i))
  filter_upwards [hev] with n hRc
  congr 1
  exact (sum_natLatticeBox_eq_intLatticeBox hRc
    (fun k : Fin d → ℤ ↦ Real.exp (-(n : ℝ) / 2 *
      dotProduct (fun i ↦ (k i : ℝ) / (n : ℝ) - c i)
        (A.mulVec (fun i ↦ (k i : ℝ) / (n : ℝ) - c i))))).symm

/-- **Multivariate Gaussian lattice-sum convergence on $\mathbb{N}^d$ $\ell^2$ balls**:
when the center $c$ lies in the open positive orthant ($c_i > 0$ for all $i$) and $R_n \to 0$ with
$\sqrt{n}\, R_n \to \infty$, the normalized Gaussian sum over `natLatticeBallPi n c (R n)` converges
to $(2\pi)^{d/2} / \sqrt{\det A}$. -/
theorem tendsto_natLatticeBallPi_exp_neg_half_quadForm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {c : Fin d → ℝ} (hc : ∀ i : Fin d, 0 < c i) {R : ℕ → ℝ}
    (hR0 : Tendsto R atTop (𝓝 0))
    (hR : Tendsto (fun n : ℕ ↦ Real.sqrt n * R n) atTop atTop) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ (-(d : ℝ) / 2) *
          ∑ k ∈ natLatticeBallPi n c (R n),
            Real.exp (-(n : ℝ) / 2 *
              dotProduct (fun i ↦ (k i : ℝ) / (n : ℝ) - c i)
                (A.mulVec (fun i ↦ (k i : ℝ) / (n : ℝ) - c i))))
      atTop (𝓝 ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)) := by
  refine (tendsto_intLatticeBall_exp_neg_half_quadForm hA c hR).congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i : Fin d, R n < c i := by
    rw [Filter.eventually_all]
    intro i
    exact hR0.eventually (Iio_mem_nhds (hc i))
  filter_upwards [hev] with n hRc
  congr 1
  exact (sum_natLatticeBallPi_eq_intLatticeBall hRc
    (fun k : Fin d → ℤ ↦ Real.exp (-(n : ℝ) / 2 *
      dotProduct (fun i ↦ (k i : ℝ) / (n : ℝ) - c i)
        (A.mulVec (fun i ↦ (k i : ℝ) / (n : ℝ) - c i))))).symm

end GaussianLatticeSumConvergence

/-! ### 4. General Discrete Laplace's Method on a Lattice -/

section DiscreteLaplaceMethod

/-- Core perturbation lemma for discrete Laplace's method along an arbitrary positive scale
sequence $s_m > 0$ (e.g., $s_m = \exp(n f_0)$ or $s_m = \exp(\varphi_m f_0)$). -/
private lemma tendsto_discrete_laplace_core {α : Type*} [DecidableEq α]
    {S W : ℕ → Finset α} {a w err : ℕ → α → ℝ} {scale : ℕ → ℝ} {g₀ L : ℝ}
    (hscale : ∀ m : ℕ, 0 < scale m)
    (hsub : ∀ᶠ m : ℕ in atTop, W m ⊆ S m)
    (hw_nn : ∀ m k, 0 ≤ w m k)
    (hw_lim : Tendsto (fun m : ℕ ↦ ∑ k ∈ W m, w m k) atTop (𝓝 L))
    (hlocal : ∀ᶠ m : ℕ in atTop, ∀ k ∈ W m,
      a m k = (1 + err m k) * g₀ * scale m * w m k)
    (herr : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ k ∈ W m, |err m k| ≤ ε)
    (htail : Tendsto (fun m : ℕ ↦ (∑ k ∈ S m \ W m, a m k) / scale m) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ S m, a m k) / scale m) atTop (𝓝 (g₀ * L)) := by
  have hL_nn : 0 ≤ L :=
    ge_of_tendsto' hw_lim fun m ↦ Finset.sum_nonneg fun k _ ↦ hw_nn m k
  have herr_sum : Tendsto (fun m : ℕ ↦ ∑ k ∈ W m, err m k * g₀ * w m k) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let C : ℝ := |g₀| * (L + 1) + 1
    have hC_pos : 0 < C := by positivity
    let ε : ℝ := δ / (2 * C)
    have hε_pos : 0 < ε := by positivity
    have h1 : ∀ᶠ m : ℕ in atTop, ∀ k ∈ W m, |err m k| ≤ ε := herr ε hε_pos
    have h2 : ∀ᶠ m : ℕ in atTop, ∑ k ∈ W m, w m k ≤ L + 1 :=
      hw_lim.eventually (Iic_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := (h1.and h2).exists_forall_of_atTop
    refine ⟨N, fun m hm ↦ ?_⟩
    obtain ⟨hm_err, hm_sum⟩ := hN m hm
    rw [Real.dist_eq, sub_zero]
    calc
      |∑ k ∈ W m, err m k * g₀ * w m k|
          ≤ ∑ k ∈ W m, |err m k * g₀ * w m k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ W m, (ε * |g₀|) * w m k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn m k)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hm_err k hk) (abs_nonneg g₀)) (hw_nn m k)
      _ = (ε * |g₀|) * ∑ k ∈ W m, w m k := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε * |g₀|) * (L + 1) :=
          mul_le_mul_of_nonneg_left hm_sum (mul_nonneg hε_pos.le (abs_nonneg g₀))
      _ ≤ ε * C := by
          have : |g₀| * (L + 1) ≤ C := by dsimp only [C]; linarith
          nlinarith [hε_pos]
      _ = δ / 2 := by
          dsimp only [ε]
          field_simp [hC_pos.ne']
      _ < δ := half_lt_self hδ
  have hmain : Tendsto
      (fun m : ℕ ↦ g₀ * (∑ k ∈ W m, w m k) + (∑ k ∈ W m, err m k * g₀ * w m k) +
        (∑ k ∈ S m \ W m, a m k) / scale m)
      atTop (𝓝 (g₀ * L)) := by
    simpa only [add_zero] using ((hw_lim.const_mul g₀).add herr_sum).add htail
  refine hmain.congr' ?_
  filter_upwards [hsub, hlocal] with m hm_sub hm_loc
  have hsc_ne : scale m ≠ 0 := (hscale m).ne'
  rw [← Finset.sum_sdiff hm_sub, add_div]
  have hW_eq : (∑ k ∈ W m, a m k) / scale m =
      g₀ * (∑ k ∈ W m, w m k) + ∑ k ∈ W m, err m k * g₀ * w m k := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hm_loc k hk]
    field_simp [hsc_ne]
  rw [hW_eq, add_comm ((∑ k ∈ S m \ W m, a m k) / scale m)]

private lemma local_gaussian_factor_eq (e g₀ f₀ n : ℝ) (q : ℝ) (s : ℝ) :
    (1 + e) * g₀ * s * Real.exp (n * f₀ - n / 2 * q) =
      (1 + e) * g₀ * Real.exp (n * f₀) * (s * Real.exp (-n / 2 * q)) := by
  rw [sub_eq_add_neg, Real.exp_add]
  have hneg : -(n / 2 * q) = -n / 2 * q := by ring
  rw [hneg]
  ring

/-- Unified Gaussian-window specialization of `tendsto_discrete_laplace_core` over an arbitrary
lattice carrier `α` equipped with a coordinate projection `embed : α → Fin d → ℝ` and an unbounded
scale sequence `φ : ℕ → ℕ`. -/
private lemma tendsto_discrete_laplace_of_gaussian_window {d : ℕ} {α : Type*} [DecidableEq α]
    {A : Matrix (Fin d) (Fin d) ℝ} {embed : α → Fin d → ℝ}
    {φ : ℕ → ℕ} {S W : ℕ → Finset α} {a err : ℕ → α → ℝ} {c : Fin d → ℝ} {g₀ f₀ : ℝ}
    (hgauss : Tendsto
      (fun m : ℕ ↦
        (φ m : ℝ) ^ (-(d : ℝ) / 2) *
          ∑ k ∈ W m,
            Real.exp (-(φ m : ℝ) / 2 *
              dotProduct (fun i ↦ embed k i / (φ m : ℝ) - c i)
                (A.mulVec (fun i ↦ embed k i / (φ m : ℝ) - c i))))
      atTop (𝓝 ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)))
    (hsub : ∀ᶠ m : ℕ in atTop, W m ⊆ S m)
    (hlocal : ∀ᶠ m : ℕ in atTop, ∀ k ∈ W m,
      a m k = (1 + err m k) * g₀ * (φ m : ℝ) ^ (-(d : ℝ) / 2) *
        Real.exp ((φ m : ℝ) * f₀ - (φ m : ℝ) / 2 *
          dotProduct (fun i ↦ embed k i / (φ m : ℝ) - c i)
            (A.mulVec (fun i ↦ embed k i / (φ m : ℝ) - c i))))
    (herr : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ k ∈ W m, |err m k| ≤ ε)
    (htail : Tendsto
      (fun m : ℕ ↦ (∑ k ∈ S m \ W m, a m k) / Real.exp ((φ m : ℝ) * f₀))
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ S m, a m k) / Real.exp ((φ m : ℝ) * f₀))
      atTop (𝓝 (g₀ * (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)) := by
  let w : ℕ → α → ℝ := fun m k ↦
    (φ m : ℝ) ^ (-(d : ℝ) / 2) *
      Real.exp (-(φ m : ℝ) / 2 *
        dotProduct (fun i ↦ embed k i / (φ m : ℝ) - c i)
          (A.mulVec (fun i ↦ embed k i / (φ m : ℝ) - c i)))
  have hw_nn : ∀ m k, 0 ≤ w m k := fun m k ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (φ m)) _) (Real.exp_pos _).le
  have hw_lim : Tendsto (fun m : ℕ ↦ ∑ k ∈ W m, w m k) atTop
      (𝓝 ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)) :=
    hgauss.congr fun m ↦ Finset.mul_sum _ _ _
  have hloc' : ∀ᶠ m : ℕ in atTop, ∀ k ∈ W m,
      a m k = (1 + err m k) * g₀ * Real.exp ((φ m : ℝ) * f₀) * w m k := by
    filter_upwards [hlocal] with m hm k hk
    rw [hm k hk]
    exact local_gaussian_factor_eq _ _ _ _ _ _
  simpa only [mul_div_assoc] using
    tendsto_discrete_laplace_core (fun m ↦ Real.exp_pos ((φ m : ℝ) * f₀))
      hsub hw_nn hw_lim hloc' herr htail

/-- **Discrete Laplace's method on $\mathbb{Z}^d$ ($\ell^\infty$ box window)**:
if $S_n \subseteq \mathbb{Z}^d$ eventually contains `intLatticeBox n c (R n)` with
$\sqrt{n}\, R_n \to \infty$, the summands inside the box admit the uniform local Gaussian
approximation
$$a_{n, k} = (1 + \varepsilon_{n, k})\, g_0\, n^{-d/2}
  \exp\!\left(n f_0 - \frac{n}{2} (k / n - c)^\top A (k / n - c)\right)$$
with $\sup_{k \in \mathrm{box}} |\varepsilon_{n, k}| \to 0$, and the tail sum outside the box is
$o(\mathrm{e}^{n f_0})$, then
$$\frac{1}{\mathrm{e}^{n f_0}} \sum_{k \in S_n} a_{n, k}
  \xrightarrow[n \to \infty]{} g_0 \frac{(2\pi)^{d/2}}{\sqrt{\det A}}.$$ -/
theorem tendsto_discrete_laplace_sum_intBox {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {S : ℕ → Finset (Fin d → ℤ)} {a err : ℕ → (Fin d → ℤ) → ℝ}
    {c : Fin d → ℝ} {R : ℕ → ℝ} {g₀ f₀ : ℝ}
    (hR : Tendsto (fun n : ℕ ↦ Real.sqrt n * R n) atTop atTop)
    (hsub : ∀ᶠ n : ℕ in atTop, intLatticeBox n c (R n) ⊆ S n)
    (hlocal : ∀ᶠ n : ℕ in atTop, ∀ k ∈ intLatticeBox n c (R n),
      a n k = (1 + err n k) * g₀ * (n : ℝ) ^ (-(d : ℝ) / 2) *
        Real.exp ((n : ℝ) * f₀ - (n : ℝ) / 2 *
          dotProduct (fun i ↦ (k i : ℝ) / (n : ℝ) - c i)
            (A.mulVec (fun i ↦ (k i : ℝ) / (n : ℝ) - c i))))
    (herr : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ∈ intLatticeBox n c (R n), |err n k| ≤ ε)
    (htail : Tendsto
      (fun n : ℕ ↦ (∑ k ∈ S n \ intLatticeBox n c (R n), a n k) / Real.exp ((n : ℝ) * f₀))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ S n, a n k) / Real.exp ((n : ℝ) * f₀))
      atTop (𝓝 (g₀ * (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)) :=
  tendsto_discrete_laplace_of_gaussian_window (φ := id)
    (embed := fun (k : Fin d → ℤ) i ↦ (k i : ℝ))
    (tendsto_intLatticeBox_exp_neg_half_quadForm hA c hR) hsub hlocal herr htail

/-- **Discrete Laplace's method on $\mathbb{Z}^d$ ($\ell^2$ ball window)**:
same as `tendsto_discrete_laplace_sum_intBox`, using `intLatticeBall n c (R n)` as the local
window. -/
theorem tendsto_discrete_laplace_sum_intBall {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {S : ℕ → Finset (Fin d → ℤ)} {a err : ℕ → (Fin d → ℤ) → ℝ}
    {c : Fin d → ℝ} {R : ℕ → ℝ} {g₀ f₀ : ℝ}
    (hR : Tendsto (fun n : ℕ ↦ Real.sqrt n * R n) atTop atTop)
    (hsub : ∀ᶠ n : ℕ in atTop, intLatticeBall n c (R n) ⊆ S n)
    (hlocal : ∀ᶠ n : ℕ in atTop, ∀ k ∈ intLatticeBall n c (R n),
      a n k = (1 + err n k) * g₀ * (n : ℝ) ^ (-(d : ℝ) / 2) *
        Real.exp ((n : ℝ) * f₀ - (n : ℝ) / 2 *
          dotProduct (fun i ↦ (k i : ℝ) / (n : ℝ) - c i)
            (A.mulVec (fun i ↦ (k i : ℝ) / (n : ℝ) - c i))))
    (herr : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ∈ intLatticeBall n c (R n), |err n k| ≤ ε)
    (htail : Tendsto
      (fun n : ℕ ↦ (∑ k ∈ S n \ intLatticeBall n c (R n), a n k) / Real.exp ((n : ℝ) * f₀))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ S n, a n k) / Real.exp ((n : ℝ) * f₀))
      atTop (𝓝 (g₀ * (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)) :=
  tendsto_discrete_laplace_of_gaussian_window (φ := id)
    (embed := fun (k : Fin d → ℤ) i ↦ (k i : ℝ))
    (tendsto_intLatticeBall_exp_neg_half_quadForm hA c hR) hsub hlocal herr htail

/-- **Discrete Laplace's method on $\mathbb{N}^d$ ($\ell^\infty$ box window)**:
if $c_i > 0$ for all $i$, $R_n \to 0$ with $\sqrt{n}\, R_n \to \infty$, $S_n \subseteq \mathbb{N}^d$
eventually contains `natLatticeBox n c (R n)`, the summands on `natLatticeBox n c (R n)` satisfy
$$a_{n, k} = (1 + \varepsilon_{n, k})\, g_0\, n^{-d/2}
  \exp\!\left(n f_0 - \frac{n}{2} (k / n - c)^\top A (k / n - c)\right)$$
with $\sup_{k \in \mathrm{box}} |\varepsilon_{n, k}| \to 0$, and the tail sum outside the box is
$o(\mathrm{e}^{n f_0})$, then
$$\frac{1}{\mathrm{e}^{n f_0}} \sum_{k \in S_n} a_{n, k}
  \xrightarrow[n \to \infty]{} g_0 \frac{(2\pi)^{d/2}}{\sqrt{\det A}}.$$ -/
theorem tendsto_discrete_laplace_sum {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {S : ℕ → Finset (Fin d → ℕ)} {a err : ℕ → (Fin d → ℕ) → ℝ}
    {c : Fin d → ℝ} (hc : ∀ i : Fin d, 0 < c i) {R : ℕ → ℝ} {g₀ f₀ : ℝ}
    (hR0 : Tendsto R atTop (𝓝 0))
    (hR : Tendsto (fun n : ℕ ↦ Real.sqrt n * R n) atTop atTop)
    (hsub : ∀ᶠ n : ℕ in atTop, natLatticeBox n c (R n) ⊆ S n)
    (hlocal : ∀ᶠ n : ℕ in atTop, ∀ k ∈ natLatticeBox n c (R n),
      a n k = (1 + err n k) * g₀ * (n : ℝ) ^ (-(d : ℝ) / 2) *
        Real.exp ((n : ℝ) * f₀ - (n : ℝ) / 2 *
          dotProduct (fun i ↦ (k i : ℝ) / (n : ℝ) - c i)
            (A.mulVec (fun i ↦ (k i : ℝ) / (n : ℝ) - c i))))
    (herr : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ∈ natLatticeBox n c (R n), |err n k| ≤ ε)
    (htail : Tendsto
      (fun n : ℕ ↦ (∑ k ∈ S n \ natLatticeBox n c (R n), a n k) / Real.exp ((n : ℝ) * f₀))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ S n, a n k) / Real.exp ((n : ℝ) * f₀))
      atTop (𝓝 (g₀ * (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)) :=
  tendsto_discrete_laplace_of_gaussian_window (φ := id)
    (embed := fun (k : Fin d → ℕ) i ↦ (k i : ℝ))
    (tendsto_natLatticeBox_exp_neg_half_quadForm hA hc hR0 hR) hsub hlocal herr htail

/-- **Discrete Laplace's method on $\mathbb{N}^d$ ($\ell^2$ ball window)**:
same as `tendsto_discrete_laplace_sum`, using `natLatticeBallPi n c (R n)` as the local window. -/
theorem tendsto_discrete_laplace_sum_natBall {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {S : ℕ → Finset (Fin d → ℕ)} {a err : ℕ → (Fin d → ℕ) → ℝ}
    {c : Fin d → ℝ} (hc : ∀ i : Fin d, 0 < c i) {R : ℕ → ℝ} {g₀ f₀ : ℝ}
    (hR0 : Tendsto R atTop (𝓝 0))
    (hR : Tendsto (fun n : ℕ ↦ Real.sqrt n * R n) atTop atTop)
    (hsub : ∀ᶠ n : ℕ in atTop, natLatticeBallPi n c (R n) ⊆ S n)
    (hlocal : ∀ᶠ n : ℕ in atTop, ∀ k ∈ natLatticeBallPi n c (R n),
      a n k = (1 + err n k) * g₀ * (n : ℝ) ^ (-(d : ℝ) / 2) *
        Real.exp ((n : ℝ) * f₀ - (n : ℝ) / 2 *
          dotProduct (fun i ↦ (k i : ℝ) / (n : ℝ) - c i)
            (A.mulVec (fun i ↦ (k i : ℝ) / (n : ℝ) - c i))))
    (herr : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ∈ natLatticeBallPi n c (R n), |err n k| ≤ ε)
    (htail : Tendsto
      (fun n : ℕ ↦ (∑ k ∈ S n \ natLatticeBallPi n c (R n), a n k) / Real.exp ((n : ℝ) * f₀))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ S n, a n k) / Real.exp ((n : ℝ) * f₀))
      atTop (𝓝 (g₀ * (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)) :=
  tendsto_discrete_laplace_of_gaussian_window (φ := id)
    (embed := fun (k : Fin d → ℕ) i ↦ (k i : ℝ))
    (tendsto_natLatticeBallPi_exp_neg_half_quadForm hA hc hR0 hR) hsub hlocal herr htail

/-- **Discrete Laplace's method along an unbounded scale sequence $\varphi : \mathbb{N} \to
\mathbb{N}$**:
given any sequence $\varphi_m \to \infty$ (for instance $\varphi_m = p m$ along a congruence
progression), if the local Gaussian approximation and tail decay hold along the scales
$n = \varphi_m$, then the normalized sum along $\varphi_m$ converges to
$g_0 (2\pi)^{d/2} / \sqrt{\det A}$. -/
theorem tendsto_discrete_laplace_sum_comp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {S : ℕ → Finset (Fin d → ℕ)} {a err : ℕ → (Fin d → ℕ) → ℝ}
    {c : Fin d → ℝ} (hc : ∀ i : Fin d, 0 < c i) {R : ℕ → ℝ} {g₀ f₀ : ℝ}
    (hR0 : Tendsto R atTop (𝓝 0))
    (hR : Tendsto (fun m : ℕ ↦ Real.sqrt (φ m) * R m) atTop atTop)
    (hsub : ∀ᶠ m : ℕ in atTop, natLatticeBox (φ m) c (R m) ⊆ S m)
    (hlocal : ∀ᶠ m : ℕ in atTop, ∀ k ∈ natLatticeBox (φ m) c (R m),
      a m k = (1 + err m k) * g₀ * (φ m : ℝ) ^ (-(d : ℝ) / 2) *
        Real.exp ((φ m : ℝ) * f₀ - (φ m : ℝ) / 2 *
          dotProduct (fun i ↦ (k i : ℝ) / (φ m : ℝ) - c i)
            (A.mulVec (fun i ↦ (k i : ℝ) / (φ m : ℝ) - c i))))
    (herr : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ k ∈ natLatticeBox (φ m) c (R m), |err m k| ≤ ε)
    (htail : Tendsto
      (fun m : ℕ ↦
        (∑ k ∈ S m \ natLatticeBox (φ m) c (R m), a m k) / Real.exp ((φ m : ℝ) * f₀))
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ S m, a m k) / Real.exp ((φ m : ℝ) * f₀))
      atTop (𝓝 (g₀ * (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)) := by
  have hgauss_int := tendsto_window_exp_neg_half_quadForm_comp hA c hφ
    (fun m ↦ intLatticeBox (φ m) c (R m)) (eventually_floor_mem_intLatticeBox c hφ hR)
  have hgauss_nat : Tendsto
      (fun m : ℕ ↦
        (φ m : ℝ) ^ (-(d : ℝ) / 2) *
          ∑ k ∈ natLatticeBox (φ m) c (R m),
            Real.exp (-(φ m : ℝ) / 2 *
              dotProduct (fun i ↦ (k i : ℝ) / (φ m : ℝ) - c i)
                (A.mulVec (fun i ↦ (k i : ℝ) / (φ m : ℝ) - c i))))
      atTop (𝓝 ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt A.det)) := by
    refine hgauss_int.congr' ?_
    have hev : ∀ᶠ m : ℕ in atTop, ∀ i : Fin d, R m < c i := by
      rw [Filter.eventually_all]
      intro i
      exact hR0.eventually (Iio_mem_nhds (hc i))
    filter_upwards [hev] with m hRc
    congr 1
    exact (sum_natLatticeBox_eq_intLatticeBox hRc
      (fun k : Fin d → ℤ ↦ Real.exp (-(φ m : ℝ) / 2 *
        dotProduct (fun i ↦ (k i : ℝ) / (φ m : ℝ) - c i)
          (A.mulVec (fun i ↦ (k i : ℝ) / (φ m : ℝ) - c i))))).symm
  exact tendsto_discrete_laplace_of_gaussian_window (φ := φ)
    (embed := fun (k : Fin d → ℕ) i ↦ (k i : ℝ)) hgauss_nat hsub hlocal herr htail

end DiscreteLaplaceMethod

/-! ### 5. Non-Vacuity Witnesses on a Non-Diagonal $2 \times 2$ Positive-Definite Matrix -/

section NonVacuityWitness

/-- Concrete $2 \times 2$ non-diagonal real symmetric matrix $\begin{pmatrix} 2 & 1 \\ 1 & 2
\end{pmatrix}$ used as a non-vacuity witness for the multivariate Gaussian integral and lattice-sum
asymptotics. -/
def witnessPosDefMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1

/-- Definitional unfolding of `witnessPosDefMat2`. -/
lemma witnessPosDefMat2_def :
    witnessPosDefMat2 = Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1) :=
  rfl

/-- Evaluation lemma for `witnessPosDefMat2`. -/
@[simp, grind =]
lemma witnessPosDefMat2_apply (i j : Fin 2) :
    witnessPosDefMat2 i j = if i = j then (2 : ℝ) else 1 :=
  rfl

/-- `witnessPosDefMat2` is symmetric positive-definite. -/
theorem posDef_witnessPosDefMat2 : witnessPosDefMat2.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, witnessPosDefMat2_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  · have hquad : star x ⬝ᵥ witnessPosDefMat2.mulVec x =
        (x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Pi.star_apply,
        witnessPosDefMat2_apply]
      norm_num
      ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · positivity
    · positivity

/-- The determinant of `witnessPosDefMat2` is $3$. -/
theorem det_witnessPosDefMat2 : witnessPosDefMat2.det = 3 := by
  rw [Matrix.det_fin_two]
  norm_num [witnessPosDefMat2_apply]

/-- Exact Gaussian integral for the non-diagonal $2 \times 2$ witness matrix:
$$\int_{\mathbb{R}^2} \exp\bigl(-\tfrac{1}{2} x^\top A x\bigr)\,\mathrm{d}x
  = \frac{2\pi}{\sqrt{3}}.$$ -/
theorem integral_exp_neg_half_witnessPosDefMat2 :
    ∫ x : Fin 2 → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (witnessPosDefMat2.mulVec x)) =
      2 * Real.pi / Real.sqrt 3 := by
  rw [integral_exp_neg_half_quadForm_of_posDef posDef_witnessPosDefMat2, det_witnessPosDefMat2]
  norm_num

/-- Lattice-sum convergence witness for the non-diagonal $2 \times 2$ positive-definite matrix
`witnessPosDefMat2` centered at $c = (1/2, 1/3)$ with radius $R_n = 1$:
$$n^{-1} \sum_{k \in \mathrm{intLatticeBox}(n, c, 1)}
  \exp\!\left(-\frac{n}{2} (k / n - c)^\top A (k / n - c)\right)
  \xrightarrow[n \to \infty]{} \frac{2\pi}{\sqrt{3}}.$$ -/
theorem tendsto_intLatticeBox_witnessPosDefMat2 :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ (-(2 : ℝ) / 2) *
          ∑ k ∈ intLatticeBox n (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 1 / 3) 1,
            Real.exp (-(n : ℝ) / 2 *
              dotProduct
                (fun i ↦ (k i : ℝ) / (n : ℝ) - (if i = 0 then (1 / 2 : ℝ) else 1 / 3))
                (witnessPosDefMat2.mulVec
                  (fun i ↦ (k i : ℝ) / (n : ℝ) - (if i = 0 then (1 / 2 : ℝ) else 1 / 3)))))
      atTop (𝓝 (2 * Real.pi / Real.sqrt 3)) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun n : ℕ ↦ Real.sqrt n * (1 : ℝ)) atTop atTop := by
    simpa only [mul_one] using hsqrt
  have hlim := tendsto_intLatticeBox_exp_neg_half_quadForm posDef_witnessPosDefMat2
    (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 1 / 3) hR
  rw [det_witnessPosDefMat2] at hlim
  have hpow : (2 * Real.pi) ^ ((2 : ℝ) / 2) = 2 * Real.pi := by norm_num
  simpa only [Nat.cast_ofNat, hpow] using hlim

end NonVacuityWitness

end Asymptotics
