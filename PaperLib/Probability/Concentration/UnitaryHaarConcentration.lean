/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Order.Compact
import PaperLib.Probability.Concentration.SpecialUnitaryConcentration
import PaperLib.Probability.Concentration.SpecialUnitaryLie
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Concentration of Measure and Haar Expectation on the Unitary Group

This module provides the Frobenius (Hilbert–Schmidt) norm on complex matrices, the exact
Haar-measure conjugation expectation $\mathbb{E}[(U A U^*)_{ab}] = \frac{\mathrm{Tr}(A)}{|\iota|}
\delta_{ab}$, and unconditional proofs under standard Lean axioms of sub-Gaussian MGF and
concentration-of-measure inequalities for Frobenius-Lipschitz functions on the unitary group
$\mathsf{U}(\iota)$ (including Meckes 2019, Theorem 5.17), together with base cases and
hypothesis-sharpness witnesses.

The concentration bound on $\mathsf{U}(m)$ ($m \ge 1$) is proved unconditionally by combining the
Bakry–Émery sub-Gaussian MGF bound on $\mathsf{SU}(m)$
(`PaperLib.Probability.specialUnitaryHaar_mgf_le`) with the phase decomposition
$(\theta, V) \mapsto e^{i\theta} V$ from $[0, 2\pi] \times \mathsf{SU}(m)$ onto $\mathsf{U}(m)$
and Hoeffding's lemma for the $2\pi/m$-periodic slice mean.

## Main definitions

* `PaperLib.Probability.frobeniusNorm`: the Frobenius (Hilbert–Schmidt) norm
  $\|A\|_{\mathrm{F}} = \sqrt{\sum_{i,j} \|A_{ij}\|^2} = \sqrt{\mathrm{Tr}(A^* A)}$.

## Main results

* `PaperLib.Probability.haar_expectation_conj_apply`: for any finite nonempty index type `ι`,
  probability Haar measure `η` on `Matrix.unitaryGroup ι ℂ`, matrix `A`, and indices `a b : ι`,
  `∫ U, ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) a b ∂η =
  (A.trace / Fintype.card ι) * (1 : Matrix ι ι ℂ) a b`.
* `PaperLib.Probability.unitaryHaar_mgf_le`: unconditional sub-Gaussian MGF bound
  $\int \exp(\lambda (f(U) - \int f \, \mathrm{d}\eta)) \, \mathrm{d}\eta(U)
  \le \exp\bigl((1 + \pi^2 / 8) \lambda^2 \kappa^2 / |\iota|\bigr)$ for Frobenius-$\kappa$-Lipschitz
  functions on $\mathsf{U}(\iota)$ ($|\iota| \ge 1$).
* `PaperLib.Probability.unitaryHaar_concentration_sharp`: unconditional concentration bound
  $\eta \{U \mid f(U) - \int f \, \mathrm{d}\eta \ge t\}
  \le \exp(-|\iota| t^2 / ((4 + \pi^2 / 2) \kappa^2))$.
* `PaperLib.Probability.unitaryHaar_concentration`: unconditional proof under standard Lean axioms
  of Meckes (2019), Theorem 5.17, p. 159:
  $\eta \{U \mid f(U) - \int f \, \mathrm{d}\eta \ge t\}
  \le \exp(-((|\iota| - 2) t^2) / (24 \kappa^2))$.
* `PaperLib.Probability.unitaryHaar_concentration_of_card_le_two`: base case for
  `Fintype.card ι ≤ 2`.
* `PaperLib.Probability.unitaryHaar_concentration_const`: base case for constant functions.

## References

* D. Bakry and M. Émery (1985), *Diffusions hypercontractives*, Séminaire de probabilités XIX,
  Lecture Notes in Mathematics 1123, Springer, pp. 177–206, doi:10.1007/BFb0075847.
* Elizabeth S. Meckes (2019), *The Random Matrix Theory of the Classical Compact Groups*,
  Cambridge Tracts in Mathematics 218, Cambridge University Press, Theorem 5.17, p. 159,
  doi:10.1017/9781108303453.
* Shima Bab Hadiashar, Ashwin Nayak, *On the Entanglement Cost of One-Shot Compression*,
  arXiv:1905.02110 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Probability

open Matrix MeasureTheory
open scoped ComplexOrder ENNReal

/-! ### Frobenius (Hilbert–Schmidt) Norm -/

/-- The Frobenius (Hilbert–Schmidt) norm of a complex matrix, defined as
`√(∑ i, ∑ j, ‖A i j‖ ^ 2)`. -/
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2)

theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

theorem frobeniusNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNorm (0 : Matrix m n ℂ) = 0 := by
  simp [frobeniusNorm]

theorem frobeniusNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm Aᴴ = frobeniusNorm A := by
  unfold frobeniusNorm
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.conjTranspose_apply]

theorem frobeniusNorm_eq_sqrt_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNorm A = Real.sqrt (Aᴴ * A).trace.re := by
  unfold frobeniusNorm
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : (star (A j i) * A j i).re = ‖A j i‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  exact h.symm

theorem abs_entry_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (i : m) (j : n) :
    ‖A i j‖ ≤ frobeniusNorm A := by
  unfold frobeniusNorm
  have h1 : ‖A i j‖ ^ 2 ≤ ∑ a : m, ∑ b : n, ‖A a b‖ ^ 2 :=
    le_trans (Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖A i b‖) (Finset.mem_univ j))
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖A a b‖)
        (Finset.mem_univ i))
  exact Real.le_sqrt_of_sq_le h1

theorem frobeniusNorm_le_mul_entry_max {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i j, ‖A i j‖ ≤ C) :
    frobeniusNorm A ≤ Real.sqrt (Fintype.card m * Fintype.card n : ℝ) * C := by
  unfold frobeniusNorm
  have hsum : ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 ≤ (Fintype.card m * Fintype.card n : ℝ) * C ^ 2 := by
    calc ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2
        ≤ ∑ _i : m, ∑ _j : n, C ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
      _ = (Fintype.card m * Fintype.card n : ℝ) * C ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2)
      ≤ Real.sqrt ((Fintype.card m * Fintype.card n : ℝ) * C ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card m * Fintype.card n : ℝ) * C := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC]

theorem continuous_frobeniusNorm_sub {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (fun p : Matrix m n ℂ × Matrix m n ℂ ↦ frobeniusNorm (p.1 - p.2)) := by
  unfold frobeniusNorm
  fun_prop

theorem frobeniusNorm_mul_unitary_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    frobeniusNorm (A * U) = frobeniusNorm A := by
  rw [frobeniusNorm_eq_sqrt_trace_conjTranspose_mul,
    frobeniusNorm_eq_sqrt_trace_conjTranspose_mul]
  congr 2
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A,
    Matrix.trace_mul_comm Uᴴ, Matrix.mul_assoc, hUU, Matrix.mul_one]

theorem frobeniusNorm_unitary_mul_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℂ) {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) :
    frobeniusNorm (U * A) = frobeniusNorm A := by
  rw [frobeniusNorm_eq_sqrt_trace_conjTranspose_mul,
    frobeniusNorm_eq_sqrt_trace_conjTranspose_mul]
  congr 2
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]

/-! ### Haar Expectation of Unitary Conjugation -/

section HaarExpectation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma continuous_unitary_conj_entry (A : Matrix ι ι ℂ) (a b : ι) :
    Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦
      ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) a b) := by
  have hcont : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦
      (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) := by
    have h1 : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦ (U : Matrix ι ι ℂ)) :=
      continuous_subtypeVal
    have h2 : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦ (U : Matrix ι ι ℂ)ᴴ) :=
      continuous_star.comp h1
    exact (h1.mul continuous_const).mul h2
  exact ((continuous_apply b).comp ((continuous_apply a).comp hcont))

private lemma integrable_finset_sum_complex {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℂ) (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun x ↦ ∑ b ∈ s, f b x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_complex {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℂ) (hf : ∀ b ∈ s, Integrable (f b) μ) :
    ∫ x, (∑ b ∈ s, f b x) ∂μ = ∑ b ∈ s, ∫ x, f b x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ b ∈ s, Integrable (f b) μ := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hsum_int : Integrable (fun x ↦ ∑ b ∈ s, f b x) μ :=
      integrable_finset_sum_complex s f hs_int
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add ha_int hsum_int, ih hs_int]

private lemma unitary_conj_comm_haar_matrix
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)] [BorelSpace (Matrix.unitaryGroup ι ℂ)]
    (η : Measure (Matrix.unitaryGroup ι ℂ)) [Measure.IsHaarMeasure η]
    (A : Matrix ι ι ℂ) (V : Matrix.unitaryGroup ι ℂ) :
    let X : Matrix ι ι ℂ := Matrix.of fun a b ↦
      ∫ U : Matrix.unitaryGroup ι ℂ, ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) a b ∂η
    (V : Matrix ι ι ℂ) * X * (V : Matrix ι ι ℂ)ᴴ = X := by
  intro X
  have hint : ∀ a b : ι, Integrable (fun U : Matrix.unitaryGroup ι ℂ ↦
      ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) a b) η := fun a b ↦
    (continuous_unitary_conj_entry A a b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext a b
  have hsum1 : ∀ x : ι,
      (∑ k : ι, (V : Matrix ι ι ℂ) a k *
        ∫ U : Matrix.unitaryGroup ι ℂ, ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) k x ∂η) *
        star ((V : Matrix ι ι ℂ) b x) =
      ∫ U : Matrix.unitaryGroup ι ℂ,
        (∑ k : ι, (V : Matrix ι ι ℂ) a k * ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) k x) *
          star ((V : Matrix ι ι ℂ) b x) ∂η := by
    intro x
    have hmul_in : ∀ k : ι,
        (V : Matrix ι ι ℂ) a k *
          (∫ U : Matrix.unitaryGroup ι ℂ, ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) k x ∂η) =
        ∫ U : Matrix.unitaryGroup ι ℂ,
          (V : Matrix ι ι ℂ) a k * ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) k x ∂η :=
      fun k ↦ (MeasureTheory.integral_const_mul _ _).symm
    simp_rw [hmul_in]
    rw [← integral_finset_sum_complex _ _ (fun k _ ↦ (hint k x).const_mul _),
      ← MeasureTheory.integral_mul_const]
  have hLhs : ((V : Matrix ι ι ℂ) * X * (V : Matrix ι ι ℂ)ᴴ) a b =
      ∑ x : ι, (∑ k : ι, (V : Matrix ι ι ℂ) a k *
        ∫ U : Matrix.unitaryGroup ι ℂ, ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) k x ∂η) *
        star ((V : Matrix ι ι ℂ) b x) := rfl
  rw [hLhs, Finset.sum_congr rfl fun x _ ↦ hsum1 x]
  rw [← integral_finset_sum_complex _ _ (fun x _ ↦
    ((integrable_finset_sum_complex _ _ fun k _ ↦ (hint k x).const_mul _).mul_const _))]
  have hpt : ∀ U : Matrix.unitaryGroup ι ℂ,
      (∑ x : ι, (∑ k : ι, (V : Matrix ι ι ℂ) a k *
        ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) k x) * star ((V : Matrix ι ι ℂ) b x)) =
      (((V * U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * A *
        ((V * U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)ᴴ) a b := by
    intro U
    have hmul : (V : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) *
        (V : Matrix ι ι ℂ)ᴴ =
        ((V * U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * A *
          ((V * U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)ᴴ := by
      simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← hmul]
    rfl
  have hEq : (∫ U, (∑ x : ι, (∑ k : ι, (V : Matrix ι ι ℂ) a k *
      ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) k x) * star ((V : Matrix ι ι ℂ) b x)) ∂η) =
      ∫ U : Matrix.unitaryGroup ι ℂ, (((V * U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * A *
        ((V * U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)ᴴ) a b ∂η := by
    congr 1
    funext U
    exact hpt U
  rw [hEq]
  exact MeasureTheory.integral_mul_left_eq_self
    (fun U : Matrix.unitaryGroup ι ℂ ↦ (((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) a b)) V

private lemma eq_scalar_of_comm_unitary (X : Matrix ι ι ℂ)
    (hcomm : ∀ V : Matrix.unitaryGroup ι ℂ,
      (V : Matrix ι ι ℂ) * X * (V : Matrix ι ι ℂ)ᴴ = X) :
    ∀ i j : ι, i ≠ j → X i j = 0 := by
  intro i j hij
  let d : ι → ℂ := fun k ↦ if k = i then (-1 : ℂ) else (1 : ℂ)
  have hd : Matrix.diagonal d ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.star_apply,
        d]
      split_ifs <;> norm_num
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hak : a = k
      · subst hak; simp [hab]
      · simp [hak]
  have h := congrFun (congrFun (hcomm ⟨Matrix.diagonal d, hd⟩) i) j
  have hmul : (Matrix.diagonal d * X * (Matrix.diagonal d)ᴴ) i j = d i * X i j * star (d j) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  rw [hmul] at h
  have hdi : d i = -1 := by simp [d]
  have hdj : d j = 1 := by simp [d, Ne.symm hij]
  rw [hdi, hdj, star_one, mul_one, neg_one_mul] at h
  have hmul2 : (2 : ℂ) * X i j = 0 := by
    calc (2 : ℂ) * X i j = X i j + X i j := two_mul _
      _ = X i j + (-X i j) := by nth_rw 2 [← h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp hmul2).resolve_left (by norm_num)

private lemma eq_diag_of_comm_unitary (X : Matrix ι ι ℂ)
    (hcomm : ∀ V : Matrix.unitaryGroup ι ℂ,
      (V : Matrix ι ι ℂ) * X * (V : Matrix ι ι ℂ)ᴴ = X) :
    ∀ i j : ι, X i i = X j j := by
  intro i j
  let σ : Equiv.Perm ι := Equiv.swap i j
  let P : Matrix ι ι ℂ := Matrix.of fun a b ↦ if a = σ b then (1 : ℂ) else 0
  have hP : P ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, P, Matrix.of_apply]
    have hsum : ∑ k : ι, (if a = σ k then (1 : ℂ) else 0) * star (if b = σ k then (1 : ℂ) else 0) =
        if a = b then 1 else 0 := by
      have h1 : ∀ k : ι, (if a = σ k then (1 : ℂ) else 0) * star (if b = σ k then (1 : ℂ) else 0) =
          if k = σ.symm a then (if a = b then 1 else 0) else 0 := by
        intro k
        by_cases hka : k = σ.symm a
        · subst hka
          simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab, Ne.symm hab]
        · have ha : a ≠ σ k := fun h ↦ hka (by rw [h, Equiv.symm_apply_apply])
          simp [ha, hka]
      simp_rw [h1]
      simp
    exact hsum
  have h := congrFun (congrFun (hcomm ⟨P, hP⟩) j) j
  have hmul : (P * X * Pᴴ) j j = X i i := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply]
    have hinner : ∀ k : ι,
        (∑ l : ι, (if j = σ l then (1 : ℂ) else 0) * X l k) *
          star (if j = σ k then (1 : ℂ) else 0) =
        if k = i then X i i else 0 := by
      intro k
      have h1 : ∑ l : ι, (if j = σ l then (1 : ℂ) else 0) * X l k = X i k := by
        have hl : ∀ l : ι, (if j = σ l then (1 : ℂ) else 0) * X l k =
            if l = i then X l k else 0 := by
          intro l
          have hiff : (j = σ l) ↔ (l = i) := by
            constructor
            · intro hjl
              have := congrArg σ hjl
              simp [σ] at this
              exact this.symm
            · intro hli; rw [hli]; simp [σ]
          by_cases hli : l = i
          · simp [hiff.mpr hli, hli]
          · simp [mt hiff.mp hli, hli]
        simp_rw [hl]
        simp
      rw [h1]
      have hiff : (j = σ k) ↔ (k = i) := by
        constructor
        · intro hjk
          have := congrArg σ hjk
          simp [σ] at this
          exact this.symm
        · intro hki; rw [hki]; simp [σ]
      by_cases hki : k = i
      · simp [hiff.mpr hki, hki]
      · simp [mt hiff.mp hki, hki]
    simp_rw [hinner]
    simp
  rw [hmul] at h
  exact h

/-- **Haar Conjugation Expectation**: For any finite nonempty index type `ι`, probability Haar
measure `η` on `Matrix.unitaryGroup ι ℂ`, complex matrix `A`, and indices `a b : ι`, the
Haar-averaged `(a, b)` entry of `U A Uᴴ` equals `(A.trace / |ι|) * (1 : Matrix ι ι ℂ) a b`. -/
theorem haar_expectation_conj_apply [Nonempty ι]
    (A : Matrix ι ι ℂ) (a b : ι)
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)] [BorelSpace (Matrix.unitaryGroup ι ℂ)]
    (η : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure η] [Measure.IsHaarMeasure η] :
    ∫ U : Matrix.unitaryGroup ι ℂ, ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) a b ∂η =
      (A.trace / (Fintype.card ι : ℂ)) * (1 : Matrix ι ι ℂ) a b := by
  let X : Matrix ι ι ℂ := Matrix.of fun i j ↦
    ∫ U : Matrix.unitaryGroup ι ℂ, ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) i j ∂η
  have hcomm : ∀ V : Matrix.unitaryGroup ι ℂ,
      (V : Matrix ι ι ℂ) * X * (V : Matrix ι ι ℂ)ᴴ = X :=
    unitary_conj_comm_haar_matrix η A
  have hoff := eq_scalar_of_comm_unitary X hcomm
  have hdiag := eq_diag_of_comm_unitary X hcomm
  have hint : ∀ i j : ι, Integrable (fun U : Matrix.unitaryGroup ι ℂ ↦
      ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) i j) η := fun i j ↦
    (continuous_unitary_conj_entry A i j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htr : X.trace = A.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, X, Matrix.of_apply]
    rw [← integral_finset_sum_complex _ _ (fun i _ ↦ hint i i)]
    have hpt : ∀ U : Matrix.unitaryGroup ι ℂ,
        ∑ i : ι, ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) i i = A.trace := by
      intro U
      have hUU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.property
      change ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ).trace = A.trace
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    simp_rw [hpt]
    simp [Matrix.trace]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have htrX : X.trace = (Fintype.card ι : ℂ) * X i₀ i₀ := by
    simp only [Matrix.trace, Matrix.diag_apply]
    calc ∑ i : ι, X i i = ∑ _i : ι, X i₀ i₀ :=
          Finset.sum_congr rfl fun i _ ↦ hdiag i i₀
      _ = (Fintype.card ι : ℂ) * X i₀ i₀ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_ne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hXii : X i₀ i₀ = A.trace / (Fintype.card ι : ℂ) := by
    rw [eq_div_iff hcard_ne, mul_comm, ← htrX, htr]
  change X a b = _
  by_cases hab : a = b
  · subst hab
    rw [hdiag a i₀, hXii, Matrix.one_apply_eq, mul_one]
  · rw [hoff a b hab, Matrix.one_apply_ne hab, mul_zero]

end HaarExpectation

/-! ### Unconditional Base Cases and Sharpness Witnesses Under Standard Lean Axioms -/

section BaseCasesAndSharpness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Base Case (`|ι| ≤ 2`)**: when `Fintype.card ι ≤ 2`, the exponential concentration bound
is at least `1`, so the inequality holds unconditionally for every probability measure. -/
theorem unitaryHaar_concentration_of_card_le_two
    (hcard : Fintype.card ι ≤ 2)
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)]
    (η : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure η]
    {f : Matrix.unitaryGroup ι ℂ → ℝ} {κ t : ℝ} (hκ : 0 < κ) :
    η {U : Matrix.unitaryGroup ι ℂ | f U - ∫ V, f V ∂η ≥ t} ≤
      ENNReal.ofReal (Real.exp (-(((Fintype.card ι : ℝ) - 2) * t ^ 2) / (24 * κ ^ 2))) := by
  have hexp_nonneg : 0 ≤ -(((Fintype.card ι : ℝ) - 2) * t ^ 2) / (24 * κ ^ 2) := by
    have hm : (Fintype.card ι : ℝ) - 2 ≤ 0 := by
      have : (Fintype.card ι : ℝ) ≤ 2 := by exact_mod_cast hcard
      linarith
    have hnum : 0 ≤ -(((Fintype.card ι : ℝ) - 2) * t ^ 2) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg t))
    exact div_nonneg hnum (by positivity)
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal
      (Real.exp (-(((Fintype.card ι : ℝ) - 2) * t ^ 2) / (24 * κ ^ 2))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hexp_nonneg)
  exact (prob_le_one).trans h1

/-- **Base Case (Constant Function)**: for any constant function on `Matrix.unitaryGroup ι ℂ`,
the deviation event `{U | f U - ∫ f ∂η ≥ t}` is empty for every `t > 0`. -/
theorem unitaryHaar_concentration_const
    (c : ℝ) {κ t : ℝ} (ht : 0 < t)
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)]
    (η : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure η] :
    η {_U : Matrix.unitaryGroup ι ℂ | c - ∫ _V, c ∂η ≥ t} ≤
      ENNReal.ofReal (Real.exp (-(((Fintype.card ι : ℝ) - 2) * t ^ 2) / (24 * κ ^ 2))) := by
  have hempty : {_U : Matrix.unitaryGroup ι ℂ | c - ∫ _V, c ∂η ≥ t} = ∅ := by
    ext _
    simp only [MeasureTheory.integral_const, probReal_univ, one_smul, sub_self,
      Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact ht
  rw [hempty, measure_empty]
  exact zero_le

/-- **Sharpness Witness (Haar Invariance Hypothesis)**: the concentration inequality fails on
`Matrix.unitaryGroup κ ℂ` (for any `|κ| ≥ 26`) for the non-Haar probability measure
`μ = (1/2)δ₁ + (1/2)δ₋₁` even for a `1`-Lipschitz function, showing Haar invariance cannot be
dropped. -/
private theorem sharpness_non_haar_fails
    {κ : Type*} [Fintype κ] [DecidableEq κ] (i₀ : κ) (hcard : 26 ≤ Fintype.card κ)
    [MeasurableSpace (Matrix.unitaryGroup κ ℂ)]
    [BorelSpace (Matrix.unitaryGroup κ ℂ)] :
    ∃ (μ : Measure (Matrix.unitaryGroup κ ℂ)) (_ : IsProbabilityMeasure μ)
      (f : Matrix.unitaryGroup κ ℂ → ℝ),
      (∀ U V : Matrix.unitaryGroup κ ℂ,
        |f U - f V| ≤ 1 * frobeniusNorm ((U : Matrix κ κ ℂ) - (V : Matrix κ κ ℂ))) ∧
      ¬ (μ {U : Matrix.unitaryGroup κ ℂ | f U - ∫ V, f V ∂μ ≥ 1} ≤
        ENNReal.ofReal (Real.exp (-(((Fintype.card κ : ℝ) - 2) * (1 : ℝ) ^ 2) /
          (24 * (1 : ℝ) ^ 2)))) := by
  let uPos : Matrix.unitaryGroup κ ℂ := 1
  let uNeg : Matrix.unitaryGroup κ ℂ := ⟨-(1 : Matrix κ κ ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]; simp⟩
  let μ : Measure (Matrix.unitaryGroup κ ℂ) :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac uPos) + ((1 / 2 : ℝ≥0∞) • Measure.dirac uNeg)
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    have h2 : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
      rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    exact h2
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let f : Matrix.unitaryGroup κ ℂ → ℝ := fun U ↦ ((U : Matrix κ κ ℂ) i₀ i₀).re
  refine ⟨μ, hprob, f, ?_, ?_⟩
  · intro U V
    rw [one_mul]
    have h1 : |f U - f V| = |(((U : Matrix κ κ ℂ) - (V : Matrix κ κ ℂ)) i₀ i₀).re| := by
      simp [f]
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans (abs_entry_le_frobeniusNorm _ i₀ i₀)
  · have hcont_f : Continuous f :=
      Complex.continuous_re.comp ((continuous_apply i₀).comp
        ((continuous_apply i₀).comp continuous_subtypeVal))
    have hI : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac uPos) := by
      have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac uPos) :=
        ⟨by simp [smul_eq_mul]⟩
      exact hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac uNeg) := by
      have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac uNeg) :=
        ⟨by simp [smul_eq_mul]⟩
      exact hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint : ∫ V, f V ∂μ = 0 := by
      rw [MeasureTheory.integral_add_measure hI hI2,
        MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
        MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
      have hf1 : f uPos = 1 := by simp [f, uPos]
      have hf2 : f uNeg = -1 := by simp [f, uNeg]
      rw [hf1, hf2]
      simp
    have hmem : uPos ∈ {U : Matrix.unitaryGroup κ ℂ | f U - ∫ V, f V ∂μ ≥ 1} := by
      simp [hint, f, uPos]
    have hmeas_ge : (1 / 2 : ℝ≥0∞) ≤
        μ {U : Matrix.unitaryGroup κ ℂ | f U - ∫ V, f V ∂μ ≥ 1} := by
      calc (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0∞) • Measure.dirac uPos) {uPos} := by
            simp [smul_eq_mul]
        _ ≤ μ {uPos} := le_add_right le_rfl
        _ ≤ μ {U : Matrix.unitaryGroup κ ℂ | f U - ∫ V, f V ∂μ ≥ 1} :=
            measure_mono (Set.singleton_subset_iff.mpr hmem)
    intro hle
    have hcard_le : (26 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hcard
    have hexp_le : Real.exp (-(((Fintype.card κ : ℝ) - 2) * (1 : ℝ) ^ 2) / (24 * (1 : ℝ) ^ 2)) ≤
        Real.exp (-1) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hcomb : (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-1)) :=
      hmeas_ge.trans (hle.trans (ENNReal.ofReal_le_ofReal hexp_le))
    have hhalf_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [hhalf_eq, ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)] at hcomb
    have hexp_lt : Real.exp (-1) < 1 / 2 := by
      have he : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
        linarith
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith

end BaseCasesAndSharpness

/-! ### Unconditional Sub-Gaussian MGF and Concentration Bounds on `U(ι)` -/

section UnitaryConcentration

private lemma norm_exp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set x := a - b
  have hsq : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (x / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_ofReal_mul_I]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, Complex.one_im]
    have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (x / 2)
      have h2 : 2 * (x / 2) = x := by ring
      rw [h2] at h1
      have h3 := Real.sin_sq_add_cos_sq (x / 2)
      linarith
    have hpyth := Real.sin_sq_add_cos_sq x
    rw [mul_pow, sq_abs]
    nlinarith
  have hnorm_eq : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (x / 2)| := by
    nlinarith [norm_nonneg (Complex.exp ((x : ℂ) * Complex.I) - 1), abs_nonneg (Real.sin (x / 2))]
  rw [hnorm_eq]
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

private lemma frobeniusNorm_eq_suFrobEquiv_norm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    frobeniusNorm A = ‖suFrobEquiv m A‖ := by
  rw [frobeniusNorm, ← suFrobEquiv_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma frobeniusNorm_unitary {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ) :
    frobeniusNorm (U : Matrix (Fin m) (Fin m) ℂ) = Real.sqrt (m : ℝ) := by
  rw [frobeniusNorm_eq_sqrt_trace_conjTranspose_mul]
  have hUU : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.property
  rw [hUU, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]

private lemma continuous_sum_local {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_of_frobenius_lip {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Matrix.unitaryGroup ι ℂ → ℝ} {κ : ℝ}
    (hlip : ∀ U V : Matrix.unitaryGroup ι ℂ,
      |f U - f V| ≤ κ * frobeniusNorm ((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ))) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro U
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont_entry : ∀ i j : ι, Continuous (fun V : Matrix.unitaryGroup ι ℂ ↦
      ‖((V : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ)) i j‖ ^ 2) := fun i j ↦ by
    have h1 : Continuous (fun V : Matrix.unitaryGroup ι ℂ ↦ (V : Matrix ι ι ℂ) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)
    exact (h1.sub continuous_const).norm.pow 2
  have hcont_sum : Continuous (fun V : Matrix.unitaryGroup ι ℂ ↦
      ∑ i : ι, ∑ j : ι, ‖((V : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ)) i j‖ ^ 2) :=
    continuous_sum_local Finset.univ _ fun i _ ↦
      continuous_sum_local Finset.univ _ fun j _ ↦ hcont_entry i j
  have hcont_d : Continuous (fun V : Matrix.unitaryGroup ι ℂ ↦
      κ * frobeniusNorm ((V : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ))) :=
    continuous_const.mul (Real.continuous_sqrt.comp hcont_sum)
  have h0 : κ * frobeniusNorm ((U : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ)) = 0 := by
    rw [sub_self, frobeniusNorm_zero, mul_zero]
  have hmem : {V : Matrix.unitaryGroup ι ℂ |
      κ * frobeniusNorm ((V : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ)) < ε} ∈ nhds U :=
    (isOpen_lt hcont_d continuous_const).mem_nhds (by change _ < _; rw [h0]; exact hε)
  refine Filter.Eventually.mono hmem fun V hV ↦ ?_
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hlip V U) hV

private lemma unitaryHaar_mgf_le_fin {m : ℕ} (hm : 0 < m)
    [MeasurableSpace (Matrix.unitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin m) ℂ)]
    (η : Measure (Matrix.unitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure η] [Measure.IsHaarMeasure η]
    (f : Matrix.unitaryGroup (Fin m) ℂ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hlip : ∀ U V : Matrix.unitaryGroup (Fin m) ℂ,
      |f U - f V| ≤ κ * frobeniusNorm ((U : Matrix (Fin m) (Fin m) ℂ) -
        (V : Matrix (Fin m) (Fin m) ℂ)))
    (t : ℝ) :
    ∫ U : Matrix.unitaryGroup (Fin m) ℂ, Real.exp (t * (f U - ∫ V, f V ∂η)) ∂η ≤
      Real.exp ((1 + Real.pi ^ 2 / 8) * t ^ 2 * κ ^ 2 / (m : ℝ)) := by
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let ν : Measure ℝ := (ENNReal.ofReal (2 * Real.pi))⁻¹ •
    (volume.restrict (Set.Ioc 0 (2 * Real.pi)))
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 h2pi_pos).ne' ENNReal.ofReal_ne_top
  let _ : MeasurableSpace (Matrix.specialUnitaryGroup (Fin m) ℂ) := borel _
  have _ : BorelSpace (Matrix.specialUnitaryGroup (Fin m) ℂ) := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts (Matrix.specialUnitaryGroup (Fin m) ℂ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ_SU : Measure (Matrix.specialUnitaryGroup (Fin m) ℂ) := Measure.haarMeasure K₀
  have hμ_prob : IsProbabilityMeasure μ_SU := ⟨Measure.haarMeasure_self⟩
  have hphase_mem : ∀ (θ : ℝ) (V : Matrix.specialUnitaryGroup (Fin m) ℂ),
      Complex.exp ((θ : ℂ) * Complex.I) • (V : Matrix (Fin m) (Fin m) ℂ) ∈
        Matrix.unitaryGroup (Fin m) ℂ := by
    intro θ V
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hVV : (V : Matrix (Fin m) (Fin m) ℂ) * (V : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp V.property.1
    have hnorm : Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((θ : ℂ) * Complex.I)) =
        1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I]
      simp
    rw [hVV, hnorm, one_smul]
  let Φ : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ → Matrix.unitaryGroup (Fin m) ℂ :=
    fun p ↦ ⟨Complex.exp ((p.1 : ℂ) * Complex.I) • (p.2 : Matrix (Fin m) (Fin m) ℂ),
      hphase_mem p.1 p.2⟩
  have hΦ_cont : Continuous Φ := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).smul
      (continuous_subtypeVal.comp continuous_snd)
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  have hmap_eq : Measure.map Φ (ν.prod μ_SU) = η := by
    have hleft : (Measure.map Φ (ν.prod μ_SU)).IsMulLeftInvariant := by
      rw [← MeasureTheory.forall_measure_preimage_mul_iff]
      intro U A hA
      obtain ⟨c, hcU⟩ := Matrix.exists_circle_smul_mem_specialUnitaryGroup U
      let W : Matrix.specialUnitaryGroup (Fin m) ℂ :=
        ⟨(c : ℂ) • (U : Matrix (Fin m) (Fin m) ℂ), hcU⟩
      let α : ℝ := Complex.arg ((c⁻¹ : Circle) : ℂ)
      have hα_exp : Complex.exp ((α : ℂ) * Complex.I) = ((c⁻¹ : Circle) : ℂ) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I ((c⁻¹ : Circle) : ℂ)
        have hnorm : ‖((c⁻¹ : Circle) : ℂ)‖ = 1 := Circle.norm_coe c⁻¹
        simpa [α, hnorm] using h1
      have hU_eq : ∀ p : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ,
          U * Φ p = Φ (α + p.1, W * p.2) := by
        intro ⟨θ, V⟩
        apply Subtype.ext
        change (U : Matrix (Fin m) (Fin m) ℂ) *
            (Complex.exp ((θ : ℂ) * Complex.I) • (V : Matrix (Fin m) (Fin m) ℂ)) =
          Complex.exp (((α + θ : ℝ) : ℂ) * Complex.I) •
            (((c : ℂ) • (U : Matrix (Fin m) (Fin m) ℂ)) * (V : Matrix (Fin m) (Fin m) ℂ))
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_add, add_mul,
          Complex.exp_add, hα_exp]
        have hcc : ((c⁻¹ : Circle) : ℂ) * (c : ℂ) = 1 := by
          have := congrArg Subtype.val (inv_mul_cancel c)
          simp
        have hmul_c : ((c⁻¹ : Circle) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (c : ℂ) =
            Complex.exp ((θ : ℂ) * Complex.I) := by
          calc ((c⁻¹ : Circle) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (c : ℂ)
              = (((c⁻¹ : Circle) : ℂ) * (c : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
            _ = Complex.exp ((θ : ℂ) * Complex.I) := by rw [hcc, one_mul]
        rw [hmul_c]
      rw [Measure.map_apply hΦ_meas (measurable_const_mul U hA), Measure.map_apply hΦ_meas hA]
      rw [← MeasureTheory.lintegral_indicator_one (hΦ_meas (measurable_const_mul U hA)),
        ← MeasureTheory.lintegral_indicator_one (hΦ_meas hA)]
      rw [MeasureTheory.lintegral_prod _
          (measurable_one.indicator (hΦ_meas (measurable_const_mul U hA))).aemeasurable,
        MeasureTheory.lintegral_prod _ (measurable_one.indicator (hΦ_meas hA)).aemeasurable]
      let F : ℝ → ℝ≥0∞ := fun θ ↦ ∫⁻ V, (A.indicator (1 : Matrix.unitaryGroup (Fin m) ℂ → ℝ≥0∞))
        (Φ (θ, V)) ∂μ_SU
      have hinner_shift : ∀ θ : ℝ,
          ∫⁻ V, ((Φ ⁻¹' ((fun h ↦ U * h) ⁻¹' A)).indicator 1) (θ, V) ∂μ_SU = F (α + θ) := by
        intro θ
        have hpt : ∀ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
            ((Φ ⁻¹' ((fun h ↦ U * h) ⁻¹' A)).indicator 1) (θ, V) =
              (A.indicator (1 : Matrix.unitaryGroup (Fin m) ℂ → ℝ≥0∞)) (Φ (α + θ, W * V)) := by
          intro V
          by_cases hmem : U * Φ (θ, V) ∈ A
          · have hmem' : Φ (α + θ, W * V) ∈ A := by rwa [← hU_eq (θ, V)]
            simp [Set.indicator_of_mem, hmem, hmem']
          · have hmem' : Φ (α + θ, W * V) ∉ A := by rwa [← hU_eq (θ, V)]
            simp [Set.indicator_of_notMem, hmem, hmem']
        simp_rw [hpt]
        exact MeasureTheory.lintegral_mul_left_eq_self
          (fun V ↦ A.indicator (1 : Matrix.unitaryGroup (Fin m) ℂ → ℝ≥0∞) (Φ (α + θ, V))) W
      have hinner_id : ∀ θ : ℝ,
          ∫⁻ V, ((Φ ⁻¹' A).indicator 1) (θ, V) ∂μ_SU = F θ := by
        intro θ
        refine MeasureTheory.lintegral_congr fun V ↦ ?_
        by_cases hmem : Φ (θ, V) ∈ A <;> simp [Set.indicator, hmem]
      simp_rw [hinner_shift, hinner_id]
      have hF_meas : Measurable F := by
        have hm1 : Measurable (fun p : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
            A.indicator (1 : Matrix.unitaryGroup (Fin m) ℂ → ℝ≥0∞) (Φ p)) :=
          (measurable_one.indicator hA).comp hΦ_meas
        exact hm1.lintegral_prod_right'
      have hF_le : ∀ θ : ℝ, F θ ≤ 1 := fun θ ↦ by
        calc F θ ≤ ∫⁻ _V : Matrix.specialUnitaryGroup (Fin m) ℂ, 1 ∂μ_SU :=
              MeasureTheory.lintegral_mono fun V ↦ by
                by_cases hmem : Φ (θ, V) ∈ A <;> simp [Set.indicator, hmem]
          _ = 1 := by simp
      have hF_per : Function.Periodic (fun θ ↦ (F θ).toReal) (2 * Real.pi) := by
        intro θ
        apply congrArg ENNReal.toReal
        refine MeasureTheory.lintegral_congr fun V ↦ ?_
        have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) := by
          push_cast
          rw [add_mul]
          exact Complex.exp_periodic ((θ : ℂ) * Complex.I)
        have hΦeq : Φ (θ + 2 * Real.pi, V) = Φ (θ, V) := by
          apply Subtype.ext; dsimp only [Φ]; rw [hexp]
        rw [hΦeq]
      have hlint_eq : ∀ c : ℝ,
          ∫⁻ θ, F (c + θ) ∂ν =
            (ENNReal.ofReal (2 * Real.pi))⁻¹ *
              ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), (F (c + θ)).toReal) := by
        intro c
        simp only [ν, MeasureTheory.lintegral_smul_measure, smul_eq_mul]
        congr 1
        have hint : IntegrableOn (fun θ ↦ (F (c + θ)).toReal) (Set.Ioc 0 (2 * Real.pi)) volume := by
          refine Integrable.mono'
            (integrableOn_const (C := (1 : ℝ)) (hs := by
              rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            (hF_meas.comp (measurable_const_add c)).ennreal_toReal.aestronglyMeasurable
            (Filter.Eventually.of_forall fun θ ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hF_le (c + θ))
        rw [intervalIntegral.integral_of_le (le_of_lt h2pi_pos),
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
        exact (ENNReal.ofReal_toReal (lt_of_le_of_lt (hF_le (c + θ)) ENNReal.one_lt_top).ne).symm
      have hper_int :
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (F (α + θ)).toReal =
            ∫ θ in (0 : ℝ)..(2 * Real.pi), (F θ).toReal := by
        have hcomp : ∫ θ in (0 : ℝ)..(2 * Real.pi), (F (α + θ)).toReal =
            ∫ θ in (0 + α)..(2 * Real.pi + α), (F θ).toReal := by
          have h1 := intervalIntegral.integral_comp_add_left
            (f := fun θ ↦ (F θ).toReal) α (a := 0) (b := 2 * Real.pi)
          simpa [add_comm] using h1
        rw [hcomp, zero_add, add_comm (2 * Real.pi) α]
        simpa [zero_add] using hF_per.intervalIntegral_add_eq α 0
      have h0' := hlint_eq 0
      simp only [zero_add] at h0'
      rw [hlint_eq α, hper_int, ← h0']
    have huniv : Measure.map Φ (ν.prod μ_SU) Set.univ = η Set.univ := by
      rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ,
        measure_univ, measure_univ]
    exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ η huniv
  have hcont_f : Continuous f := continuous_of_frobenius_lip hlip
  have hcont_fΦ : Continuous (f ∘ Φ) := hcont_f.comp hΦ_cont
  have hf_bdd : ∃ B : ℝ, ∀ U : Matrix.unitaryGroup (Fin m) ℂ, |f U| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_f.continuousOn
    exact ⟨B, fun U ↦ by simpa [Real.norm_eq_abs] using hB U (Set.mem_univ U)⟩
  obtain ⟨Bf, hBf⟩ := hf_bdd
  have hBf_nonneg : 0 ≤ max Bf 0 := le_max_right _ _
  let h : ℝ → ℝ := fun θ ↦ ∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ, f (Φ (θ, V)) ∂μ_SU
  have hh_lip : ∀ θ₁ θ₂ : ℝ, |h θ₁ - h θ₂| ≤ κ * Real.sqrt (m : ℝ) * |θ₁ - θ₂| := by
    intro θ₁ θ₂
    have hint1 : Integrable (fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦ f (Φ (θ₁, V))) μ_SU :=
      (hcont_fΦ.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦ f (Φ (θ₂, V))) μ_SU :=
      (hcont_fΦ.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp only [h]
    rw [← MeasureTheory.integral_sub hint1 hint2, ← Real.norm_eq_abs]
    calc ‖∫ V, (f (Φ (θ₁, V)) - f (Φ (θ₂, V))) ∂μ_SU‖
        ≤ ∫ V, ‖f (Φ (θ₁, V)) - f (Φ (θ₂, V))‖ ∂μ_SU :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _V : Matrix.specialUnitaryGroup (Fin m) ℂ, κ * Real.sqrt (m : ℝ) * |θ₁ - θ₂| ∂μ_SU := by
          refine MeasureTheory.integral_mono (hint1.sub hint2).norm (integrable_const _) fun V ↦ ?_
          rw [Real.norm_eq_abs]
          have h1 := hlip (Φ (θ₁, V)) (Φ (θ₂, V))
          have hdiff : (Φ (θ₁, V) : Matrix (Fin m) (Fin m) ℂ) -
              (Φ (θ₂, V) : Matrix (Fin m) (Fin m) ℂ) =
              (Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)) •
                (V : Matrix (Fin m) (Fin m) ℂ) := by
            dsimp only [Φ]; rw [sub_smul]
          have hfrob_smul : frobeniusNorm ((Complex.exp ((θ₁ : ℂ) * Complex.I) -
              Complex.exp ((θ₂ : ℂ) * Complex.I)) • (V : Matrix (Fin m) (Fin m) ℂ)) =
              ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ *
                Real.sqrt (m : ℝ) := by
            rw [frobeniusNorm_eq_suFrobEquiv_norm, ← frobeniusNorm_eq_suFrobEquiv_norm]
            unfold frobeniusNorm
            have hsum : ∑ i : Fin m, ∑ j : Fin m,
                ‖((Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)) •
                  (V : Matrix (Fin m) (Fin m) ℂ)) i j‖ ^ 2 =
                ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ^ 2 *
                  (m : ℝ) := by
              have hpt : ∀ i j : Fin m,
                  ‖((Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)) •
                    (V : Matrix (Fin m) (Fin m) ℂ)) i j‖ ^ 2 =
                  ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ^ 2 *
                    ‖(V : Matrix (Fin m) (Fin m) ℂ) i j‖ ^ 2 := fun i j ↦ by
                simp [Matrix.smul_apply, mul_pow]
              simp_rw [hpt, ← Finset.mul_sum]
              congr 1
              have hV_sq : ∑ i : Fin m, ∑ j : Fin m, ‖(V : Matrix (Fin m) (Fin m) ℂ) i j‖ ^ 2 =
                  (m : ℝ) := by
                have hVf := frobeniusNorm_unitary ⟨V.val, V.property.1⟩
                unfold frobeniusNorm at hVf
                have hsq := congrArg (· ^ 2) hVf
                rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  sq_nonneg _), Real.sq_sqrt (le_of_lt hm_real)] at hsq
                exact hsq
              exact hV_sq
            rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
          rw [hdiff, hfrob_smul] at h1
          calc |f (Φ (θ₁, V)) - f (Φ (θ₂, V))|
              ≤ κ * (‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ *
                  Real.sqrt (m : ℝ)) := h1
            _ ≤ κ * (|θ₁ - θ₂| * Real.sqrt (m : ℝ)) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (norm_exp_ofReal_mul_I_sub_le θ₁ θ₂)
                    (Real.sqrt_nonneg _)) hκ
            _ = κ * Real.sqrt (m : ℝ) * |θ₁ - θ₂| := by ring
      _ = κ * Real.sqrt (m : ℝ) * |θ₁ - θ₂| := by simp
  have hh_cont : Continuous h := by
    rw [Metric.continuous_iff]
    intro θ ε hε
    refine ⟨ε / (κ * Real.sqrt (m : ℝ) + 1), div_pos hε (by positivity), fun θ' hθ' ↦ ?_⟩
    rw [Real.dist_eq] at hθ' ⊢
    calc |h θ' - h θ| ≤ κ * Real.sqrt (m : ℝ) * |θ' - θ| := hh_lip θ' θ
      _ ≤ (κ * Real.sqrt (m : ℝ) + 1) * |θ' - θ| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (κ * Real.sqrt (m : ℝ) + 1) * (ε / (κ * Real.sqrt (m : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hθ' (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hh_per : Function.Periodic h (2 * Real.pi / (m : ℝ)) := by
    intro θ
    let ζ : ℂ := Complex.exp (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I)
    have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hζ_mem : ζ • (1 : Matrix (Fin m) (Fin m) ℂ) ∈ Matrix.specialUnitaryGroup (Fin m) ℂ := by
      refine ⟨?_, ?_⟩
      · change ζ • (1 : Matrix (Fin m) (Fin m) ℂ) ∈ Matrix.unitaryGroup (Fin m) ℂ
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        have h1 : ζ * star ζ = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm]; simp
        rw [h1, one_smul]
      · change (ζ • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 1
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
        dsimp only [ζ]
        rw [← Complex.exp_natCast_mul]
        have hexp_eq : (m : ℂ) * (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
            2 * Real.pi * Complex.I := by
          push_cast
          have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hm)
          field_simp [hm_ne]
        rw [hexp_eq, Complex.exp_two_pi_mul_I]
    let Zm : Matrix.specialUnitaryGroup (Fin m) ℂ := ⟨ζ • (1 : Matrix (Fin m) (Fin m) ℂ), hζ_mem⟩
    have hΦ_shift : ∀ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Φ (θ + 2 * Real.pi / (m : ℝ), V) = Φ (θ, Zm * V) := by
      intro V
      apply Subtype.ext
      change Complex.exp (((θ + 2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) •
          (V : Matrix (Fin m) (Fin m) ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) •
          ((ζ • (1 : Matrix (Fin m) (Fin m) ℂ)) * (V : Matrix (Fin m) (Fin m) ℂ))
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, Complex.ofReal_add, add_mul,
        Complex.exp_add]
    dsimp only [h]
    simp_rw [hΦ_shift]
    exact MeasureTheory.integral_mul_left_eq_self (fun V ↦ f (Φ (θ, V))) Zm
  set T_per := 2 * Real.pi / (m : ℝ)
  have hT_pos : 0 < T_per := div_pos h2pi_pos hm_real
  obtain ⟨θ_min, hθ_min_mem, hθ_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, le_refl 0, le_of_lt hT_pos⟩ hh_cont.continuousOn
  obtain ⟨θ_max, hθ_max_mem, hθ_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_refl 0, le_of_lt hT_pos⟩ hh_cont.continuousOn
  set a_h := h θ_min
  set b_h := h θ_max
  have hh_mem_Icc : ∀ θ : ℝ, h θ ∈ Set.Icc a_h b_h := by
    intro θ
    let k : ℤ := ⌊θ / T_per⌋
    let θ' : ℝ := θ - (k : ℝ) * T_per
    have hθ'_mem : θ' ∈ Set.Icc 0 T_per := by
      have h1 := Int.floor_le (θ / T_per)
      have h2 := Int.lt_floor_add_one (θ / T_per)
      have h1' : (k : ℝ) * T_per ≤ θ := (le_div_iff₀ hT_pos).1 h1
      have h2' : θ < ((k : ℝ) + 1) * T_per := (div_lt_iff₀ hT_pos).1 h2
      exact ⟨by linarith, by linarith⟩
    have hh_eq : h θ = h θ' := by
      have hθ_decomp : θ = θ' + (k : ℝ) * T_per := by dsimp only [θ']; ring
      rw [hθ_decomp]
      exact hh_per.int_mul k θ'
    rw [hh_eq]
    exact ⟨hθ_min hθ'_mem, hθ_max hθ'_mem⟩
  have hosc_le : b_h - a_h ≤ Real.pi * κ / Real.sqrt (m : ℝ) := by
    have hdist_le : |h θ_max - h θ_min| ≤ κ * Real.sqrt (m : ℝ) * (Real.pi / (m : ℝ)) := by
      have hT_half : T_per = 2 * (Real.pi / (m : ℝ)) := by dsimp only [T_per]; ring
      by_cases hclose : |θ_max - θ_min| ≤ Real.pi / (m : ℝ)
      · exact le_trans (hh_lip θ_max θ_min)
          (mul_le_mul_of_nonneg_left hclose (mul_nonneg hκ (Real.sqrt_nonneg _)))
      · push Not at hclose
        by_cases hord : θ_min ≤ θ_max
        · have hshift : h θ_min = h (θ_min + T_per) := (hh_per θ_min).symm
          rw [hshift]
          have hdist : |θ_max - (θ_min + T_per)| ≤ Real.pi / (m : ℝ) := by
            rw [abs_of_nonneg (sub_nonneg.2 hord)] at hclose
            have hle : θ_max - (θ_min + T_per) ≤ 0 := by linarith [hθ_max_mem.2, hθ_min_mem.1]
            rw [abs_of_nonpos hle]
            linarith
          exact le_trans (hh_lip θ_max (θ_min + T_per))
            (mul_le_mul_of_nonneg_left hdist (mul_nonneg hκ (Real.sqrt_nonneg _)))
        · push Not at hord
          have hshift : h θ_max = h (θ_max + T_per) := (hh_per θ_max).symm
          rw [hshift]
          have hdist : |(θ_max + T_per) - θ_min| ≤ Real.pi / (m : ℝ) := by
            rw [abs_of_neg (sub_neg.2 hord)] at hclose
            have hge : 0 ≤ (θ_max + T_per) - θ_min := by linarith [hθ_max_mem.1, hθ_min_mem.2]
            rw [abs_of_nonneg hge]
            linarith
          exact le_trans (hh_lip (θ_max + T_per) θ_min)
            (mul_le_mul_of_nonneg_left hdist (mul_nonneg hκ (Real.sqrt_nonneg _)))
    have hba_nonneg : 0 ≤ b_h - a_h := sub_nonneg.2 (hθ_min hθ_max_mem)
    rw [abs_of_nonneg hba_nonneg] at hdist_le
    have hsimp : κ * Real.sqrt (m : ℝ) * (Real.pi / (m : ℝ)) = Real.pi * κ / Real.sqrt (m : ℝ) := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hm_real)
      have hne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hm_real)
      calc κ * Real.sqrt (m : ℝ) * (Real.pi / (m : ℝ))
          = Real.pi * κ * Real.sqrt (m : ℝ) / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by
            rw [hsq]; ring
        _ = Real.pi * κ / Real.sqrt (m : ℝ) := by field_simp [hne]
    rwa [hsimp] at hdist_le
  have hhoeff := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := h)
    hh_cont.measurable.aemeasurable (Filter.Eventually.of_forall hh_mem_Icc)
  have hphase_mgf : ∫ θ, Real.exp (t * (h θ - ∫ θ', h θ' ∂ν)) ∂ν ≤
      Real.exp ((Real.pi ^ 2 / 8) * t ^ 2 * κ ^ 2 / (m : ℝ)) := by
    have h1 := hhoeff.mgf_le t
    change ∫ θ, Real.exp (t * (h θ - ∫ θ', h θ' ∂ν)) ∂ν ≤
      Real.exp ((((‖b_h - a_h‖₊ / 2) ^ 2 : NNReal) : ℝ) * t ^ 2 / 2) at h1
    refine le_trans h1 (Real.exp_le_exp.2 ?_)
    have hba_nonneg : 0 ≤ b_h - a_h := sub_nonneg.2 (hθ_min hθ_max_mem)
    have hc_eq : ((((‖b_h - a_h‖₊ / 2) ^ 2 : NNReal) : ℝ)) = (b_h - a_h) ^ 2 / 4 := by
      push_cast
      rw [Real.norm_eq_abs, abs_of_nonneg hba_nonneg]
      ring
    rw [hc_eq]
    have hsq_le : (b_h - a_h) ^ 2 ≤ Real.pi ^ 2 * κ ^ 2 / (m : ℝ) := by
      calc (b_h - a_h) ^ 2 ≤ (Real.pi * κ / Real.sqrt (m : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hba_nonneg hosc_le 2
        _ = Real.pi ^ 2 * κ ^ 2 / (m : ℝ) := by
            rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_real)]
    have hmul : (b_h - a_h) ^ 2 / 4 * t ^ 2 / 2 ≤
        (Real.pi ^ 2 * κ ^ 2 / (m : ℝ)) / 4 * t ^ 2 / 2 := by
      gcongr
    have hrhs : (Real.pi ^ 2 * κ ^ 2 / (m : ℝ)) / 4 * t ^ 2 / 2 =
        Real.pi ^ 2 / 8 * t ^ 2 * κ ^ 2 / (m : ℝ) := by ring
    linarith
  have hf_int_prod : Integrable (f ∘ Φ) (ν.prod μ_SU) :=
    Integrable.mono' (integrable_const (max Bf 0)) hcont_fΦ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Function.comp_apply, Real.norm_eq_abs]
        exact le_trans (hBf (Φ p)) (le_max_left _ _))
  have hmean_eq : ∫ V, f V ∂η = ∫ θ, h θ ∂ν := by
    rw [← hmap_eq, MeasureTheory.integral_map hΦ_meas.aemeasurable hcont_f.aestronglyMeasurable]
    exact MeasureTheory.integral_prod (f ∘ Φ) hf_int_prod
  have hexp_int_prod : Integrable (fun p : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      Real.exp (t * (f (Φ p) - ∫ V, f V ∂η))) (ν.prod μ_SU) := by
    have hbd : ∀ p : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ,
        ‖Real.exp (t * (f (Φ p) - ∫ V, f V ∂η))‖ ≤
          Real.exp (|t| * (max Bf 0 + |∫ V, f V ∂η|)) := fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 (le_trans (le_abs_self _) ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
      calc |f (Φ p) - ∫ V, f V ∂η| ≤ |f (Φ p)| + |∫ V, f V ∂η| := abs_sub _ _
        _ ≤ max Bf 0 + |∫ V, f V ∂η| :=
            add_le_add (le_trans (hBf _) (le_max_left _ _)) (le_refl _)
    have hmeas_expΦ : AEStronglyMeasurable
        (fun p ↦ Real.exp (t * (f (Φ p) - ∫ V, f V ∂η))) (ν.prod μ_SU) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (hcont_fΦ.sub continuous_const))).aestronglyMeasurable
    exact Integrable.mono' (integrable_const _) hmeas_expΦ (Filter.Eventually.of_forall hbd)
  have hmeas_exp : AEStronglyMeasurable
      (fun U ↦ Real.exp (t * (f U - ∫ V, f V ∂η))) (Measure.map Φ (ν.prod μ_SU)) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (hcont_f.sub continuous_const))).aestronglyMeasurable
  have hlhs_map : ∫ U, Real.exp (t * (f U - ∫ V, f V ∂η)) ∂η =
      ∫ p, Real.exp (t * (f (Φ p) - ∫ V, f V ∂η)) ∂(ν.prod μ_SU) := by
    have h1 := MeasureTheory.integral_map (μ := ν.prod μ_SU) hΦ_meas.aemeasurable hmeas_exp
    rwa [hmap_eq] at h1
  rw [hlhs_map, MeasureTheory.integral_prod _ hexp_int_prod]
  have hslice_le : ∀ θ : ℝ,
      ∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
          Real.exp (t * (f (Φ (θ, V)) - ∫ W, f W ∂η)) ∂μ_SU ≤
        Real.exp (t ^ 2 * κ ^ 2 / (m : ℝ)) * Real.exp (t * (h θ - ∫ θ', h θ' ∂ν)) := by
    intro θ
    have hsplit : ∀ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (t * (f (Φ (θ, V)) - ∫ W, f W ∂η)) =
          Real.exp (t * (f (Φ (θ, V)) - h θ)) * Real.exp (t * (h θ - ∫ θ', h θ' ∂ν)) := by
      intro V
      rw [← Real.exp_add, hmean_eq]
      congr 1; ring
    simp_rw [hsplit]
    rw [MeasureTheory.integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
    have hlip_slice : ∀ V₁ V₂ : Matrix.specialUnitaryGroup (Fin m) ℂ,
        |f (Φ (θ, V₁)) - f (Φ (θ, V₂))| ≤
          κ * ‖suFrobEquiv m
            ((V₁ : Matrix (Fin m) (Fin m) ℂ) - (V₂ : Matrix (Fin m) (Fin m) ℂ))‖ := by
      intro V₁ V₂
      have h1 := hlip (Φ (θ, V₁)) (Φ (θ, V₂))
      have hdiff : (Φ (θ, V₁) : Matrix (Fin m) (Fin m) ℂ) -
          (Φ (θ, V₂) : Matrix (Fin m) (Fin m) ℂ) =
          Complex.exp ((θ : ℂ) * Complex.I) •
            ((V₁ : Matrix (Fin m) (Fin m) ℂ) - (V₂ : Matrix (Fin m) (Fin m) ℂ)) := by
        dsimp only [Φ]; rw [smul_sub]
      have hfrob : frobeniusNorm (Complex.exp ((θ : ℂ) * Complex.I) •
          ((V₁ : Matrix (Fin m) (Fin m) ℂ) - (V₂ : Matrix (Fin m) (Fin m) ℂ))) =
          ‖suFrobEquiv m ((V₁ : Matrix (Fin m) (Fin m) ℂ) - (V₂ : Matrix (Fin m) (Fin m) ℂ))‖ := by
        rw [← frobeniusNorm_eq_suFrobEquiv_norm]
        unfold frobeniusNorm
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.smul_apply, Complex.norm_exp_ofReal_mul_I]
      rwa [hdiff, hfrob] at h1
    exact specialUnitaryHaar_mgf_le hm μ_SU (fun V ↦ f (Φ (θ, V))) hκ hlip_slice t
  have houter_le : ∫ θ, (∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
      Real.exp (t * (f (Φ (θ, V)) - ∫ W, f W ∂η)) ∂μ_SU) ∂ν ≤
      ∫ θ, (Real.exp (t ^ 2 * κ ^ 2 / (m : ℝ)) * Real.exp (t * (h θ - ∫ θ', h θ' ∂ν))) ∂ν := by
    refine MeasureTheory.integral_mono hexp_int_prod.integral_prod_left
      ((hhoeff.integrable_exp_mul t).const_mul _) hslice_le
  rw [MeasureTheory.integral_const_mul] at houter_le
  calc ∫ θ, (∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (t * (f (Φ (θ, V)) - ∫ W, f W ∂η)) ∂μ_SU) ∂ν
      ≤ Real.exp (t ^ 2 * κ ^ 2 / (m : ℝ)) *
          ∫ θ, Real.exp (t * (h θ - ∫ θ', h θ' ∂ν)) ∂ν := houter_le
    _ ≤ Real.exp (t ^ 2 * κ ^ 2 / (m : ℝ)) *
          Real.exp ((Real.pi ^ 2 / 8) * t ^ 2 * κ ^ 2 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hphase_mgf (le_of_lt (Real.exp_pos _))
    _ = Real.exp ((1 + Real.pi ^ 2 / 8) * t ^ 2 * κ ^ 2 / (m : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

private lemma reindex_mul_eq {α β : Type*} [Fintype α] [Fintype β] (e' : α ≃ β)
    (A B : Matrix α α ℂ) :
    Matrix.reindex e' e' (A * B) = Matrix.reindex e' e' A * Matrix.reindex e' e' B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e'.symm _).symm

/-- **Sub-Gaussian MGF Bound on the Unitary Group**:
For any finite nonempty index type `ι`, probability Haar measure `η` on
`Matrix.unitaryGroup ι ℂ`, any Frobenius-`κ`-Lipschitz function
`f : Matrix.unitaryGroup ι ℂ → ℝ` (`κ ≥ 0`), and any `t : ℝ`,
$$\int_{\mathsf{U}(\iota)} \exp\bigl(t (f(U) - \int f \, \mathrm{d}\eta)\bigr) \, \mathrm{d}\eta(U)
  \le \exp\left(\frac{(1 + \pi^2 / 8) t^2 \kappa^2}{|\iota|}\right).$$ -/
theorem unitaryHaar_mgf_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : Matrix.unitaryGroup ι ℂ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)]
    [BorelSpace (Matrix.unitaryGroup ι ℂ)]
    (η : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure η] [Measure.IsHaarMeasure η]
    (hlip : ∀ U V : Matrix.unitaryGroup ι ℂ,
      |f U - f V| ≤ κ * frobeniusNorm ((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)))
    (t : ℝ) :
    ∫ U : Matrix.unitaryGroup ι ℂ, Real.exp (t * (f U - ∫ V, f V ∂η)) ∂η ≤
      Real.exp ((1 + Real.pi ^ 2 / 8) * t ^ 2 * κ ^ 2 / (Fintype.card ι : ℝ)) := by
  let m := Fintype.card ι
  have hm : 0 < m := Fintype.card_pos
  let e : ι ≃ Fin m := Fintype.equivFin ι
  have hmem_fwd : ∀ U : Matrix.unitaryGroup ι ℂ,
      Matrix.reindex e e (U : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    intro U
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp U.property
    have hct : (Matrix.reindex e e (U : Matrix ι ι ℂ))ᴴ =
        Matrix.reindex e e (U : Matrix ι ι ℂ)ᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.reindex_apply]
    rw [hct, ← reindex_mul_eq, hUU]
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply]
  have hmem_inv : ∀ V : Matrix.unitaryGroup (Fin m) ℂ,
      Matrix.reindex e.symm e.symm (V : Matrix (Fin m) (Fin m) ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
    intro V
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hVV : (V : Matrix (Fin m) (Fin m) ℂ) * (V : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp V.property
    have hct : (Matrix.reindex e.symm e.symm (V : Matrix (Fin m) (Fin m) ℂ))ᴴ =
        Matrix.reindex e.symm e.symm (V : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.reindex_apply]
    rw [hct, ← reindex_mul_eq, hVV]
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply]
  let Ψ : Matrix.unitaryGroup ι ℂ → Matrix.unitaryGroup (Fin m) ℂ :=
    fun U ↦ ⟨Matrix.reindex e e (U : Matrix ι ι ℂ), hmem_fwd U⟩
  let Ψ_inv : Matrix.unitaryGroup (Fin m) ℂ → Matrix.unitaryGroup ι ℂ :=
    fun V ↦ ⟨Matrix.reindex e.symm e.symm (V : Matrix (Fin m) (Fin m) ℂ), hmem_inv V⟩
  have hΨ_left : ∀ U, Ψ_inv (Ψ U) = U := fun U ↦ by
    apply Subtype.ext; ext i j; simp [Ψ, Ψ_inv, Matrix.reindex_apply]
  have hΨ_right : ∀ V, Ψ (Ψ_inv V) = V := fun V ↦ by
    apply Subtype.ext; ext i j; simp [Ψ, Ψ_inv, Matrix.reindex_apply]
  have hΨ_mul : ∀ U₁ U₂, Ψ (U₁ * U₂) = Ψ U₁ * Ψ U₂ := fun U₁ U₂ ↦ by
    apply Subtype.ext; change Matrix.reindex e e ((U₁ : Matrix ι ι ℂ) * (U₂ : Matrix ι ι ℂ)) = _
    rw [reindex_mul_eq]; rfl
  have hΨ_cont : Continuous Ψ := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp
      continuous_subtypeVal)
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin m) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin m) ℂ) := ⟨rfl⟩
  have hΨ_meas : Measurable Ψ := hΨ_cont.measurable
  let K₀ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin m) ℂ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let η_fin : Measure (Matrix.unitaryGroup (Fin m) ℂ) := Measure.haarMeasure K₀
  have hη_fin_prob : IsProbabilityMeasure η_fin := ⟨Measure.haarMeasure_self⟩
  have hmap_eq : Measure.map Ψ η = η_fin := by
    have hleft : (Measure.map Ψ η).IsMulLeftInvariant := by
      rw [← MeasureTheory.forall_measure_preimage_mul_iff]
      intro V A hA
      rw [Measure.map_apply hΨ_meas (measurable_const_mul V hA), Measure.map_apply hΨ_meas hA]
      have hpre : Ψ ⁻¹' ((fun h ↦ V * h) ⁻¹' A) = (fun U ↦ Ψ_inv V * U) ⁻¹' (Ψ ⁻¹' A) := by
        ext U; simp only [Set.mem_preimage, hΨ_mul, hΨ_right]
      rw [hpre]
      exact MeasureTheory.measure_preimage_mul η (Ψ_inv V) (Ψ ⁻¹' A)
    have huniv : Measure.map Ψ η Set.univ = η_fin Set.univ := by
      rw [Measure.map_apply hΨ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ,
        measure_univ]
    exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ η_fin huniv
  let f_fin : Matrix.unitaryGroup (Fin m) ℂ → ℝ := fun V ↦ f (Ψ_inv V)
  have hf_fin_lip : ∀ V₁ V₂ : Matrix.unitaryGroup (Fin m) ℂ,
      |f_fin V₁ - f_fin V₂| ≤ κ * frobeniusNorm ((V₁ : Matrix (Fin m) (Fin m) ℂ) -
        (V₂ : Matrix (Fin m) (Fin m) ℂ)) := by
    intro V₁ V₂
    have h1 := hlip (Ψ_inv V₁) (Ψ_inv V₂)
    have hfrob : frobeniusNorm ((Ψ_inv V₁ : Matrix ι ι ℂ) - (Ψ_inv V₂ : Matrix ι ι ℂ)) =
        frobeniusNorm ((V₁ : Matrix (Fin m) (Fin m) ℂ) - (V₂ : Matrix (Fin m) (Fin m) ℂ)) := by
      unfold frobeniusNorm
      congr 1
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Ψ_inv, Matrix.reindex_apply]
    rwa [hfrob] at h1
  have hcont_f_fin : Continuous f_fin := continuous_of_frobenius_lip hf_fin_lip
  have hmean_eq : ∫ V, f V ∂η = ∫ V, f_fin V ∂η_fin := by
    rw [← hmap_eq, MeasureTheory.integral_map hΨ_meas.aemeasurable hcont_f_fin.aestronglyMeasurable]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp [f_fin, hΨ_left]
  have hmgf_eq : ∫ U, Real.exp (t * (f U - ∫ V, f V ∂η)) ∂η =
      ∫ U, Real.exp (t * (f_fin U - ∫ V, f_fin V ∂η_fin)) ∂η_fin := by
    rw [hmean_eq]
    have hmeas_exp_fin : AEStronglyMeasurable
        (fun U ↦ Real.exp (t * (f_fin U - ∫ V, f_fin V ∂η_fin))) (Measure.map Ψ η) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (hcont_f_fin.sub continuous_const))).aestronglyMeasurable
    have h1 := MeasureTheory.integral_map (μ := η) hΨ_meas.aemeasurable hmeas_exp_fin
    rw [hmap_eq] at h1
    rw [h1]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp [f_fin, hΨ_left]
  rw [hmgf_eq]
  exact unitaryHaar_mgf_le_fin hm η_fin f_fin hκ hf_fin_lip t

/-- **Sharp Concentration of Measure on the Unitary Group**:
For any finite nonempty index type `ι`, probability Haar measure `η` on
`Matrix.unitaryGroup ι ℂ`, any Frobenius-`κ`-Lipschitz function
`f : Matrix.unitaryGroup ι ℂ → ℝ` (`κ > 0`), and any `t > 0`,
$$\eta\left\{U \in \mathsf{U}(\iota) \;\middle|\; f(U) - \int f \, \mathrm{d}\eta \ge t\right\}
  \le \exp\left(-\frac{|\iota| t^2}{(4 + \pi^2 / 2) \kappa^2}\right).$$ -/
theorem unitaryHaar_concentration_sharp
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : Matrix.unitaryGroup ι ℂ → ℝ) {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)]
    [BorelSpace (Matrix.unitaryGroup ι ℂ)]
    (η : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure η] [Measure.IsHaarMeasure η]
    (hlip : ∀ U V : Matrix.unitaryGroup ι ℂ,
      |f U - f V| ≤ κ * frobeniusNorm ((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ))) :
    η {U : Matrix.unitaryGroup ι ℂ | f U - ∫ V, f V ∂η ≥ t} ≤
      ENNReal.ofReal (Real.exp (-((Fintype.card ι : ℝ) * t ^ 2) /
        ((4 + Real.pi ^ 2 / 2) * κ ^ 2))) := by
  have hm_real : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  set c := (1 + Real.pi ^ 2 / 8)
  have hc_pos : 0 < c := by positivity
  set lam := (Fintype.card ι : ℝ) * t / (2 * c * κ ^ 2)
  have hlam_pos : 0 < lam := div_pos (mul_pos hm_real ht) (by positivity)
  have hmgf := unitaryHaar_mgf_le f (le_of_lt hκ) η hlip lam
  have hcont_f : Continuous f := continuous_of_frobenius_lip hlip
  have hint_exp : Integrable (fun U : Matrix.unitaryGroup ι ℂ ↦
      Real.exp (lam * (f U - ∫ V, f V ∂η))) η :=
    (Real.continuous_exp.comp
      (continuous_const.mul (hcont_f.sub continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun U ↦ le_of_lt (Real.exp_pos (lam * (f U - ∫ V, f V ∂η))))
    hint_exp (Real.exp (lam * t))
  have hsub : {U : Matrix.unitaryGroup ι ℂ | f U - ∫ V, f V ∂η ≥ t} ⊆
      {U : Matrix.unitaryGroup ι ℂ |
        Real.exp (lam * t) ≤ Real.exp (lam * (f U - ∫ V, f V ∂η))} := fun U hU ↦
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hU (le_of_lt hlam_pos))
  have hmeas_le : Real.exp (lam * t) *
      η.real {U : Matrix.unitaryGroup ι ℂ | f U - ∫ V, f V ∂η ≥ t} ≤
      Real.exp (c * lam ^ 2 * κ ^ 2 / (Fintype.card ι : ℝ)) := by
    have hmono : η.real {U : Matrix.unitaryGroup ι ℂ | f U - ∫ V, f V ∂η ≥ t} ≤
        η.real {U : Matrix.unitaryGroup ι ℂ |
          Real.exp (lam * t) ≤ Real.exp (lam * (f U - ∫ V, f V ∂η))} :=
      measureReal_mono hsub
    have h1 := mul_le_mul_of_nonneg_left hmono (le_of_lt (Real.exp_pos (lam * t)))
    exact le_trans (le_trans h1 hmarkov) hmgf
  have hreal_le : η.real {U : Matrix.unitaryGroup ι ℂ | f U - ∫ V, f V ∂η ≥ t} ≤
      Real.exp (-((Fintype.card ι : ℝ) * t ^ 2) / ((4 + Real.pi ^ 2 / 2) * κ ^ 2)) := by
    have hdiv : η.real {U : Matrix.unitaryGroup ι ℂ | f U - ∫ V, f V ∂η ≥ t} ≤
        Real.exp (c * lam ^ 2 * κ ^ 2 / (Fintype.card ι : ℝ)) / Real.exp (lam * t) :=
      (le_div_iff₀' (Real.exp_pos (lam * t))).2 hmeas_le
    rw [← Real.exp_sub] at hdiv
    have hexp_eq : c * lam ^ 2 * κ ^ 2 / (Fintype.card ι : ℝ) - lam * t =
        -((Fintype.card ι : ℝ) * t ^ 2) / ((4 + Real.pi ^ 2 / 2) * κ ^ 2) := by
      have h4c : 4 * c = 4 + Real.pi ^ 2 / 2 := by dsimp only [c]; ring
      rw [← h4c]
      dsimp only [lam]
      field_simp [ne_of_gt hm_real, ne_of_gt hκ, ne_of_gt hc_pos]
      ring
    rwa [hexp_eq] at hdiv
  rw [← ENNReal.ofReal_toReal (measure_ne_top η _)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- **Concentration of Measure on the Unitary Group** (Meckes 2019, Theorem 5.17, p. 159):
Let `η` be the normalized Haar probability measure on `Matrix.unitaryGroup ι ℂ`, where `ι` is a
finite index type of cardinality `m = Fintype.card ι`. For every function
`f : Matrix.unitaryGroup ι ℂ → ℝ` that is `κ`-Lipschitz with respect to the Frobenius
(Hilbert–Schmidt) norm (`κ > 0`) and every `t > 0`,
`η {U | f U - ∫ V, f V ∂η ≥ t} ≤ exp(-((m - 2) * t ^ 2) / (24 * κ ^ 2))`.

Proved unconditionally under standard Lean axioms from `unitaryHaar_concentration_of_card_le_two`
(for `|ι| ≤ 2`) and `unitaryHaar_concentration_sharp` (for `|ι| ≥ 3`). -/
theorem unitaryHaar_concentration
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix.unitaryGroup ι ℂ → ℝ) {κ t : ℝ}
    (hκ : 0 < κ) (ht : 0 < t)
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)]
    [BorelSpace (Matrix.unitaryGroup ι ℂ)]
    (η : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure η] [Measure.IsHaarMeasure η]
    (hlip : ∀ U V : Matrix.unitaryGroup ι ℂ,
      |f U - f V| ≤ κ * frobeniusNorm ((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ))) :
    η {U : Matrix.unitaryGroup ι ℂ | f U - ∫ V, f V ∂η ≥ t} ≤
      ENNReal.ofReal (Real.exp (-(((Fintype.card ι : ℝ) - 2) * t ^ 2) / (24 * κ ^ 2))) := by
  by_cases hcard : Fintype.card ι ≤ 2
  · exact unitaryHaar_concentration_of_card_le_two hcard η hκ
  · push Not at hcard
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    refine le_trans (unitaryHaar_concentration_sharp f hκ ht η hlip)
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    have hdenom : 4 + Real.pi ^ 2 / 2 < 24 := by linarith
    have hcard_real : (2 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    have h1 : (((Fintype.card ι : ℝ) - 2) * t ^ 2) / (24 * κ ^ 2) ≤
        ((Fintype.card ι : ℝ) * t ^ 2) / ((4 + Real.pi ^ 2 / 2) * κ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnum : ((Fintype.card ι : ℝ) - 2) * (4 + Real.pi ^ 2 / 2) ≤
          (Fintype.card ι : ℝ) * 24 := by nlinarith
      have hnonneg : 0 ≤ t ^ 2 * κ ^ 2 := by positivity
      calc ((Fintype.card ι : ℝ) - 2) * t ^ 2 * ((4 + Real.pi ^ 2 / 2) * κ ^ 2)
          = ((Fintype.card ι : ℝ) - 2) * (4 + Real.pi ^ 2 / 2) * (t ^ 2 * κ ^ 2) := by ring
        _ ≤ (Fintype.card ι : ℝ) * 24 * (t ^ 2 * κ ^ 2) :=
            mul_le_mul_of_nonneg_right hnum hnonneg
        _ = (Fintype.card ι : ℝ) * t ^ 2 * (24 * κ ^ 2) := by ring
    rw [neg_div, neg_div]
    linarith

end UnitaryConcentration

end PaperLib.Probability
