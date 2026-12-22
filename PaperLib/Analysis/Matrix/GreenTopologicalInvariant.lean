/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Matsubara Green's-Function Topological Invariant in (2+1) Dimensions

For a smooth family of gapped Hermitian Bloch Hamiltonians $H(p_1, p_2) \in M_{\iota}(\mathbb{C})$
on the two-dimensional Brillouin torus $[0, 2\pi]^2$, the Euclidean Matsubara Green's function is
$$G(\omega, p) = (i \omega I - H(p))^{-1} \qquad (\omega \in \mathbb{R},\; p = (p_1, p_2)),$$
with logarithmic current components $X_0 = G \partial_\omega G^{-1} = i G$,
$X_1 = G \partial_{p_1} G^{-1} = -G (\partial_{p_1} H)$, and
$X_2 = G \partial_{p_2} G^{-1} = -G (\partial_{p_2} H)$. The (2+1)-dimensional Ishikawa–Matsuyama
/ Volovik topological invariant is
$$N_3[G] = \frac{1}{6 (2\pi)^2} \int_{-\infty}^{\infty} \int_{(0, 2\pi]^2}
  \sum_{\sigma \in S_3} \mathrm{sgn}(\sigma)\,
  \mathrm{tr}\bigl(X_{\sigma(0)} X_{\sigma(1)} X_{\sigma(2)}\bigr)\, dp\, d\omega.$$

## Main declarations

- `Matrix.brillouinMatsubaraMeasure`, `Matrix.matsubaraGreen`, `Matrix.greenCurrent`,
  `Matrix.greenInvariantIntegrand`, `Matrix.greenTopologicalInvariant`, and their `_def` /
  `_apply` API lemmas.
- `Matrix.integrable_greenInvariantIntegrand`: $L^1$ integrability on
  $\mathbb{R} \times (0, 2\pi]^2$ for $C^1$ gapped Hermitian Bloch Hamiltonians.
- `Matrix.greenTopologicalInvariant_conj`, `Matrix.greenTopologicalInvariant_reindex`: unitary
  conjugation and index-equivalence invariance.
- `Matrix.greenTopologicalInvariant_fromBlocks`, `Matrix.greenTopologicalInvariant_blockDiagonal`:
  direct-sum additivity.
- `Matrix.greenTopologicalInvariant_const`: vanishing for constant Hamiltonians.

## References

* Xi Wu, *Topological invariant of multilayer Haldane models with irregular stackings*,
  arXiv:2302.00307 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval Matrix.Norms.L2Operator Real

namespace Matrix

/-! ### Definitions and Basic API -/

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product measure $d\omega \otimes dp_1 \otimes dp_2$ on $\mathbb{R} \times (0, 2\pi]^2$
for frequency-momentum integration of (2+1)-dimensional Matsubara Green's functions. -/
def brillouinMatsubaraMeasure : Measure (ℝ × ℝ × ℝ) :=
  volume.prod
    ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))))

/-- Definitional unfolding of `Matrix.brillouinMatsubaraMeasure`. -/
theorem brillouinMatsubaraMeasure_def :
    brillouinMatsubaraMeasure =
      volume.prod
        ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
          (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
  rfl

/-- The Euclidean Matsubara Green's function $G(\omega, p) = (i \omega I - H(p))^{-1}$ of a
parameter-dependent square complex matrix
$H : \mathbb{R} \times \mathbb{R} \to M_\iota(\mathbb{C})$. -/
def matsubaraGreen (H : ℝ × ℝ → Matrix ι ι ℂ) (ω : ℝ) (p : ℝ × ℝ) : Matrix ι ι ℂ :=
  ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - H p)⁻¹

/-- Definitional unfolding of `Matrix.matsubaraGreen`. -/
theorem matsubaraGreen_def (H : ℝ × ℝ → Matrix ι ι ℂ) (ω : ℝ) (p : ℝ × ℝ) :
    matsubaraGreen H ω p = ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - H p)⁻¹ := by
  rfl

/-- Entrywise evaluation of `Matrix.matsubaraGreen`. -/
@[simp]
theorem matsubaraGreen_apply (H : ℝ × ℝ → Matrix ι ι ℂ) (ω : ℝ) (p : ℝ × ℝ) (i j : ι) :
    matsubaraGreen H ω p i j = (((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - H p)⁻¹) i j := by
  rfl

/-- The three logarithmic Matsubara current matrices
$X_0 = i G$, $X_1 = -G \partial_{p_1} H$, and $X_2 = -G \partial_{p_2} H$. -/
def greenCurrent (H : ℝ × ℝ → Matrix ι ι ℂ) (ω : ℝ) (p : ℝ × ℝ) : Fin 3 → Matrix ι ι ℂ
  | 0 => matsubaraGreen H ω p * (Complex.I • (1 : Matrix ι ι ℂ))
  | 1 => matsubaraGreen H ω p * (-Matrix.of fun i j ↦ deriv (fun x : ℝ ↦ H (x, p.2) i j) p.1)
  | 2 => matsubaraGreen H ω p * (-Matrix.of fun i j ↦ deriv (fun y : ℝ ↦ H (p.1, y) i j) p.2)

/-- Definitional unfolding of `Matrix.greenCurrent`. -/
theorem greenCurrent_def (H : ℝ × ℝ → Matrix ι ι ℂ) (ω : ℝ) (p : ℝ × ℝ) :
    greenCurrent H ω p = fun k : Fin 3 ↦ match k with
      | 0 => matsubaraGreen H ω p * (Complex.I • (1 : Matrix ι ι ℂ))
      | 1 =>
          matsubaraGreen H ω p * (-Matrix.of fun i j ↦ deriv (fun x : ℝ ↦ H (x, p.2) i j) p.1)
      | 2 =>
          matsubaraGreen H ω p * (-Matrix.of fun i j ↦ deriv (fun y : ℝ ↦ H (p.1, y) i j) p.2) := by
  ext k i j
  fin_cases k <;> rfl

/-- Evaluation of `Matrix.greenCurrent` at index `0` ($\omega$-component). -/
@[simp]
theorem greenCurrent_zero (H : ℝ × ℝ → Matrix ι ι ℂ) (ω : ℝ) (p : ℝ × ℝ) :
    greenCurrent H ω p 0 = matsubaraGreen H ω p * (Complex.I • (1 : Matrix ι ι ℂ)) := by
  rfl

/-- Evaluation of `Matrix.greenCurrent` at index `1` ($p_1$-component). -/
@[simp]
theorem greenCurrent_one (H : ℝ × ℝ → Matrix ι ι ℂ) (ω : ℝ) (p : ℝ × ℝ) :
    greenCurrent H ω p 1 =
      matsubaraGreen H ω p * (-Matrix.of fun i j ↦ deriv (fun x : ℝ ↦ H (x, p.2) i j) p.1) := by
  rfl

/-- Evaluation of `Matrix.greenCurrent` at index `2` ($p_2$-component). -/
@[simp]
theorem greenCurrent_two (H : ℝ × ℝ → Matrix ι ι ℂ) (ω : ℝ) (p : ℝ × ℝ) :
    greenCurrent H ω p 2 =
      matsubaraGreen H ω p * (-Matrix.of fun i j ↦ deriv (fun y : ℝ ↦ H (p.1, y) i j) p.2) := by
  rfl

/-- The alternating trace integrand
$\sum_{\sigma \in S_3} \mathrm{sgn}(\sigma)\,
\mathrm{tr}(X_{\sigma(0)} X_{\sigma(1)} X_{\sigma(2)})$
of the (2+1)-dimensional Matsubara Green's-function topological invariant. -/
def greenInvariantIntegrand (H : ℝ × ℝ → Matrix ι ι ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 3),
    (Equiv.Perm.sign σ : ℂ) *
      (greenCurrent H q.1 q.2 (σ 0) * greenCurrent H q.1 q.2 (σ 1) *
        greenCurrent H q.1 q.2 (σ 2)).trace

/-- Definitional unfolding of `Matrix.greenInvariantIntegrand`. -/
theorem greenInvariantIntegrand_def (H : ℝ × ℝ → Matrix ι ι ℂ) (q : ℝ × ℝ × ℝ) :
    greenInvariantIntegrand H q =
      ∑ σ : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign σ : ℂ) *
          (greenCurrent H q.1 q.2 (σ 0) * greenCurrent H q.1 q.2 (σ 1) *
            greenCurrent H q.1 q.2 (σ 2)).trace := by
  rfl

/-- Pointwise evaluation of `Matrix.greenInvariantIntegrand`. -/
@[simp]
theorem greenInvariantIntegrand_apply (H : ℝ × ℝ → Matrix ι ι ℂ) (ω : ℝ) (p : ℝ × ℝ) :
    greenInvariantIntegrand H (ω, p) =
      ∑ σ : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign σ : ℂ) *
          (greenCurrent H ω p (σ 0) * greenCurrent H ω p (σ 1) *
            greenCurrent H ω p (σ 2)).trace := by
  rfl

/-- The (2+1)-dimensional Matsubara Green's-function topological invariant
$$N_3[G] = \frac{1}{6(2\pi)^2} \int_{\mathbb{R} \times (0, 2\pi]^2}
  \sum_{\sigma \in S_3} \mathrm{sgn}(\sigma)\,
  \mathrm{tr}(X_{\sigma(0)} X_{\sigma(1)} X_{\sigma(2)})\, d\omega\, dp.$$ -/
def greenTopologicalInvariant (H : ℝ × ℝ → Matrix ι ι ℂ) : ℂ :=
  ((6 : ℂ) * ((2 * Real.pi : ℂ) ^ 2))⁻¹ *
    ∫ q, greenInvariantIntegrand H q ∂brillouinMatsubaraMeasure

/-- Definitional unfolding of `Matrix.greenTopologicalInvariant`. -/
theorem greenTopologicalInvariant_def (H : ℝ × ℝ → Matrix ι ι ℂ) :
    greenTopologicalInvariant H =
      ((6 : ℂ) * ((2 * Real.pi : ℂ) ^ 2))⁻¹ *
        ∫ q, greenInvariantIntegrand H q ∂brillouinMatsubaraMeasure := by
  rfl

end Definitions

/-! ### Private Helpers for Resolvent Bounds and Continuity -/

section PrivateHelpers

private lemma inv_neg_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (-A)⁻¹ = -A⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg, Matrix.mul_nonsing_inv A hA]
  · have hneg : ¬IsUnit (-A).det := by
      rw [Matrix.det_neg]
      intro h
      exact hA (by simpa [IsUnit.neg_iff] using h)
    rw [Matrix.nonsing_inv_apply_not_isUnit (-A) hneg,
      Matrix.nonsing_inv_apply_not_isUnit A hA, neg_zero]

private lemma isUnit_matsubaraShift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAu : IsUnit A) (ω : ℝ) :
    IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A) := by
  have hsub : IsUnit (A - (Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ)) := by
    rcases eq_or_ne ω 0 with rfl | hω
    · simpa using hAu
    · exact hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hω)
  simpa [neg_sub] using hsub.neg

private lemma norm_matsubaraGreen_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ℝ × ℝ → Matrix ι ι ℂ} {p : ℝ × ℝ} (hH : (H p).IsHermitian) (hHu : IsUnit (H p))
    {M : ℝ} (hM : 0 < M) (hMinv : ‖(H p)⁻¹‖ ≤ M) (ω : ℝ) :
    ‖matsubaraGreen H ω p‖ ^ 2 ≤ (M⁻¹ ^ 2 + ω ^ 2)⁻¹ := by
  rw [matsubaraGreen_def]
  have heq : (Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - H p =
      -(H p - (Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ)) := by
    rw [neg_sub]
  rw [heq, inv_neg_matrix, norm_neg]
  set z : ℂ := Complex.I * (ω : ℂ)
  have hz_spec : z ∉ spectrum ℂ (H p) := by
    rcases eq_or_ne ω 0 with rfl | hω
    · simp only [z, Complex.ofReal_zero, mul_zero]
      rw [spectrum.notMem_iff]
      simpa [Algebra.algebraMap_eq_smul_one] using hHu.neg
    · exact hH.notMem_spectrum_of_im_ne_zero (by simp [z, hω])
  rw [hH.l2_opNorm_inv_sub_smul_one hz_spec]
  have hpos_denom : 0 < M⁻¹ ^ 2 + ω ^ 2 := by positivity
  by_cases hι : Nonempty ι
  · have hpi : ‖fun j ↦ ((hH.eigenvalues j : ℂ) - z)⁻¹‖ ≤ Real.sqrt ((M⁻¹ ^ 2 + ω ^ 2)⁻¹) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦ ?_
      have heig_ne : hH.eigenvalues j ≠ 0 := by
        intro h0
        have hmem : (0 : ℂ) ∈ spectrum ℂ (H p) := by
          rw [hH.spectrum_eq_image_range]
          exact ⟨hH.eigenvalues j, ⟨j, rfl⟩, by simp [h0]⟩
        have h0_not : (0 : ℂ) ∉ spectrum ℂ (H p) := by
          rw [spectrum.notMem_iff]
          simpa [Algebra.algebraMap_eq_smul_one] using hHu.neg
        exact h0_not hmem
      have heig_inv_le : |hH.eigenvalues j|⁻¹ ≤ M := by
        have h0_spec : (0 : ℂ) ∉ spectrum ℂ (H p) := by
          rw [spectrum.notMem_iff]
          simpa [Algebra.algebraMap_eq_smul_one] using hHu.neg
        have hnorm0 : ‖(H p)⁻¹‖ = ‖fun k ↦ ((hH.eigenvalues k : ℂ) - 0)⁻¹‖ := by
          simpa using hH.l2_opNorm_inv_sub_smul_one h0_spec
        have hle := norm_le_pi_norm (fun k ↦ ((hH.eigenvalues k : ℂ) - 0)⁻¹) j
        rw [← hnorm0] at hle
        simpa [Real.norm_eq_abs] using hle.trans hMinv
      have hM_le_eig : M⁻¹ ≤ |hH.eigenvalues j| := by
        rw [inv_le_comm₀ hM (abs_pos.mpr heig_ne)]
        exact heig_inv_le
      have hden_ge : M⁻¹ ^ 2 + ω ^ 2 ≤ ‖(hH.eigenvalues j : ℂ) - z‖ ^ 2 := by
        have hre : ((hH.eigenvalues j : ℂ) - z).re = hH.eigenvalues j := by simp [z]
        have him : ((hH.eigenvalues j : ℂ) - z).im = -ω := by simp [z]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have hsq : M⁻¹ ^ 2 ≤ hH.eigenvalues j ^ 2 := by
          nlinarith [abs_nonneg (hH.eigenvalues j), sq_abs (hH.eigenvalues j), inv_nonneg.mpr hM.le]
        linarith
      rw [norm_inv, ← Real.sqrt_sq (inv_nonneg.mpr (norm_nonneg _))]
      refine Real.sqrt_le_sqrt ?_
      rw [inv_pow]
      exact inv_anti₀ hpos_denom hden_ge
    calc ‖fun j ↦ ((hH.eigenvalues j : ℂ) - z)⁻¹‖ ^ 2
        ≤ (Real.sqrt ((M⁻¹ ^ 2 + ω ^ 2)⁻¹)) ^ 2 := by gcongr
      _ = (M⁻¹ ^ 2 + ω ^ 2)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hpos_denom.le)
  · rw [not_nonempty_iff] at hι
    simp only [Pi.norm_def, Finset.univ_eq_empty, Finset.sup_empty]
    norm_num
    positivity

private lemma norm_matsubaraGreen_cube_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ℝ × ℝ → Matrix ι ι ℂ} {p : ℝ × ℝ} (hH : (H p).IsHermitian) (hHu : IsUnit (H p))
    {M : ℝ} (hM : 0 < M) (hMinv : ‖(H p)⁻¹‖ ≤ M) (ω : ℝ) :
    ‖matsubaraGreen H ω p‖ ^ 3 ≤ M * (M⁻¹ ^ 2 + ω ^ 2)⁻¹ := by
  have hsq := norm_matsubaraGreen_sq_le hH hHu hM hMinv ω
  have hsq_le_M2 : ‖matsubaraGreen H ω p‖ ^ 2 ≤ M ^ 2 := by
    refine hsq.trans ?_
    have hpos : 0 < M⁻¹ ^ 2 := by positivity
    have hle : M⁻¹ ^ 2 ≤ M⁻¹ ^ 2 + ω ^ 2 := le_add_of_nonneg_right (sq_nonneg ω)
    calc (M⁻¹ ^ 2 + ω ^ 2)⁻¹ ≤ (M⁻¹ ^ 2)⁻¹ := inv_anti₀ hpos hle
      _ = M ^ 2 := by rw [inv_pow, inv_inv]
  have hle_M : ‖matsubaraGreen H ω p‖ ≤ M := by
    nlinarith [norm_nonneg (matsubaraGreen H ω p)]
  calc ‖matsubaraGreen H ω p‖ ^ 3
      = ‖matsubaraGreen H ω p‖ * ‖matsubaraGreen H ω p‖ ^ 2 := by ring
    _ ≤ M * (M⁻¹ ^ 2 + ω ^ 2)⁻¹ := by gcongr

private lemma continuous_of_entrywise {α ι₁ ι₂ : Type*} [TopologicalSpace α]
    {M : α → Matrix ι₁ ι₂ ℂ}
    (h : ∀ i j, Continuous fun a ↦ M a i j) : Continuous M :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ h i j

private lemma continuousOn_of_entrywise {α ι₁ ι₂ : Type*} [TopologicalSpace α]
    {M : α → Matrix ι₁ ι₂ ℂ} {s : Set α}
    (h : ∀ i j, ContinuousOn (fun a ↦ M a i j) s) : ContinuousOn M s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ h i j

private lemma continuous_partialFst_matrix {ι : Type*}
    {H : ℝ × ℝ → Matrix ι ι ℂ} (hH : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ H p i j)) :
    Continuous fun p : ℝ × ℝ ↦ Matrix.of fun i j ↦ deriv (fun x : ℝ ↦ H (x, p.2) i j) p.1 := by
  refine continuous_of_entrywise fun i j ↦ ?_
  change Continuous fun p : ℝ × ℝ ↦ deriv (fun x : ℝ ↦ H (x, p.2) i j) p.1
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun x : ℝ ↦ H (x, p.2) i j) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ H q i j) p (1, 0) := by
    ext p
    have hf : HasFDerivAt (fun q : ℝ × ℝ ↦ H q i j)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ H q i j) p) (p.1, p.2) :=
      ((hH i j).differentiable one_ne_zero p).hasFDerivAt
    have hg : HasDerivAt (fun x : ℝ ↦ (x, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hf.comp_hasDerivAt p.1 hg).deriv
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℂ (1, 0)).continuous).comp
    ((hH i j).continuous_fderiv one_ne_zero)

private lemma continuous_partialSnd_matrix {ι : Type*}
    {H : ℝ × ℝ → Matrix ι ι ℂ} (hH : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ H p i j)) :
    Continuous fun p : ℝ × ℝ ↦ Matrix.of fun i j ↦ deriv (fun y : ℝ ↦ H (p.1, y) i j) p.2 := by
  refine continuous_of_entrywise fun i j ↦ ?_
  change Continuous fun p : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ H (p.1, y) i j) p.2
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ H (p.1, y) i j) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ H q i j) p (0, 1) := by
    ext p
    have hf : HasFDerivAt (fun q : ℝ × ℝ ↦ H q i j)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ H q i j) p) (p.1, p.2) :=
      ((hH i j).differentiable one_ne_zero p).hasFDerivAt
    have hg : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hf.comp_hasDerivAt p.2 hg).deriv
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℂ (0, 1)).continuous).comp
    ((hH i j).continuous_fderiv one_ne_zero)

private lemma continuousOn_ringInverse_of_isUnit {α R : Type*} [TopologicalSpace α]
    [NormedRing R] [HasSummableGeomSeries R] {f : α → R} {s : Set α}
    (hf : ContinuousOn f s) (hu : ∀ x ∈ s, IsUnit (f x)) :
    ContinuousOn (fun x ↦ Ring.inverse (f x)) s := fun x hx ↦ by
  obtain ⟨u, hux⟩ := hu x hx
  have hcont : ContinuousAt Ring.inverse (f x) := by
    rw [← hux]
    exact NormedRing.inverse_continuousAt u
  exact hcont.comp_continuousWithinAt (hf x hx)

private lemma continuousOn_finset_sum' {α β : Type*} [TopologicalSpace α]
    (s : Finset β) {f : β → α → ℂ} {t : Set α}
    (hf : ∀ b ∈ s, ContinuousOn (f b) t) :
    ContinuousOn (fun a ↦ ∑ b ∈ s, f b a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert b s hb ih =>
    have h1 : (fun a ↦ ∑ c ∈ insert b s, f c a) = fun a ↦ f b a + ∑ c ∈ s, f c a := by
      ext a; exact Finset.sum_insert hb
    rw [h1]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma brillouinMatsubaraMeasure_eq_restrict :
    brillouinMatsubaraMeasure =
      (volume.prod (volume.prod volume)).restrict
        ((Set.univ : Set ℝ) ×ˢ (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi))) := by
  rw [brillouinMatsubaraMeasure_def, Measure.prod_restrict,
    ← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
  simp only [Measure.restrict_univ]

private lemma integrable_dominant_brillouin {M C : ℝ} (hM : M ≠ 0) :
    Integrable (fun q : ℝ × ℝ × ℝ ↦ C * (1 + (M * q.1) ^ 2)⁻¹) brillouinMatsubaraMeasure := by
  have hint1 : Integrable (fun ω : ℝ ↦ C * (1 + (M * ω) ^ 2)⁻¹) volume :=
    (integrable_inv_one_add_mul_sq hM).const_mul C
  have hfin : IsFiniteMeasure
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      ⟨by simp [Real.volume_Ioc, ENNReal.mul_lt_top]⟩
    infer_instance
  rw [brillouinMatsubaraMeasure_def]
  exact hint1.comp_fst _

end PrivateHelpers

/-! ### Integrability on $\mathbb{R} \times (0, 2\pi]^2$ -/

section Integrability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Integrability of the Matsubara Green's-function topological integrand.**
If $H : \mathbb{R} \times \mathbb{R} \to M_\iota(\mathbb{C})$ has $C^1$ entries and is Hermitian
and invertible at every point of $[0, 2\pi]^2$, then `greenInvariantIntegrand H` is integrable
with respect to `brillouinMatsubaraMeasure`. -/
theorem integrable_greenInvariantIntegrand {H : ℝ × ℝ → Matrix ι ι ℂ}
    (hH_diff : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ H p i j))
    (hH_herm : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      (H p).IsHermitian)
    (hH_unit : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      IsUnit (H p)) :
    Integrable (greenInvariantIntegrand H) brillouinMatsubaraMeasure := by
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hH_cont : Continuous H := continuous_of_entrywise fun i j ↦ (hH_diff i j).continuous
  let dH₁ : ℝ × ℝ → Matrix ι ι ℂ :=
    fun p ↦ Matrix.of fun i j ↦ deriv (fun x : ℝ ↦ H (x, p.2) i j) p.1
  let dH₂ : ℝ × ℝ → Matrix ι ι ℂ :=
    fun p ↦ Matrix.of fun i j ↦ deriv (fun y : ℝ ↦ H (p.1, y) i j) p.2
  have hdH₁_cont : Continuous dH₁ := continuous_partialFst_matrix hH_diff
  have hdH₂_cont : Continuous dH₂ := continuous_partialSnd_matrix hH_diff
  have hHinv_cont : ContinuousOn (fun p ↦ (H p)⁻¹) K := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact continuousOn_ringInverse_of_isUnit hH_cont.continuousOn hH_unit
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn hHinv_cont
  obtain ⟨D₁₀, hD₁₀⟩ := hK_compact.exists_bound_of_continuousOn hdH₁_cont.continuousOn
  obtain ⟨D₂₀, hD₂₀⟩ := hK_compact.exists_bound_of_continuousOn hdH₂_cont.continuousOn
  let M : ℝ := max M₀ 1
  let B : ℝ := max 1 (max D₁₀ D₂₀)
  have hM_pos : 0 < M := by positivity
  have hB_ge_one : 1 ≤ B := le_max_left _ _
  have hB_nonneg : 0 ≤ B := zero_le_one.trans hB_ge_one
  let dom : ℝ × ℝ × ℝ → ℝ :=
    fun q ↦ (6 * (Fintype.card ι : ℝ) * B ^ 3 * M ^ 3) * (1 + (M * q.1) ^ 2)⁻¹
  have hdom_int : Integrable dom brillouinMatsubaraMeasure :=
    integrable_dominant_brillouin hM_pos.ne'
  have hmeas_set : MeasurableSet
      ((Set.univ : Set ℝ) ×ˢ (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi))) :=
    MeasurableSet.univ.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  have hae_meas : AEStronglyMeasurable (greenInvariantIntegrand H) brillouinMatsubaraMeasure := by
    rw [brillouinMatsubaraMeasure_eq_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ hmeas_set
    have hsub :
        (Set.univ : Set ℝ) ×ˢ (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)) ⊆
          (Set.univ : Set ℝ) ×ˢ K :=
      Set.prod_mono Subset.rfl (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    refine ContinuousOn.mono ?_ hsub
    have hG_cont :
        ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ matsubaraGreen H q.1 q.2)
          ((Set.univ : Set ℝ) ×ˢ K) := by
      simp_rw [matsubaraGreen_def, Matrix.nonsing_inv_eq_ringInverse]
      refine continuousOn_ringInverse_of_isUnit ?_ ?_
      · exact (((Complex.continuous_ofReal.comp continuous_fst).const_mul Complex.I).smul
          continuous_const).sub (hH_cont.comp continuous_snd) |>.continuousOn
      · rintro ⟨ω, p⟩ ⟨_, hp⟩
        exact isUnit_matsubaraShift (hH_herm p hp) (hH_unit p hp) ω
    have hX_cont : ∀ k : Fin 3,
        ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ greenCurrent H q.1 q.2 k)
          ((Set.univ : Set ℝ) ×ˢ K) := by
      intro k
      fin_cases k
      · exact hG_cont.mul continuousOn_const
      · exact hG_cont.mul (hdH₁_cont.neg.comp continuous_snd).continuousOn
      · exact hG_cont.mul (hdH₂_cont.neg.comp continuous_snd).continuousOn
    refine continuousOn_finset_sum' Finset.univ fun σ _ ↦ ?_
    refine continuousOn_const.mul ?_
    have hprod_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
        greenCurrent H q.1 q.2 (σ 0) * greenCurrent H q.1 q.2 (σ 1) *
          greenCurrent H q.1 q.2 (σ 2)) ((Set.univ : Set ℝ) ×ˢ K) :=
      ((hX_cont (σ 0)).mul (hX_cont (σ 1))).mul (hX_cont (σ 2))
    exact continuousOn_finset_sum' Finset.univ fun i _ ↦
      (continuous_apply i).comp_continuousOn ((continuous_apply i).comp_continuousOn hprod_cont)
  refine hdom_int.mono' hae_meas ?_
  rw [brillouinMatsubaraMeasure_eq_restrict]
  filter_upwards [ae_restrict_mem hmeas_set] with ⟨ω, p⟩ hmem
  have hpK : p ∈ K := ⟨Ioc_subset_Icc_self hmem.2.1, Ioc_subset_Icc_self hmem.2.2⟩
  have hMinv_p : ‖(H p)⁻¹‖ ≤ M := (hM₀ p hpK).trans (le_max_left _ _)
  have hX_bound : ∀ k : Fin 3, ‖greenCurrent H ω p k‖ ≤ B * ‖matsubaraGreen H ω p‖ := by
    intro k
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · dsimp only [greenCurrent]
      calc ‖matsubaraGreen H ω p * (Complex.I • (1 : Matrix ι ι ℂ))‖
          ≤ ‖matsubaraGreen H ω p‖ * ‖Complex.I • (1 : Matrix ι ι ℂ)‖ := norm_mul_le _ _
        _ ≤ ‖matsubaraGreen H ω p‖ * (‖Complex.I‖ * ‖(1 : Matrix ι ι ℂ)‖) := by
            gcongr; exact norm_smul_le _ _
        _ ≤ ‖matsubaraGreen H ω p‖ * (1 * 1) := by
            gcongr; · simp
            exact Matrix.l2_opNorm_one_le
        _ ≤ B * ‖matsubaraGreen H ω p‖ := by nlinarith [norm_nonneg (matsubaraGreen H ω p)]
    · dsimp only [greenCurrent]
      calc ‖matsubaraGreen H ω p * (-dH₁ p)‖
          ≤ ‖matsubaraGreen H ω p‖ * ‖-dH₁ p‖ := norm_mul_le _ _
        _ = ‖dH₁ p‖ * ‖matsubaraGreen H ω p‖ := by rw [norm_neg, mul_comm]
        _ ≤ B * ‖matsubaraGreen H ω p‖ := by
            gcongr
            exact (hD₁₀ p hpK).trans ((le_max_left _ _).trans (le_max_right _ _))
    · dsimp only [greenCurrent]
      calc ‖matsubaraGreen H ω p * (-dH₂ p)‖
          ≤ ‖matsubaraGreen H ω p‖ * ‖-dH₂ p‖ := norm_mul_le _ _
        _ = ‖dH₂ p‖ * ‖matsubaraGreen H ω p‖ := by rw [norm_neg, mul_comm]
        _ ≤ B * ‖matsubaraGreen H ω p‖ := by
            gcongr
            exact (hD₂₀ p hpK).trans ((le_max_right _ _).trans (le_max_right _ _))
    · omega
  have hcube := norm_matsubaraGreen_cube_le (hH_herm p hpK) (hH_unit p hpK) hM_pos hMinv_p ω
  have hinv_id : (M⁻¹ ^ 2 + ω ^ 2)⁻¹ = M ^ 2 * (1 + (M * ω) ^ 2)⁻¹ := by
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have h1 : M⁻¹ ^ 2 + ω ^ 2 = M⁻¹ ^ 2 * (1 + (M * ω) ^ 2) := by field_simp [hM_ne]
    rw [h1, mul_inv, inv_pow, inv_inv]
  rw [greenInvariantIntegrand_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
      ‖(Equiv.Perm.sign σ : ℂ) *
        (greenCurrent H ω p (σ 0) * greenCurrent H ω p (σ 1) *
          greenCurrent H ω p (σ 2)).trace‖ ≤
        (Fintype.card ι : ℝ) * B ^ 3 * M ^ 3 * (1 + (M * ω) ^ 2)⁻¹ := by
    intro σ _
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [norm_mul, hsign, one_mul]
    refine (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans ?_
    have hmul3 :
        ‖greenCurrent H ω p (σ 0) * greenCurrent H ω p (σ 1) * greenCurrent H ω p (σ 2)‖ ≤
          B ^ 3 * ‖matsubaraGreen H ω p‖ ^ 3 := by
      calc ‖greenCurrent H ω p (σ 0) * greenCurrent H ω p (σ 1) * greenCurrent H ω p (σ 2)‖
          ≤ ‖greenCurrent H ω p (σ 0) * greenCurrent H ω p (σ 1)‖ *
              ‖greenCurrent H ω p (σ 2)‖ := norm_mul_le _ _
        _ ≤ (‖greenCurrent H ω p (σ 0)‖ * ‖greenCurrent H ω p (σ 1)‖) *
              ‖greenCurrent H ω p (σ 2)‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ (B * ‖matsubaraGreen H ω p‖ * (B * ‖matsubaraGreen H ω p‖)) *
              (B * ‖matsubaraGreen H ω p‖) := by
            gcongr
            · exact hX_bound (σ 0)
            · exact hX_bound (σ 1)
            · exact hX_bound (σ 2)
        _ = B ^ 3 * ‖matsubaraGreen H ω p‖ ^ 3 := by ring
    calc (Fintype.card ι : ℝ) *
          ‖greenCurrent H ω p (σ 0) * greenCurrent H ω p (σ 1) * greenCurrent H ω p (σ 2)‖
        ≤ (Fintype.card ι : ℝ) * (B ^ 3 * ‖matsubaraGreen H ω p‖ ^ 3) := by gcongr
      _ ≤ (Fintype.card ι : ℝ) * (B ^ 3 * (M * (M⁻¹ ^ 2 + ω ^ 2)⁻¹)) := by gcongr
      _ = (Fintype.card ι : ℝ) * B ^ 3 * M ^ 3 * (1 + (M * ω) ^ 2)⁻¹ := by rw [hinv_id]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_succ, Nat.factorial_zero, nsmul_eq_mul, dom]
  ring_nf
  exact le_rfl

end Integrability

/-! ### Algebraic Invariances, Direct-Sum Additivity, and Constant Vanishing -/

section AlgebraicProperties

private lemma inv_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ((U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ))⁻¹ =
      (U : Matrix ι ι ℂ) * A⁻¹ * star (U : Matrix ι ι ℂ) := by
  have hU1 : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 :=
    Unitary.mul_star_self_of_mem U.property
  have hU2 : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.property
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    calc ((U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ)) *
          ((U : Matrix ι ι ℂ) * A⁻¹ * star (U : Matrix ι ι ℂ))
        = (U : Matrix ι ι ℂ) * (A * (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) * A⁻¹) *
            star (U : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * (A * A⁻¹) * star (U : Matrix ι ι ℂ) := by rw [hU2, Matrix.mul_one]
      _ = 1 := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one, hU1]
  · have hUAU : ¬IsUnit ((U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ)).det := by
      rw [Matrix.det_mul, Matrix.det_mul]
      intro h
      have h1 := isUnit_of_mul_isUnit_left h
      have h2 := isUnit_of_mul_isUnit_right h1
      exact hA h2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hUAU, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      Matrix.mul_zero, Matrix.zero_mul]

/-- **Unitary conjugation invariance.** Conjugating a differentiable Hamiltonian family by a
constant unitary matrix $U \in U(\iota)$ leaves `greenTopologicalInvariant` unchanged. -/
theorem greenTopologicalInvariant_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) {H : ℝ × ℝ → Matrix ι ι ℂ}
    (hH_diff : ∀ i j, Differentiable ℝ (fun p : ℝ × ℝ ↦ H p i j)) :
    greenTopologicalInvariant
        (fun p ↦ (U : Matrix ι ι ℂ) * H p * star (U : Matrix ι ι ℂ)) =
      greenTopologicalInvariant H := by
  have hU1 : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 :=
    Unitary.mul_star_self_of_mem U.property
  have hU2 : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.property
  have hG : ∀ ω p,
      matsubaraGreen (fun q ↦ (U : Matrix ι ι ℂ) * H q * star (U : Matrix ι ι ℂ)) ω p =
        (U : Matrix ι ι ℂ) * matsubaraGreen H ω p * star (U : Matrix ι ι ℂ) := by
    intro ω p
    have hshift :
        (Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) -
          (U : Matrix ι ι ℂ) * H p * star (U : Matrix ι ι ℂ) =
        (U : Matrix ι ι ℂ) * ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - H p) *
          star (U : Matrix ι ι ℂ) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hU1]
    rw [matsubaraGreen_def, matsubaraGreen_def, hshift, inv_conj_unitary]
  have hd : ∀ (γ : ℝ → ℝ × ℝ) (t : ℝ), DifferentiableAt ℝ γ t →
      (Matrix.of fun i j ↦
        deriv (fun x : ℝ ↦ ((U : Matrix ι ι ℂ) * H (γ x) * star (U : Matrix ι ι ℂ)) i j) t) =
      (U : Matrix ι ι ℂ) * (Matrix.of fun i j ↦ deriv (fun x : ℝ ↦ H (γ x) i j) t) *
        star (U : Matrix ι ι ℂ) := by
    intro γ t hγ
    ext i j
    have hfun :
        (fun x : ℝ ↦ ((U : Matrix ι ι ℂ) * H (γ x) * star (U : Matrix ι ι ℂ)) i j) =
        fun x : ℝ ↦ ∑ b : ι, ∑ a : ι,
          (U : Matrix ι ι ℂ) i a * H (γ x) a b * star (U : Matrix ι ι ℂ) b j := by
      ext x; simp [Matrix.mul_apply, Finset.sum_mul]
    have hdiff_ab : ∀ a b, DifferentiableAt ℝ (fun x : ℝ ↦ H (γ x) a b) t := fun a b ↦
      (hH_diff a b).differentiableAt.comp t hγ
    simp only [Matrix.of_apply]
    rw [hfun, deriv_fun_sum]
    · simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [deriv_fun_sum]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hconst : (fun x : ℝ ↦
            (U : Matrix ι ι ℂ) i a * H (γ x) a b * star (U : Matrix ι ι ℂ) b j) =
            fun x : ℝ ↦
              ((U : Matrix ι ι ℂ) i a * star (U : Matrix ι ι ℂ) b j) * H (γ x) a b := by
          ext x; ring
        rw [hconst, deriv_const_mul _ (hdiff_ab a b)]; ring
      · intro a _; exact ((hdiff_ab a b).const_mul _).mul_const _
    · intro b _; exact DifferentiableAt.fun_sum fun a _ ↦ ((hdiff_ab a b).const_mul _).mul_const _
  have hX : ∀ ω p k,
      greenCurrent (fun q ↦ (U : Matrix ι ι ℂ) * H q * star (U : Matrix ι ι ℂ)) ω p k =
        (U : Matrix ι ι ℂ) * greenCurrent H ω p k * star (U : Matrix ι ι ℂ) := by
    intro ω p k
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · dsimp only [greenCurrent]; rw [hG]
      simp only [Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    · dsimp only [greenCurrent]
      rw [hG, hd (fun x ↦ (x, p.2)) p.1 (differentiableAt_id.prodMk (differentiableAt_const _))]
      simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc ((U : Matrix ι ι ℂ) * matsubaraGreen H ω p) (star (U : Matrix ι ι ℂ))
        (U : Matrix ι ι ℂ), hU2, Matrix.mul_one]
    · dsimp only [greenCurrent]
      rw [hG, hd (fun y ↦ (p.1, y)) p.2 ((differentiableAt_const _).prodMk differentiableAt_id)]
      simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc ((U : Matrix ι ι ℂ) * matsubaraGreen H ω p) (star (U : Matrix ι ι ℂ))
        (U : Matrix ι ι ℂ), hU2, Matrix.mul_one]
    · omega
  have hint_eq :
      greenInvariantIntegrand (fun q ↦ (U : Matrix ι ι ℂ) * H q * star (U : Matrix ι ι ℂ)) =
        greenInvariantIntegrand H := by
    ext ⟨ω, p⟩
    simp only [greenInvariantIntegrand_apply, hX]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    set A₀ := greenCurrent H ω p (σ 0)
    set A₁ := greenCurrent H ω p (σ 1)
    set A₂ := greenCurrent H ω p (σ 2)
    have hprod :
        ((U : Matrix ι ι ℂ) * A₀ * star (U : Matrix ι ι ℂ)) *
          ((U : Matrix ι ι ℂ) * A₁ * star (U : Matrix ι ι ℂ)) *
          ((U : Matrix ι ι ℂ) * A₂ * star (U : Matrix ι ι ℂ)) =
        (U : Matrix ι ι ℂ) * (A₀ * A₁ * A₂) * star (U : Matrix ι ι ℂ) := by
      calc ((U : Matrix ι ι ℂ) * A₀ * star (U : Matrix ι ι ℂ)) *
            ((U : Matrix ι ι ℂ) * A₁ * star (U : Matrix ι ι ℂ)) *
            ((U : Matrix ι ι ℂ) * A₂ * star (U : Matrix ι ι ℂ))
          = (U : Matrix ι ι ℂ) * (A₀ * (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) *
              A₁ * (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) * A₂) *
              star (U : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix ι ι ℂ) * (A₀ * A₁ * A₂) * star (U : Matrix ι ι ℂ) := by
            rw [hU2, Matrix.mul_one, Matrix.mul_one]
    rw [hprod, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  simp only [greenTopologicalInvariant_def, hint_eq]

/-- **Index-equivalence invariance.** Reindexing the orbital index set along an equivalence
`e : ι₁ ≃ ι₂` leaves `greenTopologicalInvariant` unchanged. -/
theorem greenTopologicalInvariant_reindex
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (H : ℝ × ℝ → Matrix ι₁ ι₁ ℂ) :
    greenTopologicalInvariant (fun p ↦ Matrix.reindex e e (H p)) =
      greenTopologicalInvariant H := by
  have hreindex_mul : ∀ A B : Matrix ι₁ ι₁ ℂ,
      Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
    intro A B; ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp fun a ↦ A (e.symm i) a * B a (e.symm j)
  have h1 : Matrix.reindex e e (1 : Matrix ι₁ ι₁ ℂ) = 1 := by
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.injective.eq_iff]
  have hG : ∀ ω p,
      matsubaraGreen (fun q ↦ Matrix.reindex e e (H q)) ω p =
        Matrix.reindex e e (matsubaraGreen H ω p) := by
    intro ω p
    have hshift :
        (Complex.I * (ω : ℂ)) • (1 : Matrix ι₂ ι₂ ℂ) - Matrix.reindex e e (H p) =
          Matrix.reindex e e ((Complex.I * (ω : ℂ)) • (1 : Matrix ι₁ ι₁ ℂ) - H p) := by
      ext i j; simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.injective.eq_iff]
    rw [matsubaraGreen_def, matsubaraGreen_def, hshift, Matrix.inv_reindex]
  have hX : ∀ ω p k,
      greenCurrent (fun q ↦ Matrix.reindex e e (H q)) ω p k =
        Matrix.reindex e e (greenCurrent H ω p k) := by
    intro ω p k
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · dsimp only [greenCurrent]; rw [hG, ← h1]
      exact hreindex_mul (matsubaraGreen H ω p) (Complex.I • 1)
    · dsimp only [greenCurrent]; rw [hG]
      exact hreindex_mul (matsubaraGreen H ω p)
        (-Matrix.of fun a b ↦ deriv (fun x : ℝ ↦ H (x, p.2) a b) p.1)
    · dsimp only [greenCurrent]; rw [hG]
      exact hreindex_mul (matsubaraGreen H ω p)
        (-Matrix.of fun a b ↦ deriv (fun y : ℝ ↦ H (p.1, y) a b) p.2)
    · omega
  have hint_eq : greenInvariantIntegrand (fun q ↦ Matrix.reindex e e (H q)) =
      greenInvariantIntegrand H := by
    ext ⟨ω, p⟩
    simp only [greenInvariantIntegrand_apply, hX]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1; rw [hreindex_mul, hreindex_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp fun a ↦
      (greenCurrent H ω p (σ 0) * greenCurrent H ω p (σ 1) * greenCurrent H ω p (σ 2)) a a
  simp only [greenTopologicalInvariant_def, hint_eq]

/-- **Vanishing for constant Hamiltonians.** A momentum-independent Hamiltonian has zero
Matsubara Green's-function topological invariant. -/
theorem greenTopologicalInvariant_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : Matrix ι ι ℂ) :
    greenTopologicalInvariant (fun _ : ℝ × ℝ ↦ H₀) = 0 := by
  have h1 : ∀ ω p, greenCurrent (fun _ : ℝ × ℝ ↦ H₀) ω p 1 = 0 := by
    intro ω p
    have hm : (-Matrix.of fun i j ↦ deriv (fun _ : ℝ ↦ H₀ i j) p.1) = 0 := by ext i j; simp
    simp only [greenCurrent_one, hm, Matrix.mul_zero]
  have hint_zero : greenInvariantIntegrand (fun _ : ℝ × ℝ ↦ H₀) = 0 := by
    ext ⟨ω, p⟩
    simp only [greenInvariantIntegrand_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    obtain ⟨m, hm⟩ := σ.surjective 1
    have hprod0 :
        greenCurrent (fun _ : ℝ × ℝ ↦ H₀) ω p (σ 0) *
          greenCurrent (fun _ : ℝ × ℝ ↦ H₀) ω p (σ 1) *
          greenCurrent (fun _ : ℝ × ℝ ↦ H₀) ω p (σ 2) = 0 := by
      fin_cases m <;> simp at hm <;> simp [hm, h1]
    simp [hprod0]
  simp [greenTopologicalInvariant_def, hint_zero]

private lemma inv_fromBlocks_diag {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A : Matrix ι₁ ι₁ ℂ} {D : Matrix ι₂ ι₂ ℂ}
    (hA : IsUnit A) (hD : IsUnit D) :
    (Matrix.fromBlocks A 0 0 D)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ := by
  rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff A 0 D (iff_of_true hA hD)]
  simp

private lemma trace_fromBlocks_diag {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ) :
    (Matrix.fromBlocks A 0 0 D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- **Two-block direct-sum additivity.** For two $C^1$ gapped Hermitian Bloch Hamiltonians
$H_1, H_2$ on $[0, 2\pi]^2$, the invariant of their direct sum $H_1 \oplus H_2$ equals the sum
of their invariants. -/
theorem greenTopologicalInvariant_fromBlocks
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {H₁ : ℝ × ℝ → Matrix ι₁ ι₁ ℂ} {H₂ : ℝ × ℝ → Matrix ι₂ ι₂ ℂ}
    (hH₁_diff : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ H₁ p i j))
    (hH₁_herm : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      (H₁ p).IsHermitian)
    (hH₁_unit : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      IsUnit (H₁ p))
    (hH₂_diff : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ H₂ p i j))
    (hH₂_herm : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      (H₂ p).IsHermitian)
    (hH₂_unit : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      IsUnit (H₂ p)) :
    greenTopologicalInvariant (fun p ↦ Matrix.fromBlocks (H₁ p) 0 0 (H₂ p)) =
      greenTopologicalInvariant H₁ + greenTopologicalInvariant H₂ := by
  let H : ℝ × ℝ → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ :=
    fun p ↦ Matrix.fromBlocks (H₁ p) 0 0 (H₂ p)
  have h1_blocks : (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ) =
      Matrix.fromBlocks (1 : Matrix ι₁ ι₁ ℂ) 0 0 (1 : Matrix ι₂ ι₂ ℂ) :=
    Matrix.fromBlocks_one.symm
  have hmeas_set : MeasurableSet
      ((Set.univ : Set ℝ) ×ˢ (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi))) :=
    MeasurableSet.univ.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  have hae : greenInvariantIntegrand H =ᵐ[brillouinMatsubaraMeasure]
      fun q ↦ greenInvariantIntegrand H₁ q + greenInvariantIntegrand H₂ q := by
    rw [brillouinMatsubaraMeasure_eq_restrict]
    filter_upwards [ae_restrict_mem hmeas_set] with ⟨ω, p⟩ hmem
    have hpK : p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨Ioc_subset_Icc_self hmem.2.1, Ioc_subset_Icc_self hmem.2.2⟩
    have hG : matsubaraGreen H ω p =
        Matrix.fromBlocks (matsubaraGreen H₁ ω p) 0 0 (matsubaraGreen H₂ ω p) := by
      have hshift :
          (Complex.I * (ω : ℂ)) • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ) - H p =
            Matrix.fromBlocks
              ((Complex.I * (ω : ℂ)) • (1 : Matrix ι₁ ι₁ ℂ) - H₁ p) 0 0
              ((Complex.I * (ω : ℂ)) • (1 : Matrix ι₂ ι₂ ℂ) - H₂ p) := by
        rw [h1_blocks]
        ext (i | i) (j | j) <;> simp [H, Matrix.one_apply]
      rw [matsubaraGreen_def, matsubaraGreen_def, matsubaraGreen_def, hshift]
      exact inv_fromBlocks_diag
        (isUnit_matsubaraShift (hH₁_herm p hpK) (hH₁_unit p hpK) ω)
        (isUnit_matsubaraShift (hH₂_herm p hpK) (hH₂_unit p hpK) ω)
    have hX : ∀ k : Fin 3, greenCurrent H ω p k =
        Matrix.fromBlocks (greenCurrent H₁ ω p k) 0 0 (greenCurrent H₂ ω p k) := by
      intro k
      rcases k with ⟨_ | _ | _ | k, hk⟩
      · dsimp only [greenCurrent]
        rw [hG, h1_blocks, Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_multiply]
        simp
      · dsimp only [greenCurrent]
        have hd1 : (Matrix.of fun a b ↦ deriv (fun x : ℝ ↦ H (x, p.2) a b) p.1) =
            Matrix.fromBlocks
              (Matrix.of fun i j ↦ deriv (fun x : ℝ ↦ H₁ (x, p.2) i j) p.1) 0 0
              (Matrix.of fun i j ↦ deriv (fun x : ℝ ↦ H₂ (x, p.2) i j) p.1) := by
          ext (i | i) (j | j) <;> simp [H]
        rw [hG, hd1, Matrix.fromBlocks_neg, neg_zero, Matrix.fromBlocks_multiply]
        simp
      · dsimp only [greenCurrent]
        have hd2 : (Matrix.of fun a b ↦ deriv (fun y : ℝ ↦ H (p.1, y) a b) p.2) =
            Matrix.fromBlocks
              (Matrix.of fun i j ↦ deriv (fun y : ℝ ↦ H₁ (p.1, y) i j) p.2) 0 0
              (Matrix.of fun i j ↦ deriv (fun y : ℝ ↦ H₂ (p.1, y) i j) p.2) := by
          ext (i | i) (j | j) <;> simp [H]
        rw [hG, hd2, Matrix.fromBlocks_neg, neg_zero, Matrix.fromBlocks_multiply]
        simp
      · omega
    simp only [greenInvariantIntegrand_apply, hX, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_fromBlocks_diag,
      mul_add]
  have hint1 := integrable_greenInvariantIntegrand hH₁_diff hH₁_herm hH₁_unit
  have hint2 := integrable_greenInvariantIntegrand hH₂_diff hH₂_herm hH₂_unit
  simp only [greenTopologicalInvariant_def]
  rw [integral_congr_ae hae, integral_add hint1 hint2, mul_add]

private lemma inv_blockDiagonal_diag {o α : Type*} [Fintype o] [DecidableEq o]
    [Fintype α] [DecidableEq α] {M : o → Matrix α α ℂ} (hM : ∀ k, IsUnit (M k)) :
    (Matrix.blockDiagonal M)⁻¹ = Matrix.blockDiagonal (fun k ↦ (M k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.blockDiagonal_mul]
  have h1 : (fun k ↦ M k * (M k)⁻¹) = (1 : o → Matrix α α ℂ) := by
    ext k i j
    rw [Matrix.mul_nonsing_inv (M k) (Matrix.isUnit_iff_isUnit_det (M k) |>.mp (hM k))]
    rfl
  rw [h1, Matrix.blockDiagonal_one]

/-- **Finite block-diagonal additivity.** For a finite family $H : o \to \mathbb{R} \times
\mathbb{R} \to M_\alpha(\mathbb{C})$ of $C^1$ gapped Hermitian Bloch Hamiltonians on $[0, 2\pi]^2$,
the invariant of $\mathrm{blockDiagonal}(H)$ equals $\sum_{k \in o} N_3[H_k]$. -/
theorem greenTopologicalInvariant_blockDiagonal
    {o α : Type*} [Fintype o] [DecidableEq o] [Fintype α] [DecidableEq α]
    {H : o → ℝ × ℝ → Matrix α α ℂ}
    (hH_diff : ∀ k i j, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ H k p i j))
    (hH_herm : ∀ k, ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      (H k p).IsHermitian)
    (hH_unit : ∀ k, ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      IsUnit (H k p)) :
    greenTopologicalInvariant (fun p ↦ Matrix.blockDiagonal (fun k ↦ H k p)) =
      ∑ k : o, greenTopologicalInvariant (H k) := by
  let Htot : ℝ × ℝ → Matrix (α × o) (α × o) ℂ :=
    fun p ↦ Matrix.blockDiagonal (fun k ↦ H k p)
  have h1_bd : (1 : Matrix (α × o) (α × o) ℂ) =
      Matrix.blockDiagonal (1 : o → Matrix α α ℂ) :=
    Matrix.blockDiagonal_one.symm
  have hmeas_set : MeasurableSet
      ((Set.univ : Set ℝ) ×ˢ (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi))) :=
    MeasurableSet.univ.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  have hae : greenInvariantIntegrand Htot =ᵐ[brillouinMatsubaraMeasure]
      fun q ↦ ∑ k : o, greenInvariantIntegrand (H k) q := by
    rw [brillouinMatsubaraMeasure_eq_restrict]
    filter_upwards [ae_restrict_mem hmeas_set] with ⟨ω, p⟩ hmem
    have hpK : p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨Ioc_subset_Icc_self hmem.2.1, Ioc_subset_Icc_self hmem.2.2⟩
    have hG : matsubaraGreen Htot ω p =
        Matrix.blockDiagonal (fun k ↦ matsubaraGreen (H k) ω p) := by
      have hshift :
          (Complex.I * (ω : ℂ)) • (1 : Matrix (α × o) (α × o) ℂ) - Htot p =
            Matrix.blockDiagonal
              (fun k ↦ (Complex.I * (ω : ℂ)) • (1 : Matrix α α ℂ) - H k p) := by
        ext ⟨i, k⟩ ⟨j, k'⟩
        simp only [Htot, Matrix.sub_apply, Matrix.smul_apply, Matrix.blockDiagonal_apply,
          Matrix.one_apply, Prod.mk.injEq]
        by_cases hkk : k = k'
        · subst hkk; simp
        · simp [hkk]
      rw [matsubaraGreen_def, hshift]
      exact inv_blockDiagonal_diag fun k ↦
        isUnit_matsubaraShift (hH_herm k p hpK) (hH_unit k p hpK) ω
    have hX : ∀ r : Fin 3, greenCurrent Htot ω p r =
        Matrix.blockDiagonal (fun k ↦ greenCurrent (H k) ω p r) := by
      intro r
      rcases r with ⟨_ | _ | _ | r, hr⟩
      · dsimp only [greenCurrent]
        rw [hG, h1_bd, ← Matrix.blockDiagonal_smul, ← Matrix.blockDiagonal_mul]
        rfl
      · dsimp only [greenCurrent]
        have hd1 : (Matrix.of fun a b ↦ deriv (fun x : ℝ ↦ Htot (x, p.2) a b) p.1) =
            Matrix.blockDiagonal
              (fun k ↦ Matrix.of fun i j ↦ deriv (fun x : ℝ ↦ H k (x, p.2) i j) p.1) := by
          ext ⟨i, k⟩ ⟨j, k'⟩
          simp only [Htot, Matrix.of_apply, Matrix.blockDiagonal_apply]
          by_cases hkk : k = k'
          · subst hkk; simp
          · simp [hkk]
        rw [hG, hd1, ← Matrix.blockDiagonal_neg, ← Matrix.blockDiagonal_mul]
        rfl
      · dsimp only [greenCurrent]
        have hd2 : (Matrix.of fun a b ↦ deriv (fun y : ℝ ↦ Htot (p.1, y) a b) p.2) =
            Matrix.blockDiagonal
              (fun k ↦ Matrix.of fun i j ↦ deriv (fun y : ℝ ↦ H k (p.1, y) i j) p.2) := by
          ext ⟨i, k⟩ ⟨j, k'⟩
          simp only [Htot, Matrix.of_apply, Matrix.blockDiagonal_apply]
          by_cases hkk : k = k'
          · subst hkk; simp
          · simp [hkk]
        rw [hG, hd2, ← Matrix.blockDiagonal_neg, ← Matrix.blockDiagonal_mul]
        rfl
      · omega
    simp only [greenInvariantIntegrand_apply, hX]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal,
      Finset.mul_sum]
  have hint_all : ∀ k : o,
      Integrable (greenInvariantIntegrand (H k)) brillouinMatsubaraMeasure := fun k ↦
    integrable_greenInvariantIntegrand (hH_diff k) (hH_herm k) (hH_unit k)
  simp only [greenTopologicalInvariant_def]
  rw [integral_congr_ae hae, MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_all k,
    Finset.mul_sum]

end AlgebraicProperties

end Matrix
