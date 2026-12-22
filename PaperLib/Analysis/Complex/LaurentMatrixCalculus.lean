/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.EntireCalculusComposition
public import TauCeti.Analysis.Complex.Laurent.Basic
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.Laurent.Series

/-!
# Laurent Functional Calculus on Complex General Linear Groups

This module extends `Matrix.entireEval` (`PaperLib.Analysis.Matrix.EntireCalculusComposition`)
and the circle-integral Laurent series library (`TauCeti.Analysis.Complex.Laurent.Basic`) to a
bilateral Laurent functional calculus for functions `f : ℂ → ℂ` complex differentiable on
`ℂ \ {0}` (`DifferentiableOn ℂ f {0}ᶜ`) acting on invertible square matrices `U : (Matrix ι ι ℂ)ˣ`
over any finite index type `ι` (`[Fintype ι]`, `[DecidableEq ι]`) under standard Lean axioms:

1. **Bilateral Laurent functional calculus (`Complex.evalUnitMatrix`)**:
   Evaluates
   `∑' k : ℕ, TauCeti.circleLaurentCoeff f 0 1 (k : ℤ) • (U : Matrix ι ι ℂ) ^ k +`
   `  ∑' k : ℕ, TauCeti.circleLaurentCoeff f 0 1 (-((k : ℤ) + 1)) • (↑U⁻¹ : Matrix ι ι ℂ) ^ (k + 1)`
   with absolute norm convergence proved via `TauCeti.HasLaurentSeriesOnAnnulus` in
   `Complex.summable_norm_evalUnitMatrix_pos` and `Complex.summable_norm_evalUnitMatrix_neg`.
2. **Compatibility, exponential pullback, integer powers, and invariance**:
   * `Complex.evalUnitMatrix_of_entire`: agreement with `Matrix.entireEval` when `f` is entire.
   * `Complex.evalUnitMatrix_eq_entireEval_comp_exp`: whenever `(U : Matrix ι ι ℂ) = exp X`,
     `Complex.evalUnitMatrix f U = Matrix.entireEval (f ∘ Complex.exp) X`.
   * `Complex.evalUnitMatrix_zpow`, `Complex.evalUnitMatrix_inv`, `Complex.evalUnitMatrix_conj`,
     `Complex.evalUnitMatrix_add`, `Complex.evalUnitMatrix_smul`.

## Main declarations

* `Complex.evalUnitMatrix`, `Complex.evalUnitMatrix_def`
* `Complex.summable_norm_evalUnitMatrix_pos`, `Complex.summable_evalUnitMatrix_pos`
* `Complex.summable_norm_evalUnitMatrix_neg`, `Complex.summable_evalUnitMatrix_neg`
* `Complex.evalUnitMatrix_of_entire`, `Complex.evalUnitMatrix_eq_entireEval_comp_exp`
* `Complex.evalUnitMatrix_zpow`, `Complex.evalUnitMatrix_inv`
* `Complex.evalUnitMatrix_conj`, `Complex.evalUnitMatrix_add`, `Complex.evalUnitMatrix_smul`

## References

* Oleg Mushkarov, Nikolai Nikolov, *A Picard little theorem for entire functions of matrices*,
  arXiv:2412.08678 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Finset MeasureTheory Metric Set Topology
open scoped Matrix Matrix.Norms.Operator Nat Real ENNReal

section EvalUnitMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_pow_le_norm_pow_all (A : Matrix ι ι ℂ) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  cases k with
  | zero =>
    by_cases hι : Nonempty ι
    · simp
    · have hempty : IsEmpty ι := not_nonempty_iff.mp hι
      simp [Subsingleton.elim (1 : Matrix ι ι ℂ) 0]
  | succ k => exact norm_pow_le' A (Nat.succ_pos k)

private lemma hasLaurentSeriesOnAnnulus_compl_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {0}ᶜ) :
    TauCeti.HasLaurentSeriesOnAnnulus f (TauCeti.circleLaurentCoeff f 0 1) 0 0 ⊤ := by
  have hset : Metric.eball (0 : ℂ) ⊤ \ Metric.closedBall (0 : ℂ) 0 = ({0} : Set ℂ)ᶜ := by
    ext z
    simp
  exact (hf.mono (by rw [hset])).hasLaurentSeriesOnAnnulus le_rfl zero_lt_one ENNReal.ofReal_lt_top

private lemma circleLaurentCoeff_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℤ) :
    TauCeti.circleLaurentCoeff f 0 1 k =
      if 0 ≤ k then Complex.entireCoeff f k.toNat else 0 := by
  let a : ℤ → ℂ := fun j ↦ if 0 ≤ j then Complex.entireCoeff f j.toNat else 0
  have ha_nat (m : ℕ) : a (m : ℤ) = Complex.entireCoeff f m := by simp [a]
  have ha_neg (m : ℕ) : a (-((m : ℤ) + 1)) = 0 := ite_eq_right (by omega)
  have hs : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      HasSum (fun j : ℤ ↦ (z - 0) ^ j • a j) (f z) := fun z _ ↦ by
    have hpos : HasSum (fun m : ℕ ↦ (z - 0) ^ (m : ℤ) • a (m : ℤ)) (f z) := by
      refine (hf.hasSum_entireCoeff z).congr_fun fun m ↦ ?_
      simp [ha_nat, smul_eq_mul, mul_comm]
    have hneg : HasSum (fun m : ℕ ↦ (z - 0) ^ (-((m : ℤ) + 1)) • a (-((m : ℤ) + 1))) 0 := by
      simp_rw [ha_neg, smul_zero]
      exact hasSum_zero
    have hs_all := HasSum.of_nat_of_neg_add_one (f := fun j : ℤ ↦ (z - 0) ^ j • a j) hpos hneg
    rwa [add_zero] at hs_all
  have hnorm : Summable fun j : ℤ ↦ ‖a j‖ * (1 : ℝ) ^ j := by
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · simpa [ha_nat] using hf.summable_norm_entireCoeff_mul_pow 1
    · simp_rw [ha_neg, norm_zero, zero_mul]
      exact summable_zero
  exact TauCeti.circleLaurentCoeff_eq_of_hasSum_sphere zero_lt_one hs hnorm k

private lemma units_conj_pow_gl (P : (Matrix ι ι ℂ)ˣ) (X : Matrix ι ι ℂ) (k : ℕ) :
    ((↑P⁻¹ : Matrix ι ι ℂ) * X * (↑P : Matrix ι ι ℂ)) ^ k =
      (↑P⁻¹ : Matrix ι ι ℂ) * X ^ k * (↑P : Matrix ι ι ℂ) := by
  induction k with
  | zero => simp [Matrix.mul_assoc]
  | succ k ih =>
    calc
      ((↑P⁻¹ : Matrix ι ι ℂ) * X * (↑P : Matrix ι ι ℂ)) ^ (k + 1)
          = ((↑P⁻¹ : Matrix ι ι ℂ) * X * (↑P : Matrix ι ι ℂ)) ^ k *
              ((↑P⁻¹ : Matrix ι ι ℂ) * X * (↑P : Matrix ι ι ℂ)) := pow_succ _ k
      _ = ((↑P⁻¹ : Matrix ι ι ℂ) * X ^ k * (↑P : Matrix ι ι ℂ)) *
            ((↑P⁻¹ : Matrix ι ι ℂ) * X * (↑P : Matrix ι ι ℂ)) := by rw [ih]
      _ = (↑P⁻¹ : Matrix ι ι ℂ) * X ^ k *
            (((↑P : Matrix ι ι ℂ) * (↑P⁻¹ : Matrix ι ι ℂ)) * X) *
            (↑P : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
      _ = (↑P⁻¹ : Matrix ι ι ℂ) * X ^ (k + 1) * (↑P : Matrix ι ι ℂ) := by
            simp [pow_succ, Matrix.mul_assoc]

/-- Functional calculus evaluation `f(U)` of `f : ℂ → ℂ` at an invertible matrix
`U : (Matrix ι ι ℂ)ˣ`, defined via the bilateral Laurent series using
`TauCeti.circleLaurentCoeff f 0 1`. -/
noncomputable def evalUnitMatrix (f : ℂ → ℂ) (U : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ :=
  (∑' k : ℕ, TauCeti.circleLaurentCoeff f 0 1 (k : ℤ) • (U : Matrix ι ι ℂ) ^ k) +
    (∑' k : ℕ, TauCeti.circleLaurentCoeff f 0 1 (-((k : ℤ) + 1)) •
      (↑U⁻¹ : Matrix ι ι ℂ) ^ (k + 1))

/-- Definitional expansion of `Complex.evalUnitMatrix`. -/
theorem evalUnitMatrix_def (f : ℂ → ℂ) (U : (Matrix ι ι ℂ)ˣ) :
    evalUnitMatrix f U =
      (∑' k : ℕ, TauCeti.circleLaurentCoeff f 0 1 (k : ℤ) • (U : Matrix ι ι ℂ) ^ k) +
        (∑' k : ℕ, TauCeti.circleLaurentCoeff f 0 1 (-((k : ℤ) + 1)) •
          (↑U⁻¹ : Matrix ι ι ℂ) ^ (k + 1)) := by
  rfl

/-- Absolute summability of the non-negative Laurent series in `Complex.evalUnitMatrix`. -/
theorem summable_norm_evalUnitMatrix_pos {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (U : (Matrix ι ι ℂ)ˣ) :
    Summable fun k : ℕ ↦
      ‖TauCeti.circleLaurentCoeff f 0 1 (k : ℤ) • (U : Matrix ι ι ℂ) ^ k‖ := by
  let A : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)
  let b : ℝ := ‖A‖ + 1
  have hb0 : 0 < b := by positivity
  have hL := hasLaurentSeriesOnAnnulus_compl_zero hf
  have hsum := hL.summable_norm_mul_pow hb0 ENNReal.ofReal_lt_top
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_smul]
  have hle : ‖A ^ k‖ ≤ b ^ k :=
    (norm_pow_le_norm_pow_all A k).trans (pow_le_pow_left₀ (norm_nonneg A) (by linarith) k)
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

/-- Summability of the non-negative Laurent series in `Complex.evalUnitMatrix`. -/
theorem summable_evalUnitMatrix_pos {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (U : (Matrix ι ι ℂ)ˣ) :
    Summable fun k : ℕ ↦ TauCeti.circleLaurentCoeff f 0 1 (k : ℤ) • (U : Matrix ι ι ℂ) ^ k :=
  (summable_norm_evalUnitMatrix_pos hf U).of_norm

/-- Absolute summability of the negative-power Laurent series in `Complex.evalUnitMatrix`. -/
theorem summable_norm_evalUnitMatrix_neg {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (U : (Matrix ι ι ℂ)ˣ) :
    Summable fun k : ℕ ↦
      ‖TauCeti.circleLaurentCoeff f 0 1 (-((k : ℤ) + 1)) • (↑U⁻¹ : Matrix ι ι ℂ) ^ (k + 1)‖ := by
  let B : Matrix ι ι ℂ := (↑U⁻¹ : Matrix ι ι ℂ)
  let ρ : ℝ := (‖B‖ + 1)⁻¹
  have hρ0 : 0 < ρ := by positivity
  have hL := hasLaurentSeriesOnAnnulus_compl_zero hf
  have hsum := hL.summable_norm_mul_zpow_neg_add_one hρ0 ENNReal.ofReal_lt_top
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_smul]
  have hpow_eq : ρ ^ (-((k : ℤ) + 1)) = (‖B‖ + 1) ^ (k + 1) := by
    dsimp only [ρ]
    rw [← Int.negSucc_eq, zpow_negSucc, inv_pow, inv_inv]
  have hle : ‖B ^ (k + 1)‖ ≤ ρ ^ (-((k : ℤ) + 1)) := by
    rw [hpow_eq]
    exact (norm_pow_le_norm_pow_all B (k + 1)).trans
      (pow_le_pow_left₀ (norm_nonneg B) (by linarith) (k + 1))
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

/-- Summability of the negative-power Laurent series in `Complex.evalUnitMatrix`. -/
theorem summable_evalUnitMatrix_neg {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (U : (Matrix ι ι ℂ)ˣ) :
    Summable fun k : ℕ ↦
      TauCeti.circleLaurentCoeff f 0 1 (-((k : ℤ) + 1)) • (↑U⁻¹ : Matrix ι ι ℂ) ^ (k + 1) :=
  (summable_norm_evalUnitMatrix_neg hf U).of_norm

/-- On an entire function `f : ℂ → ℂ`, `Complex.evalUnitMatrix f U` agrees with
`Matrix.entireEval f (U : Matrix ι ι ℂ)`. -/
theorem evalUnitMatrix_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (U : (Matrix ι ι ℂ)ˣ) :
    evalUnitMatrix f U = Matrix.entireEval f (U : Matrix ι ι ℂ) := by
  rw [evalUnitMatrix_def, Matrix.entireEval_def]
  have hpos (k : ℕ) : TauCeti.circleLaurentCoeff f 0 1 (k : ℤ) = Complex.entireCoeff f k := by
    rw [circleLaurentCoeff_of_entire hf (k : ℤ)]
    simp
  have hneg (k : ℕ) : TauCeti.circleLaurentCoeff f 0 1 (-((k : ℤ) + 1)) = 0 := by
    rw [circleLaurentCoeff_of_entire hf (-((k : ℤ) + 1))]
    exact ite_eq_right (by omega)
  simp_rw [hpos, hneg, zero_smul, tsum_zero, add_zero]

/-- **Exponential-logarithm bridge**: if `f : ℂ → ℂ` is complex differentiable on `ℂ \ {0}` and
`U : (Matrix ι ι ℂ)ˣ` satisfies `(U : Matrix ι ι ℂ) = NormedSpace.exp X`, then
`evalUnitMatrix f U = Matrix.entireEval (f ∘ Complex.exp) X`. -/
theorem evalUnitMatrix_eq_entireEval_comp_exp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (U : (Matrix ι ι ℂ)ˣ) (X : Matrix ι ι ℂ) (hU : (U : Matrix ι ι ℂ) = NormedSpace.exp X) :
    evalUnitMatrix f U = Matrix.entireEval (f ∘ Complex.exp) X := by
  let a : ℤ → ℂ := TauCeti.circleLaurentCoeff f 0 1
  have hL := hasLaurentSeriesOnAnnulus_compl_zero hf
  have hexp_inv : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← Matrix.exp_add_of_commute X (-X) (Commute.refl X).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hUinv : (↑U⁻¹ : Matrix ι ι ℂ) = NormedSpace.exp (-X) := by
    calc
      (↑U⁻¹ : Matrix ι ι ℂ)
          = (↑U⁻¹ : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ) * NormedSpace.exp (-X)) := by
            rw [hU, hexp_inv, Matrix.mul_one]
      _ = ((↑U⁻¹ : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) * NormedSpace.exp (-X) := by
            rw [Matrix.mul_assoc]
      _ = NormedSpace.exp (-X) := by simp
  let G : ℕ → ℂ → ℂ := fun N z ↦
    (∑ k ∈ Finset.range N, a (k : ℤ) * Complex.exp ((k : ℂ) * z)) +
      (∑ k ∈ Finset.range N, a (-((k : ℤ) + 1)) * Complex.exp (-((k + 1 : ℕ) : ℂ) * z))
  have hG_diff (N : ℕ) : Differentiable ℂ (G N) := by
    refine Differentiable.add ?_ ?_ <;>
    · intro z
      exact DifferentiableAt.fun_sum fun k _ ↦ by fun_prop
  have hgf_diff : Differentiable ℂ (f ∘ Complex.exp) := by
    intro z
    exact (hf.differentiableAt (isOpen_ne.mem_nhds (Complex.exp_ne_zero z))).comp z
      (Complex.differentiable_exp z)
  have heval_sum (N : ℕ) (g_fn : ℕ → ℂ → ℂ) (hg_fn : ∀ k, Differentiable ℂ (g_fn k)) :
      Matrix.entireEval (fun z ↦ ∑ k ∈ Finset.range N, g_fn k z) X =
        ∑ k ∈ Finset.range N, Matrix.entireEval (g_fn k) X := by
    have hsum_fn : (fun z ↦ ∑ k ∈ Finset.range N, g_fn k z) = ∑ k ∈ Finset.range N, g_fn k := by
      ext z; simp
    rw [hsum_fn, Matrix.entireEval_finset_sum]
    intro k _
    exact hg_fn k
  have hG_eval (N : ℕ) :
      Matrix.entireEval (G N) X =
        (∑ k ∈ Finset.range N, a (k : ℤ) • (U : Matrix ι ι ℂ) ^ k) +
          (∑ k ∈ Finset.range N, a (-((k : ℤ) + 1)) • (↑U⁻¹ : Matrix ι ι ℂ) ^ (k + 1)) := by
    let gpos : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range N, a (k : ℤ) * Complex.exp ((k : ℂ) * z)
    let gneg : ℂ → ℂ :=
      fun z ↦ ∑ k ∈ Finset.range N, a (-((k : ℤ) + 1)) * Complex.exp (-((k + 1 : ℕ) : ℂ) * z)
    have hG_add : G N = gpos + gneg := rfl
    have hgpos_diff : Differentiable ℂ gpos := fun z ↦
      DifferentiableAt.fun_sum fun k _ ↦ by fun_prop
    have hgneg_diff : Differentiable ℂ gneg := fun z ↦
      DifferentiableAt.fun_sum fun k _ ↦ by fun_prop
    rw [hG_add, Matrix.entireEval_add hgpos_diff hgneg_diff]
    congr 1
    · rw [heval_sum N _ fun k ↦ by fun_prop]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsmul : (fun z ↦ a (k : ℤ) * Complex.exp ((k : ℂ) * z)) =
          a (k : ℤ) • (fun z ↦ Complex.exp ((k : ℂ) * z)) := rfl
      rw [hsmul, Matrix.entireEval_smul,
        Matrix.entireEval_comp_const_mul (k : ℂ) Complex.differentiable_exp X,
        Matrix.entireEval_exp, hU, ← Matrix.exp_nsmul, Nat.cast_smul_eq_nsmul]
    · rw [heval_sum N _ fun k ↦ by fun_prop]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsmul : (fun z ↦ a (-((k : ℤ) + 1)) * Complex.exp (-((k + 1 : ℕ) : ℂ) * z)) =
          a (-((k : ℤ) + 1)) • (fun z ↦ Complex.exp (-((k + 1 : ℕ) : ℂ) * z)) := rfl
      rw [hsmul, Matrix.entireEval_smul,
        Matrix.entireEval_comp_const_mul (-((k + 1 : ℕ) : ℂ)) Complex.differentiable_exp X,
        Matrix.entireEval_exp, neg_smul, ← smul_neg, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul,
        ← hUinv]
  have htend_rhs : Tendsto (fun N ↦ Matrix.entireEval (G N) X) atTop (𝓝 (evalUnitMatrix f U)) := by
    simp_rw [hG_eval]
    exact ((summable_evalUnitMatrix_pos hf U).hasSum.tendsto_sum_nat).add
      ((summable_evalUnitMatrix_neg hf U).hasSum.tendsto_sum_nat)
  let r₀ : ℝ := ‖X‖ + 1
  let B₀ : ℝ := Real.exp r₀
  have hB₀ : 0 < B₀ := Real.exp_pos r₀
  have hu_pos_fin : TendstoUniformlyOn
      (fun (t : Finset ℕ) (z : ℂ) ↦ ∑ k ∈ t, a (k : ℤ) * Complex.exp ((k : ℂ) * z))
      (fun z ↦ ∑' k : ℕ, a (k : ℤ) * Complex.exp ((k : ℂ) * z))
      atTop (Metric.closedBall (0 : ℂ) (‖X‖ + 1)) :=
    tendstoUniformlyOn_tsum (hL.summable_norm_mul_pow hB₀ ENNReal.ofReal_lt_top) fun k z hz ↦ by
      have hz_norm : ‖z‖ ≤ r₀ := by simpa [r₀] using Metric.mem_closedBall.mp hz
      have hexp_le : ‖Complex.exp z‖ ≤ B₀ := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz_norm)
      have hexp_pow1 : Complex.exp ((k : ℂ) * z) = (Complex.exp z) ^ k := by
        rw [← Complex.exp_natCast_mul]
      rw [hexp_pow1, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hexp_le k) (norm_nonneg _)
  have hu_pos : TendstoUniformlyOn
      (fun N z ↦ ∑ k ∈ Finset.range N, a (k : ℤ) * Complex.exp ((k : ℂ) * z))
      (fun z ↦ ∑' k : ℕ, a (k : ℤ) * Complex.exp ((k : ℂ) * z))
      atTop (Metric.closedBall (0 : ℂ) (‖X‖ + 1)) :=
    fun u hu ↦ tendsto_finset_range.eventually (hu_pos_fin u hu)
  have hu_neg_fin : TendstoUniformlyOn
      (fun (t : Finset ℕ) (z : ℂ) ↦
        ∑ k ∈ t, a (-((k : ℤ) + 1)) * Complex.exp (-((k + 1 : ℕ) : ℂ) * z))
      (fun z ↦ ∑' k : ℕ, a (-((k : ℤ) + 1)) * Complex.exp (-((k + 1 : ℕ) : ℂ) * z))
      atTop (Metric.closedBall (0 : ℂ) (‖X‖ + 1)) :=
    tendstoUniformlyOn_tsum
      (hL.summable_norm_mul_zpow_neg_add_one (inv_pos.mpr hB₀) ENNReal.ofReal_lt_top)
      fun k z hz ↦ by
        have hz_norm : ‖z‖ ≤ r₀ := by simpa [r₀] using Metric.mem_closedBall.mp hz
        have hexp_inv_le : ‖(Complex.exp z)⁻¹‖ ≤ B₀ := by
          rw [← Complex.exp_neg, Complex.norm_exp]
          exact Real.exp_le_exp.mpr ((Complex.re_le_norm (-z)).trans (by simpa using hz_norm))
        have hexp_pow2 :
            Complex.exp (-((k + 1 : ℕ) : ℂ) * z) = ((Complex.exp z)⁻¹) ^ (k + 1) := by
          rw [← Complex.exp_neg, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
        have hpow_eq : (B₀⁻¹) ^ (-((k : ℤ) + 1)) = B₀ ^ (k + 1) := by
          rw [← Int.negSucc_eq, zpow_negSucc, inv_pow, inv_inv]
        rw [hexp_pow2, norm_mul, norm_pow, hpow_eq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hexp_inv_le (k + 1))
          (norm_nonneg _)
  have hu_neg : TendstoUniformlyOn
      (fun N z ↦ ∑ k ∈ Finset.range N, a (-((k : ℤ) + 1)) * Complex.exp (-((k + 1 : ℕ) : ℂ) * z))
      (fun z ↦ ∑' k : ℕ, a (-((k : ℤ) + 1)) * Complex.exp (-((k + 1 : ℕ) : ℂ) * z))
      atTop (Metric.closedBall (0 : ℂ) (‖X‖ + 1)) :=
    fun u hu ↦ tendsto_finset_range.eventually (hu_neg_fin u hu)
  have hunif : TendstoUniformlyOn G (f ∘ Complex.exp) atTop
      (Metric.closedBall (0 : ℂ) (‖X‖ + 1)) := by
    refine (hu_pos.add hu_neg).congr_right fun z _ ↦ ?_
    have hw_ann : Complex.exp z ∈ Metric.eball (0 : ℂ) ⊤ \ Metric.closedBall (0 : ℂ) 0 := by
      simp [Complex.exp_ne_zero z]
    have heq := (hL.eq_laurentPosPart_add_laurentNegPart hw_ann).symm
    rw [TauCeti.laurentPosPart_def, TauCeti.laurentNegPart_def] at heq
    have hexp_pow1 (k : ℕ) : Complex.exp ((k : ℂ) * z) = (Complex.exp z - 0) ^ k := by
      rw [sub_zero, ← Complex.exp_natCast_mul]
    have hexp_pow2 (k : ℕ) :
        Complex.exp (-((k + 1 : ℕ) : ℂ) * z) = (Complex.exp z - 0) ^ (-((k : ℤ) + 1)) := by
      rw [sub_zero, ← Complex.exp_intCast_mul]
      congr 1; push_cast; ring
    rw [Pi.add_apply, Function.comp_apply]
    change (∑' k : ℕ, a (k : ℤ) * Complex.exp ((k : ℂ) * z)) +
        (∑' k : ℕ, a (-((k : ℤ) + 1)) * Complex.exp (-((k + 1 : ℕ) : ℂ) * z)) =
      f (Complex.exp z)
    simp_rw [hexp_pow1, hexp_pow2]
    have hpos_eq : (∑' k : ℕ, a (k : ℤ) * (Complex.exp z - 0) ^ k) =
        ∑' k : ℕ, (Complex.exp z - 0) ^ k • TauCeti.circleLaurentCoeff f 0 1 (k : ℤ) :=
      tsum_congr fun k ↦ by rw [smul_eq_mul, mul_comm]
    have hneg_eq :
        (∑' k : ℕ, a (-((k : ℤ) + 1)) * (Complex.exp z - 0) ^ (-((k : ℤ) + 1))) =
        ∑' k : ℕ, (Complex.exp z - 0) ^ (-((k : ℤ) + 1)) •
          TauCeti.circleLaurentCoeff f 0 1 (-((k : ℤ) + 1)) :=
      tsum_congr fun k ↦ by rw [smul_eq_mul, mul_comm]
    rw [hpos_eq, hneg_eq, heq]
  have htend_lhs := Matrix.tendsto_entireEval_of_tendstoUniformlyOn_closedBall
    hG_diff hgf_diff X hunif
  exact tendsto_nhds_unique htend_rhs htend_lhs

/-- Evaluating an integer power `fun z ↦ z ^ m` at `U : (Matrix ι ι ℂ)ˣ` yields
`((U ^ m : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)`. -/
@[simp]
theorem evalUnitMatrix_zpow (m : ℤ) (U : (Matrix ι ι ℂ)ˣ) :
    evalUnitMatrix (fun z ↦ z ^ m) U = ((U ^ m : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
  have hcoeff (k : ℤ) : TauCeti.circleLaurentCoeff (fun z ↦ z ^ m) 0 1 k =
      if k = m then 1 else 0 := by
    simpa [sub_zero, smul_eq_mul, mul_one] using
      TauCeti.circleLaurentCoeff_sub_zpow_smul (1 : ℂ) 0 zero_lt_one m k
  rw [evalUnitMatrix_def]
  simp_rw [hcoeff]
  cases m with
  | ofNat d =>
    simp only [Int.ofNat_eq_natCast]
    have hpos : (∑' k : ℕ, (if (k : ℤ) = (d : ℤ) then (1 : ℂ) else 0) •
        (U : Matrix ι ι ℂ) ^ k) = (U : Matrix ι ι ℂ) ^ d := by
      rw [tsum_eq_single d]
      · simp
      · intro k hk
        have hk' : (k : ℤ) ≠ (d : ℤ) := by omega
        simp [hk']
    have hneg : (∑' k : ℕ, (if (-((k : ℤ) + 1)) = (d : ℤ) then (1 : ℂ) else 0) •
        (↑U⁻¹ : Matrix ι ι ℂ) ^ (k + 1)) = 0 := by
      have h0 (k : ℕ) : ((if (-((k : ℤ) + 1)) = (d : ℤ) then (1 : ℂ) else 0) •
          (↑U⁻¹ : Matrix ι ι ℂ) ^ (k + 1)) = 0 := by
        have hne : (-((k : ℤ) + 1)) ≠ (d : ℤ) := by omega
        simp only [hne, ↓reduceIte, zero_smul]
      simp_rw [h0]
      exact tsum_zero
    rw [hpos, hneg]
    simp
  | negSucc d =>
    have hpos : (∑' k : ℕ, (if (k : ℤ) = Int.negSucc d then (1 : ℂ) else 0) •
        (U : Matrix ι ι ℂ) ^ k) = 0 := by
      have h0 (k : ℕ) : ((if (k : ℤ) = Int.negSucc d then (1 : ℂ) else 0) •
          (U : Matrix ι ι ℂ) ^ k) = 0 := by
        have hne : (k : ℤ) ≠ Int.negSucc d := by omega
        simp only [hne, ↓reduceIte, zero_smul]
      simp_rw [h0]
      exact tsum_zero
    have hneg : (∑' k : ℕ, (if (-((k : ℤ) + 1)) = Int.negSucc d then (1 : ℂ) else 0) •
        (↑U⁻¹ : Matrix ι ι ℂ) ^ (k + 1)) = (↑U⁻¹ : Matrix ι ι ℂ) ^ (d + 1) := by
      rw [tsum_eq_single d]
      · simp [Int.negSucc_eq]
      · intro k hk
        have hk' : (-((k : ℤ) + 1)) ≠ Int.negSucc d := by omega
        simp only [hk', ↓reduceIte, zero_smul]
    rw [hpos, hneg]
    simp

/-- Evaluating `fun z ↦ z⁻¹` at `U : (Matrix ι ι ℂ)ˣ` yields `(↑U⁻¹ : Matrix ι ι ℂ)`. -/
@[simp]
theorem evalUnitMatrix_inv (U : (Matrix ι ι ℂ)ˣ) :
    evalUnitMatrix (fun z ↦ z⁻¹) U = (↑U⁻¹ : Matrix ι ι ℂ) := by
  have hfun : (fun z : ℂ ↦ z⁻¹) = fun z : ℂ ↦ z ^ (-1 : ℤ) := by
    ext z
    rw [zpow_neg_one]
  rw [hfun, evalUnitMatrix_zpow (-1 : ℤ) U, zpow_neg_one]

/-- **Similarity invariance on `(Matrix ι ι ℂ)ˣ`**: for any `f : ℂ → ℂ` complex differentiable on
`ℂ \ {0}` and any `U, P : (Matrix ι ι ℂ)ˣ`,
`evalUnitMatrix f (P⁻¹ * U * P) = ↑P⁻¹ * evalUnitMatrix f U * ↑P`. -/
theorem evalUnitMatrix_conj {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (U P : (Matrix ι ι ℂ)ˣ) :
    evalUnitMatrix f (P⁻¹ * U * P) =
      (↑P⁻¹ : Matrix ι ι ℂ) * evalUnitMatrix f U * (↑P : Matrix ι ι ℂ) := by
  rw [evalUnitMatrix_def, evalUnitMatrix_def, mul_add, add_mul]
  congr 1
  · have hpos := ((summable_evalUnitMatrix_pos hf U).hasSum.mul_left
      (↑P⁻¹ : Matrix ι ι ℂ)).mul_right (↑P : Matrix ι ι ℂ)
    refine (hpos.congr_fun fun k ↦ ?_).tsum_eq
    have hcoe : ((P⁻¹ * U * P : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) =
        (↑P⁻¹ : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) * (↑P : Matrix ι ι ℂ) := by
      simp [Units.val_mul]
    rw [hcoe, units_conj_pow_gl, mul_smul_comm, smul_mul_assoc]
  · have hneg := ((summable_evalUnitMatrix_neg hf U).hasSum.mul_left
      (↑P⁻¹ : Matrix ι ι ℂ)).mul_right (↑P : Matrix ι ι ℂ)
    refine (hneg.congr_fun fun k ↦ ?_).tsum_eq
    have hcoe : (((P⁻¹ * U * P)⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) =
        (↑P⁻¹ : Matrix ι ι ℂ) * (↑U⁻¹ : Matrix ι ι ℂ) * (↑P : Matrix ι ι ℂ) := by
      simp [mul_inv_rev, Units.val_mul, mul_assoc]
    rw [hcoe, units_conj_pow_gl, mul_smul_comm, smul_mul_assoc]

/-- Additivity of `Complex.evalUnitMatrix` for functions holomorphic on `ℂ \ {0}`. -/
theorem evalUnitMatrix_add {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (hg : DifferentiableOn ℂ g {0}ᶜ) (U : (Matrix ι ι ℂ)ˣ) :
    evalUnitMatrix (f + g) U = evalUnitMatrix f U + evalUnitMatrix g U := by
  have hsp : Metric.sphere (0 : ℂ) 1 ⊆ ({0} : Set ℂ)ᶜ := by
    intro z hz hz0; subst hz0; simp at hz
  have hf_int : CircleIntegrable f 0 1 :=
    (hf.continuousOn.mono hsp).circleIntegrable zero_le_one
  have hg_int : CircleIntegrable g 0 1 :=
    (hg.continuousOn.mono hsp).circleIntegrable zero_le_one
  have hcoeff (k : ℤ) : TauCeti.circleLaurentCoeff (f + g) 0 1 k =
      TauCeti.circleLaurentCoeff f 0 1 k + TauCeti.circleLaurentCoeff g 0 1 k :=
    TauCeti.circleLaurentCoeff_add hf_int hg_int k
  rw [evalUnitMatrix_def, evalUnitMatrix_def, evalUnitMatrix_def, add_add_add_comm,
    ← (summable_evalUnitMatrix_pos hf U).tsum_add (summable_evalUnitMatrix_pos hg U),
    ← (summable_evalUnitMatrix_neg hf U).tsum_add (summable_evalUnitMatrix_neg hg U)]
  simp_rw [hcoeff, add_smul]

/-- Scalar multiplication under `Complex.evalUnitMatrix` for functions holomorphic on `ℂ \ {0}`. -/
theorem evalUnitMatrix_smul (c : ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (U : (Matrix ι ι ℂ)ˣ) :
    evalUnitMatrix (c • f) U = c • evalUnitMatrix f U := by
  have hcf : c • f = fun z ↦ c * f z := funext fun z ↦ smul_eq_mul c (f z)
  have hcoeff (k : ℤ) : TauCeti.circleLaurentCoeff (c • f) 0 1 k =
      c * TauCeti.circleLaurentCoeff f 0 1 k := by
    rw [hcf]
    exact TauCeti.circleLaurentCoeff_smul c f 0 1 k
  rw [evalUnitMatrix_def, evalUnitMatrix_def, smul_add,
    ← (summable_evalUnitMatrix_pos hf U).tsum_const_smul c,
    ← (summable_evalUnitMatrix_neg hf U).tsum_const_smul c]
  simp_rw [hcoeff, smul_smul]

end EvalUnitMatrix

end Complex
