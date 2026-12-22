module

public import PaperLib.Probability.Concentration.TalagrandCorollaries
public import PaperLib.Probability.RandomMatrix.BipartiteWalkBounds
public import PaperLib.Probability.RandomMatrix.Hermitization

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Operator-Norm Concentration and Sparsification for Bounded-Entry Random Matrices

This module proves non-asymptotic expectation, median, and Gaussian-type tail bounds for the
Euclidean (`ℓ²`) operator norm of rectangular real random matrices with mutually independent,
centered, bounded entries — formalizing Achlioptas and McSherry's operator-norm concentration
theorem and unbiased Poisson entrywise matrix sparsification under standard Lean axioms.

The proof combines parity-aware bipartite closed-walk expansions of `((W * Wᵀ) ^ l).trace`
(`ProbabilityTheory.trace_mul_transpose_pow_eq_sum_rectWalks`,
`ProbabilityTheory.card_validRectWalks_of_v_e_le`), Popoviciu's variance bound, Markov control of
every median `M` of `‖R‖`, and Talagrand's one-sided convex-Lipschitz upper-tail inequality
(`ProbabilityTheory.talagrand_convex_lipschitz_upper_tail_le`).

## Main declarations

* `ProbabilityTheory.l2_opNorm_pow_two_mul_le_trace_mul_transpose_pow`: `‖A‖ ^ (2 * k) ≤
  ((A * Aᵀ) ^ k).trace` for rectangular real matrices.
* `ProbabilityTheory.isCenteredBoundedMatrix`,
  `ProbabilityTheory.isCenteredBoundedMatrix_min_half`: centered bounded entry laws and Popoviciu
  `min σ (D / 2)` variance refinement.
* `ProbabilityTheory.achlioptas_mcsherry_median_le`,
  `ProbabilityTheory.achlioptas_mcsherry_opNorm_tail`,
  `ProbabilityTheory.achlioptas_mcsherry_opNorm_tail_strict`,
  `ProbabilityTheory.achlioptas_mcsherry_opNorm_tail_lt`: median and non-asymptotic tail bounds.
* `ProbabilityTheory.poissonSparsification_opNorm_tail`,
  `ProbabilityTheory.poissonSparsification_opNorm_tail_strict`,
  `ProbabilityTheory.poissonSparsification_opNorm_tail_lt`: unbiased Poisson sparsification.
* `ProbabilityTheory.achlioptas_mcsherry_frob_median_le`,
  `ProbabilityTheory.achlioptas_mcsherry_sharpness_uncentered`: Frobenius base bound and centering
  sharpness witness.

## References

* Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng, *Sampling-Based Methods for Multi-Block
  Optimization Problems over Transport Polytopes*, arXiv:2306.16763 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-! ### Deterministic Gram-Trace Operator-Norm Bound -/

section GramTraceBound

private lemma l2_opNorm_transpose_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  simp

/-- For any real `m × n` matrix `A` and `k ≥ 1`, `‖A‖ ^ (2 * k) ≤ ((A * Aᵀ) ^ k).trace`. -/
theorem l2_opNorm_pow_two_mul_le_trace_mul_transpose_pow {m n k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ (2 * k) ≤ ((A * Aᵀ) ^ k).trace := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton (Matrix (Fin 0) (Fin n) ℝ) := inferInstance
    rw [Subsingleton.elim A 0, norm_zero, zero_pow (by omega)]
    have : Subsingleton (Matrix (Fin 0) (Fin 0) ℝ) := inferInstance
    rw [Subsingleton.elim ((0 * (0 : Matrix (Fin 0) (Fin n) ℝ)ᵀ) ^ k) 0, Matrix.trace_zero]
  · let G : Matrix (Fin m) (Fin m) ℝ := A * Aᵀ
    have hG_psd : G.PosSemidef := by
      simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose A
    have hnorm_G : ‖G‖ = ‖A‖ ^ 2 := by
      have h1 := Matrix.l2_opNorm_conjTranspose_mul_self Aᵀ
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        l2_opNorm_transpose_eq] at h1
      simpa [G, sq] using h1
    have hpow_G : ‖A‖ ^ (2 * k) = ‖G‖ ^ k := by rw [pow_mul, ← hnorm_G]
    have htr : (G ^ k).trace = ∑ i : Fin m, (hG_psd.isHermitian.eigenvalues i) ^ k := by
      have hpow_spec : G ^ k =
          (hG_psd.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
          Matrix.diagonal (hG_psd.isHermitian.eigenvalues ^ k) *
          star (hG_psd.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) := by
        have hst := congrArg (· ^ k) hG_psd.isHermitian.spectral_theorem
        rw [← map_pow, Unitary.conjStarAlgAut_apply, Matrix.diagonal_pow] at hst
        simpa [RCLike.ofReal_real_eq_id, Function.comp_id] using hst
      rw [hpow_spec, Matrix.trace_mul_cycle,
        Unitary.star_mul_self_of_mem hG_psd.isHermitian.eigenvectorUnitary.property, Matrix.one_mul,
        Matrix.trace_diagonal]
      simp only [Pi.pow_apply]
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [hpow_G, htr, Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hG_psd.isHermitian]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun i ↦ ‖hG_psd.isHermitian.eigenvalues i‖) Finset.univ_nonempty
    have hnorm_le : ‖hG_psd.isHermitian.eigenvalues‖ ≤ hG_psd.isHermitian.eigenvalues i₀ := by
      refine (pi_norm_le_iff_of_nonneg (hG_psd.eigenvalues_nonneg i₀)).2 fun i ↦ ?_
      exact (hi₀ i (Finset.mem_univ i)).trans_eq
        (Real.norm_of_nonneg (hG_psd.eigenvalues_nonneg i₀))
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le k).trans
      (Finset.single_le_sum (fun i _ ↦ pow_nonneg (hG_psd.eigenvalues_nonneg i) k)
        (Finset.mem_univ i₀))

end GramTraceBound

/-! ### Centered Bounded Entry Distributions and Popoviciu's Variance Refinement -/

section CenteredBoundedEntries

/-- Predicate that `μ : Fin m × Fin n → Measure ℝ` consists of centered entry laws supported a.e.
in `[a p, b p]` with second moment `≤ σ ^ 2` and interval width `b p - a p ≤ D`. -/
def isCenteredBoundedMatrix {m n : ℕ} (μ : Fin m × Fin n → Measure ℝ)
    (a b : Fin m × Fin n → ℝ) (σ D : ℝ) : Prop :=
  (∀ p, ∀ᵐ x ∂μ p, x ∈ Set.Icc (a p) (b p)) ∧ (∀ p, ∫ x, x ∂μ p = 0) ∧
    (∀ p, ∫ x, x ^ 2 ∂μ p ≤ σ ^ 2) ∧ (∀ p, b p - a p ≤ D)

/-- Definitional unfolding of `isCenteredBoundedMatrix`. -/
theorem isCenteredBoundedMatrix_def {m n : ℕ} (μ : Fin m × Fin n → Measure ℝ)
    (a b : Fin m × Fin n → ℝ) (σ D : ℝ) :
    isCenteredBoundedMatrix μ a b σ D ↔
      (∀ p, ∀ᵐ x ∂μ p, x ∈ Set.Icc (a p) (b p)) ∧ (∀ p, ∫ x, x ∂μ p = 0) ∧
        (∀ p, ∫ x, x ^ 2 ∂μ p ≤ σ ^ 2) ∧ (∀ p, b p - a p ≤ D) := Iff.rfl

/-- Characterization of `isCenteredBoundedMatrix`. -/
theorem isCenteredBoundedMatrix_iff {m n : ℕ} (μ : Fin m × Fin n → Measure ℝ)
    (a b : Fin m × Fin n → ℝ) (σ D : ℝ) :
    isCenteredBoundedMatrix μ a b σ D ↔
      (∀ p, ∀ᵐ x ∂μ p, x ∈ Set.Icc (a p) (b p)) ∧ (∀ p, ∫ x, x ∂μ p = 0) ∧
        (∀ p, ∫ x, x ^ 2 ∂μ p ≤ σ ^ 2) ∧ (∀ p, b p - a p ≤ D) := Iff.rfl

private lemma centered_interval_bounds {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {α β D : ℝ} (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc α β) (hmean : ∫ x, x ∂ν = 0)
    (hdiam : β - α ≤ D) : α ≤ 0 ∧ 0 ≤ β ∧ 0 ≤ D ∧ (∀ᵐ x ∂ν, |x| ≤ D) := by
  obtain ⟨x₀, hx₀⟩ := hsupp.exists
  have hD0 : 0 ≤ D := (sub_nonneg.mpr (hx₀.1.trans hx₀.2)).trans hdiam
  have hint_id : Integrable (fun x : ℝ ↦ x) ν :=
    Integrable.of_bound aestronglyMeasurable_id (max |α| |β|) (hsupp.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le α, le_max_left |α| |β|, hx.1],
        by linarith [le_abs_self β, le_max_right |α| |β|, hx.2]⟩)
  have hα0 : α ≤ 0 := by
    simpa [integral_const, probReal_univ, hmean] using
      integral_mono_ae (integrable_const α) hint_id (hsupp.mono fun _ hx ↦ hx.1)
  have hβ0 : 0 ≤ β := by
    simpa [integral_const, probReal_univ, hmean] using
      integral_mono_ae hint_id (integrable_const β) (hsupp.mono fun _ hx ↦ hx.2)
  exact ⟨hα0, hβ0, hD0, hsupp.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

private lemma integrable_pow_of_ae_abs_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {D : ℝ} (hab : ∀ᵐ x ∂ν, |x| ≤ D) (t : ℕ) : Integrable (fun x : ℝ ↦ x ^ t) ν :=
  Integrable.of_bound (aestronglyMeasurable_id.pow t) (D ^ t) (hab.mono fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx t)

private lemma abs_integral_pow_le_of_centered_bounded {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {α β σ D : ℝ} (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc α β) (hmean : ∫ x, x ∂ν = 0)
    (hvar : ∫ x, x ^ 2 ∂ν ≤ σ ^ 2) (hdiam : β - α ≤ D) {t : ℕ} (ht : 2 ≤ t) :
    |∫ x, x ^ t ∂ν| ≤ σ ^ 2 * D ^ (t - 2) := by
  obtain ⟨_, _, hD0, hab⟩ := centered_interval_bounds hsupp hmean hdiam
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν := integrable_pow_of_ae_abs_le hab 2
  calc |∫ x, x ^ t ∂ν| ≤ ∫ x, |x ^ t| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ x, D ^ (t - 2) * x ^ 2 ∂ν := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (hint2.const_mul _) (hab.mono fun x hx ↦ ?_)
        dsimp only; rw [abs_pow, show t = (t - 2) + 2 by omega, pow_add, sq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx _) (sq_nonneg x)
    _ = D ^ (t - 2) * ∫ x, x ^ 2 ∂ν := integral_const_mul _ _
    _ ≤ D ^ (t - 2) * σ ^ 2 := mul_le_mul_of_nonneg_left hvar (pow_nonneg hD0 _)
    _ = σ ^ 2 * D ^ (t - 2) := mul_comm _ _

/-- **Popoviciu's variance refinement**: any centered probability distribution supported in
`[a p, b p]` of length `≤ D` has variance `≤ (D / 2) ^ 2`, refining `σ` to `min σ (D / 2)`. -/
theorem isCenteredBoundedMatrix_min_half {m n : ℕ} {μ : Fin m × Fin n → Measure ℝ}
    [∀ p, IsProbabilityMeasure (μ p)] {a b : Fin m × Fin n → ℝ} {σ D : ℝ}
    (hM : isCenteredBoundedMatrix μ a b σ D) :
    isCenteredBoundedMatrix μ a b (min σ (D / 2)) D := by
  obtain ⟨hsupp, hmean, hvar, hdiam⟩ := hM
  refine ⟨hsupp, hmean, fun p ↦ ?_, hdiam⟩
  obtain ⟨_, _, _, hab⟩ := centered_interval_bounds (hsupp p) (hmean p) (hdiam p)
  let c : ℝ := (a p + b p) / 2
  have hint1 : Integrable (fun x ↦ x) (μ p) := by simpa using integrable_pow_of_ae_abs_le hab 1
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (μ p) := integrable_pow_of_ae_abs_le hab 2
  have hint_sub : Integrable (fun x : ℝ ↦ x ^ 2 - (2 * c) * x) (μ p) :=
    hint2.sub (hint1.const_mul (2 * c))
  have hint_shift : Integrable (fun x : ℝ ↦ (x - c) ^ 2) (μ p) :=
    (hint_sub.add (integrable_const (c ^ 2))).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.add_apply]; ring)
  have hpop : ∫ x, x ^ 2 ∂(μ p) ≤ (D / 2) ^ 2 := by
    have hshift : ∫ x, (x - c) ^ 2 ∂(μ p) = ∫ x, x ^ 2 ∂(μ p) + c ^ 2 := by
      rw [show (fun x : ℝ ↦ (x - c) ^ 2) = fun x ↦ (x ^ 2 - (2 * c) * x) + c ^ 2 from
          funext fun _ ↦ by ring,
        integral_add hint_sub (integrable_const (c ^ 2)),
        integral_sub hint2 (hint1.const_mul (2 * c)), integral_const_mul, hmean p, mul_zero,
        sub_zero, integral_const, probReal_univ, one_smul]
    have hle : ∫ x, (x - c) ^ 2 ∂(μ p) ≤ ∫ _x, (D / 2) ^ 2 ∂(μ p) :=
      integral_mono_ae hint_shift (integrable_const _) ((hsupp p).mono fun x hx ↦ by
        have habs : |x - c| ≤ D / 2 := abs_le.mpr
          ⟨by dsimp only [c]; linarith [hx.1, hdiam p],
           by dsimp only [c]; linarith [hx.2, hdiam p]⟩
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2)
    rw [integral_const, probReal_univ, one_smul] at hle; linarith [sq_nonneg c]
  rcases le_total σ (D / 2) with hle | hge
  · rw [min_eq_left hle]; exact hvar p
  · rw [min_eq_right hge]; exact hpop

end CenteredBoundedEntries

/-! ### Combinatorial Estimates on Walk Completion Counts -/

section CombinatorialEstimates

private lemma choose_two_mul_sub_one_le {l j : ℕ} (hl : 1 ≤ l) (hj : j < l) :
    (2 * l - 1).choose j ≤ 4 ^ (l - 1) := by
  let N : ℕ := 2 * l - 1
  have hsub : ({j, N - j} : Finset ℕ) ⊆ Finset.range (N + 1) := fun u hu ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [Finset.mem_range]; rcases hu with rfl | rfl <;> omega
  have hsum : 2 * N.choose j ≤ 2 ^ N :=
    calc 2 * N.choose j
        = N.choose j + N.choose (N - j) := by rw [Nat.choose_symm (by omega)]; ring
      _ = ∑ u ∈ ({j, N - j} : Finset ℕ), N.choose u := (Finset.sum_pair (by omega)).symm
      _ ≤ ∑ u ∈ Finset.range (N + 1), N.choose u := Finset.sum_le_sum_of_subset hsub
      _ = 2 ^ N := Nat.sum_range_choose N
  have hpow : 2 ^ N = 2 * 4 ^ (l - 1) := by
    rw [show N = 2 * (l - 1) + 1 by omega, pow_succ, mul_comm, pow_mul]; norm_num
  dsimp only [N] at hsum hpow; omega

private lemma choose_mul_factorial_le_pow : ∀ r N : ℕ, N.choose r * r.factorial ≤ N ^ r
  | 0, _ => by simp
  | r + 1, 0 => by simp
  | r + 1, N + 1 => by
    rw [Nat.factorial_succ, ← mul_assoc,
      show (N + 1).choose (r + 1) * (r + 1) = (N + 1) * N.choose r from
        (Nat.add_one_mul_choose_eq N r).symm, mul_assoc, pow_succ']
    exact Nat.mul_le_mul_left (N + 1)
      ((choose_mul_factorial_le_pow r N).trans (Nat.pow_le_pow_left (Nat.le_succ N) r))

private lemma walkCompletionBound_tree_le (l r : ℕ) :
    (walkCompletionBound l r r : ℝ) ≤ (l : ℝ) ^ (2 * r) / (r.factorial : ℝ) := by
  rw [walkCompletionBound_self]
  by_cases hrl : r ≤ l
  · have hprod : (l + r) * (l - r) ≤ l ^ 2 := by zify [hrl]; nlinarith
    have hnat : ((l + r).choose r * (l - r) ^ r) * r.factorial ≤ l ^ (2 * r) :=
      calc ((l + r).choose r * (l - r) ^ r) * r.factorial
          = ((l + r).choose r * r.factorial) * (l - r) ^ r := by ring
        _ ≤ (l + r) ^ r * (l - r) ^ r :=
            Nat.mul_le_mul_right _ (choose_mul_factorial_le_pow r (l + r))
        _ = ((l + r) * (l - r)) ^ r := (Nat.mul_pow _ _ _).symm
        _ ≤ (l ^ 2) ^ r := Nat.pow_le_pow_left hprod r
        _ = l ^ (2 * r) := (Nat.pow_mul l 2 r).symm
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))]
    exact_mod_cast hnat
  · rw [show l - r = 0 by omega, zero_pow (by omega : r ≠ 0), mul_zero, Nat.cast_zero]; positivity

private lemma walkCompletionBound_nontree_le {l q r : ℕ} (hl : 2 ≤ l) (hq1 : 1 ≤ q)
    (hrq : r < q) :
    (walkCompletionBound l q r : ℝ) ≤ (2 : ℝ) ^ (l + q) * ((l - 1 : ℕ) : ℝ) ^ (4 * q) := by
  have hnat : walkCompletionBound l q r ≤ 2 ^ (l + q) * (l - 1) ^ (4 * q) := by
    rw [walkCompletionBound_def]; simp only [show q ≠ r by omega, ↓reduceIte]
    calc ∑ f ∈ Finset.range (min (l + q) (3 * q + r) + 1),
            (l + q).choose f * (l + 1 - q - 1) ^ f
        ≤ ∑ f ∈ Finset.range (min (l + q) (3 * q + r) + 1),
            (l + q).choose f * (l - 1) ^ (4 * q) :=
          Finset.sum_le_sum fun f hf ↦ Nat.mul_le_mul_left _ <|
            (Nat.pow_le_pow_left (by omega) f).trans
              (Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hf; omega))
      _ = (∑ f ∈ Finset.range (min (l + q) (3 * q + r) + 1), (l + q).choose f) *
            (l - 1) ^ (4 * q) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ f ∈ Finset.range (l + q + 1), (l + q).choose f) * (l - 1) ^ (4 * q) :=
          Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset fun f hf ↦
            Finset.mem_range.mpr (by have := Finset.mem_range.mp hf; omega))
      _ = 2 ^ (l + q) * (l - 1) ^ (4 * q) := by rw [Nat.sum_range_choose]
  exact_mod_cast hnat

private lemma sum_pow_le_one_add_pow {x : ℝ} (hx : 0 ≤ x) :
    ∀ q : ℕ, ∑ r ∈ Finset.range q, x ^ r ≤ (1 + x) ^ q
  | 0 => by simp
  | 1 => by simp [hx]
  | q + 2 => by
    rw [Finset.sum_range_succ, pow_succ (1 + x) (q + 1), mul_add, mul_one]
    have hterm : x ^ (q + 1) ≤ (1 + x) ^ (q + 1) * x := by
      rw [pow_succ x q]; refine mul_le_mul_of_nonneg_right ?_ hx
      exact (pow_le_pow_left₀ hx (by linarith) q).trans
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ q))
    linarith [sum_pow_le_one_add_pow hx (q + 1)]

private lemma exp_le_two_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-x) :=
    (by linarith : (1 / 2 : ℝ) ≤ -x + 1).trans (Real.add_one_le_exp (-x))
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos x]

private lemma thirty_two_mul_pow_four_le_pow : ∀ k : ℕ, 2 ≤ k → 32 * k ^ 4 ≤ 32 ^ k :=
  Nat.le_induction (by norm_num) fun k hk ih ↦ by
    have hstep : (k + 1) ^ 4 ≤ 32 * k ^ 4 :=
      calc (k + 1) ^ 4 ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        _ = 16 * k ^ 4 := by ring
        _ ≤ 32 * k ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
    exact (Nat.mul_le_mul_left 32 hstep).trans
      ((Nat.mul_le_mul_left 32 ih).trans_eq (by ring))

end CombinatorialEstimates

/-! ### Even Operator-Norm Moments and Median Bounds -/

section MomentBounds

private lemma continuous_of_euclid_lipschitz' {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    Continuous f := by
  let e := EuclideanSpace.equiv ι ℝ
  have hlip : LipschitzWith (Real.toNNReal L) (f ∘ e) := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [Function.comp_apply, Function.comp_apply, Real.dist_eq, Real.coe_toNNReal _ hL,
      dist_eq_norm, EuclideanSpace.norm_eq]
    exact (hf (e u) (e v)).trans_eq
      (by congr 2; exact Finset.sum_congr rfl fun i _ ↦ by simp [e, Real.norm_eq_abs, sq_abs])
  simpa [Function.comp_def] using hlip.continuous.comp e.symm.continuous

private lemma matrix_opNorm_convex_lipschitz_meas' {m n : ℕ} (a b : Fin m × Fin n → ℝ) :
    Continuous (fun x : Fin m × Fin n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖) ∧
    Measurable (fun x : Fin m × Fin n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖) ∧
    ConvexOn ℝ (Set.univ.pi fun p ↦ Set.Icc (a p) (b p))
      (fun x : Fin m × Fin n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖) ∧
    (∀ x y : Fin m × Fin n → ℝ,
      |‖Matrix.of fun i j ↦ x (i, j)‖ - ‖Matrix.of fun i j ↦ y (i, j)‖| ≤
        1 * Real.sqrt (∑ p : Fin m × Fin n, (x p - y p) ^ 2)) := by
  have hlip : ∀ x y : Fin m × Fin n → ℝ,
      |‖Matrix.of fun i j ↦ x (i, j)‖ - ‖Matrix.of fun i j ↦ y (i, j)‖| ≤
        1 * Real.sqrt (∑ p : Fin m × Fin n, (x p - y p) ^ 2) := fun x y ↦ by
    rw [one_mul, Fintype.sum_prod_type]
    exact abs_l2_opNorm_sub_le_sqrt_sum_sq (Matrix.of fun i j ↦ x (i, j))
      (Matrix.of fun i j ↦ y (i, j))
  have hcont := continuous_of_euclid_lipschitz' zero_le_one hlip
  refine ⟨hcont, hcont.measurable, ⟨convex_pi fun _ _ ↦ convex_Icc _ _,
    fun x _ y _ t u ht hu htu ↦ ?_⟩, hlip⟩
  dsimp only
  rw [show (Matrix.of fun i j ↦ (t • x + u • y) (i, j)) =
    t • (Matrix.of fun i j ↦ x (i, j)) + u • (Matrix.of fun i j ↦ y (i, j)) by ext i j; simp]
  exact convexOn_l2_opNorm_matrix.2 trivial trivial ht hu htu

private lemma l2_opNorm_eq_zero_of_dim_zero {m n : ℕ} (h : m = 0 ∨ n = 0)
    (A : Matrix (Fin m) (Fin n) ℝ) : ‖A‖ = 0 := by
  rcases h with rfl | rfl
  · have : Subsingleton (Matrix (Fin 0) (Fin n) ℝ) := inferInstance
    rw [Subsingleton.elim A 0, norm_zero]
  · rw [← l2_opNorm_transpose_eq]
    have : Subsingleton (Matrix (Fin 0) (Fin m) ℝ) := inferInstance
    rw [Subsingleton.elim Aᵀ 0, norm_zero]

private lemma markov_median_le_of_even_moment {m n l : ℕ} (hl : 1 ≤ l)
    {μ : Fin m × Fin n → Measure ℝ}
    {M B : ℝ} (hM_pos : 0 < M) (hB_nn : 0 ≤ B)
    (hint : Integrable (fun x : Fin m × Fin n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖ ^ (2 * l))
      (Measure.pi μ))
    (hmom : ∫ x : Fin m × Fin n → ℝ, ‖Matrix.of fun i j ↦ x (i, j)‖ ^ (2 * l) ∂(Measure.pi μ) ≤
      (1 / 2) * B ^ (2 * l))
    (hmed : 1 / 2 ≤ (Measure.pi μ).real
      {x : Fin m × Fin n → ℝ | M ≤ ‖Matrix.of fun i j ↦ x (i, j)‖}) : M ≤ B := by
  set P := Measure.pi μ
  set f : (Fin m × Fin n → ℝ) → ℝ := fun x ↦ ‖Matrix.of fun i j ↦ x (i, j)‖
  set E : Set (Fin m × Fin n → ℝ) := {x | M ≤ f x}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (matrix_opNorm_convex_lipschitz_meas' 0 0).2.1
  have hind_le : M ^ (2 * l) * P.real E ≤ ∫ x, f x ^ (2 * l) ∂P := by
    rw [show M ^ (2 * l) * P.real E = ∫ x, E.indicator (fun _ ↦ M ^ (2 * l)) x ∂P by
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm]]
    refine integral_mono_of_nonneg
      (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x) hint
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]; exact pow_le_pow_left₀ hM_pos.le hx (2 * l)
    · rw [Set.indicator_of_notMem hx]; positivity
  have h1 : (1 / 2 : ℝ) * M ^ (2 * l) ≤ M ^ (2 * l) * P.real E := by
    nlinarith [pow_pos hM_pos (2 * l)]
  exact le_of_pow_le_pow_left₀ (by omega : 2 * l ≠ 0) hB_nn (by linarith)

private lemma integral_opNorm_sq_le {m n : ℕ} {μ : Fin m × Fin n → Measure ℝ}
    [∀ p, IsProbabilityMeasure (μ p)] {a b : Fin m × Fin n → ℝ} {σ D : ℝ}
    (hM : isCenteredBoundedMatrix μ a b σ D) :
    Integrable (fun x : Fin m × Fin n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖ ^ 2) (Measure.pi μ) ∧
      ∫ x : Fin m × Fin n → ℝ, ‖Matrix.of fun i j ↦ x (i, j)‖ ^ 2 ∂(Measure.pi μ) ≤
        (m : ℝ) * (n : ℝ) * σ ^ 2 := by
  obtain ⟨hsupp, hmean, hvar, hdiam⟩ := hM
  set P := Measure.pi μ
  set f : (Fin m × Fin n → ℝ) → ℝ := fun x ↦ ‖Matrix.of fun i j ↦ x (i, j)‖ ^ 2
  have hcoord_int : ∀ p : Fin m × Fin n,
      Integrable (fun x : Fin m × Fin n → ℝ ↦ (x p) ^ 2) P := fun p ↦ by
    obtain ⟨_, _, _, hab⟩ := centered_interval_bounds (hsupp p) (hmean p) (hdiam p)
    exact (measurePreserving_eval μ p).integrable_comp_of_integrable
      (integrable_pow_of_ae_abs_le hab 2)
  have hsum_int : Integrable (fun x : Fin m × Fin n → ℝ ↦ ∑ p : Fin m × Fin n, (x p) ^ 2) P :=
    integrable_finsetSum _ fun p _ ↦ hcoord_int p
  have hle_sum : ∀ x : Fin m × Fin n → ℝ, f x ≤ ∑ p : Fin m × Fin n, (x p) ^ 2 := fun x ↦ by
    have h1 := l2_opNorm_pow_two_mul_le_trace_mul_transpose_pow (le_rfl : 1 ≤ 1)
      (Matrix.of fun i j ↦ x (i, j))
    simpa [f, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, sq] using h1
  have hf_int : Integrable f P := Integrable.mono' hsum_int
    (((matrix_opNorm_convex_lipschitz_meas' a b).1).pow 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle_sum x)
  refine ⟨hf_int, ?_⟩
  calc ∫ x, f x ∂P
      ≤ ∫ x, (∑ p : Fin m × Fin n, (x p) ^ 2) ∂P := integral_mono hf_int hsum_int hle_sum
    _ = ∑ p : Fin m × Fin n, ∫ x, (x p) ^ 2 ∂P := integral_finsetSum _ fun p _ ↦ hcoord_int p
    _ = ∑ p : Fin m × Fin n, ∫ z, z ^ 2 ∂(μ p) :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [← (measurePreserving_eval μ p).map_eq,
            integral_map (measurePreserving_eval μ p).measurable.aemeasurable
              ((continuous_pow 2).measurable.aestronglyMeasurable)]
    _ ≤ ∑ _p : Fin m × Fin n, σ ^ 2 := Finset.sum_le_sum fun p _ ↦ hvar p
    _ = (m : ℝ) * (n : ℝ) * σ ^ 2 := by simp [Finset.sum_const, Fintype.card_prod, mul_assoc]

/-- **Base-case Frobenius median bound**: for arbitrary dimensions `m, n : ℕ` and any independent
centered bounded random matrix (`isCenteredBoundedMatrix μ a b σ D` with `0 ≤ σ`), every median
level `M` satisfying `1 / 2 ≤ (Measure.pi μ).real {x | M ≤ ‖Matrix.of (fun i j ↦ x (i, j))‖}`
obeys `M ≤ √(2 * m * n) * σ`. -/
theorem achlioptas_mcsherry_frob_median_le {m n : ℕ}
    {μ : Fin m × Fin n → Measure ℝ} [∀ p, IsProbabilityMeasure (μ p)]
    {a b : Fin m × Fin n → ℝ} {σ D M : ℝ} (hσ : 0 ≤ σ)
    (hM_mat : isCenteredBoundedMatrix μ a b σ D)
    (hmed : 1 / 2 ≤ (Measure.pi μ).real
      {x : Fin m × Fin n → ℝ | M ≤ ‖Matrix.of fun i j ↦ x (i, j)‖}) :
    M ≤ Real.sqrt (2 * (m : ℝ) * (n : ℝ)) * σ := by
  by_cases hM_pos : 0 < M
  · obtain ⟨hint, hmom⟩ := integral_opNorm_sq_le hM_mat
    set B : ℝ := Real.sqrt (2 * (m : ℝ) * (n : ℝ)) * σ
    have hBsq : (1 / 2 : ℝ) * B ^ 2 = (m : ℝ) * (n : ℝ) * σ ^ 2 := by
      simp only [B, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (m : ℝ) * (n : ℝ))]; ring
    exact markov_median_le_of_even_moment le_rfl hM_pos (by positivity) (by simpa using hint)
      (hmom.trans_eq hBsq.symm) hmed
  · exact (not_lt.mp hM_pos).trans (by positivity)

private lemma integral_opNorm_pow_le_of_le {p n l : ℕ} (hl : 1 ≤ l) (hpn : p ≤ n)
    {μ : Fin p × Fin n → Measure ℝ} [∀ q, IsProbabilityMeasure (μ q)]
    {a b : Fin p × Fin n → ℝ} {σ D : ℝ} (hσ : 0 ≤ σ) (hD : 0 ≤ D)
    (hM : isCenteredBoundedMatrix μ a b σ D) :
    Integrable (fun x : Fin p × Fin n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖ ^ (2 * l))
      (Measure.pi μ) ∧
    ∫ x : Fin p × Fin n → ℝ, ‖Matrix.of fun i j ↦ x (i, j)‖ ^ (2 * l) ∂(Measure.pi μ) ≤
      ∑ q ∈ Finset.range l, ∑ r ∈ Finset.range (q + 1),
        ((2 * l - 1).choose (l - 1 - q) : ℝ) * (((p + n : ℝ) / 2) ^ (l + 1 - q)) *
          (walkCompletionBound l q r : ℝ) * σ ^ (2 * l - 2 * r) * D ^ (2 * r) := by
  obtain ⟨hsupp, hmean, hvar, hdiam⟩ := hM
  set P := Measure.pi μ; have hl_pos : 0 < l := hl
  let mult (ij : (Fin l → Fin p) × (Fin l → Fin n)) (u : Fin p × Fin n) : ℕ :=
    (Finset.univ.filter (fun s : Fin (2 * l) ↦ rectWalkEdge hl_pos ij s = u)).card
  have hprod_eq : ∀ (ij : (Fin l → Fin p) × (Fin l → Fin n)) (x : Fin p × Fin n → ℝ),
      (∏ s : Fin (2 * l), x (rectWalkEdge hl_pos ij s)) =
        ∏ u : Fin p × Fin n, (x u) ^ (mult ij u) := fun ij x ↦ by
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := rectWalkEdge hl_pos ij) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.prod_congr rfl fun u _ ↦ (Finset.prod_congr rfl fun s hs ↦ by
      rw [(Finset.mem_filter.mp hs).2]).trans (by simp [mult])
  have hwalk_int : ∀ ij : (Fin l → Fin p) × (Fin l → Fin n),
      Integrable (fun x : Fin p × Fin n → ℝ ↦
        ∏ s : Fin (2 * l), x (rectWalkEdge hl_pos ij s)) P := fun ij ↦ by
    simp_rw [hprod_eq ij]; refine Integrable.fintype_prod fun u ↦ ?_
    obtain ⟨_, _, _, hab⟩ := centered_interval_bounds (hsupp u) (hmean u) (hdiam u)
    exact integrable_pow_of_ae_abs_le hab (mult ij u)
  have hwalk_exp : ∀ ij : (Fin l → Fin p) × (Fin l → Fin n),
      ∫ x : Fin p × Fin n → ℝ, (∏ s : Fin (2 * l), x (rectWalkEdge hl_pos ij s)) ∂P =
        ∏ u : Fin p × Fin n, ∫ z, z ^ (mult ij u) ∂(μ u) := fun ij ↦ by
    simp_rw [hprod_eq ij]; exact integral_fintype_prod_eq_prod fun u (z : ℝ) ↦ z ^ (mult ij u)
  set f : (Fin p × Fin n → ℝ) → ℝ := fun x ↦ ‖Matrix.of fun i j ↦ x (i, j)‖ ^ (2 * l)
  set trF : (Fin p × Fin n → ℝ) → ℝ :=
    fun x ↦ (((Matrix.of fun i j ↦ x (i, j)) * (Matrix.of fun i j ↦ x (i, j))ᵀ) ^ l).trace
  have htr_eq : ∀ x, trF x = ∑ ij : (Fin l → Fin p) × (Fin l → Fin n),
      ∏ s : Fin (2 * l), x (rectWalkEdge hl_pos ij s) := fun x ↦ by
    simpa [trF] using
      trace_mul_transpose_pow_eq_sum_rectWalks hl_pos (Matrix.of fun i j ↦ x (i, j))
  have htr_int : Integrable trF P := by
    rw [funext htr_eq]; exact integrable_finsetSum _ fun ij _ ↦ hwalk_int ij
  have hf_le_tr : ∀ x, f x ≤ trF x := fun x ↦
    l2_opNorm_pow_two_mul_le_trace_mul_transpose_pow hl (Matrix.of fun i j ↦ x (i, j))
  have hf_int : Integrable f P := Integrable.mono' htr_int
    (((matrix_opNorm_convex_lipschitz_meas' a b).1).pow (2 * l)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hf_le_tr x)
  refine ⟨hf_int, ?_⟩
  have hinvalid_zero : ∀ ij : (Fin l → Fin p) × (Fin l → Fin n), ¬ isValidRectWalk hl_pos ij →
      (∏ u : Fin p × Fin n, ∫ z, z ^ (mult ij u) ∂(μ u)) = 0 := fun ij hinv ↦ by
    rw [isValidRectWalk_iff, not_forall] at hinv; obtain ⟨s, hs⟩ := hinv
    have hge1 : 1 ≤ mult ij (rectWalkEdge hl_pos ij s) :=
      Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩⟩
    have heq1 : mult ij (rectWalkEdge hl_pos ij s) = 1 := by dsimp only [mult] at hge1 ⊢; omega
    refine Finset.prod_eq_zero (Finset.mem_univ (rectWalkEdge hl_pos ij s)) ?_
    rw [heq1]; simpa using hmean (rectWalkEdge hl_pos ij s)
  have hvalid_bound : ∀ (ij : (Fin l → Fin p) × (Fin l → Fin n)) (r : ℕ),
      isValidRectWalk hl_pos ij → r ≤ l →
      (Finset.image (rectWalkEdge hl_pos ij) Finset.univ).card = l - r →
        (∏ u : Fin p × Fin n, ∫ z, z ^ (mult ij u) ∂(μ u)) ≤
          σ ^ (2 * l - 2 * r) * D ^ (2 * r) := fun ij r hval hrl hedge ↦ by
    let E : Finset (Fin p × Fin n) := Finset.image (rectWalkEdge hl_pos ij) Finset.univ
    have hnotE : ∀ u ∉ E, mult ij u = 0 := fun u hu ↦
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ hs ↦
        hu (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩))
    have hmemE_ge2 : ∀ u ∈ E, 2 ≤ mult ij u := fun u hu ↦ by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
      exact (isValidRectWalk_iff hl_pos ij).mp hval s
    have hprod_sub : (∏ u : Fin p × Fin n, ∫ z, z ^ (mult ij u) ∂(μ u)) =
        ∏ u ∈ E, ∫ z, z ^ (mult ij u) ∂(μ u) :=
      (Finset.prod_subset (Finset.subset_univ E) fun u _ hu ↦ by
        rw [hnotE u hu]; simp [probReal_univ]).symm
    have hsum_mult : ∑ u ∈ E, mult ij u = 2 * l := by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (f := rectWalkEdge hl_pos ij) (s := Finset.univ) (t := E)
        (fun s _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ s))
      simpa [mult] using hcard.symm
    have hsum_sub : ∑ u ∈ E, (mult ij u - 2) = 2 * r := by
      have hadd : (∑ u ∈ E, (mult ij u - 2)) + ∑ _u ∈ E, 2 = ∑ u ∈ E, mult ij u := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel (hmemE_ge2 u hu)
      rw [Finset.sum_const, smul_eq_mul, hedge, hsum_mult] at hadd; omega
    calc (∏ u : Fin p × Fin n, ∫ z, z ^ (mult ij u) ∂(μ u))
        ≤ |∏ u : Fin p × Fin n, ∫ z, z ^ (mult ij u) ∂(μ u)| := le_abs_self _
      _ = ∏ u ∈ E, |∫ z, z ^ (mult ij u) ∂(μ u)| := by rw [hprod_sub, Finset.abs_prod]
      _ ≤ ∏ u ∈ E, (σ ^ 2 * D ^ (mult ij u - 2)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun u hu ↦
            abs_integral_pow_le_of_centered_bounded (hsupp u) (hmean u) (hvar u) (hdiam u)
              (hmemE_ge2 u hu)
      _ = (∏ _u ∈ E, σ ^ 2) * (∏ u ∈ E, D ^ (mult ij u - 2)) := Finset.prod_mul_distrib
      _ = σ ^ (2 * l - 2 * r) * D ^ (2 * r) := by
          rw [Finset.prod_const, hedge, ← pow_mul, Finset.prod_pow_eq_pow_sum, hsum_sub,
            show 2 * (l - r) = 2 * l - 2 * r by omega]
  let Valid : Finset ((Fin l → Fin p) × (Fin l → Fin n)) :=
    Finset.univ.filter (fun ij ↦ isValidRectWalk hl_pos ij)
  let Cell (q r : ℕ) : Finset ((Fin l → Fin p) × (Fin l → Fin n)) :=
    Finset.univ.filter (fun ij ↦ isValidRectWalk hl_pos ij ∧
      (rectWalkVertSet hl_pos ij).card = l + 1 - q ∧
      (Finset.image (rectWalkEdge hl_pos ij) Finset.univ).card = l - r)
  have htr_sum : ∫ x, trF x ∂P =
      ∑ ij ∈ Valid, ∏ u : Fin p × Fin n, ∫ z, z ^ (mult ij u) ∂(μ u) := by
    rw [funext htr_eq, integral_finsetSum _ fun ij _ ↦ hwalk_int ij]; simp_rw [hwalk_exp]
    exact (Finset.sum_subset (Finset.subset_univ Valid) fun ij _ hij ↦
      hinvalid_zero ij fun h ↦ hij (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, h⟩)).symm
  have hpart : Valid = Finset.biUnion (Finset.range l) (fun q ↦
      Finset.biUnion (Finset.range (q + 1)) (fun r ↦ Cell q r)) := by
    ext ij; simp only [Valid, Cell, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun hval ↦ ?_, fun ⟨_, _, _, _, hval, _, _⟩ ↦ hval⟩
    obtain ⟨hv1, hv2, he1, he2⟩ := validRectWalk_ve_bounds hl_pos ij hval
    exact ⟨l + 1 - (rectWalkVertSet hl_pos ij).card, by omega,
      l - (Finset.image (rectWalkEdge hl_pos ij) Finset.univ).card, by omega, hval, by omega,
      by omega⟩
  have hdisj_outer : (↑(Finset.range l) : Set ℕ).PairwiseDisjoint
      (fun q ↦ Finset.biUnion (Finset.range (q + 1)) (fun r ↦ Cell q r)) := by
    intro q₁ hq₁ q₂ hq₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro ij hij₁ hij₂
    simp only [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
    simp only [Cell, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and] at hij₁ hij₂
    obtain ⟨_, _, _, hv₁, _⟩ := hij₁; obtain ⟨_, _, _, hv₂, _⟩ := hij₂; omega
  have hdisj_inner : ∀ q : ℕ, (↑(Finset.range (q + 1)) : Set ℕ).PairwiseDisjoint (Cell q) := by
    intro q r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro ij hij₁ hij₂
    simp only [Cell, Finset.mem_filter, Finset.mem_univ, true_and] at hij₁ hij₂
    obtain ⟨_, _, he1, _⟩ := validRectWalk_ve_bounds hl_pos ij hij₁.1
    have := hij₁.2.2; have := hij₂.2.2; omega
  calc ∫ x, f x ∂P ≤ ∫ x, trF x ∂P := integral_mono hf_int htr_int hf_le_tr
    _ = ∑ q ∈ Finset.range l, ∑ r ∈ Finset.range (q + 1),
          ∑ ij ∈ Cell q r, ∏ u : Fin p × Fin n, ∫ z, z ^ (mult ij u) ∂(μ u) := by
        rw [htr_sum, hpart, Finset.sum_biUnion hdisj_outer]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_biUnion (hdisj_inner q)
    _ ≤ ∑ q ∈ Finset.range l, ∑ r ∈ Finset.range (q + 1),
          ((Cell q r).card : ℝ) * (σ ^ (2 * l - 2 * r) * D ^ (2 * r)) :=
        Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r hr ↦
          (Finset.sum_le_sum fun ij hij ↦ by
            have hql := Finset.mem_range.mp hq
            have hrq := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hmem := (Finset.mem_filter.mp hij).2
            exact hvalid_bound ij r hmem.1 (by omega) hmem.2.2).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ ∑ q ∈ Finset.range l, ∑ r ∈ Finset.range (q + 1),
          ((2 * l - 1).choose (l - 1 - q) : ℝ) * (((p + n : ℝ) / 2) ^ (l + 1 - q)) *
            (walkCompletionBound l q r : ℝ) * σ ^ (2 * l - 2 * r) * D ^ (2 * r) :=
        Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r hr ↦ by
          have hcard := card_validRectWalks_of_v_e_le hl hpn (Finset.mem_range.mp hq)
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
          simpa [Cell, mul_assoc] using mul_le_mul_of_nonneg_right hcard (by positivity)

private lemma integral_opNorm_pow_le_any_dim {m n l : ℕ} (hl : 1 ≤ l)
    {μ : Fin m × Fin n → Measure ℝ} [∀ q, IsProbabilityMeasure (μ q)]
    {a b : Fin m × Fin n → ℝ} {σ D : ℝ} (hσ : 0 ≤ σ) (hD : 0 ≤ D)
    (hM : isCenteredBoundedMatrix μ a b σ D) :
    Integrable (fun x : Fin m × Fin n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖ ^ (2 * l))
      (Measure.pi μ) ∧
    ∫ x : Fin m × Fin n → ℝ, ‖Matrix.of fun i j ↦ x (i, j)‖ ^ (2 * l) ∂(Measure.pi μ) ≤
      ∑ q ∈ Finset.range l, ∑ r ∈ Finset.range (q + 1),
        ((2 * l - 1).choose (l - 1 - q) : ℝ) * (((m + n : ℝ) / 2) ^ (l + 1 - q)) *
          (walkCompletionBound l q r : ℝ) * σ ^ (2 * l - 2 * r) * D ^ (2 * r) := by
  rcases le_total m n with hmn | hnm
  · exact integral_opNorm_pow_le_of_le hl hmn hσ hD hM
  · let e : Fin n × Fin m ≃ Fin m × Fin n := Equiv.prodComm (Fin n) (Fin m)
    let μ' : Fin n × Fin m → Measure ℝ := fun q ↦ μ (e q)
    have hM' : isCenteredBoundedMatrix μ' (fun q ↦ a (e q)) (fun q ↦ b (e q)) σ D :=
      ⟨fun q ↦ hM.1 (e q), fun q ↦ hM.2.1 (e q), fun q ↦ hM.2.2.1 (e q), fun q ↦ hM.2.2.2 (e q)⟩
    obtain ⟨hint', hmom'⟩ := integral_opNorm_pow_le_of_le hl hnm hσ hD hM'
    let mp := measurePreserving_piCongrLeft (α := fun _ : Fin m × Fin n ↦ ℝ) (μ := μ) e
    have hcomp : (fun y : Fin n × Fin m → ℝ ↦ ‖Matrix.of fun j i ↦ y (j, i)‖ ^ (2 * l)) =
        (fun x : Fin m × Fin n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖ ^ (2 * l)) ∘
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e) := funext fun y ↦ by
      simp only [Function.comp_apply]
      rw [← l2_opNorm_transpose_eq (Matrix.of fun j i ↦ y (j, i))]; congr 2
    rw [hcomp] at hint' hmom'
    refine ⟨(mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp hint', ?_⟩
    exact (mp.integral_comp' (f := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
      (g := fun x : Fin m × Fin n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖ ^ (2 * l))).symm.trans_le
      (hmom'.trans_eq (by simp [add_comm (n : ℝ) (m : ℝ)]))

private lemma integral_opNorm_pow_le_of_params {m n l : ℕ} (hmn_pos : 0 < m + n)
    (hl : 2 ≤ l) {μ : Fin m × Fin n → Measure ℝ} [∀ q, IsProbabilityMeasure (μ q)]
    {a b : Fin m × Fin n → ℝ} {τ D : ℝ} (hτ : 0 < τ) (hD : 0 < D)
    (hM : isCenteredBoundedMatrix μ a b τ D)
    (htree : 2 * (l : ℝ) ^ 2 * (D / τ) ^ 2 / ((m + n : ℝ)) ≤ 1 / 2) :
    let S : ℝ := (m + n : ℝ)
    let ρ : ℝ := D / τ
    let α : ℝ := 4 * ((l - 1 : ℕ) : ℝ) ^ 4 * (1 + ρ ^ 2) / S
    Integrable (fun x : Fin m × Fin n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖ ^ (2 * l))
      (Measure.pi μ) ∧
    ∫ x : Fin m × Fin n → ℝ, ‖Matrix.of fun i j ↦ x (i, j)‖ ^ (2 * l) ∂(Measure.pi μ) ≤
      (S / (8 * (4 : ℝ) ^ l)) * (2 + (2 : ℝ) ^ l * ∑ q ∈ Finset.Ico 1 l, α ^ q) *
        (2 * Real.sqrt 2 * τ * Real.sqrt S) ^ (2 * l) := by
  set S : ℝ := (m + n : ℝ); set ρ : ℝ := D / τ
  set α : ℝ := 4 * ((l - 1 : ℕ) : ℝ) ^ 4 * (1 + ρ ^ 2) / S
  have hS_pos : 0 < S := by have h := (Nat.cast_pos (α := ℝ)).mpr hmn_pos; push_cast at h; exact h
  have hρ_pos : 0 < ρ := div_pos hD hτ
  obtain ⟨hint, hmom⟩ := integral_opNorm_pow_le_any_dim (by omega : 1 ≤ l) hτ.le hD.le hM
  refine ⟨hint, ?_⟩
  set U : ℝ := (2 * Real.sqrt 2 * τ * Real.sqrt S) ^ (2 * l)
  have hU_eq : U = (8 : ℝ) ^ l * τ ^ (2 * l) * S ^ l := by
    simp only [U, pow_mul]
    have hsq : (2 * Real.sqrt 2 * τ * Real.sqrt S) ^ 2 = 8 * τ ^ 2 * S := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hS_pos.le]; ring
    rw [hsq, mul_pow, mul_pow, ← pow_mul]
  have hterm : ∀ q ∈ Finset.range l, ∀ r ∈ Finset.range (q + 1),
      ((2 * l - 1).choose (l - 1 - q) : ℝ) * ((S / 2) ^ (l + 1 - q)) *
          (walkCompletionBound l q r : ℝ) * τ ^ (2 * l - 2 * r) * D ^ (2 * r) ≤
        (S / (8 * (4 : ℝ) ^ l)) * U *
          ((2 / S) ^ q * (walkCompletionBound l q r : ℝ) * ρ ^ (2 * r)) := by
    intro q hq r hr
    have hql : q < l := Finset.mem_range.mp hq
    have hrq : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hch : ((2 * l - 1).choose (l - 1 - q) : ℝ) ≤ (4 : ℝ) ^ (l - 1) := by
      exact_mod_cast choose_two_mul_sub_one_le (by omega) (by omega)
    have hpow_τD : τ ^ (2 * l - 2 * r) * D ^ (2 * r) = τ ^ (2 * l) * ρ ^ (2 * r) := by
      have hD_eq : D = τ * ρ := by simp only [ρ]; field_simp [hτ.ne']
      rw [hD_eq, mul_pow, ← mul_assoc, ← pow_add, show 2 * l - 2 * r + 2 * r = 2 * l by omega]
    have halg : (4 : ℝ) ^ (l - 1) * ((S / 2) ^ (l + 1 - q)) * τ ^ (2 * l) =
        (S / (8 * (4 : ℝ) ^ l)) * U * (2 / S) ^ q := by
      rw [hU_eq, div_pow, div_pow,
        show S ^ (l + 1 - q) = S * S ^ (l - q) by rw [show l + 1 - q = (l - q) + 1 by omega,
          pow_succ'],
        show (8 : ℝ) ^ l = (4 : ℝ) ^ l * (2 : ℝ) ^ l by rw [← mul_pow]; norm_num,
        show S ^ l = S ^ (l - q) * S ^ q by rw [← pow_add, Nat.sub_add_cancel hql.le]]
      field_simp [hS_pos.ne']
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul,
        ← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    rw [mul_assoc _ (τ ^ (2 * l - 2 * r)), hpow_τD]
    calc ((2 * l - 1).choose (l - 1 - q) : ℝ) * (S / 2) ^ (l + 1 - q) *
            (walkCompletionBound l q r : ℝ) * (τ ^ (2 * l) * ρ ^ (2 * r))
        ≤ (4 : ℝ) ^ (l - 1) * (S / 2) ^ (l + 1 - q) *
            (walkCompletionBound l q r : ℝ) * (τ ^ (2 * l) * ρ ^ (2 * r)) := by gcongr
      _ = ((4 : ℝ) ^ (l - 1) * (S / 2) ^ (l + 1 - q) * τ ^ (2 * l)) *
            ((walkCompletionBound l q r : ℝ) * ρ ^ (2 * r)) := by ring
      _ = (S / (8 * (4 : ℝ) ^ l)) * U *
            ((2 / S) ^ q * (walkCompletionBound l q r : ℝ) * ρ ^ (2 * r)) := by rw [halg]; ring
  let T (q r : ℕ) : ℝ := (2 / S) ^ q * (walkCompletionBound l q r : ℝ) * ρ ^ (2 * r)
  have htree_sum : ∑ q ∈ Finset.range l, T q q ≤ 2 :=
    (Finset.sum_le_sum fun q _ ↦ by
      dsimp only [T]
      exact (by gcongr; exact walkCompletionBound_tree_le l q :
        (2 / S) ^ q * (walkCompletionBound l q q : ℝ) * ρ ^ (2 * q) ≤
          (2 / S) ^ q * ((l : ℝ) ^ (2 * q) / (q.factorial : ℝ)) * ρ ^ (2 * q)).trans_eq
        (by rw [pow_mul (l : ℝ) 2 q, pow_mul ρ 2 q]; simp only [div_pow, mul_pow]; ring)).trans
      ((Real.sum_le_exp_of_nonneg (by positivity) l).trans (exp_le_two_of_le_half htree))
  have hnontree_sum : ∑ q ∈ Finset.range l, ∑ r ∈ Finset.range q, T q r ≤
      (2 : ℝ) ^ l * ∑ q ∈ Finset.Ico 1 l, α ^ q := by
    have hsplit0 : ∑ q ∈ Finset.range l, ∑ r ∈ Finset.range q, T q r =
        ∑ q ∈ Finset.Ico 1 l, ∑ r ∈ Finset.range q, T q r := by
      rcases l with _ | l'
      · omega
      · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < l' + 1)]; simp
    rw [hsplit0, Finset.mul_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_mem := Finset.mem_Ico.mp hq
    calc ∑ r ∈ Finset.range q, T q r
        ≤ ∑ r ∈ Finset.range q,
            (2 / S) ^ q * ((2 : ℝ) ^ (l + q) * ((l - 1 : ℕ) : ℝ) ^ (4 * q)) * (ρ ^ 2) ^ r :=
          Finset.sum_le_sum fun r hr ↦ by
            dsimp only [T]; rw [pow_mul ρ 2 r]; gcongr
            exact walkCompletionBound_nontree_le hl hq_mem.1 (Finset.mem_range.mp hr)
      _ = (2 / S) ^ q * ((2 : ℝ) ^ (l + q) * ((l - 1 : ℕ) : ℝ) ^ (4 * q)) *
            ∑ r ∈ Finset.range q, (ρ ^ 2) ^ r := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / S) ^ q * ((2 : ℝ) ^ (l + q) * ((l - 1 : ℕ) : ℝ) ^ (4 * q)) *
            (1 + ρ ^ 2) ^ q := by gcongr; exact sum_pow_le_one_add_pow (by positivity) q
      _ = (2 : ℝ) ^ l * α ^ q := by
          dsimp only [α]; rw [pow_add (2 : ℝ) l q, pow_mul (((l - 1 : ℕ) : ℝ)) 4 q]
          simp only [div_pow, mul_pow,
            show (4 : ℝ) ^ q = (2 : ℝ) ^ q * (2 : ℝ) ^ q by rw [← mul_pow]; norm_num]; ring
  calc ∫ x : Fin m × Fin n → ℝ, ‖Matrix.of fun i j ↦ x (i, j)‖ ^ (2 * l) ∂(Measure.pi μ)
      ≤ ∑ q ∈ Finset.range l, ∑ r ∈ Finset.range (q + 1),
          (S / (8 * (4 : ℝ) ^ l)) * U * T q r :=
        hmom.trans (Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r hr ↦ hterm q hq r hr)
    _ = (S / (8 * (4 : ℝ) ^ l)) * U * ((∑ q ∈ Finset.range l, T q q) +
          ∑ q ∈ Finset.range l, ∑ r ∈ Finset.range q, T q r) := by
        simp_rw [← Finset.mul_sum]; congr 1; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.sum_range_succ, add_comm]
    _ ≤ (S / (8 * (4 : ℝ) ^ l)) * U * (2 + (2 : ℝ) ^ l * ∑ q ∈ Finset.Ico 1 l, α ^ q) :=
        mul_le_mul_of_nonneg_left (add_le_add htree_sum hnontree_sum) (by positivity)
    _ = (S / (8 * (4 : ℝ) ^ l)) * (2 + (2 : ℝ) ^ l * ∑ q ∈ Finset.Ico 1 l, α ^ q) * U := by ring

/-- **Achlioptas–McSherry median operator-norm bound**: for any independent centered bounded
random matrix (`isCenteredBoundedMatrix μ a b σ D`) of dimensions `m × n` with `m + n ≥ 152`,
`0 < ε`, `0 ≤ σ`, and `D ≤ (σ / (2 * √2)) * √(m + n) * (log (1 + ε) / log (m + n)) ^ 2`, every
median level `M` satisfying
`1 / 2 ≤ (Measure.pi μ).real {x | M ≤ ‖Matrix.of (fun i j ↦ x (i, j))‖}` obeys
`M ≤ 2 * √2 * (1 + ε) * σ * √(m + n)`. -/
theorem achlioptas_mcsherry_median_le {m n : ℕ} (hmn : 152 ≤ m + n)
    {μ : Fin m × Fin n → Measure ℝ} [∀ p, IsProbabilityMeasure (μ p)]
    {a b : Fin m × Fin n → ℝ} {σ D ε M : ℝ}
    (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hD_le : D ≤ (σ / (2 * Real.sqrt 2)) * Real.sqrt (m + n : ℝ) *
      (Real.log (1 + ε) / Real.log (m + n : ℝ)) ^ 2)
    (hM_mat : isCenteredBoundedMatrix μ a b σ D)
    (hmed : 1 / 2 ≤ (Measure.pi μ).real
      {x : Fin m × Fin n → ℝ | M ≤ ‖Matrix.of fun i j ↦ x (i, j)‖}) :
    M ≤ 2 * Real.sqrt 2 * (1 + ε) * σ * Real.sqrt (m + n : ℝ) := by
  set S : ℝ := (m + n : ℝ)
  set B : ℝ := 2 * Real.sqrt 2 * (1 + ε) * σ * Real.sqrt S
  have hS_ge : (152 : ℝ) ≤ S := by
    have h := (Nat.cast_le (α := ℝ)).mpr hmn; push_cast at h; exact h
  have hS_pos : 0 < S := by linarith only [hS_ge]
  have hB_nn : 0 ≤ B := by positivity
  by_cases hM_pos : 0 < M
  swap
  · exact (not_lt.mp hM_pos).trans hB_nn
  by_cases hdim0 : m = 0 ∨ n = 0
  · exfalso
    have hempty : {x : Fin m × Fin n → ℝ | M ≤ ‖Matrix.of fun i j ↦ x (i, j)‖} = ∅ := by
      ext x; simp [l2_opNorm_eq_zero_of_dim_zero hdim0, hM_pos.not_ge]
    rw [hempty, measureReal_empty] at hmed; linarith only [hmed]
  push Not at hdim0
  have hp0 : Fin m × Fin n := (⟨0, Nat.pos_of_ne_zero hdim0.1⟩, ⟨0, Nat.pos_of_ne_zero hdim0.2⟩)
  obtain ⟨_, _, hD_nn, _⟩ := centered_interval_bounds (hM_mat.1 hp0) (hM_mat.2.1 hp0)
    (hM_mat.2.2.2 hp0)
  rcases hD_nn.eq_or_lt with rfl | hD_pos
  · have hmin0 : min σ (0 / 2) = 0 := by rw [zero_div]; exact min_eq_right hσ
    obtain ⟨hint, hmom⟩ := integral_opNorm_sq_le (hmin0 ▸ isCenteredBoundedMatrix_min_half hM_mat)
    exact markov_median_le_of_even_moment le_rfl hM_pos hB_nn hint
      (hmom.trans (by rw [sq, mul_zero, mul_zero]; positivity)) hmed
  have hσ_pos : 0 < σ := by
    by_contra h
    have hσ0 : σ = 0 := le_antisymm (not_lt.mp h) hσ
    subst hσ0; simp only [zero_div, zero_mul] at hD_le; linarith only [hD_pos, hD_le]
  by_cases hlarge_eps : Real.sqrt S / 4 ≤ 1 + ε
  · obtain ⟨hint, hmom⟩ := integral_opNorm_sq_le hM_mat
    refine markov_median_le_of_even_moment le_rfl hM_pos hB_nn hint (hmom.trans ?_) hmed
    have hmn_amgm : (m : ℝ) * (n : ℝ) ≤ S ^ 2 / 4 := by
      have : 0 ≤ ((m : ℝ) - (n : ℝ)) ^ 2 := sq_nonneg _; simp only [S]; linarith
    have hBsq : (1 / 2 : ℝ) * B ^ 2 = 4 * (1 + ε) ^ 2 * σ ^ 2 * S := by
      simp only [B, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hS_pos.le]; ring
    have hS_sq : S / 16 ≤ (1 + ε) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hlarge_eps 2
      rw [div_pow, Real.sq_sqrt hS_pos.le] at hsq; linarith only [hsq]
    calc (m : ℝ) * (n : ℝ) * σ ^ 2
        ≤ (S ^ 2 / 4) * σ ^ 2 := mul_le_mul_of_nonneg_right hmn_amgm (sq_nonneg σ)
      _ = 4 * (S / 16) * σ ^ 2 * S := by ring
      _ ≤ 4 * (1 + ε) ^ 2 * σ ^ 2 * S := by gcongr
      _ = (1 / 2) * B ^ (2 * 1) := hBsq.symm
  push Not at hlarge_eps
  by_cases hsmall_D : D ≤ σ / 2
  · set τ : ℝ := D / 2
    have hτ_pos : 0 < τ := by positivity
    have hmin : min σ (D / 2) = τ := min_eq_right (by linarith only [hsmall_D, hσ_pos])
    have hM_pop : isCenteredBoundedMatrix μ a b τ D :=
      hmin ▸ isCenteredBoundedMatrix_min_half hM_mat
    set l : ℕ := max 2 (Nat.ceil (Real.log S / Real.log 32))
    have hl_ge2 : 2 ≤ l := le_max_left _ _
    have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
    have hS_le_32 : S ≤ (32 : ℝ) ^ l := by
      have hl_ge : Real.log S / Real.log 32 ≤ (l : ℝ) :=
        (Nat.le_ceil _).trans
          (Nat.cast_le.mpr (le_max_right 2 (Nat.ceil (Real.log S / Real.log 32))))
      have hlog_le : Real.log S ≤ Real.log ((32 : ℝ) ^ l) := by
        rw [Real.log_pow]; exact (div_le_iff₀ hlog32).mp hl_ge
      exact (Real.log_le_log_iff hS_pos (by positivity)).mp hlog_le
    have h32_bound : l = 2 ∨ (3 ≤ l ∧ 32 * ((l - 1 : ℕ) : ℝ) ^ 4 < S) := by
      by_cases hl2 : l = 2
      · exact Or.inl hl2
      · refine Or.inr ⟨by omega, ?_⟩
        have hl_eq : l = Nat.ceil (Real.log S / Real.log 32) := max_eq_right (by omega)
        have hlt_u : ((l - 1 : ℕ) : ℝ) < Real.log S / Real.log 32 := by
          by_contra hge; push Not at hge; have := Nat.ceil_le.mpr hge; omega
        have hlog_lt : Real.log ((32 : ℝ) ^ (l - 1)) < Real.log S := by
          rw [Real.log_pow]; exact (lt_div_iff₀ hlog32).mp hlt_u
        have hpow_lt : (32 : ℝ) ^ (l - 1) < S :=
          (Real.log_lt_log_iff (by positivity) hS_pos).mp hlog_lt
        have h32_le : 32 * ((l - 1 : ℕ) : ℝ) ^ 4 ≤ (32 : ℝ) ^ (l - 1) := by
          have h := (Nat.cast_le (α := ℝ)).mpr (thirty_two_mul_pow_four_le_pow (l - 1) (by omega))
          push_cast at h; exact h
        linarith only [hpow_lt, h32_le]
    have hρ_eq : D / τ = 2 := by simp only [τ]; field_simp [hD_pos.ne']
    have htree : 2 * (l : ℝ) ^ 2 * (D / τ) ^ 2 / S ≤ 1 / 2 := by
      rw [hρ_eq, div_le_iff₀ hS_pos]
      rcases h32_bound with hl2 | ⟨_, hltS⟩
      · rw [hl2]; norm_num; linarith only [hS_ge]
      · have hk2 : (2 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by
          have h := (Nat.cast_le (α := ℝ)).mpr (by omega : 2 ≤ l - 1); push_cast at h; exact h
        have hlk : (l : ℝ) = ((l - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ l)]; ring
        have hl_le : (l : ℝ) ^ 2 ≤ 2 * ((l - 1 : ℕ) : ℝ) ^ 4 := by
          rw [hlk]
          nlinarith [sq_nonneg (((l - 1 : ℕ) : ℝ) - 2), sq_nonneg ((l - 1 : ℕ) : ℝ), hk2]
        linarith only [hl_le, hltS]
    obtain ⟨hint, hmom⟩ :=
      integral_opNorm_pow_le_of_params (by omega) hl_ge2 hτ_pos hD_pos hM_pop htree
    refine markov_median_le_of_even_moment (by omega) hM_pos hB_nn hint (hmom.trans ?_) hmed
    set α : ℝ := 4 * ((l - 1 : ℕ) : ℝ) ^ 4 * (1 + (D / τ) ^ 2) / S
    have hα_nn : 0 ≤ α := by positivity
    have hα_le : α ≤ 5 / 8 := by
      simp only [α, hρ_eq]; rw [div_le_iff₀ hS_pos]
      rcases h32_bound with hl2 | ⟨_, hltS⟩
      · rw [hl2, show (((2 - 1 : ℕ) : ℝ) ^ 4) = 1 by norm_num]; linarith only [hS_ge]
      · linarith only [hltS]
    have hgeom : ∑ q ∈ Finset.Ico 1 l, α ^ q ≤ 2 := by
      have htel : ∀ k : ℕ, (3 / 8 : ℝ) * ∑ q ∈ Finset.Ico 1 (k + 1), (5 / 8 : ℝ) ^ q =
          5 / 8 - (5 / 8 : ℝ) ^ (k + 1) := by
        intro k; induction k with
        | zero => norm_num
        | succ k ih => rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), mul_add, ih]; ring
      have h58 : ∑ q ∈ Finset.Ico 1 l, (5 / 8 : ℝ) ^ q ≤ 5 / 3 := by
        have ht := htel (l - 1); rw [show l - 1 + 1 = l by omega] at ht
        linarith only [ht, show 0 ≤ (5 / 8 : ℝ) ^ l by positivity]
      exact (Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ hα_nn hα_le q).trans
        (h58.trans (by norm_num))
    have hmid_le : 2 + (2 : ℝ) ^ l * ∑ q ∈ Finset.Ico 1 l, α ^ q ≤ 3 * (2 : ℝ) ^ l := by
      have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ l := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ l)
      nlinarith only [hgeom, h2_le, show 0 < (2 : ℝ) ^ l by positivity]
    have hU_le : (2 * Real.sqrt 2 * τ * Real.sqrt S) ^ (2 * l) ≤
        (1 / (16 : ℝ) ^ l) * B ^ (2 * l) := by
      have hbase : 2 * Real.sqrt 2 * τ * Real.sqrt S ≤ (1 / 4) * B := by
        have h4τ : 4 * τ ≤ (1 + ε) * σ := by simp only [τ]; nlinarith only [hsmall_D, hε, hσ_pos]
        simp only [B]
        nlinarith only [h4τ, mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr hS_pos)]
      exact (pow_le_pow_left₀ (by positivity) hbase (2 * l)).trans_eq (by
        rw [mul_pow, pow_mul (1 / 4 : ℝ) 2 l, show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num,
          div_pow, one_pow])
    calc (S / (8 * (4 : ℝ) ^ l)) * (2 + (2 : ℝ) ^ l * ∑ q ∈ Finset.Ico 1 l, α ^ q) *
            (2 * Real.sqrt 2 * τ * Real.sqrt S) ^ (2 * l)
        ≤ (S / (8 * (4 : ℝ) ^ l)) * (3 * (2 : ℝ) ^ l) * ((1 / (16 : ℝ) ^ l) * B ^ (2 * l)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmid_le (by positivity)) hU_le
            (by positivity) (by positivity)
      _ = (3 / 8) * (S / (32 : ℝ) ^ l) * B ^ (2 * l) := by
          have h16 : (16 : ℝ) ^ l = (2 : ℝ) ^ l * (8 : ℝ) ^ l := by rw [← mul_pow]; norm_num
          have h32 : (32 : ℝ) ^ l = (4 : ℝ) ^ l * (8 : ℝ) ^ l := by rw [← mul_pow]; norm_num
          have h1 : (S / (8 * (4 : ℝ) ^ l)) * (3 * (2 : ℝ) ^ l) *
              ((1 / ((2 : ℝ) ^ l * (8 : ℝ) ^ l)) * B ^ (2 * l)) =
              (3 / 8) * ((2 : ℝ) ^ l / (2 : ℝ) ^ l) *
                (S / ((4 : ℝ) ^ l * (8 : ℝ) ^ l)) * B ^ (2 * l) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
          rw [h16, h32, h1, div_self (by positivity : (2 : ℝ) ^ l ≠ 0)]; ring
      _ ≤ (3 / 8) * 1 * B ^ (2 * l) := by gcongr; exact (div_le_one (by positivity)).mpr hS_le_32
      _ ≤ (1 / 2) * B ^ (2 * l) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hB_nn _)
  · push Not at hsmall_D
    set L : ℝ := Real.log S / Real.log (1 + ε)
    have hlog1e : 0 < Real.log (1 + ε) := Real.log_pos (by linarith only [hε])
    have hL_gt2 : 2 < L := by
      have hrtS : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
      have hsq_lt : (1 + ε) ^ 2 < S :=
        (pow_lt_pow_left₀ (by linarith only [hlarge_eps, hrtS]) (by positivity)
          (by decide : (2 : ℕ) ≠ 0)).trans_eq (Real.sq_sqrt hS_pos.le)
      exact (lt_div_iff₀ hlog1e).mpr
        (by simpa [Real.log_pow] using Real.log_lt_log (by positivity) hsq_lt)
    have hρ_gt : 1 / 2 < D / σ := (lt_div_iff₀ hσ_pos).mpr (by linarith only [hsmall_D])
    have hρ_le : D / σ ≤ (Real.sqrt S / (2 * Real.sqrt 2)) / L ^ 2 := by
      have hinv : Real.log (1 + ε) / Real.log S = L⁻¹ := by simp only [L, inv_div]
      rw [hinv, inv_pow] at hD_le; rw [div_le_iff₀ hσ_pos]; exact hD_le.trans_eq (by ring)
    have hρ_sq : (D / σ) ^ 2 ≤ S / (8 * L ^ 4) :=
      (pow_le_pow_left₀ (by positivity) hρ_le 2).trans_eq (by
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hS_pos.le, Real.sq_sqrt zero_le_two]; ring)
    have h2L4_lt_S : 2 * L ^ 4 < S := by
      have hlt : (1 / 4 : ℝ) < S / (8 * L ^ 4) :=
        (by nlinarith only [hρ_gt] : (1 / 4 : ℝ) < (D / σ) ^ 2).trans_le hρ_sq
      rw [lt_div_iff₀ (by positivity)] at hlt; linarith only [hlt]
    set l : ℕ := max 3 (Nat.ceil (L / 2))
    have hl_ge3 : 3 ≤ l := le_max_left _ _
    have hS_le_1e : S ≤ (1 + ε) ^ (2 * l) := by
      have hl_ge : L / 2 ≤ (l : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 3 (Nat.ceil (L / 2))))
      have hlog_le : Real.log S ≤ Real.log ((1 + ε) ^ (2 * l)) := by
        rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
        exact (div_le_iff₀ hlog1e).mp (by linarith only [hl_ge])
      exact (Real.log_le_log_iff hS_pos (by positivity)).mp hlog_le
    have hl_cases : l = 3 ∨ (4 ≤ l ∧ 2 * ((l - 1 : ℕ) : ℝ) < L) := by
      by_cases hl3 : l = 3
      · exact Or.inl hl3
      · refine Or.inr ⟨by omega, ?_⟩
        have hl_eq : l = Nat.ceil (L / 2) := max_eq_right (by omega)
        have hlt_u : ((l - 1 : ℕ) : ℝ) < L / 2 := by
          by_contra hge; push Not at hge; have := Nat.ceil_le.mpr hge; omega
        linarith only [hlt_u]
    have hL4_gt16 : 16 < L ^ 4 := by
      have hp := pow_lt_pow_left₀ hL_gt2 zero_le_two (by decide : (4 : ℕ) ≠ 0)
      linarith only [hp, show (2 : ℝ) ^ 4 = 16 by norm_num]
    have htree : 2 * (l : ℝ) ^ 2 * (D / σ) ^ 2 / S ≤ 1 / 2 := by
      have hstep : 2 * (l : ℝ) ^ 2 * (D / σ) ^ 2 / S ≤ (l : ℝ) ^ 2 / (4 * L ^ 4) :=
        (by gcongr : 2 * (l : ℝ) ^ 2 * (D / σ) ^ 2 / S ≤
          2 * (l : ℝ) ^ 2 * (S / (8 * L ^ 4)) / S).trans_eq (by field_simp [hS_pos.ne']; ring)
      refine hstep.trans ((div_le_iff₀ (by positivity)).mpr ?_)
      rcases hl_cases with hl3 | ⟨_, h2l_lt⟩
      · rw [hl3, show ((3 : ℕ) : ℝ) ^ 2 = 9 by norm_num]; linarith only [hL4_gt16]
      · have hk : (3 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by
          have h := (Nat.cast_le (α := ℝ)).mpr (by omega : 3 ≤ l - 1); push_cast at h; exact h
        have hlk : (l : ℝ) = ((l - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ l)]; ring
        have hl2_lt : (l : ℝ) ^ 2 < L ^ 2 :=
          pow_lt_pow_left₀ (by linarith only [hk, hlk, h2l_lt]) (Nat.cast_nonneg l) (by decide)
        have hL2 : 4 < L ^ 2 := by nlinarith only [hL_gt2]
        have hm := mul_le_mul_of_nonneg_right hL2.le (sq_nonneg L)
        linarith only [hl2_lt, hL2, hm, show L ^ 2 * L ^ 2 = L ^ 4 by ring]
    obtain ⟨hint, hmom⟩ :=
      integral_opNorm_pow_le_of_params (by omega) (by omega) hσ_pos hD_pos hM_mat htree
    refine markov_median_le_of_even_moment (by omega) hM_pos hB_nn hint (hmom.trans ?_) hmed
    set α : ℝ := 4 * ((l - 1 : ℕ) : ℝ) ^ 4 * (1 + (D / σ) ^ 2) / S
    have hα_nn : 0 ≤ α := by positivity
    have hα_le_one : α ≤ 1 := by
      have hsplit : α ≤ 4 * ((l - 1 : ℕ) : ℝ) ^ 4 / S + ((l - 1 : ℕ) : ℝ) ^ 4 / (2 * L ^ 4) :=
        calc α = 4 * ((l - 1 : ℕ) : ℝ) ^ 4 / S +
                  4 * ((l - 1 : ℕ) : ℝ) ^ 4 * (D / σ) ^ 2 / S := by simp only [α]; ring
          _ ≤ 4 * ((l - 1 : ℕ) : ℝ) ^ 4 / S +
                4 * ((l - 1 : ℕ) : ℝ) ^ 4 * (S / (8 * L ^ 4)) / S := by gcongr
          _ = 4 * ((l - 1 : ℕ) : ℝ) ^ 4 / S + ((l - 1 : ℕ) : ℝ) ^ 4 / (2 * L ^ 4) := by
              congr 1; field_simp [hS_pos.ne']; ring
      refine hsplit.trans ?_
      rcases hl_cases with hl3 | ⟨_, h2l_lt⟩
      · rw [hl3, show (((3 - 1 : ℕ) : ℝ) ^ 4) = 16 by norm_num]
        have h1 : 4 * (16 : ℝ) / S ≤ 64 / 152 := by
          rw [div_le_div_iff₀ hS_pos (by norm_num)]; linarith only [hS_ge]
        have h2 : (16 : ℝ) / (2 * L ^ 4) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith only [hL4_gt16]) (by norm_num)]
          linarith only [hL4_gt16]
        linarith only [h1, h2]
      · have hp := pow_lt_pow_left₀ h2l_lt (mul_nonneg zero_le_two (Nat.cast_nonneg _))
          (by decide : (4 : ℕ) ≠ 0)
        have h16 : 16 * ((l - 1 : ℕ) : ℝ) ^ 4 < L ^ 4 := by
          have hpow16 : (2 * ((l - 1 : ℕ) : ℝ)) ^ 4 = 16 * ((l - 1 : ℕ) : ℝ) ^ 4 := by ring
          linarith only [hp, hpow16]
        have hnn4 : (0 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg _) 4
        have h1 : 4 * ((l - 1 : ℕ) : ℝ) ^ 4 / S ≤ 1 / 8 :=
          (div_le_iff₀ hS_pos).mpr (by linarith only [h16, h2L4_lt_S, hnn4])
        have h2 : ((l - 1 : ℕ) : ℝ) ^ 4 / (2 * L ^ 4) ≤ 1 / 32 :=
          (div_le_iff₀ (by linarith only [h16, hnn4])).mpr (by linarith only [h16])
        linarith only [h1, h2]
    have hsum_α : ∑ q ∈ Finset.Ico 1 l, α ^ q ≤ (2 : ℝ) ^ l :=
      (Finset.sum_le_sum fun q _ ↦ pow_le_one₀ hα_nn hα_le_one).trans
        (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
            have h := (Nat.cast_le (α := ℝ)).mpr ((Nat.sub_le l 1).trans l.lt_two_pow_self.le)
            push_cast at h; exact h)
    have hmid_le : 2 + (2 : ℝ) ^ l * ∑ q ∈ Finset.Ico 1 l, α ^ q ≤ 2 * (4 : ℝ) ^ l := by
      have h24 : (2 : ℝ) ^ l * (2 : ℝ) ^ l = (4 : ℝ) ^ l := by rw [← mul_pow]; norm_num
      have h2_le_4 : (2 : ℝ) ≤ (4 : ℝ) ^ l :=
        (by norm_num : (2 : ℝ) ≤ (4 : ℝ) ^ 1).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      nlinarith only [hsum_α, h24, h2_le_4, show 0 < (2 : ℝ) ^ l by positivity]
    have hU_le : (2 * Real.sqrt 2 * σ * Real.sqrt S) ^ (2 * l) ≤ (1 / S) * B ^ (2 * l) := by
      have hB_pow : B ^ (2 * l) =
          (1 + ε) ^ (2 * l) * (2 * Real.sqrt 2 * σ * Real.sqrt S) ^ (2 * l) := by
        simp only [B]; rw [show 2 * Real.sqrt 2 * (1 + ε) * σ * Real.sqrt S =
          (1 + ε) * (2 * Real.sqrt 2 * σ * Real.sqrt S) by ring, mul_pow]
      rw [hB_pow, ← mul_assoc, one_div]
      exact le_mul_of_one_le_left (by positivity)
        ((le_inv_mul_iff₀ hS_pos).mpr (by linarith only [hS_le_1e]))
    calc (S / (8 * (4 : ℝ) ^ l)) * (2 + (2 : ℝ) ^ l * ∑ q ∈ Finset.Ico 1 l, α ^ q) *
            (2 * Real.sqrt 2 * σ * Real.sqrt S) ^ (2 * l)
        ≤ (S / (8 * (4 : ℝ) ^ l)) * (2 * (4 : ℝ) ^ l) * ((1 / S) * B ^ (2 * l)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmid_le (by positivity)) hU_le
            (by positivity) (by positivity)
      _ = (1 / 4) * B ^ (2 * l) := by
          have h1 : (S / (8 * (4 : ℝ) ^ l)) * (2 * (4 : ℝ) ^ l) * ((1 / S) * B ^ (2 * l)) =
              (1 / 4) * (S / S) * ((4 : ℝ) ^ l / (4 : ℝ) ^ l) * B ^ (2 * l) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
          rw [h1, div_self hS_pos.ne', div_self (by positivity : (4 : ℝ) ^ l ≠ 0)]; ring
      _ ≤ (1 / 2) * B ^ (2 * l) :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hB_nn _)

end MomentBounds

/-! ### Non-Asymptotic Operator-Norm Upper-Tail Concentration -/

section TailBounds

private lemma opNorm_ae_zero_of_diam_le_zero {m n : ℕ}
    {μ : Fin m × Fin n → Measure ℝ} [∀ p, IsProbabilityMeasure (μ p)]
    {a b : Fin m × Fin n → ℝ} {σ D : ℝ} (hD0 : D ≤ 0)
    (hM_mat : isCenteredBoundedMatrix μ a b σ D) :
    ∀ᵐ x ∂(Measure.pi μ), ‖Matrix.of fun i j ↦ x (i, j)‖ = 0 := by
  let Z : Set (Fin m × Fin n → ℝ) := Set.univ.pi fun _ ↦ ({0} : Set ℝ)
  have hZ_meas : MeasurableSet Z := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0
  have hZ_one : (Measure.pi μ) Z = 1 := by
    rw [Measure.pi_pi]; refine Finset.prod_eq_one fun p _ ↦ ?_
    obtain ⟨_, _, _, hab⟩ := centered_interval_bounds (hM_mat.1 p) (hM_mat.2.1 p) (hM_mat.2.2.2 p)
    have hc : μ p ({0} : Set ℝ)ᶜ = 0 :=
      ae_iff.mp (hab.mono fun z hz ↦ Set.mem_singleton_iff.mpr (abs_nonpos_iff.mp (hz.trans hD0)))
    have hadd : μ p {0} + μ p ({0} : Set ℝ)ᶜ = μ p Set.univ :=
      measure_add_measure_compl (measurableSet_singleton 0)
    rw [hc, add_zero, measure_univ] at hadd; exact hadd
  have hZc : (Measure.pi μ) Zᶜ = 0 := by
    rw [measure_compl hZ_meas (measure_ne_top _ _), measure_univ, hZ_one, tsub_self]
  exact (ae_iff.mpr hZc).mono fun x hx ↦ by
    rw [show (Matrix.of fun i j ↦ x (i, j)) = 0 by
      ext i j; exact Set.mem_singleton_iff.mp (hx (i, j) (Set.mem_univ _)), norm_zero]

private lemma achlioptas_mcsherry_tail_log_one_add {m n : ℕ} (hmn : 152 ≤ m + n)
    {μ : Fin m × Fin n → Measure ℝ} [∀ p, IsProbabilityMeasure (μ p)]
    {a b : Fin m × Fin n → ℝ} {σ D ε ζ : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hD_pos : 0 < D) (hζ : 0 ≤ ζ)
    (hD_le : D ≤ (σ / (2 * Real.sqrt 2)) * Real.sqrt (m + n : ℝ) *
      (Real.log (1 + ε) / Real.log (m + n : ℝ)) ^ 2)
    (hM_mat : isCenteredBoundedMatrix μ a b σ D) :
    (Measure.pi μ).real
        {x : Fin m × Fin n → ℝ |
          2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt (m + n : ℝ) ≤
            ‖Matrix.of fun i j ↦ x (i, j)‖} ≤
      2 * Real.exp (-16 * ζ ^ 2 * (Real.log (m + n : ℝ)) ^ 4 / (Real.log (1 + ε)) ^ 4) := by
  set S : ℝ := (m + n : ℝ)
  have hS_ge : (152 : ℝ) ≤ S := by
    have h := (Nat.cast_le (α := ℝ)).mpr hmn; push_cast at h; exact h
  have hS_pos : 0 < S := by linarith only [hS_ge]
  have hlogS_pos : 0 < Real.log S := Real.log_pos (by linarith only [hS_ge])
  have hlog1e_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith only [hε])
  set f : (Fin m × Fin n → ℝ) → ℝ := fun x ↦ ‖Matrix.of fun i j ↦ x (i, j)‖
  obtain ⟨_, hf_meas, hf_conv, hf_lip⟩ := matrix_opNorm_convex_lipschitz_meas' a b
  obtain ⟨M, hM⟩ := exists_isMedian (Measure.pi μ) hf_meas
  obtain ⟨hM_le, hM_ge⟩ := (isMedian_def _ _ _).mp hM
  have hM_ub : M ≤ 2 * Real.sqrt 2 * (1 + ε) * σ * Real.sqrt S :=
    achlioptas_mcsherry_median_le hmn hε hσ.le hD_le hM_mat hM_ge
  set s : ℝ := 2 * Real.sqrt 2 * ζ * σ * Real.sqrt S
  have hs_nn : 0 ≤ s := by positivity
  have hsub : {x | 2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt S ≤ f x} ⊆
      {x | M + s ≤ f x} := fun x hx ↦ by
    change M + s ≤ f x
    have hsplit : 2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt S =
        2 * Real.sqrt 2 * (1 + ε) * σ * Real.sqrt S + s := by simp only [s]; ring
    linarith only [hM_ub, hsplit,
      show 2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt S ≤ f x from hx]
  have htal := talagrand_convex_lipschitz_upper_tail_le μ hM_mat.1 hD_pos hM_mat.2.2.2
    hf_meas hf_conv (fun x _ y _ ↦ hf_lip x y) zero_lt_one (m := M) hs_nn
  have htail_M : (Measure.pi μ).real {x | M + s ≤ f x} ≤
      2 * Real.exp (-(s ^ 2) / (4 * 1 ^ 2 * D ^ 2)) := by
    have hm := mul_le_mul_of_nonneg_right hM_le
      (measureReal_nonneg (μ := Measure.pi μ) (s := {x | M + s ≤ f x}))
    linarith only [htal, hm]
  have hexp_le : -(s ^ 2) / (4 * 1 ^ 2 * D ^ 2) ≤
      -16 * ζ ^ 2 * (Real.log S) ^ 4 / (Real.log (1 + ε)) ^ 4 := by
    have hs_sq : s ^ 2 = 8 * ζ ^ 2 * σ ^ 2 * S := by
      simp only [s, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hS_pos.le]; ring
    have hD2 : D ^ 2 ≤ (σ ^ 2 / 8) * S * (Real.log (1 + ε)) ^ 4 / (Real.log S) ^ 4 :=
      (pow_le_pow_left₀ hD_pos.le hD_le 2).trans_eq (by
        rw [mul_pow, mul_pow, div_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two,
          Real.sq_sqrt hS_pos.le, ← pow_mul, ← pow_mul]; ring)
    have hm := mul_le_mul_of_nonneg_left hD2 (by positivity : 0 ≤ 64 * ζ ^ 2 * (Real.log S) ^ 4)
    have hrhs : (64 * ζ ^ 2 * (Real.log S) ^ 4) *
        ((σ ^ 2 / 8) * S * (Real.log (1 + ε)) ^ 4 / (Real.log S) ^ 4) =
        s ^ 2 * (Real.log (1 + ε)) ^ 4 := by rw [hs_sq]; field_simp [hlogS_pos.ne']; ring
    have hpos_le : 16 * ζ ^ 2 * (Real.log S) ^ 4 / (Real.log (1 + ε)) ^ 4 ≤
        s ^ 2 / (4 * 1 ^ 2 * D ^ 2) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [hm, hrhs])
    linarith only [hpos_le,
      show -16 * ζ ^ 2 * (Real.log S) ^ 4 / (Real.log (1 + ε)) ^ 4 =
        -(16 * ζ ^ 2 * (Real.log S) ^ 4 / (Real.log (1 + ε)) ^ 4) by ring,
      show -(s ^ 2) / (4 * 1 ^ 2 * D ^ 2) = -(s ^ 2 / (4 * 1 ^ 2 * D ^ 2)) by ring]
  exact (measureReal_mono hsub).trans
    (htail_M.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two))

private lemma log_one_add_lt_self {ε : ℝ} (hε : 0 < ε) : Real.log (1 + ε) < ε := by
  have hexp : 1 + ε < Real.exp ε := by linarith only [Real.add_one_lt_exp hε.ne']
  simpa [Real.log_exp] using Real.log_lt_log (by linarith only [hε]) hexp

/-- **Achlioptas–McSherry strict upper-tail bound**: when `0 < ζ` and `0 < σ`, strict inequality
`Real.log (1 + ε) < ε` yields probability strictly below
`2 * exp (-16 * ζ ^ 2 * (log (m + n)) ^ 4 / ε ^ 4)`. -/
theorem achlioptas_mcsherry_opNorm_tail_strict {m n : ℕ} (hmn : 152 ≤ m + n)
    {μ : Fin m × Fin n → Measure ℝ} [∀ p, IsProbabilityMeasure (μ p)]
    {a b : Fin m × Fin n → ℝ} {σ D ε ζ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hD_le : D ≤ (σ / (2 * Real.sqrt 2)) * Real.sqrt (m + n : ℝ) *
      (Real.log (1 + ε) / Real.log (m + n : ℝ)) ^ 2)
    (hM_mat : isCenteredBoundedMatrix μ a b σ D) :
    (Measure.pi μ).real {x : Fin m × Fin n → ℝ |
        2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt (m + n : ℝ) ≤
          ‖Matrix.of fun i j ↦ x (i, j)‖} <
      2 * Real.exp (-16 * ζ ^ 2 * (Real.log (m + n : ℝ)) ^ 4 / ε ^ 4) := by
  set S : ℝ := (m + n : ℝ)
  have hS_ge : (152 : ℝ) ≤ S := by
    have h := (Nat.cast_le (α := ℝ)).mpr hmn; push_cast at h; exact h
  have hlogS_pos : 0 < Real.log S := Real.log_pos (by linarith only [hS_ge])
  rcases le_or_gt D 0 with hD0 | hD_pos
  · have hae0 := opNorm_ae_zero_of_diam_le_zero hD0 hM_mat
    have hS_pos : 0 < S := by linarith only [hS_ge]
    have hT_pos : 0 < 2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt S := by positivity
    have hsub0 : {x : Fin m × Fin n → ℝ |
        2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt S ≤
          ‖Matrix.of fun i j ↦ x (i, j)‖} ⊆
        {x | ¬ ‖Matrix.of fun i j ↦ x (i, j)‖ = 0} := fun x hx h0 ↦ by
      change _ ≤ _ at hx; linarith only [hx, h0, hT_pos]
    have hzero := measure_mono_null hsub0 (ae_iff.mp hae0)
    simp only [Measure.real, hzero, ENNReal.toReal_zero]; positivity
  · refine (achlioptas_mcsherry_tail_log_one_add hmn hε hσ hD_pos hζ.le hD_le hM_mat).trans_lt ?_
    have hlog1e_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith only [hε])
    have hpow_lt : (Real.log (1 + ε)) ^ 4 < ε ^ 4 :=
      pow_lt_pow_left₀ (log_one_add_lt_self hε) hlog1e_pos.le (by decide : (4 : ℕ) ≠ 0)
    have hdiv_lt : 16 * ζ ^ 2 * (Real.log S) ^ 4 / ε ^ 4 <
        16 * ζ ^ 2 * (Real.log S) ^ 4 / (Real.log (1 + ε)) ^ 4 :=
      div_lt_div_of_pos_left (by positivity) (by positivity) hpow_lt
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) zero_lt_two
    linarith only [hdiv_lt,
      show -16 * ζ ^ 2 * (Real.log S) ^ 4 / (Real.log (1 + ε)) ^ 4 =
        -(16 * ζ ^ 2 * (Real.log S) ^ 4 / (Real.log (1 + ε)) ^ 4) by ring,
      show -16 * ζ ^ 2 * (Real.log S) ^ 4 / ε ^ 4 =
        -(16 * ζ ^ 2 * (Real.log S) ^ 4 / ε ^ 4) by ring]

/-- **Achlioptas–McSherry operator-norm upper-tail inequality** (weak deviation): for any
independent centered bounded `m × n` random matrix (`isCenteredBoundedMatrix μ a b σ D`) with
`152 ≤ m + n`, `0 < ε`, `0 < σ`, `0 ≤ ζ`, and range bound `hD_le`, the upper-tail probability is
at most `2 * exp (-16 * ζ ^ 2 * (log (m + n)) ^ 4 / ε ^ 4)`. -/
theorem achlioptas_mcsherry_opNorm_tail {m n : ℕ} (hmn : 152 ≤ m + n)
    {μ : Fin m × Fin n → Measure ℝ} [∀ p, IsProbabilityMeasure (μ p)]
    {a b : Fin m × Fin n → ℝ} {σ D ε ζ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hζ : 0 ≤ ζ)
    (hD_le : D ≤ (σ / (2 * Real.sqrt 2)) * Real.sqrt (m + n : ℝ) *
      (Real.log (1 + ε) / Real.log (m + n : ℝ)) ^ 2)
    (hM_mat : isCenteredBoundedMatrix μ a b σ D) :
    (Measure.pi μ).real {x : Fin m × Fin n → ℝ |
        2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt (m + n : ℝ) ≤
          ‖Matrix.of fun i j ↦ x (i, j)‖} ≤
      2 * Real.exp (-16 * ζ ^ 2 * (Real.log (m + n : ℝ)) ^ 4 / ε ^ 4) := by
  rcases hζ.eq_or_lt with rfl | hζ_pos
  · exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (by norm_num)
  · exact (achlioptas_mcsherry_opNorm_tail_strict hmn hε hσ hζ_pos hD_le hM_mat).le

/-- **Achlioptas–McSherry operator-norm upper-tail inequality** (strict deviation, `0 ≤ σ`):
valid for `0 ≤ σ` with tail bound `2 * exp (-16 * ζ ^ 2 * (log (m + n)) ^ 4 / ε ^ 4)`. -/
theorem achlioptas_mcsherry_opNorm_tail_lt {m n : ℕ} (hmn : 152 ≤ m + n)
    {μ : Fin m × Fin n → Measure ℝ} [∀ p, IsProbabilityMeasure (μ p)]
    {a b : Fin m × Fin n → ℝ} {σ D ε ζ : ℝ} (hε : 0 < ε) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζ)
    (hD_le : D ≤ (σ / (2 * Real.sqrt 2)) * Real.sqrt (m + n : ℝ) *
      (Real.log (1 + ε) / Real.log (m + n : ℝ)) ^ 2)
    (hM_mat : isCenteredBoundedMatrix μ a b σ D) :
    (Measure.pi μ).real {x : Fin m × Fin n → ℝ |
        2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt (m + n : ℝ) <
          ‖Matrix.of fun i j ↦ x (i, j)‖} ≤
      2 * Real.exp (-16 * ζ ^ 2 * (Real.log (m + n : ℝ)) ^ 4 / ε ^ 4) := by
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hae0 := opNorm_ae_zero_of_diam_le_zero (by simpa using hD_le) hM_mat
    have hsub0 : {x : Fin m × Fin n → ℝ |
        2 * Real.sqrt 2 * (1 + ε + ζ) * 0 * Real.sqrt (m + n : ℝ) <
          ‖Matrix.of fun i j ↦ x (i, j)‖} ⊆
        {x | ¬ ‖Matrix.of fun i j ↦ x (i, j)‖ = 0} := fun x hx h0 ↦ by
      change _ < _ at hx; rw [h0] at hx; norm_num at hx
    have hzero := measure_mono_null hsub0 (ae_iff.mp hae0)
    simp only [Measure.real, hzero, ENNReal.toReal_zero]; positivity
  · exact (measureReal_mono (fun _ hx ↦ Set.mem_ofPred.mpr (le_of_lt hx))).trans
      (achlioptas_mcsherry_opNorm_tail hmn hε hσ_pos hζ hD_le hM_mat)

end TailBounds

/-! ### Unbiased Entrywise Poisson Matrix Sparsification -/

section PoissonSparsification

private lemma bernoulli01_isProbabilityMeasure {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal (1 - r) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal r • Measure.dirac (1 : ℝ)) :=
  ⟨by
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hr1) hr0, sub_add_cancel, ENNReal.ofReal_one]⟩

private lemma bernoulli01_integral {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : ℝ → ℝ) :
    ∫ z, h z ∂(ENNReal.ofReal (1 - r) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal r • Measure.dirac (1 : ℝ)) = (1 - r) * h 0 + r * h 1 := by
  have hi0 : Integrable h (ENNReal.ofReal (1 - r) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable h (ENNReal.ofReal r • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hr1),
    ENNReal.toReal_ofReal hr0, smul_eq_mul, smul_eq_mul]

private lemma poissonSparsification_pushforward {m n : ℕ}
    (Ψ : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n → ℝ) (hp : ∀ q, p q ∈ Set.Ioc (0 : ℝ) 1)
    {σ D : ℝ} (hvar : ∀ q, (Ψ q.1 q.2) ^ 2 * (1 - p q) / p q ≤ σ ^ 2)
    (hdiam : ∀ q, |Ψ q.1 q.2| / p q ≤ D) :
    let ν : Fin m × Fin n → Measure ℝ := fun q ↦
      ENNReal.ofReal (1 - p q) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (p q) • Measure.dirac (1 : ℝ)
    let g : Fin m × Fin n → ℝ → ℝ := fun q z ↦
      (if (1 / 2 : ℝ) < z then Ψ q.1 q.2 / p q else 0) - Ψ q.1 q.2
    let μ : Fin m × Fin n → Measure ℝ := fun q ↦ (ν q).map (g q)
    let a : Fin m × Fin n → ℝ := fun q ↦ min (-Ψ q.1 q.2) (Ψ q.1 q.2 / p q - Ψ q.1 q.2)
    let b : Fin m × Fin n → ℝ := fun q ↦ max (-Ψ q.1 q.2) (Ψ q.1 q.2 / p q - Ψ q.1 q.2)
    (∀ q, IsProbabilityMeasure (μ q)) ∧ isCenteredBoundedMatrix μ a b σ D ∧
    ∀ {E : Set (Fin m × Fin n → ℝ)}, MeasurableSet E →
      (Measure.pi ν).real ((fun x q ↦ g q (x q)) ⁻¹' E) = (Measure.pi μ).real E := by
  intro ν g μ a b
  have hν_prob : ∀ q, IsProbabilityMeasure (ν q) := fun q ↦
    bernoulli01_isProbabilityMeasure (hp q).1.le (hp q).2
  have hg_meas : ∀ q, Measurable (g q) := fun q ↦
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const).sub measurable_const
  have hμ_prob : ∀ q, IsProbabilityMeasure (μ q) := fun q ↦
    (Measure.isProbabilityMeasure_map_iff (hg_meas q).aemeasurable).mpr (hν_prob q)
  have hg0 : ∀ q, g q 0 = -Ψ q.1 q.2 := fun q ↦ by simp [g]
  have hg1 : ∀ q, g q 1 = Ψ q.1 q.2 / p q - Ψ q.1 q.2 := fun q ↦ by simp [g]; norm_num
  refine ⟨hμ_prob, ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩, fun {E} hE ↦ ?_⟩
  · simp only [μ, Set.mem_Icc]
    rw [ae_map_iff (hg_meas q).aemeasurable measurableSet_Icc, ae_iff]
    have hP : MeasurableSet {z : ℝ | a q ≤ g q z ∧ g q z ≤ b q} :=
      measurableSet_Icc.preimage (hg_meas q)
    have h0 : a q ≤ g q 0 ∧ g q 0 ≤ b q := by rw [hg0 q]; exact ⟨min_le_left _ _, le_max_left _ _⟩
    have h1 : a q ≤ g q 1 ∧ g q 1 ≤ b q := by
      rw [hg1 q]; exact ⟨min_le_right _ _, le_max_right _ _⟩
    have hd0 : (Measure.dirac (0 : ℝ)) {z | ¬(a q ≤ g q z ∧ g q z ≤ b q)} = 0 :=
      ae_iff.mp ((ae_dirac_iff hP).mpr h0)
    have hd1 : (Measure.dirac (1 : ℝ)) {z | ¬(a q ≤ g q z ∧ g q z ≤ b q)} = 0 :=
      ae_iff.mp ((ae_dirac_iff hP).mpr h1)
    simp only [ν, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, hd0, hd1,
      smul_zero, add_zero]
  · change ∫ y, id y ∂(ν q).map (g q) = 0
    rw [integral_map (hg_meas q).aemeasurable continuous_id.measurable.aestronglyMeasurable,
      bernoulli01_integral (hp q).1.le (hp q).2]
    dsimp only [id]; rw [hg0 q, hg1 q]; field_simp [(hp q).1.ne']; ring
  · dsimp only [μ]
    rw [integral_map (hg_meas q).aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable,
      bernoulli01_integral (hp q).1.le (hp q).2]
    refine (le_of_eq ?_).trans (hvar q)
    rw [hg0 q, hg1 q]; field_simp [(hp q).1.ne']; ring
  · refine (?_ : b q - a q ≤ |Ψ q.1 q.2| / p q).trans (hdiam q)
    dsimp only [a, b]
    rcases le_total (-Ψ q.1 q.2) (Ψ q.1 q.2 / p q - Ψ q.1 q.2) with hle | hge
    · rw [max_eq_right hle, min_eq_left hle,
        show (Ψ q.1 q.2 / p q - Ψ q.1 q.2) - (-Ψ q.1 q.2) = Ψ q.1 q.2 / p q by ring]
      exact div_le_div_of_nonneg_right (le_abs_self _) (hp q).1.le
    · rw [max_eq_left hge, min_eq_right hge,
        show (-Ψ q.1 q.2) - (Ψ q.1 q.2 / p q - Ψ q.1 q.2) = (-Ψ q.1 q.2) / p q by ring]
      exact div_le_div_of_nonneg_right (neg_le_abs _) (hp q).1.le
  · have hG_meas : Measurable (fun (x : Fin m × Fin n → ℝ) q ↦ g q (x q)) :=
      Measurable.of_eval fun q ↦ (hg_meas q).comp (measurable_pi_apply q)
    have hpi_eq : (Measure.pi ν).map (fun x q ↦ g q (x q)) = Measure.pi μ :=
      Measure.pi_map_pi fun q ↦ (hg_meas q).aemeasurable
    simp only [Measure.real, ← hpi_eq, Measure.map_apply hG_meas hE]

/-- **Unbiased Poisson matrix sparsification operator-norm tail bound** (weak deviation):
given `Ψ : Matrix (Fin m) (Fin n) ℝ` (`152 ≤ m + n`) and retention probabilities `p q ∈ (0, 1]`,
if `(Ψ_{jk}) ^ 2 * (1 - p_{jk}) / p_{jk} ≤ σ ^ 2` (`0 < σ`), `|Ψ_{jk}| / p_{jk} ≤ D`, and
`D ≤ (σ / (2 * √2)) * √(m + n) * (log (1 + ε) / log (m + n)) ^ 2`, then under independent
Bernoulli(`p_{jk}`) draws `ν_{jk} = (1 - p_{jk}) δ_0 + p_{jk} δ_1`, the sparse estimator
`Ψ̂_{jk} = (Ψ_{jk} / p_{jk}) 𝟏_{x_{jk} > 1/2}` has upper tail at most
`2 * exp (-16 * ζ ^ 2 * (log (m + n)) ^ 4 / ε ^ 4)`. -/
theorem poissonSparsification_opNorm_tail {m n : ℕ} (hmn : 152 ≤ m + n)
    (Ψ : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n → ℝ) (hp : ∀ q, p q ∈ Set.Ioc (0 : ℝ) 1)
    {σ D ε ζ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hζ : 0 ≤ ζ)
    (hvar : ∀ q, (Ψ q.1 q.2) ^ 2 * (1 - p q) / p q ≤ σ ^ 2)
    (hdiam : ∀ q, |Ψ q.1 q.2| / p q ≤ D)
    (hD_le : D ≤ (σ / (2 * Real.sqrt 2)) * Real.sqrt (m + n : ℝ) *
      (Real.log (1 + ε) / Real.log (m + n : ℝ)) ^ 2) :
    let ν : Fin m × Fin n → Measure ℝ := fun q ↦
      ENNReal.ofReal (1 - p q) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (p q) • Measure.dirac (1 : ℝ)
    (Measure.pi ν).real {x : Fin m × Fin n → ℝ |
        2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt (m + n : ℝ) ≤
          ‖Matrix.of fun i j ↦
            (if (1 / 2 : ℝ) < x (i, j) then Ψ i j / p (i, j) else 0) - Ψ i j‖} ≤
      2 * Real.exp (-16 * ζ ^ 2 * (Real.log (m + n : ℝ)) ^ 4 / ε ^ 4) := by
  intro ν; obtain ⟨hμ_prob, hM_mat, hpush⟩ := poissonSparsification_pushforward Ψ p hp hvar hdiam
  have hE : MeasurableSet {y : Fin m × Fin n → ℝ |
      2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt (m + n : ℝ) ≤
        ‖Matrix.of fun i j ↦ y (i, j)‖} :=
    measurableSet_le measurable_const (matrix_opNorm_convex_lipschitz_meas' 0 0).2.1
  exact (hpush hE).trans_le (achlioptas_mcsherry_opNorm_tail hmn hε hσ hζ hD_le hM_mat)

/-- **Unbiased Poisson matrix sparsification strict upper-tail bound**: when `0 < ζ` and `0 < σ`,
the sparse estimator error has strict upper tail below
`2 * exp (-16 * ζ ^ 2 * (log (m + n)) ^ 4 / ε ^ 4)`. -/
theorem poissonSparsification_opNorm_tail_strict {m n : ℕ} (hmn : 152 ≤ m + n)
    (Ψ : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n → ℝ) (hp : ∀ q, p q ∈ Set.Ioc (0 : ℝ) 1)
    {σ D ε ζ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hvar : ∀ q, (Ψ q.1 q.2) ^ 2 * (1 - p q) / p q ≤ σ ^ 2)
    (hdiam : ∀ q, |Ψ q.1 q.2| / p q ≤ D)
    (hD_le : D ≤ (σ / (2 * Real.sqrt 2)) * Real.sqrt (m + n : ℝ) *
      (Real.log (1 + ε) / Real.log (m + n : ℝ)) ^ 2) :
    let ν : Fin m × Fin n → Measure ℝ := fun q ↦
      ENNReal.ofReal (1 - p q) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (p q) • Measure.dirac (1 : ℝ)
    (Measure.pi ν).real {x : Fin m × Fin n → ℝ |
        2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt (m + n : ℝ) ≤
          ‖Matrix.of fun i j ↦
            (if (1 / 2 : ℝ) < x (i, j) then Ψ i j / p (i, j) else 0) - Ψ i j‖} <
      2 * Real.exp (-16 * ζ ^ 2 * (Real.log (m + n : ℝ)) ^ 4 / ε ^ 4) := by
  intro ν; obtain ⟨hμ_prob, hM_mat, hpush⟩ := poissonSparsification_pushforward Ψ p hp hvar hdiam
  have hE : MeasurableSet {y : Fin m × Fin n → ℝ |
      2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt (m + n : ℝ) ≤
        ‖Matrix.of fun i j ↦ y (i, j)‖} :=
    measurableSet_le measurable_const (matrix_opNorm_convex_lipschitz_meas' 0 0).2.1
  exact (hpush hE).trans_lt (achlioptas_mcsherry_opNorm_tail_strict hmn hε hσ hζ hD_le hM_mat)

/-- **Unbiased Poisson matrix sparsification operator-norm tail bound** (strict deviation):
valid for all `0 ≤ σ` (including exact zero-variance retention `p_{jk} = 1`). -/
theorem poissonSparsification_opNorm_tail_lt {m n : ℕ} (hmn : 152 ≤ m + n)
    (Ψ : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n → ℝ) (hp : ∀ q, p q ∈ Set.Ioc (0 : ℝ) 1)
    {σ D ε ζ : ℝ} (hε : 0 < ε) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζ)
    (hvar : ∀ q, (Ψ q.1 q.2) ^ 2 * (1 - p q) / p q ≤ σ ^ 2)
    (hdiam : ∀ q, |Ψ q.1 q.2| / p q ≤ D)
    (hD_le : D ≤ (σ / (2 * Real.sqrt 2)) * Real.sqrt (m + n : ℝ) *
      (Real.log (1 + ε) / Real.log (m + n : ℝ)) ^ 2) :
    let ν : Fin m × Fin n → Measure ℝ := fun q ↦
      ENNReal.ofReal (1 - p q) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (p q) • Measure.dirac (1 : ℝ)
    (Measure.pi ν).real {x : Fin m × Fin n → ℝ |
        2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt (m + n : ℝ) <
          ‖Matrix.of fun i j ↦
            (if (1 / 2 : ℝ) < x (i, j) then Ψ i j / p (i, j) else 0) - Ψ i j‖} ≤
      2 * Real.exp (-16 * ζ ^ 2 * (Real.log (m + n : ℝ)) ^ 4 / ε ^ 4) := by
  intro ν; obtain ⟨hμ_prob, hM_mat, hpush⟩ := poissonSparsification_pushforward Ψ p hp hvar hdiam
  have hE : MeasurableSet {y : Fin m × Fin n → ℝ |
      2 * Real.sqrt 2 * (1 + ε + ζ) * σ * Real.sqrt (m + n : ℝ) <
        ‖Matrix.of fun i j ↦ y (i, j)‖} :=
    measurableSet_lt measurable_const (matrix_opNorm_convex_lipschitz_meas' 0 0).2.1
  exact (hpush hE).trans_le (achlioptas_mcsherry_opNorm_tail_lt hmn hε hσ hζ hD_le hM_mat)

end PoissonSparsification

/-! ### Sharpness of the Centering Hypothesis -/

section SharpnessWitness

/-- **Sharpness of centering in `achlioptas_mcsherry_opNorm_tail`**: for `k ≥ 76` (`152 ≤ k + k`)
and `c, ε > 0`, `ε ^ 2 ≤ ζ` with `16 * (1 + ε + ζ) ^ 2 ≤ k`, the uncentered product measure
`μ p = Measure.dirac c` satisfies support `[c, c]`, second moment `≤ c ^ 2`, and interval width
`0`, yet `‖Matrix.of (fun _ _ : Fin k ↦ c)‖ = k * c` and the upper-tail probability equals `1`,
strictly exceeding `2 * exp (-16 * ζ ^ 2 * (log (k + k)) ^ 4 / ε ^ 4)`. -/
theorem achlioptas_mcsherry_sharpness_uncentered {k : ℕ} (hk : 76 ≤ k)
    {c ε ζ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hζ : ε ^ 2 ≤ ζ)
    (hk_large : 16 * (1 + ε + ζ) ^ 2 ≤ (k : ℝ)) :
    let μ : Fin k × Fin k → Measure ℝ := fun _ ↦ Measure.dirac c
    (∀ p, ∀ᵐ x ∂μ p, x ∈ Set.Icc c c) ∧
    (∀ p, ∫ x, x ^ 2 ∂μ p ≤ c ^ 2) ∧
    (∀ _p : Fin k × Fin k, c - c ≤ (0 : ℝ)) ∧
    ‖Matrix.of fun (_ _ : Fin k) ↦ c‖ = (k : ℝ) * c ∧
    (Measure.pi μ).real
      {x : Fin k × Fin k → ℝ |
        2 * Real.sqrt 2 * (1 + ε + ζ) * c * Real.sqrt (k + k : ℝ) ≤
          ‖Matrix.of fun i j ↦ x (i, j)‖} = 1 ∧
    2 * Real.exp (-16 * ζ ^ 2 * (Real.log (k + k : ℝ)) ^ 4 / ε ^ 4) < 1 := by
  intro μ
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_const : ‖Matrix.of fun (_ _ : Fin k) ↦ c‖ = (k : ℝ) * c := by
    let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ ↦ c
    apply le_antisymm
    · have htr := l2_opNorm_pow_two_mul_le_trace_mul_transpose_pow (le_rfl : 1 ≤ 1) A
      have htr_eq : ((A * Aᵀ) ^ 1).trace = ((k : ℝ) * c) ^ 2 := by
        simp [A, Function.swap, Matrix.trace, Matrix.mul_apply]; ring
      exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) (htr.trans_eq htr_eq)
    · let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin k) (n := Fin k)).trans
        LinearMap.toContinuousLinearMap A
      let u : EuclideanSpace ℝ (Fin k) := (EuclideanSpace.equiv (Fin k) ℝ).symm (fun _ ↦ 1)
      have hu_sq : ‖u‖ ^ 2 = (k : ℝ) := by rw [EuclideanSpace.norm_sq_eq]; simp [u]
      have hu_pos : 0 < ‖u‖ := by
        by_contra hle
        have h0 : ‖u‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg u)
        rw [h0, zero_pow (by decide)] at hu_sq; linarith only [hk_pos, hu_sq]
      have hTu : T u = ((k : ℝ) * c) • u := by ext i; simp [T, A, u, Matrix.mulVec, dotProduct]
      have hle := ContinuousLinearMap.le_opNorm T u
      rw [hTu, norm_smul, Real.norm_of_nonneg (by positivity), ← Matrix.l2_opNorm_def] at hle
      exact le_of_mul_le_mul_right hle hu_pos
  have hprob_one : (Measure.pi μ).real
      {x : Fin k × Fin k → ℝ |
        2 * Real.sqrt 2 * (1 + ε + ζ) * c * Real.sqrt (k + k : ℝ) ≤
          ‖Matrix.of fun i j ↦ x (i, j)‖} = 1 := by
    have hthresh : 2 * Real.sqrt 2 * (1 + ε + ζ) * c * Real.sqrt (k + k : ℝ) ≤ (k : ℝ) * c := by
      have hsq : (2 * Real.sqrt 2 * (1 + ε + ζ) * Real.sqrt (k + k : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
          Real.sq_sqrt (by positivity : 0 ≤ (k + k : ℝ))]
        nlinarith only [hk_large, hk_pos]
      nlinarith only [le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hk_pos.le hsq, hc]
    let S₀ : Set (Fin k × Fin k → ℝ) := Set.univ.pi fun _ ↦ ({c} : Set ℝ)
    have hS₀_one : (Measure.pi μ).real S₀ = 1 := by
      simp only [Measure.real, S₀, μ, Measure.pi_pi,
        Measure.dirac_apply_of_mem (Set.mem_singleton c), Finset.prod_const_one,
        ENNReal.toReal_one]
    have hsub : S₀ ⊆ {x : Fin k × Fin k → ℝ |
        2 * Real.sqrt 2 * (1 + ε + ζ) * c * Real.sqrt (k + k : ℝ) ≤
          ‖Matrix.of fun i j ↦ x (i, j)‖} := fun x hx ↦ by
      have hx_eq : (Matrix.of fun i j ↦ x (i, j)) = Matrix.of fun _ _ ↦ c := by
        ext i j; exact Set.mem_singleton_iff.mp (hx (i, j) (Set.mem_univ _))
      change _ ≤ ‖Matrix.of fun i j ↦ x (i, j)‖; rw [hx_eq, hnorm_const]; exact hthresh
    exact le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      (hS₀_one.symm.trans_le (measureReal_mono hsub))
  refine ⟨fun _ ↦ by
      simp only [μ, Set.mem_Icc]; rw [ae_dirac_iff measurableSet_Icc]; exact ⟨le_rfl, le_rfl⟩,
    fun _ ↦ by rw [integral_dirac], fun _ ↦ by norm_num, hnorm_const, hprob_one, ?_⟩
  have hk2_ge : (152 : ℝ) ≤ (k + k : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (by omega : 152 ≤ k + k); push_cast at h; exact h
  have hexp1_lt : Real.exp 1 < (k + k : ℝ) := by
    have hhalf : Real.exp (1 / 2) ≤ 2 := exp_le_two_of_le_half le_rfl
    have he1 : Real.exp 1 ≤ 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2 : ℝ), hhalf]
    linarith only [he1, hk2_ge]
  have hlog_gt1 : 1 < Real.log (k + k : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp1_lt
  set X : ℝ := 16 * ζ ^ 2 * (Real.log (k + k : ℝ)) ^ 4 / ε ^ 4
  have hX_ge : 16 ≤ X := by
    have hε4 : ε ^ 4 ≤ ζ ^ 2 := by
      rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (by positivity) hζ 2
    have hlog4 : 1 ≤ (Real.log (k + k : ℝ)) ^ 4 := by
      simpa using pow_le_pow_left₀ zero_le_one hlog_gt1.le 4
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hε4, hlog4]
  have hexp_inv : Real.exp X * Real.exp (-X) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexpX_ge : 17 ≤ Real.exp X := by linarith [Real.add_one_le_exp X, hX_ge]
  have hneg : -16 * ζ ^ 2 * (Real.log (k + k : ℝ)) ^ 4 / ε ^ 4 = -X := by simp only [X]; ring
  rw [hneg]; nlinarith [Real.exp_pos (-X), hexp_inv, hexpX_ge]

end SharpnessWitness

end ProbabilityTheory
