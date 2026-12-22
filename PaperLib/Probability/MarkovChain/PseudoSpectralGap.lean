/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.MixingMcDiarmid
public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import PaperLib.Probability.MarkovChain.SingularGap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Pseudo-Spectral Gap, Mixing-Time Lower Bounds, and Non-Reversible MGF Contraction

Paulin's pseudo-spectral gap $\gamma_{\mathrm{ps}}$ of a finite-state Markov transition matrix,
mixing-time lower bounds on $\gamma_{\mathrm{ps}}$ in terms of pairwise and stationary
total-variation mixing distances (Paulin 2015, Proposition 3.4), left polar singular value
decomposition, and the Schur-complement moment-generating function bound for non-reversible
contractions (Paulin 2015, Lemma 3.8 / Theorem 3.10 core).

## Main declarations

- `ProbabilityTheory.pseudoSpectralGap`, `ProbabilityTheory.pseudoSpectralGap_def`,
  `ProbabilityTheory.pseudoSpectralGap_nonneg`, `ProbabilityTheory.pseudoSpectralGap_le_one`,
  `ProbabilityTheory.le_pseudoSpectralGap`, `ProbabilityTheory.exists_lt_pseudoSpectralGap`,
  `ProbabilityTheory.singularGap_le_pseudoSpectralGap`: Paulin's pseudo-spectral gap
  $\gamma_{\mathrm{ps}}(P, \pi) = \sup_{k \ge 1} (1 - \|P^k\|_{\ell^2_0(\pi)\to\ell^2(\pi)}^2)/k$
  and comparison with `singularGap`.
- `ProbabilityTheory.one_sub_meanZeroL2OpNorm_pow_sq_ge_half_of_pairwiseMixingDist_le_quarter`,
  `ProbabilityTheory.pseudoSpectralGap_ge_inv_two_mul_of_pairwiseMixingDist_le_quarter`,
  `ProbabilityTheory.pseudoSpectralGap_ge_inv_four_mul_of_mixingDist_le_quarter`: lower bounds
  $\gamma_{\mathrm{ps}} \ge 1 / (2 t)$ when $\bar{d}(t) \le 1/4$ and
  $\gamma_{\mathrm{ps}} \ge 1 / (4 t)$ when $d(t) \le 1/4$.
- `ProbabilityTheory.left_polar_decomp`, `ProbabilityTheory.nonrevChainMatrix`,
  `ProbabilityTheory.nonrevChainMatrix_mulVec_eq_sum`,
  `ProbabilityTheory.abstract_nonrev_mgf_bound`: left polar decomposition and multi-step
  Schur-complement MGF contraction for non-reversible similarity matrices.
- `ProbabilityTheory.biasedThreeCycleMatrix`, `ProbabilityTheory.biasedThreeCycleMatrix_apply`,
  `ProbabilityTheory.isStochasticMatrix_biasedThreeCycleMatrix`,
  `ProbabilityTheory.isStationaryMeasure_biasedThreeCycleMatrix`,
  `ProbabilityTheory.not_isReversibleMeasure_biasedThreeCycleMatrix`,
  `ProbabilityTheory.pseudoSpectralGap_biasedThreeCycleMatrix_ge`: concrete non-reversible
  lazy 3-cycle witness on `Fin 3`.

## References

* Feng Zhu, Robert W. Heath Jr., Aritra Mitra, *A Short and Unified Convergence Analysis of the
  SAG, SAGA, and IAG Algorithms*, arXiv:2602.05304 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Pseudo-Spectral Gap -/

section PseudoSpectralGap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Paulin's pseudo-spectral gap of a transition matrix `A` with respect to weights `π`:
$\gamma_{\mathrm{ps}}(A, \pi) = \sup_{k \ge 1} (1 - \|A^k\|_{\ell^2_0(\pi) \to \ell^2(\pi)}^2) / k$
(with `0` inserted so the supremum is always nonnegative). -/
def pseudoSpectralGap (A : Matrix V V ℝ) (π : V → ℝ) : ℝ :=
  sSup (insert 0
    {r : ℝ | ∃ k : ℕ, 0 < k ∧ r = (1 - meanZeroL2OpNorm (A ^ k) π ^ 2) / (k : ℝ)})

/-- Definitional unfolding of `ProbabilityTheory.pseudoSpectralGap`. -/
lemma pseudoSpectralGap_def (A : Matrix V V ℝ) (π : V → ℝ) :
    pseudoSpectralGap A π = sSup (insert 0
      {r : ℝ | ∃ k : ℕ, 0 < k ∧ r = (1 - meanZeroL2OpNorm (A ^ k) π ^ 2) / (k : ℝ)}) := rfl

private lemma bddAbove_pseudoSpectralGap_set (A : Matrix V V ℝ) (π : V → ℝ) :
    BddAbove (insert (0 : ℝ)
      {r : ℝ | ∃ k : ℕ, 0 < k ∧ r = (1 - meanZeroL2OpNorm (A ^ k) π ^ 2) / (k : ℝ)}) := by
  refine ⟨1, ?_⟩
  rintro r (rfl | ⟨k, hk, rfl⟩)
  · exact zero_le_one
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnum : 1 - meanZeroL2OpNorm (A ^ k) π ^ 2 ≤ 1 := by
      linarith [sq_nonneg (meanZeroL2OpNorm (A ^ k) π)]
    exact (div_le_one (by positivity)).mpr (hnum.trans hk1)

/-- The pseudo-spectral gap is always nonnegative. -/
lemma pseudoSpectralGap_nonneg (A : Matrix V V ℝ) (π : V → ℝ) :
    0 ≤ pseudoSpectralGap A π :=
  le_csSup (bddAbove_pseudoSpectralGap_set A π) (Set.mem_insert 0 _)

/-- The pseudo-spectral gap is always at most `1`. -/
lemma pseudoSpectralGap_le_one (A : Matrix V V ℝ) (π : V → ℝ) :
    pseudoSpectralGap A π ≤ 1 :=
  csSup_le (Set.insert_nonempty 0 _) fun r hr ↦ by
    rcases hr with rfl | ⟨k, hk, rfl⟩
    · exact zero_le_one
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hnum : 1 - meanZeroL2OpNorm (A ^ k) π ^ 2 ≤ 1 := by
        linarith [sq_nonneg (meanZeroL2OpNorm (A ^ k) π)]
      exact (div_le_one (by positivity)).mpr (hnum.trans hk1)

/-- Lower bound on `pseudoSpectralGap` from any step `k ≥ 1`. -/
lemma le_pseudoSpectralGap (A : Matrix V V ℝ) (π : V → ℝ) {k : ℕ} (hk : 0 < k) :
    (1 - meanZeroL2OpNorm (A ^ k) π ^ 2) / (k : ℝ) ≤ pseudoSpectralGap A π :=
  le_csSup (bddAbove_pseudoSpectralGap_set A π) (Set.mem_insert_of_mem 0 ⟨k, hk, rfl⟩)

/-- If `0 ≤ γ' < pseudoSpectralGap A π`, there exists `k ≥ 1` witnessing
`γ' < (1 - meanZeroL2OpNorm (A ^ k) π ^ 2) / k`. -/
lemma exists_lt_pseudoSpectralGap {A : Matrix V V ℝ} {π : V → ℝ} {γ' : ℝ}
    (hγ0 : 0 ≤ γ') (hγ : γ' < pseudoSpectralGap A π) :
    ∃ k : ℕ, 0 < k ∧ γ' < (1 - meanZeroL2OpNorm (A ^ k) π ^ 2) / (k : ℝ) := by
  obtain ⟨r, hr, hγr⟩ := (lt_csSup_iff (bddAbove_pseudoSpectralGap_set A π)
    (Set.insert_nonempty 0 _)).mp hγ
  rcases hr with rfl | ⟨k, hk, rfl⟩
  · linarith
  · exact ⟨k, hk, hγr⟩

/-- For a row-stochastic matrix with stationary weight `π ≥ 0`, the singular gap is at most the
pseudo-spectral gap: `singularGap A π ≤ pseudoSpectralGap A π`. -/
theorem singularGap_le_pseudoSpectralGap {A : Matrix V V ℝ} {π : V → ℝ}
    (hA : IsStochasticMatrix A) (hstat : IsStationaryMeasure A π) (hπ : ∀ v, 0 ≤ π v) :
    singularGap A π ≤ pseudoSpectralGap A π := by
  have h1 := le_pseudoSpectralGap A π Nat.one_pos
  simp only [pow_one, Nat.cast_one, div_one] at h1
  have hsg := singularGap_nonneg hA hstat hπ
  have hop := meanZeroL2OpNorm_nonneg A π
  rw [singularGap_def] at hsg ⊢
  nlinarith

end PseudoSpectralGap

/-! ### 2. Mixing-Time Lower Bounds on the Pseudo-Spectral Gap -/

section MixingLowerBound

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma weightedL2Norm_sq_eq_half_sum_sq {π g : V → ℝ}
    (hπ : IsProbDist π) (hg : l2Inner π g (fun _ ↦ 1) = 0) :
    weightedL2Norm π g ^ 2 = (1 / 2 : ℝ) * ∑ x : V, ∑ x' : V, π x * π x' * (g x - g x') ^ 2 := by
  rw [weightedL2Norm_sq hπ.nonneg]
  have hmean : ∑ x : V, π x * g x = 0 := by simpa [l2Inner_def] using hg
  have hexp : ∑ x : V, ∑ x' : V, π x * π x' * (g x - g x') ^ 2 =
      2 * ∑ x : V, π x * (g x) ^ 2 := by
    simp_rw [show ∀ x x' : V, π x * π x' * (g x - g x') ^ 2 =
        (π x * (g x) ^ 2) * π x' - 2 * (π x * g x) * (π x' * g x') + π x * (π x' * (g x') ^ 2)
      from fun x x' ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hπ.sum_eq_one, hmean]
    ring
  rw [hexp]; ring

/-- Paulin's mixing-to-spectral bound: if `pairwiseMixingDist A t ≤ 1 / 4` (`t > 0`) for a
stationary row-stochastic matrix `A`, then `1 / 2 ≤ 1 - meanZeroL2OpNorm (A ^ t) π ^ 2`. -/
theorem one_sub_meanZeroL2OpNorm_pow_sq_ge_half_of_pairwiseMixingDist_le_quarter
    {A : Matrix V V ℝ} {π : V → ℝ} (hA : IsStochasticMatrix A) (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure A π) {t : ℕ} (ht : 0 < t)
    (hmix : pairwiseMixingDist A t ≤ 1 / 4) :
    1 / 2 ≤ 1 - meanZeroL2OpNorm (A ^ t) π ^ 2 := by
  have _ := ht
  have hAt : IsStochasticMatrix (A ^ t) := hA.pow t
  have hstat_t : IsStationaryMeasure (A ^ t) π := hstat.pow t
  have hop_le : meanZeroL2OpNorm (A ^ t) π ≤ 1 / Real.sqrt 2 := by
    refine meanZeroL2OpNorm_le_of_mulVec_le (by positivity) fun f hf ↦ ?_
    have hAtf_mean : l2Inner π ((A ^ t) *ᵥ f) (fun _ ↦ 1) = 0 :=
      l2Inner_mulVec_one_eq_zero hstat_t hf
    have hpt (x x' : V) :
        (((A ^ t) *ᵥ f) x - ((A ^ t) *ᵥ f) x') ^ 2 ≤
          (1 / 2 : ℝ) * ∑ y : V, ((A ^ t) x y + (A ^ t) x' y) * (f y) ^ 2 := by
      have hdiff : ((A ^ t) *ᵥ f) x - ((A ^ t) *ᵥ f) x' =
          ∑ y : V, ((A ^ t) x y - (A ^ t) x' y) * f y := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
      have habs_le : |((A ^ t) *ᵥ f) x - ((A ^ t) *ᵥ f) x'| ≤
          ∑ y : V, Real.sqrt |(A ^ t) x y - (A ^ t) x' y| *
            (Real.sqrt |(A ^ t) x y - (A ^ t) x' y| * |f y|) := by
        rw [hdiff]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
        rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun y : V ↦ Real.sqrt |(A ^ t) x y - (A ^ t) x' y|)
        (fun y : V ↦ Real.sqrt |(A ^ t) x y - (A ^ t) x' y| * |f y|)
      have hsq1 : (∑ y : V, (Real.sqrt |(A ^ t) x y - (A ^ t) x' y|) ^ 2) ≤ 1 / 2 := by
        simp_rw [Real.sq_sqrt (abs_nonneg _)]
        have htv := (tvDistVec_pow_le_pairwiseMixingDist A t x x').trans hmix
        rw [tvDistVec_apply] at htv
        linarith
      have hsq2 : (∑ y : V, (Real.sqrt |(A ^ t) x y - (A ^ t) x' y| * |f y|) ^ 2) ≤
          ∑ y : V, ((A ^ t) x y + (A ^ t) x' y) * (f y) ^ 2 := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (abs_sub _ _).trans_eq
          (by rw [abs_of_nonneg (hAt.nonneg x y), abs_of_nonneg (hAt.nonneg x' y)])
      have hsq_le : (((A ^ t) *ᵥ f) x - ((A ^ t) *ᵥ f) x') ^ 2 ≤
          (∑ y : V, (Real.sqrt |(A ^ t) x y - (A ^ t) x' y|) ^ 2) *
          (∑ y : V, (Real.sqrt |(A ^ t) x y - (A ^ t) x' y| * |f y|) ^ 2) :=
        (sq_abs _).symm.trans_le
          ((pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans hcs)
      exact hsq_le.trans ((mul_le_mul hsq1 hsq2
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)))
    have hnorm_sq : weightedL2Norm π ((A ^ t) *ᵥ f) ^ 2 ≤ (1 / 2 : ℝ) * weightedL2Norm π f ^ 2 := by
      rw [weightedL2Norm_sq_eq_half_sum_sq hπ hAtf_mean, weightedL2Norm_sq hπ.nonneg]
      calc (1 / 2 : ℝ) * ∑ x : V, ∑ x' : V, π x * π x' * (((A ^ t) *ᵥ f) x - ((A ^ t) *ᵥ f) x') ^ 2
          ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ x' : V,
              π x * π x' * ((1 / 2 : ℝ) * ∑ y : V, ((A ^ t) x y + (A ^ t) x' y) * (f y) ^ 2) := by
            gcongr with x _ x' _
            · exact mul_nonneg (hπ.nonneg x) (hπ.nonneg x')
            · exact hpt x x'
        _ = (1 / 2 : ℝ) * ∑ y : V,
              (∑ x : V, ∑ x' : V,
                π x * π x' * ((1 / 2 : ℝ) * ((A ^ t) x y + (A ^ t) x' y))) * (f y) ^ 2 := by
            congr 1
            have hswap :
                (∑ x : V, ∑ x' : V,
                  π x * π x' * ((1 / 2 : ℝ) * ∑ y : V, ((A ^ t) x y + (A ^ t) x' y) * (f y) ^ 2)) =
                ∑ x : V, ∑ y : V, ∑ x' : V,
                  (π x * π x' * ((1 / 2 : ℝ) * ((A ^ t) x y + (A ^ t) x' y))) * (f y) ^ 2 := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              trans (∑ x' : V, ∑ y : V,
                (π x * π x' * ((1 / 2 : ℝ) * ((A ^ t) x y + (A ^ t) x' y))) * (f y) ^ 2)
              · refine Finset.sum_congr rfl fun x' _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ ↦ by ring
              · exact Finset.sum_comm
            rw [hswap, Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
        _ = (1 / 2 : ℝ) * ∑ y : V, π y * (f y) ^ 2 := by
            have hstat_y (y : V) : ∑ x : V, π x * (A ^ t) x y = π y := by
              have hy := congrFun ((isStationaryMeasure_iff (A ^ t) π).mp hstat_t) y
              simpa [Matrix.vecMul, dotProduct] using hy
            have hsum_y (y : V) :
                ∑ x : V, ∑ x' : V,
                  π x * π x' * ((1 / 2 : ℝ) * ((A ^ t) x y + (A ^ t) x' y)) = π y := by
              calc ∑ x : V, ∑ x' : V, π x * π x' * ((1 / 2 : ℝ) * ((A ^ t) x y + (A ^ t) x' y))
                  = (1 / 2 : ℝ) * (∑ x : V, ∑ x' : V, (π x * (A ^ t) x y) * π x' +
                      ∑ x : V, ∑ x' : V, π x * (π x' * (A ^ t) x' y)) := by
                    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun x _ ↦ ?_
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun x' _ ↦ by ring
                _ = (1 / 2 : ℝ) * ((∑ x : V, π x * (A ^ t) x y) * (∑ x' : V, π x') +
                      (∑ x : V, π x) * (∑ x' : V, π x' * (A ^ t) x' y)) := by
                    congr 1; congr 1
                    · rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum]
                    · rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum]
                _ = π y := by rw [hstat_y y, hπ.sum_eq_one]; ring
            congr 1
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hsum_y y]
    have hsq_rhs : ((1 / Real.sqrt 2) * weightedL2Norm π f) ^ 2 =
        (1 / 2 : ℝ) * weightedL2Norm π f ^ 2 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    exact (sq_le_sq₀ (weightedL2Norm_nonneg π _)
      (mul_nonneg (by positivity) (weightedL2Norm_nonneg π f))).mp (hnorm_sq.trans_eq hsq_rhs.symm)
  have hsq : meanZeroL2OpNorm (A ^ t) π ^ 2 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ (meanZeroL2OpNorm_nonneg (A ^ t) π) hop_le 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at this
  linarith

/-- Paulin's Proposition 3.4(i): if `pairwiseMixingDist A t ≤ 1 / 4` (`t > 0`), then
`1 / (2 * t) ≤ pseudoSpectralGap A π`. -/
theorem pseudoSpectralGap_ge_inv_two_mul_of_pairwiseMixingDist_le_quarter
    {A : Matrix V V ℝ} {π : V → ℝ} (hA : IsStochasticMatrix A) (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure A π) {t : ℕ} (ht : 0 < t)
    (hmix : pairwiseMixingDist A t ≤ 1 / 4) :
    1 / (2 * (t : ℝ)) ≤ pseudoSpectralGap A π := by
  have hhalf :=
    one_sub_meanZeroL2OpNorm_pow_sq_ge_half_of_pairwiseMixingDist_le_quarter hA hπ hstat ht hmix
  have hle := le_pseudoSpectralGap A π ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  calc 1 / (2 * (t : ℝ)) = (1 / 2 : ℝ) / (t : ℝ) := by ring
    _ ≤ (1 - meanZeroL2OpNorm (A ^ t) π ^ 2) / (t : ℝ) :=
        div_le_div_of_nonneg_right hhalf ht_pos.le
    _ ≤ pseudoSpectralGap A π := hle

/-- Paulin's Proposition 3.4(ii): if `mixingDist A π t ≤ 1 / 4` (`t > 0`), then
`1 / (4 * t) ≤ pseudoSpectralGap A π`. -/
theorem pseudoSpectralGap_ge_inv_four_mul_of_mixingDist_le_quarter
    {A : Matrix V V ℝ} {π : V → ℝ} (hA : IsStochasticMatrix A) (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure A π) {t : ℕ} (ht : 0 < t)
    (hmix : mixingDist A π t ≤ 1 / 4) :
    1 / (4 * (t : ℝ)) ≤ pseudoSpectralGap A π := by
  have hpair_t : pairwiseMixingDist A t ≤ 1 / 2 :=
    (pairwiseMixingDist_le_two_mul_mixingDist A π t).trans (by linarith)
  have hpair_2t : pairwiseMixingDist A (2 * t) ≤ 1 / 4 :=
    (pairwiseMixingDist_mul_le_pow hA.nonneg hA.row_sum 2 t).trans
      ((pow_le_pow_left₀ (pairwiseMixingDist_nonneg A t) hpair_t 2).trans_eq (by norm_num))
  have h2t : 0 < 2 * t := by omega
  have h :=
    pseudoSpectralGap_ge_inv_two_mul_of_pairwiseMixingDist_le_quarter hA hπ hstat h2t hpair_2t
  simpa [Nat.cast_mul, mul_assoc, show (2 : ℝ) * (2 * (t : ℝ)) = 4 * (t : ℝ) by ring] using h

end MixingLowerBound

/-! ### 3. Left Polar SVD and One-Step Non-Reversible MGF Bound -/

section NonrevPolarMGF

private lemma exp_sub_one_le_div {t : ℝ} (ht : t < 1) : Real.exp t - 1 ≤ t / (1 - t) := by
  have h1 : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos t) (sub_pos.mpr ht), ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-t)]
  linarith [show (1 - t)⁻¹ - 1 = t / (1 - t) by field_simp [(sub_pos.mpr ht).ne']; ring]

private lemma exp_sub_one_sq_le_sq_div {u t : ℝ} (hut : |u| ≤ t) (ht : t < 1) :
    (Real.exp u - 1) ^ 2 ≤ u ^ 2 / (1 - t) ^ 2 := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht
  have habs : |Real.exp u - 1| ≤ |u| / (1 - t) := by
    by_cases hu : u ≤ 0
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu)), abs_of_nonpos hu,
        le_div_iff₀ h1]; nlinarith [Real.add_one_le_exp u, abs_nonneg u]
    · push Not at hu
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu.le)), abs_of_pos hu]
      exact le_trans (exp_sub_one_le_div (lt_of_le_of_lt (le_trans (le_abs_self u) hut) ht))
        (div_le_div_of_nonneg_left hu.le h1 (by linarith [le_abs_self u]))
  simpa [div_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma exp_sub_one_sub_le_sq_div {u t : ℝ} (hut : |u| ≤ t) (ht : t < 1) :
    Real.exp u - 1 - u ≤ u ^ 2 / (2 * (1 - t)) := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht
  have hderiv : ∀ (c x : ℝ),
      deriv (fun y : ℝ ↦ y ^ 2 / (2 * c) - Real.exp y + 1 + y) x = x / c - Real.exp x + 1 :=
    fun c x ↦ (by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * c)) (x / c) x :=
        ((hasDerivAt_pow 2 x).div_const (2 * c)).congr_deriv (by
          by_cases hc : c = 0 <;> [simp [hc]; (field_simp [hc]; ring)])
      simpa [Pi.add_def, Pi.sub_def] using
        ((hsq.sub (Real.hasDerivAt_exp x)).add_const 1).add (hasDerivAt_id' x) :
        HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * c) - Real.exp y + 1 + y)
          (x / c - Real.exp x + 1) x).deriv
  by_cases hu : u ≤ 0
  · have h0 := (antitone_of_deriv_nonpos (f := fun y : ℝ ↦ y ^ 2 / (2 * 1) - Real.exp y + 1 + y)
      (by fun_prop) fun x ↦ by rw [hderiv 1 x, div_one]; linarith [Real.add_one_le_exp x]) hu
    simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, add_zero] at h0
    have hle : u ^ 2 / (2 * 1) ≤ u ^ 2 / (2 * (1 - t)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg u, le_trans (abs_nonneg u) hut]
    linarith
  · push Not at hu
    have hge := (monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (f := fun y : ℝ ↦ y ^ 2 / (2 * (1 - t)) - Real.exp y + 1 + y) (by fun_prop) (by fun_prop)
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [hderiv (1 - t) x]
        linarith [le_trans (exp_sub_one_le_div (lt_trans hx.2 ht))
          (div_le_div_of_nonneg_left hx.1.le h1 (by linarith [hx.2]))])
      ⟨le_rfl, le_trans (abs_nonneg u) hut⟩ ⟨hu.le, le_trans (le_abs_self u) hut⟩ hu.le
    simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, zero_sub, neg_add_cancel,
      add_zero] at hge
    linarith

private lemma schur_coeff_ineq {lam t : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (ht0 : 0 ≤ t) (ht : 5 * t < 1 - lam ^ 2) :
    (1 - lam + lam * t) / (1 - lam) *
      (1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t))) ≤ 2 / (1 - lam ^ 2 - 5 * t) := by
  set α : ℝ := 1 - lam ^ 2; set u : ℝ := 1 - lam; set c : ℝ := t / α
  have hu0 : 0 < u := sub_pos.mpr hlam1
  have hα_eq : α = u * (2 - u) := by simp only [α, u]; ring
  have hα_pos : 0 < α := by simp only [α]; nlinarith
  have hc0 : 0 ≤ c := div_nonneg ht0 hα_pos.le
  have ht_eq : t = c * α := (div_mul_cancel₀ t hα_pos.ne').symm
  have hc5 : 5 * c < 1 := by
    rw [show 5 * c = 5 * t / α by simp only [c]; ring, div_lt_one hα_pos]; exact ht
  have ht_le_c : t ≤ c := by rw [ht_eq]; simp only [α]; nlinarith
  have h1t : 0 < 1 - t := by linarith
  have h12c : 0 < 1 - 2 * c := by linarith
  have h15c : 0 < 1 - 5 * c := by linarith
  have h1_lam_t : u * (1 - 2 * c) ≤ 1 - lam - t := by
    rw [ht_eq, hα_eq, show 1 - lam - c * (u * (2 - u)) = u * (1 - c * (2 - u)) by
      simp only [u]; ring]; nlinarith
  have h1_lam_t_pos : 0 < 1 - lam - t := lt_of_lt_of_le (mul_pos hu0 h12c) h1_lam_t
  rw [show (1 - lam + lam * t) / (1 - lam) *
      (1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t))) =
      ((1 - lam + lam * t) * (1 + lam - t)) / (2 * (1 - lam) * (1 - t) * (1 - lam - t)) by
        field_simp [hu0.ne', h1t.ne', h1_lam_t_pos.ne']; ring,
    div_le_div_iff₀ (by positivity) (sub_pos.mpr ht)]
  have hbound1 : 1 - lam + lam * t ≤ u * (1 + 2 * c) := by
    have h1 : 1 - lam + lam * t ≤ u + t := by simp only [u]; nlinarith
    have h2 : u + t = u * (1 + c * (2 - u)) := by rw [ht_eq, hα_eq]; ring
    nlinarith
  calc (1 - lam + lam * t) * (1 + lam - t) * (α - 5 * t)
      ≤ u ^ 2 * (2 - u) ^ 2 * (1 - 5 * c) * (1 + 2 * c) := by
        rw [show α - 5 * t = u * (2 - u) * (1 - 5 * c) by rw [ht_eq, hα_eq]; ring]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul hbound1 (show 1 + lam - t ≤ 2 - u by
            simp only [u]; linarith) (by linarith) (by nlinarith))
          (mul_nonneg (mul_nonneg hu0.le (by simp only [u]; linarith)) h15c.le)).trans_eq (by ring)
    _ ≤ 4 * u ^ 2 * (1 - c) * (1 - 2 * c) := by
        have h1 := mul_le_mul_of_nonneg_right (show (2 - u) ^ 2 ≤ 4 by simp only [u]; nlinarith)
          (mul_nonneg (sq_nonneg u) (mul_nonneg h15c.le (show 0 ≤ 1 + 2 * c by linarith)))
        have h2 := mul_le_mul_of_nonneg_left
          (show (1 - 5 * c) * (1 + 2 * c) ≤ (1 - c) * (1 - 2 * c) by nlinarith)
          (by positivity : 0 ≤ 4 * u ^ 2)
        linarith
    _ ≤ 2 * (2 * (1 - lam) * (1 - t) * (1 - lam - t)) := by
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul (show 1 - c ≤ 1 - t by linarith) h1_lam_t (mul_pos hu0 h12c).le h1t.le)
          (by positivity : 0 ≤ 4 * u)
        simp only [u] at this ⊢; linarith

private lemma schur_sum_le_one {S : Type*} [Fintype S] {w g : S → ℝ} {lam r M : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hw_norm : ∑ s : S, (w s) ^ 2 = 1)
    (hmean : ∑ s : S, (w s) ^ 2 * g s = 0) (hbound : ∀ s : S, |g s| ≤ M)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (ht : 5 * (r * M) < 1 - lam ^ 2) :
    let σ_sq : ℝ := ∑ s : S, (w s) ^ 2 * (g s) ^ 2
    let δ : ℝ := 2 * σ_sq * r ^ 2 / (1 - lam ^ 2 - 5 * (r * M))
    (∀ s : S, 0 < (1 + δ) - lam * Real.exp (r * g s)) ∧
      (1 - lam) * ∑ s : S, (w s) ^ 2 * Real.exp (r * g s) /
        ((1 + δ) - lam * Real.exp (r * g s)) ≤ 1 := by
  intro σ_sq δ; set t : ℝ := r * M; set K : ℝ := 1 + δ; set D0 : ℝ := 1 - lam + δ
  have ht0 : 0 ≤ t := mul_nonneg hr hM
  have ht_lt1 : t < 1 := by nlinarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht_lt1
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1lam_t : 0 < 1 - lam - t := by nlinarith
  have hσ_nonneg : 0 ≤ σ_sq := Finset.sum_nonneg fun s _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hδ_nonneg : 0 ≤ δ := div_nonneg (by positivity) (sub_pos.mpr ht).le
  have hD0_pos : 0 < D0 := by positivity
  have hu_le : ∀ s : S, |r * g s| ≤ t := fun s ↦ by
    rw [abs_mul, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left (hbound s) hr
  have hDs_ge : ∀ s : S, (1 - lam - t) / (1 - t) ≤ K - lam * Real.exp (r * g s) := fun s ↦ by
    have hx := le_trans (sub_le_sub_right
      (Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hu_le s))) 1) (exp_sub_one_le_div ht_lt1)
    rw [show (1 - lam - t) / (1 - t) = (1 - lam) - lam * (t / (1 - t)) by
      field_simp [h1t.ne']; ring]
    have := mul_le_mul_of_nonneg_left hx hlam0
    linarith [show K - lam * Real.exp (r * g s) = (1 - lam) + δ - lam * (Real.exp (r * g s) - 1) by
      simp only [K]; ring]
  have hDs_pos : ∀ s : S, 0 < K - lam * Real.exp (r * g s) := fun s ↦
    lt_of_lt_of_le (div_pos h1lam_t h1t) (hDs_ge s)
  refine ⟨hDs_pos, ?_⟩
  suffices hsum_le : ∑ s : S, (w s) ^ 2 *
      ((1 - lam) * Real.exp (r * g s) / (K - lam * Real.exp (r * g s)) - 1) ≤ 0 by
    have hexp : ∑ s : S, (w s) ^ 2 *
        ((1 - lam) * Real.exp (r * g s) / (K - lam * Real.exp (r * g s)) - 1) =
        (1 - lam) * (∑ s : S, (w s) ^ 2 * Real.exp (r * g s) /
          (K - lam * Real.exp (r * g s))) - 1 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw_norm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hsplit : ∀ s : S, (1 - lam) * Real.exp (r * g s) / (K - lam * Real.exp (r * g s)) - 1 =
      (1 / D0) * ((Real.exp (r * g s) - 1) +
        lam * (Real.exp (r * g s) - 1) ^ 2 / (K - lam * Real.exp (r * g s)) -
        δ * (D0 / (K - lam * Real.exp (r * g s)))) := fun s ↦ by
    field_simp [hD0_pos.ne', (hDs_pos s).ne']
    rw [show K - lam * Real.exp (r * g s) = D0 - lam * (Real.exp (r * g s) - 1) by
      simp only [K, D0]; ring]; simp only [D0]; ring
  simp_rw [hsplit, ← mul_assoc, mul_comm _ (1 / D0), mul_assoc, ← Finset.mul_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hD0_pos.le) ?_
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hterm1 : ∑ s : S, (w s) ^ 2 * (Real.exp (r * g s) - 1) ≤ r ^ 2 * σ_sq / (2 * (1 - t)) := by
    rw [show ∑ s : S, (w s) ^ 2 * (Real.exp (r * g s) - 1) =
        ∑ s : S, (w s) ^ 2 * (Real.exp (r * g s) - 1 - r * g s) from by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [show ∑ s : S, (w s) ^ 2 * (r * g s) = r * ∑ s : S, (w s) ^ 2 * g s from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hmean, mul_zero,
        sub_zero]]
    exact (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (exp_sub_one_sub_le_sq_div (hu_le s) ht_lt1) (sq_nonneg _)).trans_eq (by
        simp only [σ_sq]; rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hterm2 : ∑ s : S, (w s) ^ 2 * (lam * (Real.exp (r * g s) - 1) ^ 2 /
      (K - lam * Real.exp (r * g s))) ≤ r ^ 2 * σ_sq * (lam / ((1 - t) * (1 - lam - t))) :=
    (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (exp_sub_one_sq_le_sq_div (hu_le s) ht_lt1) hlam0)
      (div_pos h1lam_t h1t) (hDs_ge s)) (sq_nonneg _)).trans_eq (by
        simp only [σ_sq]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [h1t.ne', h1lam_t.ne'])
  have hterm3 : δ * ((1 - lam) / (1 - lam + lam * t)) ≤
      ∑ s : S, (w s) ^ 2 * (δ * (D0 / (K - lam * Real.exp (r * g s)))) := by
    rw [show δ * ((1 - lam) / (1 - lam + lam * t)) =
        ∑ s : S, (w s) ^ 2 * (δ * ((1 - lam) / (1 - lam + lam * t))) from by
      rw [← Finset.sum_mul, hw_norm, one_mul]]
    refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ hδ_nonneg) (sq_nonneg _)
    have hDs_le : K - lam * Real.exp (r * g s) ≤ D0 + lam * t := by
      have : -t ≤ Real.exp (r * g s) - 1 := by
        linarith [neg_le.mp (abs_le.mp (hu_le s)).1, Real.add_one_le_exp (r * g s)]
      rw [show K - lam * Real.exp (r * g s) = D0 - lam * (Real.exp (r * g s) - 1) by
        simp only [K, D0]; ring]; nlinarith
    refine le_trans ?_ (div_le_div_of_nonneg_left hD0_pos.le (hDs_pos s) hDs_le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hltδ : 0 ≤ lam * t * δ := by positivity
    simp only [D0]; nlinarith
  have hpos : 0 < 1 - lam + lam * t := by positivity
  have h1' : 1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t)) ≤
      ((1 - lam) / (1 - lam + lam * t)) * (2 / (1 - lam ^ 2 - 5 * t)) := by
    have hmul := mul_le_mul_of_nonneg_left (schur_coeff_ineq hlam0 hlam1 ht0 ht)
      (div_nonneg h1lam.le hpos.le)
    rwa [show (1 - lam) / (1 - lam + lam * t) * ((1 - lam + lam * t) / (1 - lam) *
        (1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t)))) =
        1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t)) by
      field_simp [h1lam.ne', hpos.ne']] at hmul
  have hfinal := (mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ r ^ 2 * σ_sq)).trans_eq
    (by simp only [δ, t]; ring : r ^ 2 * σ_sq * (((1 - lam) / (1 - lam + lam * t)) *
      (2 / (1 - lam ^ 2 - 5 * t))) = δ * ((1 - lam) / (1 - lam + lam * t)))
  linarith [show r ^ 2 * σ_sq / (2 * (1 - t)) + r ^ 2 * σ_sq * (lam / ((1 - t) * (1 - lam - t))) =
    r ^ 2 * σ_sq * (1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t))) by ring]

section PolarHelpers

variable {S : Type*} [Fintype S]

private lemma dotProduct_mulVec_symm {M : Matrix S S ℝ} (hM : Mᵀ = M) (x y : S → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct (M *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM]

private lemma dotProduct_self_nonneg (x : S → ℝ) : 0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun s _ ↦ mul_self_nonneg (x s)

private lemma abs_dotProduct_le_sqrt (x y : S → ℝ) :
    |dotProduct x y| ≤ Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (dotProduct_self_nonneg x), Real.sq_sqrt (dotProduct_self_nonneg y)]
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

private lemma psd_gram_norm_sq_le (X : Matrix S S ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hXXt : ∀ z : S → ℝ, dotProduct z ((X * Xᵀ) *ᵥ z) ≤ C * dotProduct z z)
    (x : S → ℝ) :
    dotProduct ((Xᵀ * X) *ᵥ x) ((Xᵀ * X) *ᵥ x) ≤ C ^ 2 * dotProduct x x := by
  have hXt_bound : ∀ y : S → ℝ, dotProduct (Xᵀ *ᵥ y) (Xᵀ *ᵥ y) ≤ C * dotProduct y y := fun y ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, dotProduct_comm]
    exact hXXt y
  have hX_bound : ∀ z : S → ℝ, dotProduct (X *ᵥ z) (X *ᵥ z) ≤ C * dotProduct z z := fun z ↦ by
    by_cases h0 : dotProduct (X *ᵥ z) (X *ᵥ z) = 0
    · rw [h0]; exact mul_nonneg hC (dotProduct_self_nonneg z)
    have hpos : 0 < dotProduct (X *ᵥ z) (X *ᵥ z) :=
      lt_of_le_of_ne (dotProduct_self_nonneg _) (Ne.symm h0)
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_le_sqrt z (Xᵀ *ᵥ (X *ᵥ z))) 2
    rw [sq_abs, show dotProduct z (Xᵀ *ᵥ (X *ᵥ z)) = dotProduct (X *ᵥ z) (X *ᵥ z) from by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          dotProduct_comm], mul_pow, Real.sq_sqrt (dotProduct_self_nonneg _),
      Real.sq_sqrt (dotProduct_self_nonneg _)] at hsq1
    have := le_trans hsq1
      (mul_le_mul_of_nonneg_left (hXt_bound (X *ᵥ z)) (dotProduct_self_nonneg z))
    nlinarith
  rw [← Matrix.mulVec_mulVec]
  exact (le_trans (hXt_bound (X *ᵥ x)) (mul_le_mul_of_nonneg_left (hX_bound x) hC)).trans_eq
    (by ring)

variable [DecidableEq S]

private lemma schur_one_step_quad_le {R : Matrix S S ℝ} {w g : S → ℝ}
    {lam r M : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hw_norm : ∑ s : S, (w s) ^ 2 = 1)
    (hR_quad : ∀ z : S → ℝ,
      dotProduct z (R *ᵥ z) ≤ (1 - lam) * (dotProduct w z) ^ 2 + lam * dotProduct z z)
    (hmean : ∑ s : S, (w s) ^ 2 * g s = 0) (hbound : ∀ s : S, |g s| ≤ M)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (ht : 5 * (r * M) < 1 - lam ^ 2) (y : S → ℝ) :
    let σ_sq : ℝ := ∑ s : S, (w s) ^ 2 * (g s) ^ 2
    let δ : ℝ := 2 * σ_sq * r ^ 2 / (1 - lam ^ 2 - 5 * (r * M))
    dotProduct y ((Matrix.diagonal (fun s ↦ Real.exp (r * g s / 2)) * R *
        Matrix.diagonal (fun s ↦ Real.exp (r * g s / 2))) *ᵥ y) ≤
      Real.exp δ * dotProduct y y := by
  intro σ_sq δ
  obtain ⟨hDs_pos, hschur⟩ := schur_sum_le_one hlam0 hlam1 hw_norm hmean hbound hr hM ht
  set K : ℝ := 1 + δ; set D_half : Matrix S S ℝ := Matrix.diagonal (fun s ↦ Real.exp (r * g s / 2))
  set z : S → ℝ := D_half *ᵥ y
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec_symm (Matrix.diagonal_transpose _)]
  have hexp_sq : ∀ s : S, Real.exp (r * g s / 2) ^ 2 = Real.exp (r * g s) := fun s ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hz_norm : dotProduct z z = ∑ s : S, Real.exp (r * g s) * (y s) ^ 2 := by
    simp only [dotProduct, z, D_half, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← hexp_sq s]; ring
  have hcs_z : (dotProduct w z) ^ 2 ≤
      (∑ s : S, (w s) ^ 2 * Real.exp (r * g s) / (K - lam * Real.exp (r * g s))) *
      (∑ s : S, (K - lam * Real.exp (r * g s)) * (y s) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s : S ↦ w s * Real.exp (r * g s / 2) / Real.sqrt (K - lam * Real.exp (r * g s)))
      (fun s : S ↦ Real.sqrt (K - lam * Real.exp (r * g s)) * y s)
    rwa [show (∑ s : S, (w s * Real.exp (r * g s / 2) / Real.sqrt (K - lam * Real.exp (r * g s))) *
            (Real.sqrt (K - lam * Real.exp (r * g s)) * y s)) = dotProduct w z from by
          simp only [dotProduct, z, D_half, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun s _ ↦ by field_simp [(Real.sqrt_pos.mpr (hDs_pos s)).ne'],
        show (∑ s : S, (w s * Real.exp (r * g s / 2) /
            Real.sqrt (K - lam * Real.exp (r * g s))) ^ 2) =
            ∑ s : S, (w s) ^ 2 * Real.exp (r * g s) / (K - lam * Real.exp (r * g s)) from
          Finset.sum_congr rfl fun s _ ↦ by
            rw [div_pow, mul_pow, Real.sq_sqrt (hDs_pos s).le, hexp_sq s],
        show (∑ s : S, (Real.sqrt (K - lam * Real.exp (r * g s)) * y s) ^ 2) =
            ∑ s : S, (K - lam * Real.exp (r * g s)) * (y s) ^ 2 from
          Finset.sum_congr rfl fun s _ ↦ by rw [mul_pow, Real.sq_sqrt (hDs_pos s).le]] at hcs
  have hmul : (1 - lam) * (dotProduct w z) ^ 2 ≤
      ∑ s : S, (K - lam * Real.exp (r * g s)) * (y s) ^ 2 :=
    le_trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs_z (sub_pos.mpr hlam1).le)
      ((mul_le_mul_of_nonneg_right hschur
        (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hDs_pos s).le (sq_nonneg _))).trans_eq (one_mul _))
  have hrew : (∑ s : S, (K - lam * Real.exp (r * g s)) * (y s) ^ 2) +
      lam * dotProduct z z = K * dotProduct y y := by
    rw [hz_norm, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact le_trans (hR_quad z) (le_trans
    (by linarith : (1 - lam) * (dotProduct w z) ^ 2 + lam * dotProduct z z ≤ K * dotProduct y y)
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp δ]) (dotProduct_self_nonneg y)))

private lemma dotProduct_orth_mulVec {U : Matrix S S ℝ} (hU : Uᵀ * U = 1) (x y : S → ℝ) :
    dotProduct (U *ᵥ x) (U *ᵥ y) = dotProduct x y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]

private lemma quad_le_of_orth_diag {U : Matrix S S ℝ} (hU_left : Uᵀ * U = 1)
    (hU_right : U * Uᵀ = 1) {σ : S → ℝ} (hσ_nn : ∀ k, 0 ≤ σ k)
    {w : S → ℝ} (hww : dotProduct w w = 1)
    (hRw : (U * Matrix.diagonal σ * Uᵀ) *ᵥ w = w)
    {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hquad_orth : ∀ y : S → ℝ, dotProduct w y = 0 →
      (∑ k : S, (σ k) ^ 2 * ((Uᵀ *ᵥ y) k) ^ 2) ≤ lam ^ 2 * dotProduct y y)
    (x : S → ℝ) :
    dotProduct x ((U * Matrix.diagonal σ * Uᵀ) *ᵥ x) ≤
      (1 - lam) * (dotProduct w x) ^ 2 + lam * dotProduct x x := by
  let R : Matrix S S ℝ := U * Matrix.diagonal σ * Uᵀ
  have hR_symm : Rᵀ = R := by
    simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  let a := dotProduct w x
  let y := x - a • w
  have hwy : dotProduct w y = 0 := by
    simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, hww, mul_one, a, sub_self]
  have hx_norm : dotProduct x x = a ^ 2 + dotProduct y y := by
    conv_lhs => rw [show x = a • w + y by simp [y]]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, hww, hwy, dotProduct_comm y w, hwy]
    simp only [smul_eq_mul]; ring
  have hx_quad : dotProduct x (R *ᵥ x) = a ^ 2 + dotProduct y (R *ᵥ y) := by
    conv_lhs => rw [show x = a • w + y by simp [y]]
    have hwy' : dotProduct w (R *ᵥ y) = 0 := by
      rw [dotProduct_mulVec_symm hR_symm, hRw, hwy]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hRw, add_dotProduct, dotProduct_add,
      dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
      hww, hwy', dotProduct_comm y w, hwy]; simp only [smul_eq_mul]; ring
  let z := Uᵀ *ᵥ y
  have hzz : dotProduct z z = dotProduct y y :=
    dotProduct_orth_mulVec (by rw [Matrix.transpose_transpose]; exact hU_right) y y
  have hy_R : dotProduct y (R *ᵥ y) = ∑ k : S, σ k * (z k) ^ 2 := by
    rw [show dotProduct y (R *ᵥ y) = dotProduct z (Matrix.diagonal σ *ᵥ z) from by
      simp only [R, z, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]]
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hy_le : dotProduct y (R *ᵥ y) ≤ lam * dotProduct y y := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : S ↦ σ k * z k) (fun k : S ↦ z k)
    rw [show (∑ k : S, σ k * z k * z k) = dotProduct y (R *ᵥ y) from by
          rw [hy_R]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        show (∑ k : S, (σ k * z k) ^ 2) = ∑ k : S, (σ k) ^ 2 * (z k) ^ 2 from
          Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow],
        show (∑ k : S, (z k) ^ 2) = dotProduct y y from by rw [← hzz]; simp [dotProduct, sq]]
      at hcs
    exact le_of_sq_le_sq ((le_trans hcs (mul_le_mul_of_nonneg_right (hquad_orth y hwy)
      (dotProduct_self_nonneg y))).trans_eq (by ring))
      (mul_nonneg hlam0 (dotProduct_self_nonneg y))
  have _ := hσ_nn
  have _ := hU_left
  rw [hx_quad]; nlinarith

private lemma svd_two_sided_decomp {B : Matrix S S ℝ} {w : S → ℝ} {lam : ℝ}
    (hB_w : B *ᵥ w = w) (hBt_w : Bᵀ *ᵥ w = w) (hw_norm : ∑ s : S, (w s) ^ 2 = 1)
    (hlam0 : 0 ≤ lam) (hB_gap : ∀ x : S → ℝ, dotProduct w x = 0 →
      dotProduct (B *ᵥ x) (B *ᵥ x) ≤ lam ^ 2 * dotProduct x x) :
    ∃ (Q U : Matrix S S ℝ) (σ : S → ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      (∀ k, 0 ≤ σ k) ∧ B = Q * Matrix.diagonal σ * Uᵀ ∧
      (Matrix.diagonal (fun k ↦ Real.sqrt (σ k)) *ᵥ (Qᵀ *ᵥ w) = Qᵀ *ᵥ w) ∧
      (Matrix.diagonal (fun k ↦ Real.sqrt (σ k)) *ᵥ (Uᵀ *ᵥ w) = Uᵀ *ᵥ w) ∧
      (∀ x : S → ℝ, dotProduct x ((Q * Matrix.diagonal σ * Qᵀ) *ᵥ x) ≤
        (1 - lam) * (dotProduct w x) ^ 2 + lam * dotProduct x x) ∧
      (∀ x : S → ℝ, dotProduct x ((U * Matrix.diagonal σ * Uᵀ) *ᵥ x) ≤
        (1 - lam) * (dotProduct w x) ^ 2 + lam * dotProduct x x) := by
  let M₀ : Matrix S S ℝ := Bᵀ * B
  have hM₀_herm : M₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [M₀, Matrix.transpose_mul]
  let U : Matrix S S ℝ := (hM₀_herm.eigenvectorUnitary : Matrix S S ℝ)
  let μ : S → ℝ := hM₀_herm.eigenvalues
  have hU_left : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hM₀_herm.eigenvectorUnitary
  have hU_right : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hM₀_herm.eigenvectorUnitary
  have hM₀_spec : M₀ = U * Matrix.diagonal μ * Uᵀ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM₀_herm.spectral_theorem
  have hBU_gram : (B * U)ᵀ * (B * U) = Matrix.diagonal μ := by
    calc (B * U)ᵀ * (B * U) = Uᵀ * M₀ * U := by simp [M₀, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * (U * Matrix.diagonal μ * Uᵀ) * U := by rw [hM₀_spec]
      _ = (Uᵀ * U) * Matrix.diagonal μ * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal μ := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  have hμ_nonneg : ∀ k : S, 0 ≤ μ k := fun k ↦ by
    have hdiag := congrFun (congrFun hBU_gram k) k
    rw [Matrix.mul_apply] at hdiag
    simp only [Matrix.transpose_apply, Matrix.diagonal_apply_eq] at hdiag
    rw [← hdiag]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((B * U) i k)
  let σ : S → ℝ := fun k ↦ Real.sqrt (μ k)
  have hσ_nn : ∀ k, 0 ≤ σ k := fun k ↦ Real.sqrt_nonneg _
  have hσ_sq : ∀ k : S, (σ k) ^ 2 = μ k := fun k ↦ Real.sq_sqrt (hμ_nonneg k)
  let sPos : Set S := {k : S | 0 < σ k}
  let v : S → EuclideanSpace ℝ S := fun k ↦
    (WithLp.equiv 2 (S → ℝ)).symm (fun i ↦ (σ k)⁻¹ * (B * U) i k)
  have hv_orth : Orthonormal ℝ (sPos.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨j, hj⟩ ⟨k, hk⟩
    have hj' : 0 < σ j := hj
    have hk' : 0 < σ k := hk
    have hgram := congrFun (congrFun hBU_gram j) k
    rw [Matrix.mul_apply] at hgram
    simp only [Matrix.transpose_apply, Matrix.diagonal_apply] at hgram
    simp only [Set.domRestrict_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, v]
    change (∑ x : S, ((σ k)⁻¹ * (B * U) x k) * ((σ j)⁻¹ * (B * U) x j)) =
      if (⟨j, hj⟩ : sPos) = ⟨k, hk⟩ then 1 else 0
    have hsum : (∑ i : S, ((σ k)⁻¹ * (B * U) i k) * ((σ j)⁻¹ * (B * U) i j)) =
        (σ j)⁻¹ * (σ k)⁻¹ * ∑ i : S, (B * U) i j * (B * U) i k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hgram]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, ← hσ_sq j]
      field_simp [hj'.ne']
    · have hjk' : (⟨j, hj⟩ : sPos) ≠ ⟨k, hk⟩ := fun h ↦ hjk (Subtype.ext_iff.mp h)
      simp [hjk, hjk']
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let Q : Matrix S S ℝ := Matrix.of fun i k ↦ b k i
  have hQ_orth : Qᵀ * Q = 1 := by
    ext j k
    have horth := (orthonormal_iff_ite.mp b.orthonormal) j k
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at horth
    simp_rw [mul_comm ((b k).ofLp _)] at horth
    simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using horth
  have hQ_right : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ_orth
  have hQσ : Q * Matrix.diagonal σ = B * U := by
    ext i k
    simp only [Matrix.mul_diagonal, Q, Matrix.of_apply]
    by_cases hk : 0 < σ k
    · have hbk : (b k).ofLp i = (σ k)⁻¹ * (B * U) i k :=
        congrFun (congrArg WithLp.ofLp (hb k hk)) i
      rw [hbk]; field_simp [hk.ne']
    · have hσ0 : σ k = 0 := le_antisymm (not_lt.mp hk) (Real.sqrt_nonneg _)
      have hcol0 : ∑ j : S, ((B * U) j k) ^ 2 = 0 := by
        have hd := congrFun (congrFun hBU_gram k) k
        rw [Matrix.mul_apply] at hd
        simp only [Matrix.transpose_apply, Matrix.diagonal_apply_eq] at hd
        rw [← hσ_sq k, hσ0] at hd
        simpa [sq] using hd
      have hBU0 : (B * U) i k = 0 := sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hcol0 i (Finset.mem_univ i))
      rw [hσ0, mul_zero, hBU0]
  have hB_svd : B = Q * Matrix.diagonal σ * Uᵀ := by
    calc B = B * (U * Uᵀ) := by rw [hU_right, Matrix.mul_one]
      _ = (B * U) * Uᵀ := by rw [Matrix.mul_assoc]
      _ = (Q * Matrix.diagonal σ) * Uᵀ := by rw [hQσ]
  have hM₀_w : M₀ *ᵥ w = w := by simp only [M₀, ← Matrix.mulVec_mulVec, hB_w, hBt_w]
  have hdiag_U_w : ∀ k, (Uᵀ *ᵥ w) k ≠ 0 → μ k = 1 := fun k hk ↦ by
    have hmul : Uᵀ *ᵥ (M₀ *ᵥ w) = Uᵀ *ᵥ w := congrArg (Uᵀ *ᵥ ·) hM₀_w
    rw [hM₀_spec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_left,
      Matrix.one_mul, ← Matrix.mulVec_mulVec] at hmul
    exact mul_right_cancel₀ hk (by simpa [Matrix.mulVec_diagonal] using congrFun hmul k)
  have hU_rt_w : Matrix.diagonal (fun k ↦ Real.sqrt (σ k)) *ᵥ (Uᵀ *ᵥ w) = Uᵀ *ᵥ w := by
    ext k; simp only [Matrix.mulVec_diagonal]
    by_cases hk : (Uᵀ *ᵥ w) k = 0 <;> [simp [hk]; simp [σ, hdiag_U_w k hk]]
  have hU_diag_w : Matrix.diagonal σ *ᵥ (Uᵀ *ᵥ w) = Uᵀ *ᵥ w := by
    ext k; simp only [Matrix.mulVec_diagonal]
    by_cases hk : (Uᵀ *ᵥ w) k = 0 <;> [simp [hk]; simp [σ, hdiag_U_w k hk]]
  have hRU_w : (U * Matrix.diagonal σ * Uᵀ) *ᵥ w = w := by
    simp only [← Matrix.mulVec_mulVec]; rw [hU_diag_w, Matrix.mulVec_mulVec, hU_right,
      Matrix.one_mulVec]
  have hBBt_spec : B * Bᵀ = Q * Matrix.diagonal μ * Qᵀ := by
    have hBt_svd : Bᵀ = U * Matrix.diagonal σ * Qᵀ := by
      rw [hB_svd]; simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    calc B * Bᵀ = (Q * Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal σ * Qᵀ) := by
          rw [← hB_svd, ← hBt_svd]
      _ = Q * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal σ * Matrix.diagonal σ) * Qᵀ := by
          rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal μ * Qᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          exact congrArg (fun d ↦ Q * Matrix.diagonal d * Qᵀ)
            (funext fun k ↦ by rw [← sq, hσ_sq])
  have hBBt_w : (B * Bᵀ) *ᵥ w = w := by simp only [← Matrix.mulVec_mulVec, hBt_w, hB_w]
  have hdiag_Q_w : ∀ k, (Qᵀ *ᵥ w) k ≠ 0 → μ k = 1 := fun k hk ↦ by
    have hmul : Qᵀ *ᵥ ((B * Bᵀ) *ᵥ w) = Qᵀ *ᵥ w := congrArg (Qᵀ *ᵥ ·) hBBt_w
    rw [hBBt_spec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ_orth,
      Matrix.one_mul, ← Matrix.mulVec_mulVec] at hmul
    exact mul_right_cancel₀ hk (by simpa [Matrix.mulVec_diagonal] using congrFun hmul k)
  have hQ_rt_w : Matrix.diagonal (fun k ↦ Real.sqrt (σ k)) *ᵥ (Qᵀ *ᵥ w) = Qᵀ *ᵥ w := by
    ext k; simp only [Matrix.mulVec_diagonal]
    by_cases hk : (Qᵀ *ᵥ w) k = 0 <;> [simp [hk]; simp [σ, hdiag_Q_w k hk]]
  have hQ_diag_w : Matrix.diagonal σ *ᵥ (Qᵀ *ᵥ w) = Qᵀ *ᵥ w := by
    ext k; simp only [Matrix.mulVec_diagonal]
    by_cases hk : (Qᵀ *ᵥ w) k = 0 <;> [simp [hk]; simp [σ, hdiag_Q_w k hk]]
  have hRQ_w : (Q * Matrix.diagonal σ * Qᵀ) *ᵥ w = w := by
    simp only [← Matrix.mulVec_mulVec]; rw [hQ_diag_w, Matrix.mulVec_mulVec, hQ_right,
      Matrix.one_mulVec]
  have hww : dotProduct w w = 1 := by simpa [dotProduct, sq] using hw_norm
  have hBt_gap : ∀ z : S → ℝ, dotProduct w z = 0 →
      dotProduct (Bᵀ *ᵥ z) (Bᵀ *ᵥ z) ≤ lam ^ 2 * dotProduct z z := by
    intro z hwz
    have hwBtz : dotProduct w (Bᵀ *ᵥ z) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hB_w, hwz]
    have hcs : dotProduct (Bᵀ *ᵥ z) (Bᵀ *ᵥ z) ≤
        Real.sqrt (dotProduct z z) *
          Real.sqrt (dotProduct (B *ᵥ (Bᵀ *ᵥ z)) (B *ᵥ (Bᵀ *ᵥ z))) := by
      have hid : dotProduct (Bᵀ *ᵥ z) (Bᵀ *ᵥ z) = dotProduct z (B *ᵥ (Bᵀ *ᵥ z)) := by
        rw [Matrix.dotProduct_mulVec (Bᵀ *ᵥ z) Bᵀ z, ← Matrix.mulVec_transpose Bᵀ (Bᵀ *ᵥ z),
          Matrix.transpose_transpose, dotProduct_comm]
      rw [hid]
      exact (le_abs_self _).trans (abs_dotProduct_le_sqrt _ _)
    have hstep := hB_gap (Bᵀ *ᵥ z) hwBtz
    have hsq : dotProduct (Bᵀ *ᵥ z) (Bᵀ *ᵥ z) ^ 2 ≤
        dotProduct z z * (lam ^ 2 * dotProduct (Bᵀ *ᵥ z) (Bᵀ *ᵥ z)) := by
      calc dotProduct (Bᵀ *ᵥ z) (Bᵀ *ᵥ z) ^ 2
          ≤ (Real.sqrt (dotProduct z z) *
              Real.sqrt (dotProduct (B *ᵥ (Bᵀ *ᵥ z)) (B *ᵥ (Bᵀ *ᵥ z)))) ^ 2 :=
            pow_le_pow_left₀ (dotProduct_self_nonneg _) hcs 2
        _ = dotProduct z z * dotProduct (B *ᵥ (Bᵀ *ᵥ z)) (B *ᵥ (Bᵀ *ᵥ z)) := by
            rw [mul_pow, Real.sq_sqrt (dotProduct_self_nonneg _),
              Real.sq_sqrt (dotProduct_self_nonneg _)]
        _ ≤ dotProduct z z * (lam ^ 2 * dotProduct (Bᵀ *ᵥ z) (Bᵀ *ᵥ z)) :=
            mul_le_mul_of_nonneg_left hstep (dotProduct_self_nonneg _)
    rcases (dotProduct_self_nonneg (Bᵀ *ᵥ z)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg (sq_nonneg _) (dotProduct_self_nonneg _)
    · have hmul : dotProduct (Bᵀ *ᵥ z) (Bᵀ *ᵥ z) * dotProduct (Bᵀ *ᵥ z) (Bᵀ *ᵥ z) ≤
          (lam ^ 2 * dotProduct z z) * dotProduct (Bᵀ *ᵥ z) (Bᵀ *ᵥ z) := by
        nlinarith [show dotProduct (Bᵀ *ᵥ z) (Bᵀ *ᵥ z) ^ 2 =
          dotProduct (Bᵀ *ᵥ z) (Bᵀ *ᵥ z) * dotProduct (Bᵀ *ᵥ z) (Bᵀ *ᵥ z) by ring]
      exact le_of_mul_le_mul_right hmul hpos
  have hquad_U : ∀ y : S → ℝ, dotProduct w y = 0 →
      (∑ k : S, (σ k) ^ 2 * ((Uᵀ *ᵥ y) k) ^ 2) ≤ lam ^ 2 * dotProduct y y := by
    intro y hwy
    have hBy : B *ᵥ y = Q *ᵥ (Matrix.diagonal σ *ᵥ (Uᵀ *ᵥ y)) := by
      rw [hB_svd]; simp only [← Matrix.mulVec_mulVec]
    have hnorm : dotProduct (B *ᵥ y) (B *ᵥ y) = ∑ k : S, (σ k) ^ 2 * ((Uᵀ *ᵥ y) k) ^ 2 := by
      rw [hBy, dotProduct_orth_mulVec hQ_orth]
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact hnorm.symm.trans_le (hB_gap y hwy)
  have hquad_Q : ∀ y : S → ℝ, dotProduct w y = 0 →
      (∑ k : S, (σ k) ^ 2 * ((Qᵀ *ᵥ y) k) ^ 2) ≤ lam ^ 2 * dotProduct y y := by
    intro y hwy
    have hBty : Bᵀ *ᵥ y = U *ᵥ (Matrix.diagonal σ *ᵥ (Qᵀ *ᵥ y)) := by
      rw [show Bᵀ = U * Matrix.diagonal σ * Qᵀ by
        rw [hB_svd]; simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]]
      simp only [← Matrix.mulVec_mulVec]
    have hnorm : dotProduct (Bᵀ *ᵥ y) (Bᵀ *ᵥ y) = ∑ k : S, (σ k) ^ 2 * ((Qᵀ *ᵥ y) k) ^ 2 := by
      rw [hBty, dotProduct_orth_mulVec hU_left]
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact hnorm.symm.trans_le (hBt_gap y hwy)
  exact ⟨Q, U, σ, hQ_orth, hQ_right, hU_left, hU_right, hσ_nn, hB_svd, hQ_rt_w, hU_rt_w,
    quad_le_of_orth_diag hQ_orth hQ_right hσ_nn hww hRQ_w hlam0 hquad_Q,
    quad_le_of_orth_diag hU_left hU_right hσ_nn hww hRU_w hlam0 hquad_U⟩

/-- Left polar decomposition `B = U_orth * R` and `R = S_rt * S_rt` for a general real matrix
fixing `w` on both sides (`B *ᵥ w = w`, `Bᵀ *ᵥ w = w`). -/
theorem left_polar_decomp {B : Matrix S S ℝ} {w : S → ℝ} {lam : ℝ}
    (hB_w : B *ᵥ w = w) (hBt_w : Bᵀ *ᵥ w = w) (hw_norm : ∑ s : S, (w s) ^ 2 = 1)
    (hlam0 : 0 ≤ lam) (hB_gap : ∀ x : S → ℝ, dotProduct w x = 0 →
      dotProduct (B *ᵥ x) (B *ᵥ x) ≤ lam ^ 2 * dotProduct x x) :
    ∃ R S_rt U_orth : Matrix S S ℝ,
      Rᵀ = R ∧ S_rtᵀ = S_rt ∧ S_rt * S_rt = R ∧ B = U_orth * R ∧
      U_orthᵀ * U_orth = 1 ∧ R *ᵥ w = w ∧ S_rt *ᵥ w = w ∧ ∀ x : S → ℝ,
        dotProduct x (R *ᵥ x) ≤ (1 - lam) * (dotProduct w x) ^ 2 + lam * dotProduct x x := by
  obtain ⟨Q, U, σ, hQ_orth, _, hU_left, hU_right, hσ_nn, hB_svd, _, hU_rt_w, _, hR_quad⟩ :=
    svd_two_sided_decomp hB_w hBt_w hw_norm hlam0 hB_gap
  let R : Matrix S S ℝ := U * Matrix.diagonal σ * Uᵀ
  let S_rt : Matrix S S ℝ := U * Matrix.diagonal (fun k ↦ Real.sqrt (σ k)) * Uᵀ
  let U_orth : Matrix S S ℝ := Q * Uᵀ
  have hS_sq : S_rt * S_rt = R := by
    simp only [S_rt, R, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU_left, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    exact congrArg (fun d ↦ U * (Matrix.diagonal d * Uᵀ))
      (funext fun k ↦ Real.mul_self_sqrt (hσ_nn k))
  have hS_w : S_rt *ᵥ w = w := by
    simp only [S_rt, ← Matrix.mulVec_mulVec]; rw [hU_rt_w, Matrix.mulVec_mulVec, hU_right,
      Matrix.one_mulVec]
  have hR_w : R *ᵥ w = w := by rw [← hS_sq, ← Matrix.mulVec_mulVec, hS_w, hS_w]
  refine ⟨R, S_rt, U_orth, ?_, ?_, hS_sq, ?_, ?_, hR_w, hS_w, hR_quad⟩
  · simp [R, Matrix.transpose_mul, Matrix.mul_assoc]
  · simp [S_rt, Matrix.transpose_mul, Matrix.mul_assoc]
  · calc B = Q * Matrix.diagonal σ * Uᵀ := hB_svd
      _ = (Q * Uᵀ) * (U * Matrix.diagonal σ * Uᵀ) := by
          simp [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU_left]
  · calc U_orthᵀ * U_orth = U * (Qᵀ * Q) * Uᵀ := by
          simp [U_orth, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQ_orth, Matrix.mul_one, hU_right]

/-- Alternating diagonal-and-transition matrix product
$\mathrm{diag}(d_0) B \mathrm{diag}(d_1) B \cdots B \mathrm{diag}(d_m)$ used in Paulin's
non-reversible moment-generating function contraction bound. -/
def nonrevChainMatrix (B : Matrix S S ℝ) :
    ∀ {m : ℕ}, (Fin (m + 1) → S → ℝ) → Matrix S S ℝ
  | 0, d => Matrix.diagonal (d 0)
  | _ + 1, d => Matrix.diagonal (d 0) * B * nonrevChainMatrix B (fun i ↦ d i.succ)

private def nonrevRightChain (A_L A_R : Matrix S S ℝ) :
    ∀ {m : ℕ}, (Fin (m + 1) → S → ℝ) → Matrix S S ℝ
  | 0, c => A_R * Matrix.diagonal (c 0) * A_Rᵀ
  | _ + 1, c => (A_R * Matrix.diagonal (c 0) * A_L) *
      nonrevRightChain A_L A_R (fun i ↦ c i.succ)

private lemma nonrevChainMatrix_succ_mulVec_eq (A_L A_R : Matrix S S ℝ) {w u : S → ℝ}
    (hARw : A_Rᵀ *ᵥ u = w) :
    ∀ {m : ℕ} (d : Fin (m + 2) → S → ℝ),
      nonrevChainMatrix (A_L * A_R) d *ᵥ w =
        Matrix.diagonal (d 0) *ᵥ
          (A_L *ᵥ (nonrevRightChain A_L A_R (fun i ↦ d i.succ) *ᵥ u))
  | 0, d => by
      dsimp only [nonrevChainMatrix, nonrevRightChain]
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hARw]
  | m + 1, d => by
      have hih := nonrevChainMatrix_succ_mulVec_eq A_L A_R hARw (fun i : Fin (m + 2) ↦ d i.succ)
      conv_lhs => rw [nonrevChainMatrix]
      conv_rhs => rw [nonrevRightChain]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hih]
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]

private lemma dotProduct_nonrevRightChain_le {A_L A_R : Matrix S S ℝ} :
    ∀ {m : ℕ} (c : Fin (m + 1) → S → ℝ) (C : Fin (m + 1) → ℝ)
      (_hstep : ∀ i (x : S → ℝ),
        dotProduct ((A_R * Matrix.diagonal (c i) * A_L) *ᵥ x)
          ((A_R * Matrix.diagonal (c i) * A_L) *ᵥ x) ≤ (C i) ^ 2 * dotProduct x x)
      (_hlast : ∀ (x : S → ℝ),
        dotProduct ((A_R * Matrix.diagonal (c (Fin.last m)) * A_Rᵀ) *ᵥ x)
          ((A_R * Matrix.diagonal (c (Fin.last m)) * A_Rᵀ) *ᵥ x) ≤
          (C (Fin.last m)) ^ 2 * dotProduct x x)
      (x : S → ℝ),
      dotProduct (nonrevRightChain A_L A_R c *ᵥ x)
        (nonrevRightChain A_L A_R c *ᵥ x) ≤ (∏ i : Fin (m + 1), C i) ^ 2 * dotProduct x x
  | 0, c, C, _, hlast, x => by
      dsimp only [nonrevRightChain]; simpa using hlast x
  | m + 1, c, C, hstep, hlast, x => by
      let tail := nonrevRightChain A_L A_R (fun i : Fin (m + 1) ↦ c i.succ)
      rw [show nonrevRightChain A_L A_R c *ᵥ x =
          (A_R * Matrix.diagonal (c 0) * A_L) *ᵥ (tail *ᵥ x) by
        dsimp only [nonrevRightChain, tail]; simp only [← Matrix.mulVec_mulVec],
        Fin.prod_univ_succ, mul_pow]
      exact (le_trans (hstep 0 (tail *ᵥ x)) (mul_le_mul_of_nonneg_left
        (dotProduct_nonrevRightChain_le (fun i : Fin (m + 1) ↦ c i.succ)
          (fun i : Fin (m + 1) ↦ C i.succ) (fun i ↦ hstep i.succ) hlast x)
        (sq_nonneg _))).trans_eq (by ring)

theorem nonrevChainMatrix_mulVec_eq_sum (B : Matrix S S ℝ) (w : S → ℝ) :
    ∀ {m : ℕ} (d : Fin (m + 1) → S → ℝ) (s : S),
      (nonrevChainMatrix B d *ᵥ w) s =
        ∑ p : Fin (m + 1) → S, if p 0 = s then
          (∏ i : Fin m, B (p i.castSucc) (p i.succ)) * w (p (Fin.last m)) *
            ∏ i : Fin (m + 1), d i (p i) else 0
  | 0, d, s => by
      have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) S)
        (fun p : Fin 1 → S ↦ if p 0 = s then w (p 0) * d 0 (p 0) else 0)
        (fun x : S ↦ if x = s then w x * d 0 x else 0) (fun _ ↦ rfl)
      simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, one_mul, mul_one,
        Fin.last_zero]; rw [heq]; dsimp only [nonrevChainMatrix]
      simp [Matrix.mulVec_diagonal, mul_comm]
  | m + 1, d, s => by
      have hih := nonrevChainMatrix_mulVec_eq_sum B w (fun i : Fin (m + 1) ↦ d i.succ)
      dsimp only [nonrevChainMatrix]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct,
        show (∑ t : S, B s t * ((nonrevChainMatrix B fun i : Fin (m + 1) ↦ d i.succ) *ᵥ w) t) =
            ∑ q : Fin (m + 1) → S, B s (q 0) * ((∏ i : Fin m, B (q i.castSucc) (q i.succ)) *
              w (q (Fin.last m)) * ∏ i : Fin (m + 1), d i.succ (q i)) from by
          simp_rw [hih, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte],
        Finset.mul_sum]
      symm; rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 2) ↦ S)).symm _
        (fun x : S × (Fin (m + 1) → S) ↦ if x.1 = s then
          (B x.1 (x.2 0) * ∏ i : Fin m, B (x.2 i.castSucc) (x.2 i.succ)) *
            w (x.2 (Fin.last m)) * (d 0 x.1 * ∏ i : Fin (m + 1), d i.succ (x.2 i)) else 0)
        (fun p ↦ by
          simp only [Fin.consEquiv_symm_apply, Fin.prod_univ_succ, Fin.castSucc_zero,
            Fin.succ_zero_eq_one, Fin.castSucc_succ, Fin.tail, Fin.succ_last]),
        Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [DecidableEq S] in
private lemma dotProduct_mulVec_quad_eq (A D : Matrix S S ℝ) (y : S → ℝ) :
    dotProduct (A *ᵥ y) (D *ᵥ (A *ᵥ y)) = dotProduct y ((Aᵀ * D * A) *ᵥ y) := by
  rw [dotProduct_comm (A *ᵥ y), Matrix.dotProduct_mulVec (D *ᵥ (A *ᵥ y)) A y,
    ← Matrix.mulVec_transpose A (D *ᵥ (A *ᵥ y)), Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_comm]

omit [DecidableEq S] in
private lemma quad_transpose_mul_self_le (X : Matrix S S ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hXXt : ∀ z : S → ℝ, dotProduct z ((X * Xᵀ) *ᵥ z) ≤ C * dotProduct z z)
    (y : S → ℝ) :
    dotProduct y ((Xᵀ * X) *ᵥ y) ≤ C * dotProduct y y := by
  let v := X *ᵥ y
  have h1 : dotProduct y ((Xᵀ * X) *ᵥ y) = dotProduct v v := by
    dsimp only [v]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y Xᵀ (X *ᵥ y),
      ← Matrix.mulVec_transpose Xᵀ y, Matrix.transpose_transpose]
  have hbil : dotProduct v v = dotProduct y (Xᵀ *ᵥ v) := by
    dsimp only [v]
    rw [dotProduct_comm (X *ᵥ y), Matrix.dotProduct_mulVec v X y,
      ← Matrix.mulVec_transpose X v, dotProduct_comm]
  have hnorm_Xt : dotProduct (Xᵀ *ᵥ v) (Xᵀ *ᵥ v) = dotProduct v ((X * Xᵀ) *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec (Xᵀ *ᵥ v) Xᵀ v, ← Matrix.mulVec_transpose Xᵀ (Xᵀ *ᵥ v),
      Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, dotProduct_comm]
  have hcs : dotProduct v v ≤
      Real.sqrt (dotProduct y y) * Real.sqrt (dotProduct v ((X * Xᵀ) *ᵥ v)) := by
    rw [hbil, ← hnorm_Xt]
    exact (le_abs_self _).trans (abs_dotProduct_le_sqrt _ _)
  have hXt_nn : 0 ≤ dotProduct v ((X * Xᵀ) *ᵥ v) := by
    rw [← hnorm_Xt]; exact dotProduct_self_nonneg _
  have hsq : dotProduct v v ^ 2 ≤ (C * dotProduct y y) * dotProduct v v := by
    calc dotProduct v v ^ 2
        ≤ (Real.sqrt (dotProduct y y) * Real.sqrt (dotProduct v ((X * Xᵀ) *ᵥ v))) ^ 2 :=
          pow_le_pow_left₀ (dotProduct_self_nonneg _) hcs 2
      _ = dotProduct y y * dotProduct v ((X * Xᵀ) *ᵥ v) := by
          rw [mul_pow, Real.sq_sqrt (dotProduct_self_nonneg _), Real.sq_sqrt hXt_nn]
      _ ≤ dotProduct y y * (C * dotProduct v v) :=
          mul_le_mul_of_nonneg_left (hXXt v) (dotProduct_self_nonneg _)
      _ = (C * dotProduct y y) * dotProduct v v := by ring
  rw [h1]
  rcases (dotProduct_self_nonneg v).eq_or_lt with h0 | hpos
  · have hy_nn : 0 ≤ dotProduct y y := dotProduct_self_nonneg y
    have hv_nn : 0 ≤ dotProduct v v := dotProduct_self_nonneg v
    rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by linarith [(show dotProduct v v ^ 2 =
      dotProduct v v * dotProduct v v by ring)]) hpos

theorem abstract_nonrev_mgf_bound {B : Matrix S S ℝ} {w : S → ℝ} {lam : ℝ}
    (hB_w : B *ᵥ w = w) (hBt_w : Bᵀ *ᵥ w = w) (hw_norm : ∑ s : S, (w s) ^ 2 = 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hB_gap : ∀ x : S → ℝ, dotProduct w x = 0 →
      dotProduct (B *ᵥ x) (B *ᵥ x) ≤ lam ^ 2 * dotProduct x x)
    {m : ℕ} (g : Fin (m + 1) → S → ℝ) {r M : ℝ}
    (hmean : ∀ i, ∑ s : S, (w s) ^ 2 * g i s = 0) (hbound : ∀ i s, |g i s| ≤ M)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (ht : 5 * (r * M) < 1 - lam ^ 2) :
    dotProduct w (nonrevChainMatrix B (fun i s ↦ Real.exp (r * g i s)) *ᵥ w) ≤
      Real.exp (2 * (∑ i : Fin (m + 1), ∑ s : S, (w s) ^ 2 * (g i s) ^ 2) * r ^ 2 /
        (1 - lam ^ 2 - 5 * (r * M))) := by
  obtain ⟨Q, U, σ, hQ_left, hQ_right, hU_left, hU_right, hσ_nn, hB_svd, hQ_rt_w, hU_rt_w,
    hRQ_quad, hRU_quad⟩ := svd_two_sided_decomp hB_w hBt_w hw_norm hlam0 hB_gap
  let σ_rt : S → ℝ := fun k ↦ Real.sqrt (σ k)
  let A_L : Matrix S S ℝ := Q * Matrix.diagonal σ_rt
  let A_R : Matrix S S ℝ := Matrix.diagonal σ_rt * Uᵀ
  have hB_fac : B = A_L * A_R := by
    calc B = Q * Matrix.diagonal σ * Uᵀ := hB_svd
      _ = A_L * A_R := by
          simp only [A_L, A_R, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal σ_rt),
            Matrix.diagonal_mul_diagonal]
          exact congrArg (fun d ↦ Q * (Matrix.diagonal d * Uᵀ))
            (funext fun k ↦ (Real.mul_self_sqrt (hσ_nn k)).symm)
  have hALw : A_L *ᵥ (Qᵀ *ᵥ w) = w := by
    simp only [A_L, ← Matrix.mulVec_mulVec]; rw [hQ_rt_w, Matrix.mulVec_mulVec, hQ_right,
      Matrix.one_mulVec]
  have hARw : A_Rᵀ *ᵥ (Uᵀ *ᵥ w) = w := by
    have hARt : A_Rᵀ = U * Matrix.diagonal σ_rt := by
      simp [A_R, Matrix.transpose_mul, Matrix.diagonal_transpose]
    rw [hARt]; simp only [← Matrix.mulVec_mulVec]; rw [hU_rt_w, Matrix.mulVec_mulVec, hU_right,
      Matrix.one_mulVec]
  have hww : dotProduct w w = 1 := by simpa [dotProduct, sq] using hw_norm
  have hQw_norm : dotProduct (Qᵀ *ᵥ w) (Qᵀ *ᵥ w) = 1 := by
    rw [dotProduct_orth_mulVec (by rw [Matrix.transpose_transpose]; exact hQ_right), hww]
  have hUw_norm : dotProduct (Uᵀ *ᵥ w) (Uᵀ *ᵥ w) = 1 := by
    rw [dotProduct_orth_mulVec (by rw [Matrix.transpose_transpose]; exact hU_right), hww]
  set C : Fin (m + 1) → ℝ := fun i ↦
    Real.exp (2 * (∑ s : S, (w s) ^ 2 * (g i s) ^ 2) * r ^ 2 /
      (1 - lam ^ 2 - 5 * (r * M))) with hC_def
  have hC_pos : ∀ i, 0 < C i := fun _ ↦ Real.exp_pos _
  clear_value C
  have hquad_L_dual : ∀ i (z : S → ℝ),
      dotProduct z
        ((Matrix.diagonal (fun s ↦ Real.exp (r * g i s / 2)) * (A_L * A_Lᵀ) *
          Matrix.diagonal (fun s ↦ Real.exp (r * g i s / 2))) *ᵥ z) ≤
        C i * dotProduct z z := fun i z ↦ by
    have hAL_sq : A_L * A_Lᵀ = Q * Matrix.diagonal σ * Qᵀ := by
      simp only [A_L, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.diagonal σ_rt), Matrix.diagonal_mul_diagonal]
      exact congrArg (fun d ↦ Q * (Matrix.diagonal d * Qᵀ))
        (funext fun k ↦ Real.mul_self_sqrt (hσ_nn k))
    have hCi : C i = Real.exp (2 * (∑ s : S, (w s) ^ 2 * (g i s) ^ 2) * r ^ 2 /
        (1 - lam ^ 2 - 5 * (r * M))) := congrFun hC_def i
    rw [hAL_sq]
    have hschur :=
      schur_one_step_quad_le hlam0 hlam1 hw_norm hRQ_quad (hmean i) (hbound i) hr hM ht z
    dsimp only at hschur
    rwa [← hCi] at hschur
  have hquad_R_dual : ∀ i (z : S → ℝ),
      dotProduct z
        ((Matrix.diagonal (fun s ↦ Real.exp (r * g i s / 2)) * (A_Rᵀ * A_R) *
          Matrix.diagonal (fun s ↦ Real.exp (r * g i s / 2))) *ᵥ z) ≤
        C i * dotProduct z z := fun i z ↦ by
    have hARt : A_Rᵀ = U * Matrix.diagonal σ_rt := by
      simp [A_R, Matrix.transpose_mul, Matrix.diagonal_transpose]
    have hAR_sq : A_Rᵀ * A_R = U * Matrix.diagonal σ * Uᵀ := by
      rw [hARt]
      simp only [A_R, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal σ_rt),
        Matrix.diagonal_mul_diagonal]
      exact congrArg (fun d ↦ U * (Matrix.diagonal d * Uᵀ))
        (funext fun k ↦ Real.mul_self_sqrt (hσ_nn k))
    have hCi : C i = Real.exp (2 * (∑ s : S, (w s) ^ 2 * (g i s) ^ 2) * r ^ 2 /
        (1 - lam ^ 2 - 5 * (r * M))) := congrFun hC_def i
    rw [hAR_sq]
    have hschur :=
      schur_one_step_quad_le hlam0 hlam1 hw_norm hRU_quad (hmean i) (hbound i) hr hM ht z
    dsimp only at hschur
    rwa [← hCi] at hschur
  have hquad_L : ∀ i (y : S → ℝ),
      dotProduct ((A_L *ᵥ y)) (Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) *ᵥ (A_L *ᵥ y)) ≤
        C i * dotProduct y y := fun i y ↦ by
    let D_half : Matrix S S ℝ := Matrix.diagonal (fun s ↦ Real.exp (r * g i s / 2))
    have hDt : D_halfᵀ = D_half := Matrix.diagonal_transpose _
    have hD_sq : Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) = D_half * D_half := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext s; rw [← Real.exp_add]; congr 1; ring
    have hX_Xt : (D_half * A_L) * (D_half * A_L)ᵀ = D_half * (A_L * A_Lᵀ) * D_half := by
      rw [Matrix.transpose_mul, hDt]; simp only [Matrix.mul_assoc]
    have hXt_X : (D_half * A_L)ᵀ * (D_half * A_L) = A_Lᵀ * (D_half * D_half) * A_L := by
      rw [Matrix.transpose_mul, hDt]; simp only [Matrix.mul_assoc]
    have hdual := quad_transpose_mul_self_le (D_half * A_L) (hC_pos i).le
      (fun z ↦ by rw [hX_Xt]; exact hquad_L_dual i z) y
    rw [hXt_X, ← hD_sq, ← dotProduct_mulVec_quad_eq] at hdual
    exact hdual
  have hquad_R : ∀ i (y : S → ℝ),
      dotProduct ((A_Rᵀ *ᵥ y)) (Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) *ᵥ (A_Rᵀ *ᵥ y)) ≤
        C i * dotProduct y y := fun i y ↦ by
    let D_half : Matrix S S ℝ := Matrix.diagonal (fun s ↦ Real.exp (r * g i s / 2))
    have hDt : D_halfᵀ = D_half := Matrix.diagonal_transpose _
    have hD_sq : Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) = D_half * D_half := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext s; rw [← Real.exp_add]; congr 1; ring
    have hX_Xt : (D_half * A_Rᵀ) * (D_half * A_Rᵀ)ᵀ = D_half * (A_Rᵀ * A_R) * D_half := by
      rw [Matrix.transpose_mul (M := D_half) (N := A_Rᵀ), Matrix.transpose_transpose, hDt]
      simp only [A_R, Matrix.mul_assoc]
    have hXt_X : (D_half * A_Rᵀ)ᵀ * (D_half * A_Rᵀ) = (A_Rᵀ)ᵀ * (D_half * D_half) * A_Rᵀ := by
      rw [Matrix.transpose_mul (M := D_half) (N := A_Rᵀ), hDt]; simp only [Matrix.mul_assoc]
    have hdual := quad_transpose_mul_self_le (D_half * A_Rᵀ) (hC_pos i).le
      (fun z ↦ by rw [hX_Xt]; exact hquad_R_dual i z) y
    rw [hXt_X, ← hD_sq, ← dotProduct_mulVec_quad_eq] at hdual
    exact hdual
  have hnorm_LL : ∀ i (x : S → ℝ),
      dotProduct ((A_Lᵀ * Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) * A_L) *ᵥ x)
        ((A_Lᵀ * Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) * A_L) *ᵥ x) ≤
        (C i) ^ 2 * dotProduct x x := fun i x ↦ by
    let D_half : Matrix S S ℝ := Matrix.diagonal (fun s ↦ Real.exp (r * g i s / 2))
    have hDt : D_halfᵀ = D_half := Matrix.diagonal_transpose _
    have hD_sq : Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) = D_half * D_half := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext s; rw [← Real.exp_add]; congr 1; ring
    have hXt_X : (D_half * A_L)ᵀ * (D_half * A_L) =
        A_Lᵀ * Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) * A_L := by
      rw [Matrix.transpose_mul (M := D_half) (N := A_L), hDt, hD_sq]; simp only [Matrix.mul_assoc]
    have hX_Xt : (D_half * A_L) * (D_half * A_L)ᵀ = D_half * (A_L * A_Lᵀ) * D_half := by
      rw [Matrix.transpose_mul (M := D_half) (N := A_L), hDt]; simp only [Matrix.mul_assoc]
    rw [← hXt_X]
    refine psd_gram_norm_sq_le (D_half * A_L) (hC_pos i).le
      (fun z ↦ by rw [hX_Xt]; exact hquad_L_dual i z) x
  have hnorm_RR : ∀ i (x : S → ℝ),
      dotProduct ((A_R * Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) * A_Rᵀ) *ᵥ x)
        ((A_R * Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) * A_Rᵀ) *ᵥ x) ≤
        (C i) ^ 2 * dotProduct x x := fun i x ↦ by
    let D_half : Matrix S S ℝ := Matrix.diagonal (fun s ↦ Real.exp (r * g i s / 2))
    have hDt : D_halfᵀ = D_half := Matrix.diagonal_transpose _
    have hD_sq : Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) = D_half * D_half := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext s; rw [← Real.exp_add]; congr 1; ring
    have hXt_X : (D_half * A_Rᵀ)ᵀ * (D_half * A_Rᵀ) =
        A_R * Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) * A_Rᵀ := by
      rw [Matrix.transpose_mul (M := D_half) (N := A_Rᵀ), Matrix.transpose_transpose,
        hDt, hD_sq]; simp only [Matrix.mul_assoc]
    have hX_Xt : (D_half * A_Rᵀ) * (D_half * A_Rᵀ)ᵀ = D_half * (A_Rᵀ * A_R) * D_half := by
      rw [Matrix.transpose_mul (M := D_half) (N := A_Rᵀ), Matrix.transpose_transpose, hDt]
      simp only [A_R, Matrix.mul_assoc]
    rw [← hXt_X]
    refine psd_gram_norm_sq_le (D_half * A_Rᵀ) (hC_pos i).le
      (fun z ↦ by rw [hX_Xt]; exact hquad_R_dual i z) x
  clear_value A_L A_R
  have hnorm_RL : ∀ i (x : S → ℝ),
      dotProduct ((A_R * Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) * A_L) *ᵥ x)
        ((A_R * Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) * A_L) *ᵥ x) ≤
        (C i) ^ 2 * dotProduct x x := fun i x ↦ by
    let z := (A_R * Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) * A_L) *ᵥ x
    have hcs : dotProduct z z ≤
        Real.sqrt (C i * dotProduct z z) * Real.sqrt (C i * dotProduct x x) := by
      have hbilinear : dotProduct z z =
          dotProduct (A_Rᵀ *ᵥ z)
            (Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) *ᵥ (A_L *ᵥ x)) := by
        conv_lhs => rhs; dsimp only [z]; simp only [← Matrix.mulVec_mulVec]
        rw [Matrix.dotProduct_mulVec z A_R, ← Matrix.mulVec_transpose A_R z, dotProduct_comm]
      let D_half : Matrix S S ℝ := Matrix.diagonal (fun s ↦ Real.exp (r * g i s / 2))
      have hD_sq : Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) = D_half * D_half := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext s; rw [← Real.exp_add]; congr 1; ring
      have hbil2 : dotProduct z z =
          dotProduct (D_half *ᵥ (A_Rᵀ *ᵥ z)) (D_half *ᵥ (A_L *ᵥ x)) := by
        rw [hbilinear, hD_sq, ← Matrix.mulVec_mulVec,
          ← dotProduct_mulVec_symm (Matrix.diagonal_transpose _)]
      have h1 : dotProduct (D_half *ᵥ (A_Rᵀ *ᵥ z)) (D_half *ᵥ (A_Rᵀ *ᵥ z)) ≤
          C i * dotProduct z z := by
        rw [← dotProduct_mulVec_symm (Matrix.diagonal_transpose _)]
        change dotProduct (A_Rᵀ *ᵥ z) (D_half *ᵥ (D_half *ᵥ (A_Rᵀ *ᵥ z))) ≤ C i * dotProduct z z
        rw [Matrix.mulVec_mulVec (A_Rᵀ *ᵥ z) D_half D_half, ← hD_sq]
        exact hquad_R i z
      have h2 : dotProduct (D_half *ᵥ (A_L *ᵥ x)) (D_half *ᵥ (A_L *ᵥ x)) ≤
          C i * dotProduct x x := by
        rw [← dotProduct_mulVec_symm (Matrix.diagonal_transpose _)]
        change dotProduct (A_L *ᵥ x) (D_half *ᵥ (D_half *ᵥ (A_L *ᵥ x))) ≤ C i * dotProduct x x
        rw [Matrix.mulVec_mulVec (A_L *ᵥ x) D_half D_half, ← hD_sq]
        exact hquad_L i x
      calc dotProduct z z ≤ |dotProduct z z| := le_abs_self _
        _ = |dotProduct (D_half *ᵥ (A_Rᵀ *ᵥ z)) (D_half *ᵥ (A_L *ᵥ x))| := by rw [hbil2]
        _ ≤ Real.sqrt (dotProduct (D_half *ᵥ (A_Rᵀ *ᵥ z)) (D_half *ᵥ (A_Rᵀ *ᵥ z))) *
              Real.sqrt (dotProduct (D_half *ᵥ (A_L *ᵥ x)) (D_half *ᵥ (A_L *ᵥ x))) :=
            abs_dotProduct_le_sqrt _ _
        _ ≤ Real.sqrt (C i * dotProduct z z) * Real.sqrt (C i * dotProduct x x) :=
            mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : (dotProduct z z) ^ 2 ≤ ((C i) ^ 2 * dotProduct x x) * dotProduct z z := by
      calc (dotProduct z z) ^ 2
          ≤ (Real.sqrt (C i * dotProduct z z) * Real.sqrt (C i * dotProduct x x)) ^ 2 :=
            pow_le_pow_left₀ (dotProduct_self_nonneg _) hcs 2
        _ = (C i * dotProduct z z) * (C i * dotProduct x x) := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg (hC_pos i).le (dotProduct_self_nonneg _)),
              Real.sq_sqrt (mul_nonneg (hC_pos i).le (dotProduct_self_nonneg _))]
        _ = ((C i) ^ 2 * dotProduct x x) * dotProduct z z := by ring
    rcases (dotProduct_self_nonneg z).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg (sq_nonneg _) (dotProduct_self_nonneg _)
    · exact le_of_mul_le_mul_right (by linarith [(show (dotProduct z z) ^ 2 =
        dotProduct z z * dotProduct z z by ring)]) hpos
  have hle_prod : dotProduct w (nonrevChainMatrix B (fun i s ↦ Real.exp (r * g i s)) *ᵥ w) ≤
      ∏ i : Fin (m + 1), C i := by
    rw [hB_fac]
    cases m with
    | zero =>
      dsimp only [nonrevChainMatrix]
      rw [Fin.prod_univ_one]
      conv_lhs => rw [← hALw]
      have h1 : dotProduct (A_L *ᵥ (Qᵀ *ᵥ w))
          (Matrix.diagonal (fun s ↦ Real.exp (r * g 0 s)) *ᵥ (A_L *ᵥ (Qᵀ *ᵥ w))) ≤
          C 0 * dotProduct (Qᵀ *ᵥ w) (Qᵀ *ᵥ w) := hquad_L 0 (Qᵀ *ᵥ w)
      rw [hQw_norm, mul_one] at h1
      exact h1
    | succ m' =>
      rw [nonrevChainMatrix_succ_mulVec_eq A_L A_R hARw]
      let u_L := (A_Lᵀ * Matrix.diagonal (fun s ↦ Real.exp (r * g 0 s)) * A_L) *ᵥ (Qᵀ *ᵥ w)
      let v_R := nonrevRightChain A_L A_R
        (fun i : Fin (m' + 1) ↦ fun s ↦ Real.exp (r * g i.succ s)) *ᵥ (Uᵀ *ᵥ w)
      have hrew : dotProduct w
          (Matrix.diagonal (fun s ↦ Real.exp (r * g 0 s)) *ᵥ
            (A_L *ᵥ (nonrevRightChain A_L A_R
              (fun i : Fin (m' + 1) ↦ fun s ↦ Real.exp (r * g i.succ s)) *ᵥ (Uᵀ *ᵥ w)))) =
          dotProduct u_L v_R := by
        calc dotProduct w
              (Matrix.diagonal (fun s ↦ Real.exp (r * g 0 s)) *ᵥ
                (A_L *ᵥ (nonrevRightChain A_L A_R
                  (fun i : Fin (m' + 1) ↦ fun s ↦ Real.exp (r * g i.succ s)) *ᵥ (Uᵀ *ᵥ w))))
            = dotProduct (A_L *ᵥ (Qᵀ *ᵥ w))
                (Matrix.diagonal (fun s ↦ Real.exp (r * g 0 s)) *ᵥ (A_L *ᵥ v_R)) := by
              rw [hALw]
          _ = dotProduct (Matrix.diagonal (fun s ↦ Real.exp (r * g 0 s)) *ᵥ (A_L *ᵥ (Qᵀ *ᵥ w)))
                (A_L *ᵥ v_R) := by
              rw [dotProduct_mulVec_symm (Matrix.diagonal_transpose _)]
          _ = dotProduct (A_Lᵀ *ᵥ (Matrix.diagonal (fun s ↦ Real.exp (r * g 0 s)) *ᵥ
                (A_L *ᵥ (Qᵀ *ᵥ w)))) v_R := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = dotProduct u_L v_R := by
              dsimp only [u_L]; simp only [← Matrix.mulVec_mulVec]
      rw [hrew, Fin.prod_univ_succ]
      have huL : dotProduct u_L u_L ≤ (C 0) ^ 2 := by
        simpa [u_L, hQw_norm] using hnorm_LL 0 (Qᵀ *ᵥ w)
      have hvR : dotProduct v_R v_R ≤ (∏ i : Fin (m' + 1), C i.succ) ^ 2 := by
        have h := dotProduct_nonrevRightChain_le
          (fun i : Fin (m' + 1) ↦ fun s ↦ Real.exp (r * g i.succ s))
          (fun i : Fin (m' + 1) ↦ C i.succ)
          (fun i x ↦ hnorm_RL i.succ x)
          (fun x ↦ hnorm_RR (Fin.last (m' + 1)) x)
          (Uᵀ *ᵥ w)
        simpa [v_R, hUw_norm] using h
      calc dotProduct u_L v_R ≤ |dotProduct u_L v_R| := le_abs_self _
        _ ≤ Real.sqrt (dotProduct u_L u_L) * Real.sqrt (dotProduct v_R v_R) :=
            abs_dotProduct_le_sqrt _ _
        _ ≤ Real.sqrt ((C 0) ^ 2) * Real.sqrt ((∏ i : Fin (m' + 1), C i.succ) ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt huL) (Real.sqrt_le_sqrt hvR)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = C 0 * ∏ i : Fin (m' + 1), C i.succ := by
            rw [Real.sqrt_sq (hC_pos 0).le,
              Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ (hC_pos _).le)]
  exact hle_prod.trans_eq (by
    simp only [hC_def, ← Real.exp_sum]; congr 1
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div])

end PolarHelpers

end NonrevPolarMGF

/-! ### 6. Non-Vacuity Witness on `Fin 3` -/

section Witness

/-- Lazy directed 3-cycle transition matrix $\frac{1}{2} I + \frac{1}{2} C_3$ on `Fin 3`,
moving $i \mapsto i$ with probability $1/2$ and $i \mapsto i + 1$ with probability $1/2$. -/
def biasedThreeCycleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if j = i ∨ j = i + 1 then (1 / 2 : ℝ) else 0

@[simp, grind =]
lemma biasedThreeCycleMatrix_apply (i j : Fin 3) :
    biasedThreeCycleMatrix i j = if j = i ∨ j = i + 1 then (1 / 2 : ℝ) else 0 := rfl

/-- `biasedThreeCycleMatrix` is row-stochastic on `Fin 3`. -/
lemma isStochasticMatrix_biasedThreeCycleMatrix :
    IsStochasticMatrix biasedThreeCycleMatrix := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [biasedThreeCycleMatrix_apply]; split_ifs <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_three, biasedThreeCycleMatrix_apply]

/-- The uniform distribution `(1/3, 1/3, 1/3)` is stationary for `biasedThreeCycleMatrix`. -/
lemma isStationaryMeasure_biasedThreeCycleMatrix :
    IsStationaryMeasure biasedThreeCycleMatrix (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
  rw [isStationaryMeasure_iff]; ext j
  fin_cases j <;>
    norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, biasedThreeCycleMatrix_apply]

/-- `biasedThreeCycleMatrix` is strictly non-reversible with respect to any positive weight. -/
lemma not_isReversibleMeasure_biasedThreeCycleMatrix :
    ∀ π : Fin 3 → ℝ, (∀ x, 0 < π x) → ¬ IsReversibleMeasure biasedThreeCycleMatrix π := by
  intro π hπ hrev
  have h01 := hrev 0 1
  simp only [biasedThreeCycleMatrix_apply] at h01
  norm_num at h01
  linarith [hπ 0]

/-- The pseudo-spectral gap of `biasedThreeCycleMatrix` with respect to `(1/3, 1/3, 1/3)` is at
least `3 / 4` (in particular strictly positive). -/
theorem pseudoSpectralGap_biasedThreeCycleMatrix_ge :
    (3 / 4 : ℝ) ≤ pseudoSpectralGap biasedThreeCycleMatrix (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
  let π : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hπ_nn : ∀ x : Fin 3, 0 ≤ π x := fun _ ↦ by norm_num
  have hop_le : meanZeroL2OpNorm biasedThreeCycleMatrix π ≤ 1 / 2 := by
    refine meanZeroL2OpNorm_le_of_mulVec_le (by norm_num) fun f hf ↦ ?_
    have hsum : f 0 + f 1 + f 2 = 0 := by
      simp only [l2Inner_def, Fin.sum_univ_three, π] at hf; linarith
    have hsq : weightedL2Norm π (biasedThreeCycleMatrix *ᵥ f) ^ 2 =
        ((1 / 2 : ℝ) * weightedL2Norm π f) ^ 2 := by
      rw [weightedL2Norm_sq hπ_nn, mul_pow, weightedL2Norm_sq hπ_nn]
      have h0 : (biasedThreeCycleMatrix *ᵥ f) 0 = (1 / 2 : ℝ) * (f 0 + f 1) := by
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, biasedThreeCycleMatrix_apply]; ring
      have h1 : (biasedThreeCycleMatrix *ᵥ f) 1 = (1 / 2 : ℝ) * (f 1 + f 2) := by
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, biasedThreeCycleMatrix_apply]; ring
      have h2 : (biasedThreeCycleMatrix *ᵥ f) 2 = (1 / 2 : ℝ) * (f 2 + f 0) := by
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, biasedThreeCycleMatrix_apply]; ring
      simp only [Fin.sum_univ_three, h0, h1, h2, π]
      linear_combination (1 / 12 : ℝ) * (f 0 + f 1 + f 2) * hsum
    exact (sq_le_sq₀ (weightedL2Norm_nonneg π _)
      (mul_nonneg (by norm_num) (weightedL2Norm_nonneg π f))).mp hsq.le
  have hsq : meanZeroL2OpNorm (biasedThreeCycleMatrix ^ 1) π ^ 2 ≤ 1 / 4 := by
    rw [pow_one]
    exact (pow_le_pow_left₀ (meanZeroL2OpNorm_nonneg _ _) hop_le 2).trans_eq (by norm_num)
  have h1 := le_pseudoSpectralGap biasedThreeCycleMatrix π Nat.one_pos
  simp only [Nat.cast_one, div_one] at h1
  linarith

end Witness

end ProbabilityTheory
end
end
