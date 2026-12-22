module

public import PaperLib.Probability.MarkovChain.Unichain

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Cesàro Limiting Matrix of Finite-State Stochastic Matrices

This module proves under standard Lean axioms that for **any** finite-state row-stochastic matrix
`P : Matrix S S ℝ` (`hP : IsStochasticMatrix P`)—including multichain and periodic Markov chains—the
Cesàro averages `(1 / (T : ℝ)) • ∑ t ∈ Finset.range T, P ^ t` converge as `T → ∞` to a canonical
row-stochastic idempotent projection matrix `hP.cesaroLimit : Matrix S S ℝ`:

1. **Finite-dimensional mean ergodic decomposition**: `P` and its powers contract the supremum norm
   on `S → ℝ`. For `L := LinearMap.id - Matrix.mulVecLin P`, boundedness of `P ^ T` forces
   `Disjoint (LinearMap.ker L) (LinearMap.range L)`, and finite-dimensional rank-nullity yields
   `LinearMap.ker L ⊔ LinearMap.range L = ⊤`. Consequently, every `u : S → ℝ` decomposes into a
   `P`-harmonic vector `v` plus a telescoping coboundary `w - P *ᵥ w`, proving Cesàro convergence
   `IsStochasticMatrix.exists_tendsto_cesaro_pow`.
2. **Cesàro limiting matrix (`ProbabilityTheory.IsStochasticMatrix.cesaroLimit`)**: entrywise,
   matrix, left-vector (`ν ᵥ* ·`), and right-vector (`· *ᵥ f`) Cesàro convergence, row-stochasticity
   (`isStochasticMatrix_cesaroLimit`), left/right invariance and idempotence (`mul_cesaroLimit`,
   `cesaroLimit_mul`, `cesaroLimit_mul_self`), stationary projection laws
   (`isProbDist_vecMul_cesaroLimit`, `isStationaryMeasure_vecMul_cesaroLimit`), and coincidence with
   `Matrix.IsUnichain.stationaryMatrix` when `P` is unichain
   (`Matrix.IsUnichain.cesaroLimit_eq_stationaryMatrix`).
3. **Sharpness and oscillation benchmarks on `Fin 2`**: the reducible identity matrix `1` has
   `cesaroLimit = 1` with distinct rows (demonstrating initial-state dependence without the unichain
   assumption), while the periodic 2-cycle `swapMatrixFinTwo` has non-convergent powers yet
   convergent Cesàro limit `Matrix.of fun _ _ ↦ 1 / 2`.

## Main declarations

* `ProbabilityTheory.IsStochasticMatrix.norm_mulVec_le`,
  `ProbabilityTheory.IsStochasticMatrix.norm_pow_mulVec_le`,
  `ProbabilityTheory.IsStochasticMatrix.isCompl_ker_range_id_sub_mulVecLin`,
  `ProbabilityTheory.IsStochasticMatrix.existsUnique_harmonic_coboundary_decomp`,
  `ProbabilityTheory.IsStochasticMatrix.exists_tendsto_cesaro_pow`.
* `ProbabilityTheory.IsStochasticMatrix.cesaroLimit`,
  `ProbabilityTheory.IsStochasticMatrix.cesaroLimit_def`,
  `ProbabilityTheory.IsStochasticMatrix.tendsto_cesaro_pow`,
  `ProbabilityTheory.IsStochasticMatrix.cesaroLimit_apply_eq_limUnder`,
  `ProbabilityTheory.IsStochasticMatrix.cesaroLimit_eq_limUnder`,
  `ProbabilityTheory.IsStochasticMatrix.eq_cesaroLimit_apply_of_tendsto`,
  `ProbabilityTheory.IsStochasticMatrix.tendsto_cesaro_pow_matrix`,
  `ProbabilityTheory.IsStochasticMatrix.eq_cesaroLimit_of_tendsto`,
  `ProbabilityTheory.IsStochasticMatrix.tendsto_cesaro_vecMul_pow`,
  `ProbabilityTheory.IsStochasticMatrix.tendsto_cesaro_mulVec_pow`.
* `ProbabilityTheory.IsStochasticMatrix.cesaroLimit_nonneg`,
  `ProbabilityTheory.IsStochasticMatrix.sum_cesaroLimit_eq_one`,
  `ProbabilityTheory.IsStochasticMatrix.isStochasticMatrix_cesaroLimit`,
  `ProbabilityTheory.IsStochasticMatrix.cesaroLimit_mulVec_one`,
  `ProbabilityTheory.IsStochasticMatrix.mul_cesaroLimit`,
  `ProbabilityTheory.IsStochasticMatrix.cesaroLimit_mul`,
  `ProbabilityTheory.IsStochasticMatrix.pow_mul_cesaroLimit`,
  `ProbabilityTheory.IsStochasticMatrix.cesaroLimit_mul_pow`,
  `ProbabilityTheory.IsStochasticMatrix.cesaroLimit_mul_self`,
  `ProbabilityTheory.IsStochasticMatrix.cesaroLimit_cesaroLimit`.
* `ProbabilityTheory.IsStochasticMatrix.isProbDist_cesaroLimit_row`,
  `ProbabilityTheory.IsStochasticMatrix.isStationaryMeasure_cesaroLimit_row`,
  `ProbabilityTheory.IsStochasticMatrix.isProbDist_vecMul_cesaroLimit`,
  `ProbabilityTheory.IsStochasticMatrix.isStationaryMeasure_vecMul_cesaroLimit`,
  `ProbabilityTheory.IsStochasticMatrix.vecMul_cesaroLimit_of_isStationaryMeasure`,
  `ProbabilityTheory.IsStochasticMatrix.mulVec_cesaroLimit_mulVec`,
  `ProbabilityTheory.IsStochasticMatrix.cesaroLimit_mulVec_of_mulVec_eq`,
  `ProbabilityTheory.IsStochasticMatrix.exists_sub_cesaroLimit_mulVec_eq_sub_mulVec`,
  `ProbabilityTheory.IsStochasticMatrix.cesaroLimit_eq_stationaryMatrix_of_isUnichain`.
* `Matrix.IsUnichain.cesaroLimit_eq_stationaryMatrix`,
  `Matrix.IsUnichain.vecMul_cesaroLimit_eq_stationary`,
  `ProbabilityTheory.cesaroLimit_one`,
  `ProbabilityTheory.cesaroLimit_one_fin_two`,
  `ProbabilityTheory.cesaroLimit_swapMatrixFinTwo`,
  `ProbabilityTheory.not_exists_tendsto_pow_swapMatrixFinTwo`.

## References

* Yige Hong, Qiaomin Xie, Yudong Chen, Weina Wang, *Unichain and Aperiodicity are Sufficient for
  Asymptotic Optimality of Average-Reward Restless Bandits*, arXiv:2402.05689 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Finite-Dimensional Mean Ergodic Decomposition and Cesàro Limit -/

section ErgodicDecompositionHelpers

variable {S : Type*} [Fintype S]

private lemma entry_le_one_of_isStochasticMatrix {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (i j : S) : P i j ≤ 1 := by
  rw [← hP.row_sum i]
  exact single_le_sum (fun k _ ↦ hP.nonneg i k) (mem_univ j)

/-- Supremum-norm contraction for right multiplication by a finite-state row-stochastic
matrix: `‖P *ᵥ w‖ ≤ ‖w‖`. -/
theorem IsStochasticMatrix.norm_mulVec_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (w : S → ℝ) : ‖P *ᵥ w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc
    |∑ j : S, P i j * w j| ≤ ∑ j : S, |P i j * w j| := abs_sum_le_sum_abs _ _
    _ = ∑ j : S, P i j * |w j| := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hP.nonneg i j)]
    _ ≤ ∑ j : S, P i j * ‖w‖ := by
      refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hP.nonneg i j)
      simpa [Real.norm_eq_abs] using norm_le_pi_norm w j
    _ = (∑ j : S, P i j) * ‖w‖ := (sum_mul univ (fun j ↦ P i j) ‖w‖).symm
    _ = ‖w‖ := by rw [hP.row_sum i, one_mul]

private lemma isStochasticMatrix_pow [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (t : ℕ) : IsStochasticMatrix (P ^ t) := by
  induction t with
  | zero => simpa using isStochasticMatrix_one (S := S) (R := ℝ)
  | succ t ih => rw [pow_succ]; exact ih.mul hP

/-- Supremum-norm contraction for every power of a finite-state row-stochastic matrix:
`‖(P ^ t) *ᵥ w‖ ≤ ‖w‖`. -/
theorem IsStochasticMatrix.norm_pow_mulVec_le [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (t : ℕ) (w : S → ℝ) : ‖(P ^ t) *ᵥ w‖ ≤ ‖w‖ :=
  (isStochasticMatrix_pow hP t).norm_mulVec_le w

private lemma pow_mulVec_eq_of_mulVec_eq [DecidableEq S] {P : Matrix S S ℝ} {v : S → ℝ}
    (hv : P *ᵥ v = v) (t : ℕ) : (P ^ t) *ᵥ v = v := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hv]

private lemma vecMul_pow_eq_of_vecMul_eq [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ : π ᵥ* P = π) (t : ℕ) : π ᵥ* (P ^ t) = π := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ]

private lemma sum_range_pow_mulVec_sub [DecidableEq S] {P : Matrix S S ℝ} (w : S → ℝ) (T : ℕ) :
    ∑ t ∈ range T, (P ^ t) *ᵥ (w - P *ᵥ w) = w - (P ^ T) *ᵥ w := by
  have hterm (t : ℕ) : (P ^ t) *ᵥ (w - P *ᵥ w) = (P ^ t) *ᵥ w - (P ^ (t + 1)) *ᵥ w := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_succ]
  simp_rw [hterm]
  simpa using sum_range_sub' (fun t ↦ (P ^ t) *ᵥ w) T

private lemma disjoint_ker_range_id_sub_mulVecLin {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    Disjoint (LinearMap.ker (LinearMap.id - Matrix.mulVecLin P))
      (LinearMap.range (LinearMap.id - Matrix.mulVecLin P)) := by
  classical
  set L : (S → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.id - Matrix.mulVecLin P
  rw [disjoint_iff_inf_le]
  rintro v ⟨hker, hrange⟩
  have hv : P *ᵥ v = v := by
    have h0 : v - P *ᵥ v = 0 := by simpa [L, LinearMap.mem_ker] using hker
    exact (sub_eq_zero.mp h0).symm
  obtain ⟨w, hw⟩ : ∃ w : S → ℝ, w - P *ᵥ w = v := by
    simpa [L, LinearMap.mem_range] using hrange
  have hsum (T : ℕ) : (T : ℝ) • v = w - (P ^ T) *ᵥ w := by
    calc
      (T : ℝ) • v = ∑ _t ∈ range T, v := by
        rw [sum_const, card_range, Nat.cast_smul_eq_nsmul ℝ T v]
      _ = ∑ t ∈ range T, (P ^ t) *ᵥ (w - P *ᵥ w) := by
        refine sum_congr rfl fun t _ ↦ ?_
        rw [hw, pow_mulVec_eq_of_mulVec_eq hv t]
      _ = w - (P ^ T) *ᵥ w := sum_range_pow_mulVec_sub w T
  have hbound (T : ℕ) : (T : ℝ) * ‖v‖ ≤ 2 * ‖w‖ := by
    have h1 : ‖(T : ℝ) • v‖ = (T : ℝ) * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg T)]
    rw [← h1, hsum T]
    calc
      ‖w - (P ^ T) *ᵥ w‖ ≤ ‖w‖ + ‖(P ^ T) *ᵥ w‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + ‖w‖ := add_le_add_right (hP.norm_pow_mulVec_le T w) _
      _ = 2 * ‖w‖ := by ring
  have hv_norm : ‖v‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hne)
    obtain ⟨T, hT⟩ := exists_nat_gt (2 * ‖w‖ / ‖v‖)
    have hlt : 2 * ‖w‖ < (T : ℝ) * ‖v‖ := (div_lt_iff₀ hpos).mp hT
    linarith [hbound T]
  exact (Submodule.mem_bot ℝ).mpr (norm_eq_zero.mp hv_norm)

private lemma ker_sup_range_id_sub_mulVecLin_eq_top {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    LinearMap.ker (LinearMap.id - Matrix.mulVecLin P) ⊔
      LinearMap.range (LinearMap.id - Matrix.mulVecLin P) = ⊤ := by
  set L : (S → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.id - Matrix.mulVecLin P
  have hdisj : LinearMap.ker L ⊓ LinearMap.range L = ⊥ :=
    (disjoint_ker_range_id_sub_mulVecLin hP).eq_bot
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker L) (LinearMap.range L)
  rw [hdisj, finrank_bot, add_zero] at hsup
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- **Mean ergodic direct-sum decomposition**: for any finite-state row-stochastic matrix `P`,
`S → ℝ` splits as the direct sum `ker (I - P) ⊕ range (I - P)`. -/
theorem IsStochasticMatrix.isCompl_ker_range_id_sub_mulVecLin {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    IsCompl (LinearMap.ker (LinearMap.id - Matrix.mulVecLin P))
      (LinearMap.range (LinearMap.id - Matrix.mulVecLin P)) :=
  ⟨disjoint_ker_range_id_sub_mulVecLin hP,
    codisjoint_iff.mpr (ker_sup_range_id_sub_mulVecLin_eq_top hP)⟩

/-- **Unique harmonic-plus-coboundary decomposition**: every `u : S → ℝ` decomposes uniquely as
`u = v + (w - P *ᵥ w)` with `P *ᵥ v = v`. -/
theorem IsStochasticMatrix.existsUnique_harmonic_coboundary_decomp {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (u : S → ℝ) :
    ∃! v : S → ℝ, P *ᵥ v = v ∧ ∃ w : S → ℝ, u = v + (w - P *ᵥ w) := by
  set L : (S → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.id - Matrix.mulVecLin P
  have hmem : u ∈ LinearMap.ker L ⊔ LinearMap.range L := by
    rw [ker_sup_range_id_sub_mulVecLin_eq_top hP]; trivial
  obtain ⟨v, hv_ker, z, hz_range, rfl⟩ := Submodule.mem_sup.mp hmem
  have hv : P *ᵥ v = v := by
    have h0 : v - P *ᵥ v = 0 := by simpa [L, LinearMap.mem_ker] using hv_ker
    exact (sub_eq_zero.mp h0).symm
  obtain ⟨w, rfl⟩ : ∃ w : S → ℝ, w - P *ᵥ w = z := by
    simpa [L, LinearMap.mem_range] using hz_range
  refine ⟨v, ⟨hv, ⟨w, rfl⟩⟩, ?_⟩
  rintro v' ⟨hv', w', h_eq⟩
  have hdiff_ker : v' - v ∈ LinearMap.ker L := by
    simp only [L, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_sub, hv', hv, sub_self]
  have hdiff_range : v' - v ∈ LinearMap.range L := by
    refine LinearMap.mem_range.mpr ⟨w - w', ?_⟩
    simp only [L, LinearMap.sub_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_sub]
    ext s
    have hs := congrFun h_eq s
    simp only [Pi.add_apply, Pi.sub_apply] at hs ⊢
    linarith
  have hzero : v' - v = 0 :=
    (Submodule.mem_bot ℝ).mp
      ((disjoint_ker_range_id_sub_mulVecLin hP).le_bot ⟨hdiff_ker, hdiff_range⟩)
  exact sub_eq_zero.mp hzero

end ErgodicDecompositionHelpers

section CesaroLimitTheory

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma tendsto_one_div_natCast :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ))) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

private lemma exists_harmonic_tendsto_cesaro_mulVec {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (u : S → ℝ) :
    ∃ v : S → ℝ, P *ᵥ v = v ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) • ∑ t ∈ range T, (P ^ t) *ᵥ u) atTop (𝓝 v) := by
  obtain ⟨v, ⟨hv, w, rfl⟩, _⟩ := hP.existsUnique_harmonic_coboundary_decomp u
  refine ⟨v, hv, ?_⟩
  have hrem : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) • (w - (P ^ T) *ᵥ w)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hg : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * (2 * ‖w‖)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_natCast.mul_const (2 * ‖w‖)
    refine squeeze_zero (fun T ↦ norm_nonneg ((1 / (T : ℝ)) • (w - (P ^ T) *ᵥ w) - 0))
      (fun T ↦ ?_) hg
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖w - (P ^ T) *ᵥ w‖ ≤ ‖w‖ + ‖(P ^ T) *ᵥ w‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + ‖w‖ := add_le_add_right (hP.norm_pow_mulVec_le T w) _
      _ = 2 * ‖w‖ := by ring
  have hlim : Tendsto (fun T : ℕ ↦ v + (1 / (T : ℝ)) • (w - (P ^ T) *ᵥ w)) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).add hrem
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum :
      ∑ t ∈ range T, (P ^ t) *ᵥ (v + (w - P *ᵥ w)) = (T : ℝ) • v + (w - (P ^ T) *ᵥ w) := by
    simp_rw [Matrix.mulVec_add, sum_add_distrib, pow_mulVec_eq_of_mulVec_eq hv,
      sum_range_pow_mulVec_sub]
    rw [sum_const, card_range, Nat.cast_smul_eq_nsmul ℝ T v]
  rw [hsum, smul_add, smul_smul, one_div_mul_cancel hT0, one_smul]

/-- **Mean ergodic convergence of transition probabilities**: for any finite-state row-stochastic
matrix `P` and states `i j : S`, the Cesàro averages `(1 / T) * ∑_{t < T} (P ^ t) i j` converge as
`T → ∞`. -/
theorem IsStochasticMatrix.exists_tendsto_cesaro_pow {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (i j : S) :
    ∃ l : ℝ, Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i j) atTop (𝓝 l) := by
  obtain ⟨v, _, hv_lim⟩ := exists_harmonic_tendsto_cesaro_mulVec hP (Pi.single j 1)
  refine ⟨v i, ?_⟩
  have hi := (tendsto_pi_nhds.mp hv_lim) i
  refine hi.congr fun T ↦ ?_
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  simp

/-- The **Cesàro limiting matrix** $P^*$ of a finite-state row-stochastic matrix $P$, whose $(i, j)$
entry is $\lim_{T \to \infty} \frac{1}{T} \sum_{t=0}^{T-1} P^t(i, j)$. -/
noncomputable def IsStochasticMatrix.cesaroLimit {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ (hP.exists_tendsto_cesaro_pow i j).choose

/-- Definitional equality for `ProbabilityTheory.IsStochasticMatrix.cesaroLimit`. -/
theorem IsStochasticMatrix.cesaroLimit_def {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    hP.cesaroLimit = Matrix.of fun i j ↦ (hP.exists_tendsto_cesaro_pow i j).choose := by
  rfl

/-- **Entrywise Cesàro convergence** for any finite-state row-stochastic matrix `P`. -/
theorem IsStochasticMatrix.tendsto_cesaro_pow {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (i j : S) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i j)
      atTop (𝓝 (hP.cesaroLimit i j)) := by
  exact (hP.exists_tendsto_cesaro_pow i j).choose_spec

/-- Entrywise `limUnder` formula for `ProbabilityTheory.IsStochasticMatrix.cesaroLimit`. -/
theorem IsStochasticMatrix.cesaroLimit_apply_eq_limUnder {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (i j : S) :
    hP.cesaroLimit i j = limUnder atTop fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i j :=
  (hP.tendsto_cesaro_pow i j).limUnder_eq.symm

/-- Matrix `limUnder` formula for `ProbabilityTheory.IsStochasticMatrix.cesaroLimit`. -/
theorem IsStochasticMatrix.cesaroLimit_eq_limUnder {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    hP.cesaroLimit = Matrix.of fun i j ↦
      limUnder atTop fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i j := by
  ext i j
  exact hP.cesaroLimit_apply_eq_limUnder i j

/-- Entrywise uniqueness of the Cesàro limit of a finite-state row-stochastic matrix. -/
theorem IsStochasticMatrix.eq_cesaroLimit_apply_of_tendsto {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {i j : S} {l : ℝ}
    (hl : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i j) atTop (𝓝 l)) :
    l = hP.cesaroLimit i j :=
  tendsto_nhds_unique hl (hP.tendsto_cesaro_pow i j)

/-- **Matrix Cesàro convergence** for any finite-state row-stochastic matrix `P`. -/
theorem IsStochasticMatrix.tendsto_cesaro_pow_matrix {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) • ∑ t ∈ range T, P ^ t) atTop (𝓝 hP.cesaroLimit) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
    simpa [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using hP.tendsto_cesaro_pow i j

/-- Matrix-level uniqueness of `ProbabilityTheory.IsStochasticMatrix.cesaroLimit`. -/
theorem IsStochasticMatrix.eq_cesaroLimit_of_tendsto {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {M : Matrix S S ℝ}
    (hM : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) • ∑ t ∈ range T, P ^ t) atTop (𝓝 M)) :
    M = hP.cesaroLimit :=
  tendsto_nhds_unique hM hP.tendsto_cesaro_pow_matrix

/-- **Left vector-matrix Cesàro convergence** for any row vector `ν : S → ℝ`. -/
theorem IsStochasticMatrix.tendsto_cesaro_vecMul_pow {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (ν : S → ℝ) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) • ∑ t ∈ range T, ν ᵥ* (P ^ t))
      atTop (𝓝 (ν ᵥ* hP.cesaroLimit)) := by
  rw [tendsto_pi_nhds]
  intro j
  have hid (T : ℕ) :
      ((1 / (T : ℝ)) • ∑ t ∈ range T, ν ᵥ* (P ^ t)) j =
        ∑ i : S, ν i * ((1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i j) := by
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Matrix.vecMul, dotProduct, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun t _ ↦ by ring
  simp_rw [hid]
  simpa [Matrix.vecMul, dotProduct] using
    tendsto_finsetSum univ fun i _ ↦
      (tendsto_const_nhds (x := ν i)).mul (hP.tendsto_cesaro_pow i j)

/-- **Right matrix-vector Cesàro convergence** for any observable `f : S → ℝ`. -/
theorem IsStochasticMatrix.tendsto_cesaro_mulVec_pow {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (f : S → ℝ) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) • ∑ t ∈ range T, (P ^ t) *ᵥ f)
      atTop (𝓝 (hP.cesaroLimit *ᵥ f)) := by
  rw [tendsto_pi_nhds]
  intro i
  have hid (T : ℕ) :
      ((1 / (T : ℝ)) • ∑ t ∈ range T, (P ^ t) *ᵥ f) i =
        ∑ j : S, ((1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i j) * f j := by
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun t _ ↦ by ring
  simp_rw [hid]
  simpa [Matrix.mulVec, dotProduct] using
    tendsto_finsetSum univ fun j _ ↦
      (hP.tendsto_cesaro_pow i j).mul (tendsto_const_nhds (x := f j))

/-! ### 2. Stochasticity, Projection Identities, and Stationarity -/

/-- Every entry of `hP.cesaroLimit` is nonnegative. -/
theorem IsStochasticMatrix.cesaroLimit_nonneg {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (i j : S) : 0 ≤ hP.cesaroLimit i j :=
  ge_of_tendsto' (hP.tendsto_cesaro_pow i j) fun T ↦
    mul_nonneg (by positivity) (sum_nonneg fun t _ ↦ (isStochasticMatrix_pow hP t).nonneg i j)

/-- Every row of `hP.cesaroLimit` sums to `1`. -/
@[simp, grind =]
theorem IsStochasticMatrix.sum_cesaroLimit_eq_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (i : S) : ∑ j : S, hP.cesaroLimit i j = 1 := by
  have hsum :
      Tendsto (fun T : ℕ ↦ ∑ j : S, (1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i j)
        atTop (𝓝 (∑ j : S, hP.cesaroLimit i j)) :=
    tendsto_finsetSum univ fun j _ ↦ hP.tendsto_cesaro_pow i j
  have hone :
      Tendsto (fun T : ℕ ↦ ∑ j : S, (1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i j)
        atTop (𝓝 1) := by
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_sum, sum_comm]
    simp_rw [(isStochasticMatrix_pow hP _).row_sum i]
    simp [hT0]
  exact tendsto_nhds_unique hsum hone

/-- `hP.cesaroLimit` is itself a row-stochastic matrix. -/
theorem IsStochasticMatrix.isStochasticMatrix_cesaroLimit {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) : IsStochasticMatrix hP.cesaroLimit :=
  ⟨hP.cesaroLimit_nonneg, hP.sum_cesaroLimit_eq_one⟩

/-- Applying `hP.cesaroLimit` to the all-ones vector fixes `1`. -/
@[simp, grind =]
theorem IsStochasticMatrix.cesaroLimit_mulVec_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    hP.cesaroLimit *ᵥ 1 = 1 := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma tendsto_cesaro_pow_succ {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (i j : S) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ (t + 1)) i j)
      atTop (𝓝 (hP.cesaroLimit i j)) := by
  have hdiff :
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ((P ^ T) i j - (P ^ 0) i j)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hg : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * (2 : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_natCast.mul_const (2 : ℝ)
    refine squeeze_zero (fun T ↦ norm_nonneg ((1 / (T : ℝ)) * ((P ^ T) i j - (P ^ 0) i j) - 0))
      (fun T ↦ ?_) hg
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hPT0 := (isStochasticMatrix_pow hP T).nonneg i j
    have hPT1 := entry_le_one_of_isStochasticMatrix (isStochasticMatrix_pow hP T) i j
    have hP00 := (isStochasticMatrix_pow hP 0).nonneg i j
    have hP01 := entry_le_one_of_isStochasticMatrix (isStochasticMatrix_pow hP 0) i j
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hadd := (hP.tendsto_cesaro_pow i j).add hdiff
  rw [add_zero] at hadd
  refine hadd.congr fun T ↦ ?_
  rw [← mul_add, ← sum_range_sub (fun t ↦ (P ^ t) i j) T, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun t _ ↦ by ring

/-- Left invariance: `P * hP.cesaroLimit = hP.cesaroLimit`. -/
@[simp, grind =]
theorem IsStochasticMatrix.mul_cesaroLimit {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    P * hP.cesaroLimit = hP.cesaroLimit := by
  ext i j
  have hLHS :
      Tendsto (fun T : ℕ ↦ ∑ k : S, P i k * ((1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) k j))
        atTop (𝓝 ((P * hP.cesaroLimit) i j)) := by
    simpa [Matrix.mul_apply] using
      tendsto_finsetSum univ fun k _ ↦
        (tendsto_const_nhds (x := P i k)).mul (hP.tendsto_cesaro_pow k j)
  have hEq (T : ℕ) :
      (∑ k : S, P i k * ((1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) k j)) =
        (1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ (t + 1)) i j := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [pow_succ', Matrix.mul_apply, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  simp_rw [hEq] at hLHS
  exact tendsto_nhds_unique hLHS (tendsto_cesaro_pow_succ hP i j)

/-- Right invariance: `hP.cesaroLimit * P = hP.cesaroLimit`. -/
@[simp, grind =]
theorem IsStochasticMatrix.cesaroLimit_mul {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    hP.cesaroLimit * P = hP.cesaroLimit := by
  ext i j
  have hLHS :
      Tendsto (fun T : ℕ ↦ ∑ k : S, ((1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i k) * P k j)
        atTop (𝓝 ((hP.cesaroLimit * P) i j)) := by
    simpa [Matrix.mul_apply] using
      tendsto_finsetSum univ fun k _ ↦
        (hP.tendsto_cesaro_pow i k).mul (tendsto_const_nhds (x := P k j))
  have hEq (T : ℕ) :
      (∑ k : S, ((1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i k) * P k j) =
        (1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ (t + 1)) i j := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [pow_succ, Matrix.mul_apply, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  simp_rw [hEq] at hLHS
  exact tendsto_nhds_unique hLHS (tendsto_cesaro_pow_succ hP i j)

/-- Left power invariance: `(P ^ t) * hP.cesaroLimit = hP.cesaroLimit` for every `t : ℕ`. -/
@[simp, grind =]
theorem IsStochasticMatrix.pow_mul_cesaroLimit {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (t : ℕ) : (P ^ t) * hP.cesaroLimit = hP.cesaroLimit := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, Matrix.mul_assoc, hP.mul_cesaroLimit, ih]

/-- Right power invariance: `hP.cesaroLimit * (P ^ t) = hP.cesaroLimit` for every `t : ℕ`. -/
@[simp, grind =]
theorem IsStochasticMatrix.cesaroLimit_mul_pow {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (t : ℕ) : hP.cesaroLimit * (P ^ t) = hP.cesaroLimit := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', ← Matrix.mul_assoc, hP.cesaroLimit_mul, ih]

/-- **Idempotence**: `hP.cesaroLimit * hP.cesaroLimit = hP.cesaroLimit`. -/
@[simp, grind =]
theorem IsStochasticMatrix.cesaroLimit_mul_self {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    hP.cesaroLimit * hP.cesaroLimit = hP.cesaroLimit := by
  ext i j
  have hLHS :
      Tendsto (fun T : ℕ ↦
          ∑ k : S, ((1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i k) * hP.cesaroLimit k j)
        atTop (𝓝 ((hP.cesaroLimit * hP.cesaroLimit) i j)) := by
    simpa [Matrix.mul_apply] using
      tendsto_finsetSum univ fun k _ ↦
        (hP.tendsto_cesaro_pow i k).mul (tendsto_const_nhds (x := hP.cesaroLimit k j))
  have hRHS :
      Tendsto (fun T : ℕ ↦
          ∑ k : S, ((1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i k) * hP.cesaroLimit k j)
        atTop (𝓝 (hP.cesaroLimit i j)) := by
    refine (tendsto_const_nhds (x := hP.cesaroLimit i j)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep (t : ℕ) : ∑ k : S, (P ^ t) i k * hP.cesaroLimit k j = hP.cesaroLimit i j := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun (hP.pow_mul_cesaroLimit t) i) j
    symm
    calc
      (∑ k : S, ((1 / (T : ℝ)) * ∑ t ∈ range T, (P ^ t) i k) * hP.cesaroLimit k j)
          = (1 / (T : ℝ)) * ∑ t ∈ range T, ∑ k : S, (P ^ t) i k * hP.cesaroLimit k j := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun t _ ↦ sum_congr rfl fun k _ ↦ by ring
      _ = (1 / (T : ℝ)) * ∑ _t ∈ range T, hP.cesaroLimit i j := by simp_rw [hstep]
      _ = hP.cesaroLimit i j := by simp [hT0]
  exact tendsto_nhds_unique hLHS hRHS

/-- Taking the Cesàro limit of `hP.cesaroLimit` itself returns `hP.cesaroLimit`. -/
@[simp, grind =]
theorem IsStochasticMatrix.cesaroLimit_cesaroLimit {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    hP.isStochasticMatrix_cesaroLimit.cesaroLimit = hP.cesaroLimit := by
  have hpow (t : ℕ) (ht : 1 ≤ t) : hP.cesaroLimit ^ t = hP.cesaroLimit := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ, ih (Nat.succ_pos m),
        hP.cesaroLimit_mul_self]
  symm
  refine hP.isStochasticMatrix_cesaroLimit.eq_cesaroLimit_of_tendsto ?_
  have hlim :
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) • (1 : Matrix S S ℝ) +
          ((1 - 1 / (T : ℝ)) • hP.cesaroLimit))
        atTop (𝓝 hP.cesaroLimit) := by
    have h1 : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) • (1 : Matrix S S ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_natCast.smul_const (1 : Matrix S S ℝ)
    have h2 : Tendsto (fun T : ℕ ↦ (1 - 1 / (T : ℝ)) • hP.cesaroLimit)
        atTop (𝓝 hP.cesaroLimit) := by
      simpa using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_natCast).smul_const hP.cesaroLimit
    simpa using h1.add h2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hT
  rw [sum_range_succ', pow_zero]
  have htail : ∑ k ∈ range m, hP.cesaroLimit ^ (k + 1) = (m : ℝ) • hP.cesaroLimit := by
    have hcongr :
        ∑ k ∈ range m, hP.cesaroLimit ^ (k + 1) = ∑ _k ∈ range m, hP.cesaroLimit :=
      sum_congr rfl fun k _ ↦ hpow (k + 1) (Nat.succ_pos k)
    rw [hcongr, sum_const, card_range, Nat.cast_smul_eq_nsmul ℝ m hP.cesaroLimit]
  rw [htail, smul_add, add_comm, smul_smul]
  congr 2
  push_cast at hT0 ⊢
  field_simp [hT0]
  ring

/-- Every row of `hP.cesaroLimit` is a probability distribution on `S`. -/
theorem IsStochasticMatrix.isProbDist_cesaroLimit_row {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (i : S) : IsProbDist (hP.cesaroLimit i) :=
  ⟨hP.cesaroLimit_nonneg i, hP.sum_cesaroLimit_eq_one i⟩

/-- Every row of `hP.cesaroLimit` is a stationary measure for `P`. -/
theorem IsStochasticMatrix.isStationaryMeasure_cesaroLimit_row {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (i : S) : IsStationaryMeasure P (hP.cesaroLimit i) := by
  rw [isStationaryMeasure_iff]
  ext j
  simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using
    congr_fun (congr_fun hP.cesaroLimit_mul i) j

/-- Pushing any probability distribution `ν` through `hP.cesaroLimit` yields a probability
distribution. -/
theorem IsStochasticMatrix.isProbDist_vecMul_cesaroLimit {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {ν : S → ℝ} (hν : IsProbDist ν) :
    IsProbDist (ν ᵥ* hP.cesaroLimit) := by
  refine ⟨fun j ↦ sum_nonneg fun i _ ↦ mul_nonneg (hν.nonneg i) (hP.cesaroLimit_nonneg i j), ?_⟩
  calc
    ∑ j : S, (ν ᵥ* hP.cesaroLimit) j
        = ∑ i : S, ν i * ∑ j : S, hP.cesaroLimit i j := by
      simp only [Matrix.vecMul, dotProduct, mul_sum]
      exact sum_comm
    _ = ∑ i : S, ν i := by simp [hP.sum_cesaroLimit_eq_one]
    _ = 1 := hν.sum_eq_one

/-- For **every** row vector `ν : S → ℝ`, `ν ᵥ* hP.cesaroLimit` is a stationary measure for `P`. -/
theorem IsStochasticMatrix.isStationaryMeasure_vecMul_cesaroLimit {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (ν : S → ℝ) :
    IsStationaryMeasure P (ν ᵥ* hP.cesaroLimit) := by
  rw [isStationaryMeasure_iff, Matrix.vecMul_vecMul, hP.cesaroLimit_mul]

/-- Any `P`-stationary row vector is fixed under right multiplication by `hP.cesaroLimit`. -/
theorem IsStochasticMatrix.vecMul_cesaroLimit_of_isStationaryMeasure {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ : IsStationaryMeasure P π) :
    π ᵥ* hP.cesaroLimit = π := by
  have hlim := hP.tendsto_cesaro_vecMul_pow π
  have hconst : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) • ∑ t ∈ range T, π ᵥ* (P ^ t))
      atTop (𝓝 π) := by
    refine (tendsto_const_nhds (x := π)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [vecMul_pow_eq_of_vecMul_eq hπ]
    rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ T π, smul_smul,
      one_div_mul_cancel hT0, one_smul]
  exact tendsto_nhds_unique hlim hconst

/-- For every observable `f : S → ℝ`, `hP.cesaroLimit *ᵥ f` is `P`-harmonic. -/
theorem IsStochasticMatrix.mulVec_cesaroLimit_mulVec {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (f : S → ℝ) :
    P *ᵥ (hP.cesaroLimit *ᵥ f) = hP.cesaroLimit *ᵥ f := by
  rw [Matrix.mulVec_mulVec, hP.mul_cesaroLimit]

/-- Any `P`-harmonic vector `f` (`P *ᵥ f = f`) is fixed by `hP.cesaroLimit`. -/
theorem IsStochasticMatrix.cesaroLimit_mulVec_of_mulVec_eq {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {f : S → ℝ} (hf : P *ᵥ f = f) :
    hP.cesaroLimit *ᵥ f = f := by
  have hlim := hP.tendsto_cesaro_mulVec_pow f
  have hconst : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) • ∑ t ∈ range T, (P ^ t) *ᵥ f)
      atTop (𝓝 f) := by
    refine (tendsto_const_nhds (x := f)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [pow_mulVec_eq_of_mulVec_eq hf]
    rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ T f, smul_smul,
      one_div_mul_cancel hT0, one_smul]
  exact tendsto_nhds_unique hlim hconst

/-- **Harmonic-plus-coboundary identification**: for every `u : S → ℝ`, `hP.cesaroLimit *ᵥ u` is
the unique `P`-harmonic component in the decomposition `u = hP.cesaroLimit *ᵥ u + (w - P *ᵥ w)`. -/
theorem IsStochasticMatrix.exists_sub_cesaroLimit_mulVec_eq_sub_mulVec {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (u : S → ℝ) :
    P *ᵥ (hP.cesaroLimit *ᵥ u) = hP.cesaroLimit *ᵥ u ∧
      ∃ w : S → ℝ, u = hP.cesaroLimit *ᵥ u + (w - P *ᵥ w) := by
  refine ⟨hP.mulVec_cesaroLimit_mulVec u, ?_⟩
  obtain ⟨v, ⟨hv, w, hu⟩, _⟩ := hP.existsUnique_harmonic_coboundary_decomp u
  have hces_u : hP.cesaroLimit *ᵥ u = v := by
    calc
      hP.cesaroLimit *ᵥ u = hP.cesaroLimit *ᵥ (v + (w - P *ᵥ w)) := by rw [hu]
      _ = hP.cesaroLimit *ᵥ v + hP.cesaroLimit *ᵥ (w - P *ᵥ w) := Matrix.mulVec_add _ _ _
      _ = v + (hP.cesaroLimit *ᵥ w - (hP.cesaroLimit * P) *ᵥ w) := by
        rw [hP.cesaroLimit_mulVec_of_mulVec_eq hv, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      _ = v := by rw [hP.cesaroLimit_mul, sub_self, add_zero]
  exact ⟨w, by simpa [hces_u] using hu⟩

/-- When `P` is unichain, `hP.cesaroLimit` equals the constant-row matrix `hU.stationaryMatrix`. -/
theorem IsStochasticMatrix.cesaroLimit_eq_stationaryMatrix_of_isUnichain {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hU : P.IsUnichain) :
    hP.cesaroLimit = hU.stationaryMatrix :=
  (hP.eq_cesaroLimit_of_tendsto hU.tendsto_cesaro_pow_matrix).symm

/-- The Cesàro limit of the identity matrix `1` on any finite state space is `1`. -/
@[simp, grind =]
theorem cesaroLimit_one : (isStochasticMatrix_one (S := S) (R := ℝ)).cesaroLimit = 1 := by
  symm
  refine (isStochasticMatrix_one (S := S) (R := ℝ)).eq_cesaroLimit_of_tendsto ?_
  refine (tendsto_const_nhds (x := (1 : Matrix S S ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [one_pow]
  rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ T (1 : Matrix S S ℝ), smul_smul,
    one_div_mul_cancel hT0, one_smul]

end CesaroLimitTheory

end ProbabilityTheory

/-! ### 3. Unichain Specialization in `namespace Matrix` -/

namespace Matrix

section UnichainSpecialization

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For a finite unichain `P`, the general Cesàro limiting matrix
`hU.isStochasticMatrix.cesaroLimit` coincides with the constant-row stationary matrix
`hU.stationaryMatrix`. -/
theorem IsUnichain.cesaroLimit_eq_stationaryMatrix {P : Matrix S S ℝ} (hU : P.IsUnichain) :
    hU.isStochasticMatrix.cesaroLimit = hU.stationaryMatrix :=
  hU.isStochasticMatrix.cesaroLimit_eq_stationaryMatrix_of_isUnichain hU

/-- For a finite unichain `P` and any initial probability distribution `ν`, pushing `ν` through
`hU.isStochasticMatrix.cesaroLimit` recovers the unique stationary distribution `hU.stationary`. -/
theorem IsUnichain.vecMul_cesaroLimit_eq_stationary {P : Matrix S S ℝ} (hU : P.IsUnichain)
    {ν : S → ℝ} (hν : IsProbDist ν) :
    ν ᵥ* hU.isStochasticMatrix.cesaroLimit = hU.stationary := by
  rw [hU.cesaroLimit_eq_stationaryMatrix]
  ext j
  simp [Matrix.vecMul, dotProduct, ← sum_mul, hν.sum_eq_one]

end UnichainSpecialization

end Matrix

/-! ### 4. Two-State Multichain and Periodic Benchmarks -/

namespace ProbabilityTheory

/-- **Multichain initial-state-dependence witness on `Fin 2`**: the identity matrix `1` is
row-stochastic on a `Nontrivial` state space, is not unichain, and has `cesaroLimit = 1` with
distinct rows `0` and `1`. -/
theorem cesaroLimit_one_fin_two :
    Nontrivial (Fin 2) ∧
      ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsUnichain ∧
      (isStochasticMatrix_one (S := Fin 2) (R := ℝ)).cesaroLimit = 1 ∧
      (isStochasticMatrix_one (S := Fin 2) (R := ℝ)).cesaroLimit 0 ≠
        (isStochasticMatrix_one (S := Fin 2) (R := ℝ)).cesaroLimit 1 := by
  refine ⟨inferInstance, Matrix.not_isUnichain_one_fin_two.2, cesaroLimit_one, ?_⟩
  rw [cesaroLimit_one]
  intro h
  have h0 := congr_fun h 0
  norm_num [Matrix.one_apply] at h0

/-- **Periodic 2-cycle Cesàro limit witness**: the deterministic swap matrix `swapMatrixFinTwo` has
`cesaroLimit = Matrix.of fun _ _ ↦ 1 / 2`. -/
theorem cesaroLimit_swapMatrixFinTwo :
    isStochasticMatrix_swapMatrixFinTwo.cesaroLimit = Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  rw [isStochasticMatrix_swapMatrixFinTwo.cesaroLimit_eq_stationaryMatrix_of_isUnichain
    Matrix.isUnichain_swapMatrixFinTwo]
  ext i j
  rw [Matrix.IsUnichain.stationaryMatrix_apply, Matrix.stationary_swapMatrixFinTwo]
  rfl

private lemma swapMatrixFinTwo_sq : swapMatrixFinTwo ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Periodic oscillation witness on `Fin 2`**: although `swapMatrixFinTwo` has a uniform Cesàro
limit, the sequence of powers `swapMatrixFinTwo ^ t` does not converge as `t → ∞`. -/
theorem not_exists_tendsto_pow_swapMatrixFinTwo :
    ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      Tendsto (fun t : ℕ ↦ swapMatrixFinTwo ^ t) atTop (𝓝 M) := by
  rintro ⟨M, hM⟩
  have h00 : Tendsto (fun t : ℕ ↦ (swapMatrixFinTwo ^ t) 0 0) atTop (𝓝 (M 0 0)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hM) 0)) 0
  have heven_tendsto : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id
  have hodd_tendsto : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id
  have heven : Tendsto (fun k : ℕ ↦ (swapMatrixFinTwo ^ (2 * k)) 0 0) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [pow_mul, swapMatrixFinTwo_sq, one_pow, Matrix.one_apply_eq]
  have hodd : Tendsto (fun k : ℕ ↦ (swapMatrixFinTwo ^ (2 * k + 1)) 0 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [pow_add, pow_mul, swapMatrixFinTwo_sq, one_pow, one_mul, pow_one, swapMatrixFinTwo_apply]
    simp
  have h1 : M 0 0 = 1 := tendsto_nhds_unique (h00.comp heven_tendsto) heven
  have h0 : M 0 0 = 0 := tendsto_nhds_unique (h00.comp hodd_tendsto) hodd
  linarith

end ProbabilityTheory
