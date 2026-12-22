module

public import PaperLib.Probability.Queueing.HypoexponentialRate

import PaperLib.Probability.Queueing.HypoexponentialErgodicity
import Mathlib.Analysis.Normed.Group.InfiniteSum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Stability, Resolvent Positivity, and Drift Bounds for Generalised Jackson Networks

This module establishes the linear-algebraic and Perron–Frobenius foundations for routing matrices
$P \in \mathbb{R}^{K \times K}$ with nonnegative entries and spectral radius $\mathrm{sp}(P) < 1$:

1. **Resolvent inversion and Neumann series**: for any finite square matrix $A$ with
   $\mathrm{sp}(A) < 1$, $(1 - A)$ is a unit whose inverse equals $\sum_{k=0}^\infty A^k$. When
   $A$ is entrywise nonnegative, $(1 - A)^{-1} \ge 1 \ge 0$ entrywise and
   $(1 - A)^{-1} = 1 + A(1 - A)^{-1}$.
2. **Routing matrices and stability weights**: `Matrix.IsSubstochasticRouting`, the transpose
   resolvent `Matrix.jacksonResolv` ($\hat{P} = (I - P^\top)^{-1}$), the canonical Lyapunov
   weight vector `Matrix.jacksonWeights` ($w = \hat{P}\mathbf{1} \ge \mathbf{1}$), and the
   contraction slack `Matrix.jacksonSlack` ($\delta = (\max_k w_k)^{-1} \in (0, 1]$) satisfying
   $P^\top w \le (1 - \delta) w$.
3. **Subcriticality, heavy-traffic drift asymptotics, and Perron–Frobenius eigenvector**:
   `ProbabilityTheory.jacksonDrift`, `ProbabilityTheory.jacksonEffectiveDrift`,
   `ProbabilityTheory.IsSubcriticalRates`, asymptotic positivity under critical-loading scalings,
   Perron–Frobenius left eigenvector $\hat{r} \ge 1$ of $\hat{P}$, and a concrete $2$-station
   symmetric routing witness.

## Main declarations

* `Matrix.hasSum_pow_inv_one_sub_of_realSpectralRadius_lt_one`,
  `Matrix.isUnit_det_one_sub_of_realSpectralRadius_lt_one`.
* `Matrix.IsSubstochasticRouting`, `Matrix.jacksonResolv`, `Matrix.jacksonWeights`,
  `Matrix.jacksonWeights_apply`, `Matrix.jacksonSlack`,
  `Matrix.IsSubstochasticRouting.jacksonResolv_mulVec_eq_add`,
  `Matrix.IsSubstochasticRouting.jacksonResolv_nonneg`,
  `Matrix.IsSubstochasticRouting.one_le_jacksonResolv_diag`,
  `Matrix.IsSubstochasticRouting.le_jacksonResolv_mulVec`,
  `Matrix.IsSubstochasticRouting.mulVec_jacksonWeights_le`,
  `Matrix.IsSubstochasticRouting.jacksonWeights_le_inv_jacksonSlack`.
* `ProbabilityTheory.jacksonDrift`, `ProbabilityTheory.jacksonEffectiveDrift`,
  `ProbabilityTheory.IsSubcriticalRates`,
  `ProbabilityTheory.isSubcriticalRates_iff_effectiveDrift_pos`,
  `ProbabilityTheory.tendsto_smul_jacksonEffectiveDrift`,
  `ProbabilityTheory.eventually_pos_lower_bound_jacksonEffectiveDrift`,
  `Matrix.IsSubstochasticRouting.exists_perron_jacksonResolv`,
  `Matrix.isSubstochasticRouting_symmTwo`, `Matrix.jacksonResolv_symmTwo`,
  `Matrix.isSubcriticalRates_symmTwo_witness`.

## References

* A. Puhalskii, *On tightness and exponential tightness in generalised Jackson networks*,
  arXiv:2511.00873 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix
open scoped Topology

namespace Matrix

section GeneralSpectralNeumann

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If $\mathrm{sp}(A) < 1$ for a real square matrix $A$, then the Neumann series
$\sum_{k=0}^\infty A^k$ converges entrywise to $(1 - A)^{-1}$. -/
theorem hasSum_pow_inv_one_sub_of_realSpectralRadius_lt_one {A : Matrix n n ℝ}
    (hA : A.realSpectralRadius < 1) :
    HasSum (fun k : ℕ ↦ A ^ k) (1 - A)⁻¹ := by
  let p : ℝ := (1 + A.realSpectralRadius) / 2
  have hp0 : 0 ≤ p := by dsimp [p]; linarith [A.realSpectralRadius_nonneg]
  have hp1 : p < 1 := by dsimp [p]; linarith
  obtain ⟨N₀, _, hN₀⟩ := A.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt (p := p)
    (by dsimp [p]; linarith)
  have hpow_le : ∀ i j : n, ∀ k ≥ N₀, |((A ^ k) i j)| ≤ p ^ k := fun i j k hk ↦ by
    have hnorm : |((A ^ k) i j)| ≤ (A ^ k).l1OpNorm := by
      rw [Matrix.l1OpNorm_eq_sup_sum]
      have h1 : ‖(A ^ k) i j‖₊ ≤ ∑ r : n, ‖(A ^ k) r j‖₊ :=
        Finset.single_le_sum (f := fun r : n ↦ ‖(A ^ k) r j‖₊) (fun _ _ ↦ zero_le)
          (Finset.mem_univ i)
      have h2 : ∑ r : n, ‖(A ^ k) r j‖₊ ≤ Finset.univ.sup (fun c : n ↦ ∑ r : n, ‖(A ^ k) r c‖₊) :=
        Finset.le_sup (f := fun c : n ↦ ∑ r : n, ‖(A ^ k) r c‖₊) (Finset.mem_univ j)
      simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (h1.trans h2)
    exact hnorm.trans (hN₀ k hk)
  have hsum_ij : ∀ i j : n, Summable (fun k : ℕ ↦ (A ^ k) i j) := fun i j ↦ by
    refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hp0 hp1) ?_
    filter_upwards [eventually_ge_atTop N₀] with k hk
    simpa only [Real.norm_eq_abs] using hpow_le i j k hk
  let S : Matrix n n ℝ := Matrix.of fun i j ↦ ∑' k : ℕ, (A ^ k) i j
  have htel : ∀ N : ℕ, (1 - A) * ∑ k ∈ range N, A ^ k = 1 - A ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  have hpow0 : ∀ i j : n, Tendsto (fun k : ℕ ↦ (A ^ k) i j) atTop (𝓝 0) := fun i j ↦ by
    refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1)
    filter_upwards [eventually_ge_atTop N₀] with k hk
    simpa only [Real.norm_eq_abs] using hpow_le i j k hk
  have hmul : (1 - A) * S = 1 := by
    ext i j
    have hlim_lhs : Tendsto (fun N : ℕ ↦ ((1 - A) * ∑ k ∈ range N, A ^ k) i j) atTop
        (𝓝 (((1 - A) * S) i j)) := by
      simp only [Matrix.mul_apply, Matrix.sum_apply]
      exact Finset.cons_induction (by simp) (fun l s hl ih ↦ by
        simp only [Finset.sum_cons]
        exact ((hsum_ij l j).hasSum.tendsto_sum_nat.const_mul _).add ih) univ
    have hlim_rhs : Tendsto (fun N : ℕ ↦ (1 - A ^ N) i j) atTop (𝓝 ((1 : Matrix n n ℝ) i j)) := by
      simpa only [Matrix.sub_apply, sub_zero] using tendsto_const_nhds.sub (hpow0 i j)
    exact tendsto_nhds_unique (hlim_lhs.congr fun N ↦ by rw [htel N]) hlim_rhs
  have hinv : S = (1 - A)⁻¹ := (Matrix.inv_eq_right_inv hmul).symm
  have hS_sum : HasSum (fun k : ℕ ↦ A ^ k) S :=
    Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ (hsum_ij i j).hasSum
  rwa [← hinv]

/-- If $\mathrm{sp}(A) < 1$ for a real square matrix $A$, then $\det(1 - A)$ is a unit in
$\mathbb{R}$. -/
theorem isUnit_det_one_sub_of_realSpectralRadius_lt_one {A : Matrix n n ℝ}
    (hA : A.realSpectralRadius < 1) : IsUnit (1 - A).det :=
  (Matrix.isUnit_iff_isUnit_det (1 - A)).mp (isUnit_one_sub_of_realSpectralRadius_lt_one hA)

/-- For an entrywise nonnegative matrix $A$ with $\mathrm{sp}(A) < 1$, the entries of $(1 - A)^{-1}$
are nonnegative. -/
theorem inv_one_sub_nonneg_of_realSpectralRadius_lt_one {A : Matrix n n ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hA : A.realSpectralRadius < 1) (i j : n) :
    0 ≤ (1 - A)⁻¹ i j := by
  have hpow_nn : ∀ k : ℕ, ∀ r c : n, 0 ≤ (A ^ k) r c := by
    intro k
    induction k with
    | zero =>
      intro r c
      by_cases hrc : r = c <;> simp [hrc]
    | succ k ih =>
      intro r c
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih r m) (hAnn m c)
  have hp := Pi.hasSum.mp (hasSum_pow_inv_one_sub_of_realSpectralRadius_lt_one hA)
  exact (hp i |> Pi.hasSum.mp <| j).nonneg fun k ↦ hpow_nn k i j

/-- For an entrywise nonnegative matrix $A$ with $\mathrm{sp}(A) < 1$, the diagonal entries of
$(1 - A)^{-1}$ are at least $1$. -/
theorem one_le_inv_one_sub_diag_of_realSpectralRadius_lt_one {A : Matrix n n ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hA : A.realSpectralRadius < 1) (i : n) :
    1 ≤ (1 - A)⁻¹ i i := by
  have hpow_nn : ∀ k : ℕ, ∀ r c : n, 0 ≤ (A ^ k) r c := by
    intro k
    induction k with
    | zero =>
      intro r c
      by_cases hrc : r = c <;> simp [hrc]
    | succ k ih =>
      intro r c
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih r m) (hAnn m c)
  have hsum : HasSum (fun k : ℕ ↦ (A ^ k) i i) ((1 - A)⁻¹ i i) := by
    have hp := Pi.hasSum.mp (hasSum_pow_inv_one_sub_of_realSpectralRadius_lt_one hA)
    exact hp i |> Pi.hasSum.mp <| i
  calc (1 : ℝ) = (A ^ 0) i i := by simp
    _ ≤ (1 - A)⁻¹ i i := le_hasSum hsum 0 fun k _ ↦ hpow_nn k i i

end GeneralSpectralNeumann

section RoutingAndResolvent

variable {K : ℕ}

/-- A matrix $P \in \mathbb{R}^{K \times K}$ is a **substochastic routing matrix** if it has
nonnegative entries, row sums at most $1$, and real spectral radius $\mathrm{sp}(P) < 1$. -/
def IsSubstochasticRouting (P : Matrix (Fin K) (Fin K) ℝ) : Prop :=
  (∀ i j : Fin K, 0 ≤ P i j) ∧ (∀ i : Fin K, ∑ j : Fin K, P i j ≤ 1) ∧ P.realSpectralRadius < 1

/-- Definitional unfolding of `Matrix.IsSubstochasticRouting`. -/
lemma isSubstochasticRouting_def (P : Matrix (Fin K) (Fin K) ℝ) :
    IsSubstochasticRouting P =
      ((∀ i j : Fin K, 0 ≤ P i j) ∧
        (∀ i : Fin K, ∑ j : Fin K, P i j ≤ 1) ∧ P.realSpectralRadius < 1) := rfl

/-- Characterization of `Matrix.IsSubstochasticRouting`. -/
@[simp, grind =]
theorem isSubstochasticRouting_iff (P : Matrix (Fin K) (Fin K) ℝ) :
    IsSubstochasticRouting P ↔
      (∀ i j : Fin K, 0 ≤ P i j) ∧ (∀ i : Fin K, ∑ j : Fin K, P i j ≤ 1) ∧
        P.realSpectralRadius < 1 := Iff.rfl

/-- Entrywise nonnegativity of a substochastic routing matrix. -/
lemma IsSubstochasticRouting.nonneg {P : Matrix (Fin K) (Fin K) ℝ}
    (hP : IsSubstochasticRouting P) (i j : Fin K) : 0 ≤ P i j := hP.1 i j

/-- Row sums are at most $1$ for a substochastic routing matrix. -/
lemma IsSubstochasticRouting.rowSum_le_one {P : Matrix (Fin K) (Fin K) ℝ}
    (hP : IsSubstochasticRouting P) (i : Fin K) : ∑ j : Fin K, P i j ≤ 1 := hP.2.1 i

/-- Spectral radius strictly less than $1$ for a substochastic routing matrix. -/
lemma IsSubstochasticRouting.spectralRadius_lt_one {P : Matrix (Fin K) (Fin K) ℝ}
    (hP : IsSubstochasticRouting P) : P.realSpectralRadius < 1 := hP.2.2

/-- The transpose routing resolvent $\hat{P} = (I - P^\top)^{-1}$. -/
def jacksonResolv (P : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (1 - Pᵀ)⁻¹

/-- Definitional equation for `Matrix.jacksonResolv`. -/
lemma jacksonResolv_def (P : Matrix (Fin K) (Fin K) ℝ) :
    jacksonResolv P = (1 - Pᵀ)⁻¹ := rfl

/-- Canonical stability weight vector $w = \hat{P}\mathbf{1}$ associated with routing matrix $P$. -/
def jacksonWeights (P : Matrix (Fin K) (Fin K) ℝ) : Fin K → ℝ :=
  P.jacksonResolv *ᵥ (fun _ ↦ 1)

/-- Definitional equation for `Matrix.jacksonWeights`. -/
lemma jacksonWeights_def (P : Matrix (Fin K) (Fin K) ℝ) :
    jacksonWeights P = P.jacksonResolv *ᵥ (fun _ ↦ 1) := rfl

/-- Coordinate evaluation of `Matrix.jacksonWeights` as a row sum of `Matrix.jacksonResolv`. -/
@[simp, grind =]
lemma jacksonWeights_apply (P : Matrix (Fin K) (Fin K) ℝ) (k : Fin K) :
    P.jacksonWeights k = ∑ j : Fin K, P.jacksonResolv k j := by
  simp [jacksonWeights_def, Matrix.mulVec, dotProduct]

/-- Contraction slack $\delta = (\max_k w_k)^{-1}$ for `[NeZero K]`. -/
def jacksonSlack [NeZero K] (P : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ P.jacksonWeights k))⁻¹

/-- Definitional equation for `Matrix.jacksonSlack`. -/
lemma jacksonSlack_def [NeZero K] (P : Matrix (Fin K) (Fin K) ℝ) :
    jacksonSlack P =
      (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ P.jacksonWeights k))⁻¹ := rfl

section SubstochasticProps

variable {P : Matrix (Fin K) (Fin K) ℝ}

/-- $\det(I - P^\top)$ is a unit in $\mathbb{R}$ whenever $P$ is a substochastic routing matrix. -/
theorem IsSubstochasticRouting.isUnit_det_one_sub_transpose (hP : IsSubstochasticRouting P) :
    IsUnit (1 - Pᵀ).det :=
  isUnit_det_one_sub_of_realSpectralRadius_lt_one
    (by rw [realSpectralRadius_transpose]; exact hP.spectralRadius_lt_one)

/-- $(I - P^\top)$ is invertible whenever $P$ is a substochastic routing matrix. -/
theorem IsSubstochasticRouting.isUnit_one_sub_transpose (hP : IsSubstochasticRouting P) :
    IsUnit (1 - Pᵀ) :=
  (Matrix.isUnit_iff_isUnit_det (1 - Pᵀ)).mpr hP.isUnit_det_one_sub_transpose

/-- Right inverse identity $(I - P^\top)\hat{P} = I$. -/
theorem IsSubstochasticRouting.one_sub_transpose_mul_jacksonResolv
    (hP : IsSubstochasticRouting P) :
    (1 - Pᵀ) * P.jacksonResolv = 1 :=
  Matrix.mul_nonsing_inv _ hP.isUnit_det_one_sub_transpose

/-- Left inverse identity $\hat{P}(I - P^\top) = I$. -/
theorem IsSubstochasticRouting.jacksonResolv_mul_one_sub_transpose
    (hP : IsSubstochasticRouting P) :
    P.jacksonResolv * (1 - Pᵀ) = 1 :=
  Matrix.nonsing_inv_mul _ hP.isUnit_det_one_sub_transpose

/-- Splitting identity $\hat{P} = I + P^\top \hat{P}$. -/
theorem IsSubstochasticRouting.jacksonResolv_eq_one_add_transpose_mul
    (hP : IsSubstochasticRouting P) :
    P.jacksonResolv = 1 + Pᵀ * P.jacksonResolv := by
  have h := hP.one_sub_transpose_mul_jacksonResolv
  rw [sub_mul, one_mul] at h
  exact eq_add_of_sub_eq h

/-- Vector fixed-point splitting $\hat{P} x = x + P^\top (\hat{P} x)$ for any
$x \in \mathbb{R}^K$. -/
theorem IsSubstochasticRouting.jacksonResolv_mulVec_eq_add
    (hP : P.IsSubstochasticRouting) (x : Fin K → ℝ) :
    P.jacksonResolv *ᵥ x = x + Pᵀ *ᵥ (P.jacksonResolv *ᵥ x) := by
  calc P.jacksonResolv *ᵥ x
      = (1 + Pᵀ * P.jacksonResolv) *ᵥ x := by
        rw [← hP.jacksonResolv_eq_one_add_transpose_mul]
    _ = x + Pᵀ *ᵥ (P.jacksonResolv *ᵥ x) := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]

/-- Entrywise nonnegativity of $\hat{P} = (I - P^\top)^{-1}$. -/
theorem IsSubstochasticRouting.jacksonResolv_nonneg (hP : IsSubstochasticRouting P) (i j : Fin K) :
    0 ≤ P.jacksonResolv i j :=
  inv_one_sub_nonneg_of_realSpectralRadius_lt_one (A := Pᵀ) (fun r c ↦ hP.nonneg c r)
    (by rw [realSpectralRadius_transpose]; exact hP.spectralRadius_lt_one) i j

/-- Diagonal entries of $\hat{P}$ are at least $1$. -/
theorem IsSubstochasticRouting.one_le_jacksonResolv_diag (hP : IsSubstochasticRouting P)
    (i : Fin K) : 1 ≤ P.jacksonResolv i i :=
  one_le_inv_one_sub_diag_of_realSpectralRadius_lt_one (A := Pᵀ) (fun r c ↦ hP.nonneg c r)
    (by rw [realSpectralRadius_transpose]; exact hP.spectralRadius_lt_one) i

/-- Monotonicity $\hat{P} x \ge x$ for any entrywise nonnegative vector $x \in \mathbb{R}_+^K$. -/
theorem IsSubstochasticRouting.le_jacksonResolv_mulVec (hP : IsSubstochasticRouting P)
    {x : Fin K → ℝ} (hx : ∀ k, 0 ≤ x k) (k : Fin K) :
    x k ≤ (P.jacksonResolv *ᵥ x) k := by
  rw [Matrix.mulVec, dotProduct]
  calc x k = 1 * x k := (one_mul _).symm
    _ ≤ P.jacksonResolv k k * x k :=
        mul_le_mul_of_nonneg_right (hP.one_le_jacksonResolv_diag k) (hx k)
    _ ≤ ∑ j : Fin K, P.jacksonResolv k j * x j :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hP.jacksonResolv_nonneg k j) (hx j))
          (Finset.mem_univ k)

/-- Every canonical stability weight satisfies $w_k \ge 1$. -/
theorem IsSubstochasticRouting.one_le_jacksonWeights (hP : IsSubstochasticRouting P)
    (k : Fin K) : 1 ≤ P.jacksonWeights k := by
  rw [jacksonWeights_def]
  exact hP.le_jacksonResolv_mulVec (fun _ ↦ zero_le_one) k

/-- Every canonical stability weight is strictly positive. -/
theorem IsSubstochasticRouting.jacksonWeights_pos (hP : IsSubstochasticRouting P) (k : Fin K) :
    0 < P.jacksonWeights k :=
  lt_of_lt_of_le zero_lt_one (hP.one_le_jacksonWeights k)

/-- Resolvent-weight equation $(I - P^\top) w = \mathbf{1}$. -/
theorem IsSubstochasticRouting.one_sub_transpose_mulVec_jacksonWeights
    (hP : IsSubstochasticRouting P) (k : Fin K) :
    ((1 - Pᵀ) *ᵥ P.jacksonWeights) k = 1 := by
  rw [jacksonWeights_def, Matrix.mulVec_mulVec, hP.one_sub_transpose_mul_jacksonResolv,
    Matrix.one_mulVec]

/-- Routing contraction $(P^\top w)_k = w_k - 1$. -/
theorem IsSubstochasticRouting.transpose_mulVec_jacksonWeights (hP : IsSubstochasticRouting P)
    (k : Fin K) : (Pᵀ *ᵥ P.jacksonWeights) k = P.jacksonWeights k - 1 := by
  have h := hP.one_sub_transpose_mulVec_jacksonWeights k
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h
  linarith

/-- The stability slack satisfies $\delta > 0$ for `[NeZero K]`. -/
theorem IsSubstochasticRouting.jacksonSlack_pos [NeZero K] (hP : IsSubstochasticRouting P) :
    0 < P.jacksonSlack := by
  rw [jacksonSlack_def, inv_pos]
  obtain ⟨k₀⟩ := (inferInstance : Nonempty (Fin K))
  exact lt_of_lt_of_le (hP.jacksonWeights_pos k₀)
    (Finset.le_sup' (fun k ↦ P.jacksonWeights k) (Finset.mem_univ k₀))

/-- The stability slack satisfies $\delta \le 1$ for `[NeZero K]`. -/
theorem IsSubstochasticRouting.jacksonSlack_le_one [NeZero K] (hP : IsSubstochasticRouting P) :
    P.jacksonSlack ≤ 1 := by
  rw [jacksonSlack_def]
  obtain ⟨k₀⟩ := (inferInstance : Nonempty (Fin K))
  have hle : 1 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ P.jacksonWeights k) :=
    (hP.one_le_jacksonWeights k₀).trans
      (Finset.le_sup' (fun k ↦ P.jacksonWeights k) (Finset.mem_univ k₀))
  exact inv_le_one_of_one_le₀ hle

/-- Quantitative routing contraction $(P^\top w)_k \le (1 - \delta) w_k$. -/
theorem IsSubstochasticRouting.mulVec_jacksonWeights_le [NeZero K] (hP : IsSubstochasticRouting P)
    (k : Fin K) : (Pᵀ *ᵥ P.jacksonWeights) k ≤ (1 - P.jacksonSlack) * P.jacksonWeights k := by
  rw [hP.transpose_mulVec_jacksonWeights k]
  set M := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ P.jacksonWeights j)
  have hM_pos : 0 < M := lt_of_lt_of_le (hP.jacksonWeights_pos k)
    (Finset.le_sup' (fun j ↦ P.jacksonWeights j) (Finset.mem_univ k))
  have hwk_le : P.jacksonWeights k ≤ M :=
    Finset.le_sup' (fun j ↦ P.jacksonWeights j) (Finset.mem_univ k)
  have h1 : P.jacksonSlack * P.jacksonWeights k ≤ 1 := by
    rw [jacksonSlack_def]
    calc M⁻¹ * P.jacksonWeights k ≤ M⁻¹ * M :=
          mul_le_mul_of_nonneg_left hwk_le (inv_nonneg.mpr hM_pos.le)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  linarith

/-- Every canonical stability weight is bounded above by $\delta^{-1}$. -/
theorem IsSubstochasticRouting.jacksonWeights_le_inv_jacksonSlack [NeZero K]
    (hP : P.IsSubstochasticRouting) (k : Fin K) :
    P.jacksonWeights k ≤ P.jacksonSlack⁻¹ := by
  have h1 := hP.transpose_mulVec_jacksonWeights k
  have h2 := hP.mulVec_jacksonWeights_le k
  rw [← one_div, le_div_iff₀ hP.jacksonSlack_pos]
  linarith

/-- Perron–Frobenius left eigenvector for $\hat{P} = (I - P^\top)^{-1}$: there exist $\hat{r} \ge 1$
and a nonzero entrywise nonnegative vector $v$ with $v^\top \hat{P} = \hat{r} v^\top$. -/
theorem IsSubstochasticRouting.exists_perron_jacksonResolv [NeZero K]
    (hP : IsSubstochasticRouting P) :
    ∃ r : ℝ, 1 ≤ r ∧ ∃ v : Fin K → ℝ,
      (∀ k, 0 ≤ v k) ∧ v ≠ 0 ∧ P.jacksonResolvᵀ *ᵥ v = r • v := by
  have hnn : ∀ i j : Fin K, 0 ≤ P.jacksonResolvᵀ i j := fun i j ↦ hP.jacksonResolv_nonneg j i
  obtain ⟨r, hr0, -, v, hv0, hvne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hnn
  have hr1 : 1 ≤ r := by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hvne
    have hvk₀ : 0 < v k₀ := (hv0 k₀).lt_of_ne' hk₀
    have hle : v k₀ ≤ (P.jacksonResolvᵀ *ᵥ v) k₀ := by
      rw [Matrix.mulVec, dotProduct]
      calc v k₀ = 1 * v k₀ := (one_mul _).symm
        _ ≤ P.jacksonResolv k₀ k₀ * v k₀ :=
            mul_le_mul_of_nonneg_right (hP.one_le_jacksonResolv_diag k₀) hvk₀.le
        _ ≤ ∑ j : Fin K, P.jacksonResolv j k₀ * v j :=
            Finset.single_le_sum (fun j _ ↦ mul_nonneg (hP.jacksonResolv_nonneg j k₀) (hv0 j))
              (Finset.mem_univ k₀)
    have hrk₀ : (P.jacksonResolvᵀ *ᵥ v) k₀ = r * v k₀ := by
      simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hAv k₀
    rw [hrk₀] at hle
    exact (le_mul_iff_one_le_left hvk₀).mp hle
  exact ⟨r, hr1, v, hv0, hvne, hAv⟩

end SubstochasticProps

end RoutingAndResolvent

end Matrix

namespace ProbabilityTheory

section SubcriticalRates

variable {K : ℕ}

/-- Raw drift vector $\nu = (I - P^\top)\mu - \lambda$ associated with routing matrix $P$,
exogenous arrival rates $\lambda$, and service rates $\mu$. -/
def jacksonDrift (P : Matrix (Fin K) (Fin K) ℝ) (lam mu : Fin K → ℝ) : Fin K → ℝ :=
  (1 - Pᵀ) *ᵥ mu - lam

/-- Definitional equation for `ProbabilityTheory.jacksonDrift`. -/
lemma jacksonDrift_def (P : Matrix (Fin K) (Fin K) ℝ) (lam mu : Fin K → ℝ) :
    jacksonDrift P lam mu = (1 - Pᵀ) *ᵥ mu - lam := rfl

/-- Definitional evaluation of `ProbabilityTheory.jacksonDrift`. -/
@[simp, grind =]
lemma jacksonDrift_apply (P : Matrix (Fin K) (Fin K) ℝ) (lam mu : Fin K → ℝ) (k : Fin K) :
    jacksonDrift P lam mu k = mu k - (Pᵀ *ᵥ mu) k - lam k := by
  simp [jacksonDrift_def, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Effective drift vector
$\hat{\nu} = \hat{P}\nu = (I - P^\top)^{-1}((I - P^\top)\mu - \lambda)$. -/
def jacksonEffectiveDrift (P : Matrix (Fin K) (Fin K) ℝ) (lam mu : Fin K → ℝ) : Fin K → ℝ :=
  P.jacksonResolv *ᵥ jacksonDrift P lam mu

/-- Definitional equation for `ProbabilityTheory.jacksonEffectiveDrift`. -/
lemma jacksonEffectiveDrift_def (P : Matrix (Fin K) (Fin K) ℝ) (lam mu : Fin K → ℝ) :
    jacksonEffectiveDrift P lam mu = P.jacksonResolv *ᵥ jacksonDrift P lam mu := rfl

/-- When $P$ is a substochastic routing matrix, $\hat{\nu} = \mu - \hat{P}\lambda$. -/
theorem jacksonEffectiveDrift_eq_sub {P : Matrix (Fin K) (Fin K) ℝ}
    (hP : P.IsSubstochasticRouting) (lam mu : Fin K → ℝ) :
    jacksonEffectiveDrift P lam mu = mu - P.jacksonResolv *ᵥ lam := by
  rw [jacksonEffectiveDrift_def, jacksonDrift_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    hP.jacksonResolv_mul_one_sub_transpose, Matrix.one_mulVec]

/-- Subcriticality condition: positive exogenous arrival and service rates with
$\mu > (I - P^\top)^{-1}\lambda$ entrywise. -/
def IsSubcriticalRates (P : Matrix (Fin K) (Fin K) ℝ) (lam mu : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 < lam k) ∧ (∀ k : Fin K, 0 < mu k) ∧
    ∀ k : Fin K, (P.jacksonResolv *ᵥ lam) k < mu k

/-- Definitional unfolding of `ProbabilityTheory.IsSubcriticalRates`. -/
lemma isSubcriticalRates_def (P : Matrix (Fin K) (Fin K) ℝ) (lam mu : Fin K → ℝ) :
    IsSubcriticalRates P lam mu =
      ((∀ k : Fin K, 0 < lam k) ∧ (∀ k : Fin K, 0 < mu k) ∧
        ∀ k : Fin K, (P.jacksonResolv *ᵥ lam) k < mu k) := rfl

/-- Characterization of `ProbabilityTheory.IsSubcriticalRates`. -/
@[simp, grind =]
theorem isSubcriticalRates_iff (P : Matrix (Fin K) (Fin K) ℝ) (lam mu : Fin K → ℝ) :
    IsSubcriticalRates P lam mu ↔
      (∀ k : Fin K, 0 < lam k) ∧ (∀ k : Fin K, 0 < mu k) ∧
        ∀ k : Fin K, (P.jacksonResolv *ᵥ lam) k < mu k := Iff.rfl

/-- Under `P.IsSubstochasticRouting`, subcriticality is equivalent to positivity of `lam`, `mu`, and
the effective drift $\hat{\nu} = \hat{P}\nu$. -/
theorem isSubcriticalRates_iff_effectiveDrift_pos {P : Matrix (Fin K) (Fin K) ℝ}
    (hP : P.IsSubstochasticRouting) {lam mu : Fin K → ℝ} :
    IsSubcriticalRates P lam mu ↔
      (∀ k : Fin K, 0 < lam k) ∧ (∀ k : Fin K, 0 < mu k) ∧
        ∀ k : Fin K, 0 < jacksonEffectiveDrift P lam mu k := by
  simp only [isSubcriticalRates_iff, jacksonEffectiveDrift_eq_sub hP, Pi.sub_apply, sub_pos]

/-- Heavy-traffic scaling convergence of effective drift: if
$c_n (\lambda_n - (I - P^\top)\mu_n) \to r$, then $c_n \hat{\nu}_n \to -\hat{P} r$. -/
theorem tendsto_smul_jacksonEffectiveDrift {P : Matrix (Fin K) (Fin K) ℝ}
    {c : ℕ → ℝ} {lam mu : ℕ → Fin K → ℝ} {r : Fin K → ℝ}
    (hr : Tendsto (fun n ↦ c n • (lam n - (1 - Pᵀ) *ᵥ mu n)) atTop (𝓝 r)) :
    Tendsto (fun n ↦ c n • jacksonEffectiveDrift P (lam n) (mu n)) atTop
      (𝓝 (-P.jacksonResolv *ᵥ r)) := by
  have hcont : Continuous (fun x : Fin K → ℝ ↦ -P.jacksonResolv *ᵥ x) :=
    continuous_const.matrix_mulVec continuous_id
  refine (hcont.tendsto r |>.comp hr).congr fun n ↦ ?_
  ext k
  have h1 : jacksonDrift P (lam n) (mu n) = -(lam n - (1 - Pᵀ) *ᵥ mu n) := by
    rw [jacksonDrift_def, neg_sub]
  simp only [Function.comp_apply, jacksonEffectiveDrift_def, h1, Matrix.mulVec_smul,
    Matrix.mulVec_neg, Matrix.neg_mulVec, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- Eventually uniform positive lower bound on `jacksonEffectiveDrift` under negative heavy-traffic
limit $r < 0$. -/
theorem eventually_pos_lower_bound_jacksonEffectiveDrift [NeZero K]
    {P : Matrix (Fin K) (Fin K) ℝ} (hP : P.IsSubstochasticRouting)
    {c : ℕ → ℝ} (hc_pos : ∀ᶠ n in atTop, 0 < c n)
    {lam mu : ℕ → Fin K → ℝ} {r : Fin K → ℝ} (hr_neg : ∀ k, r k < 0)
    (hr : Tendsto (fun n ↦ c n • (lam n - (1 - Pᵀ) *ᵥ mu n)) atTop (𝓝 r)) :
    ∃ c₀ > 0, ∀ᶠ n in atTop, ∀ k : Fin K,
      c₀ / c n ≤ jacksonEffectiveDrift P (lam n) (mu n) k := by
  have hlim := tendsto_smul_jacksonEffectiveDrift (P := P) hr
  have hlim_neg : ∀ k : Fin K, 0 < (-P.jacksonResolv *ᵥ r) k := fun k ↦ by
    have hpos : ∀ j : Fin K, 0 < -r j := fun j ↦ neg_pos.mpr (hr_neg j)
    rw [Matrix.neg_mulVec, Pi.neg_apply]
    have hle := hP.le_jacksonResolv_mulVec (fun j ↦ (hpos j).le) k
    have hneg_r : P.jacksonResolv *ᵥ (fun j ↦ -r j) = -(P.jacksonResolv *ᵥ r) :=
      Matrix.mulVec_neg _ _
    rw [hneg_r, Pi.neg_apply] at hle
    exact lt_of_lt_of_le (hpos k) hle
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (-P.jacksonResolv *ᵥ r) k)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hlim_neg k
  let c₀ : ℝ := m / 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
  have hev_k : ∀ k : Fin K, ∀ᶠ n in atTop,
      c₀ ≤ (c n • jacksonEffectiveDrift P (lam n) (mu n)) k := fun k ↦ by
    have hkm : m ≤ (-P.jacksonResolv *ᵥ r) k := Finset.inf'_le _ (Finset.mem_univ k)
    have hlt : c₀ < (-P.jacksonResolv *ᵥ r) k := by dsimp [c₀]; linarith
    exact (tendsto_pi_nhds.mp hlim k).eventually (le_mem_nhds hlt)
  have hev_all : ∀ᶠ n in atTop, ∀ k : Fin K,
      c₀ ≤ c n * jacksonEffectiveDrift P (lam n) (mu n) k := by
    filter_upwards [Filter.eventually_all.mpr hev_k] with n hn k
    simpa [Pi.smul_apply, smul_eq_mul] using hn k
  refine ⟨c₀, hc₀_pos, ?_⟩
  filter_upwards [hev_all, hc_pos] with n hn hcn k
  exact (div_le_iff₀ hcn).mpr (by linarith [hn k])

end SubcriticalRates

end ProbabilityTheory

namespace Matrix

/-- Symmetric $2$-station routing matrix $P = \begin{pmatrix} 0 & 1/2 \\ 1/2 & 0 \end{pmatrix}$. -/
def symmTwoRouting : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)

/-- Definitional evaluation of `Matrix.symmTwoRouting`. -/
@[simp, grind =]
lemma symmTwoRouting_apply (i j : Fin 2) :
    symmTwoRouting i j = if i = j then 0 else (1 / 2 : ℝ) := rfl

/-- Explicit inverse $(I - P^\top)^{-1} = \begin{pmatrix} 4/3 & 2/3 \\ 2/3 & 4/3 \end{pmatrix}$
for `Matrix.symmTwoRouting`. -/
def symmTwoResolv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (4 / 3 : ℝ) else (2 / 3 : ℝ)

/-- Entrywise evaluation of `Matrix.symmTwoResolv`. -/
@[simp, grind =]
lemma symmTwoResolv_apply (i j : Fin 2) :
    symmTwoResolv i j = if i = j then (4 / 3 : ℝ) else (2 / 3 : ℝ) := rfl

/-- `Matrix.symmTwoRouting` is a substochastic routing matrix with $\mathrm{sp}(P) < 1$. -/
theorem isSubstochasticRouting_symmTwo : IsSubstochasticRouting symmTwoRouting := by
  have hmul : (1 - symmTwoRouting) * symmTwoResolv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> norm_num
  have hnnP : ∀ i j : Fin 2, 0 ≤ symmTwoRouting i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num
  have hnnU : ∀ i j : Fin 2, 0 ≤ symmTwoResolv i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨hnnP, fun i ↦ ?_,
    realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg hnnP hmul hnnU⟩
  fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num

/-- `Matrix.jacksonResolv symmTwoRouting = symmTwoResolv`. -/
@[simp]
theorem jacksonResolv_symmTwo : jacksonResolv symmTwoRouting = symmTwoResolv := by
  have hT : symmTwoRoutingᵀ = symmTwoRouting := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hmul : (1 - symmTwoRoutingᵀ) * symmTwoResolv = 1 := by
    rw [hT]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> norm_num
  rw [jacksonResolv_def]
  exact Matrix.inv_eq_right_inv hmul

/-- Non-vacuity witness: `IsSubcriticalRates symmTwoRouting (fun _ ↦ 1) (fun _ ↦ 3)`. -/
theorem isSubcriticalRates_symmTwo_witness :
    ProbabilityTheory.IsSubcriticalRates symmTwoRouting (fun _ ↦ 1) (fun _ ↦ 3) := by
  refine ⟨fun _ ↦ one_pos, fun _ ↦ by norm_num, fun k ↦ ?_⟩
  rw [jacksonResolv_symmTwo]
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

end Matrix
