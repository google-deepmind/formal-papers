module

public import PaperLib.Optimization.SumOfSquares.MarkovLukacs
public import PaperLib.Probability.Moments.Hamburger
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.ContinuousMap.Weierstrass

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Truncated Compact-Interval Moment Matrices and Product Measure Extension

This module develops the truncated univariate moment problem on compact intervals
$[a, b] \subset \mathbb{R}$ ($a < b$) and its multi-dimensional product-measure extension on
compact boxes $\prod_{i} [a_i, b_i]$ (in particular $[-1, 1]^D$), bridging the degree-bounded
Markov–Lukács theorem (`Optimization.SumOfSquares.mem_intervalSOSCone_iff`), Marcel Riesz's
positive linear extension theorem (`riesz_extension`), Weierstrass polynomial density and bounded
linear extension on $C([a, b], \mathbb{R})$, and the compact Riesz–Markov–Kakutani theorem
(`LinearMap.exists_regular_integral_eq`):

1. **Polynomial-weighted truncated moment matrices (`truncMomentMatrix`)**: for a sequence
   $\mu : \mathbb{N} \to \mathbb{R}$, polynomial weight $g \in \mathbb{R}[X]$, and order
   $d \in \mathbb{N}$, the $(d + 1) \times (d + 1)$ symmetric matrix with $(i, j)$-entry
   $\sum_{k=0}^{\deg g} g_k \mu_{k + i + j}$, its quadratic form identity
   $c^{\mathsf{T}} M_d(\mu; g) c = L_\mu(g q^2)$, specialization to the Hankel matrix
   $M_d(\mu; 1) = H_{d+1}(\mu)$ and the localization matrix
   $M_d(\mu; 1 - X^2)_{i, j} = \mu_{i + j} - \mu_{i + j + 2}$, and positivity of $L_\mu$ on
   polynomials of degree at most $2d$ nonnegative on $[a, b]$.
2. **Positive polynomial extension and Weierstrass / BLT extension on $C([a, b], \mathbb{R})$**:
   the canonical polynomial evaluation map `polyToContinuousMapIcc` is injective for $a < b$ and
   has dense range in $C([a, b], \mathbb{R})$; every positive linear functional on degree-bounded
   polynomials extends via `riesz_extension` to a positive functional on $\mathbb{R}[X]$, which in
   turn extends uniquely by continuity (`LinearMap.extendOfNorm`) to a positive bounded linear
   functional on $C([a, b], \mathbb{R})$.
3. **Truncated compact-interval moment theorem (`exists_measure_Icc_trunc_moments_iff`)**: for
   $a < b$ and $d \in \mathbb{N}$, `IsTruncIntervalMomentPSD a b d μ` (that is,
   $M_d(\mu; 1) \succeq 0$ and, when $d \ge 1$, $M_{d-1}(\mu; (X - a)(b - X)) \succeq 0$) holds if
   and only if there exists a finite regular Borel measure $m$ on $\mathbb{R}$ supported on
   $[a, b]$ matching the moments $\int x^k\,dm(x) = \mu_k$ for all $k \le 2d$ (and hence all
   $k \le d$), with probability-measure specialization when $\mu_0 = 1$ and explicit $[-1, 1]$
   forms using $1 - X^2$.
4. **Product-measure extension on compact boxes
   (`exists_pi_measure_box_of_isTruncIntervalMomentPSD`)**: combining one-dimensional representing
   probability measures via `Measure.pi` yields a regular Borel probability measure on
   $\mathbb{R}^D$ supported on $\prod_{i} [a_i, b_i]$ (in particular $[-1, 1]^D$) matching all
   product moments $\prod_{i} \mu_i(n_i)$ for $n_i \le 2d$.
5. **Sharpness and independence witnesses**: Dirac geometric moments satisfy the PSD criteria;
   $(1, 0, 2, 0, \dots)$ satisfies $M_1(\mu; 1) \succeq 0$ (and the degree-$0$ criterion without
   subtraction artifacts) while failing $M_0(\mu; 1 - X^2) \succeq 0$; $(1, 2, 1, 0, \dots)$
   satisfies $M_0(\mu; 1 - X^2) \succeq 0$ while failing $M_1(\mu; 1) \succeq 0$.

## Main declarations

- `MeasureTheory.truncMomentMatrix`, `MeasureTheory.truncMomentMatrix_def`,
  `MeasureTheory.truncMomentMatrix_apply`, `MeasureTheory.isSymm_truncMomentMatrix`,
  `MeasureTheory.isHermitian_truncMomentMatrix`,
  `MeasureTheory.truncMomentMatrix_one_eq_hankelMatrix`,
  `MeasureTheory.truncMomentMatrix_one_sub_X_sq_apply`,
  `MeasureTheory.dotProduct_mulVec_truncMomentMatrix`,
  `MeasureTheory.dotProduct_coeff_mulVec_truncMomentMatrix`,
  `MeasureTheory.posSemidef_truncMomentMatrix_iff`,
  `MeasureTheory.posSemidef_truncMomentMatrix_of_le`,
  `MeasureTheory.momentLinearMap_mul_isUniBoundedSOS_nonneg`.
- `MeasureTheory.IsTruncIntervalMomentPSD`, `MeasureTheory.isTruncIntervalMomentPSD_def`,
  `MeasureTheory.isTruncIntervalMomentPSD_iff`,
  `MeasureTheory.isTruncIntervalMomentPSD_negOne_one_iff`,
  `MeasureTheory.momentLinearMap_nonneg_of_mem_intervalSOSCone`,
  `MeasureTheory.momentLinearMap_nonneg_of_eval_nonneg_Icc`.
- `MeasureTheory.polyToContinuousMapIcc`, `MeasureTheory.polyToContinuousMapIcc_def`,
  `MeasureTheory.polyToContinuousMapIcc_apply`,
  `MeasureTheory.polyToContinuousMapIcc_injective`,
  `MeasureTheory.denseRange_polyToContinuousMapIcc`,
  `MeasureTheory.existsUnique_continuousLinearMap_Icc_of_bound`,
  `MeasureTheory.existsUnique_continuousLinearMap_Icc_of_nonneg`,
  `MeasureTheory.exists_positive_extension_polynomial_Icc`.
- `MeasureTheory.exists_measure_Icc_of_isTruncIntervalMomentPSD`,
  `MeasureTheory.posSemidef_truncMomentMatrix_of_measure_Icc`,
  `MeasureTheory.isTruncIntervalMomentPSD_of_measure_Icc`,
  `MeasureTheory.exists_measure_Icc_trunc_moments_iff`,
  `MeasureTheory.exists_measure_Icc_negOne_one_of_truncMomentMatrix_posSemidef`.
- `ProbabilityTheory.exists_isProbabilityMeasure_Icc_of_isTruncIntervalMomentPSD`,
  `ProbabilityTheory.exists_isProbabilityMeasure_Icc_negOne_one_of_truncMomentMatrix_posSemidef`,
  `ProbabilityTheory.exists_pi_measure_box_of_isTruncIntervalMomentPSD`,
  `ProbabilityTheory.exists_pi_measure_Icc_negOne_one_of_truncMomentMatrix_posSemidef`.
- `MeasureTheory.isTruncIntervalMomentPSD_pow`,
  `MeasureTheory.oneZeroTwoSeq`,
  `MeasureTheory.posSemidef_truncMomentMatrix_one_oneZeroTwoSeq`,
  `MeasureTheory.not_posSemidef_truncMomentMatrix_one_sub_X_sq_oneZeroTwoSeq`,
  `MeasureTheory.not_isTruncIntervalMomentPSD_oneZeroTwoSeq`,
  `MeasureTheory.isTruncIntervalMomentPSD_zero_oneZeroTwoSeq`,
  `MeasureTheory.posSemidef_truncMomentMatrix_one_sub_X_sq_oneTwoOneSeq`,
  `MeasureTheory.not_posSemidef_truncMomentMatrix_one_oneTwoOneSeq`,
  `MeasureTheory.not_isTruncIntervalMomentPSD_oneTwoOneSeq`.

## References

* Pierre-David Letourneau, Dalton Jones, Matthew Morse, M. Harper Langston, *An Efficient
  Framework for Global Non-Convex Polynomial Optimization over the Hypercube*, arXiv:2308.16731
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Set Optimization.SumOfSquares

namespace MeasureTheory

section TruncMomentMatrix

/-- The order-$d$ polynomial-weighted truncated moment (localizing) matrix $M_d(\mu; g)$ of size
$(d + 1) \times (d + 1)$ associated with a real sequence $\mu : \mathbb{N} \to \mathbb{R}$ and
weight polynomial $g \in \mathbb{R}[X]$, with $(i, j)$-entry
$\sum_{k=0}^{\deg g} g_k \mu_{k + i + j}$. -/
@[expose] def truncMomentMatrix (d : ℕ) (μ : ℕ → ℝ) (g : ℝ[X]) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ ∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k * μ (k + (i : ℕ) + (j : ℕ))

/-- Definitional unfolding of `truncMomentMatrix`. -/
lemma truncMomentMatrix_def (d : ℕ) (μ : ℕ → ℝ) (g : ℝ[X]) :
    truncMomentMatrix d μ g =
      Matrix.of fun (i j : Fin (d + 1)) ↦
        ∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k * μ (k + (i : ℕ) + (j : ℕ)) :=
  rfl

/-- The $(i, j)$-entry of `truncMomentMatrix d μ g` equals
$\sum_{k=0}^{\deg g} g_k \mu_{k + i + j}$. -/
@[simp, grind =]
theorem truncMomentMatrix_apply (d : ℕ) (μ : ℕ → ℝ) (g : ℝ[X]) (i j : Fin (d + 1)) :
    truncMomentMatrix d μ g i j =
      ∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k * μ (k + (i : ℕ) + (j : ℕ)) :=
  rfl

/-- Every polynomial-weighted truncated moment matrix is symmetric. -/
theorem isSymm_truncMomentMatrix (d : ℕ) (μ : ℕ → ℝ) (g : ℝ[X]) :
    (truncMomentMatrix d μ g).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, truncMomentMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_assoc, add_comm (j : ℕ) (i : ℕ), ← add_assoc]

/-- Every real polynomial-weighted truncated moment matrix is Hermitian. -/
theorem isHermitian_truncMomentMatrix (d : ℕ) (μ : ℕ → ℝ) (g : ℝ[X]) :
    (truncMomentMatrix d μ g).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using isSymm_truncMomentMatrix d μ g

/-- For weight $g = 1$, the order-$d$ truncated moment matrix coincides with the
$(d + 1) \times (d + 1)$ Hankel matrix `hankelMatrix μ (d + 1)`. -/
@[simp]
theorem truncMomentMatrix_one_eq_hankelMatrix (d : ℕ) (μ : ℕ → ℝ) :
    truncMomentMatrix d μ 1 = hankelMatrix μ (d + 1) := by
  ext i j
  simp [truncMomentMatrix_apply, hankelMatrix_apply]

/-- For weight $g = 1 - X^2$, the $(i, j)$-entry of `truncMomentMatrix d μ (1 - X ^ 2)` equals
$\mu_{i + j} - \mu_{i + j + 2}$. -/
theorem truncMomentMatrix_one_sub_X_sq_apply (d : ℕ) (μ : ℕ → ℝ) (i j : Fin (d + 1)) :
    truncMomentMatrix d μ (1 - X ^ 2) i j =
      μ ((i : ℕ) + (j : ℕ)) - μ ((i : ℕ) + (j : ℕ) + 2) := by
  have hdeg : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [sub_eq_add_neg, add_comm, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  rw [truncMomentMatrix_apply, hdeg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_sub,
    AddMonoidAlgebra.coeff_one_zero, coeff_X_pow]
  have h1 : (1 : ℝ[X]).coeff 1 = 0 := coeff_one
  have h2 : (1 : ℝ[X]).coeff 2 = 0 := coeff_one
  simp only [h1, h2, Nat.zero_ne_add_one, ↓reduceIte, sub_zero, one_mul,
    OfNat.one_ne_ofNat, zero_mul, add_zero, sub_self, zero_sub, neg_mul]
  rw [show 2 + (i : ℕ) + (j : ℕ) = (i : ℕ) + (j : ℕ) + 2 by omega]
  ring

/-- Quadratic form identity for `truncMomentMatrix`: for any coefficient vector
$c : \mathrm{Fin}(d + 1) \to \mathbb{R}$, the quadratic form $c^{\mathsf{T}} M_d(\mu; g) c$ equals
$L_\mu(g \cdot (\sum_{i=0}^{d} c_i X^i)^2)$. -/
theorem dotProduct_mulVec_truncMomentMatrix (d : ℕ) (μ : ℕ → ℝ) (g : ℝ[X])
    (c : Fin (d + 1) → ℝ) :
    dotProduct c ((truncMomentMatrix d μ g).mulVec c) =
      momentLinearMap μ (g * (∑ i : Fin (d + 1), C (c i) * X ^ (i : ℕ)) ^ 2) := by
  have hg : g = ∑ k ∈ Finset.range (g.natDegree + 1), C (g.coeff k) * X ^ k :=
    g.as_sum_range_C_mul_X_pow
  have hsq : (∑ i : Fin (d + 1), C (c i) * X ^ (i : ℕ)) ^ 2 =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), C (c i * c j) * X ^ ((i : ℕ) + (j : ℕ)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [C.map_mul, pow_add]; ring
  have hprod : g * (∑ i : Fin (d + 1), C (c i) * X ^ (i : ℕ)) ^ 2 =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k ∈ Finset.range (g.natDegree + 1),
        C (c i * c j * g.coeff k) * X ^ (k + (i : ℕ) + (j : ℕ)) := by
    rw [hsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [hg]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [C.map_mul, C.map_mul, C.map_mul, pow_add, pow_add]; ring
  rw [hprod, map_sum]
  simp_rw [map_sum]
  simp only [dotProduct, Matrix.mulVec, truncMomentMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, momentLinearMap_X_pow, smul_eq_mul]
  ring

/-- Polynomial quadratic form identity for `truncMomentMatrix`: for any $q \in \mathbb{R}[X]$ with
$\deg q \le d$, evaluating the quadratic form of `truncMomentMatrix d μ g` on the coefficient
vector of $q$ yields `momentLinearMap μ (g * q ^ 2)`. -/
theorem dotProduct_coeff_mulVec_truncMomentMatrix {d : ℕ} (μ : ℕ → ℝ) (g : ℝ[X])
    {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    dotProduct (fun i : Fin (d + 1) ↦ q.coeff i)
      ((truncMomentMatrix d μ g).mulVec (fun i : Fin (d + 1) ↦ q.coeff i)) =
      momentLinearMap μ (g * q ^ 2) := by
  rw [dotProduct_mulVec_truncMomentMatrix]
  have hq_eq : (∑ i : Fin (d + 1), C (q.coeff i) * X ^ (i : ℕ)) = q := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ C (q.coeff m) * X ^ m) (d + 1)]
    exact (q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)).symm
  rw [hq_eq]

/-- Characterization of positive semidefiniteness of `truncMomentMatrix d μ g`: the matrix
$M_d(\mu; g)$ is positive semidefinite if and only if $L_\mu(g q^2) \ge 0$ for every polynomial
$q \in \mathbb{R}[X]$ with $\deg q \le d$. -/
theorem posSemidef_truncMomentMatrix_iff {d : ℕ} {μ : ℕ → ℝ} {g : ℝ[X]} :
    (truncMomentMatrix d μ g).PosSemidef ↔
      ∀ q : ℝ[X], q.natDegree ≤ d → 0 ≤ momentLinearMap μ (g * q ^ 2) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ q hq ↦ ?_, fun hq ↦ ⟨isHermitian_truncMomentMatrix d μ g, fun c ↦ ?_⟩⟩
  · have h := hquad (fun i : Fin (d + 1) ↦ q.coeff i)
    simp only [star_trivial] at h
    rwa [dotProduct_coeff_mulVec_truncMomentMatrix μ g hq] at h
  · let q : ℝ[X] := ∑ i : Fin (d + 1), C (c i) * X ^ (i : ℕ)
    have hq_deg : q.natDegree ≤ d := by
      refine (natDegree_sum_le Finset.univ
        fun i : Fin (d + 1) ↦ C (c i) * X ^ (i : ℕ)).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le d, fun i _ ↦ ?_⟩
      exact (natDegree_C_mul_le _ _).trans
        ((natDegree_X_pow_le _).trans (Nat.lt_succ_iff.mp i.isLt))
    simp only [star_trivial]
    rw [dotProduct_mulVec_truncMomentMatrix]
    exact hq q hq_deg

/-- Positive semidefiniteness of `truncMomentMatrix` is antitone in the truncation order $d$. -/
theorem posSemidef_truncMomentMatrix_of_le {d₁ d₂ : ℕ} {μ : ℕ → ℝ} {g : ℝ[X]} (hd : d₁ ≤ d₂)
    (h : (truncMomentMatrix d₂ μ g).PosSemidef) : (truncMomentMatrix d₁ μ g).PosSemidef :=
  posSemidef_truncMomentMatrix_iff.mpr fun q hq ↦
    posSemidef_truncMomentMatrix_iff.mp h q (hq.trans hd)

/-- If $M_d(\mu; g) \succeq 0$, then $L_\mu(g s) \ge 0$ for every degree-bounded sum of squares
$s$ of half-degree bound $d$. -/
theorem momentLinearMap_mul_isUniBoundedSOS_nonneg {d : ℕ} {μ : ℕ → ℝ} {g s : ℝ[X]}
    (hpsd : (truncMomentMatrix d μ g).PosSemidef) (hs : IsUniBoundedSOS d s) :
    0 ≤ momentLinearMap μ (g * s) := by
  rcases hs with ⟨m, f, hf, rfl⟩
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_nonneg fun j _ ↦ posSemidef_truncMomentMatrix_iff.mp hpsd (f j) (hf j)

/-- A sequence $\mu : \mathbb{N} \to \mathbb{R}$ satisfies the *truncated $[a, b]$ moment matrix
PSD conditions of order $d$* if $M_d(\mu; 1) \succeq 0$ and, whenever $1 \le d$, the localizing
matrix $M_{d-1}(\mu; (X - a)(b - X))$ is positive semidefinite. -/
@[expose] def IsTruncIntervalMomentPSD (a b : ℝ) (d : ℕ) (μ : ℕ → ℝ) : Prop :=
  (truncMomentMatrix d μ 1).PosSemidef ∧
    (1 ≤ d → (truncMomentMatrix (d - 1) μ ((X - C a) * (C b - X))).PosSemidef)

/-- Definitional unfolding of `IsTruncIntervalMomentPSD`. -/
lemma isTruncIntervalMomentPSD_def (a b : ℝ) (d : ℕ) (μ : ℕ → ℝ) :
    IsTruncIntervalMomentPSD a b d μ =
      ((truncMomentMatrix d μ 1).PosSemidef ∧
        (1 ≤ d → (truncMomentMatrix (d - 1) μ ((X - C a) * (C b - X))).PosSemidef)) :=
  rfl

/-- Characterization of `IsTruncIntervalMomentPSD a b d μ`. -/
theorem isTruncIntervalMomentPSD_iff (a b : ℝ) (d : ℕ) (μ : ℕ → ℝ) :
    IsTruncIntervalMomentPSD a b d μ ↔
      (truncMomentMatrix d μ 1).PosSemidef ∧
        (1 ≤ d → (truncMomentMatrix (d - 1) μ ((X - C a) * (C b - X))).PosSemidef) :=
  Iff.rfl

/-- On $[-1, 1]$, `IsTruncIntervalMomentPSD (-1) 1 d μ` simplifies to $M_d(\mu; 1) \succeq 0$
together with $1 \le d \implies M_{d-1}(\mu; 1 - X^2) \succeq 0$. -/
theorem isTruncIntervalMomentPSD_negOne_one_iff (d : ℕ) (μ : ℕ → ℝ) :
    IsTruncIntervalMomentPSD (-1) 1 d μ ↔
      (truncMomentMatrix d μ 1).PosSemidef ∧
        (1 ≤ d → (truncMomentMatrix (d - 1) μ (1 - X ^ 2)).PosSemidef) := by
  have hpoly : (X - C (-1 : ℝ)) * (C 1 - X) = 1 - X ^ 2 := by
    simp only [map_neg, map_one]; ring
  rw [isTruncIntervalMomentPSD_iff, hpoly]

/-- Under `IsTruncIntervalMomentPSD a b d μ`, the moment functional `momentLinearMap μ` is
nonnegative on `intervalSOSCone a b (2 * d)`. -/
theorem momentLinearMap_nonneg_of_mem_intervalSOSCone {a b : ℝ} {d : ℕ} {μ : ℕ → ℝ}
    (hpsd : IsTruncIntervalMomentPSD a b d μ) {p : ℝ[X]}
    (hp : p ∈ intervalSOSCone a b (2 * d)) : 0 ≤ momentLinearMap μ p := by
  rcases d with _ | m
  · rw [mul_zero, mem_intervalSOSCone_zero_iff] at hp
    simpa only [one_mul] using momentLinearMap_mul_isUniBoundedSOS_nonneg hpsd.1 hp
  · rw [mem_intervalSOSCone_two_mul_succ_iff] at hp
    rcases hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    rw [map_add]
    have h0 : 0 ≤ momentLinearMap μ s₀ := by
      simpa only [one_mul] using momentLinearMap_mul_isUniBoundedSOS_nonneg hpsd.1 hs₀
    have h1 : 0 ≤ momentLinearMap μ ((X - C a) * (C b - X) * s₁) :=
      momentLinearMap_mul_isUniBoundedSOS_nonneg (hpsd.2 (Nat.succ_pos m)) hs₁
    exact add_nonneg h0 h1

/-- Under `IsTruncIntervalMomentPSD a b d μ` with $a < b$, the moment functional
`momentLinearMap μ` is nonnegative on every polynomial $p \in \mathbb{R}[X]$ of degree at most
$2d$ that is nonnegative on $[a, b]$. -/
theorem momentLinearMap_nonneg_of_eval_nonneg_Icc {a b : ℝ} (hab : a < b) {d : ℕ} {μ : ℕ → ℝ}
    (hpsd : IsTruncIntervalMomentPSD a b d μ) {p : ℝ[X]} (hdeg : p.natDegree ≤ 2 * d)
    (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) : 0 ≤ momentLinearMap μ p :=
  momentLinearMap_nonneg_of_mem_intervalSOSCone hpsd
    ((mem_intervalSOSCone_iff hab).mpr ⟨hdeg, hnonneg⟩)

/-- Every sequence satisfying `IsTruncIntervalMomentPSD a b d μ` has nonnegative zeroth moment
$\mu_0 \ge 0$. -/
theorem IsTruncIntervalMomentPSD.zero_nonneg {a b : ℝ} {d : ℕ} {μ : ℕ → ℝ}
    (hpsd : IsTruncIntervalMomentPSD a b d μ) : 0 ≤ μ 0 := by
  have h := posSemidef_truncMomentMatrix_iff.mp hpsd.1 1 (by simp)
  rw [one_pow, mul_one, ← pow_zero (X : ℝ[X]), momentLinearMap_X_pow] at h
  exact h

end TruncMomentMatrix

section ContinuousExtensionIcc

/-- Canonical linear map sending a polynomial $p \in \mathbb{R}[X]$ to its restriction
$x \mapsto p(x)$ in $C([a, b], \mathbb{R})$. -/
@[expose] noncomputable def polyToContinuousMapIcc (a b : ℝ) : ℝ[X] →ₗ[ℝ] C(Set.Icc a b, ℝ) where
  toFun p := p.toContinuousMapOn (Set.Icc a b)
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp

/-- Definitional unfolding of `polyToContinuousMapIcc`. -/
lemma polyToContinuousMapIcc_def (a b : ℝ) (p : ℝ[X]) :
    polyToContinuousMapIcc a b p = p.toContinuousMapOn (Set.Icc a b) :=
  rfl

/-- Evaluating `polyToContinuousMapIcc a b p` at $x \in [a, b]$ yields $p(x)$. -/
@[simp, grind =]
theorem polyToContinuousMapIcc_apply (a b : ℝ) (p : ℝ[X]) (x : Set.Icc a b) :
    polyToContinuousMapIcc a b p x = p.eval (x : ℝ) :=
  rfl

/-- For $a < b$, `polyToContinuousMapIcc a b` is injective because $[a, b]$ is infinite. -/
theorem polyToContinuousMapIcc_injective {a b : ℝ} (hab : a < b) :
    Function.Injective (polyToContinuousMapIcc a b) := by
  intro p q hpq
  rw [← sub_eq_zero]
  let r : ℝ[X] := p - q
  have hba : 0 < b - a := sub_pos.mpr hab
  let f : ℕ → ℝ := fun k ↦ a + (b - a) / ((k : ℝ) + 1)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hdiv : (b - a) / ((k₁ : ℝ) + 1) = (b - a) / ((k₂ : ℝ) + 1) := add_left_cancel h
    have hinv : ((k₁ : ℝ) + 1)⁻¹ = ((k₂ : ℝ) + 1)⁻¹ :=
      mul_left_cancel₀ hba.ne' (by simpa [div_eq_mul_inv] using hdiv)
    have hcast : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 := inv_injective hinv
    exact Nat.cast_injective (add_right_cancel hcast)
  have hf_mem : ∀ k : ℕ, f k ∈ Set.Icc a b := fun k ↦ by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨by linarith [div_nonneg hba.le hpos.le], ?_⟩
    have hle : (b - a) / ((k : ℝ) + 1) ≤ b - a := div_le_self hba.le hk
    linarith
  have heval : ∀ k : ℕ, r.eval (f k) = 0 := fun k ↦ by
    have h := congrFun (congrArg DFunLike.coe hpq) ⟨f k, hf_mem k⟩
    simp only [polyToContinuousMapIcc_apply] at h
    simp [r, h]
  let S : Finset ℝ := (Finset.range (r.natDegree + 1)).image f
  have hcard : r.natDegree < S.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
    omega
  exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero' r S
    (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact heval k) hcard

/-- By the Weierstrass approximation theorem, the image of `polyToContinuousMapIcc a b` is dense
in $C([a, b], \mathbb{R})$. -/
theorem denseRange_polyToContinuousMapIcc (a b : ℝ) :
    DenseRange (polyToContinuousMapIcc a b) := by
  intro f
  have hcl : f ∈ closure (polynomialFunctions (Set.Icc a b) : Set C(Set.Icc a b, ℝ)) :=
    continuousMap_mem_polynomialFunctions_closure a b f
  have hrange : (polynomialFunctions (Set.Icc a b) : Set C(Set.Icc a b, ℝ)) =
      Set.range (polyToContinuousMapIcc a b) := by
    ext g
    simp [polynomialFunctions, polyToContinuousMapIcc_def]
  rwa [hrange] at hcl

/-- **Bounded Linear Transformation (BLT) extension on $C([a, b], \mathbb{R})$**: any linear
functional $L : \mathbb{R}[X] \to \mathbb{R}$ satisfying $|L(p)| \le C \|p\|_{C([a, b])}$ extends
uniquely to a continuous linear functional $\Lambda \in C([a, b], \mathbb{R})^*$ with
$\|\Lambda\| \le C$. -/
theorem existsUnique_continuousLinearMap_Icc_of_bound (a b : ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ p : ℝ[X], |L p| ≤ C * ‖polyToContinuousMapIcc a b p‖) :
    ∃! Λ : C(Set.Icc a b, ℝ) →L[ℝ] ℝ,
      (∀ p : ℝ[X], Λ (polyToContinuousMapIcc a b p) = L p) ∧ ‖Λ‖ ≤ C := by
  have hdense := denseRange_polyToContinuousMapIcc a b
  have hnorm : ∀ p : ℝ[X], ‖L p‖ ≤ C * ‖polyToContinuousMapIcc a b p‖ := fun p ↦ by
    simpa [Real.norm_eq_abs] using hbound p
  let Λ : C(Set.Icc a b, ℝ) →L[ℝ] ℝ := L.extendOfNorm (polyToContinuousMapIcc a b)
  refine ⟨Λ, ⟨fun p ↦ L.extendOfNorm_eq hdense ⟨C, hnorm⟩ p,
    L.opNorm_extendOfNorm_le hdense hC hnorm⟩, fun Λ' ⟨hΛ', _⟩ ↦ ?_⟩
  exact (L.extendOfNorm_unique hdense C hnorm Λ' (LinearMap.ext hΛ')).symm

/-- Every linear functional $L : \mathbb{R}[X] \to \mathbb{R}$ that is nonnegative on polynomials
nonnegative on $[a, b]$ is bounded in sup-norm on $[a, b]$ by $L(1)$ and extends uniquely to a
positive continuous linear functional $\Lambda \in C([a, b], \mathbb{R})^*$. -/
theorem existsUnique_continuousLinearMap_Icc_of_nonneg (a b : ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ p : ℝ[X], (∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) → 0 ≤ L p) :
    ∃! Λ : C(Set.Icc a b, ℝ) →L[ℝ] ℝ,
      (∀ p : ℝ[X], Λ (polyToContinuousMapIcc a b p) = L p) ∧
        ∀ f : C(Set.Icc a b, ℝ), 0 ≤ f → 0 ≤ Λ f := by
  have hL1 : 0 ≤ L 1 := hL 1 fun _ _ ↦ by simp
  have hbound : ∀ p : ℝ[X], |L p| ≤ L 1 * ‖polyToContinuousMapIcc a b p‖ := fun p ↦ by
    let M : ℝ := ‖polyToContinuousMapIcc a b p‖
    have hupper : 0 ≤ L (C M - p) := hL (C M - p) fun x hx ↦ by
      simp only [eval_sub, eval_C, sub_nonneg]
      have hle : |p.eval x| ≤ M := by
        simpa [Real.norm_eq_abs, polyToContinuousMapIcc_apply] using
          (polyToContinuousMapIcc a b p).norm_coe_le_norm ⟨x, hx⟩
      exact (abs_le.mp hle).2
    have hlower : 0 ≤ L (C M + p) := hL (C M + p) fun x hx ↦ by
      simp only [eval_add, eval_C]
      have hle : |p.eval x| ≤ M := by
        simpa [Real.norm_eq_abs, polyToContinuousMapIcc_apply] using
          (polyToContinuousMapIcc a b p).norm_coe_le_norm ⟨x, hx⟩
      linarith [(abs_le.mp hle).1]
    have hCM : L (C M) = M * L 1 := by
      rw [show (C M : ℝ[X]) = M • (1 : ℝ[X]) by simp [smul_eq_C_mul], map_smul, smul_eq_mul]
    rw [map_sub, hCM] at hupper
    rw [map_add, hCM] at hlower
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨Λ, ⟨hΛ_eq, _⟩, _⟩ :=
    existsUnique_continuousLinearMap_Icc_of_bound a b L hL1 hbound
  have hΛ_pos : ∀ f : C(Set.Icc a b, ℝ), 0 ≤ f → 0 ≤ Λ f := fun f hf ↦ by
    by_contra hlt
    push Not at hlt
    have hε : 0 < (-Λ f) / (‖Λ‖ + L 1 + 1) :=
      div_pos (neg_pos.mpr hlt) (by linarith [norm_nonneg Λ])
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap a b f ((-Λ f) / (‖Λ‖ + L 1 + 1)) hε
    let ε : ℝ := (-Λ f) / (‖Λ‖ + L 1 + 1)
    have hp_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ (p + C ε).eval x := fun x hx ↦ by
      have hdist : |p.eval x - f ⟨x, hx⟩| ≤ ‖p.toContinuousMapOn (Set.Icc a b) - f‖ := by
        simpa [Real.norm_eq_abs] using (p.toContinuousMapOn (Set.Icc a b) - f).norm_coe_le_norm
          ⟨x, hx⟩
      have hfx : 0 ≤ f ⟨x, hx⟩ := hf ⟨x, hx⟩
      simp only [eval_add, eval_C]
      linarith [(abs_le.mp (hdist.trans hp.le)).1]
    have hLp : 0 ≤ L (p + C ε) := hL (p + C ε) hp_nonneg
    have hLC : L (C ε) = ε * L 1 := by
      rw [show (C ε : ℝ[X]) = ε • (1 : ℝ[X]) by simp [smul_eq_C_mul], map_smul, smul_eq_mul]
    rw [map_add, hLC, ← hΛ_eq p] at hLp
    have hdiff : |Λ (polyToContinuousMapIcc a b p) - Λ f| ≤ ‖Λ‖ * ε := by
      rw [← map_sub]
      calc |Λ (polyToContinuousMapIcc a b p - f)|
        _ ≤ ‖Λ‖ * ‖polyToContinuousMapIcc a b p - f‖ := by
            simpa [Real.norm_eq_abs] using Λ.le_opNorm (polyToContinuousMapIcc a b p - f)
        _ ≤ ‖Λ‖ * ε := mul_le_mul_of_nonneg_left hp.le (norm_nonneg Λ)
    have hsum : (‖Λ‖ + L 1) * ε < -Λ f := by
      have hden : 0 < ‖Λ‖ + L 1 + 1 := by linarith [norm_nonneg Λ]
      have hmul : (‖Λ‖ + L 1) * ε = ((‖Λ‖ + L 1) / (‖Λ‖ + L 1 + 1)) * (-Λ f) := by
        dsimp only [ε]; ring
      rw [hmul]
      have hlt1 : (‖Λ‖ + L 1) / (‖Λ‖ + L 1 + 1) < 1 := (div_lt_one hden).mpr (by linarith)
      nlinarith
    linarith [(abs_le.mp hdiff).2]
  refine ⟨Λ, ⟨hΛ_eq, hΛ_pos⟩, fun Λ' ⟨hΛ'_eq, _⟩ ↦ ?_⟩
  have hdense := denseRange_polyToContinuousMapIcc a b
  have hnorm : ∀ p : ℝ[X], ‖L p‖ ≤ L 1 * ‖polyToContinuousMapIcc a b p‖ := fun p ↦ by
    simpa [Real.norm_eq_abs] using hbound p
  have h1 : L.extendOfNorm (polyToContinuousMapIcc a b) = Λ :=
    L.extendOfNorm_unique hdense (L 1) hnorm Λ (LinearMap.ext hΛ_eq)
  have h2 : L.extendOfNorm (polyToContinuousMapIcc a b) = Λ' :=
    L.extendOfNorm_unique hdense (L 1) hnorm Λ' (LinearMap.ext hΛ'_eq)
  exact h2.symm.trans h1

/-- **Marcel Riesz positive extension for truncated interval moments**: under
`IsTruncIntervalMomentPSD a b d μ` ($a < b$), there exists a linear functional
$L : \mathbb{R}[X] \to \mathbb{R}$ agreeing with `momentLinearMap μ` on all polynomials of degree
at most $2d$ and nonnegative on every polynomial nonnegative on $[a, b]$. -/
theorem exists_positive_extension_polynomial_Icc {a b : ℝ} (hab : a < b) {d : ℕ} {μ : ℕ → ℝ}
    (hpsd : IsTruncIntervalMomentPSD a b d μ) :
    ∃ L : ℝ[X] →ₗ[ℝ] ℝ,
      (∀ p : ℝ[X], p.natDegree ≤ 2 * d → L p = momentLinearMap μ p) ∧
        ∀ p : ℝ[X], (∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) → 0 ≤ L p := by
  let posCone : PointedCone ℝ ℝ[X] :=
    { carrier := {p : ℝ[X] | ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun hp hq x hx ↦ by rw [eval_add]; exact add_nonneg (hp x hx) (hq x hx)
      smul_mem' := fun c _ hp x hx ↦ by
        simp only [eval_smul]; exact mul_nonneg c.val_nonneg (hp x hx) }
  let F : Submodule ℝ ℝ[X] := Polynomial.degreeLE ℝ (2 * d)
  let f_pmap : ℝ[X] →ₗ.[ℝ] ℝ := ⟨F, (momentLinearMap μ).domRestrict F⟩
  have hf_nonneg : ∀ p : f_pmap.domain, (p : ℝ[X]) ∈ posCone → 0 ≤ f_pmap p := by
    intro p hp
    have hdeg : (p : ℝ[X]).natDegree ≤ 2 * d :=
      natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp p.property)
    exact momentLinearMap_nonneg_of_eval_nonneg_Icc hab hpsd hdeg hp
  have hf_dense : ∀ p : ℝ[X], ∃ q : f_pmap.domain, (q : ℝ[X]) + p ∈ posCone := fun p ↦ by
    let M : ℝ := ‖polyToContinuousMapIcc a b p‖
    have hCM_mem : C M ∈ F :=
      Polynomial.mem_degreeLE.mpr (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _)))
    refine ⟨⟨C M, hCM_mem⟩, fun x hx ↦ ?_⟩
    have hle : |p.eval x| ≤ M := by
      simpa [Real.norm_eq_abs, polyToContinuousMapIcc_apply] using
        (polyToContinuousMapIcc a b p).norm_coe_le_norm ⟨x, hx⟩
    simp only [eval_add, eval_C]
    linarith [(abs_le.mp hle).1]
  obtain ⟨L, hL_eq, hL_pos⟩ := riesz_extension posCone f_pmap hf_nonneg hf_dense
  refine ⟨L, fun p hdeg ↦ ?_, fun p hp ↦ hL_pos p hp⟩
  have hp_mem : p ∈ F :=
    Polynomial.mem_degreeLE.mpr (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hdeg))
  exact hL_eq ⟨p, hp_mem⟩

end ContinuousExtensionIcc

section TruncatedIntervalMomentTheorem

/-- **Truncated compact-interval moment extension theorem (sufficiency)**: for $a < b$,
$d \in \mathbb{N}$, and $\mu : \mathbb{N} \to \mathbb{R}$ satisfying
`IsTruncIntervalMomentPSD a b d μ`, there exists a finite regular Borel measure $m$ on
$\mathbb{R}$ supported on $[a, b]$ with $m(\mathbb{R}) = \mathrm{ofReal}(\mu_0)$ such that
$\int_{\mathbb{R}} x^k\,dm(x) = \int_{[a, b]} x^k\,dm(x) = \mu_k$ for all $k \le 2d$. -/
theorem exists_measure_Icc_of_isTruncIntervalMomentPSD {a b : ℝ} (hab : a < b) {d : ℕ}
    {μ : ℕ → ℝ} (hpsd : IsTruncIntervalMomentPSD a b d μ) :
    ∃ m : Measure ℝ, IsFiniteMeasure m ∧ m.Regular ∧ m (Set.Icc a b)ᶜ = 0 ∧
      m Set.univ = ENNReal.ofReal (μ 0) ∧
      (∀ k ≤ 2 * d, ∫ x : ℝ, x ^ k ∂m = μ k) ∧
      (∀ k ≤ 2 * d, ∫ x in Set.Icc a b, x ^ k ∂m = μ k) := by
  obtain ⟨L, hL_eq, hL_pos⟩ := exists_positive_extension_polynomial_Icc hab hpsd
  obtain ⟨Λ, ⟨hΛ_eq, hΛ_pos⟩, _⟩ := existsUnique_continuousLinearMap_Icc_of_nonneg a b L hL_pos
  obtain ⟨ν, _, hν_int⟩ :=
    LinearMap.exists_regular_integral_eq Λ.toLinearMap hΛ_pos
  have hν_fin : IsFiniteMeasure ν := inferInstance
  let m : Measure ℝ := ν.map Subtype.val
  have hm_fin : IsFiniteMeasure m := Measure.isFiniteMeasure_map ν Subtype.val
  have hm_reg : m.Regular := inferInstance
  have hm_compl : m (Set.Icc a b)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtypeVal measurableSet_Icc.compl]
    have hempty : (Subtype.val ⁻¹' (Set.Icc a b)ᶜ : Set (Set.Icc a b)) = ∅ := by
      ext x; exact ⟨fun hx ↦ hx x.property, False.elim⟩
    rw [hempty, measure_empty]
  have hm_mom : ∀ k ≤ 2 * d, ∫ x : ℝ, x ^ k ∂m = μ k := fun k hk ↦ by
    have hint : ∫ x : ℝ, x ^ k ∂m = ∫ x : Set.Icc a b, (x : ℝ) ^ k ∂ν :=
      integral_map measurable_subtypeVal.aemeasurable
        (continuous_id.pow k).aestronglyMeasurable
    rw [hint]
    have hpow : (fun x : Set.Icc a b ↦ (x : ℝ) ^ k) =
        fun x : Set.Icc a b ↦ polyToContinuousMapIcc a b (X ^ k) x := by
      ext x; simp
    rw [hpow, hν_int (polyToContinuousMapIcc a b (X ^ k)),
      ContinuousLinearMap.coe_coe, hΛ_eq (X ^ k),
      hL_eq (X ^ k) (by simpa using hk), momentLinearMap_X_pow]
  have hm_set : ∀ k ≤ 2 * d, ∫ x in Set.Icc a b, x ^ k ∂m = μ k := fun k hk ↦ by
    have hrestrict : m.restrict (Set.Icc a b) = m :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hm_compl)
    rw [hrestrict]
    exact hm_mom k hk
  have hm_univ : m Set.univ = ENNReal.ofReal (μ 0) := by
    have h0 := hm_mom 0 (Nat.zero_le _)
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one, measureReal_def] at h0
    rw [← h0, ENNReal.ofReal_toReal (measure_ne_top m Set.univ)]
  exact ⟨m, hm_fin, hm_reg, hm_compl, hm_univ, hm_mom, hm_set⟩

/-- If $m$ is a finite Borel measure supported on $[a, b]$, $g \in \mathbb{R}[X]$ is nonnegative on
$[a, b]$, and $m$ matches $\mu_k$ for all $k \le 2d + \deg g$, then `truncMomentMatrix d μ g` is
positive semidefinite. -/
theorem posSemidef_truncMomentMatrix_of_measure_Icc {a b : ℝ} {d : ℕ} {μ : ℕ → ℝ} {g : ℝ[X]}
    {m : Measure ℝ} [IsFiniteMeasure m] (hsupp : m (Set.Icc a b)ᶜ = 0)
    (hg : ∀ x ∈ Set.Icc a b, 0 ≤ g.eval x)
    (hmom : ∀ k ≤ 2 * d + g.natDegree, ∫ x : ℝ, x ^ k ∂m = μ k) :
    (truncMomentMatrix d μ g).PosSemidef := by
  rw [posSemidef_truncMomentMatrix_iff]
  intro q hq
  let p : ℝ[X] := g * q ^ 2
  have hp_deg : p.natDegree ≤ 2 * d + g.natDegree := by
    have h1 := natDegree_mul_le (p := g) (q := q ^ 2)
    have h2 := natDegree_pow_le (p := q) (n := 2)
    change (g * q ^ 2).natDegree ≤ 2 * d + g.natDegree
    omega
  have hp_int : ∀ k ≤ 2 * d + g.natDegree, Integrable (fun x : ℝ ↦ x ^ k) m := fun k _ ↦ by
    have hrestrict : m.restrict (Set.Icc a b) = m :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hsupp)
    rw [← hrestrict]
    exact (continuous_id.pow k).continuousOn.integrableOn_compact isCompact_Icc
  have hL_eq : momentLinearMap μ p = ∫ x : ℝ, p.eval x ∂m := by
    have hp_sum : p = ∑ k ∈ Finset.range (2 * d + g.natDegree + 1), C (p.coeff k) * X ^ k :=
      p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp_deg)
    have heval_sum : ∀ x : ℝ, p.eval x =
        ∑ k ∈ Finset.range (2 * d + g.natDegree + 1), p.coeff k * x ^ k := fun x ↦ by
      conv_lhs => rw [hp_sum]
      change evalRingHom x _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    conv_lhs => rw [hp_sum]
    rw [map_sum]
    simp_rw [heval_sum]
    rw [integral_finsetSum _ fun k hk ↦
      (hp_int k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul (p.coeff k)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ 2 * d + g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← smul_eq_C_mul, map_smul, momentLinearMap_X_pow, smul_eq_mul, integral_const_mul,
      hmom k hk_le]
  rw [hL_eq]
  refine integral_nonneg_of_ae ?_
  filter_upwards [mem_ae_iff.mpr hsupp] with x hx
  simp only [p, eval_mul, eval_pow]
  exact mul_nonneg (hg x hx) (sq_nonneg _)

/-- Every finite Borel measure supported on $[a, b]$ matching $\mu_k$ for $k \le 2d$ induces a
sequence satisfying `IsTruncIntervalMomentPSD a b d μ`. -/
theorem isTruncIntervalMomentPSD_of_measure_Icc {a b : ℝ} {d : ℕ} {μ : ℕ → ℝ}
    {m : Measure ℝ} [IsFiniteMeasure m] (hsupp : m (Set.Icc a b)ᶜ = 0)
    (hmom : ∀ k ≤ 2 * d, ∫ x : ℝ, x ^ k ∂m = μ k) :
    IsTruncIntervalMomentPSD a b d μ := by
  refine ⟨posSemidef_truncMomentMatrix_of_measure_Icc hsupp (fun _ _ ↦ by simp)
    (fun k hk ↦ hmom k (by simpa using hk)), fun hd ↦ ?_⟩
  have hg_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ ((X - C a) * (C b - X)).eval x := fun x hx ↦ by
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    exact mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have hg_deg : ((X - C a) * (C b - X)).natDegree ≤ 2 := by
    have h1 := natDegree_mul_le (p := X - C a) (q := C b - X)
    have h2 : (X - C a).natDegree ≤ 1 := by rw [natDegree_X_sub_C]
    have h3 : (C b - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    omega
  exact posSemidef_truncMomentMatrix_of_measure_Icc hsupp hg_nonneg
    fun k hk ↦ hmom k (by omega)

/-- **Truncated compact-interval moment characterization**: for $a < b$ and $d \in \mathbb{N}$, a
real sequence $\mu : \mathbb{N} \to \mathbb{R}$ satisfies `IsTruncIntervalMomentPSD a b d μ` if and
only if there exists a finite regular Borel measure $m$ supported on $[a, b]$ matching the moments
$\int_{\mathbb{R}} x^k\,dm(x) = \mu_k$ for all $k \le 2d$. -/
theorem exists_measure_Icc_trunc_moments_iff {a b : ℝ} (hab : a < b) (d : ℕ) (μ : ℕ → ℝ) :
    IsTruncIntervalMomentPSD a b d μ ↔
      ∃ m : Measure ℝ, IsFiniteMeasure m ∧ m.Regular ∧ m (Set.Icc a b)ᶜ = 0 ∧
        ∀ k ≤ 2 * d, ∫ x : ℝ, x ^ k ∂m = μ k := by
  refine ⟨fun hpsd ↦ ?_, fun ⟨m, hfin, _, hsupp, hmom⟩ ↦
    isTruncIntervalMomentPSD_of_measure_Icc hsupp hmom⟩
  obtain ⟨m, hfin, hreg, hsupp, _, hmom, _⟩ :=
    exists_measure_Icc_of_isTruncIntervalMomentPSD hab hpsd
  exact ⟨m, hfin, hreg, hsupp, hmom⟩

/-- **Truncated $[-1, 1]$ moment extension theorem**: if $M_d(\mu; 1) \succeq 0$ and (for
$1 \le d$) $M_{d-1}(\mu; 1 - X^2) \succeq 0$, then there exists a finite regular Borel measure $m$
supported on $[-1, 1]$ with $m(\mathbb{R}) = \mathrm{ofReal}(\mu_0)$ matching all moments
$\mu_k$ for $k \le 2d$. -/
theorem exists_measure_Icc_negOne_one_of_truncMomentMatrix_posSemidef (d : ℕ) (μ : ℕ → ℝ)
    (h0 : (truncMomentMatrix d μ 1).PosSemidef)
    (h1 : 1 ≤ d → (truncMomentMatrix (d - 1) μ (1 - X ^ 2)).PosSemidef) :
    ∃ m : Measure ℝ, IsFiniteMeasure m ∧ m.Regular ∧ m (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      m Set.univ = ENNReal.ofReal (μ 0) ∧
      (∀ k ≤ 2 * d, ∫ x : ℝ, x ^ k ∂m = μ k) ∧
      (∀ k ≤ 2 * d, ∫ x in Set.Icc (-1 : ℝ) 1, x ^ k ∂m = μ k) :=
  exists_measure_Icc_of_isTruncIntervalMomentPSD (by norm_num : (-1 : ℝ) < 1)
    ((isTruncIntervalMomentPSD_negOne_one_iff d μ).mpr ⟨h0, h1⟩)

end TruncatedIntervalMomentTheorem

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

section ProductMeasureExtension

/-- **Truncated compact-interval probability measure extension**: if $a < b$, $\mu_0 = 1$, and
`IsTruncIntervalMomentPSD a b d μ`, then there exists a regular Borel probability measure $m$
supported on $[a, b]$ matching $\mu_k$ for all $k \le 2d$. -/
theorem exists_isProbabilityMeasure_Icc_of_isTruncIntervalMomentPSD {a b : ℝ} (hab : a < b)
    (d : ℕ) (μ : ℕ → ℝ) (h0 : μ 0 = 1) (hpsd : IsTruncIntervalMomentPSD a b d μ) :
    ∃ m : Measure ℝ, IsProbabilityMeasure m ∧ m.Regular ∧ m (Set.Icc a b)ᶜ = 0 ∧
      (∀ k ≤ 2 * d, ∫ x : ℝ, x ^ k ∂m = μ k) ∧
      (∀ k ≤ 2 * d, ∫ x in Set.Icc a b, x ^ k ∂m = μ k) := by
  obtain ⟨m, _, hreg, hsupp, huniv, hmom, hset⟩ :=
    exists_measure_Icc_of_isTruncIntervalMomentPSD hab hpsd
  have hprob : IsProbabilityMeasure m := ⟨by simpa [h0] using huniv⟩
  exact ⟨m, hprob, hreg, hsupp, hmom, hset⟩

/-- **Truncated $[-1, 1]$ probability measure extension**: if $\mu_0 = 1$, $M_d(\mu; 1) \succeq 0$,
and (for $1 \le d$) $M_{d-1}(\mu; 1 - X^2) \succeq 0$, then there exists a regular Borel
probability measure $m$ supported on $[-1, 1]$ matching $\mu_k$ for all $k \le 2d$. -/
theorem exists_isProbabilityMeasure_Icc_negOne_one_of_truncMomentMatrix_posSemidef
    (d : ℕ) (μ : ℕ → ℝ) (h0 : μ 0 = 1)
    (hM0 : (truncMomentMatrix d μ 1).PosSemidef)
    (hM1 : 1 ≤ d → (truncMomentMatrix (d - 1) μ (1 - X ^ 2)).PosSemidef) :
    ∃ m : Measure ℝ, IsProbabilityMeasure m ∧ m.Regular ∧ m (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      (∀ k ≤ 2 * d, ∫ x : ℝ, x ^ k ∂m = μ k) ∧
      (∀ k ≤ 2 * d, ∫ x in Set.Icc (-1 : ℝ) 1, x ^ k ∂m = μ k) :=
  exists_isProbabilityMeasure_Icc_of_isTruncIntervalMomentPSD (by norm_num : (-1 : ℝ) < 1) d μ h0
    ((isTruncIntervalMomentPSD_negOne_one_iff d μ).mpr ⟨hM0, hM1⟩)

/-- **$D$-dimensional product-measure extension on compact boxes**: given coordinate intervals
$[a_i, b_i]$ ($a_i < b_i$) and truncated moment sequences $\mu_i$ with $\mu_i(0) = 1$ satisfying
`IsTruncIntervalMomentPSD (a i) (b i) d (μ i)`, there exist regular Borel probability measures
$m_i$ supported on $[a_i, b_i]$ whose product measure `Measure.pi m` is a regular probability
measure supported on $\prod_{i} [a_i, b_i]$ matching every multi-index moment
$\prod_{i} \mu_i(n_i)$ with $n_i \le 2d$. -/
theorem exists_pi_measure_box_of_isTruncIntervalMomentPSD (D d : ℕ) (a b : Fin D → ℝ)
    (hab : ∀ i, a i < b i) (μ : Fin D → ℕ → ℝ) (h0 : ∀ i, μ i 0 = 1)
    (hpsd : ∀ i, IsTruncIntervalMomentPSD (a i) (b i) d (μ i)) :
    ∃ m : Fin D → Measure ℝ,
      (∀ i, IsProbabilityMeasure (m i)) ∧
      (∀ i, (m i).Regular) ∧
      (∀ i, m i (Set.Icc (a i) (b i))ᶜ = 0) ∧
      IsProbabilityMeasure (Measure.pi m) ∧
      (Measure.pi m).Regular ∧
      Measure.pi m (Set.univ.pi fun i ↦ Set.Icc (a i) (b i))ᶜ = 0 ∧
      (∀ n : Fin D → ℕ, (∀ i, n i ≤ 2 * d) →
        ∫ x : Fin D → ℝ, ∏ i, x i ^ n i ∂(Measure.pi m) = ∏ i, μ i (n i)) ∧
      (∀ n : Fin D → ℕ, (∀ i, n i ≤ 2 * d) →
        ∫ x in Set.univ.pi fun i ↦ Set.Icc (a i) (b i),
          ∏ i, x i ^ n i ∂(Measure.pi m) = ∏ i, μ i (n i)) := by
  have hex : ∀ i : Fin D, ∃ mi : Measure ℝ,
      IsProbabilityMeasure mi ∧ mi.Regular ∧ mi (Set.Icc (a i) (b i))ᶜ = 0 ∧
        ∀ k ≤ 2 * d, ∫ x : ℝ, x ^ k ∂mi = μ i k := fun i ↦ by
    obtain ⟨mi, hprob, hreg, hsupp, hmom, _⟩ :=
      exists_isProbabilityMeasure_Icc_of_isTruncIntervalMomentPSD (hab i) d (μ i) (h0 i) (hpsd i)
    exact ⟨mi, hprob, hreg, hsupp, hmom⟩
  choose m hm_prob hm_reg hm_supp hm_mom using hex
  have hpi_prob : IsProbabilityMeasure (Measure.pi m) := inferInstance
  have hpi_reg : (Measure.pi m).Regular := inferInstance
  let box : Set (Fin D → ℝ) := Set.univ.pi fun i ↦ Set.Icc (a i) (b i)
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hpi_box : Measure.pi m box = 1 := by
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    exact (prob_compl_eq_zero_iff (μ := m i) measurableSet_Icc).mp (hm_supp i)
  have hpi_compl : Measure.pi m boxᶜ = 0 :=
    (prob_compl_eq_zero_iff (μ := Measure.pi m) hbox_meas).mpr hpi_box
  have hpi_mom : ∀ n : Fin D → ℕ, (∀ i, n i ≤ 2 * d) →
      ∫ x : Fin D → ℝ, ∏ i, x i ^ n i ∂(Measure.pi m) = ∏ i, μ i (n i) := fun n hn ↦ by
    have hprod := integral_fintype_prod_eq_prod (μ := m) (fun (i : Fin D) (t : ℝ) ↦ t ^ n i)
    rw [hprod]
    exact Finset.prod_congr rfl fun i _ ↦ hm_mom i (n i) (hn i)
  have hpi_set : ∀ n : Fin D → ℕ, (∀ i, n i ≤ 2 * d) →
      ∫ x in box, ∏ i, x i ^ n i ∂(Measure.pi m) = ∏ i, μ i (n i) := fun n hn ↦ by
    have hrestrict : (Measure.pi m).restrict box = Measure.pi m :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hpi_compl)
    rw [hrestrict]
    exact hpi_mom n hn
  exact ⟨m, hm_prob, hm_reg, hm_supp, hpi_prob, hpi_reg, hpi_compl, hpi_mom, hpi_set⟩

/-- **$D$-dimensional product-measure extension on $[-1, 1]^D$**: given truncated moment sequences
$\mu_i$ ($i \in \mathrm{Fin}\,D$) with $\mu_i(0) = 1$, $M_d(\mu_i; 1) \succeq 0$, and (for
$1 \le d$) $M_{d-1}(\mu_i; 1 - X^2) \succeq 0$, there exist regular Borel probability measures
$m_i$ supported on $[-1, 1]$ whose product measure `Measure.pi m` is a regular probability measure
supported on $[-1, 1]^D$ matching all product moments $\prod_{i} \mu_i(n_i)$ for $n_i \le 2d$. -/
theorem exists_pi_measure_Icc_negOne_one_of_truncMomentMatrix_posSemidef (D d : ℕ)
    (μ : Fin D → ℕ → ℝ) (h0 : ∀ i, μ i 0 = 1)
    (hM0 : ∀ i, (truncMomentMatrix d (μ i) 1).PosSemidef)
    (hM1 : ∀ i, 1 ≤ d → (truncMomentMatrix (d - 1) (μ i) (1 - X ^ 2)).PosSemidef) :
    ∃ m : Fin D → Measure ℝ,
      (∀ i, IsProbabilityMeasure (m i)) ∧
      (∀ i, (m i).Regular) ∧
      (∀ i, m i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) ∧
      IsProbabilityMeasure (Measure.pi m) ∧
      (Measure.pi m).Regular ∧
      Measure.pi m (Set.univ.pi fun _ : Fin D ↦ Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      (∀ n : Fin D → ℕ, (∀ i, n i ≤ 2 * d) →
        ∫ x : Fin D → ℝ, ∏ i, x i ^ n i ∂(Measure.pi m) = ∏ i, μ i (n i)) ∧
      (∀ n : Fin D → ℕ, (∀ i, n i ≤ 2 * d) →
        ∫ x in Set.univ.pi fun _ : Fin D ↦ Set.Icc (-1 : ℝ) 1,
          ∏ i, x i ^ n i ∂(Measure.pi m) = ∏ i, μ i (n i)) :=
  exists_pi_measure_box_of_isTruncIntervalMomentPSD D d (fun _ ↦ -1) (fun _ ↦ 1)
    (fun _ ↦ by norm_num) μ h0 fun i ↦
      (isTruncIntervalMomentPSD_negOne_one_iff d (μ i)).mpr ⟨hM0 i, hM1 i⟩

end ProductMeasureExtension

end ProbabilityTheory

namespace MeasureTheory

section SharpnessAndWitnesses

/-- Positive witness: for every $x \in [a, b]$ and $d \in \mathbb{N}$, the geometric Dirac moment
sequence $k \mapsto x^k$ satisfies `IsTruncIntervalMomentPSD a b d`. -/
theorem isTruncIntervalMomentPSD_pow {a b x : ℝ} (hx : x ∈ Set.Icc a b) (d : ℕ) :
    IsTruncIntervalMomentPSD a b d (fun k ↦ x ^ k) := by
  refine isTruncIntervalMomentPSD_of_measure_Icc (m := Measure.dirac x) ?_ fun k _ ↦ ?_
  · rw [Measure.dirac_apply' x measurableSet_Icc.compl]
    simp [hx]
  · exact integral_dirac' (fun t : ℝ ↦ t ^ k) x (continuous_id.pow k).stronglyMeasurable

/-- Concrete real sequence $(1, 0, 2, 0, 0, \dots)$ whose degree-$1$ Hankel matrix is positive
definite while its order-$0$ localizing matrix for $1 - X^2$ is negative. -/
@[expose] def oneZeroTwoSeq : ℕ → ℝ | 0 => 1 | 1 => 0 | 2 => 2 | _ + 3 => 0

/-- Definitional unfolding of `oneZeroTwoSeq`. -/
lemma oneZeroTwoSeq_def (n : ℕ) :
    oneZeroTwoSeq n = match n with | 0 => 1 | 1 => 0 | 2 => 2 | _ + 3 => 0 :=
  rfl

/-- The zeroth term of `oneZeroTwoSeq` equals $1$. -/
@[simp, grind =] theorem oneZeroTwoSeq_zero : oneZeroTwoSeq 0 = 1 := rfl

/-- The first term of `oneZeroTwoSeq` equals $0$. -/
@[simp, grind =] theorem oneZeroTwoSeq_one : oneZeroTwoSeq 1 = 0 := rfl

/-- The second term of `oneZeroTwoSeq` equals $2$. -/
@[simp, grind =] theorem oneZeroTwoSeq_two : oneZeroTwoSeq 2 = 2 := rfl

/-- Every term of `oneZeroTwoSeq` at index $n + 3$ vanishes. -/
@[simp, grind =] theorem oneZeroTwoSeq_add_three (n : ℕ) : oneZeroTwoSeq (n + 3) = 0 := rfl

/-- The unweighted order-$1$ moment matrix $M_1(\mu; 1) = \mathrm{diag}(1, 2)$ of `oneZeroTwoSeq`
is positive semidefinite. -/
theorem posSemidef_truncMomentMatrix_one_oneZeroTwoSeq :
    (truncMomentMatrix 1 oneZeroTwoSeq 1).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_truncMomentMatrix 1 oneZeroTwoSeq 1, fun c ↦ ?_⟩
  change 0 ≤ dotProduct (star c) ((truncMomentMatrix 1 oneZeroTwoSeq 1).mulVec c)
  simp only [dotProduct, Matrix.mulVec, truncMomentMatrix_one_eq_hankelMatrix, hankelMatrix_apply,
    star_trivial]
  rw [Fin.sum_univ_two (f := fun i : Fin 2 ↦ c i * ∑ j : Fin 2, oneZeroTwoSeq (↑i + ↑j) * c j)]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero, zero_add, Nat.reduceAdd,
    oneZeroTwoSeq_zero, oneZeroTwoSeq_one, oneZeroTwoSeq_two]
  nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]

/-- The localizing matrix $M_0(\mu; 1 - X^2) = (-1)$ of `oneZeroTwoSeq` is not positive
semidefinite. -/
theorem not_posSemidef_truncMomentMatrix_one_sub_X_sq_oneZeroTwoSeq :
    ¬ (truncMomentMatrix 0 oneZeroTwoSeq (1 - X ^ 2)).PosSemidef := by
  intro h
  have h0 := h.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
  simp only [dotProduct, Matrix.mulVec, truncMomentMatrix_one_sub_X_sq_apply, star_trivial,
    one_mul, mul_one] at h0
  change 0 ≤ ∑ i : Fin 1, ∑ j : Fin 1,
    (oneZeroTwoSeq (↑i + ↑j) - oneZeroTwoSeq (↑i + ↑j + 2)) at h0
  simp only [Fin.sum_univ_one, Fin.val_zero, add_zero, zero_add, oneZeroTwoSeq_zero,
    oneZeroTwoSeq_two] at h0
  norm_num at h0

/-- Sharpness witness (necessity of the localizing matrix): `oneZeroTwoSeq` satisfies
$M_1(\mu; 1) \succeq 0$ yet fails `IsTruncIntervalMomentPSD (-1) 1 1`. -/
theorem not_isTruncIntervalMomentPSD_oneZeroTwoSeq :
    ¬ IsTruncIntervalMomentPSD (-1) 1 1 oneZeroTwoSeq := fun h ↦
  not_posSemidef_truncMomentMatrix_one_sub_X_sq_oneZeroTwoSeq
    (((isTruncIntervalMomentPSD_negOne_one_iff 1 oneZeroTwoSeq).mp h).2 le_rfl)

/-- Degree-$0$ non-artifact witness: `oneZeroTwoSeq` satisfies `IsTruncIntervalMomentPSD (-1) 1 0`,
confirming that the $d = 0$ predicate constrains only $\mu_0 \ge 0$ without invoking $d - 1$. -/
theorem isTruncIntervalMomentPSD_zero_oneZeroTwoSeq :
    IsTruncIntervalMomentPSD (-1) 1 0 oneZeroTwoSeq := by
  rw [isTruncIntervalMomentPSD_negOne_one_iff]
  refine ⟨posSemidef_truncMomentMatrix_of_le (Nat.zero_le 1)
    posSemidef_truncMomentMatrix_one_oneZeroTwoSeq, fun h ↦ absurd h (by omega)⟩

/-- The localizing matrix $M_0(\mu; 1 - X^2) = (0)$ of `oneTwoOneSeq` is positive semidefinite. -/
theorem posSemidef_truncMomentMatrix_one_sub_X_sq_oneTwoOneSeq :
    (truncMomentMatrix 0 oneTwoOneSeq (1 - X ^ 2)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_truncMomentMatrix 0 oneTwoOneSeq (1 - X ^ 2), fun c ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, truncMomentMatrix_one_sub_X_sq_apply, star_trivial]
  change 0 ≤ ∑ i : Fin 1, c i * ∑ j : Fin 1,
    (oneTwoOneSeq (↑i + ↑j) - oneTwoOneSeq (↑i + ↑j + 2)) * c j
  simp only [Fin.sum_univ_one, Fin.val_zero, add_zero, zero_add, oneTwoOneSeq_zero,
    oneTwoOneSeq_two, sub_self, zero_mul, mul_zero, le_refl]

/-- The unweighted order-$1$ moment matrix $M_1(\mu; 1)$ of `oneTwoOneSeq` is not positive
semidefinite. -/
theorem not_posSemidef_truncMomentMatrix_one_oneTwoOneSeq :
    ¬ (truncMomentMatrix 1 oneTwoOneSeq 1).PosSemidef := by
  intro h
  have h0 := h.dotProduct_mulVec_nonneg ![1, -1]
  simp only [dotProduct, Matrix.mulVec, truncMomentMatrix_one_eq_hankelMatrix, hankelMatrix_apply,
    star_trivial] at h0
  change 0 ≤ ∑ i : Fin 2, ![1, -1] i * ∑ j : Fin 2, oneTwoOneSeq (↑i + ↑j) * ![1, -1] j at h0
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero, zero_add, Nat.reduceAdd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, oneTwoOneSeq_zero,
    oneTwoOneSeq_one, oneTwoOneSeq_two] at h0
  norm_num at h0

/-- Sharpness witness (necessity of the unweighted Hankel matrix): `oneTwoOneSeq` satisfies
$M_0(\mu; 1 - X^2) \succeq 0$ yet fails `IsTruncIntervalMomentPSD (-1) 1 1`. -/
theorem not_isTruncIntervalMomentPSD_oneTwoOneSeq :
    ¬ IsTruncIntervalMomentPSD (-1) 1 1 oneTwoOneSeq := fun h ↦
  not_posSemidef_truncMomentMatrix_one_oneTwoOneSeq h.1

end SharpnessAndWitnesses

end MeasureTheory
