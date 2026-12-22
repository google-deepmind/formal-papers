module

public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.StieltjesMoment
public import Mathlib.Probability.Moments.IntegrableExpMul

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.LogNormal.MomentIndeterminacy
import TauCeti.Probability.Moments.Determinacy

/-!
# Positive Semidefinite Hankel Moment Matrices and Hamburger's Moment Theorem

This module develops the classical Hamburger moment problem on $\mathbb{R}$, characterizing real
sequences represented by finite Borel measures and Borel probability measures via positive
semidefinite Hankel quadratic forms, univariate sum-of-squares positivity, Marcel Riesz's positive
linear extension theorem, and exponential-growth moment determinacy versus Heyde's log-normal
moment indeterminacy:

1. **Hankel matrices and Hamburger moment sequences**: finite Hankel matrices $H_N(s)$,
   `Matrix.PosSemidef` equivalence, cone closure, and Borel representations on $\mathbb{R}$.
2. **Univariate sum-of-squares positivity**: polynomials $P \ge 0$ on $\mathbb{R}$ satisfy
   $P = A^2 + B^2$, linking `IsHankelPosSemidef` to `momentLinearMap` positivity and
   $s_{j+k}^2 \le s_{2j} s_{2k}$.
3. **Hamburger's moment theorem**: Marcel Riesz extension to `polyGrowthContReal` and
   `RealRMK.rieszMeasure` yield representing finite Borel (and $s_0 = 1$ probability) measures.
4. **Determinacy vs. log-normal indeterminacy**: sub-factorial growth $s_{2m} \le C R^{2m} (2m)!$
   yields $e^{a|x|} \in L^1$ ($a < R^{-1}$) and uniqueness, separated by Heyde's log-normal laws.

## Main declarations

- `MeasureTheory.hankelMatrix`, `MeasureTheory.IsHankelPosSemidef`,
  `MeasureTheory.isHankelPosSemidef_iff_posSemidef_hankelMatrix`,
  `MeasureTheory.RepresentsHamburgerMoment`, `MeasureTheory.IsHamburgerMomentSeq`.
- `Polynomial.exists_sq_add_sq_of_eval_nonneg`, `Polynomial.exists_sq_add_sq_iff_eval_nonneg`,
  `MeasureTheory.isHankelPosSemidef_iff_momentLinearMap_sq_nonneg`,
  `MeasureTheory.isHankelPosSemidef_iff_momentLinearMap_nonneg_of_eval_nonneg`,
  `MeasureTheory.IsHankelPosSemidef.even_nonneg`, `MeasureTheory.IsHankelPosSemidef.sq_add_le_mul`,
  `MeasureTheory.IsHankelPosSemidef.sq_one_le_zero_mul_two`,
  `MeasureTheory.not_isHankelPosSemidef_one_two_one`.
- `MeasureTheory.polyGrowthContReal`, `MeasureTheory.polyEvalReal`,
  `MeasureTheory.RepresentsHamburgerMoment.isHankelPosSemidef`,
  `MeasureTheory.exists_representsHamburgerMoment_of_isHankelPosSemidef`,
  `MeasureTheory.isHamburgerMomentSeq_iff_isHankelPosSemidef`,
  `ProbabilityTheory.exists_isProbabilityMeasure_representsHamburgerMoment_iff`.
- `MeasureTheory.integrable_exp_mul_abs_of_even_moment_le`,
  `MeasureTheory.zero_mem_interior_integrableExpSet_of_even_moment_le`,
  `MeasureTheory.eq_of_representsHamburgerMoment_of_even_moment_le`,
  `ProbabilityTheory.exists_ne_probabilityMeasure_representsHamburgerMoment_exp_sq_div_two`.
-/

@[expose] public section

section UnivariateRealSOS

namespace Polynomial

/-- If a real polynomial $P \in \mathbb{R}[X]$ is a sum of two squares $A^2 + B^2$, then
$P(x) \ge 0$ for every $x \in \mathbb{R}$. -/
theorem eval_nonneg_of_exists_sq_add_sq {P : ℝ[X]} (hP : ∃ A B : ℝ[X], P = A ^ 2 + B ^ 2)
    (x : ℝ) : 0 ≤ P.eval x := by
  rcases hP with ⟨A, B, rfl⟩
  rw [eval_add, eval_pow, eval_pow]
  exact add_nonneg (sq_nonneg (A.eval x)) (sq_nonneg (B.eval x))

private lemma exists_sq_add_sq_mul {P Q : ℝ[X]}
    (hP : ∃ A B : ℝ[X], P = A ^ 2 + B ^ 2) (hQ : ∃ A B : ℝ[X], Q = A ^ 2 + B ^ 2) :
    ∃ A B : ℝ[X], P * Q = A ^ 2 + B ^ 2 := by
  rcases hP with ⟨A₁, B₁, rfl⟩; rcases hQ with ⟨A₂, B₂, rfl⟩
  exact ⟨A₁ * A₂ - B₁ * B₂, A₁ * B₂ + B₁ * A₂, by ring⟩

private lemma exists_sq_factor_of_eval_nonneg_of_root {P : ℝ[X]} (hP0 : P ≠ 0)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P.eval x) {r : ℝ} (hr_root : P.IsRoot r) :
    ∃ Q₂ : ℝ[X], P = (X - C r) ^ 2 * Q₂ ∧ Q₂.natDegree + 2 = P.natDegree ∧
      ∀ x : ℝ, 0 ≤ Q₂.eval x := by
  obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr hr_root
  have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hP0 (by simp [hQ₁, h0])
  have hdeg_Q₁ : Q₁.natDegree + 1 = P.natDegree := by
    rw [hQ₁, natDegree_mul (X_sub_C_ne_zero r) hQ₁_ne, natDegree_X_sub_C, add_comm]
  have hQ₁_root : Q₁.IsRoot r := by
    rw [IsRoot.def]; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨δ, hδ_pos, hball⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt Q₁.continuous continuous_const) r hlt
      have hu_mem : r + δ / 2 ∈ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      have hPu := hP_nonneg (r + δ / 2)
      rw [hQ₁, eval_mul, eval_sub, eval_X, eval_C] at hPu
      linarith [mul_neg_of_pos_of_neg (by linarith : 0 < r + δ / 2 - r) (hball hu_mem)]
    · obtain ⟨δ, hδ_pos, hball⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt continuous_const Q₁.continuous) r hgt
      have hu_mem : r - δ / 2 ∈ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, show r - δ / 2 - r = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      have hPu := hP_nonneg (r - δ / 2)
      rw [hQ₁, eval_mul, eval_sub, eval_X, eval_C] at hPu
      linarith [mul_neg_of_neg_of_pos (by linarith : r - δ / 2 - r < 0) (hball hu_mem)]
  obtain ⟨Q₂, hQ₂⟩ := dvd_iff_isRoot.mpr hQ₁_root
  have hQ₂_ne : Q₂ ≠ 0 := fun h0 ↦ hQ₁_ne (by simp [hQ₂, h0])
  have hdeg_Q₂ : Q₂.natDegree + 1 = Q₁.natDegree := by
    rw [hQ₂, natDegree_mul (X_sub_C_ne_zero r) hQ₂_ne, natDegree_X_sub_C, add_comm]
  have hP_fac : P = (X - C r) ^ 2 * Q₂ := by rw [hQ₁, hQ₂]; ring
  have hQ₂_ne_r : ∀ x : ℝ, x ≠ r → 0 ≤ Q₂.eval x := fun x hne ↦ by
    have hprod := hP_nonneg x
    rw [hP_fac, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hprod
    exact nonneg_of_mul_nonneg_right hprod (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  refine ⟨Q₂, hP_fac, by omega, fun x ↦ ?_⟩
  rcases eq_or_ne x r with rfl | hxr
  · have ht0 : Filter.Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (x + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at ht0
    exact ge_of_tendsto (Q₂.continuous.continuousAt.tendsto.comp ht0)
      (Filter.Eventually.of_forall fun n ↦
        hQ₂_ne_r _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
  · exact hQ₂_ne_r x hxr

private lemma exists_quad_factor_of_eval_nonneg_of_complex_root {P : ℝ[X]} (hP0 : P ≠ 0)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P.eval x) {z : ℂ} (hz : aeval z P = 0) (hzim : z.im ≠ 0) :
    ∃ Q : ℝ[X], P = ((X - C z.re) ^ 2 + C z.im ^ 2) * Q ∧ Q.natDegree + 2 = P.natDegree ∧
      ∀ x : ℝ, 0 ≤ Q.eval x := by
  let q : ℝ[X] := (X - C z.re) ^ 2 + C (z.im ^ 2)
  have hq_monic : q.Monic := ((monic_X_sub_C z.re).pow 2).add_of_left
    (degree_C_le.trans_lt (by rw [degree_pow, degree_X_sub_C]; decide))
  have hq_deg : q.natDegree = 2 := by
    dsimp only [q]; rw [natDegree_add_C, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hq_ne_one : q ≠ 1 := fun h1 ↦ by simpa [hq_deg] using congrArg natDegree h1
  have hdiv_eq := modByMonic_add_div P q
  have hrem_deg : (P %ₘ q).natDegree < 2 := hq_deg ▸ natDegree_modByMonic_lt P hq_monic hq_ne_one
  let R_rem : ℝ[X] := P %ₘ q
  have hR_eq : R_rem = C (R_rem.coeff 0) + C (R_rem.coeff 1) * X := by
    ext m; rcases m with _ | _ | m
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (show R_rem.natDegree < m + 2 by dsimp only [R_rem]; omega)]
      simp [coeff_C_of_ne_zero (Nat.succ_ne_zero _)]
  have hqz : aeval z q = 0 := by
    dsimp only [q]
    simp only [map_add, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    have hsub : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [show z.re • (1 : ℂ) = (z.re : ℂ) by simp, hsub]; ring_nf; simp [Complex.I_sq]
  have hRz : (R_rem.coeff 0 : ℂ) + (R_rem.coeff 1 : ℂ) * z = 0 := by
    have h := congrArg (aeval z) hdiv_eq
    rw [map_add, map_mul, hqz, zero_mul, add_zero, hz] at h
    change aeval z R_rem = 0 at h
    rw [hR_eq, map_add, map_mul, aeval_C, aeval_C, aeval_X] at h
    simpa [Algebra.algebraMap_eq_smul_one] using h
  have hr₁_zero : R_rem.coeff 1 = 0 := by
    have him := congrArg Complex.im hRz
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, Complex.zero_im] at him
    exact (mul_eq_zero.mp him).resolve_right hzim
  have hr₀_zero : R_rem.coeff 0 = 0 := Complex.ofReal_eq_zero.mp <| by
    rw [hr₁_zero, Complex.ofReal_zero, zero_mul, add_zero] at hRz; exact hRz
  have hP_fac : P = q * (P /ₘ q) := by
    have hR0 : P %ₘ q = 0 := by
      dsimp only [R_rem] at hR_eq hr₀_zero hr₁_zero
      rw [hR_eq, hr₀_zero, hr₁_zero, map_zero, zero_mul, add_zero]
    rwa [hR0, zero_add, eq_comm] at hdiv_eq
  let Q : ℝ[X] := P /ₘ q
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hP0 (by rw [hP_fac]; exact mul_eq_zero_of_right q h0)
  have hdeg_Q : Q.natDegree + 2 = P.natDegree := by
    have hP_Q : P = q * Q := hP_fac
    rw [hP_Q, natDegree_mul hq_monic.ne_zero hQ_ne, hq_deg, add_comm]
  have hq_form : q = (X - C z.re) ^ 2 + C z.im ^ 2 := by dsimp only [q]; rw [C.map_pow]
  refine ⟨Q, hq_form ▸ hP_fac, hdeg_Q, fun x ↦ ?_⟩
  have hprod := hP_nonneg x
  rw [hP_fac, eval_mul] at hprod
  refine nonneg_of_mul_nonneg_right hprod ?_
  dsimp only [q]; rw [eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_C]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hzim)

/-- Every univariate real polynomial $P \in \mathbb{R}[X]$ satisfying $P(x) \ge 0$ for all
$x \in \mathbb{R}$ decomposes as a sum of two squares $A^2 + B^2$ in $\mathbb{R}[X]$. -/
theorem exists_sq_add_sq_of_eval_nonneg {P : ℝ[X]} (hP : ∀ x : ℝ, 0 ≤ P.eval x) :
    ∃ A B : ℝ[X], P = A ^ 2 + B ^ 2 := by
  suffices hdeg : ∀ (d : ℕ) (P : ℝ[X]), P.natDegree ≤ d →
      (∀ x : ℝ, 0 ≤ P.eval x) → ∃ A B : ℝ[X], P = A ^ 2 + B ^ 2 from
    hdeg P.natDegree P le_rfl hP
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P hd hP_nonneg
    by_cases hP0 : P = 0
    · exact ⟨0, 0, by simp [hP0]⟩
    rcases Nat.eq_zero_or_pos P.natDegree with hdeg0 | hdeg_pos
    · let c : ℝ := P.coeff 0
      have hc_eq : P = C c := eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : 0 ≤ c := by have h0 := hP_nonneg 0; rwa [hc_eq, eval_C] at h0
      exact ⟨C (Real.sqrt c), 0, by rw [hc_eq, ← C.map_pow, Real.sq_sqrt hc0]; ring⟩
    · let P_c : ℂ[X] := P.map (algebraMap ℝ ℂ)
      have hPc_deg : 0 < P_c.degree := by
        rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective, degree_eq_natDegree hP0]
        exact_mod_cast hdeg_pos
      obtain ⟨z, hz⟩ := Complex.exists_root hPc_deg
      by_cases hzim : z.im = 0
      · let r : ℝ := z.re
        have hz_eq : z = (r : ℂ) := Complex.ext rfl hzim
        have hr_root : P.IsRoot r := by
          have hc : P_c.eval ((algebraMap ℝ ℂ) r) = 0 := by simpa [hz_eq] using hz
          rw [eval_map, eval₂_hom] at hc
          exact (algebraMap ℝ ℂ).injective (by simpa using hc)
        obtain ⟨Q₂, hP_fac, hdeg_Q₂, hQ₂_nonneg⟩ :=
          exists_sq_factor_of_eval_nonneg_of_root hP0 hP_nonneg hr_root
        rw [hP_fac]
        exact exists_sq_add_sq_mul ⟨X - C r, 0, by ring⟩
          (ih Q₂.natDegree (by omega) Q₂ le_rfl hQ₂_nonneg)
      · have hPz : aeval z P = 0 := by rwa [aeval_def, ← eval_map]
        obtain ⟨Q, hP_fac, hdeg_Q, hQ_nonneg⟩ :=
          exists_quad_factor_of_eval_nonneg_of_complex_root hP0 hP_nonneg hPz hzim
        rw [hP_fac]
        exact exists_sq_add_sq_mul ⟨X - C z.re, C z.im, rfl⟩
          (ih Q.natDegree (by omega) Q le_rfl hQ_nonneg)

/-- **Sum-of-squares characterization of nonnegative univariate real polynomials**: a polynomial
$P \in \mathbb{R}[X]$ satisfies $P(x) \ge 0$ for every $x \in \mathbb{R}$ if and only if
$P = A^2 + B^2$ for some $A, B \in \mathbb{R}[X]$. -/
theorem exists_sq_add_sq_iff_eval_nonneg {P : ℝ[X]} :
    (∃ A B : ℝ[X], P = A ^ 2 + B ^ 2) ↔ ∀ x : ℝ, 0 ≤ P.eval x :=
  ⟨eval_nonneg_of_exists_sq_add_sq, exists_sq_add_sq_of_eval_nonneg⟩

end Polynomial

end UnivariateRealSOS

section HankelAndHamburger

namespace MeasureTheory

open Polynomial Set Filter
open scoped CompactlySupported ENNReal

/-- The order-$N$ Hankel matrix $H_N(s) = (s_{j+k})_{0 \le j, k < N} \in \mathrm{M}_N(\mathbb{R})$
of a real sequence $s : \mathbb{N} \to \mathbb{R}$. -/
def hankelMatrix (s : ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ s ((j : ℕ) + (k : ℕ))

/-- Definitional unfolding of `hankelMatrix s N`. -/
lemma hankelMatrix_def (s : ℕ → ℝ) (N : ℕ) :
    hankelMatrix s N = Matrix.of fun (j k : Fin N) ↦ s ((j : ℕ) + (k : ℕ)) := rfl

/-- The $(j, k)$-entry of the order-$N$ Hankel matrix $H_N(s)$ equals $s_{j+k}$. -/
@[simp, grind =]
theorem hankelMatrix_apply (s : ℕ → ℝ) {N : ℕ} (j k : Fin N) :
    hankelMatrix s N j k = s ((j : ℕ) + (k : ℕ)) := rfl

/-- Every Hankel matrix $H_N(s)$ is symmetric. -/
theorem isSymm_hankelMatrix (s : ℕ → ℝ) (N : ℕ) : (hankelMatrix s N).IsSymm := by
  ext j k; simp [Matrix.transpose_apply, add_comm]

/-- Every real Hankel matrix $H_N(s)$ is Hermitian. -/
theorem isHermitian_hankelMatrix (s : ℕ → ℝ) (N : ℕ) : (hankelMatrix s N).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using isSymm_hankelMatrix s N

/-- A real sequence $s : \mathbb{N} \to \mathbb{R}$ is *Hankel positive semidefinite* if every
finite Hankel quadratic form $\sum_{j=0}^{N-1} \sum_{k=0}^{N-1} s_{j+k} c_j c_k$ is nonnegative. -/
def IsHankelPosSemidef (s : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (c : Fin N → ℝ), 0 ≤ ∑ j : Fin N, ∑ k : Fin N, s ((j : ℕ) + (k : ℕ)) * c j * c k

/-- Definitional unfolding of `IsHankelPosSemidef`. -/
lemma isHankelPosSemidef_def (s : ℕ → ℝ) : IsHankelPosSemidef s =
    ∀ (N : ℕ) (c : Fin N → ℝ), 0 ≤ ∑ j : Fin N, ∑ k : Fin N, s ((j : ℕ) + (k : ℕ)) * c j * c k :=
  rfl

/-- Characterization of `IsHankelPosSemidef s` by nonnegativity of all finite Hankel quadratic
forms. -/
@[simp, grind =]
theorem isHankelPosSemidef_iff {s : ℕ → ℝ} :
    IsHankelPosSemidef s ↔
      ∀ (N : ℕ) (c : Fin N → ℝ), 0 ≤ ∑ j : Fin N, ∑ k : Fin N, s ((j : ℕ) + (k : ℕ)) * c j * c k :=
  Iff.rfl

/-- `IsHankelPosSemidef s` is equivalent to positive semidefiniteness (`Matrix.PosSemidef`) of all
finite Hankel matrices $H_N(s)$. -/
theorem isHankelPosSemidef_iff_posSemidef_hankelMatrix {s : ℕ → ℝ} :
    IsHankelPosSemidef s ↔ ∀ N : ℕ, (hankelMatrix s N).PosSemidef := by
  refine ⟨fun hs N ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_hankelMatrix s N,
    fun c ↦ ?_⟩, fun h N c ↦ ?_⟩
  · simpa only [dotProduct, Matrix.mulVec, hankelMatrix_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using hs N c
  · have hquad := (h N).dotProduct_mulVec_nonneg c
    have heq : dotProduct (star c) ((hankelMatrix s N).mulVec c) =
        ∑ j : Fin N, ∑ k : Fin N, s ((j : ℕ) + (k : ℕ)) * c j * c k := by
      simp only [dotProduct, Matrix.mulVec, hankelMatrix_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rwa [heq] at hquad

/-- The zero sequence is Hankel positive semidefinite. -/
theorem IsHankelPosSemidef.zero : IsHankelPosSemidef 0 := fun _ _ ↦ by simp

/-- Pointwise sums of Hankel positive semidefinite sequences are Hankel positive semidefinite. -/
theorem IsHankelPosSemidef.add {s t : ℕ → ℝ} (hs : IsHankelPosSemidef s)
    (ht : IsHankelPosSemidef t) : IsHankelPosSemidef (s + t) := fun N c ↦ by
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact add_nonneg (hs N c) (ht N c)

/-- Nonnegative scalar multiples of Hankel positive semidefinite sequences are Hankel positive
semidefinite. -/
theorem IsHankelPosSemidef.smul {s : ℕ → ℝ} (hs : IsHankelPosSemidef s) {a : ℝ} (ha : 0 ≤ a) :
    IsHankelPosSemidef (a • s) := fun N c ↦ by
  have heq : (∑ j : Fin N, ∑ k : Fin N, (a • s) ((j : ℕ) + (k : ℕ)) * c j * c k) =
      a * ∑ j : Fin N, ∑ k : Fin N, s ((j : ℕ) + (k : ℕ)) * c j * c k := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  exact heq ▸ mul_nonneg ha (hs N c)

/-- Every geometric sequence $n \mapsto r^n$ ($r \in \mathbb{R}$) is Hankel positive semidefinite,
with quadratic form $(\sum_{j=0}^{N-1} r^j c_j)^2 \ge 0$. -/
theorem isHankelPosSemidef_pow (r : ℝ) : IsHankelPosSemidef (fun n ↦ r ^ n) := fun N c ↦ by
  have hsq : (∑ j : Fin N, ∑ k : Fin N, r ^ ((j : ℕ) + (k : ℕ)) * c j * c k) =
      (∑ j : Fin N, r ^ (j : ℕ) * c j) ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
  exact hsq ▸ sq_nonneg _

/-- A Borel measure $\mu$ on $\mathbb{R}$ *represents* a sequence $s : \mathbb{N} \to \mathbb{R}$
in the Hamburger moment problem if $\mu$ is finite and $x \mapsto x^n$ is $\mu$-integrable with
$\int_{\mathbb{R}} x^n\,d\mu(x) = s_n$ for every $n \in \mathbb{N}$. -/
def RepresentsHamburgerMoment (μ : Measure ℝ) (s : ℕ → ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ ∧ ∫ x : ℝ, x ^ n ∂μ = s n

/-- Definitional unfolding of `RepresentsHamburgerMoment`. -/
lemma representsHamburgerMoment_def (μ : Measure ℝ) (s : ℕ → ℝ) : RepresentsHamburgerMoment μ s =
    (IsFiniteMeasure μ ∧ ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ ∧ ∫ x : ℝ, x ^ n ∂μ = s n) :=
  rfl

/-- Characterization of `RepresentsHamburgerMoment μ s` by finiteness of $\mu$ and integrability
and moment equality $\int_{\mathbb{R}} x^n\,d\mu(x) = s_n$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem representsHamburgerMoment_iff {μ : Measure ℝ} {s : ℕ → ℝ} :
    RepresentsHamburgerMoment μ s ↔
      IsFiniteMeasure μ ∧ ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ ∧ ∫ x : ℝ, x ^ n ∂μ = s n :=
  Iff.rfl

/-- A measure representing a Hamburger moment sequence is a finite measure. -/
theorem RepresentsHamburgerMoment.isFiniteMeasure {μ : Measure ℝ} {s : ℕ → ℝ}
    (h : RepresentsHamburgerMoment μ s) : IsFiniteMeasure μ := h.1

/-- Every monomial $x \mapsto x^n$ is integrable under a representing Hamburger measure. -/
theorem RepresentsHamburgerMoment.integrable_pow {μ : Measure ℝ} {s : ℕ → ℝ}
    (h : RepresentsHamburgerMoment μ s) (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) μ := (h.2 n).1

/-- The $n$-th moment of a representing Hamburger measure equals $s_n$. -/
theorem RepresentsHamburgerMoment.integral_pow_eq {μ : Measure ℝ} {s : ℕ → ℝ}
    (h : RepresentsHamburgerMoment μ s) (n : ℕ) : ∫ x : ℝ, x ^ n ∂μ = s n := (h.2 n).2

/-- The zero measure represents the zero moment sequence on $\mathbb{R}$. -/
theorem RepresentsHamburgerMoment.zero : RepresentsHamburgerMoment (0 : Measure ℝ) 0 :=
  ⟨inferInstance, fun _ ↦ ⟨integrable_zero_measure, by simp⟩⟩

/-- Sums of representing Hamburger measures represent the sum of their moment sequences. -/
theorem RepresentsHamburgerMoment.add {μ ν : Measure ℝ} {s t : ℕ → ℝ}
    (hμ : RepresentsHamburgerMoment μ s) (hν : RepresentsHamburgerMoment ν t) :
    RepresentsHamburgerMoment (μ + ν) (s + t) := by
  have := hμ.isFiniteMeasure; have := hν.isFiniteMeasure
  refine ⟨inferInstance, fun n ↦ ⟨(hμ.integrable_pow n).add_measure (hν.integrable_pow n), ?_⟩⟩
  rw [integral_add_measure (hμ.integrable_pow n) (hν.integrable_pow n),
    hμ.integral_pow_eq n, hν.integral_pow_eq n, Pi.add_apply]

/-- The Dirac measure $\delta_a$ at $a \in \mathbb{R}$ represents the geometric moment sequence
$n \mapsto a^n$. -/
theorem RepresentsHamburgerMoment.dirac (a : ℝ) :
    RepresentsHamburgerMoment (Measure.dirac a) (fun n ↦ a ^ n) :=
  ⟨inferInstance, fun n ↦
    ⟨integrable_dirac (by simp), integral_dirac' (fun x : ℝ ↦ x ^ n) a
      (continuous_id.pow n).stronglyMeasurable⟩⟩

/-- A sequence $s : \mathbb{N} \to \mathbb{R}$ is a *Hamburger moment sequence* if it is
represented on $\mathbb{R}$ by some finite Borel measure $\mu$. -/
def IsHamburgerMomentSeq (s : ℕ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, RepresentsHamburgerMoment μ s

/-- Definitional unfolding of `IsHamburgerMomentSeq`. -/
lemma isHamburgerMomentSeq_def (s : ℕ → ℝ) :
    IsHamburgerMomentSeq s = ∃ μ : Measure ℝ, RepresentsHamburgerMoment μ s := rfl

/-- Characterization of `IsHamburgerMomentSeq s` as existence of a representing finite Borel
measure on $\mathbb{R}$. -/
@[simp, grind =]
theorem isHamburgerMomentSeq_iff {s : ℕ → ℝ} :
    IsHamburgerMomentSeq s ↔ ∃ μ : Measure ℝ, RepresentsHamburgerMoment μ s := Iff.rfl

private lemma momentLinearMap_sq_sum (s : ℕ → ℝ) {N : ℕ} (c : Fin N → ℝ) :
    momentLinearMap s ((∑ j : Fin N, C (c j) * X ^ (j : ℕ)) ^ 2) =
      ∑ j : Fin N, ∑ k : Fin N, s ((j : ℕ) + (k : ℕ)) * c j * c k := by
  have hsq : (∑ j : Fin N, C (c j) * X ^ (j : ℕ)) ^ 2 =
      ∑ j : Fin N, ∑ k : Fin N, C (c j * c k) * X ^ ((j : ℕ) + (k : ℕ)) := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [C.map_mul, pow_add]; ring
  rw [hsq, map_sum]; simp_rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [← smul_eq_C_mul, map_smul, momentLinearMap_X_pow, smul_eq_mul]; ring

/-- A sequence $s$ is Hankel positive semidefinite if and only if $L_s(P^2) \ge 0$ for every
polynomial $P \in \mathbb{R}[X]$, where $L_s$ is `momentLinearMap s`. -/
theorem isHankelPosSemidef_iff_momentLinearMap_sq_nonneg {s : ℕ → ℝ} :
    IsHankelPosSemidef s ↔ ∀ P : ℝ[X], 0 ≤ momentLinearMap s (P ^ 2) := by
  refine ⟨fun hs P ↦ ?_, fun hsq N c ↦ momentLinearMap_sq_sum s c ▸ hsq _⟩
  have hP_eq : P = ∑ j : Fin (P.natDegree + 1), C (P.coeff j) * X ^ (j : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ C (P.coeff m) * X ^ m) (P.natDegree + 1)]
    exact P.as_sum_range_C_mul_X_pow
  rw [hP_eq, momentLinearMap_sq_sum]
  exact hs (P.natDegree + 1) fun j ↦ P.coeff j

/-- A sequence $s$ is Hankel positive semidefinite if and only if $L_s(P) \ge 0$ for every
polynomial $P \in \mathbb{R}[X]$ satisfying $P(x) \ge 0$ for all $x \in \mathbb{R}$. -/
theorem isHankelPosSemidef_iff_momentLinearMap_nonneg_of_eval_nonneg {s : ℕ → ℝ} :
    IsHankelPosSemidef s ↔ ∀ P : ℝ[X], (∀ x : ℝ, 0 ≤ P.eval x) → 0 ≤ momentLinearMap s P := by
  rw [isHankelPosSemidef_iff_momentLinearMap_sq_nonneg]
  refine ⟨fun hsq P hP ↦ ?_, fun hpos P ↦ hpos (P ^ 2) fun x ↦ by rw [eval_pow]; exact sq_nonneg _⟩
  obtain ⟨A, B, rfl⟩ := exists_sq_add_sq_of_eval_nonneg hP
  rw [map_add]; exact add_nonneg (hsq A) (hsq B)

/-- Every Hankel positive semidefinite sequence satisfies $s_{2m} \ge 0$ for all $m \in \mathbb{N}$.
-/
theorem IsHankelPosSemidef.even_nonneg {s : ℕ → ℝ} (hs : IsHankelPosSemidef s) (m : ℕ) :
    0 ≤ s (2 * m) := by
  have h := isHankelPosSemidef_iff_momentLinearMap_sq_nonneg.mp hs (X ^ m)
  rwa [← pow_mul, mul_comm m 2, momentLinearMap_X_pow] at h

/-- Every Hankel positive semidefinite sequence satisfies the Cauchy–Schwarz Hankel inequality
$s_{j+k}^2 \le s_{2j} s_{2k}$ for all $j, k \in \mathbb{N}$. -/
theorem IsHankelPosSemidef.sq_add_le_mul {s : ℕ → ℝ} (hs : IsHankelPosSemidef s) (j k : ℕ) :
    s (j + k) ^ 2 ≤ s (2 * j) * s (2 * k) := by
  have hquad : ∀ t : ℝ, 0 ≤ s (2 * j) + 2 * s (j + k) * t + s (2 * k) * t ^ 2 := fun t ↦ by
    have hP := isHankelPosSemidef_iff_momentLinearMap_sq_nonneg.mp hs (X ^ j + C t * X ^ k)
    have hexp : (X ^ j + C t * X ^ k : ℝ[X]) ^ 2 =
        X ^ (2 * j) + (2 * t) • X ^ (j + k) + (t ^ 2) • X ^ (2 * k) := by
      have h2t : ((2 * t : ℝ) • X ^ (j + k) : ℝ[X]) = 2 * C t * X ^ (j + k) := by
        rw [smul_eq_C_mul, C.map_mul, map_ofNat]
      have ht2 : ((t ^ 2 : ℝ) • X ^ (2 * k) : ℝ[X]) = C t ^ 2 * X ^ (2 * k) := by
        rw [smul_eq_C_mul, C.map_pow]
      rw [h2t, ht2, two_mul j, two_mul k, pow_add, pow_add, pow_add]; ring
    rw [hexp, map_add, map_add, map_smul, map_smul, momentLinearMap_X_pow, momentLinearMap_X_pow,
      momentLinearMap_X_pow, smul_eq_mul, smul_eq_mul] at hP
    linarith
  rcases eq_or_lt_of_le (hs.even_nonneg k) with h0 | hpos
  · rw [← h0, mul_zero]
    have hsjk : s (j + k) = 0 := by
      by_contra hne
      have hbad := hquad (-(s (2 * j) + 1) / (2 * s (j + k)))
      rw [← h0, zero_mul, add_zero, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)] at hbad
      linarith
    simp [hsjk]
  · have hmul := mul_le_mul_of_nonneg_left (hquad (-s (j + k) / s (2 * k))) hpos.le
    have hcalc : s (2 * k) *
        (s (2 * j) + 2 * s (j + k) * (-s (j + k) / s (2 * k)) +
          s (2 * k) * (-s (j + k) / s (2 * k)) ^ 2) =
        s (2 * j) * s (2 * k) - s (j + k) ^ 2 := by
      have hne : s (2 * k) ≠ 0 := hpos.ne'
      field_simp [hne]; ring
    linarith

/-- In particular, every Hankel positive semidefinite sequence satisfies $s_1^2 \le s_0 s_2$. -/
theorem IsHankelPosSemidef.sq_one_le_zero_mul_two {s : ℕ → ℝ} (hs : IsHankelPosSemidef s) :
    s 1 ^ 2 ≤ s 0 * s 2 := by simpa using hs.sq_add_le_mul 0 1

/-- Concrete real sequence $(1, 2, 1, 0, 0, \dots)$ violating $s_1^2 \le s_0 s_2$. -/
def oneTwoOneSeq : ℕ → ℝ | 0 => 1 | 1 => 2 | 2 => 1 | _ + 3 => 0

/-- Definitional unfolding of `oneTwoOneSeq`. -/
lemma oneTwoOneSeq_def (n : ℕ) :
    oneTwoOneSeq n = match n with | 0 => 1 | 1 => 2 | 2 => 1 | _ + 3 => 0 := rfl

/-- The zeroth term of `oneTwoOneSeq` equals $1$. -/
@[simp, grind =] theorem oneTwoOneSeq_zero : oneTwoOneSeq 0 = 1 := rfl

/-- The first term of `oneTwoOneSeq` equals $2$. -/
@[simp, grind =] theorem oneTwoOneSeq_one : oneTwoOneSeq 1 = 2 := rfl

/-- The second term of `oneTwoOneSeq` equals $1$. -/
@[simp, grind =] theorem oneTwoOneSeq_two : oneTwoOneSeq 2 = 1 := rfl

/-- Every term of `oneTwoOneSeq` at index $n + 3$ vanishes. -/
@[simp, grind =] theorem oneTwoOneSeq_add_three (n : ℕ) : oneTwoOneSeq (n + 3) = 0 := rfl

/-- The sequence $(1, 2, 1, 0, 0, \dots)$ is not Hankel positive semidefinite because
$s_1^2 = 4 > 1 = s_0 s_2$. -/
theorem not_isHankelPosSemidef_one_two_one : ¬ IsHankelPosSemidef oneTwoOneSeq := fun hs ↦ by
  have h := hs.sq_one_le_zero_mul_two; norm_num at h

/-- Non-tautology witness: there exists a real sequence that is not Hankel positive semidefinite. -/
theorem exists_not_isHankelPosSemidef : ∃ s : ℕ → ℝ, ¬ IsHankelPosSemidef s :=
  ⟨oneTwoOneSeq, not_isHankelPosSemidef_one_two_one⟩

/-- Non-vacuity witness: there exists a nonzero Hankel positive semidefinite sequence. -/
theorem exists_nontrivial_isHankelPosSemidef : ∃ s : ℕ → ℝ, s ≠ 0 ∧ IsHankelPosSemidef s :=
  ⟨fun n ↦ (2 : ℝ) ^ n, fun h ↦ by simpa using congrFun h 0, isHankelPosSemidef_pow 2⟩

private lemma abs_pow_le_one_add_even_pow {i d : ℕ} (hi : i ≤ 2 * d) (x : ℝ) :
    |x| ^ i ≤ 1 + x ^ (2 * d) := by
  have hx2d_nonneg : 0 ≤ x ^ (2 * d) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) d
  have hx2d_abs : |x| ^ (2 * d) = x ^ (2 * d) := by rw [← abs_pow, abs_of_nonneg hx2d_nonneg]
  rcases le_or_gt |x| 1 with hx1 | hx1
  · linarith [pow_le_one₀ (n := i) (abs_nonneg x) hx1]
  · linarith [pow_le_pow_right₀ hx1.le hi, hx2d_abs]

/-- Real vector space of continuous functions $f : \mathbb{R} \to \mathbb{R}$ of at most
even-polynomial growth ($|f(x)| \le C (1 + x^{2m})$ for all $x \in \mathbb{R}$). -/
def polyGrowthContReal : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Continuous f ∧ ∃ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ x : ℝ, |f x| ≤ C * (1 + x ^ (2 * m))}
  zero_mem' := ⟨continuous_const, 0, 0, le_rfl, fun _ ↦ by simp⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨hfc, mf, Cf, hCf, hfb⟩; rcases hg with ⟨hgc, mg, Cg, hCg, hgb⟩
    refine ⟨hfc.add hgc, max mf mg, 2 * (Cf + Cg), by positivity, fun x ↦ ?_⟩
    have hpow_le : ∀ m ≤ max mf mg, 1 + x ^ (2 * m) ≤ 2 * (1 + x ^ (2 * max mf mg)) := fun m hm ↦ by
      have h1 : x ^ (2 * m) = |x| ^ (2 * m) := by
        rw [← abs_pow, abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) m)]
      have h2 := abs_pow_le_one_add_even_pow (i := 2 * m) (d := max mf mg) (by omega) x
      have h3 : 0 ≤ x ^ (2 * max mf mg) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) _
      linarith
    have h1 := (hfb x).trans (mul_le_mul_of_nonneg_left (hpow_le mf (le_max_left _ _)) hCf)
    have h2 := (hgb x).trans (mul_le_mul_of_nonneg_left (hpow_le mg (le_max_right _ _)) hCg)
    simp only [Pi.add_apply]; linarith [abs_add_le (f x) (g x)]
  smul_mem' c {f} hf := by
    rcases hf with ⟨hfc, m, Cf, hCf, hfb⟩
    refine ⟨continuous_const.mul hfc, m, |c| * Cf, by positivity, fun x ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hfb x) (abs_nonneg c)

/-- Membership in `polyGrowthContReal` is equivalent to continuity together with an even-polynomial
growth bound $|f(x)| \le C (1 + x^{2m})$. -/
@[simp, grind =]
theorem mem_polyGrowthContReal_iff (f : ℝ → ℝ) :
    f ∈ polyGrowthContReal ↔
      Continuous f ∧ ∃ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ x : ℝ, |f x| ≤ C * (1 + x ^ (2 * m)) := Iff.rfl

/-- Canonical linear embedding of polynomials $P \in \mathbb{R}[X]$ into `polyGrowthContReal` by
evaluation on $\mathbb{R}$. -/
noncomputable def polyEvalReal : ℝ[X] →ₗ[ℝ] polyGrowthContReal where
  toFun P := ⟨fun x ↦ P.eval x, P.continuous, P.natDegree,
    ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ by
      dsimp only; rw [eval_eq_sum_range]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ 2 * P.natDegree := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (abs_pow_le_one_add_even_pow hi_le x) (abs_nonneg _)⟩
  map_add' P Q := by ext x; simp
  map_smul' c P := by rw [RingHom.id_apply]; ext x; simp

/-- The underlying real function of `polyEvalReal P` is polynomial evaluation `fun x ↦ P.eval x`. -/
lemma polyEvalReal_def (P : ℝ[X]) : (polyEvalReal P).val = fun x : ℝ ↦ P.eval x := rfl

/-- Evaluating `polyEvalReal P` at $x \in \mathbb{R}$ gives $P(x)$. -/
@[simp, grind =]
theorem polyEvalReal_apply (P : ℝ[X]) (x : ℝ) : (polyEvalReal P).val x = P.eval x := rfl

/-- Polynomial evaluation `polyEvalReal` is injective because $\mathbb{R}$ is infinite. -/
theorem polyEvalReal_injective : Function.Injective polyEvalReal := by
  intro P Q hPQ; rw [← sub_eq_zero]
  let D : ℝ[X] := P - Q
  have heval : ∀ k : ℕ, D.eval (k : ℝ) = 0 := fun k ↦ by
    have h := congrFun (congrArg Subtype.val hPQ) (k : ℝ)
    simp only [polyEvalReal, LinearMap.coe_mk, AddHom.coe_mk] at h
    simp [D, h]
  let S : Finset ℝ := (Finset.range (D.natDegree + 1)).image (Nat.cast : ℕ → ℝ)
  have hcard : D.natDegree < S.card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]; omega
  exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D S
    (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact heval k) hcard

/-- Positive linear extension of `momentLinearMap s` from $\mathbb{R}[X]$ to `polyGrowthContReal`
via Marcel Riesz's positive cone extension theorem (`riesz_extension`). -/
theorem exists_positive_extension_polyGrowthContReal {s : ℕ → ℝ} (hs : IsHankelPosSemidef s) :
    ∃ Λ_E : polyGrowthContReal →ₗ[ℝ] ℝ,
      (∀ P : ℝ[X], Λ_E (polyEvalReal P) = momentLinearMap s P) ∧
        ∀ {f g : polyGrowthContReal}, (∀ x : ℝ, f.val x ≤ g.val x) → Λ_E f ≤ Λ_E g := by
  let posCone : PointedCone ℝ polyGrowthContReal :=
    { carrier := {f | ∀ x : ℝ, 0 ≤ f.val x}
      zero_mem' := fun _ ↦ le_rfl
      add_mem' := fun hf hg x ↦ add_nonneg (hf x) (hg x)
      smul_mem' := fun c _ hf x ↦ mul_nonneg c.val_nonneg (hf x) }
  let e_poly := LinearEquiv.ofInjective polyEvalReal polyEvalReal_injective
  let f_pmap : polyGrowthContReal →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range polyEvalReal, (momentLinearMap s).comp e_poly.symm.toLinearMap⟩
  have hf_nonneg : ∀ x : f_pmap.domain, (x : polyGrowthContReal) ∈ posCone → 0 ≤ f_pmap x := by
    intro x hx
    have hPx : polyEvalReal (e_poly.symm x) = (x : polyGrowthContReal) :=
      congrArg Subtype.val (e_poly.apply_symm_apply x)
    exact isHankelPosSemidef_iff_momentLinearMap_nonneg_of_eval_nonneg.mp hs (e_poly.symm x)
      fun u ↦ by have h := hx u; rwa [← hPx] at h
  have hf_dense : ∀ y : polyGrowthContReal,
      ∃ x : f_pmap.domain, (x : polyGrowthContReal) + y ∈ posCone := fun y ↦ by
    rcases y.property.2 with ⟨m, Cy, _, hyb⟩
    let Q : ℝ[X] := C Cy * (1 + X ^ (2 * m))
    refine ⟨⟨polyEvalReal Q, LinearMap.mem_range_self polyEvalReal Q⟩, fun u ↦ ?_⟩
    dsimp only [posCone]; simp only [Submodule.coe_add, Pi.add_apply, polyEvalReal_apply]
    rw [show Q.eval u = Cy * (1 + u ^ (2 * m)) by simp [Q]]
    linarith [(abs_le.mp (hyb u)).1]
  obtain ⟨Λ_E, hΛ_eq, hΛ_pos⟩ := riesz_extension posCone f_pmap hf_nonneg hf_dense
  refine ⟨Λ_E, fun P ↦ ?_, fun {f g} hle ↦ ?_⟩
  · let xp : f_pmap.domain := ⟨polyEvalReal P, LinearMap.mem_range_self polyEvalReal P⟩
    have h1_eq : Λ_E xp = f_pmap xp := hΛ_eq xp
    have h2_eq : e_poly.symm xp = P := e_poly.symm_apply_apply P
    dsimp only [xp, f_pmap, LinearPMap.mk_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap] at h1_eq h2_eq
    rwa [h2_eq] at h1_eq
  · rw [← sub_nonneg, ← map_sub]
    exact hΛ_pos (g - f) fun x ↦ sub_nonneg.mpr (hle x)

/-- Every sequence represented on $\mathbb{R}$ by a finite Borel measure is Hankel positive
semidefinite. -/
theorem RepresentsHamburgerMoment.isHankelPosSemidef {μ : Measure ℝ} {s : ℕ → ℝ}
    (hμ : RepresentsHamburgerMoment μ s) : IsHankelPosSemidef s := fun N c ↦ by
  have hrew : (∑ j : Fin N, ∑ k : Fin N, s ((j : ℕ) + (k : ℕ)) * c j * c k) =
      ∫ x : ℝ, (∑ j : Fin N, c j * x ^ (j : ℕ)) ^ 2 ∂μ := by
    have hexp : ∀ x : ℝ, (∑ j : Fin N, c j * x ^ (j : ℕ)) ^ 2 =
        ∑ j : Fin N, ∑ k : Fin N, (c j * c k) * x ^ ((j : ℕ) + (k : ℕ)) := fun x ↦ by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
    simp_rw [hexp]; symm
    rw [integral_finsetSum (Finset.univ : Finset (Fin N)) fun (j : Fin N) _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin N)) fun (k : Fin N) _ ↦
        (hμ.integrable_pow ((j : ℕ) + (k : ℕ))).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum (Finset.univ : Finset (Fin N)) fun (k : Fin N) _ ↦
      (hμ.integrable_pow ((j : ℕ) + (k : ℕ))).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul, hμ.integral_pow_eq ((j : ℕ) + (k : ℕ))]; ring
  exact hrew ▸ integral_nonneg fun _ ↦ sq_nonneg _

private def hamburgerTent (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 ((n : ℝ) + 2 - |x|))

private lemma continuous_hamburgerTent (n : ℕ) : Continuous (hamburgerTent n) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

private lemma hamburgerTent_nonneg (n : ℕ) (x : ℝ) : 0 ≤ hamburgerTent n x := le_max_left _ _

private lemma hamburgerTent_le_one (n : ℕ) (x : ℝ) : hamburgerTent n x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma hamburgerTent_eq_one (n : ℕ) {x : ℝ} (hx : |x| ≤ (n : ℝ) + 1) :
    hamburgerTent n x = 1 := by
  dsimp only [hamburgerTent]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private noncomputable def hamburgerCutoffMonomial (n k : ℕ) : C_c(ℝ, ℝ) :=
  ⟨⟨fun x ↦ hamburgerTent n x * x ^ k, (continuous_hamburgerTent n).mul (continuous_id.pow k)⟩,
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -((n : ℝ) + 2)) (b := (n : ℝ) + 2)) fun x hx ↦ by
        by_contra hx_out; apply hx
        have habs : (n : ℝ) + 2 < |x| := by
          by_contra hle; exact hx_out (abs_le.mp (not_lt.mp hle))
        have ht0 : hamburgerTent n x = 0 := by
          dsimp only [hamburgerTent]; exact max_eq_left (min_le_of_right_le (by linarith))
        simp [ht0]⟩

private lemma hamburgerCutoffMonomial_eq_of_le (n k : ℕ) {x : ℝ} (hx : |x| ≤ (n : ℝ) + 1) :
    hamburgerCutoffMonomial n k x = x ^ k := by
  dsimp only [hamburgerCutoffMonomial, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
  rw [hamburgerTent_eq_one n hx, one_mul]

private lemma abs_pow_sub_hamburgerCutoffMonomial_le (n k : ℕ) (x : ℝ) :
    |x ^ k - hamburgerCutoffMonomial n k x| ≤
      (1 / ((n : ℝ) + 1) ^ (k + 2)) * x ^ (2 * k + 2) := by
  dsimp only [hamburgerCutoffMonomial, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
  have hx_even : 0 ≤ x ^ (2 * k + 2) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]; exact pow_nonneg (sq_nonneg x) (k + 1)
  rcases le_or_gt |x| ((n : ℝ) + 1) with hx | hx
  · rw [hamburgerTent_eq_one n hx, one_mul, sub_self, abs_zero]
    exact mul_nonneg (by positivity) hx_even
  · have hfactor : x ^ k - hamburgerTent n x * x ^ k = (1 - hamburgerTent n x) * x ^ k := by ring
    rw [hfactor, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hamburgerTent_le_one n x)), abs_pow]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : (1 - hamburgerTent n x) * |x| ^ k ≤ |x| ^ k :=
      mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) k)
        (sub_le_self 1 (hamburgerTent_nonneg n x))
    have h3 : |x| ^ k * ((n : ℝ) + 1) ^ (k + 2) ≤ x ^ (2 * k + 2) := by
      calc |x| ^ k * ((n : ℝ) + 1) ^ (k + 2)
        _ ≤ |x| ^ k * |x| ^ (k + 2) := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hn_pos.le hx.le (k + 2)) (pow_nonneg (abs_nonneg x) k)
        _ = |x| ^ (2 * k + 2) := by rw [← pow_add]; ring_nf
        _ = x ^ (2 * k + 2) := by rw [← abs_pow, abs_of_nonneg hx_even]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hn_pos (k + 2))]
    exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hn_pos.le (k + 2))).trans h3

private noncomputable def compactSupportToPolyGrowth : C_c(ℝ, ℝ) →ₗ[ℝ] polyGrowthContReal where
  toFun φ := ⟨fun x : ℝ ↦ φ x, φ.continuous,
    0, ‖φ.toBoundedContinuousFunction‖, norm_nonneg _, fun x ↦ by
      dsimp only; rw [mul_zero, pow_zero]
      have hb : |φ x| ≤ ‖φ.toBoundedContinuousFunction‖ := by
        simpa [Real.norm_eq_abs] using φ.toBoundedContinuousFunction.norm_coe_le_norm x
      linarith [norm_nonneg φ.toBoundedContinuousFunction]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma integrable_even_pow_of_cutoff_bound {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    {s : ℕ → ℝ} (m : ℕ)
    (hcut_int_le : ∀ n : ℕ, ∫ x, hamburgerCutoffMonomial n (2 * m) x ∂μ ≤ s (2 * m)) :
    Integrable (fun x : ℝ ↦ x ^ (2 * m)) μ := by
  have hcut_nonneg : ∀ n x, 0 ≤ hamburgerCutoffMonomial n (2 * m) x := fun n x ↦
    mul_nonneg (hamburgerTent_nonneg n x) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) m)
  have hlint_n : ∀ n : ℕ,
      ∫⁻ x, ENNReal.ofReal (hamburgerCutoffMonomial n (2 * m) x) ∂μ ≤ ENNReal.ofReal (s (2 * m)) :=
    fun n ↦ by
      have hint_n : Integrable (hamburgerCutoffMonomial n (2 * m)) μ :=
        (hamburgerCutoffMonomial n (2 * m)).continuous.integrable_of_hasCompactSupport
          (hamburgerCutoffMonomial n (2 * m)).hasCompactSupport
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ (hcut_nonneg n))]
      exact ENNReal.ofReal_le_ofReal (hcut_int_le n)
  have hliminf : ∀ x : ℝ, ENNReal.ofReal (x ^ (2 * m)) =
      atTop.liminf fun n : ℕ ↦ ENNReal.ofReal (hamburgerCutoffMonomial n (2 * m) x) := fun x ↦ by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.congr' ?_)).liminf_eq.symm
    filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with n hn
    have hx_le : |x| ≤ (n : ℝ) + 1 := by
      linarith [Nat.le_ceil |x|, show (Nat.ceil |x| : ℝ) ≤ n from Nat.cast_le.mpr hn]
    exact (hamburgerCutoffMonomial_eq_of_le n (2 * m) hx_le).symm
  have hlint_le : ∫⁻ x, ENNReal.ofReal (x ^ (2 * m)) ∂μ ≤ ENNReal.ofReal (s (2 * m)) :=
    (lintegral_congr hliminf).trans_le
      ((lintegral_liminf_le fun n ↦
        (hamburgerCutoffMonomial n (2 * m)).continuous.measurable.ennreal_ofReal).trans
          (liminf_le_of_frequently_le' (Frequently.of_forall hlint_n)))
  refine ⟨(continuous_id.pow (2 * m)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm,
    show (fun x : ℝ ↦ ‖x ^ (2 * m)‖ₑ) = fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 * m)) from
      funext fun x ↦ Real.eNorm_eq_ofReal (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) m)]
  exact hlint_le.trans_lt ENNReal.ofReal_lt_top

/-- **Hamburger's moment theorem on $\mathbb{R}$ (existence)**: every Hankel positive semidefinite
sequence $s : \mathbb{N} \to \mathbb{R}$ is represented on $\mathbb{R}$ by a finite Borel measure
$\mu$. -/
theorem exists_representsHamburgerMoment_of_isHankelPosSemidef {s : ℕ → ℝ}
    (hs : IsHankelPosSemidef s) : ∃ μ : Measure ℝ, RepresentsHamburgerMoment μ s := by
  obtain ⟨Λ_E, hΛ_poly, hΛ_mono⟩ := exists_positive_extension_polyGrowthContReal hs
  let Λ_cc : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
    { toFun φ := Λ_E (compactSupportToPolyGrowth φ)
      map_add' φ ψ := by rw [map_add, map_add]
      map_smul' c φ := by
        rw [RingHom.id_apply]; exact (Λ_E.comp compactSupportToPolyGrowth).map_smul c φ
      monotone' _ _ hle := hΛ_mono hle }
  let μ : Measure ℝ := RealRMK.rieszMeasure Λ_cc
  have heven_int : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ (2 * m)) μ := fun m ↦
    integrable_even_pow_of_cutoff_bound m fun n ↦ by
      rw [RealRMK.integral_rieszMeasure Λ_cc (hamburgerCutoffMonomial n (2 * m))]
      refine (hΛ_mono (g := polyEvalReal (X ^ (2 * m))) fun x ↦ ?_).trans_eq
        (by rw [hΛ_poly, momentLinearMap_X_pow])
      simp only [compactSupportToPolyGrowth, hamburgerCutoffMonomial, LinearMap.coe_mk,
        AddHom.coe_mk, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
        polyEvalReal_apply, eval_pow, eval_X]
      exact mul_le_of_le_one_left (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) m)
        (hamburgerTent_le_one n x)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by have h := (heven_int 0).2; rw [hasFiniteIntegral_iff_eNorm] at h; simpa using h⟩
  have hpow_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ := fun k ↦
    ((integrable_const (1 : ℝ)).add (heven_int k)).mono' (continuous_id.pow k).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact abs_pow_le_one_add_even_pow (Nat.le_mul_of_pos_left k two_pos) x)
  refine ⟨μ, hμ_fin, fun k ↦ ⟨hpow_int k, ?_⟩⟩
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ x, hamburgerCutoffMonomial n k x ∂μ) atTop
      (nhds (∫ x : ℝ, x ^ k ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ ‖x ^ k‖)
      (fun n ↦ (hamburgerCutoffMonomial n k).continuous.aestronglyMeasurable) (hpow_int k).norm
      (fun n ↦ ae_of_all _ fun x ↦ by
        dsimp only [hamburgerCutoffMonomial, CompactlySupportedContinuousMap.coe_mk,
          ContinuousMap.coe_mk]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hamburgerTent_nonneg n x)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hamburgerTent_le_one n x))
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with n hn
        have hx_le : |x| ≤ (n : ℝ) + 1 := by
          linarith [Nat.le_ceil |x|, show (Nat.ceil |x| : ℝ) ≤ n from Nat.cast_le.mpr hn]
        exact (hamburgerCutoffMonomial_eq_of_le n k hx_le).symm)
  have herr_bnd : ∀ n : ℕ, |s k - ∫ x, hamburgerCutoffMonomial n k x ∂μ| ≤
      s (2 * k + 2) / ((n : ℝ) + 1) ^ (k + 2) := fun n ↦ by
    rw [RealRMK.integral_rieszMeasure Λ_cc (hamburgerCutoffMonomial n k)]
    let rem : polyGrowthContReal :=
      polyEvalReal (X ^ k) - compactSupportToPolyGrowth (hamburgerCutoffMonomial n k)
    let maj : polyGrowthContReal :=
      ((1 / ((n : ℝ) + 1) ^ (k + 2)) : ℝ) • polyEvalReal (X ^ (2 * k + 2))
    have hrem_apply : ∀ x : ℝ, rem.val x = x ^ k - hamburgerCutoffMonomial n k x := fun x ↦ by
      simp [rem, compactSupportToPolyGrowth]
    have hmaj_apply : ∀ x : ℝ, maj.val x = (1 / ((n : ℝ) + 1) ^ (k + 2)) * x ^ (2 * k + 2) :=
      fun x ↦ by simp [maj]
    have hupper : Λ_E rem ≤ Λ_E maj := hΛ_mono fun x ↦ by
      rw [hrem_apply, hmaj_apply]
      exact (le_abs_self _).trans (abs_pow_sub_hamburgerCutoffMonomial_le n k x)
    have hlower : -Λ_E maj ≤ Λ_E rem := by
      rw [← map_neg]
      refine hΛ_mono fun x ↦ ?_
      simp only [Submodule.coe_neg, Pi.neg_apply, hrem_apply, hmaj_apply]
      exact neg_le_of_abs_le (abs_pow_sub_hamburgerCutoffMonomial_le n k x)
    have hrem_eq : Λ_E rem = s k - Λ_cc (hamburgerCutoffMonomial n k) := by
      change Λ_E (polyEvalReal (X ^ k) -
        compactSupportToPolyGrowth (hamburgerCutoffMonomial n k)) =
          s k - Λ_E (compactSupportToPolyGrowth (hamburgerCutoffMonomial n k))
      rw [map_sub, hΛ_poly, momentLinearMap_X_pow]
    have hmaj_eq : Λ_E maj = s (2 * k + 2) / ((n : ℝ) + 1) ^ (k + 2) := by
      dsimp only [maj]
      rw [map_smul, hΛ_poly, momentLinearMap_X_pow, smul_eq_mul, one_div_mul_eq_div]
    rw [hrem_eq, hmaj_eq] at hupper hlower
    exact abs_le.mpr ⟨hlower, hupper⟩
  have htend_zero : Tendsto (fun n : ℕ ↦ s (2 * k + 2) / ((n : ℝ) + 1) ^ (k + 2)) atTop
      (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (k + 2)) atTop
        (nhds ((0 : ℝ) ^ (k + 2))) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.pow (k + 2)
    rw [zero_pow (by omega : k + 2 ≠ 0)] at h0
    have hrw : (fun n : ℕ ↦ s (2 * k + 2) / ((n : ℝ) + 1) ^ (k + 2)) =
        fun n : ℕ ↦ s (2 * k + 2) * (1 / ((n : ℝ) + 1)) ^ (k + 2) := by
      ext n; rw [one_div_pow, div_eq_mul_inv, one_div]
    rw [hrw, ← mul_zero (s (2 * k + 2))]
    exact tendsto_const_nhds.mul h0
  have htend_sk :
      Tendsto (fun n : ℕ ↦ ∫ x, hamburgerCutoffMonomial n k x ∂μ) atTop (nhds (s k)) := by
    have hsub : Tendsto (fun n : ℕ ↦ s k - ∫ x, hamburgerCutoffMonomial n k x ∂μ) atTop (nhds 0) :=
      squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact herr_bnd n) htend_zero
    simpa using (tendsto_const_nhds (x := s k)).sub hsub
  exact tendsto_nhds_unique htend_int htend_sk

/-- **Hamburger's moment theorem on $\mathbb{R}$**: a sequence $s : \mathbb{N} \to \mathbb{R}$ is a
Hamburger moment sequence if and only if $s$ is Hankel positive semidefinite. -/
theorem isHamburgerMomentSeq_iff_isHankelPosSemidef {s : ℕ → ℝ} :
    IsHamburgerMomentSeq s ↔ IsHankelPosSemidef s :=
  ⟨fun ⟨_, hμ⟩ ↦ hμ.isHankelPosSemidef, exists_representsHamburgerMoment_of_isHankelPosSemidef⟩

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

/-- **Hamburger's moment theorem for probability measures on $\mathbb{R}$**: a real sequence $s$ is
represented on $\mathbb{R}$ by a Borel probability measure if and only if $s$ is Hankel positive
semidefinite and $s_0 = 1$. -/
theorem exists_isProbabilityMeasure_representsHamburgerMoment_iff {s : ℕ → ℝ} :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ RepresentsHamburgerMoment μ s) ↔
      IsHankelPosSemidef s ∧ s 0 = 1 := by
  refine ⟨?_, fun ⟨hs, hs0⟩ ↦ ?_⟩
  · rintro ⟨μ, hprob, hμ⟩
    exact ⟨hμ.isHankelPosSemidef,
      by simpa [integral_const, probReal_univ] using (hμ.integral_pow_eq 0).symm⟩
  · obtain ⟨μ, hμ⟩ := exists_representsHamburgerMoment_of_isHankelPosSemidef hs
    have := hμ.isFiniteMeasure
    exact ⟨μ, isProbabilityMeasure_iff_real.mpr
      (by simpa [hs0, integral_const] using hμ.integral_pow_eq 0), hμ⟩

end ProbabilityTheory

end HankelAndHamburger

section DeterminacyAndLogNormalSeparation

namespace MeasureTheory

open ProbabilityTheory Set Filter
open scoped ENNReal

private lemma exp_mul_abs_le_two_mul_cosh (a x : ℝ) :
    Real.exp (a * |x|) ≤ 2 * Real.cosh (a * x) := by
  rw [Real.cosh_eq]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(a * x))]
  · rw [abs_of_nonpos hx, mul_neg]; linarith [Real.exp_pos (a * x)]

/-- **Sub-factorial even-moment growth implies two-sided exponential integrability**: if $\mu$
represents $s$ on $\mathbb{R}$ and $s_{2m} \le C R^{2m} (2m)!$ ($C \ge 0$, $R > 0$) for all
$m \in \mathbb{N}$, then $x \mapsto e^{a|x|}$ is $\mu$-integrable for every $a \in (0, R^{-1})$. -/
theorem integrable_exp_mul_abs_of_even_moment_le {μ : Measure ℝ} {s : ℕ → ℝ}
    (hμ : RepresentsHamburgerMoment μ s) {C R a : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hs : ∀ m : ℕ, s (2 * m) ≤ C * R ^ (2 * m) * ((2 * m).factorial : ℝ))
    (ha0 : 0 < a) (haR : a < R⁻¹) :
    Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ := by
  have haR_lt : a * R < 1 := (mul_lt_mul_of_pos_right haR hR).trans_eq (inv_mul_cancel₀ hR.ne')
  have hterm_nonneg : ∀ (m : ℕ) (x : ℝ), 0 ≤ (a * x) ^ (2 * m) / ((2 * m).factorial : ℝ) :=
    fun m x ↦ div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m) (Nat.cast_nonneg _)
  have hcosh_tsum : ∀ x : ℝ, ENNReal.ofReal (Real.cosh (a * x)) =
      ∑' m : ℕ, ENNReal.ofReal ((a * x) ^ (2 * m) / ((2 * m).factorial : ℝ)) := fun x ↦ by
    rw [Real.cosh_eq_tsum (a * x)]
    exact ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hterm_nonneg m x)
      (Real.hasSum_cosh (a * x)).summable
  have hlint_term : ∀ m : ℕ,
      ∫⁻ x, ENNReal.ofReal ((a * x) ^ (2 * m) / ((2 * m).factorial : ℝ)) ∂μ ≤
        ENNReal.ofReal (C * ((a * R) ^ 2) ^ m) := fun m ↦ by
    have hrew_fn : (fun x : ℝ ↦ (a * x) ^ (2 * m) / ((2 * m).factorial : ℝ)) =
        fun x : ℝ ↦ (a ^ (2 * m) / ((2 * m).factorial : ℝ)) * x ^ (2 * m) := by
      ext x; rw [mul_pow]; ring
    have hint_m : Integrable (fun x : ℝ ↦ (a * x) ^ (2 * m) / ((2 * m).factorial : ℝ)) μ := by
      rw [hrew_fn]; exact (hμ.integrable_pow (2 * m)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ (hterm_nonneg m))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hrew_fn, integral_const_mul, hμ.integral_pow_eq (2 * m)]
    have hfac_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc (a ^ (2 * m) / ((2 * m).factorial : ℝ)) * s (2 * m)
      _ ≤ (a ^ (2 * m) / ((2 * m).factorial : ℝ)) *
            (C * R ^ (2 * m) * ((2 * m).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hs m) (div_nonneg (pow_nonneg ha0.le _) hfac_pos.le)
      _ = C * ((a * R) ^ 2) ^ m := by rw [← pow_mul, mul_pow]; field_simp [hfac_pos.ne']
  have hsum_geom : Summable (fun m : ℕ ↦ C * ((a * R) ^ 2) ^ m) :=
    (summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [mul_pos ha0 hR])).mul_left C
  have hlint_cosh : ∫⁻ x, ENNReal.ofReal (Real.cosh (a * x)) ∂μ < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal (Real.cosh (a * x)) ∂μ
      _ = ∫⁻ x, ∑' m : ℕ, ENNReal.ofReal ((a * x) ^ (2 * m) / ((2 * m).factorial : ℝ)) ∂μ :=
          lintegral_congr hcosh_tsum
      _ = ∑' m : ℕ, ∫⁻ x, ENNReal.ofReal ((a * x) ^ (2 * m) / ((2 * m).factorial : ℝ)) ∂μ :=
          lintegral_tsum fun m ↦ (((continuous_const.mul continuous_id).pow (2 * m)).div_const _
            ).measurable.ennreal_ofReal.aemeasurable
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (C * ((a * R) ^ 2) ^ m) := tsum_le_tsum hlint_term
      _ = ENNReal.ofReal (∑' m : ℕ, C * ((a * R) ^ 2) ^ m) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun m ↦ mul_nonneg hC (pow_nonneg (sq_nonneg _) m)) hsum_geom).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hint_cosh : Integrable (fun x : ℝ ↦ Real.cosh (a * x)) μ :=
    ⟨(Real.continuous_cosh.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr <|
        (lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (Real.cosh_pos (a * x)).le).trans_lt
          hlint_cosh⟩
  refine (hint_cosh.const_mul 2).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_mul_abs_le_two_mul_cosh a x

/-- Under sub-factorial even-moment growth $s_{2m} \le C R^{2m} (2m)!$ ($C \ge 0$, $R > 0$),
$0$ lies in the interior of `ProbabilityTheory.integrableExpSet id μ`. -/
theorem zero_mem_interior_integrableExpSet_of_even_moment_le {μ : Measure ℝ} {s : ℕ → ℝ}
    (hμ : RepresentsHamburgerMoment μ s) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hs : ∀ m : ℕ, s (2 * m) ≤ C * R ^ (2 * m) * ((2 * m).factorial : ℝ)) :
    (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
  let a : ℝ := (2 * R)⁻¹
  have ha0 : 0 < a := inv_pos.mpr (by positivity)
  have hint := integrable_exp_mul_abs_of_even_moment_le hμ hC hR hs ha0
    (inv_strictAnti₀ hR (by linarith))
  refine mem_interior.mpr ⟨Ioo (-a) a, ?_, isOpen_Ioo, mem_Ioo.mpr ⟨neg_lt_zero.mpr ha0, ha0⟩⟩
  intro t ht
  simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
  refine hint.mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr <| (le_abs_self _).trans <|
    (abs_mul t x).trans_le (mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le (abs_nonneg x))

/-- **Hamburger moment determinacy under sub-factorial even-moment growth**: if two finite Borel
measures $\mu$ and $\nu$ on $\mathbb{R}$ represent the same sequence $s$ and
$s_{2m} \le C R^{2m} (2m)!$ ($C \ge 0$, $R > 0$) for all $m \in \mathbb{N}$, then $\mu = \nu$. -/
theorem eq_of_representsHamburgerMoment_of_even_moment_le {μ ν : Measure ℝ} {s : ℕ → ℝ}
    (hμ : RepresentsHamburgerMoment μ s) (hν : RepresentsHamburgerMoment ν s)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hs : ∀ m : ℕ, s (2 * m) ≤ C * R ^ (2 * m) * ((2 * m).factorial : ℝ)) :
    μ = ν := by
  let a : ℝ := (2 * R)⁻¹
  have ha0 : 0 < a := inv_pos.mpr (by positivity)
  have haR : a < R⁻¹ := inv_strictAnti₀ hR (by linarith)
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp
    ⟨a, ha0, integrable_exp_mul_abs_of_even_moment_le hμ hC hR hs ha0 haR⟩
    ⟨a, ha0, integrable_exp_mul_abs_of_even_moment_le hν hC hR hs ha0 haR⟩
    fun n ↦ (hμ.integral_pow_eq n).trans (hν.integral_pow_eq n).symm

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

/-- **Moment indeterminacy without exponential moment control (Heyde's log-normal separation)**:
there exist distinct Borel probability measures $\mu_1 \ne \mu_2$ on $\mathbb{R}$ that both
represent the log-normal moment sequence $n \mapsto e^{n^2 / 2}$. -/
theorem exists_ne_probabilityMeasure_representsHamburgerMoment_exp_sq_div_two :
    ∃ μ₁ μ₂ : Measure ℝ, IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧ μ₁ ≠ μ₂ ∧
      RepresentsHamburgerMoment μ₁ (fun n ↦ Real.exp ((n : ℝ) ^ 2 / 2)) ∧
      RepresentsHamburgerMoment μ₂ (fun n ↦ Real.exp ((n : ℝ) ^ 2 / 2)) := by
  let μ₁ : Measure ℝ := TauCeti.Probability.logNormalMomentPerturbation 0
  let μ₂ : Measure ℝ := TauCeti.Probability.logNormalMomentPerturbation (1 / 2)
  have h0_abs : |(0 : ℝ)| ≤ 1 := by norm_num
  have hhalf_abs : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hne : μ₁ ≠ μ₂ := fun heq ↦ by
    have hinj := TauCeti.Probability.injOn_logNormalMomentPerturbation
      (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1) heq
    norm_num at hinj
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMomentPerturbation h0_abs
  have hprob₂ : IsProbabilityMeasure μ₂ :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMomentPerturbation hhalf_abs
  exact ⟨μ₁, μ₂, hprob₁, hprob₂, hne,
    ⟨inferInstance, fun n ↦
      ⟨TauCeti.Probability.integrable_pow_logNormalMomentPerturbation h0_abs n,
        TauCeti.Probability.integral_pow_logNormalMomentPerturbation h0_abs n⟩⟩,
    ⟨inferInstance, fun n ↦
      ⟨TauCeti.Probability.integrable_pow_logNormalMomentPerturbation hhalf_abs n,
        TauCeti.Probability.integral_pow_logNormalMomentPerturbation hhalf_abs n⟩⟩⟩

end ProbabilityTheory

end DeterminacyAndLogNormalSeparation
