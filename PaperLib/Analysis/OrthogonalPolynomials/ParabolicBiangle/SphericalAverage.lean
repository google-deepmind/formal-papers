module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import PaperLib.Algebra.MvPolynomial.HomogeneousRename
import PaperLib.Algebra.Polynomial.BinomialPoly

/-!
# Harmonic Gegenbauer Polynomials and the Jacobi–Laplacian Equation

This module provides the harmonic-polynomial foundations used to establish the Koornwinder–Schwartz
radial–polar product formula on the parabolic biangle, formalized under standard Lean axioms.

## Main definitions and results

* `PaperLib.ParabolicBiangle.parabolicHarmonicPoly`: the homogeneous degree-$k$ polynomial
  $H_k^{(b)}(u, v) = \sum_{j=0}^{\lfloor k/2 \rfloor} c_{k-2j} u^{k-2j} (u^2 + v^2)^j$ built from
  the symmetric Jacobi polynomial $P_k^{(b - 1/2, b - 1/2)}$, together with continuity and its
  polar evaluation identity.
* `PaperLib.ParabolicBiangle.harmonicGegenbauerPoly`, `PaperLib.ParabolicBiangle.jacobiUVPoly`,
  `PaperLib.ParabolicBiangle.laplacian_jacobiUVPoly`, and
  `PaperLib.ParabolicBiangle.coeff_eq_const_mul_jacobiUVCoeff_of_laplacian`: zonal harmonic
  polynomials on $\mathbb{R}^p$ and $\mathbb{R}^{p + r}$ and their Laplacian characterization via
  the Jacobi recurrence (for $p \ge 2$ and $r \ge 1$).
* `PaperLib.ParabolicBiangle.mvPoly_eq_zero_of_homog_of_sphere` and
  `PaperLib.ParabolicBiangle.eval_harmonicGegenbauerPoly_pos`: unit-sphere uniqueness for
  homogeneous polynomials and positivity of the zonal normalization constant for $p \ge 2$.

## References

* T. H. Koornwinder and A. L. Schwartz, *Product formulas and associated hypergroups for orthogonal
  polynomials on the simplex and on a parabolic biangle*, Constructive Approximation 13 (1997),
  537–567, `doi:10.1007/s003659900058`.
* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped Polynomial

namespace PaperLib.ParabolicBiangle

section ParabolicHarmonicPoly

/-- Homogeneous degree-`k` polynomial in `(u, v)` obtained by homogenizing the symmetric Jacobi
polynomial `P_k^{(b - 1 / 2, b - 1 / 2)}`. -/
def parabolicHarmonicPoly (b : ℝ) (k : ℕ) (u v : ℝ) : ℝ :=
  ∑ j ∈ range (k / 2 + 1),
    (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff (k - 2 * j) *
      u ^ (k - 2 * j) * (u ^ 2 + v ^ 2) ^ j

/-- Definitional unfolding of `parabolicHarmonicPoly`. -/
theorem parabolicHarmonicPoly_def (b : ℝ) (k : ℕ) (u v : ℝ) :
    parabolicHarmonicPoly b k u v =
      ∑ j ∈ range (k / 2 + 1),
        (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff (k - 2 * j) *
          u ^ (k - 2 * j) * (u ^ 2 + v ^ 2) ^ j := (rfl)

/-- `parabolicHarmonicPoly b k` is continuous in `(u, v)`. -/
theorem continuous_parabolicHarmonicPoly (b : ℝ) (k : ℕ) :
    Continuous fun p : ℝ × ℝ ↦ parabolicHarmonicPoly b k p.1 p.2 := by
  have h : (fun p : ℝ × ℝ ↦ parabolicHarmonicPoly b k p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∑ j ∈ range (k / 2 + 1),
        (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff (k - 2 * j) *
          p.1 ^ (k - 2 * j) * (p.1 ^ 2 + p.2 ^ 2) ^ j :=
    funext fun p ↦ parabolicHarmonicPoly_def b k p.1 p.2
  rw [h]; fun_prop

/-- At `k = 0`, `parabolicHarmonicPoly b 0 u v = 1`. -/
@[simp]
theorem parabolicHarmonicPoly_zero (b u v : ℝ) : parabolicHarmonicPoly b 0 u v = 1 := by
  simp [parabolicHarmonicPoly_def, Polynomial.jacobiPoly_zero]

private lemma coeff_jacobiPoly_symm_eq_zero_of_parity (α : ℝ) (k i : ℕ) (hpar : i % 2 ≠ k % 2) :
    (Polynomial.jacobiPoly ℝ α α k).coeff i = 0 := by
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff i) (Polynomial.jacobiPoly_comp_neg_X (K := ℝ) α α k)
  have hcomp_coeff (p : ℝ[X]) : (p.comp (-Polynomial.X)).coeff i = (-1 : ℝ) ^ i * p.coeff i := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [Polynomial.add_comp, h₁, h₂, mul_add]
    | monomial n a =>
      rw [Polynomial.monomial_comp]
      have : (-Polynomial.X : ℝ[X]) ^ n = Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.X ^ n := by
        rw [show (-Polynomial.X : ℝ[X]) = Polynomial.C (-1) * Polynomial.X by simp, mul_pow,
          ← map_pow]
      rw [this, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      by_cases h : i = n
      · subst h; simp [mul_comm]
      · simp [h]
  rw [hcomp_coeff, Polynomial.coeff_C_mul] at hc
  have hsign : (-1 : ℝ) ^ i ≠ (-1 : ℝ) ^ k := by
    rcases Nat.even_or_odd i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases Nat.even_or_odd k with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact absurd (by omega) hpar
    · rw [Even.neg_one_pow ⟨a, rfl⟩, Odd.neg_one_pow ⟨b, rfl⟩]; norm_num
    · rw [Odd.neg_one_pow ⟨a, rfl⟩, Even.neg_one_pow ⟨b, rfl⟩]; norm_num
    · exact absurd (by omega) hpar
  by_contra hne; exact hsign (mul_right_cancel₀ hne hc)

/-- Parity-reduced expansion of a symmetric Jacobi polynomial `P_k^{(α, α)}(t)`. -/
theorem eval_jacobiPoly_symm_eq_sum (α : ℝ) (k : ℕ) (t : ℝ) :
    (Polynomial.jacobiPoly ℝ α α k).eval t =
      ∑ j ∈ range (k / 2 + 1),
        (Polynomial.jacobiPoly ℝ α α k).coeff (k - 2 * j) * t ^ (k - 2 * j) := by
  rw [Polynomial.eval_eq_sum_range'
    (lt_of_le_of_lt (Polynomial.natDegree_jacobiPoly_le (K := ℝ) α α k) (Nat.lt_succ_self k))]
  have hfilt : ∑ i ∈ range (k + 1), (Polynomial.jacobiPoly ℝ α α k).coeff i * t ^ i =
      ∑ i ∈ (range (k + 1)).filter (fun i ↦ i % 2 = k % 2),
        (Polynomial.jacobiPoly ℝ α α k).coeff i * t ^ i := by
    rw [sum_filter]; refine sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [coeff_jacobiPoly_symm_eq_zero_of_parity α k i h, zero_mul]
  rw [hfilt]; symm
  refine sum_bij (fun j _ ↦ k - 2 * j) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro j hj; rw [mem_filter, mem_range]; rw [mem_range] at hj; exact ⟨by omega, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ h; rw [mem_range] at hj₁ hj₂; omega
  · intro i hi; rw [mem_filter, mem_range] at hi
    exact ⟨(k - i) / 2, mem_range.mpr (by omega), by omega⟩

/-- Evaluation of `parabolicHarmonicPoly` along the horizontal axis `v = 0`. -/
theorem parabolicHarmonicPoly_zero_right (b : ℝ) (k : ℕ) (u : ℝ) :
    parabolicHarmonicPoly b k u 0 =
      u ^ k * (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1 := by
  rw [parabolicHarmonicPoly_def, eval_jacobiPoly_symm_eq_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  have hexp : k - 2 * j + 2 * j = k := by omega
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow, mul_one]
  rw [← pow_mul, mul_assoc, ← pow_add, hexp]; ring

/-- Polar evaluation identity for `parabolicHarmonicPoly b k`. -/
theorem parabolicHarmonicPoly_eq_eval_jacobiPoly (b : ℝ) (k : ℕ) (u v : ℝ) :
    parabolicHarmonicPoly b k u v =
      (u ^ 2 + v ^ 2) ^ ((k : ℝ) / 2) *
        (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval
          (u / Real.sqrt (u ^ 2 + v ^ 2)) := by
  by_cases h0 : u ^ 2 + v ^ 2 = 0
  · have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    subst hu; subst hv
    rcases k with _ | k
    · simp [parabolicHarmonicPoly_zero, Polynomial.jacobiPoly_zero]
    · rw [parabolicHarmonicPoly_zero_right, zero_pow (Nat.succ_ne_zero k), zero_mul, h0,
        Real.zero_rpow (by positivity), zero_mul]
  · have hpos : 0 < u ^ 2 + v ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    set R := Real.sqrt (u ^ 2 + v ^ 2)
    have hRpos : 0 < R := Real.sqrt_pos.mpr hpos
    have hRsq : R ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hpos.le
    have hpow : (u ^ 2 + v ^ 2) ^ ((k : ℝ) / 2) = R ^ k := by
      rw [← hRsq, ← Real.rpow_natCast R 2, ← Real.rpow_mul hRpos.le,
        show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]
    rw [hpow, parabolicHarmonicPoly_def, eval_jacobiPoly_symm_eq_sum, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    have hsplit : R ^ k = R ^ (k - 2 * j) * R ^ (2 * j) := by
      rw [← pow_add, show k - 2 * j + 2 * j = k by omega]
    rw [div_pow, ← hRsq, ← pow_mul, hsplit]; field_simp [pow_ne_zero _ hRpos.ne']

end ParabolicHarmonicPoly

section HarmonicJacobiODE

open _root_.MvPolynomial

/-- Zonal harmonic polynomial of degree `k` on `ℝ^p` built from the symmetric Jacobi
polynomial `P_k^{(p / 2 - 3 / 2, p / 2 - 3 / 2)}`. -/
def harmonicGegenbauerPoly (p k : ℕ) : MvPolynomial (Fin p) ℝ :=
  if hp : 0 < p then
    ∑ j ∈ range (k / 2 + 1),
      C ((Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2)
        ((p : ℝ) / 2 - 3 / 2) k).coeff (k - 2 * j)) *
        X ⟨0, hp⟩ ^ (k - 2 * j) * normSq (Fin p) ℝ ^ j
  else 0

/-- Definitional unfolding of `harmonicGegenbauerPoly`. -/
theorem harmonicGegenbauerPoly_def (p k : ℕ) :
    harmonicGegenbauerPoly p k =
      if hp : 0 < p then
        ∑ j ∈ range (k / 2 + 1),
          C ((Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2)
            ((p : ℝ) / 2 - 3 / 2) k).coeff (k - 2 * j)) *
            X ⟨0, hp⟩ ^ (k - 2 * j) * normSq (Fin p) ℝ ^ j
      else 0 := by
  rfl

/-- `harmonicGegenbauerPoly p k` is homogeneous of degree `k`. -/
theorem isHomogeneous_harmonicGegenbauerPoly (p k : ℕ) :
    (harmonicGegenbauerPoly p k).IsHomogeneous k := by
  rw [harmonicGegenbauerPoly]; split_ifs with hp
  · refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
    rw [mem_range] at hj
    have h1 : (normSq (Fin p) ℝ ^ j).IsHomogeneous (2 * j) := by
      simpa [mul_comm] using IsHomogeneous.pow (isHomogeneous_normSq (Fin p) ℝ) j
    convert ((isHomogeneous_C _ _).mul ((isHomogeneous_X ℝ _).pow (k - 2 * j))).mul h1 using 1
    omega
  · exact isHomogeneous_zero _ _ _

private lemma laplacian_X_pow_mul_normSq_pow {p : ℕ} (i₀ : Fin p) (d j : ℕ) :
    laplacian (X i₀ ^ d * normSq (Fin p) ℝ ^ j) =
      (if 2 ≤ d then ((d : ℝ) * ((d : ℝ) - 1)) • (X i₀ ^ (d - 2) * normSq (Fin p) ℝ ^ j) else 0) +
      (if 1 ≤ j then (2 * (j : ℝ) * (2 * (d : ℝ) + 2 * (j : ℝ) + (p : ℝ) - 2)) •
        (X i₀ ^ d * normSq (Fin p) ℝ ^ (j - 1)) else 0) := by
  have hlap1 : laplacian (1 : MvPolynomial (Fin p) ℝ) = 0 := by
    simpa only [map_one] using laplacian_C (σ := Fin p) (1 : ℝ)
  have hpX (i : Fin p) (n : ℕ) : pderiv i (X i₀ ^ n : MvPolynomial (Fin p) ℝ) =
      if i = i₀ then if 1 ≤ n then (n : ℝ) • X i₀ ^ (n - 1) else 0 else 0 := by
    cases n with
    | zero => simp
    | succ n =>
      rw [pderiv_pow, pderiv_X]
      by_cases h : i = i₀
      · subst h
        simp only [↓reduceIte, le_add_iff_nonneg_left, zero_le, Nat.succ_sub_one,
          Pi.single_eq_same, mul_one, smul_eq_C_mul, map_natCast]
      · simp [h]
  have hlapX : laplacian (X i₀ ^ d : MvPolynomial (Fin p) ℝ) =
      if 2 ≤ d then ((d : ℝ) * ((d : ℝ) - 1)) • X i₀ ^ (d - 2) else 0 := by
    rw [laplacian_apply, sum_eq_single i₀]
    · rcases d with _ | _ | d'
      · simp
      · simp [pderiv_X]
      · simp [hpX, smul_smul, Nat.cast_add, Nat.cast_one]
    · intro i _ hi; rw [hpX, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), map_zero]
    · intro h; exact absurd (mem_univ i₀) h
  have hpS (i : Fin p) : pderiv i (normSq (Fin p) ℝ ^ j) =
      if 1 ≤ j then (2 * (j : ℝ)) • (X i * normSq (Fin p) ℝ ^ (j - 1)) else 0 := by
    cases j with
    | zero => simp
    | succ j =>
      rw [pderiv_pow, pderiv_normSq, smul_eq_C_mul]
      simp only [Nat.succ_sub_one, le_add_iff_nonneg_left, zero_le, ↓reduceIte,
        Nat.cast_add, Nat.cast_one, map_mul, map_ofNat, map_add, map_one, map_natCast]; ring
  have hcross : 2 * ∑ i : Fin p, pderiv i (X i₀ ^ d) * pderiv i (normSq (Fin p) ℝ ^ j) =
      if 1 ≤ j then (4 * (d : ℝ) * (j : ℝ)) • (X i₀ ^ d * normSq (Fin p) ℝ ^ (j - 1)) else 0 := by
    rw [sum_eq_single i₀]
    · rcases j with _ | j'
      · simp
      · rcases d with _ | d'
        · simp
        · rw [hpX, hpS]
          simp only [↓reduceIte, le_add_iff_nonneg_left, zero_le, Nat.succ_sub_one,
            smul_eq_C_mul, map_mul, map_ofNat, pow_succ]; ring
    · intro i _ hi; rw [hpX, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), zero_mul]
    · intro h; exact absurd (mem_univ i₀) h
  have hlapS : laplacian (normSq (Fin p) ℝ ^ j) =
      if 1 ≤ j then (2 * (j : ℝ) * (2 * (j : ℝ) + (p : ℝ) - 2)) • normSq (Fin p) ℝ ^ (j - 1)
      else 0 := by
    cases j with
    | zero => simpa using hlap1
    | succ j' =>
      have h1 := laplacian_normSq_pow_mul (σ := Fin p) (R := ℝ) (h := 1) (l := 0)
        (isHomogeneous_one _ _) hlap1 j'
      simp only [mul_one, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, le_add_iff_nonneg_left,
        zero_le, ↓reduceIte, Nat.succ_sub_one] at h1 ⊢
      rw [h1]; congr 1; push_cast; ring
  rw [laplacian_mul, hlapX, hcross, hlapS]
  split_ifs <;> simp only [smul_eq_C_mul, zero_mul, mul_zero, add_zero, zero_add, map_mul, map_sub,
    map_add, map_ofNat, map_one] <;> ring

/-- `harmonicGegenbauerPoly p k` is harmonic on `ℝ^p`. -/
theorem laplacian_harmonicGegenbauerPoly (p k : ℕ) :
    laplacian (harmonicGegenbauerPoly p k) = 0 := by
  rw [harmonicGegenbauerPoly]; split_ifs with hp
  · by_cases hk : k < 2
    · have hhom : (∑ j ∈ range (k / 2 + 1),
          C ((Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2)
            ((p : ℝ) / 2 - 3 / 2) k).coeff (k - 2 * j)) *
            X (⟨0, hp⟩ : Fin p) ^ (k - 2 * j) * normSq (Fin p) ℝ ^ j).IsHomogeneous k := by
        simpa [harmonicGegenbauerPoly, hp] using isHomogeneous_harmonicGegenbauerPoly p k
      exact hhom.laplacian_eq_zero_of_le_one (by omega)
    · set α : ℝ := (p : ℝ) / 2 - 3 / 2
      set Q := Polynomial.jacobiPoly ℝ α α k
      have hode := Polynomial.jacobiPoly_ode ℝ α α k
      have hcoeff (i : ℕ) :
          ((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * Q.coeff (i + 2) +
            ((k : ℝ) - (i : ℝ)) * ((k : ℝ) + (i : ℝ) + (p : ℝ) - 2) * Q.coeff i = 0 := by
        have hc := congrArg (fun f : ℝ[X] ↦ f.coeff i) hode
        simp only [Polynomial.coeff_zero, Polynomial.coeff_add, sub_self, map_zero, zero_sub,
          neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul] at hc
        have h1 : ((1 - Polynomial.X ^ 2) * Q.derivative.derivative).coeff i =
            ((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * Q.coeff (i + 2) -
            (i : ℝ) * ((i : ℝ) - 1) * Q.coeff i := by
          rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_derivative,
            Polynomial.coeff_derivative]
          have h2 : (Polynomial.X ^ 2 * Q.derivative.derivative).coeff i =
              (i : ℝ) * ((i : ℝ) - 1) * Q.coeff i := by
            rcases i with _ | _ | i'
            · simp
            · simp [Polynomial.coeff_X_pow_mul']
            · rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
                show i' + 2 - 2 = i' by omega, Polynomial.coeff_derivative,
                Polynomial.coeff_derivative]; push_cast; ring
          rw [h2]; push_cast; ring
        have h3 : (Polynomial.C (α + α + 2) * Polynomial.X * Q.derivative).coeff i =
            ((p : ℝ) - 1) * (i : ℝ) * Q.coeff i := by
          rw [mul_assoc, Polynomial.coeff_C_mul]
          cases i with
          | zero => simp
          | succ i' =>
            rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; simp only [α]; push_cast; ring
        have h4 : (k : ℝ) * ((k : ℝ) + α + α + 1) = (k : ℝ) * ((k : ℝ) + (p : ℝ) - 2) := by
          simp only [α]; ring
        rw [h1, h3, h4] at hc; linarith
      rw [map_sum]
      have hterm (j : ℕ) :
          laplacian (C (Q.coeff (k - 2 * j)) * X (⟨0, hp⟩ : Fin p) ^ (k - 2 * j) *
            normSq (Fin p) ℝ ^ j) =
          Q.coeff (k - 2 * j) •
            (if 2 ≤ k - 2 * j then (((k - 2 * j : ℕ) : ℝ) * (((k - 2 * j : ℕ) : ℝ) - 1)) •
              (X (⟨0, hp⟩ : Fin p) ^ (k - 2 * j - 2) * normSq (Fin p) ℝ ^ j) else 0) +
          Q.coeff (k - 2 * j) •
            (if 1 ≤ j then (2 * (j : ℝ) * (2 * ((k - 2 * j : ℕ) : ℝ) + 2 * (j : ℝ) + (p : ℝ) - 2)) •
              (X (⟨0, hp⟩ : Fin p) ^ (k - 2 * j) * normSq (Fin p) ℝ ^ (j - 1)) else 0) := by
        rw [mul_assoc, ← smul_eq_C_mul, map_smul, laplacian_X_pow_mul_normSq_pow, smul_add]
      simp_rw [hterm, sum_add_distrib]
      have hS1 : (∑ j ∈ range (k / 2 + 1), Q.coeff (k - 2 * j) •
            if 2 ≤ k - 2 * j then (((k - 2 * j : ℕ) : ℝ) * (((k - 2 * j : ℕ) : ℝ) - 1)) •
              (X (⟨0, hp⟩ : Fin p) ^ (k - 2 * j - 2) * normSq (Fin p) ℝ ^ j) else 0) =
          ∑ j ∈ range (k / 2), ((((k - 2 * j - 2 + 2 : ℕ) : ℝ) *
            ((k - 2 * j - 2 + 1 : ℕ) : ℝ) * Q.coeff (k - 2 * j - 2 + 2))) •
              (X (⟨0, hp⟩ : Fin p) ^ (k - 2 * j - 2) * normSq (Fin p) ℝ ^ j) := by
        rw [sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ by omega), smul_zero, add_zero]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [mem_range] at hj
        rw [ite_eq_left_iff.mpr (fun h ↦ by omega), smul_smul,
          show k - 2 * j - 2 + 2 = k - 2 * j by omega]
        congr 1; rw [show ((k - 2 * j - 2 + 1 : ℕ) : ℝ) = ((k - 2 * j : ℕ) : ℝ) - 1 by
          have : k - 2 * j - 2 + 1 + 1 = k - 2 * j := by omega
          have := congrArg (Nat.cast (R := ℝ)) this; push_cast at this ⊢; linarith]; ring
      have hS2 : (∑ j ∈ range (k / 2 + 1), Q.coeff (k - 2 * j) •
            if 1 ≤ j then (2 * (j : ℝ) * (2 * ((k - 2 * j : ℕ) : ℝ) + 2 * (j : ℝ) + (p : ℝ) - 2)) •
              (X (⟨0, hp⟩ : Fin p) ^ (k - 2 * j) * normSq (Fin p) ℝ ^ (j - 1)) else 0) =
          ∑ j ∈ range (k / 2), (((k : ℝ) - ((k - 2 * j - 2 : ℕ) : ℝ)) *
            ((k : ℝ) + ((k - 2 * j - 2 : ℕ) : ℝ) + (p : ℝ) - 2) * Q.coeff (k - 2 * j - 2)) •
              (X (⟨0, hp⟩ : Fin p) ^ (k - 2 * j - 2) * normSq (Fin p) ℝ ^ j) := by
        rw [sum_range_succ', ite_eq_right_iff.mpr (fun h ↦ by omega), smul_zero, add_zero]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [mem_range] at hj
        rw [ite_eq_left_iff.mpr (fun h ↦ by omega), smul_smul, Nat.succ_sub_one,
          show k - 2 * (j + 1) = k - 2 * j - 2 by omega]
        congr 1
        have hcast : ((k - 2 * j - 2 : ℕ) : ℝ) = (k : ℝ) - 2 * (j : ℝ) - 2 := by
          have : k - 2 * j - 2 + (2 * j + 2) = k := by omega
          have := congrArg (Nat.cast (R := ℝ)) this; push_cast at this; linarith
        rw [hcast]; push_cast; ring
      rw [hS1, hS2, ← sum_add_distrib]
      refine sum_eq_zero fun j _ ↦ ?_
      rw [← add_smul, hcoeff (k - 2 * j - 2), zero_smul]
  · simp

/-- Squared norm of the first `p` coordinates in `ℝ^{p + r}`. -/
def uSq (p r : ℕ) : MvPolynomial (Fin (p + r)) ℝ :=
  rename (Fin.castAdd r) (normSq (Fin p) ℝ)

/-- Definitional unfolding of `uSq`. -/
theorem uSq_def (p r : ℕ) : uSq p r = rename (Fin.castAdd r) (normSq (Fin p) ℝ) := by rfl

/-- Squared norm of the last `r` coordinates in `ℝ^{p + r}`. -/
def vSq (p r : ℕ) : MvPolynomial (Fin (p + r)) ℝ :=
  rename (Fin.natAdd p) (normSq (Fin r) ℝ)

/-- Definitional unfolding of `vSq`. -/
theorem vSq_def (p r : ℕ) : vSq p r = rename (Fin.natAdd p) (normSq (Fin r) ℝ) := by rfl

private lemma pderiv_rename_castAdd {p r : ℕ} (P : MvPolynomial (Fin p) ℝ) :
    (∀ i : Fin p, pderiv (Fin.castAdd r i) (rename (Fin.castAdd r) P) =
      rename (Fin.castAdd r) (pderiv i P)) ∧
    (∀ j : Fin r, pderiv (Fin.natAdd p j) (rename (Fin.castAdd r) P) = 0) := by
  constructor
  · intro i
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p₁ j h =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, h, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji,
          Pi.single_eq_of_ne (show Fin.castAdd r j ≠ Fin.castAdd r i from
            fun heq ↦ hji (Fin.castAdd_injective _ _ heq))]
  · intro j
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p₁ i h =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, h, smul_eq_mul, mul_zero]
      rw [Pi.single_eq_of_ne]
      · simp
      · intro heq; have := congrArg Fin.val heq; simp at this; omega

private lemma pderiv_rename_natAdd {p r : ℕ} (Q : MvPolynomial (Fin r) ℝ) :
    (∀ i : Fin p, pderiv (Fin.castAdd r i) (rename (Fin.natAdd p) Q) = 0) ∧
    (∀ j : Fin r, pderiv (Fin.natAdd p j) (rename (Fin.natAdd p) Q) =
      rename (Fin.natAdd p) (pderiv j Q)) := by
  constructor
  · intro i
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p₁ j h =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, h, smul_eq_mul, mul_zero]
      rw [Pi.single_eq_of_ne]
      · simp
      · intro heq; have := congrArg Fin.val heq; simp at this; omega
  · intro j
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p₁ i h =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, h, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij,
          Pi.single_eq_of_ne (show Fin.natAdd p i ≠ Fin.natAdd p j from
            fun heq ↦ hij (Fin.natAdd_injective _ _ heq))]

/-- Product rule for the Laplacian of a separated polynomial `P(u) Q(v)` on `ℝ^{p + r}`. -/
theorem laplacian_rename_mul_rename {p r : ℕ} (P : MvPolynomial (Fin p) ℝ)
    (Q : MvPolynomial (Fin r) ℝ) :
    laplacian (rename (Fin.castAdd r) P * rename (Fin.natAdd p) Q) =
      rename (Fin.castAdd r) (laplacian P) * rename (Fin.natAdd p) Q +
      rename (Fin.castAdd r) P * rename (Fin.natAdd p) (laplacian Q) := by
  have hcross : ∑ idx : Fin (p + r),
      pderiv idx (rename (Fin.castAdd r) P) * pderiv idx (rename (Fin.natAdd p) Q) = 0 := by
    rw [Fin.sum_univ_add]
    simp only [(pderiv_rename_natAdd Q).1, (pderiv_rename_castAdd P).2, mul_zero, zero_mul,
      sum_const_zero, add_zero]
  have hL1 : laplacian (rename (Fin.castAdd r) P) = rename (Fin.castAdd r) (laplacian P) := by
    rw [laplacian_apply, laplacian_apply, Fin.sum_univ_add, map_sum]
    simp only [(pderiv_rename_castAdd P).2, map_zero, sum_const_zero, add_zero,
      (pderiv_rename_castAdd _).1]
  have hL2 : laplacian (rename (Fin.natAdd p) Q) = rename (Fin.natAdd p) (laplacian Q) := by
    rw [laplacian_apply, laplacian_apply, Fin.sum_univ_add, map_sum]
    simp only [(pderiv_rename_natAdd Q).1, map_zero, sum_const_zero, zero_add,
      (pderiv_rename_natAdd _).2]
  rw [laplacian_mul, hcross, mul_zero, add_zero, hL1, hL2]

private lemma laplacian_sum_UV_mul_H (p r k m : ℕ) (g : ℕ → ℝ) :
    laplacian ((∑ i ∈ range (m + 1), C (g i) * uSq p r ^ i * vSq p r ^ (m - i)) *
        rename (Fin.castAdd r) (harmonicGegenbauerPoly p k)) =
      ∑ i ∈ range m, C (2 * ((i + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + (p : ℝ) + 2 * (i : ℝ)) * g (i + 1) +
        2 * ((m - i : ℕ) : ℝ) * ((r : ℝ) + 2 * ((m - 1 - i : ℕ) : ℝ)) * g i) *
        uSq p r ^ i * vSq p r ^ (m - 1 - i) *
        rename (Fin.castAdd r) (harmonicGegenbauerPoly p k) := by
  set H := harmonicGegenbauerPoly p k
  have hH_hom : H.IsHomogeneous k := isHomogeneous_harmonicGegenbauerPoly p k
  have hH_lap : laplacian H = 0 := laplacian_harmonicGegenbauerPoly p k
  have hlap1 : laplacian (1 : MvPolynomial (Fin r) ℝ) = 0 := by
    simpa only [map_one] using laplacian_C (σ := Fin r) (1 : ℝ)
  have hterm (i : ℕ) :
      laplacian (uSq p r ^ i * vSq p r ^ (m - i) * rename (Fin.castAdd r) H) =
        (if 1 ≤ i then C (2 * (i : ℝ) * (2 * (k : ℝ) + (p : ℝ) + 2 * ((i - 1 : ℕ) : ℝ))) *
          uSq p r ^ (i - 1) * vSq p r ^ (m - i) * rename (Fin.castAdd r) H else 0) +
        (if 1 ≤ m - i then C (2 * ((m - i : ℕ) : ℝ) * ((r : ℝ) + 2 * ((m - i - 1 : ℕ) : ℝ))) *
          uSq p r ^ i * vSq p r ^ (m - i - 1) * rename (Fin.castAdd r) H else 0) := by
    rw [show uSq p r ^ i * vSq p r ^ (m - i) * rename (Fin.castAdd r) H =
      rename (Fin.castAdd r) (normSq (Fin p) ℝ ^ i * H) *
        rename (Fin.natAdd p) (normSq (Fin r) ℝ ^ (m - i)) by
      simp only [uSq, vSq, map_mul, map_pow]; ring]
    rw [laplacian_rename_mul_rename]
    congr 1
    · cases i with
      | zero => simp [hH_lap]
      | succ i' =>
        rw [laplacian_normSq_pow_mul hH_hom hH_lap i', ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_C_mul]
        simp only [Fintype.card_fin, le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.succ_sub_one,
          uSq, vSq, map_mul, rename_C, map_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
          Nat.cast_one]; ring
    · cases hj : m - i with
      | zero => simp [hlap1]
      | succ j' =>
        have h1 := laplacian_normSq_pow_mul (σ := Fin r) (R := ℝ) (h := 1) (l := 0)
          (isHomogeneous_one _ _) hlap1 j'
        simp only [mul_one, Fintype.card_fin] at h1
        rw [h1, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_C_mul]
        simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.succ_sub_one, uSq, vSq,
          map_mul, rename_C, map_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
          mul_zero, zero_add]; ring
  rw [sum_mul, map_sum]
  have hrw : ∑ i ∈ range (m + 1), laplacian (C (g i) * uSq p r ^ i * vSq p r ^ (m - i) *
        rename (Fin.castAdd r) H) =
      (∑ i ∈ range (m + 1), C (g i) *
        if 1 ≤ i then C (2 * (i : ℝ) * (2 * (k : ℝ) + (p : ℝ) + 2 * ((i - 1 : ℕ) : ℝ))) *
          uSq p r ^ (i - 1) * vSq p r ^ (m - i) * rename (Fin.castAdd r) H else 0) +
      (∑ i ∈ range (m + 1), C (g i) *
        if 1 ≤ m - i then C (2 * ((m - i : ℕ) : ℝ) * ((r : ℝ) + 2 * ((m - i - 1 : ℕ) : ℝ))) *
          uSq p r ^ i * vSq p r ^ (m - i - 1) * rename (Fin.castAdd r) H else 0) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
    rw [show C (g i) * uSq p r ^ i * vSq p r ^ (m - i) * rename (Fin.castAdd r) H =
      g i • (uSq p r ^ i * vSq p r ^ (m - i) * rename (Fin.castAdd r) H) by
      rw [smul_eq_C_mul]; ring, map_smul, hterm i, smul_eq_C_mul, mul_add]
  rw [hrw]
  have hS1 : (∑ i ∈ range (m + 1), C (g i) *
        if 1 ≤ i then C (2 * (i : ℝ) * (2 * (k : ℝ) + (p : ℝ) + 2 * ((i - 1 : ℕ) : ℝ))) *
          uSq p r ^ (i - 1) * vSq p r ^ (m - i) * rename (Fin.castAdd r) H else 0) =
      ∑ i ∈ range m, C (2 * ((i + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + (p : ℝ) + 2 * (i : ℝ)) * g (i + 1)) *
        uSq p r ^ i * vSq p r ^ (m - 1 - i) * rename (Fin.castAdd r) H := by
    rw [sum_range_succ', ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero, add_zero]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left_iff.mpr (fun h ↦ by omega), Nat.succ_sub_one,
      show m - (i + 1) = m - 1 - i by omega,
      show C (2 * ((i + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + (p : ℝ) + 2 * (i : ℝ)) * g (i + 1)) =
        C (g (i + 1)) * C (2 * ((i + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + (p : ℝ) + 2 * (i : ℝ))) by
        rw [← map_mul]; congr 1; ring]; ring
  have hS2 : (∑ i ∈ range (m + 1), C (g i) *
        if 1 ≤ m - i then C (2 * ((m - i : ℕ) : ℝ) * ((r : ℝ) + 2 * ((m - i - 1 : ℕ) : ℝ))) *
          uSq p r ^ i * vSq p r ^ (m - i - 1) * rename (Fin.castAdd r) H else 0) =
      ∑ i ∈ range m, C (2 * ((m - i : ℕ) : ℝ) * ((r : ℝ) + 2 * ((m - 1 - i : ℕ) : ℝ)) * g i) *
        uSq p r ^ i * vSq p r ^ (m - 1 - i) * rename (Fin.castAdd r) H := by
    rw [sum_range_succ, Nat.sub_self, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero, add_zero]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    rw [ite_eq_left_iff.mpr (fun h ↦ by omega), show m - i - 1 = m - 1 - i by omega,
      show C (2 * ((m - i : ℕ) : ℝ) * ((r : ℝ) + 2 * ((m - 1 - i : ℕ) : ℝ)) * g i) =
        C (g i) * C (2 * ((m - i : ℕ) : ℝ) * ((r : ℝ) + 2 * ((m - 1 - i : ℕ) : ℝ))) by
        rw [← map_mul]; congr 1; ring]; ring
  rw [hS1, hS2, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ by rw [map_add]; ring

/-- Coefficient of `uSq^i * vSq^(m - i)` in the homogeneous Jacobi polynomial on `ℝ^{p + r}`. -/
def jacobiUVCoeff (a b : ℝ) (k m i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * Ring.choose (b + (k : ℝ) + (m : ℝ)) (m - i) * Ring.choose (a + (m : ℝ)) i

/-- Definitional unfolding of `jacobiUVCoeff`. -/
theorem jacobiUVCoeff_def (a b : ℝ) (k m i : ℕ) :
    jacobiUVCoeff a b k m i =
      (-1 : ℝ) ^ i * Ring.choose (b + (k : ℝ) + (m : ℝ)) (m - i) *
        Ring.choose (a + (m : ℝ)) i := by
  rfl

private lemma choose_succ_mul (x : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * Ring.choose x (n + 1) = (x - (n : ℝ)) * Ring.choose x n := by
  rw [← PaperLib.Polynomial.eval_choosePoly, ← PaperLib.Polynomial.eval_choosePoly,
    PaperLib.Polynomial.choosePoly_def, PaperLib.Polynomial.choosePoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, prod_range_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hne]

private lemma jacobiUVCoeff_recurrence {p r : ℕ} (k m i : ℕ) (hi : i < m) :
    2 * ((i + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + (p : ℝ) + 2 * (i : ℝ)) *
      jacobiUVCoeff ((r : ℝ) / 2 - 1) ((p : ℝ) / 2 - 1) k m (i + 1) +
    2 * ((m - i : ℕ) : ℝ) * ((r : ℝ) + 2 * ((m - 1 - i : ℕ) : ℝ)) *
      jacobiUVCoeff ((r : ℝ) / 2 - 1) ((p : ℝ) / 2 - 1) k m i = 0 := by
  set a : ℝ := (r : ℝ) / 2 - 1; set b : ℝ := (p : ℝ) / 2 - 1
  have h1 := choose_succ_mul (b + (k : ℝ) + (m : ℝ)) (m - 1 - i)
  rw [show m - 1 - i + 1 = m - i by omega] at h1
  have h2 := choose_succ_mul (a + (m : ℝ)) i
  have hm1i : ((m - 1 - i : ℕ) : ℝ) = (m : ℝ) - 1 - (i : ℝ) := by
    have : m - 1 - i + (i + 1) = m := by omega
    have := congrArg (Nat.cast (R := ℝ)) this; push_cast at this; linarith
  have h1' : ((m - i : ℕ) : ℝ) * Ring.choose (b + (k : ℝ) + (m : ℝ)) (m - i) =
      ((2 * (k : ℝ) + (p : ℝ) + 2 * (i : ℝ)) / 2) *
        Ring.choose (b + (k : ℝ) + (m : ℝ)) (m - 1 - i) := by
    rw [h1, hm1i]; simp only [b]; ring
  have h2' : ((i + 1 : ℕ) : ℝ) * Ring.choose (a + (m : ℝ)) (i + 1) =
      (((r : ℝ) + 2 * ((m - 1 - i : ℕ) : ℝ)) / 2) * Ring.choose (a + (m : ℝ)) i := by
    rw [h2, hm1i]; simp only [a]; ring
  simp only [jacobiUVCoeff, show m - (i + 1) = m - 1 - i by omega, pow_succ]
  linear_combination
    2 * (-1 : ℝ) ^ i * (-1) * (2 * (k : ℝ) + (p : ℝ) + 2 * (i : ℝ)) *
      Ring.choose (b + (k : ℝ) + (m : ℝ)) (m - 1 - i) * h2' +
    2 * (-1 : ℝ) ^ i * ((r : ℝ) + 2 * ((m - 1 - i : ℕ) : ℝ)) * Ring.choose (a + (m : ℝ)) i * h1'

/-- Homogeneous harmonic polynomial of degree `2 * m + k` on `ℝ^{p + r}` constructed from
the Jacobi polynomial `P_m^{(p/2 - 1 + k, r/2 - 1)}` and `harmonicGegenbauerPoly p k`. -/
def jacobiUVPoly (p r k m : ℕ) : MvPolynomial (Fin (p + r)) ℝ :=
  (∑ i ∈ range (m + 1), C (jacobiUVCoeff ((r : ℝ) / 2 - 1) ((p : ℝ) / 2 - 1) k m i) *
    uSq p r ^ i * vSq p r ^ (m - i)) * rename (Fin.castAdd r) (harmonicGegenbauerPoly p k)

/-- Definitional unfolding of `jacobiUVPoly`. -/
theorem jacobiUVPoly_def (p r k m : ℕ) :
    jacobiUVPoly p r k m =
      (∑ i ∈ range (m + 1),
        C (jacobiUVCoeff ((r : ℝ) / 2 - 1) ((p : ℝ) / 2 - 1) k m i) *
          uSq p r ^ i * vSq p r ^ (m - i)) *
        rename (Fin.castAdd r) (harmonicGegenbauerPoly p k) := by
  rfl

/-- `jacobiUVPoly p r k m` is homogeneous of degree `2 * m + k`. -/
theorem isHomogeneous_jacobiUVPoly (p r k m : ℕ) :
    (jacobiUVPoly p r k m).IsHomogeneous (2 * m + k) := by
  refine IsHomogeneous.mul ?_
    (PaperLib.MvPolynomial.isHomogeneous_rename _ (isHomogeneous_harmonicGegenbauerPoly p k))
  refine IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  rw [mem_range] at hi
  have hU : (uSq p r ^ i).IsHomogeneous (2 * i) := by
    rw [uSq, ← map_pow]
    exact PaperLib.MvPolynomial.isHomogeneous_rename _
      (by simpa [mul_comm] using (isHomogeneous_normSq (Fin p) ℝ).pow i)
  have hV : (vSq p r ^ (m - i)).IsHomogeneous (2 * (m - i)) := by
    rw [vSq, ← map_pow]
    exact PaperLib.MvPolynomial.isHomogeneous_rename _
      (by simpa [mul_comm] using (isHomogeneous_normSq (Fin r) ℝ).pow (m - i))
  rw [show 2 * m = 2 * i + 2 * (m - i) by omega]
  simpa only [zero_add] using ((isHomogeneous_C _ _).mul hU).mul hV

/-- `jacobiUVPoly p r k m` is harmonic on `ℝ^{p + r}`. -/
theorem laplacian_jacobiUVPoly (p r k m : ℕ) : laplacian (jacobiUVPoly p r k m) = 0 := by
  rw [jacobiUVPoly, laplacian_sum_UV_mul_H]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [jacobiUVCoeff_recurrence k m i (mem_range.mp hi), map_zero, zero_mul, zero_mul, zero_mul]

/-- Evaluation of the `(uSq, vSq)` Jacobi polynomial factor on the unit sphere
`‖u‖² + ‖v‖² = 1`. -/
theorem eval_jacobiUV_sum (a b : ℝ) (p r k m : ℕ) (u : Fin p → ℝ) (v : Fin r → ℝ)
    (hsum : ∑ i : Fin p, u i ^ 2 + ∑ j : Fin r, v j ^ 2 = 1) :
    eval (Fin.append u v) (∑ i ∈ range (m + 1), C (jacobiUVCoeff a b k m i) *
        uSq p r ^ i * vSq p r ^ (m - i)) =
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (1 - 2 * ∑ i : Fin p, u i ^ 2) := by
  set s := ∑ i : Fin p, u i ^ 2
  have hU : eval (Fin.append u v) (uSq p r) = s := by
    simp [uSq, eval_rename, eval_normSq, Function.comp_def, Fin.append_left, s]
  have hV : eval (Fin.append u v) (vSq p r) = 1 - s := by
    have : eval (Fin.append u v) (vSq p r) = ∑ j : Fin r, v j ^ 2 := by
      simp [vSq, eval_rename, eval_normSq, Function.comp_def, Fin.append_right]
    linarith
  rw [Polynomial.jacobiPoly_def,
    show Polynomial.eval (1 - 2 * s) (∑ j ∈ range (m + 1), _) =
      ∑ j ∈ range (m + 1), Polynomial.eval (1 - 2 * s) _ from
      map_sum (Polynomial.evalRingHom (1 - 2 * s)) _ _, map_sum]
  symm
  refine sum_bij (fun j _ ↦ m - j) (fun j hj ↦ mem_range.mpr (by have := mem_range.mp hj; omega))
    (fun j₁ h₁ j₂ h₂ h ↦ by have := mem_range.mp h₁; have := mem_range.mp h₂; omega)
    (fun i hi ↦ ⟨m - i, mem_range.mpr (by have := mem_range.mp hi; omega),
      by have := mem_range.mp hi; omega⟩) fun j hj ↦ ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, map_mul, map_pow, eval_C, hU, hV,
    jacobiUVCoeff, show m - (m - j) = j by omega]
  have h1 : (2 : ℝ)⁻¹ * (1 - 2 * s - 1) = (-1 : ℝ) * s := by ring
  have h2 : (2 : ℝ)⁻¹ * (1 - 2 * s + 1) = 1 - s := by ring
  rw [h1, h2, mul_pow]; ring

/-- Uniqueness up to scalar multiple of a harmonic `(uSq, vSq)` polynomial multiplying
`harmonicGegenbauerPoly p k`. -/
theorem coeff_eq_const_mul_jacobiUVCoeff_of_laplacian {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    (k m : ℕ) (g : ℕ → ℝ)
    (hlap : laplacian ((∑ i ∈ range (m + 1), C (g i) * uSq p r ^ i * vSq p r ^ (m - i)) *
        rename (Fin.castAdd r) (harmonicGegenbauerPoly p k)) = 0) :
    ∃ c : ℝ, ∀ i ≤ m, g i = c * jacobiUVCoeff ((r : ℝ) / 2 - 1) ((p : ℝ) / 2 - 1) k m i := by
  rw [laplacian_sum_UV_mul_H] at hlap
  set d : ℕ → ℝ := fun i ↦
    2 * ((i + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + (p : ℝ) + 2 * (i : ℝ)) * g (i + 1) +
      2 * ((m - i : ℕ) : ℝ) * ((r : ℝ) + 2 * ((m - 1 - i : ℕ) : ℝ)) * g i
  have hd_zero (i : ℕ) (hi : i < m) : d i = 0 := by
    set poly : ℝ[X] := ∑ j ∈ range m, Polynomial.C (d j) * Polynomial.X ^ j
    have hpoly0 : poly = 0 := by
      by_contra hne
      have hroots : ∀ z ∈ Set.Ioi (0 : ℝ), poly.IsRoot z := by
        intro z hz
        have hz' : 0 < z := hz
        change poly.eval z = 0
        set t : ℝ := z / (1 + z)
        have ht0 : 0 < t := div_pos hz' (by linarith)
        have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have h1t : 0 < 1 - t := by linarith
        let u : Fin p → ℝ := fun l ↦ if l.val = 0 then Real.sqrt t else 0
        let v : Fin r → ℝ := fun l ↦ if l.val = 0 then Real.sqrt (1 - t) else 0
        have hu2 : ∑ l : Fin p, u l ^ 2 = t := by
          rw [sum_eq_single (⟨0, by omega⟩ : Fin p)]
          · simp only [u, ↓reduceIte, Real.sq_sqrt ht0.le]
          · intro l _ hl; simp [u, Fin.ext_iff.not.mp hl]
          · intro h; exact absurd (mem_univ _) h
        have hv2 : ∑ l : Fin r, v l ^ 2 = 1 - t := by
          rw [sum_eq_single (⟨0, hr⟩ : Fin r)]
          · simp only [v, ↓reduceIte, Real.sq_sqrt h1t.le]
          · intro l _ hl; simp [v, Fin.ext_iff.not.mp hl]
          · intro h; exact absurd (mem_univ _) h
        have hU : eval (Fin.append u v) (uSq p r) = t := by
          simp [uSq, eval_rename, eval_normSq, Function.comp_def, Fin.append_left, hu2]
        have hV : eval (Fin.append u v) (vSq p r) = 1 - t := by
          simp [vSq, eval_rename, eval_normSq, Function.comp_def, Fin.append_right, hv2]
        have hH_pos : 0 < eval u (harmonicGegenbauerPoly p k) := by
          rw [harmonicGegenbauerPoly]; split_ifs with h0
          swap; · omega
          rw [map_sum]
          have hS : eval u (normSq (Fin p) ℝ) = t := by rw [eval_normSq, hu2]
          have hsum_eq : ∑ j ∈ range (k / 2 + 1),
                (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2) ((p : ℝ) / 2 - 3 / 2) k).coeff (k -
                  2 * j) *
                (u ⟨0, by omega⟩) ^ (k - 2 * j) * t ^ j =
              Real.sqrt t ^ k * (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2)
                ((p : ℝ) / 2 - 3 / 2) k).eval 1 := by
            rw [eval_jacobiPoly_symm_eq_sum, mul_sum]
            refine sum_congr rfl fun j hj ↦ ?_
            have hj' : 2 * j ≤ k := by have := mem_range.mp hj; omega
            have hst : Real.sqrt t ^ (2 * j) = t ^ j := by rw [pow_mul, Real.sq_sqrt ht0.le]
            simp only [u, ↓reduceIte, one_pow, mul_one]
            rw [← hst]
            calc _ * (Real.sqrt t ^ (k - 2 * j)) * (Real.sqrt t ^ (2 * j))
                = _ * (Real.sqrt t ^ (k - 2 * j) * Real.sqrt t ^ (2 * j)) := by ring
              _ = _ * Real.sqrt t ^ k := by rw [← pow_add, show k - 2 * j + 2 * j = k by omega]
              _ = _ := by ring
          simp only [map_mul, map_pow, eval_C, eval_X, hS, hsum_eq]
          refine mul_pos (pow_pos (Real.sqrt_pos.mpr ht0) k) ?_
          rw [Polynomial.eval_one_jacobiPoly, ← PaperLib.Polynomial.eval_choosePoly,
            PaperLib.Polynomial.choosePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_prod]
          refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
            (prod_pos fun j hj ↦ ?_)
          have hj' : (j : ℝ) + 1 ≤ (k : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
          have hp' : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; linarith
        have hev := congrArg (eval (Fin.append u v)) hlap
        simp only [map_zero, map_sum, map_mul, map_pow, eval_C, hU, hV, eval_rename,
          show (Fin.append u v) ∘ Fin.castAdd r =
            u from funext fun l ↦ Fin.append_left _ _ l] at hev
        rw [← sum_mul] at hev
        have hsum0 : ∑ j ∈ range m, d j * t ^ j * (1 - t) ^ (m - 1 - j) = 0 :=
          (mul_eq_zero.mp hev).resolve_right hH_pos.ne'
        have hz_eq : z = t / (1 - t) := by
          have h1z : (1 : ℝ) + z ≠ 0 := by linarith
          have hsub : 1 - t = 1 / (1 + z) := by dsimp only [t]; field_simp [h1z]; ring
          rw [hsub]; dsimp only [t]; field_simp [h1z]
        have hpeval' : (1 - t) ^ (m - 1) * poly.eval z =
            ∑ j ∈ range m, d j * t ^ j * (1 - t) ^ (m - 1 - j) := by
          have hp_sum : poly.eval z =
              ∑ j ∈ range m, (Polynomial.C (d j) * Polynomial.X ^ j).eval z := by
            have h := map_sum (Polynomial.evalRingHom z)
              (fun j ↦ Polynomial.C (d j) * Polynomial.X ^ j) (range m)
            simpa only [poly, Polynomial.coe_evalRingHom] using h
          rw [hp_sum]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            mul_sum, hz_eq, div_pow]
          refine sum_congr rfl fun j hj ↦ ?_
          have hj' : j ≤ m - 1 := by have := mem_range.mp hj; omega
          have hpow : (1 - t) ^ (m - 1) = (1 - t) ^ j * (1 - t) ^ (m - 1 - j) := by
            rw [← pow_add, Nat.add_sub_of_le hj']
          rw [hpow]; field_simp [pow_ne_zero j h1t.ne']
        exact (mul_eq_zero.mp (hpeval'.trans hsum0)).resolve_left (pow_ne_zero _ h1t.ne')
      exact (Set.Ioi_infinite (0 : ℝ)) ((Polynomial.finite_setOfPred_isRoot hne).subset hroots)
    have hc := congrArg (fun f : ℝ[X] ↦ f.coeff i) hpoly0
    have hpc : poly.coeff i = ∑ j ∈ range m, (Polynomial.C (d j) * Polynomial.X ^ j).coeff i := by
      have h := map_sum (Polynomial.lcoeff ℝ i)
        (fun j ↦ Polynomial.C (d j) * Polynomial.X ^ j) (range m)
      simpa only [poly, Polynomial.lcoeff_apply] using h
    rw [hpc] at hc
    simp only [Polynomial.coeff_zero, Polynomial.coeff_C_mul_X_pow] at hc
    simpa [sum_ite_eq, mem_range.mpr hi] using hc
  -- Solve the recurrence from `i = 0`
  have h0_ne : jacobiUVCoeff ((r : ℝ) / 2 - 1) ((p : ℝ) / 2 - 1) k m 0 ≠ 0 := by
    simp only [jacobiUVCoeff, pow_zero, one_mul, Nat.sub_zero, Ring.choose_zero_right, mul_one]
    rw [← PaperLib.Polynomial.eval_choosePoly, PaperLib.Polynomial.choosePoly_def,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) ?_
    rw [prod_ne_zero_iff]; intro i hi
    have hi' : (i : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
    have hp' : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; linarith
  refine ⟨g 0 / jacobiUVCoeff ((r : ℝ) / 2 - 1) ((p : ℝ) / 2 - 1) k m 0, ?_⟩
  intro i hi
  induction i with
  | zero => exact (div_mul_cancel₀ _ h0_ne).symm
  | succ i ih =>
    have hi' : i < m := by omega
    have hrec_g := hd_zero i hi'
    have hrec_c := jacobiUVCoeff_recurrence (p := p) (r := r) k m i hi'
    have hlead : 2 * ((i + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + (p : ℝ) + 2 * (i : ℝ)) ≠ 0 := by
      have hp' : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp; positivity
    have hstep := ih (by omega)
    apply mul_left_cancel₀ hlead
    linear_combination hrec_g - (g 0 / jacobiUVCoeff ((r : ℝ) / 2 - 1) ((p : ℝ) / 2 -
      1) k m 0) * hrec_c -
      2 * ((m - i : ℕ) : ℝ) * ((r : ℝ) + 2 * ((m - 1 - i : ℕ) : ℝ)) * hstep

end HarmonicJacobiODE

section EuclideanUnitHelpers

open _root_.MvPolynomial

private lemma mvPolynomial_eq_zero_of_eval_eq_zero :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) ℝ}, (∀ x : Fin n → ℝ, eval x P = 0) → P = 0
  | 0, P, h => by
    have hP : ∀ Q : MvPolynomial (Fin 0) ℝ, Q = C (eval Fin.elim0 Q) := fun Q ↦ by
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h₁ h₂ => conv_lhs => rw [h₁, h₂]; rw [← map_add, ← map_add]
      | mul_X _ i _ => exact Fin.elim0 i
    rw [hP P, h Fin.elim0, map_zero]
  | n + 1, P, h => by
    set e := finSuccEquiv ℝ n
    suffices he : e P = 0 from e.injective (by simpa using he)
    refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun d ↦ ?_)
    rw [Polynomial.coeff_zero]
    refine mvPolynomial_eq_zero_of_eval_eq_zero fun y ↦ ?_
    set g : ℝ[X] := (e P).map (eval y)
    have hg0 : g = 0 := by
      by_contra hne
      have hroots : Set.univ ⊆ {s : ℝ | g.IsRoot s} := fun s _ ↦ by
        change g.eval s = 0
        have h1 := eval_eq_eval_mv_eval' (s := y) (y := s) P
        rw [h (Fin.cons s y)] at h1
        simpa [g, e, Polynomial.eval_map_apply] using h1.symm
      exact Set.infinite_univ ((Polynomial.finite_setOfPred_isRoot hne).subset hroots)
    simpa [g, Polynomial.coeff_map] using congrArg (fun q : ℝ[X] ↦ q.coeff d) hg0

/-- First standard basis vector in `EuclideanSpace ℝ (Fin n)` for `n > 0`. -/
def e0Vec (n : ℕ) (_hn : 0 < n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i.val = 0 then (1 : ℝ) else 0)

/-- Coordinate formula for `e0Vec`. -/
theorem e0Vec_apply {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (e0Vec n hn).ofLp i = if i.val = 0 then 1 else 0 := by rfl

/-- `e0Vec n hn` has unit Euclidean norm. -/
theorem norm_e0Vec {n : ℕ} (hn : 0 < n) : ‖e0Vec n hn‖ = 1 := by
  have hsq : ‖e0Vec n hn‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [e0Vec_apply]
    · intro i _ hi; simp [e0Vec_apply, Fin.ext_iff.not.mp hi]
    · intro h; exact absurd (mem_univ _) h
  nlinarith [norm_nonneg (e0Vec n hn)]

private lemma vec_sum_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, v.ofLp i ^ 2 = ‖v‖ ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq v).symm

/-- Coordinates of `e0Vec n hn` have squares summing to `1`. -/
theorem e0Vec_sum_sq {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, (e0Vec n hn).ofLp i ^ 2 = 1 := by
  rw [vec_sum_sq, norm_e0Vec, one_pow]

/-- Reindexing a sum over `Fin p` with index `0` removed to `Fin (p - 1)`. -/
theorem sum_erase_zero_eq {p : ℕ} (hp : 0 < p) (f : Fin p → ℝ) :
    ∑ i ∈ univ.erase (⟨0, hp⟩ : Fin p), f i =
      ∑ l : Fin (p - 1), f ⟨l.val + 1, by omega⟩ := by
  refine sum_bij (fun i hi ↦ ⟨i.val - 1, by
      have : i.val ≠ 0 := Fin.ext_iff.not.mp (ne_of_mem_erase hi); omega⟩) (fun _ _ ↦ mem_univ _)
    (fun i₁ h₁ i₂ h₂ h ↦ by
      have hi1 : i₁.val ≠ 0 := Fin.ext_iff.not.mp (ne_of_mem_erase h₁)
      have hi2 : i₂.val ≠ 0 := Fin.ext_iff.not.mp (ne_of_mem_erase h₂)
      simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega))
    (fun l _ ↦ ⟨⟨l.val + 1, by omega⟩,
      mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp), mem_univ _⟩, by ext; simp⟩) fun i hi ↦ by
    have hi0 : i.val ≠ 0 := Fin.ext_iff.not.mp (ne_of_mem_erase hi)
    congr 1; exact Fin.ext (by dsimp only; omega)

/-- A homogeneous real multivariate polynomial vanishing on the unit sphere is identically zero. -/
theorem mvPoly_eq_zero_of_homog_of_sphere {p d : ℕ} (hp : 0 < p)
    {P : MvPolynomial (Fin p) ℝ} (hP : P.IsHomogeneous d)
    (hsp : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      eval (u : EuclideanSpace ℝ (Fin p)).ofLp P = 0) : P = 0 := by
  refine mvPolynomial_eq_zero_of_eval_eq_zero fun x ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · let e0s : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := ⟨e0Vec p hp, by simp [norm_e0Vec]⟩
      have h1 := hP.eval_smul 0 (e0Vec p hp).ofLp
      have h2 := hsp e0s
      simp [e0s, h2] at h1
      simpa using h1
    · simpa [zero_pow hd.ne'] using hP.eval_smul 0 (0 : Fin p → ℝ)
  · set nx := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin p))‖
    have hnx : 0 < nx := norm_pos_iff.mpr fun h ↦ hx0 (funext fun i ↦
      congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp i) h)
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
      ⟨nx⁻¹ • WithLp.toLp 2 x, by simp [norm_smul, hnx.ne', nx]⟩
    have hx_eq : x = nx • (u : EuclideanSpace ℝ (Fin p)).ofLp := by ext i; simp [u, hnx.ne']
    rw [hx_eq, hP.eval_smul, hsp u, mul_zero]

/-- On the unit sphere in `ℝ^p`, `harmonicGegenbauerPoly p k` evaluates to the symmetric
Jacobi polynomial at the first coordinate. -/
theorem eval_harmonicGegenbauerPoly_unit {p : ℕ} (hp : 0 < p) (k : ℕ)
    {u : Fin p → ℝ} (hu : ∑ i : Fin p, u i ^ 2 = 1) :
    eval u (harmonicGegenbauerPoly p k) =
      (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2) ((p : ℝ) / 2 - 3 / 2) k).eval (u ⟨0, hp⟩) := by
  simp only [harmonicGegenbauerPoly, hp, ↓reduceDIte]
  rw [eval_jacobiPoly_symm_eq_sum, map_sum]
  refine sum_congr rfl fun j _ ↦ by simp [eval_normSq, hu]

/-- Positivity of the zonal Jacobi normalization constant `P_k^{(p/2 - 3/2, p/2 - 3/2)}(1)`
for `p ≥ 2`. -/
theorem eval_harmonicGegenbauerPoly_pos {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    0 < (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2) ((p : ℝ) / 2 - 3 / 2) k).eval 1 := by
  rw [Polynomial.eval_one_jacobiPoly, ← PaperLib.Polynomial.eval_choosePoly,
    PaperLib.Polynomial.choosePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))) (prod_pos fun j hj ↦ ?_)
  have hj' : (j : ℝ) + 1 ≤ (k : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
  have hp' : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; linarith

end EuclideanUnitHelpers

section Witnesses

open _root_.MvPolynomial

example (k : ℕ) :
    0 < (Polynomial.jacobiPoly ℝ ((2 : ℝ) / 2 - 3 / 2) ((2 : ℝ) / 2 - 3 / 2) k).eval 1 :=
  eval_harmonicGegenbauerPoly_pos (p := 2) (by omega) k

example (k m : ℕ) :
    ∃ c : ℝ, ∀ i ≤ m,
      jacobiUVCoeff (((1 : ℕ) : ℝ) / 2 - 1) (((2 : ℕ) : ℝ) / 2 - 1) k m i =
        c * jacobiUVCoeff (((1 : ℕ) : ℝ) / 2 - 1) (((2 : ℕ) : ℝ) / 2 - 1) k m i :=
  coeff_eq_const_mul_jacobiUVCoeff_of_laplacian (p := 2) (r := 1) (by omega) (by omega) k m
    (jacobiUVCoeff (((1 : ℕ) : ℝ) / 2 - 1) (((2 : ℕ) : ℝ) / 2 - 1) k m)
    (laplacian_jacobiUVPoly 2 1 k m)

end Witnesses

end PaperLib.ParabolicBiangle
