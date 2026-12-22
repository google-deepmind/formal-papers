/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.ZeroFreePoly.ConformalMap
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Quantitative Polynomial Approximation of Logarithms of Zero-Free Polynomials

Given a univariate polynomial `g : ℂ[X]` of degree at most `n` normalized by `g(0) = 1` that has no
zeros in the open `δ`-neighborhood `Complex.unitIntervalNbhd δ` of `[0, 1] ⊂ ℂ`, this module
constructs an explicit degree parameter `K = Complex.zeroFreeApproxDeg n δ ε` (`exp(O(1/δ)) *
(1 + log(n / min ε 1))`) and multivariate rational polynomials
`Complex.zeroFreeApproxCoeffPoly K δ`, `Complex.zeroFreeApproxDerivPoly K δ : MvPolynomial
(Fin K) ℚ` of total degree at most `K` approximating `log g(1)` within additive error `ε` from
either the first `K` coefficients `(g.coeff 1, ..., g.coeff K)` or derivatives `(g'(0), ...,
g^(K)(0))`.

## Main declarations

* `Complex.zeroFreeApproxDeg`: truncation order `K(n, δ, ε) : ℕ`, with
  `Complex.zeroFreeApproxDeg_eq_zero_left` and exponential bound `Complex.zeroFreeApproxDeg_le`.
* `Complex.zeroFreeApproxCoeffPoly`, `Complex.zeroFreeApproxDerivPoly`: multivariate rational
  polynomials in `Fin K → ℚ`, with `Complex.zeroFreeApproxCoeffPoly_totalDegree_le` and
  `Complex.zeroFreeApproxDerivPoly_totalDegree_le`.
* `Complex.norm_branchLog_sub_zeroFreeApproxCoeffPoly_le`,
  `Complex.exists_branchLog_norm_sub_zeroFreeApproxCoeffPoly_le`: complex branch-log approximation
  from coefficients `g.coeff 1..K`.
* `Complex.norm_branchLog_sub_zeroFreeApproxDerivPoly_le`,
  `Complex.exists_branchLog_norm_sub_zeroFreeApproxDerivPoly_le`: complex branch-log approximation
  from iterated derivatives at `0`.
* `Complex.abs_log_sub_zeroFreeApproxCoeffPoly_le`,
  `Complex.abs_log_sub_zeroFreeApproxDerivPoly_le`: real-polynomial positivity and real logarithm
  approximation on `[0, 1]`.
* `Complex.zeroFreeApprox_quadratic_witness` and
  `Complex.exists_not_zeroFreeApprox_without_zeroFree`: positive domain-authentic quadratic
  benchmark and sharpness witness demonstrating necessity of zero-freeness.

## References

* Alexander Barvinok, *Computing the probability of intersection*, arXiv:2507.10329 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Complex

private lemma totalDegree_aeval_le_of_le_one {σ τ R : Type*} [CommRing R]
    (f : σ → MvPolynomial τ R) (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    map_finsuppProd]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  simp only [Finsupp.prod, map_pow, MvPolynomial.aeval_X]
  refine (MvPolynomial.totalDegree_finsetProd s.support fun i ↦ f i ^ s i).trans ?_
  calc
    ∑ i ∈ s.support, (f i ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, s i * (f i).totalDegree :=
        Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow (f i) (s i)
    _ ≤ ∑ i ∈ s.support, s i * 1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (s i) (hf i)
    _ = s.sum fun _ e ↦ e := by simp [Finsupp.sum]
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs

private lemma ofReal_mvPolynomial_aeval {σ : Type*} (f : σ → ℝ) (p : MvPolynomial σ ℚ) :
    ((MvPolynomial.aeval f p : ℝ) : ℂ) = MvPolynomial.aeval (fun i ↦ (f i : ℂ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [eq_ratCast]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, hp]

private lemma coeff_multiset_prod_one_sub_C_mul_X {R : Type*} [CommRing R] (s : Multiset R)
    (k : ℕ) : (s.map fun α ↦ (1 : R[X]) - Polynomial.C α * Polynomial.X).prod.coeff k =
      (-1) ^ k * s.esymm k := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · split_ifs with h
      · exact absurd h hk.ne'
      · rw [Multiset.esymm_of_card_lt (by simpa using hk), mul_zero]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    set P := (s.map fun α ↦ (1 : R[X]) - Polynomial.C α * Polynomial.X).prod
    have hcoeff : ((1 - Polynomial.C a * Polynomial.X) * P).coeff k =
        P.coeff k - a * (Polynomial.X * P).coeff k := by
      rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rw [hcoeff]
    cases k with
    | zero => simp [ih 0]
    | succ k =>
      rw [Polynomial.coeff_X_mul, ih (k + 1), ih k, Multiset.esymm_cons]
      ring

private lemma coeff_comp_of_coeff_zero_eq_zero {R : Type*} [CommRing R] (g φ : R[X])
    (hφ : φ.coeff 0 = 0) {j : ℕ} (hj : 1 ≤ j) :
    (g.comp φ).coeff j = ∑ m ∈ Finset.Icc 1 j, (φ ^ m).coeff j * g.coeff m := by
  set N := max g.natDegree j
  have hlt : g.natDegree < N + 1 := Nat.lt_succ_of_le (le_max_left g.natDegree j)
  have hg_sum : g = ∑ m ∈ Finset.range (N + 1), Polynomial.C (g.coeff m) * Polynomial.X ^ m :=
    g.as_sum_range_C_mul_X_pow' hlt
  have hdvd : Polynomial.X ∣ φ := Polynomial.X_dvd_iff.mpr hφ
  have hcomp_eq : g.comp φ = ∑ m ∈ Finset.range (N + 1), Polynomial.C (g.coeff m) * φ ^ m := by
    conv_lhs => rw [hg_sum]
    change (Polynomial.eval₂RingHom Polynomial.C φ)
      (∑ m ∈ Finset.range (N + 1), Polynomial.C (g.coeff m) * Polynomial.X ^ m) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Polynomial.eval₂RingHom]
  rw [hcomp_eq, Polynomial.finsetSum_coeff]
  have hterm (m : ℕ) :
      (Polynomial.C (g.coeff m) * φ ^ m).coeff j = (φ ^ m).coeff j * g.coeff m := by
    rw [Polynomial.coeff_C_mul, mul_comm]
  simp_rw [hterm]
  have hsub : Finset.Icc 1 j ⊆ Finset.range (N + 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  intro m hm hnotin
  rw [Finset.mem_range] at hm
  rw [Finset.mem_Icc, not_and] at hnotin
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hj0 : j ≠ 0 := by omega
    simp [Polynomial.coeff_one, hj0]
  · have hmj : j < m := by
      by_contra hle
      exact hnotin hm_pos (Nat.le_of_not_lt hle)
    have hpow_dvd : Polynomial.X ^ m ∣ φ ^ m := pow_dvd_pow_of_dvd hdvd m
    rw [Polynomial.X_pow_dvd_iff.mp hpow_dvd j hmj, zero_mul]

private lemma eq_zero_of_continuousOn_exp_eq_one_Icc {u : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Icc 0 1)) (hu0 : u 0 = 0)
    (hu_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (u t) = 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, u t = 0 := by
  intro t ht
  have hk_all : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, u s = (k : ℂ) * (2 * Real.pi * Complex.I) :=
    fun s hs ↦ Complex.exp_eq_one_iff.mp (hu_exp s hs)
  set h : ℝ → ℝ := fun s ↦ (u s).im / (2 * Real.pi)
  have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
    (Complex.continuous_im.comp_continuousOn hu_cont).div_const _
  have hh0 : h 0 = 0 := by simp [h, hu0]
  have hh_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, h s = k := by
    intro s hs
    obtain ⟨k, hk⟩ := hk_all s hs
    refine ⟨k, ?_⟩
    have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity [Real.pi_pos]
    have him : (u s).im = (k : ℝ) * (2 * Real.pi) := by
      rw [hk]
      simp
    simp [h, him, h2pi]
  have hh_zero : h t = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hh_int t ht
    have hk0 : k ≠ 0 := by
      intro h0
      apply hne
      rw [hk, h0, Int.cast_zero]
    have ht_sub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right ht.2
    have hcont_sub : ContinuousOn h (Set.Icc 0 t) := hh_cont.mono ht_sub
    rcases Int.lt_or_lt_of_ne hk0 with hneg | hpos
    · have hk_le : h t ≤ -1 := by
        have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        linarith
      have hmem : (-1 / 2 : ℝ) ∈ Set.Icc (h t) (h 0) := ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc' ht.1 hcont_sub hmem
      obtain ⟨ks, hks⟩ := hh_int s (ht_sub hs)
      have : (2 : ℝ) * (ks : ℝ) = -1 := by linarith
      have : (2 : ℤ) * ks = -1 := by exact_mod_cast this
      omega
    · have hk_ge : 1 ≤ h t := by
        have : (1 : ℤ) ≤ (k : ℤ) := by omega
        have : (1 : ℝ) ≤ k := by exact_mod_cast this
        linarith
      have hmem : (1 / 2 : ℝ) ∈ Set.Icc (h 0) (h t) := ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht.1 hcont_sub hmem
      obtain ⟨ks, hks⟩ := hh_int s (ht_sub hs)
      have : (2 : ℝ) * (ks : ℝ) = 1 := by linarith
      have : (2 : ℤ) * ks = 1 := by exact_mod_cast this
      omega
  obtain ⟨kt, hkt⟩ := hk_all t ht
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  have hkt_im : (kt : ℝ) * (2 * Real.pi) = 0 := by
    have him : (u t).im = (kt : ℝ) * (2 * Real.pi) := by
      rw [hkt]; simp
    have : (u t).im = 0 := by
      have := (div_eq_zero_iff.mp hh_zero).resolve_right h2pi
      exact this
    linarith
  have hkt_real : (kt : ℝ) = 0 := (mul_eq_zero.mp hkt_im).resolve_right h2pi
  have hkt_zero : kt = 0 := by exact_mod_cast hkt_real
  rw [hkt, hkt_zero, Int.cast_zero, zero_mul]

/-- Truncation order `K(n, δ, ε)` sufficient for additive `ε`-approximation of `log g(1)` when
`g` has degree at most `n`, `g(0) = 1`, and `g` is zero-free on `Complex.unitIntervalNbhd δ`. -/
@[expose] noncomputable def zeroFreeApproxDeg (n : ℕ) (δ ε : ℝ) : ℕ :=
  if 0 < δ ∧ 0 < ε ∧ 1 ≤ n then
    Nat.ceil ((intervalConformalScale δ : ℝ) *
      Real.log ((intervalConformalScale δ : ℝ) * (intervalConformalDeg δ : ℝ) *
        (n : ℝ) / min ε 1))
  else 0

/-- Definitional unfolding of `Complex.zeroFreeApproxDeg`. -/
lemma zeroFreeApproxDeg_def (n : ℕ) (δ ε : ℝ) :
    zeroFreeApproxDeg n δ ε =
      if 0 < δ ∧ 0 < ε ∧ 1 ≤ n then
        Nat.ceil ((intervalConformalScale δ : ℝ) *
          Real.log ((intervalConformalScale δ : ℝ) * (intervalConformalDeg δ : ℝ) *
            (n : ℝ) / min ε 1))
      else 0 := rfl

/-- For `n = 0`, the truncation order `Complex.zeroFreeApproxDeg 0 δ ε` vanishes. -/
@[simp]
theorem zeroFreeApproxDeg_eq_zero_left (δ ε : ℝ) : zeroFreeApproxDeg 0 δ ε = 0 := by
  simp [zeroFreeApproxDeg]

private lemma zeroFreeApproxDeg_pos_eq {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) :
    zeroFreeApproxDeg n δ ε =
      Nat.ceil ((intervalConformalScale δ : ℝ) *
        Real.log ((intervalConformalScale δ : ℝ) * (intervalConformalDeg δ : ℝ) *
          (n : ℝ) / min ε 1)) := by
  simp [zeroFreeApproxDeg, hδ, hε, hn]

/-- Exponential-in-`1/δ` upper bound on `Complex.zeroFreeApproxDeg n δ ε`. -/
theorem zeroFreeApproxDeg_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    (zeroFreeApproxDeg n δ ε : ℝ) ≤
      Real.exp (45 / min δ (1 / 2)) * (1 + Real.log ((n : ℝ) / min ε 1)) := by
  rw [zeroFreeApproxDeg_pos_eq hn hδ hε]
  set S := intervalConformalScale δ
  set D := intervalConformalDeg δ
  set m := min δ (1 / 2)
  set ε' := min ε 1
  have hm_pos : 0 < m := lt_min hδ (by norm_num)
  have hm_le : m ≤ 1 / 2 := min_le_right _ _
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le : ε' ≤ 1 := min_le_right _ _
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (intervalConformalScale_pos hδ)
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (intervalConformalDeg_pos hδ)
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD_ge1 : (1 : ℝ) ≤ D := by exact_mod_cast intervalConformalDeg_pos hδ
  have hS_ge : (2 * 4096 ^ 2 : ℝ) ≤ S := by exact_mod_cast intervalConformalScale_ge hδ
  have hSD_gt1 : 1 < (S : ℝ) * D := by nlinarith
  have hnε'_ge1 : 1 ≤ (n : ℝ) / ε' := (one_le_div hε'_pos).mpr (hε'_le.trans hn_ge)
  have hlog_nε' : 0 ≤ Real.log ((n : ℝ) / ε') := Real.log_nonneg hnε'_ge1
  have harg_eq : (S : ℝ) * D * (n : ℝ) / ε' = ((S : ℝ) * D) * ((n : ℝ) / ε') := by ring
  have hlog_eq : Real.log ((S : ℝ) * D * (n : ℝ) / ε') =
      Real.log ((S : ℝ) * D) + Real.log ((n : ℝ) / ε') := by
    rw [harg_eq, Real.log_mul (by positivity) (by positivity)]
  have harg_gt1 : 1 < (S : ℝ) * D * (n : ℝ) / ε' := by
    rw [harg_eq]
    exact lt_of_lt_of_le hSD_gt1 (le_mul_of_one_le_right (by positivity) hnε'_ge1)
  have hprod_pos : 0 < (S : ℝ) * Real.log ((S : ℝ) * D * (n : ℝ) / ε') :=
    mul_pos hS_pos (Real.log_pos harg_gt1)
  have hceil : (Nat.ceil ((S : ℝ) * Real.log ((S : ℝ) * D * (n : ℝ) / ε')) : ℝ) <
      (S : ℝ) * Real.log ((S : ℝ) * D * (n : ℝ) / ε') + 1 :=
    Nat.ceil_lt_add_one hprod_pos.le
  have hS_exp : (S : ℝ) ≤ Real.exp (14 / m) := by
    have h8 : (8 : ℝ) ≤ Real.exp (2 / m) := by
      have h3_le : (3 : ℝ) ≤ 2 / m := by
        rw [le_div_iff₀ hm_pos]
        linarith
      have h2e : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have he3 : (8 : ℝ) ≤ Real.exp 3 := by
        calc
          (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2e.le 3
          _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
      exact he3.trans (Real.exp_le_exp.mpr h3_le)
    calc
      (S : ℝ) ≤ 8 * Real.exp (12 / m) := intervalConformalScale_le hδ
      _ ≤ Real.exp (2 / m) * Real.exp (12 / m) :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ = Real.exp (14 / m) := by rw [← Real.exp_add]; congr 1; ring
  have hD_exp : (D : ℝ) ≤ Real.exp (16 / m) := intervalConformalDeg_le hδ
  have hSD_exp : (S : ℝ) * D ≤ Real.exp (30 / m) := by
    calc
      (S : ℝ) * D ≤ Real.exp (14 / m) * Real.exp (16 / m) :=
          mul_le_mul hS_exp hD_exp hD_pos.le (Real.exp_pos _).le
      _ = Real.exp (30 / m) := by rw [← Real.exp_add]; congr 1; ring
  have hlog_SD : Real.log ((S : ℝ) * D) ≤ 30 / m :=
    (Real.log_le_log (by positivity) hSD_exp).trans_eq (Real.log_exp _)
  have h30_exp : 30 / m ≤ Real.exp (30 / m) := by linarith [Real.add_one_le_exp (30 / m)]
  have hB_exp : (S : ℝ) * Real.exp (30 / m) + 1 ≤ Real.exp (45 / m) := by
    have h2 : (2 : ℝ) ≤ Real.exp (1 / m) := by
      have hm1 : (2 : ℝ) ≤ 1 / m := by rw [le_div_iff₀ hm_pos]; linarith
      calc
        (2 : ℝ) ≤ 1 + 1 / m := by linarith
        _ ≤ Real.exp (1 / m) := by linarith [Real.add_one_le_exp (1 / m)]
    calc
      (S : ℝ) * Real.exp (30 / m) + 1
        ≤ Real.exp (14 / m) * Real.exp (30 / m) + 1 := by gcongr
      _ = Real.exp (44 / m) + 1 := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (44 / m) + Real.exp (44 / m) := by
          have : (1 : ℝ) ≤ Real.exp (44 / m) := Real.one_le_exp (by positivity)
          linarith
      _ = 2 * Real.exp (44 / m) := by ring
      _ ≤ Real.exp (1 / m) * Real.exp (44 / m) := by gcongr
      _ = Real.exp (45 / m) := by rw [← Real.exp_add]; congr 1; ring
  have hS_le_B : (S : ℝ) ≤ (S : ℝ) * Real.exp (30 / m) + 1 := by
    have : (1 : ℝ) ≤ Real.exp (30 / m) := Real.one_le_exp (by positivity)
    nlinarith
  have hcomb : (S : ℝ) * (30 / m + Real.log ((n : ℝ) / ε')) + 1 ≤
      ((S : ℝ) * Real.exp (30 / m) + 1) * (1 + Real.log ((n : ℝ) / ε')) := by
    calc
      (S : ℝ) * (30 / m + Real.log ((n : ℝ) / ε')) + 1
        = ((S : ℝ) * (30 / m) + 1) + (S : ℝ) * Real.log ((n : ℝ) / ε') := by ring
      _ ≤ ((S : ℝ) * Real.exp (30 / m) + 1) +
            ((S : ℝ) * Real.exp (30 / m) + 1) * Real.log ((n : ℝ) / ε') := by gcongr
      _ = ((S : ℝ) * Real.exp (30 / m) + 1) * (1 + Real.log ((n : ℝ) / ε')) := by ring
  calc
    (Nat.ceil ((S : ℝ) * Real.log ((S : ℝ) * D * (n : ℝ) / ε')) : ℝ)
      ≤ (S : ℝ) * Real.log ((S : ℝ) * D * (n : ℝ) / ε') + 1 := hceil.le
    _ = (S : ℝ) * (Real.log ((S : ℝ) * D) + Real.log ((n : ℝ) / ε')) + 1 := by rw [hlog_eq]
    _ ≤ (S : ℝ) * (30 / m + Real.log ((n : ℝ) / ε')) + 1 := by gcongr
    _ ≤ ((S : ℝ) * Real.exp (30 / m) + 1) * (1 + Real.log ((n : ℝ) / ε')) := hcomb
    _ ≤ Real.exp (45 / m) * (1 + Real.log ((n : ℝ) / ε')) :=
        mul_le_mul_of_nonneg_right hB_exp (by linarith)

private noncomputable def qCoeffPoly (K : ℕ) (δ : ℝ) (j : ℕ) : MvPolynomial (Fin K) ℚ :=
  ∑ i : Fin K,
    if i.val + 1 ≤ j then
      MvPolynomial.C (((intervalConformalPoly δ) ^ (i.val + 1)).coeff j) * MvPolynomial.X i
    else 0

private lemma qCoeffPoly_totalDegree_le (K : ℕ) (δ : ℝ) (j : ℕ) :
    (qCoeffPoly K δ j).totalDegree ≤ 1 := by
  classical
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  split_ifs
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
  · simp

private noncomputable def newtonPowerPoly (K : ℕ) (δ : ℝ) (k : ℕ) : MvPolynomial (Fin K) ℚ :=
  match k with
  | 0 => 0
  | k + 1 =>
      -MvPolynomial.C ((k + 1 : ℕ) : ℚ) * qCoeffPoly K δ (k + 1) -
        ∑ m ∈ (Finset.Icc 1 k).attach,
          qCoeffPoly K δ (k + 1 - m.val) * newtonPowerPoly K δ m.val
termination_by k
decreasing_by
  have hm := (Finset.mem_Icc.mp m.property).2
  omega

private lemma newtonPowerPoly_zero (K : ℕ) (δ : ℝ) : newtonPowerPoly K δ 0 = 0 := by
  unfold newtonPowerPoly
  rfl

private lemma newtonPowerPoly_succ (K : ℕ) (δ : ℝ) (k : ℕ) :
    newtonPowerPoly K δ (k + 1) =
      -MvPolynomial.C ((k + 1 : ℕ) : ℚ) * qCoeffPoly K δ (k + 1) -
        ∑ m ∈ Finset.Icc 1 k, qCoeffPoly K δ (k + 1 - m) * newtonPowerPoly K δ m := by
  conv_lhs => unfold newtonPowerPoly
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 k)
    fun m ↦ qCoeffPoly K δ (k + 1 - m) * newtonPowerPoly K δ m

private lemma newtonPowerPoly_totalDegree_le (K : ℕ) (δ : ℝ) (k : ℕ) :
    (newtonPowerPoly K δ k).totalDegree ≤ k := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [newtonPowerPoly_zero]
    | succ k =>
      rw [newtonPowerPoly_succ]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C, zero_add]
        exact (qCoeffPoly_totalDegree_le K δ (k + 1)).trans (Nat.succ_pos k)
      · refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (qCoeffPoly K δ (k + 1 - m)).totalDegree ≤ 1 :=
          qCoeffPoly_totalDegree_le K δ (k + 1 - m)
        have h2 : (newtonPowerPoly K δ m).totalDegree ≤ m := ih m (by omega)
        omega

/-- Explicit multivariate rational polynomial in the coefficients `(g.coeff 1, ..., g.coeff K)`
approximating `log g(1)` for polynomials `g` zero-free on `Complex.unitIntervalNbhd δ`. -/
noncomputable def zeroFreeApproxCoeffPoly (K : ℕ) (δ : ℝ) : MvPolynomial (Fin K) ℚ :=
  -∑ k ∈ Finset.Icc 1 K,
    MvPolynomial.C ((intervalConformalTarget δ) ^ k / (k : ℚ)) * newtonPowerPoly K δ k

/-- When truncation order is `0`, `Complex.zeroFreeApproxCoeffPoly 0 δ` vanishes. -/
@[simp]
theorem zeroFreeApproxCoeffPoly_zero (δ : ℝ) : zeroFreeApproxCoeffPoly 0 δ = 0 := by
  simp [zeroFreeApproxCoeffPoly]

/-- Explicit multivariate rational polynomial in the iterated derivatives `(g'(0), ..., g^(K)(0))`
approximating `log g(1)` for polynomials `g` zero-free on `Complex.unitIntervalNbhd δ`. -/
@[expose] noncomputable def zeroFreeApproxDerivPoly (K : ℕ) (δ : ℝ) : MvPolynomial (Fin K) ℚ :=
  MvPolynomial.aeval
    (fun i : Fin K ↦ MvPolynomial.C (((i.val + 1).factorial : ℚ)⁻¹) * MvPolynomial.X i)
    (zeroFreeApproxCoeffPoly K δ)

/-- Definitional unfolding of `Complex.zeroFreeApproxDerivPoly`. -/
lemma zeroFreeApproxDerivPoly_def (K : ℕ) (δ : ℝ) :
    zeroFreeApproxDerivPoly K δ =
      MvPolynomial.aeval
        (fun i : Fin K ↦ MvPolynomial.C (((i.val + 1).factorial : ℚ)⁻¹) * MvPolynomial.X i)
        (zeroFreeApproxCoeffPoly K δ) := rfl

/-- When truncation order is `0`, `Complex.zeroFreeApproxDerivPoly 0 δ` vanishes. -/
@[simp]
theorem zeroFreeApproxDerivPoly_zero (δ : ℝ) : zeroFreeApproxDerivPoly 0 δ = 0 := by
  simp [zeroFreeApproxDerivPoly_def]

/-- The total degree of `Complex.zeroFreeApproxCoeffPoly K δ` is at most `K`. -/
theorem zeroFreeApproxCoeffPoly_totalDegree_le (K : ℕ) (δ : ℝ) :
    (zeroFreeApproxCoeffPoly K δ).totalDegree ≤ K := by
  classical
  rw [zeroFreeApproxCoeffPoly, MvPolynomial.totalDegree_neg]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (newtonPowerPoly_totalDegree_le K δ k).trans hk.2

/-- The total degree of `Complex.zeroFreeApproxDerivPoly K δ` is at most `K`. -/
theorem zeroFreeApproxDerivPoly_totalDegree_le (K : ℕ) (δ : ℝ) :
    (zeroFreeApproxDerivPoly K δ).totalDegree ≤ K := by
  rw [zeroFreeApproxDerivPoly]
  refine (totalDegree_aeval_le_of_le_one _ (fun i ↦ ?_) _).trans
    (zeroFreeApproxCoeffPoly_totalDegree_le K δ)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]

private lemma aeval_zeroFreeApproxDerivPoly_eq {K : ℕ} {δ : ℝ} (g : ℂ[X]) :
    MvPolynomial.aeval
        (fun i : Fin K ↦ iteratedDeriv (i.val + 1) (fun z ↦ g.eval z) 0)
        (zeroFreeApproxDerivPoly K δ) =
      MvPolynomial.aeval (fun i : Fin K ↦ g.coeff (i.val + 1)) (zeroFreeApproxCoeffPoly K δ) := by
  rw [zeroFreeApproxDerivPoly]
  have hcomp : (MvPolynomial.aeval
        (fun i : Fin K ↦ iteratedDeriv (i.val + 1) (fun z ↦ g.eval z) 0)).comp
      (MvPolynomial.aeval
        (fun i : Fin K ↦ MvPolynomial.C (((i.val + 1).factorial : ℚ)⁻¹) * MvPolynomial.X i)) =
      MvPolynomial.aeval (fun i : Fin K ↦ g.coeff (i.val + 1)) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, map_mul,
      MvPolynomial.aeval_C, eq_ratCast]
    rw [Polynomial.iteratedDeriv_eval_zero]
    push_cast
    have hfac : ((i.val + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (i.val + 1).factorial_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  exact congrArg (fun φ ↦ φ (zeroFreeApproxCoeffPoly K δ)) hcomp

private lemma aeval_qCoeffPoly_eq (K : ℕ) (δ : ℝ) (g : ℂ[X]) {j : ℕ} (hj1 : 1 ≤ j)
    (hjK : j ≤ K) :
    MvPolynomial.aeval (fun i : Fin K ↦ g.coeff (i.val + 1)) (qCoeffPoly K δ j) =
      (g.comp ((intervalConformalPoly δ).map (algebraMap ℚ ℂ))).coeff j := by
  classical
  have hφ0 : ((intervalConformalPoly δ).map (algebraMap ℚ ℂ)).coeff 0 = 0 := by
    rw [Polynomial.coeff_map, intervalConformalPoly_coeff_zero, map_zero]
  rw [coeff_comp_of_coeff_zero_eq_zero _ _ hφ0 hj1, qCoeffPoly, map_sum]
  have hsum_range : ∑ i : Fin K,
      MvPolynomial.aeval (fun i : Fin K ↦ g.coeff (i.val + 1))
        (if i.val + 1 ≤ j then
          MvPolynomial.C (((intervalConformalPoly δ) ^ (i.val + 1)).coeff j) * MvPolynomial.X i
        else 0) =
      ∑ i ∈ (Finset.univ : Finset (Fin K)).filter (fun i ↦ i.val + 1 ≤ j),
        (((intervalConformalPoly δ).map (algebraMap ℚ ℂ) ^ (i.val + 1)).coeff j) *
          g.coeff (i.val + 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp [← Polynomial.map_pow, Polynomial.coeff_map, eq_ratCast]
    · simp
  rw [hsum_range]
  symm
  refine Finset.sum_bij (fun m hm ↦ ⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩)
    (fun m hm ↦ by
      rw [Finset.mem_filter]
      rw [Finset.mem_Icc] at hm
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp; omega)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      rw [Finset.mem_Icc] at hm₁ hm₂
      have := congrArg Fin.val h
      dsimp at this
      omega)
    (fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      refine ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, hi.2⟩, ?_⟩
      ext; simp)
    (fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      dsimp
      have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm.1
      rw [hsub])

private lemma aeval_newtonPowerPoly_eq (K : ℕ) (δ : ℝ) {g : ℂ[X]} (hg0 : g.eval 0 = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    MvPolynomial.aeval (fun i : Fin K ↦ g.coeff (i.val + 1)) (newtonPowerPoly K δ k) =
      ((g.comp ((intervalConformalPoly δ).map (algebraMap ℚ ℂ))).roots.map
        (fun ζ ↦ ζ⁻¹ ^ k)).sum := by
  classical
  set φ_ℂ := (intervalConformalPoly δ).map (algebraMap ℚ ℂ)
  set Q := g.comp φ_ℂ
  set s := Q.roots.map Inv.inv
  have hφ_eval0 : φ_ℂ.eval 0 = 0 := by
    rw [← show algebraMap ℚ ℂ 0 = (0 : ℂ) from map_zero _, Polynomial.eval_map_apply,
      intervalConformalPoly_eval_zero, map_zero]
  have hQ0 : Q.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, hφ_eval0, hg0]
  have hQ_prod : Q = (s.map fun α ↦ (1 : ℂ[X]) - Polynomial.C α * Polynomial.X).prod := by
    have hs := (IsAlgClosed.splits Q).eq_prod_roots_of_coeff_zero_eq_one hQ0
    simpa [s, Multiset.map_map] using hs
  have hesymm (j : ℕ) : s.esymm j = (-1 : ℂ) ^ j * Q.coeff j := by
    have hc := coeff_multiset_prod_one_sub_C_mul_X s j
    rw [← hQ_prod] at hc
    rw [hc, ← mul_assoc, ← mul_pow]
    simp
  have hmap_pow : ∀ m, (Q.roots.map fun ζ ↦ ζ⁻¹ ^ m).sum = (s.map (· ^ m)).sum := fun m ↦ by
    simp [s, Multiset.map_map]
  rw [hmap_pow k]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => omega
    | succ k =>
      set P : ℕ → ℂ := fun m ↦ (s.map (· ^ m)).sum
      have hnew := Multiset.mul_esymm_eq_sum s (k + 1)
      set S := {a ∈ Finset.antidiagonal (k + 1) | a.1 < k + 1}
      have h0mem : (0, k + 1) ∈ S := by
        simp [S, Finset.mem_antidiagonal]
      have hsplit : ∑ a ∈ S, (-1 : ℂ) ^ a.1 * s.esymm a.1 * P a.2 =
          P (k + 1) + ∑ a ∈ S.erase (0, k + 1), (-1 : ℂ) ^ a.1 * s.esymm a.1 * P a.2 := by
        rw [← Finset.add_sum_erase S _ h0mem]
        simp [P]
      have hsum_eq : ∑ a ∈ S.erase (0, k + 1), (-1 : ℂ) ^ a.1 * s.esymm a.1 * P a.2 =
          ∑ m ∈ Finset.Icc 1 k, Q.coeff (k + 1 - m) * P m := by
        symm
        refine Finset.sum_bij (fun m _ ↦ (k + 1 - m, m))
          (fun m hm ↦ by
            rw [Finset.mem_Icc] at hm
            refine Finset.mem_erase.mpr ⟨?_, ?_⟩
            · simp only [ne_eq, Prod.mk.injEq, not_and]
              intro _; omega
            · simp only [S, Finset.mem_filter, Finset.mem_antidiagonal]
              omega)
          (fun m₁ _ m₂ _ h ↦ (Prod.mk.inj h).2)
          (fun a ha ↦ by
            rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_antidiagonal] at ha
            rcases a with ⟨j, m⟩
            simp only [ne_eq, Prod.mk.injEq, not_and] at ha
            have hm1 : 1 ≤ m := by omega
            have hm_le : m ≤ k := by
              by_contra hm_gt
              have hm_eq : m = k + 1 := by omega
              have hj0 : j = 0 := by omega
              exact (ha.1 hj0) hm_eq
            refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, Prod.ext (by omega) rfl⟩)
          (fun m hm ↦ by
            rw [Finset.mem_Icc] at hm
            rw [hesymm (k + 1 - m), ← mul_assoc _ _ (Q.coeff _), ← mul_pow]
            simp)
      have hrel : -((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) =
          P (k + 1) + ∑ m ∈ Finset.Icc 1 k, Q.coeff (k + 1 - m) * P m := by
        have hmul := congrArg (fun z ↦ (-1 : ℂ) ^ (k + 2) * z) hnew
        rw [hsplit, hsum_eq, ← mul_assoc ((-1 : ℂ) ^ (k + 2)) ((-1 : ℂ) ^ (k + 2)),
          ← mul_pow] at hmul
        simp only [mul_neg, mul_one, neg_neg, one_pow, one_mul] at hmul
        rw [hesymm (k + 1)] at hmul
        have hpow : (-1 : ℂ) ^ (k + 2) * (-1 : ℂ) ^ (k + 1) = -1 := by
          rw [← pow_add, show k + 2 + (k + 1) = 2 * (k + 1) + 1 by omega, pow_add, pow_mul]
          norm_num
        calc
          -((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1)
            = ((-1 : ℂ) ^ (k + 2) * (-1 : ℂ) ^ (k + 1)) * ((k + 1 : ℕ) : ℂ) *
                Q.coeff (k + 1) := by
              rw [hpow]
              ring
          _ = (-1 : ℂ) ^ (k + 2) * (((k + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ (k + 1) *
                Q.coeff (k + 1))) := by
              ring
          _ = P (k + 1) + ∑ m ∈ Finset.Icc 1 k, Q.coeff (k + 1 - m) * P m := hmul
      have hP_eq : P (k + 1) = -((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) -
          ∑ m ∈ Finset.Icc 1 k, Q.coeff (k + 1 - m) * P m := eq_sub_of_add_eq hrel.symm
      rw [newtonPowerPoly_succ, map_sub, map_mul, map_neg, MvPolynomial.aeval_C,
        eq_ratCast, Rat.cast_natCast, aeval_qCoeffPoly_eq K δ g (Nat.succ_pos k) hkK, map_sum]
      change _ = P (k + 1)
      rw [hP_eq]
      dsimp only [Q, φ_ℂ]
      simp only [Nat.succ_eq_add_one]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [map_mul, aeval_qCoeffPoly_eq K δ g (by omega) (by omega),
        ih m (by omega) hm.1 (by omega)]

private lemma aeval_zeroFreeApproxCoeffPoly_eq_sum_logTaylor (K : ℕ) (δ : ℝ) {g : ℂ[X]}
    (hg0 : g.eval 0 = 1) :
    MvPolynomial.aeval (fun i : Fin K ↦ g.coeff (i.val + 1)) (zeroFreeApproxCoeffPoly K δ) =
      ((g.comp ((intervalConformalPoly δ).map (algebraMap ℚ ℂ))).roots.map
        fun ζ ↦ Complex.logTaylor (K + 1) (-(intervalConformalTarget δ : ℂ) / ζ)).sum := by
  classical
  set Q := g.comp ((intervalConformalPoly δ).map (algebraMap ℚ ℂ))
  set w₀ : ℚ := intervalConformalTarget δ
  rw [zeroFreeApproxCoeffPoly, map_neg, map_sum]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
      MvPolynomial.aeval (fun i : Fin K ↦ g.coeff (i.val + 1))
          (MvPolynomial.C (w₀ ^ k / (k : ℚ)) * newtonPowerPoly K δ k) =
        ((w₀ : ℂ) ^ k / (k : ℂ)) * (Q.roots.map fun ζ ↦ ζ⁻¹ ^ k).sum := by
    rw [Finset.mem_Icc] at hk
    rw [map_mul, MvPolynomial.aeval_C, eq_ratCast, aeval_newtonPowerPoly_eq K δ hg0 hk.1 hk.2]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hterm]
  have hswap : ∀ s : Multiset ℂ,
      -(∑ k ∈ Finset.Icc 1 K, ((w₀ : ℂ) ^ k / (k : ℂ)) * (s.map fun ζ ↦ ζ⁻¹ ^ k).sum) =
        (s.map fun ζ ↦ Complex.logTaylor (K + 1) (-(w₀ : ℂ) / ζ)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons ζ s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
      simp_rw [Multiset.map_cons, Multiset.sum_cons, mul_add, Finset.sum_add_distrib, neg_add]
      congr 1
      rw [Complex.logTaylor, Finset.sum_range_succ']
      simp only [Nat.cast_zero, div_zero, add_zero]
      rw [← Finset.sum_neg_distrib]
      have hIcc : Finset.Icc 1 K = (Finset.range K).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, hk⟩
          exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩
          exact ⟨Nat.succ_pos m, hm⟩
      rw [hIcc, Finset.sum_map]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [Function.Embedding.coeFn_mk]
      rw [div_eq_mul_inv (-(w₀ : ℂ)) ζ, mul_pow, neg_pow (w₀ : ℂ) (m + 1)]
      have hpow : (-1 : ℂ) ^ (m + 1 + 1) * (-1 : ℂ) ^ (m + 1) = -1 := by
        rw [← pow_add, show m + 1 + 1 + (m + 1) = 2 * (m + 1) + 1 by omega, pow_add, pow_mul]
        norm_num
      change -(↑w₀ ^ (m + 1) / ↑(m + 1) * ζ⁻¹ ^ (m + 1)) =
        (-1 : ℂ) ^ (m + 1 + 1) * ((-1 : ℂ) ^ (m + 1) * (w₀ : ℂ) ^ (m + 1) * ζ⁻¹ ^ (m + 1)) /
          ↑(m + 1)
      calc
        -(↑w₀ ^ (m + 1) / ↑(m + 1) * ζ⁻¹ ^ (m + 1))
          = ((-1 : ℂ) ^ (m + 1 + 1) * (-1 : ℂ) ^ (m + 1)) *
              (w₀ : ℂ) ^ (m + 1) * ζ⁻¹ ^ (m + 1) / ↑(m + 1) := by
            rw [hpow]; ring
        _ = _ := by ring
  exact hswap Q.roots

private lemma norm_multiset_sum_le_card_mul {s : Multiset ℂ} {f : ℂ → ℂ} {B : ℝ}
    (hf : ∀ z ∈ s, ‖f z‖ ≤ B) :
    ‖(s.map f).sum‖ ≤ (s.card : ℝ) * B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm ((s.card : ℝ) * B) B]
    exact (norm_add_le _ _).trans
      (add_le_add (hf a (Multiset.mem_cons_self a s))
        (ih fun z hz ↦ hf z (Multiset.mem_cons_of_mem hz)))

/-- If `L` is any continuous branch of `log g` on `Complex.unitIntervalNbhd δ` with `L 0 = 0`,
then `Complex.zeroFreeApproxCoeffPoly (zeroFreeApproxDeg n δ ε) δ` evaluated at the coefficients
`(g.coeff 1, ..., g.coeff K)` approximates `L 1` within additive error `ε`. -/
theorem norm_branchLog_sub_zeroFreeApproxCoeffPoly_le {n : ℕ} {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) {g : ℂ[X]} (hg_deg : g.natDegree ≤ n) (hg0 : g.eval 0 = 1)
    (hg_nz : ∀ z ∈ unitIntervalNbhd δ, g.eval z ≠ 0) {L : ℂ → ℂ}
    (hLc : ContinuousOn L (unitIntervalNbhd δ)) (hL0 : L 0 = 0)
    (hLexp : ∀ z ∈ unitIntervalNbhd δ, Complex.exp (L z) = g.eval z) :
    ‖L 1 - MvPolynomial.aeval (fun i : Fin (zeroFreeApproxDeg n δ ε) ↦ g.coeff (i.val + 1))
      (zeroFreeApproxCoeffPoly (zeroFreeApproxDeg n δ ε) δ)‖ ≤ ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hg1 : g = 1 := by
      have hc := Polynomial.eq_C_of_natDegree_le_zero hg_deg
      have hc0 : g.coeff 0 = 1 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
      rwa [hc0, map_one] at hc
    have hL1 : L 1 = 0 := by
      have hu_cont : ContinuousOn (fun t : ℝ ↦ L (t : ℂ)) (Set.Icc 0 1) :=
        hLc.comp Complex.continuous_ofReal.continuousOn fun t ht ↦
          ofReal_mem_unitIntervalNbhd hδ ht
      have hu_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L (t : ℂ)) = 1 := fun t ht ↦ by
        rw [hLexp (t : ℂ) (ofReal_mem_unitIntervalNbhd hδ ht), hg1, Polynomial.eval_one]
      simpa using eq_zero_of_continuousOn_exp_eq_one_Icc hu_cont (by simpa using hL0) hu_exp 1
        (Set.right_mem_Icc.mpr zero_le_one)
    rw [zeroFreeApproxDeg_eq_zero_left, hL1, zeroFreeApproxCoeffPoly]
    simp [hε.le]
  · set K := zeroFreeApproxDeg n δ ε
    set S := intervalConformalScale δ
    set D := intervalConformalDeg δ
    set φ := intervalConformalPoly δ
    set w₀ : ℚ := intervalConformalTarget δ
    set φ_ℂ := φ.map (algebraMap ℚ ℂ)
    set Q := g.comp φ_ℂ
    have hφ_eval0 : φ_ℂ.eval 0 = 0 := by
      rw [← show algebraMap ℚ ℂ 0 = (0 : ℂ) from map_zero _, Polynomial.eval_map_apply,
        intervalConformalPoly_eval_zero, map_zero]
    have hQ0 : Q.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, hφ_eval0, hg0]
    have hQ_ne0 : Q ≠ 0 := fun h ↦ by simp [h] at hQ0
    have hQ_prod : Q = (Q.roots.map fun ζ ↦ (1 : ℂ[X]) - Polynomial.C ζ⁻¹ * Polynomial.X).prod :=
      (IsAlgClosed.splits Q).eq_prod_roots_of_coeff_zero_eq_one hQ0
    have hroots_gt : ∀ ζ ∈ Q.roots, 1 < ‖ζ‖ := by
      intro ζ hζ
      by_contra hle
      have hw : ‖ζ‖ ≤ 1 := not_lt.mp hle
      have hmem : φ_ℂ.eval ζ ∈ unitIntervalNbhd δ := intervalConformalPoly_mapsTo hδ hw
      have hzero : Q.eval ζ = 0 := (Polynomial.mem_roots hQ_ne0).mp hζ
      rw [Polynomial.eval_comp] at hzero
      exact hg_nz _ hmem hzero
    have hw0_pos : 0 < (w₀ : ℝ) := intervalConformalTarget_pos hδ
    have hw0_lt : (w₀ : ℝ) < 1 := intervalConformalTarget_lt_one hδ
    set γ : ℝ → ℂ := fun t ↦ φ_ℂ.eval ((t * (w₀ : ℝ) : ℝ) : ℂ)
    set M : ℝ → ℂ := fun t ↦
      (Q.roots.map fun ζ ↦ Complex.log (1 - ((t * (w₀ : ℝ) : ℝ) : ℂ) / ζ)).sum
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ unitIntervalNbhd δ := by
      intro t ht
      refine intervalConformalPoly_mapsTo hδ ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ht.1 hw0_pos.le)]
      exact (mul_le_of_le_one_left hw0_pos.le ht.2).trans hw0_lt.le
    have harg_slit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ζ ∈ Q.roots,
        1 - ((t * (w₀ : ℝ) : ℝ) : ℂ) / ζ ∈ Complex.slitPlane := by
      intro t ht ζ hζ
      have hζ1 : 1 < ‖ζ‖ := hroots_gt ζ hζ
      have hnorm : ‖-(((t * (w₀ : ℝ) : ℝ) : ℂ) / ζ)‖ < 1 := by
        rw [norm_neg, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg ht.1 hw0_pos.le)]
        have hnum : t * (w₀ : ℝ) < 1 :=
          (mul_le_of_le_one_left hw0_pos.le ht.2).trans_lt hw0_lt
        exact (div_lt_one (zero_lt_one.trans hζ1)).mpr (hnum.trans hζ1)
      rw [sub_eq_add_neg]
      exact Complex.mem_slitPlane_of_norm_lt_one hnorm
    have hM_cont : ContinuousOn M (Set.Icc 0 1) := by
      have hmult (s : Multiset ℂ) : (∀ ζ ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          1 - ((t * (w₀ : ℝ) : ℝ) : ℂ) / ζ ∈ Complex.slitPlane) →
          ContinuousOn (fun t : ℝ ↦ (s.map fun ζ ↦
            Complex.log (1 - ((t * (w₀ : ℝ) : ℝ) : ℂ) / ζ)).sum) (Set.Icc 0 1) := by
        induction s using Multiset.induction_on with
        | empty => intro _; simpa using continuousOn_const
        | cons ζ s ih =>
          intro hs
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have h1 : ContinuousOn (fun t : ℝ ↦
              Complex.log (1 - ((t * (w₀ : ℝ) : ℝ) : ℂ) / ζ)) (Set.Icc 0 1) := by
            intro t ht
            exact ((continuous_const.sub ((Complex.continuous_ofReal.comp
              (continuous_id.mul continuous_const)).div_const _)).continuousWithinAt).clog
              (hs ζ (Multiset.mem_cons_self ζ s) t ht)
          exact h1.add (ih fun z hz t ht ↦ hs z (Multiset.mem_cons_of_mem hz) t ht)
      exact hmult Q.roots fun ζ hζ t ht ↦ harg_slit t ht ζ hζ
    have hγ_cont : Continuous γ :=
      φ_ℂ.continuous.comp (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))
    have hu_cont : ContinuousOn (fun t ↦ L (γ t) - M t) (Set.Icc 0 1) :=
      (hLc.comp hγ_cont.continuousOn hγ_mem).sub hM_cont
    have hγ0 : γ 0 = 0 := by
      simp [γ, hφ_eval0]
    have hM0 : M 0 = 0 := by simp [M]
    have hM_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (M t) = g.eval (γ t) := by
      intro t ht
      dsimp only [M, γ]
      rw [← Polynomial.eval_comp]
      change Complex.exp (Q.roots.map fun ζ ↦
          Complex.log (1 - ((t * (w₀ : ℝ) : ℝ) : ℂ) / ζ)).sum =
        Q.eval ((t * (w₀ : ℝ) : ℝ) : ℂ)
      have hexp_sum (s : Multiset ℂ) : (∀ ζ ∈ s, 1 - ((t * (w₀ : ℝ) : ℝ) : ℂ) / ζ ≠ 0) →
          Complex.exp (s.map fun ζ ↦ Complex.log (1 - ((t * (w₀ : ℝ) : ℝ) : ℂ) / ζ)).sum =
            (s.map fun ζ ↦ 1 - ((t * (w₀ : ℝ) : ℝ) : ℂ) / ζ).prod := by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons ζ s ih =>
          intro hs
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Complex.exp_add]
          rw [Complex.exp_log (hs ζ (Multiset.mem_cons_self ζ s)),
            ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)]
      rw [hexp_sum Q.roots fun ζ hζ ↦ Complex.slitPlane_ne_zero (harg_slit t ht ζ hζ)]
      conv_rhs => rw [hQ_prod, Polynomial.eval_multiset_prod, Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun ζ _ ↦ ?_)
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hu_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L (γ t) - M t) = 1 := by
      intro t ht
      rw [Complex.exp_sub, hLexp (γ t) (hγ_mem t ht), hM_exp t ht,
        div_self (hg_nz (γ t) (hγ_mem t ht))]
    have hu_zero := eq_zero_of_continuousOn_exp_eq_one_Icc hu_cont
      (by simp [hγ0, hM0, hL0]) hu_exp 1 (Set.right_mem_Icc.mpr zero_le_one)
    have hγ1 : γ 1 = 1 := by
      dsimp only [γ]
      rw [one_mul, ← show (algebraMap ℚ ℂ w₀) = ((w₀ : ℝ) : ℂ) by simp [eq_ratCast],
        Polynomial.eval_map_apply, intervalConformalPoly_eval_target hδ, map_one]
    have hL1_eq : L 1 = M 1 := by
      rw [← hγ1]
      exact sub_eq_zero.mp hu_zero
    have hM1 : M 1 = (Q.roots.map fun ζ ↦ Complex.log (1 - (w₀ : ℂ) / ζ)).sum := by
      dsimp only [M]
      simp [Complex.ofReal_ratCast]
    rw [hL1_eq, hM1, aeval_zeroFreeApproxCoeffPoly_eq_sum_logTaylor K δ hg0]
    have hdiff_sum :
        (Q.roots.map fun ζ ↦ Complex.log (1 - (w₀ : ℂ) / ζ)).sum -
            (Q.roots.map fun ζ ↦ Complex.logTaylor (K + 1) (-(w₀ : ℂ) / ζ)).sum =
          (Q.roots.map fun ζ ↦
            Complex.log (1 - (w₀ : ℂ) / ζ) - Complex.logTaylor (K + 1) (-(w₀ : ℂ) / ζ)).sum := by
      induction Q.roots using Multiset.induction_on with
      | empty => simp
      | cons ζ s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        rw [← ih]
        ring
    rw [hdiff_sum]
    set ε' := min ε 1
    have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
    have hε'_le : ε' ≤ ε := min_le_left _ _
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (intervalConformalScale_pos hδ)
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (intervalConformalDeg_pos hδ)
    have h1w0 : ((S : ℝ))⁻¹ ≤ 1 - (w₀ : ℝ) := one_sub_intervalConformalTarget_ge hδ
    have hroot_err : ∀ ζ ∈ Q.roots,
        ‖Complex.log (1 - (w₀ : ℂ) / ζ) - Complex.logTaylor (K + 1) (-(w₀ : ℂ) / ζ)‖ ≤
          ε' / ((D : ℝ) * (n : ℝ)) := by
      intro ζ hζ
      have hζ1 : 1 < ‖ζ‖ := hroots_gt ζ hζ
      have hnorm_z : ‖-(w₀ : ℂ) / ζ‖ ≤ (w₀ : ℝ) := by
        rw [norm_div, norm_neg, Complex.norm_ratCast, abs_of_pos hw0_pos]
        exact div_le_self hw0_pos.le hζ1.le
      have hz_lt1 : ‖-(w₀ : ℂ) / ζ‖ < 1 := hnorm_z.trans_lt hw0_lt
      have htaylor := Complex.norm_log_sub_logTaylor_le K hz_lt1
      have hinv : (1 - ‖-(w₀ : ℂ) / ζ‖)⁻¹ ≤ (S : ℝ) := by
        have h1z : (S : ℝ)⁻¹ ≤ 1 - ‖-(w₀ : ℂ) / ζ‖ := by linarith
        simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hS_pos) h1z
      have hpow : ‖-(w₀ : ℂ) / ζ‖ ^ (K + 1) ≤ (w₀ : ℝ) ^ K := by
        calc
          ‖-(w₀ : ℂ) / ζ‖ ^ (K + 1)
            ≤ (w₀ : ℝ) ^ (K + 1) := pow_le_pow_left₀ (norm_nonneg _) hnorm_z _
          _ = (w₀ : ℝ) ^ K * (w₀ : ℝ) := pow_succ _ _
          _ ≤ (w₀ : ℝ) ^ K * 1 := mul_le_mul_of_nonneg_left hw0_lt.le (pow_nonneg hw0_pos.le _)
          _ = (w₀ : ℝ) ^ K := mul_one _
      have hw0_exp : (w₀ : ℝ) ≤ Real.exp (-(S : ℝ)⁻¹) := by
        have := Real.add_one_le_exp (-(S : ℝ)⁻¹)
        linarith
      have hK_ge : (S : ℝ) * Real.log ((S : ℝ) * D * n / ε') ≤ K := by
        rw [show K = Nat.ceil ((S : ℝ) * Real.log ((S : ℝ) * D * n / ε')) from
          zeroFreeApproxDeg_pos_eq hn hδ hε]
        exact Nat.le_ceil _
      have hKS : Real.log ((S : ℝ) * D * n / ε') ≤ (K : ℝ) / (S : ℝ) := by
        rwa [le_div_iff₀ hS_pos, mul_comm]
      have hw0_pow : (w₀ : ℝ) ^ K ≤ ε' / ((S : ℝ) * D * n) := by
        have harg_pos : 0 < (S : ℝ) * D * n / ε' := by positivity
        calc
          (w₀ : ℝ) ^ K ≤ (Real.exp (-(S : ℝ)⁻¹)) ^ K := pow_le_pow_left₀ hw0_pos.le hw0_exp K
          _ = Real.exp (-((K : ℝ) / (S : ℝ))) := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
          _ ≤ Real.exp (-Real.log ((S : ℝ) * D * n / ε')) :=
              Real.exp_le_exp.mpr (neg_le_neg hKS)
          _ = ε' / ((S : ℝ) * D * n) := by
              rw [Real.exp_neg, Real.exp_log harg_pos, inv_div]
      have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K]
      rw [show (1 : ℂ) - (w₀ : ℂ) / ζ = 1 + -(w₀ : ℂ) / ζ by ring]
      calc
        ‖Complex.log (1 + -(w₀ : ℂ) / ζ) - Complex.logTaylor (K + 1) (-(w₀ : ℂ) / ζ)‖
          ≤ ‖-(w₀ : ℂ) / ζ‖ ^ (K + 1) * (1 - ‖-(w₀ : ℂ) / ζ‖)⁻¹ / (K + 1) := htaylor
        _ ≤ ‖-(w₀ : ℂ) / ζ‖ ^ (K + 1) * (1 - ‖-(w₀ : ℂ) / ζ‖)⁻¹ :=
            div_le_self (mul_nonneg (pow_nonneg (norm_nonneg _) _)
              (inv_nonneg.mpr (by linarith))) hK1
        _ ≤ (w₀ : ℝ) ^ K * (S : ℝ) :=
            mul_le_mul hpow hinv (inv_nonneg.mpr (by linarith)) (pow_nonneg hw0_pos.le _)
        _ ≤ (ε' / ((S : ℝ) * D * n)) * (S : ℝ) := mul_le_mul_of_nonneg_right hw0_pow hS_pos.le
        _ = ε' / ((D : ℝ) * (n : ℝ)) := by
            have hS0 : (S : ℝ) ≠ 0 := hS_pos.ne'
            field_simp
    have hsum_le := norm_multiset_sum_le_card_mul hroot_err
    have hcard_le : (Q.roots.card : ℝ) ≤ (n : ℝ) * D := by
      have h1 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
      have h2 : Q.natDegree ≤ g.natDegree * φ_ℂ.natDegree := Polynomial.natDegree_comp_le
      have h3 : φ_ℂ.natDegree ≤ D := (Polynomial.natDegree_map_le).trans
        (intervalConformalPoly_natDegree_le δ)
      have h4 : Q.roots.card ≤ n * D :=
        h1.trans (h2.trans (Nat.mul_le_mul hg_deg h3))
      exact_mod_cast h4
    calc
      ‖(Q.roots.map fun ζ ↦
          Complex.log (1 - (w₀ : ℂ) / ζ) - Complex.logTaylor (K + 1) (-(w₀ : ℂ) / ζ)).sum‖
        ≤ (Q.roots.card : ℝ) * (ε' / ((D : ℝ) * (n : ℝ))) := hsum_le
      _ ≤ ((n : ℝ) * D) * (ε' / ((D : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ε' := by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hD0 : (D : ℝ) ≠ 0 := hD_pos.ne'
          field_simp
      _ ≤ ε := hε'_le

/-- Existence of a holomorphic logarithm branch `L` on `Complex.unitIntervalNbhd δ` with `L 0 = 0`,
`exp ∘ L = g`, and `‖L 1 - zeroFreeApproxCoeffPoly (...)‖ ≤ ε`. -/
theorem exists_branchLog_norm_sub_zeroFreeApproxCoeffPoly_le {n : ℕ} {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) {g : ℂ[X]} (hg_deg : g.natDegree ≤ n) (hg0 : g.eval 0 = 1)
    (hg_nz : ∀ z ∈ unitIntervalNbhd δ, g.eval z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (unitIntervalNbhd δ) ∧ L 0 = 0 ∧
      (∀ z ∈ unitIntervalNbhd δ, Complex.exp (L z) = g.eval z) ∧
      ‖L 1 - MvPolynomial.aeval (fun i : Fin (zeroFreeApproxDeg n δ ε) ↦ g.coeff (i.val + 1))
        (zeroFreeApproxCoeffPoly (zeroFreeApproxDeg n δ ε) δ)‖ ≤ ε := by
  have h0_mem : (0 : ℂ) ∈ unitIntervalNbhd δ := zero_mem_unitIntervalNbhd hδ
  have hdiff : DifferentiableOn ℂ (fun z ↦ g.eval z) (unitIntervalNbhd δ) :=
    g.differentiable.differentiableOn
  have h0_notMem : (0 : ℂ) ∉ (fun z ↦ g.eval z) '' unitIntervalNbhd δ := by
    rintro ⟨z, hz, hgz⟩
    exact hg_nz z hz hgz
  obtain ⟨L₀, hL₀_diff, hL₀_eq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    (isSimplyConnected_unitIntervalNbhd hδ) (isOpen_unitIntervalNbhd δ) hdiff h0_notMem
  set L : ℂ → ℂ := fun z ↦ L₀ z - L₀ 0
  have hL_diff : DifferentiableOn ℂ L (unitIntervalNbhd δ) := hL₀_diff.sub_const _
  have hL_exp : ∀ z ∈ unitIntervalNbhd δ, Complex.exp (L z) = g.eval z := fun z hz ↦ by
    have h0 : Complex.exp (L₀ 0) = 1 := by
      simpa [Function.comp_apply, hg0] using hL₀_eq h0_mem
    rw [Complex.exp_sub, h0, div_one]
    exact hL₀_eq hz
  refine ⟨L, hL_diff, sub_self _, hL_exp, ?_⟩
  exact norm_branchLog_sub_zeroFreeApproxCoeffPoly_le hδ hε hg_deg hg0 hg_nz
    hL_diff.continuousOn (sub_self _) hL_exp

/-- Derivative-variable version of `Complex.norm_branchLog_sub_zeroFreeApproxCoeffPoly_le`. -/
theorem norm_branchLog_sub_zeroFreeApproxDerivPoly_le {n : ℕ} {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) {g : ℂ[X]} (hg_deg : g.natDegree ≤ n) (hg0 : g.eval 0 = 1)
    (hg_nz : ∀ z ∈ unitIntervalNbhd δ, g.eval z ≠ 0) {L : ℂ → ℂ}
    (hLc : ContinuousOn L (unitIntervalNbhd δ)) (hL0 : L 0 = 0)
    (hLexp : ∀ z ∈ unitIntervalNbhd δ, Complex.exp (L z) = g.eval z) :
    ‖L 1 - MvPolynomial.aeval
        (fun i : Fin (zeroFreeApproxDeg n δ ε) ↦
          iteratedDeriv (i.val + 1) (fun z ↦ g.eval z) 0)
        (zeroFreeApproxDerivPoly (zeroFreeApproxDeg n δ ε) δ)‖ ≤ ε := by
  rw [aeval_zeroFreeApproxDerivPoly_eq]
  exact norm_branchLog_sub_zeroFreeApproxCoeffPoly_le hδ hε hg_deg hg0 hg_nz hLc hL0 hLexp

/-- Existence of a holomorphic logarithm branch `L` and approximation by
`Complex.zeroFreeApproxDerivPoly`. -/
theorem exists_branchLog_norm_sub_zeroFreeApproxDerivPoly_le {n : ℕ} {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) {g : ℂ[X]} (hg_deg : g.natDegree ≤ n) (hg0 : g.eval 0 = 1)
    (hg_nz : ∀ z ∈ unitIntervalNbhd δ, g.eval z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (unitIntervalNbhd δ) ∧ L 0 = 0 ∧
      (∀ z ∈ unitIntervalNbhd δ, Complex.exp (L z) = g.eval z) ∧
      ‖L 1 - MvPolynomial.aeval
        (fun i : Fin (zeroFreeApproxDeg n δ ε) ↦
          iteratedDeriv (i.val + 1) (fun z ↦ g.eval z) 0)
        (zeroFreeApproxDerivPoly (zeroFreeApproxDeg n δ ε) δ)‖ ≤ ε := by
  obtain ⟨L, hLd, hL0, hLe, hnorm⟩ :=
    exists_branchLog_norm_sub_zeroFreeApproxCoeffPoly_le hδ hε hg_deg hg0 hg_nz
  refine ⟨L, hLd, hL0, hLe, ?_⟩
  rwa [aeval_zeroFreeApproxDerivPoly_eq]

/-- For any real polynomial `p : ℝ[X]` of degree at most `n` with `p(0) = 1` that is zero-free on
`Complex.unitIntervalNbhd δ`, we have `0 < p(1)` and
`Complex.zeroFreeApproxCoeffPoly (zeroFreeApproxDeg n δ ε) δ` approximates `Real.log (p.eval 1)`
within additive error `ε`. -/
theorem abs_log_sub_zeroFreeApproxCoeffPoly_le {n : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {p : ℝ[X]} (hp_deg : p.natDegree ≤ n) (hp0 : p.eval 0 = 1)
    (hp_nz : ∀ z ∈ unitIntervalNbhd δ, (p.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    0 < p.eval 1 ∧
      |Real.log (p.eval 1) - MvPolynomial.aeval
        (fun i : Fin (zeroFreeApproxDeg n δ ε) ↦ p.coeff (i.val + 1))
        (zeroFreeApproxCoeffPoly (zeroFreeApproxDeg n δ ε) δ)| ≤ ε := by
  set g := p.map (algebraMap ℝ ℂ)
  have hg_deg : g.natDegree ≤ n := Polynomial.natDegree_map_le.trans hp_deg
  have hg0 : g.eval 0 = 1 := by
    rw [← show algebraMap ℝ ℂ 0 = (0 : ℂ) from map_zero _, Polynomial.eval_map_apply, hp0,
      map_one]
  have hp_pos_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval t := by
    intro t ht
    by_contra hle
    have hnonpos : p.eval t ≤ 0 := not_lt.mp hle
    have hcont : ContinuousOn (fun s : ℝ ↦ p.eval s) (Set.Icc 0 t) := p.continuous.continuousOn
    have hmem : (0 : ℝ) ∈ Set.Icc (p.eval t) (p.eval 0) := ⟨hnonpos, by linarith⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 hcont hmem
    have hs_mem : (s : ℂ) ∈ unitIntervalNbhd δ :=
      ofReal_mem_unitIntervalNbhd hδ (Set.Icc_subset_Icc_right ht.2 hs)
    have hgs0 : g.eval (s : ℂ) = 0 := by
      dsimp only at hs0
      change (p.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) s) = 0
      rw [Polynomial.eval_map_apply, hs0, map_zero]
    exact hp_nz (s : ℂ) hs_mem hgs0
  have hp1_pos : 0 < p.eval 1 := hp_pos_Icc 1 (Set.right_mem_Icc.mpr zero_le_one)
  obtain ⟨L, hLd, hL0, hLe, hnorm⟩ :=
    exists_branchLog_norm_sub_zeroFreeApproxCoeffPoly_le hδ hε hg_deg hg0 hp_nz
  have hu_cont : ContinuousOn (fun t : ℝ ↦ L (t : ℂ) - ((Real.log (p.eval t) : ℝ) : ℂ))
      (Set.Icc 0 1) := by
    have hL_real : ContinuousOn (fun t : ℝ ↦ L (t : ℂ)) (Set.Icc 0 1) :=
      hLd.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun t ht ↦ ofReal_mem_unitIntervalNbhd hδ ht
    have hlog_real : ContinuousOn (fun t : ℝ ↦ Real.log (p.eval t)) (Set.Icc 0 1) :=
      Real.continuousOn_log.comp p.continuous.continuousOn
        fun t ht ↦ (hp_pos_Icc t ht).ne'
    exact hL_real.sub (Complex.continuous_ofReal.comp_continuousOn hlog_real)
  have hu0 : L (0 : ℝ) - ((Real.log (p.eval 0) : ℝ) : ℂ) = 0 := by
    simp [hp0, hL0]
  have hu_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Complex.exp (L (t : ℂ) - ((Real.log (p.eval t) : ℝ) : ℂ)) = 1 := by
    intro t ht
    rw [Complex.exp_sub, hLe (t : ℂ) (ofReal_mem_unitIntervalNbhd hδ ht),
      ← Complex.ofReal_exp, Real.exp_log (hp_pos_Icc t ht),
      ← show algebraMap ℝ ℂ t = (t : ℂ) from rfl, Polynomial.eval_map_apply]
    simp [(hp_pos_Icc t ht).ne']
  have hL1_real : L 1 = ((Real.log (p.eval 1) : ℝ) : ℂ) := by
    have hz := eq_zero_of_continuousOn_exp_eq_one_Icc hu_cont hu0 hu_exp 1
      (Set.right_mem_Icc.mpr zero_le_one)
    simpa [sub_eq_zero] using hz
  refine ⟨hp1_pos, ?_⟩
  set valR := MvPolynomial.aeval
    (fun i : Fin (zeroFreeApproxDeg n δ ε) ↦ p.coeff (i.val + 1))
    (zeroFreeApproxCoeffPoly (zeroFreeApproxDeg n δ ε) δ)
  have hvalC : ((valR : ℝ) : ℂ) =
      MvPolynomial.aeval (fun i : Fin (zeroFreeApproxDeg n δ ε) ↦ g.coeff (i.val + 1))
        (zeroFreeApproxCoeffPoly (zeroFreeApproxDeg n δ ε) δ) := by
    rw [ofReal_mvPolynomial_aeval]
    refine congrArg (fun f ↦ MvPolynomial.aeval f _) (funext fun i ↦ ?_)
    simp [g, Polynomial.coeff_map]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← hL1_real, hvalC]
  exact hnorm

/-- Derivative-variable specialization of `Complex.abs_log_sub_zeroFreeApproxCoeffPoly_le`. -/
theorem abs_log_sub_zeroFreeApproxDerivPoly_le {n : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {p : ℝ[X]} (hp_deg : p.natDegree ≤ n) (hp0 : p.eval 0 = 1)
    (hp_nz : ∀ z ∈ unitIntervalNbhd δ, (p.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    0 < p.eval 1 ∧
      |Real.log (p.eval 1) - MvPolynomial.aeval
        (fun i : Fin (zeroFreeApproxDeg n δ ε) ↦
          iteratedDeriv (i.val + 1) (fun x ↦ p.eval x) 0)
        (zeroFreeApproxDerivPoly (zeroFreeApproxDeg n δ ε) δ)| ≤ ε := by
  obtain ⟨hp1, hcoeff⟩ := abs_log_sub_zeroFreeApproxCoeffPoly_le hδ hε hp_deg hp0 hp_nz
  refine ⟨hp1, ?_⟩
  have hcomp :
      MvPolynomial.aeval
          (fun i : Fin (zeroFreeApproxDeg n δ ε) ↦
            iteratedDeriv (i.val + 1) (fun x ↦ p.eval x) 0)
          (zeroFreeApproxDerivPoly (zeroFreeApproxDeg n δ ε) δ) =
        MvPolynomial.aeval
          (fun i : Fin (zeroFreeApproxDeg n δ ε) ↦ p.coeff (i.val + 1))
          (zeroFreeApproxCoeffPoly (zeroFreeApproxDeg n δ ε) δ) := by
    rw [zeroFreeApproxDerivPoly]
    have hhom : (MvPolynomial.aeval
          (fun i : Fin (zeroFreeApproxDeg n δ ε) ↦
            iteratedDeriv (i.val + 1) (fun x ↦ p.eval x) 0)).comp
        (MvPolynomial.aeval
          (fun i : Fin (zeroFreeApproxDeg n δ ε) ↦
            MvPolynomial.C (((i.val + 1).factorial : ℚ)⁻¹) * MvPolynomial.X i)) =
        MvPolynomial.aeval
          (fun i : Fin (zeroFreeApproxDeg n δ ε) ↦ p.coeff (i.val + 1)) := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, map_mul,
        MvPolynomial.aeval_C, eq_ratCast]
      rw [Polynomial.iteratedDeriv_eval_zero]
      push_cast
      have hfac : ((i.val + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (i.val + 1).factorial_ne_zero
      rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
    exact congrArg (fun φ ↦ φ (zeroFreeApproxCoeffPoly (zeroFreeApproxDeg n δ ε) δ)) hhom
  rwa [hcomp]

/-- Positive domain-authentic witness: the quadratic polynomial `(1 - X / 3)^2` has degree `2`,
normalized constant term `1`, is zero-free on `Complex.unitIntervalNbhd 1` (since `‖z‖ ≤ 2 < 3`
there), and its logarithm `log (4 / 9)` is approximated to any tolerance `ε > 0` by
`Complex.zeroFreeApproxCoeffPoly`. -/
theorem zeroFreeApprox_quadratic_witness {ε : ℝ} (hε : 0 < ε) :
    let p : ℝ[X] := (1 - Polynomial.C (1 / 3 : ℝ) * Polynomial.X) ^ 2
    p.natDegree ≤ 2 ∧ p.eval 0 = 1 ∧
      (∀ z ∈ unitIntervalNbhd 1, (p.map (algebraMap ℝ ℂ)).eval z ≠ 0) ∧
      |Real.log (4 / 9 : ℝ) - MvPolynomial.aeval
        (fun i : Fin (zeroFreeApproxDeg 2 1 ε) ↦ p.coeff (i.val + 1))
        (zeroFreeApproxCoeffPoly (zeroFreeApproxDeg 2 1 ε) 1)| ≤ ε := by
  intro p
  have hp_deg : p.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have h1 : (1 - Polynomial.C (1 / 3 : ℝ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    exact (Nat.mul_le_mul_left 2 h1).trans (by norm_num)
  have hp0 : p.eval 0 = 1 := by simp [p]
  have hp_nz : ∀ z ∈ unitIntervalNbhd 1, (p.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    intro z hz hzero
    have hnorm : ‖z‖ ≤ 2 := by
      have := norm_le_one_add_of_infDist_unitInterval_le hz.le
      linarith
    have hmap : (p.map (algebraMap ℝ ℂ)).eval z = (1 - (1 / 3 : ℂ) * z) ^ 2 := by
      simp [p, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul]
    rw [hmap, pow_eq_zero_iff (by norm_num)] at hzero
    have hz_eq : (1 / 3 : ℂ) * z = 1 := (sub_eq_zero.mp hzero).symm
    have hnorm_eq := congrArg norm hz_eq
    rw [norm_mul, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num, norm_one] at hnorm_eq
    linarith
  have hp1 : p.eval 1 = 4 / 9 := by
    dsimp [p]
    norm_num
  have hmain := abs_log_sub_zeroFreeApproxCoeffPoly_le zero_lt_one hε hp_deg hp0 hp_nz
  rw [hp1] at hmain
  exact ⟨hp_deg, hp0, hp_nz, hmain.2⟩

/-- Sharpness witness: without a complex zero-free neighborhood of `[0, 1]`, no `K`-variable
polynomial in the first `K` coefficients can uniformly approximate `log p(1)` across polynomials
that are strictly positive on `[0, 1]`: `p₁ = 1` and `p₂ = 1 + 2 * X^(K + 1)` share all Taylor
coefficients through order `K` while `|log(p₂ 1) - log(p₁ 1)| = log 3 > 1`. -/
theorem exists_not_zeroFreeApprox_without_zeroFree (K : ℕ) (Q : MvPolynomial (Fin K) ℝ) :
    ∃ p₁ p₂ : ℝ[X],
      p₁.natDegree ≤ K + 1 ∧ p₂.natDegree ≤ K + 1 ∧
      p₁.eval 0 = 1 ∧ p₂.eval 0 = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < p₁.eval t ∧ 0 < p₂.eval t) ∧
      (∀ i : Fin K, p₁.coeff (i.val + 1) = p₂.coeff (i.val + 1)) ∧
      ((1 / 2 : ℝ) < |Real.log (p₁.eval 1) -
          MvPolynomial.aeval (fun i : Fin K ↦ p₁.coeff (i.val + 1)) Q| ∨
        (1 / 2 : ℝ) < |Real.log (p₂.eval 1) -
          MvPolynomial.aeval (fun i : Fin K ↦ p₂.coeff (i.val + 1)) Q|) := by
  let p₁ : ℝ[X] := 1
  let p₂ : ℝ[X] := 1 + Polynomial.C 2 * Polynomial.X ^ (K + 1)
  refine ⟨p₁, p₂, ?_, ?_, by simp [p₁], by simp [p₂], ?_, ?_, ?_⟩
  · simp [p₁]
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
  · intro t ht
    refine ⟨by simp [p₁], ?_⟩
    have hpow : 0 ≤ t ^ (K + 1) := pow_nonneg ht.1 _
    dsimp [p₂]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    linarith
  · intro i
    have hne : i.val ≠ K := i.isLt.ne
    simp [p₁, p₂, hne]
  · set v := MvPolynomial.aeval (fun i : Fin K ↦ p₁.coeff (i.val + 1)) Q
    have hv2 : MvPolynomial.aeval (fun i : Fin K ↦ p₂.coeff (i.val + 1)) Q = v := by
      refine congrArg (fun f ↦ MvPolynomial.aeval f Q) (funext fun i ↦ ?_)
      have hne : i.val ≠ K := i.isLt.ne
      simp [p₁, p₂, hne]
    have hp1_1 : p₁.eval 1 = 1 := by simp [p₁]
    have hp2_1 : p₂.eval 1 = 3 := by
      dsimp [p₂]
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
      norm_num
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    rw [hv2, hp1_1, hp2_1, Real.log_one]
    by_contra hnot
    push Not at hnot
    have htri : |Real.log 3 - 0| ≤ |0 - v| + |Real.log 3 - v| := by
      rw [show Real.log 3 - 0 = (Real.log 3 - v) - (0 - v) by ring]
      exact (abs_sub _ _).trans (by linarith)
    rw [sub_zero, abs_of_pos (by linarith)] at htri
    linarith [hnot.1, hnot.2]

end Complex
