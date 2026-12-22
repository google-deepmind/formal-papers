module

public import PaperLib.Analysis.SpecialFunctions.LegendreFirstKind.DegreeDerivative

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Szmytkowski Degree Derivatives for Associated Legendre Functions: `0 ≤ m ≤ p`

This module establishes Szmytkowski's closed-form formula for the degree derivative
$\left[\frac{\partial}{\partial \nu} P_\nu^m(x)\right]_{\nu = p}$ on $(1, \infty)$ for all
integer degrees and orders $0 \le m \le p$, together with the simplified single-sum specializations
at $m = 0$ and $m = p$.

## Main declarations

* `Real.deriv_assocLegendreFirst_degree_natCast_zero`: degree derivative at order $m = 0$ for any
  degree $p \in \mathbb{N}$ on $(1, \infty)$.
* `Real.deriv_assocLegendreFirst_degree_natCast_of_le`: Szmytkowski's general formula for
  $0 \le m \le p$ on $(1, \infty)$.
* `Real.deriv_assocLegendreFirst_degree_natCast_self`: specialization at $m = p$ on $(1, \infty)$
  involving `Real.eulerMascheroniConstant`.

## References

* Howard S. Cohl, *Fourier expansions for a logarithmic fundamental solution of the polyharmonic
  equation*, arXiv:1202.1811 (2012) (source licensed under CC-PDDC).
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Real Topology

namespace Real

/-! ### 1. Helpers and the Order-`0` Case `m = 0` -/

private def szmytkowskiRhsZero (p : ℕ) (x : ℝ) : ℝ :=
  assocLegendreFirst (p : ℝ) 0 x * Real.log ((x + 1) / 2) +
    2 * (Real.digamma (2 * p + 1) - Real.digamma (p + 1)) * assocLegendreFirst (p : ℝ) 0 x +
    2 * (-1 : ℝ) ^ p *
      ∑ k ∈ range p, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
        (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) 0 x

private lemma deriv_assocLegendreFirst_degree_shift (ν₀ μ : ℝ) (c : ℝ) {x : ℝ} (hx : 1 < x) :
    deriv (fun ν : ℝ ↦ assocLegendreFirst (ν + c) μ x) ν₀ =
      deriv (fun ν : ℝ ↦ assocLegendreFirst ν μ x) (ν₀ + c) := by
  have hd : HasDerivAt (fun ν : ℝ ↦ assocLegendreFirst ν μ x)
      (deriv (fun ν : ℝ ↦ assocLegendreFirst ν μ x) (ν₀ + c)) (ν₀ + c) :=
    ((contDiff_assocLegendreFirst_degree μ hx).differentiable (by simp) _).hasDerivAt
  have hcomp : HasDerivAt (fun ν : ℝ ↦ assocLegendreFirst (ν + c) μ x)
      (deriv (fun ν : ℝ ↦ assocLegendreFirst ν μ x) (ν₀ + c)) ν₀ := by
    simpa [Function.comp_def] using hd.comp ν₀ ((hasDerivAt_id ν₀).add_const c)
  exact hcomp.deriv

private lemma deriv_three_term_assocLegendreFirst_zero (p : ℕ) {x : ℝ} (hx : 1 < x) :
    ((p : ℝ) + 1) * deriv (fun ν : ℝ ↦ assocLegendreFirst ν 0 x) ((p + 1 : ℕ) : ℝ) -
        (2 * (p : ℝ) + 1) * x * deriv (fun ν : ℝ ↦ assocLegendreFirst ν 0 x) (p : ℝ) +
        (p : ℝ) * deriv (fun ν : ℝ ↦ assocLegendreFirst ν 0 x) ((p : ℝ) - 1) +
      assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x -
      2 * x * assocLegendreFirst (p : ℝ) 0 x +
      assocLegendreFirst ((p : ℝ) - 1) 0 x = 0 := by
  have hdP (c : ℝ) : HasDerivAt (fun ν : ℝ ↦ assocLegendreFirst (ν + c) 0 x)
      (deriv (fun ν : ℝ ↦ assocLegendreFirst ν 0 x) ((p : ℝ) + c)) (p : ℝ) := by
    have hd := ((contDiff_assocLegendreFirst_degree 0 hx).differentiable (by simp)
      ((p : ℝ) + c)).hasDerivAt
    simpa [Function.comp_def] using hd.comp (p : ℝ) ((hasDerivAt_id (p : ℝ)).add_const c)
  have hd1 := ((hasDerivAt_id (p : ℝ)).add_const 1).mul (hdP 1)
  have hd2 := (((hasDerivAt_id (p : ℝ)).const_mul 2 |>.add_const 1).mul_const x).mul (hdP 0)
  have hd3 := (hasDerivAt_id (p : ℝ)).mul (by simpa [sub_eq_add_neg] using hdP (-1))
  have hdF := (hd1.sub hd2).add hd3
  have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
      (1 * ((p : ℝ) + 1).assocLegendreFirst 0 x +
          ((p : ℝ) + 1) * deriv (fun ν : ℝ ↦ ν.assocLegendreFirst 0 x) ((p : ℝ) + 1) -
        (2 * 1 * x * ((p : ℝ) + 0).assocLegendreFirst 0 x +
          (2 * (p : ℝ) + 1) * x * deriv (fun ν : ℝ ↦ ν.assocLegendreFirst 0 x) ((p : ℝ) + 0)) +
        (1 * ((p : ℝ) + -1).assocLegendreFirst 0 x +
          (p : ℝ) * deriv (fun ν ↦ ν.assocLegendreFirst 0 x) ((p : ℝ) + -1))) (p : ℝ) := by
    refine hdF.congr_of_eventuallyEq (Eventually.of_forall fun ν ↦ ?_)
    have hrec := three_term_assocLegendreFirst ν 0 hx
    simp only [sub_zero, add_zero] at hrec
    simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, id_eq, add_zero, sub_eq_add_neg] at hrec ⊢
    exact hrec.symm
  have hd := hd0.unique (hasDerivAt_const (p : ℝ) 0)
  simp only [one_mul, add_zero, sub_eq_add_neg] at hd
  push_cast at hd ⊢
  linear_combination hd

private lemma digamma_double_sub_succ_step (p : ℕ) :
    (Real.digamma (2 * (p + 1 : ℕ) + 1) - Real.digamma ((p + 1 : ℕ) + 1)) -
        (Real.digamma (2 * p + 1) - Real.digamma (p + 1)) =
      1 / (2 * (p : ℝ) + 1) - 1 / (2 * (p : ℝ) + 2) := by
  have hp1 : ∀ m : ℕ, (2 * (p : ℝ) + 1) ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) p]
  have hp2 : ∀ m : ℕ, (2 * (p : ℝ) + 2) ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) p]
  have hp3 : ∀ m : ℕ, ((p : ℝ) + 1) ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) p]
  rw [show (2 * (p + 1 : ℕ) + 1 : ℝ) = (2 * (p : ℝ) + 2) + 1 by push_cast; ring,
    Real.digamma_apply_add_one hp2,
    show (2 * (p : ℝ) + 2) = (2 * (p : ℝ) + 1) + 1 by ring,
    Real.digamma_apply_add_one hp1,
    show ((p + 1 : ℕ) + 1 : ℝ) = ((p : ℝ) + 1) + 1 by push_cast; ring,
    Real.digamma_apply_add_one hp3]
  have hp1_ne : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
  have hp2_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hp1_ne, hp2_ne]
  ring

private lemma x_mul_assocLegendreFirst_zero (k : ℕ) {x : ℝ} (hx : 1 < x) :
    (2 * (k : ℝ) + 1) * x * assocLegendreFirst (k : ℝ) 0 x =
      ((k : ℝ) + 1) * assocLegendreFirst ((k + 1 : ℕ) : ℝ) 0 x +
        (k : ℝ) * assocLegendreFirst ((k - 1 : ℕ) : ℝ) 0 x := by
  cases k with
  | zero =>
    have hrec := three_term_assocLegendreFirst 0 0 hx
    simp only [sub_zero, add_zero, zero_add, mul_zero, zero_mul] at hrec
    push_cast
    linear_combination -hrec
  | succ k =>
    have hrec := three_term_assocLegendreFirst ((k + 1 : ℕ) : ℝ) 0 hx
    simp only [sub_zero, add_zero] at hrec
    rw [Nat.add_sub_cancel,
      show (((k + 1 : ℕ) : ℝ) + 1) = ((k + 1 + 1 : ℕ) : ℝ) by push_cast; ring]
    rw [show (((k + 1 : ℕ) : ℝ) + 1) = ((k + 1 + 1 : ℕ) : ℝ) by push_cast; ring,
      show (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) by push_cast; ring] at hrec
    linear_combination -hrec

private lemma szmytkowski_zero_sum_step (p : ℕ) (hp : 1 ≤ p) {x : ℝ} (hx : 1 < x) :
    (2 * (p : ℝ) + 1) * x *
        (2 * (-1 : ℝ) ^ p * ∑ k ∈ range p, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
          (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) 0 x) -
      (p : ℝ) *
        (2 * (-1 : ℝ) ^ (p - 1) * ∑ k ∈ range (p - 1), (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
          ((((p - 1 : ℕ) : ℝ) - k) * (((p - 1 : ℕ) : ℝ) + k + 1)) *
            assocLegendreFirst (k : ℝ) 0 x) +
      2 / ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1)) *
        assocLegendreFirst ((p - 1 : ℕ) : ℝ) 0 x =
      ((p : ℝ) + 1) *
        (2 * (-1 : ℝ) ^ (p + 1) * ∑ k ∈ range (p + 1), (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
          ((((p + 1 : ℕ) : ℝ) - k) * (((p + 1 : ℕ) : ℝ) + k + 1)) *
            assocLegendreFirst (k : ℝ) 0 x) := by
  let P : ℕ → ℝ := fun k ↦ assocLegendreFirst (k : ℝ) 0 x
  have hxP : ∀ k : ℕ, (2 * (k : ℝ) + 1) * (x * P k) =
      ((k : ℝ) + 1) * P (k + 1) + (k : ℝ) * P (k - 1) := fun k ↦ by
    have h := x_mul_assocLegendreFirst_zero k hx
    dsimp [P]
    linear_combination h
  have h1 :
      (2 * (p : ℝ) + 1) * x *
          (2 * (-1 : ℝ) ^ p * ∑ k ∈ range p, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P k) =
        2 * (-1 : ℝ) ^ p * (2 * (p : ℝ) + 1) *
          (∑ k ∈ range p, (-1 : ℝ) ^ k * ((k : ℝ) + 1) /
              (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P (k + 1) +
            ∑ k ∈ range p, (-1 : ℝ) ^ k * (k : ℝ) /
              (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P (k - 1)) := by
    rw [← sum_add_distrib, ← mul_assoc, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hxk := hxP k
    calc (2 * (p : ℝ) + 1) * x * (2 * (-1 : ℝ) ^ p) *
          ((-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P k)
        = 2 * (-1 : ℝ) ^ p * (2 * (p : ℝ) + 1) *
            ((-1 : ℝ) ^ k / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
              ((2 * (k : ℝ) + 1) * (x * P k))) := by ring
      _ = 2 * (-1 : ℝ) ^ p * (2 * (p : ℝ) + 1) *
            ((-1 : ℝ) ^ k / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
              (((k : ℝ) + 1) * P (k + 1) + (k : ℝ) * P (k - 1))) := by rw [hxk]
      _ = 2 * (-1 : ℝ) ^ p * (2 * (p : ℝ) + 1) *
            ((-1 : ℝ) ^ k * ((k : ℝ) + 1) / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P (k + 1) +
              (-1 : ℝ) ^ k * (k : ℝ) / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P (k - 1)) := by
            ring
  let a : ℕ → ℝ := fun j ↦
    if 1 ≤ j ∧ j ≤ p then
      -(2 * (p : ℝ) + 1) * (j : ℝ) / (((p : ℝ) - j + 1) * ((p : ℝ) + j))
    else 0
  let b : ℕ → ℝ := fun j ↦
    if j + 1 < p then
      -(2 * (p : ℝ) + 1) * ((j : ℝ) + 1) / (((p : ℝ) - j - 1) * ((p : ℝ) + j + 2))
    else 0
  let c : ℕ → ℝ := fun j ↦
    if j < p - 1 then
      (p : ℝ) * (2 * (j : ℝ) + 1) / (((p : ℝ) - j - 1) * ((p : ℝ) + j))
    else 0
  let e : ℕ → ℝ := fun j ↦
    if j = p - 1 then -1 / ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1)) else 0
  let t : ℕ → ℝ := fun j ↦
    -((p : ℝ) + 1) * (2 * (j : ℝ) + 1) / (((p : ℝ) + 1 - j) * ((p : ℝ) + j + 2))
  have hsumA :
      ∑ k ∈ range p, (-1 : ℝ) ^ k * ((k : ℝ) + 1) /
          (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P (k + 1) =
        (∑ j ∈ range (p + 1), a j * ((-1 : ℝ) ^ j * P j)) / (2 * (p : ℝ) + 1) := by
    have hshift :
        ∑ k ∈ range p, (-1 : ℝ) ^ k * ((k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P (k + 1) =
          ∑ j ∈ Ico 1 (p + 1), (-1 : ℝ) ^ (j - 1) * (j : ℝ) /
            (((p : ℝ) - (j - 1 : ℕ)) * ((p : ℝ) + (j - 1 : ℕ) + 1)) * P j := by
      refine sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk; rw [mem_Ico]; omega
      · intro k1 _ k2 _ h; omega
      · intro j hj; rw [mem_Ico] at hj; refine ⟨j - 1, mem_range.mpr (by omega), by omega⟩
      · intro k _; simp
    rw [hshift]
    rw [← sum_erase_add (range (p + 1)) (fun j ↦ a j * ((-1 : ℝ) ^ j * P j))
      (mem_range.mpr (Nat.succ_pos p))]
    have ha0 : a 0 = 0 := by simp [a]
    rw [ha0, zero_mul, add_zero, sum_div]
    have heq : (range (p + 1)).erase 0 = Ico 1 (p + 1) := by
      ext j; simp only [mem_erase, mem_range, mem_Ico]; omega
    rw [heq]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_Ico] at hj
    have hj1 : 1 ≤ j := hj.1
    have hjp : j ≤ p := Nat.lt_succ_iff.mp hj.2
    have hjpR : (j : ℝ) ≤ p := by exact_mod_cast hjp
    have hp2_ne : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
    have hd1 : (p : ℝ) - ((j : ℝ) - 1) ≠ 0 := by linarith
    have hd2 : (p : ℝ) + ((j : ℝ) - 1) + 1 ≠ 0 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      positivity
    have hd3 : (p : ℝ) - j + 1 ≠ 0 := by linarith
    have hd4 : (p : ℝ) + j ≠ 0 := by positivity
    have hpow : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ (j - 1)) := by
      cases j with
      | zero => omega
      | succ k => simp [pow_succ]
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
    simp only [a, hj1, hjp, and_self, ↓reduceIte]
    rw [hpow, hcast]
    field_simp [hp2_ne, hd1, hd2, hd3, hd4]
    ring
  have hsumB :
      ∑ k ∈ range p, (-1 : ℝ) ^ k * (k : ℝ) /
          (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P (k - 1) =
        (∑ j ∈ range (p + 1), b j * ((-1 : ℝ) ^ j * P j)) / (2 * (p : ℝ) + 1) := by
    have h0 : ∑ k ∈ range p, (-1 : ℝ) ^ k * (k : ℝ) /
          (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P (k - 1) =
        ∑ k ∈ Ico 1 p, (-1 : ℝ) ^ k * (k : ℝ) /
          (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P (k - 1) := by
      rw [← sum_erase_add (range p) (fun k ↦ (-1 : ℝ) ^ k * (k : ℝ) /
          (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P (k - 1)) (mem_range.mpr hp)]
      have hzero : (-1 : ℝ) ^ 0 * ((0 : ℕ) : ℝ) /
          (((p : ℝ) - (0 : ℕ)) * ((p : ℝ) + (0 : ℕ) + 1)) * P (0 - 1) = 0 := by simp
      rw [hzero, add_zero]
      congr 1; ext k; simp only [mem_erase, mem_range, mem_Ico]; omega
    have hshift :
        ∑ k ∈ Ico 1 p, (-1 : ℝ) ^ k * (k : ℝ) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P (k - 1) =
          ∑ j ∈ range (p - 1), (-1 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) /
            (((p : ℝ) - (j + 1 : ℕ)) * ((p : ℝ) + (j + 1 : ℕ) + 1)) * P j := by
      refine sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
      · intro k1 hk1 k2 hk2 h; rw [mem_Ico] at hk1 hk2; omega
      · intro j hj; rw [mem_range] at hj; refine ⟨j + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [mem_Ico] at hk
        rw [Nat.sub_add_cancel hk.1, Nat.cast_sub hk.1, Nat.cast_one]
        ring
    rw [h0, hshift, sum_div]
    conv_rhs =>
      rw [range_eq_Ico,
        ← sum_Ico_consecutive (f := fun j ↦ b j * ((-1 : ℝ) ^ j * P j) / (2 * (p : ℝ) + 1))
          (by omega : 0 ≤ p - 1) (by omega : p - 1 ≤ p + 1)]
    have htail : ∑ j ∈ Ico (p - 1) (p + 1),
        b j * ((-1 : ℝ) ^ j * P j) / (2 * (p : ℝ) + 1) = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      rw [mem_Ico] at hj
      have hnot : ¬ j + 1 < p := by omega
      simp [b, hnot]
    rw [htail, add_zero, ← range_eq_Ico]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    have hjlt : j + 1 < p := by omega
    have hjR : (j : ℝ) + 1 < p := by exact_mod_cast hjlt
    have hp2_ne : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
    have hd1 : (p : ℝ) - ((j : ℝ) + 1) ≠ 0 := by linarith
    have hd2 : (p : ℝ) + ((j : ℝ) + 1) + 1 ≠ 0 := by positivity
    have hd3 : (p : ℝ) - j - 1 ≠ 0 := by linarith
    have hd4 : (p : ℝ) + j + 2 ≠ 0 := by positivity
    simp only [b, hjlt, ↓reduceIte]
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hp2_ne, hd1, hd2, hd3, hd4]
    ring
  have hsumC :
      -((p : ℝ) * (2 * (-1 : ℝ) ^ (p - 1) * ∑ k ∈ range (p - 1),
          (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            ((((p - 1 : ℕ) : ℝ) - k) * (((p - 1 : ℕ) : ℝ) + k + 1)) * P k)) =
        2 * (-1 : ℝ) ^ p * ∑ j ∈ range (p + 1), c j * ((-1 : ℝ) ^ j * P j) := by
    have hpow : (-1 : ℝ) ^ p = -((-1 : ℝ) ^ (p - 1)) := by
      cases p with
      | zero => omega
      | succ q => simp [pow_succ]
    rw [mul_sum, mul_sum, ← Finset.sum_neg_distrib]
    conv_rhs =>
      rw [mul_sum, range_eq_Ico,
        ← sum_Ico_consecutive (f := fun j ↦ 2 * (-1 : ℝ) ^ p * (c j * ((-1 : ℝ) ^ j * P j)))
          (by omega : 0 ≤ p - 1) (by omega : p - 1 ≤ p + 1)]
    have htail : ∑ j ∈ Ico (p - 1) (p + 1),
        2 * (-1 : ℝ) ^ p * (c j * ((-1 : ℝ) ^ j * P j)) = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      rw [mem_Ico] at hj
      have hnot : ¬ j < p - 1 := by omega
      simp [c, hnot]
    rw [htail, add_zero, ← range_eq_Ico]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    simp only [c, hj, ↓reduceIte]
    rw [hpow, Nat.cast_sub hp, Nat.cast_one]
    ring
  have hsumE :
      2 / ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1)) * P (p - 1) =
        2 * (-1 : ℝ) ^ p * ∑ j ∈ range (p + 1), e j * ((-1 : ℝ) ^ j * P j) := by
    rw [sum_eq_single (p - 1)]
    · have hpow : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (p - 1) = -1 := by
        cases p with
        | zero => omega
        | succ q =>
          simp only [Nat.add_sub_cancel, pow_succ]
          calc (-1 : ℝ) ^ q * -1 * (-1) ^ q = -((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) := by ring
            _ = -(((-1 : ℝ) ^ q) ^ 2) := by ring
            _ = -1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      simp only [e, ↓reduceIte]
      rw [mul_assoc, mul_left_comm ((-1 : ℝ) ^ p), ← mul_assoc ((-1 : ℝ) ^ p), hpow]
      ring
    · intro j _ hj; simp [e, hj]
    · intro hmem; exfalso; exact hmem (mem_range.mpr (by omega))
  have hsumT :
      ((p : ℝ) + 1) * (2 * (-1 : ℝ) ^ (p + 1) * ∑ k ∈ range (p + 1),
          (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            ((((p + 1 : ℕ) : ℝ) - k) * (((p + 1 : ℕ) : ℝ) + k + 1)) * P k) =
        2 * (-1 : ℝ) ^ p * ∑ j ∈ range (p + 1), t j * ((-1 : ℝ) ^ j * P j) := by
    rw [← mul_assoc, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [t]
    rw [pow_succ (-1 : ℝ) p, Nat.cast_add, Nat.cast_one]
    ring
  have hcoeff : ∀ j ∈ range (p + 1), a j + b j + c j + e j = t j := by
    intro j hj
    rw [mem_range] at hj
    by_cases hjp : j = p
    · subst hjp
      have ha : a j = -(2 * (j : ℝ) + 1) * (j : ℝ) / (2 * (j : ℝ)) := by
        simp only [a, hp, le_refl, and_self, ↓reduceIte]; ring
      have hb : b j = 0 := by dsimp only [b]; split_ifs <;> [omega; rfl]
      have hc : c j = 0 := by dsimp only [c]; split_ifs <;> [omega; rfl]
      have he : e j = 0 := by dsimp only [e]; split_ifs <;> [omega; rfl]
      have ht : t j = -((j : ℝ) + 1) * (2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2) := by
        simp only [t]; ring
      rw [ha, hb, hc, he, ht]
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hj_ne, hj1_ne]; ring
    · by_cases hjpm1 : j = p - 1
      · subst hjpm1
        have ha : a (p - 1) =
            if 1 ≤ p - 1 then -(2 * (p : ℝ) + 1) * ((p : ℝ) - 1) / (2 * (2 * (p : ℝ) - 1))
            else 0 := by
          split_ifs with h1
          · simp only [a, h1, (by omega : p - 1 ≤ p), and_self, ↓reduceIte, Nat.cast_sub hp,
              Nat.cast_one]; ring
          · simp [a, h1]
        have ha' : a (p - 1) = -(2 * (p : ℝ) + 1) * ((p : ℝ) - 1) / (2 * (2 * (p : ℝ) - 1)) := by
          rw [ha]
          split_ifs with h1
          · rfl
          · have hp1 : p = 1 := by omega
            subst hp1; norm_num
        have hb : b (p - 1) = 0 := by dsimp only [b]; split_ifs <;> [omega; rfl]
        have hc : c (p - 1) = 0 := by dsimp only [c]; split_ifs <;> [omega; rfl]
        have he : e (p - 1) = -1 / ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1)) := by simp [e]
        have ht : t (p - 1) = -((p : ℝ) + 1) * (2 * (p : ℝ) - 1) / (2 * (2 * (p : ℝ) + 1)) := by
          simp only [t, Nat.cast_sub hp, Nat.cast_one]; ring
        rw [ha', hb, hc, he, ht]
        have h1 : 2 * (p : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ p := by exact_mod_cast hp
          linarith
        have h2 : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h1, h2]; ring
      · have hjlt : j < p - 1 := by omega
        have hj1lt : j + 1 < p := by omega
        have ha : a j = -(2 * (p : ℝ) + 1) * (j : ℝ) / (((p : ℝ) - j + 1) * ((p : ℝ) + j)) := by
          by_cases hj0 : j = 0
          · subst hj0; simp [a]
          · simp only [a, (by omega : 1 ≤ j), (by omega : j ≤ p), and_self, ↓reduceIte]
        have hb : b j =
            -(2 * (p : ℝ) + 1) * ((j : ℝ) + 1) / (((p : ℝ) - j - 1) * ((p : ℝ) + j + 2)) := by
          simp only [b, hj1lt, ↓reduceIte]
        have hc : c j = (p : ℝ) * (2 * (j : ℝ) + 1) / (((p : ℝ) - j - 1) * ((p : ℝ) + j)) := by
          simp only [c, hjlt, ↓reduceIte]
        have he : e j = 0 := by simp [e, hjpm1]
        rw [ha, hb, hc, he]
        dsimp only [t]
        have hj_lt_p : (j : ℝ) + 1 < p := by exact_mod_cast hj1lt
        have hd1 : (p : ℝ) - j + 1 ≠ 0 := by linarith
        have hd2 : (p : ℝ) - j - 1 ≠ 0 := by linarith
        have hd3 : (p : ℝ) + j ≠ 0 := by
          have : (1 : ℝ) ≤ p := by exact_mod_cast hp
          positivity
        have hd4 : (p : ℝ) + j + 2 ≠ 0 := by positivity
        rw [show (p : ℝ) + 1 - j = (p : ℝ) - j + 1 by ring]
        field_simp [hd1, hd2, hd3, hd4]
        ring
  have hp2_ne : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
  change (2 * (p : ℝ) + 1) * x *
        (2 * (-1 : ℝ) ^ p * ∑ k ∈ range p, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
          (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * P k) -
      (p : ℝ) *
        (2 * (-1 : ℝ) ^ (p - 1) * ∑ k ∈ range (p - 1), (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
          ((((p - 1 : ℕ) : ℝ) - k) * (((p - 1 : ℕ) : ℝ) + k + 1)) * P k) +
      2 / ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) + 1)) * P (p - 1) =
    ((p : ℝ) + 1) *
      (2 * (-1 : ℝ) ^ (p + 1) * ∑ k ∈ range (p + 1), (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
        ((((p + 1 : ℕ) : ℝ) - k) * (((p + 1 : ℕ) : ℝ) + k + 1)) * P k)
  rw [sub_eq_add_neg ((2 * (p : ℝ) + 1) * x * _), h1, hsumA, hsumB, hsumC, hsumE, hsumT]
  rw [show 2 * (-1 : ℝ) ^ p * (2 * (p : ℝ) + 1) *
      ((∑ j ∈ range (p + 1), a j * ((-1 : ℝ) ^ j * P j)) / (2 * (p : ℝ) + 1) +
        (∑ j ∈ range (p + 1), b j * ((-1 : ℝ) ^ j * P j)) / (2 * (p : ℝ) + 1)) =
    2 * (-1 : ℝ) ^ p *
      (∑ j ∈ range (p + 1), (a j + b j) * ((-1 : ℝ) ^ j * P j)) by
        rw [← add_div, mul_assoc (2 * (-1 : ℝ) ^ p), mul_div_cancel₀ _ hp2_ne, ← sum_add_distrib]
        congr 1; refine sum_congr rfl fun j _ ↦ by ring]
  rw [← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← add_mul, ← add_mul, hcoeff j hj]

/-- Szmytkowski degree derivative for order `m = 0` (`P_ν^0 = P_ν`) on `(1, ∞)`:
$$\left[\frac{\partial}{\partial \nu} P_\nu^0(x)\right]_{\nu = p} =
P_p^0(x)\log\frac{x + 1}{2} + 2\bigl[\psi(2p + 1) - \psi(p + 1)\bigr]P_p^0(x) +
2(-1)^p \sum_{k = 0}^{p - 1} (-1)^k \frac{2k + 1}{(p - k)(p + k + 1)} P_k^0(x).$$ -/
theorem deriv_assocLegendreFirst_degree_natCast_zero (p : ℕ) {x : ℝ} (hx : 1 < x) :
    deriv (fun ν : ℝ ↦ assocLegendreFirst ν 0 x) (p : ℝ) =
      assocLegendreFirst (p : ℝ) 0 x * Real.log ((x + 1) / 2) +
        2 * (Real.digamma (2 * p + 1) - Real.digamma (p + 1)) * assocLegendreFirst (p : ℝ) 0 x +
        2 * (-1 : ℝ) ^ p *
          ∑ k ∈ range p, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) 0 x := by
  change deriv (fun ν : ℝ ↦ assocLegendreFirst ν 0 x) (p : ℝ) = szmytkowskiRhsZero p x
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases p with _ | _ | p
    · have hP0 : assocLegendreFirst (0 : ℝ) 0 x = 1 := by
        simpa using assocLegendreFirst_zero_degree (0 : ℝ) hx
      simp only [szmytkowskiRhsZero, Nat.cast_zero, mul_zero, zero_add, zero_mul, sub_self,
        range_zero, sum_empty, add_zero, hP0, one_mul]
      exact deriv_assocLegendreFirst_degree_zero_zero hx
    · have hrec := deriv_three_term_assocLegendreFirst_zero 0 hx
      have h0 := ih 0 (by omega)
      simp only [szmytkowskiRhsZero, Nat.cast_zero, mul_zero, zero_add, sub_self, range_zero,
        sum_empty, add_zero] at h0
      have hP0 : assocLegendreFirst 0 0 x = 1 := by
        simpa using assocLegendreFirst_zero_degree (0 : ℝ) hx
      have hPm1 : assocLegendreFirst (-1 : ℝ) 0 x = 1 := by
        have hsym := assocLegendreFirst_neg_sub_one (0 : ℝ) 0 hx
        simpa [hP0] using hsym
      have hP1 : assocLegendreFirst 1 0 x = x := by
        have h1 := assocLegendreFirst_natCast_zero_order 1 hx
        simpa [Polynomial.legendre_one] using h1
      have hd1 : deriv (fun ν : ℝ ↦ assocLegendreFirst ν 0 x) 1 =
          x * Real.log ((x + 1) / 2) + x - 1 := by
        simp only [Nat.cast_zero, zero_add, mul_zero, zero_mul, Nat.cast_one,
          show (0 : ℝ) - 1 = -1 by ring, hP1, hP0, hPm1] at hrec
        rw [h0, hP0, one_mul] at hrec
        linear_combination hrec
      have hdig : Real.digamma (2 * (1 : ℕ) + 1) - Real.digamma ((1 : ℕ) + 1) = 1 / 2 := by
        have h2 : ∀ m : ℕ, (2 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) m]
        rw [show (2 * (1 : ℕ) + 1 : ℝ) = 2 + 1 by norm_num, Real.digamma_apply_add_one h2]
        norm_num
      simp only [szmytkowskiRhsZero, Nat.cast_one, range_one, sum_singleton, Nat.cast_zero,
        pow_zero, one_mul, mul_zero, add_zero, sub_zero, zero_add]
      rw [hP1, hP0, hd1]
      push_cast at hdig ⊢
      rw [hdig]
      ring
    · have hrec := deriv_three_term_assocLegendreFirst_zero (p + 1) hx
      have h_p1 := ih (p + 1) (by omega)
      have h_p0 := ih p (by omega)
      have hcast_m1 : ((p + 1 : ℕ) : ℝ) - 1 = (p : ℝ) := by push_cast; ring
      rw [hcast_m1, h_p1, h_p0] at hrec
      have hP_rec := three_term_assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 hx
      simp only [sub_zero, add_zero, hcast_m1] at hP_rec
      have hP_p2 : assocLegendreFirst (((p + 1 : ℕ) : ℝ) + 1) 0 x =
          assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x := by
        congr 1; push_cast; ring
      rw [hP_p2] at hP_rec
      have hlog :
          ((2 * ((p + 1 : ℕ) : ℝ) + 1) * x * assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x -
              ((p + 1 : ℕ) : ℝ) * assocLegendreFirst (p : ℝ) 0 x) * Real.log ((x + 1) / 2) =
            ((p + 2 : ℕ) : ℝ) * assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x *
              Real.log ((x + 1) / 2) := by
        push_cast at hP_rec ⊢
        linear_combination -Real.log ((x + 1) / 2) * hP_rec
      have hdig1 := digamma_double_sub_succ_step (p + 1)
      have hdig0 := digamma_double_sub_succ_step p
      let c : ℕ → ℝ := fun q ↦ 2 * (Real.digamma (2 * q + 1) - Real.digamma (q + 1))
      have hdig_comb :
          (2 * ((p + 1 : ℕ) : ℝ) + 1) * x * (c (p + 1) * assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x) -
              ((p + 1 : ℕ) : ℝ) * (c p * assocLegendreFirst (p : ℝ) 0 x) -
            assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x +
            2 * x * assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x -
            assocLegendreFirst (p : ℝ) 0 x =
          ((p + 2 : ℕ) : ℝ) * (c (p + 2) * assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x) +
            2 / ((2 * ((p + 1 : ℕ) : ℝ) - 1) * (2 * ((p + 1 : ℕ) : ℝ) + 1)) *
              assocLegendreFirst (p : ℝ) 0 x := by
        have hp1_ne : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
        have hp2_ne : 2 * (p : ℝ) + 3 ≠ 0 := by positivity
        have hp1p_ne : (p : ℝ) + 1 ≠ 0 := by positivity
        have hp2p_ne : (p : ℝ) + 2 ≠ 0 := by positivity
        have hc1 : c (p + 2) - c (p + 1) =
            2 / (2 * ((p + 1 : ℕ) : ℝ) + 1) - 1 / (((p + 1 : ℕ) : ℝ) + 1) := by
          have hsub : c (p + 2) - c (p + 1) =
              2 * (1 / (2 * ((p + 1 : ℕ) : ℝ) + 1) - 1 / (2 * ((p + 1 : ℕ) : ℝ) + 2)) := by
            dsimp [c]
            rw [show (p + 1 + 1 : ℕ) = p + 2 from rfl] at hdig1
            linarith [hdig1]
          rw [hsub]
          push_cast
          have hp2_4 : 2 * (p : ℝ) + 4 ≠ 0 := by positivity
          field_simp [hp2_ne, hp2p_ne, hp2_4]
        have hc0 : c (p + 1) - c p =
            2 / (2 * (p : ℝ) + 1) - 1 / ((p : ℝ) + 1) := by
          have hsub : c (p + 1) - c p =
              2 * (1 / (2 * (p : ℝ) + 1) - 1 / (2 * (p : ℝ) + 2)) := by
            dsimp [c]
            linarith [hdig0]
          rw [hsub]
          have hp1_2 : 2 * (p : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hp1_ne, hp1p_ne, hp1_2]
        have hP_solve : (2 * ((p + 1 : ℕ) : ℝ) + 1) * x *
              assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x =
            ((p + 2 : ℕ) : ℝ) * assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x +
              ((p + 1 : ℕ) : ℝ) * assocLegendreFirst (p : ℝ) 0 x := by
          push_cast at hP_rec ⊢; linear_combination -hP_rec
        have hx_solve : x * assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x =
            (((p + 2 : ℕ) : ℝ) * assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x +
              ((p + 1 : ℕ) : ℝ) * assocLegendreFirst (p : ℝ) 0 x) / (2 * (p : ℝ) + 3) := by
          rw [eq_div_iff hp2_ne]
          push_cast at hP_solve ⊢
          linear_combination hP_solve
        rw [show (2 * ((p + 1 : ℕ) : ℝ) + 1) * x *
            (c (p + 1) * assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x) =
          c (p + 1) * ((2 * ((p + 1 : ℕ) : ℝ) + 1) * x *
            assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x) by ring, hP_solve,
          mul_assoc 2 x, hx_solve]
        push_cast at hc1 hc0 ⊢
        have hcp : c p = c (p + 1) - (2 / (2 * (p : ℝ) + 1) - 1 / ((p : ℝ) + 1)) := by
          linear_combination -hc0
        have hcp2 : c (p + 2) = c (p + 1) + (2 / (2 * (p : ℝ) + 3) - 1 / ((p : ℝ) + 2)) := by
          linear_combination hc1
        rw [hcp, hcp2, show 2 * ((p : ℝ) + 1) - 1 = 2 * (p : ℝ) + 1 by ring,
          show 2 * ((p : ℝ) + 1) + 1 = 2 * (p : ℝ) + 3 by ring]
        field_simp [hp1_ne, hp2_ne, hp1p_ne, hp2p_ne]
        ring
      have hsum := szmytkowski_zero_sum_step (p + 1) (by omega) hx
      simp only [Nat.add_sub_cancel] at hsum
      have hp2_pos : ((p + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [szmytkowskiRhsZero]
      apply mul_left_cancel₀ hp2_pos
      have hlhs :
          ((p + 2 : ℕ) : ℝ) * deriv (fun ν : ℝ ↦ assocLegendreFirst ν 0 x) ((p + 2 : ℕ) : ℝ) =
            (2 * ((p + 1 : ℕ) : ℝ) + 1) * x *
                (assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x * Real.log ((x + 1) / 2) +
                  c (p + 1) * assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x +
                  2 * (-1 : ℝ) ^ (p + 1) * ∑ k ∈ range (p + 1), (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
                    ((((p + 1 : ℕ) : ℝ) - k) * (((p + 1 : ℕ) : ℝ) + k + 1)) *
                      assocLegendreFirst (k : ℝ) 0 x) -
              ((p + 1 : ℕ) : ℝ) *
                (assocLegendreFirst (p : ℝ) 0 x * Real.log ((x + 1) / 2) +
                  c p * assocLegendreFirst (p : ℝ) 0 x +
                  2 * (-1 : ℝ) ^ p * ∑ k ∈ range p, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
                    (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) 0 x) -
              assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x +
              2 * x * assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x -
              assocLegendreFirst (p : ℝ) 0 x := by
        dsimp only [szmytkowskiRhsZero, c] at hrec ⊢
        rw [show ((p + 1 + 1 : ℕ) : ℝ) = ((p + 2 : ℕ) : ℝ) from rfl] at hrec
        push_cast at hrec ⊢
        linear_combination hrec
      rw [hlhs]
      calc (2 * ((p + 1 : ℕ) : ℝ) + 1) * x *
              (assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x * Real.log ((x + 1) / 2) +
                c (p + 1) * assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x +
                2 * (-1 : ℝ) ^ (p + 1) * ∑ k ∈ range (p + 1), (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
                  ((((p + 1 : ℕ) : ℝ) - k) * (((p + 1 : ℕ) : ℝ) + k + 1)) *
                    assocLegendreFirst (k : ℝ) 0 x) -
            ((p + 1 : ℕ) : ℝ) *
              (assocLegendreFirst (p : ℝ) 0 x * Real.log ((x + 1) / 2) +
                c p * assocLegendreFirst (p : ℝ) 0 x +
                2 * (-1 : ℝ) ^ p * ∑ k ∈ range p, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
                  (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) 0 x) -
            assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x +
            2 * x * assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x -
            assocLegendreFirst (p : ℝ) 0 x
          = ((2 * ((p + 1 : ℕ) : ℝ) + 1) * x * assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x -
                ((p + 1 : ℕ) : ℝ) * assocLegendreFirst (p : ℝ) 0 x) * Real.log ((x + 1) / 2) +
              ((2 * ((p + 1 : ℕ) : ℝ) + 1) * x *
                  (c (p + 1) * assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x) -
                ((p + 1 : ℕ) : ℝ) * (c p * assocLegendreFirst (p : ℝ) 0 x) -
                assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x +
                2 * x * assocLegendreFirst ((p + 1 : ℕ) : ℝ) 0 x -
                assocLegendreFirst (p : ℝ) 0 x) +
              ((2 * ((p + 1 : ℕ) : ℝ) + 1) * x *
                  (2 * (-1 : ℝ) ^ (p + 1) * ∑ k ∈ range (p + 1), (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
                    ((((p + 1 : ℕ) : ℝ) - k) * (((p + 1 : ℕ) : ℝ) + k + 1)) *
                      assocLegendreFirst (k : ℝ) 0 x) -
                ((p + 1 : ℕ) : ℝ) *
                  (2 * (-1 : ℝ) ^ p * ∑ k ∈ range p, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
                    (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) 0 x)) := by
              ring
        _ = ((p + 2 : ℕ) : ℝ) * assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x *
                Real.log ((x + 1) / 2) +
              (((p + 2 : ℕ) : ℝ) * (c (p + 2) * assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x) +
                2 / ((2 * ((p + 1 : ℕ) : ℝ) - 1) * (2 * ((p + 1 : ℕ) : ℝ) + 1)) *
                  assocLegendreFirst (p : ℝ) 0 x) +
              ((2 * ((p + 1 : ℕ) : ℝ) + 1) * x *
                  (2 * (-1 : ℝ) ^ (p + 1) * ∑ k ∈ range (p + 1), (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
                    ((((p + 1 : ℕ) : ℝ) - k) * (((p + 1 : ℕ) : ℝ) + k + 1)) *
                      assocLegendreFirst (k : ℝ) 0 x) -
                ((p + 1 : ℕ) : ℝ) *
                  (2 * (-1 : ℝ) ^ p * ∑ k ∈ range p, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
                    (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) 0 x)) := by
              rw [hlog, hdig_comb]
        _ = ((p + 2 : ℕ) : ℝ) * assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x *
                Real.log ((x + 1) / 2) +
              ((p + 2 : ℕ) : ℝ) * (c (p + 2) * assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x) +
              (((p + 1 : ℕ) : ℝ) + 1) *
                (2 * (-1 : ℝ) ^ (p + 2) * ∑ k ∈ range (p + 2), (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
                  ((((p + 2 : ℕ) : ℝ) - k) * (((p + 2 : ℕ) : ℝ) + k + 1)) *
                    assocLegendreFirst (k : ℝ) 0 x) := by
              rw [← hsum]; ring
        _ = ((p + 2 : ℕ) : ℝ) *
              (assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x * Real.log ((x + 1) / 2) +
                c (p + 2) * assocLegendreFirst ((p + 2 : ℕ) : ℝ) 0 x +
                2 * (-1 : ℝ) ^ (p + 2) * ∑ k ∈ range (p + 2), (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
                  ((((p + 2 : ℕ) : ℝ) - k) * (((p + 2 : ℕ) : ℝ) + k + 1)) *
                    assocLegendreFirst (k : ℝ) 0 x) := by
              push_cast; ring

/-! ### 2. General Case `0 ≤ m ≤ p` and Specialization `m = p` -/

private def szmytkowskiRhs (p m : ℕ) (x : ℝ) : ℝ :=
  assocLegendreFirst (p : ℝ) (m : ℝ) x * Real.log ((x + 1) / 2) +
    (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1) - Real.digamma ((p : ℝ) - m + 1)) *
      assocLegendreFirst (p : ℝ) (m : ℝ) x +
    (-1 : ℝ) ^ (p + m) *
      ∑ k ∈ range (p - m), (-1 : ℝ) ^ k *
        ((2 * (k : ℝ) + 2 * (m : ℝ) + 1) *
          (1 + (k ! : ℝ) * ((p + m)! : ℝ) / (((k + 2 * m)! : ℝ) * ((p - m)! : ℝ))) /
          (((p : ℝ) - m - k) * ((p : ℝ) + m + k + 1))) *
        assocLegendreFirst ((k + m : ℕ) : ℝ) (m : ℝ) x +
    (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
      ∑ k ∈ range m, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
        (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) (-(m : ℝ)) x

private def raiseOp (m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 - 1) * deriv f x - ((m : ℝ) * x / Real.sqrt (x ^ 2 - 1)) * f x

private lemma differentiableAt_assocLegendreFirst_right (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    DifferentiableAt ℝ (assocLegendreFirst ν μ) x :=
  ((contDiffOn_assocLegendreFirst_right ν μ x hx).differentiableWithinAt
    (by simp)).differentiableAt (Ioi_mem_nhds hx)

private lemma raiseOp_add (m : ℕ) {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    raiseOp m (fun y ↦ f y + g y) x = raiseOp m f x + raiseOp m g x := by
  simp only [raiseOp]
  rw [deriv_fun_add hf hg]
  ring

private lemma raiseOp_const_mul (m : ℕ) (c : ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    raiseOp m (fun y ↦ c * f y) x = c * raiseOp m f x := by
  simp only [raiseOp]
  rw [deriv_const_mul c hf]
  ring

private lemma raiseOp_finset_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → ℝ → ℝ) {x : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    raiseOp m (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, raiseOp m (f i) x := by
  simp only [raiseOp]
  rw [deriv_fun_sum hf, mul_sum, mul_sum, ← sum_sub_distrib]

private lemma raiseOp_assocLegendreFirst (ν : ℝ) (m : ℕ) {x : ℝ} (hx : 1 < x) :
    raiseOp m (assocLegendreFirst ν (m : ℝ)) x = assocLegendreFirst ν ((m + 1 : ℕ) : ℝ) x := by
  rw [Nat.cast_add, Nat.cast_one, assocLegendreFirst_order_add_one ν (m : ℝ) hx]
  rfl

private lemma raiseOp_assocLegendreFirst_neg (ν : ℝ) (m : ℕ) {x : ℝ} (hx : 1 < x) :
    raiseOp m (assocLegendreFirst ν (-(m : ℝ))) x =
      (ν - (m : ℝ)) * (ν + (m : ℝ) + 1) * assocLegendreFirst ν (-((m + 1 : ℕ) : ℝ)) x := by
  have hadd := assocLegendreFirst_order_add_one ν (-(m : ℝ)) hx
  have hrec := assocLegendreFirst_order_recurrence ν (-(m : ℝ)) hx
  simp only [raiseOp]
  rw [show -(m : ℝ) - 1 = -((m + 1 : ℕ) : ℝ) by push_cast; ring] at hrec
  linear_combination hrec - hadd

private lemma differentiableAt_assocLegendreFirst_mul_log (p m : ℕ) {x : ℝ} (hx : 1 < x) :
    DifferentiableAt ℝ
      (fun y ↦ assocLegendreFirst (p : ℝ) (m : ℝ) y * Real.log ((y + 1) / 2)) x := by
  refine (differentiableAt_assocLegendreFirst_right (p : ℝ) (m : ℝ) hx).mul ?_
  exact (((differentiableAt_id.add_const 1).div_const 2).log (by linarith))

private lemma raiseOp_assocLegendreFirst_mul_log (p m : ℕ) {x : ℝ} (hx : 1 < x) :
    raiseOp m (fun y ↦ assocLegendreFirst (p : ℝ) (m : ℝ) y * Real.log ((y + 1) / 2)) x =
      assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x * Real.log ((x + 1) / 2) +
        (Real.sqrt (x ^ 2 - 1) / (x + 1)) * assocLegendreFirst (p : ℝ) (m : ℝ) x := by
  have hP := (differentiableAt_assocLegendreFirst_right (p : ℝ) (m : ℝ) hx).hasDerivAt
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log ((y + 1) / 2)) (1 / (x + 1)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ (y + 1) / 2) (1 / 2) x :=
      ((hasDerivAt_id x).add_const 1).div_const 2
    refine (hlin.log (by linarith)).congr_deriv ?_
    have hxp1 : x + 1 ≠ 0 := by linarith
    field_simp [hxp1]
  have hmul : deriv (fun y ↦ assocLegendreFirst (p : ℝ) (m : ℝ) y * Real.log ((y + 1) / 2)) x =
      deriv (assocLegendreFirst (p : ℝ) (m : ℝ)) x * Real.log ((x + 1) / 2) +
        assocLegendreFirst (p : ℝ) (m : ℝ) x * (1 / (x + 1)) := (hP.mul hlog).deriv
  simp only [raiseOp]
  rw [hmul, ← raiseOp_assocLegendreFirst (p : ℝ) m hx]
  simp only [raiseOp]
  ring

private lemma deriv_assocLegendreFirst_degree_succ_eq_raiseOp (p m : ℕ) {x : ℝ} (hx : 1 < x) :
    deriv (fun ν : ℝ ↦ assocLegendreFirst ν ((m + 1 : ℕ) : ℝ) x) (p : ℝ) =
      raiseOp m (fun y ↦ deriv (fun ν : ℝ ↦ assocLegendreFirst ν (m : ℝ) y) (p : ℝ)) x := by
  have hsqrt_ne : Real.sqrt (x ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hP1 : HasDerivAt (fun ν : ℝ ↦ assocLegendreFirst ν ((m : ℝ) + 1) x)
      (deriv (fun ν : ℝ ↦ assocLegendreFirst ν ((m : ℝ) + 1) x) (p : ℝ)) (p : ℝ) :=
    ((contDiff_assocLegendreFirst_degree ((m : ℝ) + 1) hx).differentiable
      (by simp) (p : ℝ)).hasDerivAt
  have hP0 : HasDerivAt (fun ν : ℝ ↦ assocLegendreFirst ν (m : ℝ) x)
      (deriv (fun ν : ℝ ↦ assocLegendreFirst ν (m : ℝ) x) (p : ℝ)) (p : ℝ) :=
    ((contDiff_assocLegendreFirst_degree (m : ℝ) hx).differentiable
      (by simp) (p : ℝ)).hasDerivAt
  have hder_fun : (fun ν : ℝ ↦ deriv (assocLegendreFirst ν (m : ℝ)) x) =
      fun ν : ℝ ↦ (assocLegendreFirst ν ((m : ℝ) + 1) x +
        ((m : ℝ) * x / Real.sqrt (x ^ 2 - 1)) * assocLegendreFirst ν (m : ℝ) x) /
          Real.sqrt (x ^ 2 - 1) := by
    ext ν
    have h := assocLegendreFirst_order_add_one ν (m : ℝ) hx
    field_simp [hsqrt_ne] at h ⊢
    linarith
  have hder_diff : HasDerivAt (fun ν : ℝ ↦ deriv (assocLegendreFirst ν (m : ℝ)) x)
      (deriv (fun ν : ℝ ↦ deriv (assocLegendreFirst ν (m : ℝ)) x) (p : ℝ)) (p : ℝ) := by
    have hd := ((hP1.add (hP0.const_mul ((m : ℝ) * x / Real.sqrt (x ^ 2 - 1)))).div_const
      (Real.sqrt (x ^ 2 - 1))).differentiableAt.hasDerivAt
    have hd' : HasDerivAt (fun ν : ℝ ↦ (assocLegendreFirst ν ((m : ℝ) + 1) x +
        ((m : ℝ) * x / Real.sqrt (x ^ 2 - 1)) * assocLegendreFirst ν (m : ℝ) x) /
          Real.sqrt (x ^ 2 - 1)) _ (p : ℝ) := hd
    rw [← hder_fun] at hd'
    exact hd'.differentiableAt.hasDerivAt
  have hrhs := (hder_diff.const_mul (Real.sqrt (x ^ 2 - 1))).sub
    (hP0.const_mul ((m : ℝ) * x / Real.sqrt (x ^ 2 - 1)))
  have hrhs_eq :
      deriv (fun ν : ℝ ↦ Real.sqrt (x ^ 2 - 1) * deriv (assocLegendreFirst ν (m : ℝ)) x -
        ((m : ℝ) * x / Real.sqrt (x ^ 2 - 1)) * assocLegendreFirst ν (m : ℝ) x) (p : ℝ) =
      Real.sqrt (x ^ 2 - 1) * deriv (fun ν : ℝ ↦ deriv (assocLegendreFirst ν (m : ℝ)) x) (p : ℝ) -
        ((m : ℝ) * x / Real.sqrt (x ^ 2 - 1)) *
          deriv (fun ν : ℝ ↦ assocLegendreFirst ν (m : ℝ) x) (p : ℝ) := hrhs.deriv
  have hfn :
      (fun ν : ℝ ↦ Real.sqrt (x ^ 2 - 1) * deriv (assocLegendreFirst ν (m : ℝ)) x -
        ((m : ℝ) * x / Real.sqrt (x ^ 2 - 1)) * assocLegendreFirst ν (m : ℝ) x) =
      fun ν : ℝ ↦ assocLegendreFirst ν ((m + 1 : ℕ) : ℝ) x := by
    ext ν
    rw [Nat.cast_add, Nat.cast_one, assocLegendreFirst_order_add_one ν (m : ℝ) hx]
  rw [hfn] at hrhs_eq
  rw [hrhs_eq, raiseOp, deriv_comm_assocLegendreFirst (p : ℝ) (m : ℝ) hx]

private lemma sum_neg_one_pow_two_mul_add_one_assocLegendreFirst_neg
    (p m : ℕ) (hp : 1 ≤ p) {x : ℝ} (hx : 1 < x) :
    (x + 1) * ∑ j ∈ range p, (-1 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 1) *
        assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x =
      (-1 : ℝ) ^ p *
        (((p : ℝ) + m + 1) * assocLegendreFirst (p : ℝ) (-((m + 1 : ℕ) : ℝ)) x +
          ((p : ℝ) - m - 1) * assocLegendreFirst ((p - 1 : ℕ) : ℝ) (-((m + 1 : ℕ) : ℝ)) x) := by
  let P : ℤ → ℝ := fun j ↦ assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x
  let T : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (((j : ℝ) + m + 1) * P j + ((j : ℝ) - m - 1) * P ((j : ℤ) - 1))
  have hT0 : T 0 = 0 := by
    dsimp only [T, P]
    have hneg : assocLegendreFirst (-1 : ℝ) (-((m + 1 : ℕ) : ℝ)) x =
        assocLegendreFirst (0 : ℝ) (-((m + 1 : ℕ) : ℝ)) x := by
      simpa using assocLegendreFirst_neg_sub_one (0 : ℝ) (-((m + 1 : ℕ) : ℝ)) hx
    simp only [Nat.cast_zero, Int.cast_zero, Int.cast_neg, Int.cast_one, zero_sub] at hneg ⊢
    rw [hneg]; ring
  have hstep : ∀ j : ℕ,
      (x + 1) * ((-1 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 1) * P (j : ℤ)) =
        T (j + 1) - T j := fun j ↦ by
    have hrec := three_term_assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) hx
    dsimp only [T, P]
    simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Int.cast_sub, add_sub_cancel_right] at hrec ⊢
    rw [pow_succ (-1 : ℝ) j]
    linear_combination ((-1 : ℝ) ^ j) * hrec
  rw [mul_sum]
  calc ∑ j ∈ range p, (x + 1) * ((-1 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 1) *
          assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x)
      = ∑ j ∈ range p, (T (j + 1) - T j) := sum_congr rfl fun j _ ↦ hstep j
    _ = T p - T 0 := sum_range_sub T p
    _ = T p := by rw [hT0, sub_zero]
    _ = (-1 : ℝ) ^ p * (((p : ℝ) + m + 1) * assocLegendreFirst (p : ℝ) (-((m + 1 : ℕ) : ℝ)) x +
          ((p : ℝ) - m - 1) *
            assocLegendreFirst ((p - 1 : ℕ) : ℝ) (-((m + 1 : ℕ) : ℝ)) x) := by
        dsimp only [T, P]
        have hpz0 : (((p : ℤ) : ℝ)) = (p : ℝ) := Int.cast_natCast p
        have hpz : (((p : ℤ) - 1 : ℤ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, Nat.cast_sub hp, Nat.cast_one]
        rw [hpz0, hpz]

private lemma legendre_boundary_cancel (p m : ℕ) (hmp : m + 1 ≤ p) {x : ℝ} (hx : 1 < x) :
    Real.sqrt (x ^ 2 - 1) * assocLegendreFirst (p : ℝ) (m : ℝ) x -
        (x * assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x -
          assocLegendreFirst ((p - 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x) / ((p : ℝ) - m) = 0 := by
  have hp : 1 ≤ p := by omega
  have hpm_ne : (p : ℝ) - m ≠ 0 := by
    have : (m : ℝ) + 1 ≤ p := by exact_mod_cast hmp
    linarith
  have hx2_pos : 0 < x ^ 2 - 1 := by nlinarith
  rw [assocLegendreFirst_natCast_eq_rpow_mul_iterate_derivative_legendre p m hx,
    assocLegendreFirst_natCast_eq_rpow_mul_iterate_derivative_legendre p (m + 1) hx,
    assocLegendreFirst_natCast_eq_rpow_mul_iterate_derivative_legendre (p - 1) (m + 1) hx,
    Real.sqrt_eq_rpow]
  have hpow : (x ^ 2 - 1) ^ (1 / 2 : ℝ) * (x ^ 2 - 1) ^ ((m : ℝ) / 2) =
      (x ^ 2 - 1) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add hx2_pos]
    congr 1
    push_cast
    ring
  have hpol := congrArg (Polynomial.eval x)
    (Polynomial.mul_iterate_derivative_legendre_sub_pred hp m)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X] at hpol
  calc (x ^ 2 - 1) ^ (1 / 2 : ℝ) * ((x ^ 2 - 1) ^ ((m : ℝ) / 2) *
          (derivative^[m] (legendre p)).eval x) -
        (x * ((x ^ 2 - 1) ^ (((m + 1 : ℕ) : ℝ) / 2) *
            (derivative^[m + 1] (legendre p)).eval x) -
          (x ^ 2 - 1) ^ (((m + 1 : ℕ) : ℝ) / 2) *
            (derivative^[m + 1] (legendre (p - 1))).eval x) / ((p : ℝ) - m)
      = (x ^ 2 - 1) ^ (((m + 1 : ℕ) : ℝ) / 2) *
          ((derivative^[m] (legendre p)).eval x -
            (x * (derivative^[m + 1] (legendre p)).eval x -
              (derivative^[m + 1] (legendre (p - 1))).eval x) / ((p : ℝ) - m)) := by
          rw [← hpow]; ring
    _ = (x ^ 2 - 1) ^ (((m + 1 : ℕ) : ℝ) / 2) * 0 := by
          congr 1
          rw [← hpol]
          field_simp [hpm_ne]
          ring
    _ = 0 := mul_zero _

private lemma szmytkowskiRhs_sum1_term_sub (p m k : ℕ) (hpm : m + 1 ≤ p) (hk : k < p - (m + 1))
    {x : ℝ} (hx : 1 < x) :
    (-1 : ℝ) ^ (p + m) * ((-1 : ℝ) ^ (k + 1) *
        ((2 * ((k + 1 : ℕ) : ℝ) + 2 * (m : ℝ) + 1) *
          (1 + (((k + 1)! : ℕ) : ℝ) * ((p + m)! : ℝ) /
            ((((k + 1 + 2 * m)! : ℕ) : ℝ) * ((p - m)! : ℝ))) /
          (((p : ℝ) - m - ((k + 1 : ℕ) : ℝ)) * ((p : ℝ) + m + ((k + 1 : ℕ) : ℝ) + 1))) *
        assocLegendreFirst (((k + 1) + m : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x) -
      (-1 : ℝ) ^ (p + (m + 1)) * ((-1 : ℝ) ^ k *
        ((2 * (k : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) + 1) *
          (1 + (k ! : ℝ) * ((p + (m + 1))! : ℝ) /
            ((((k + 2 * (m + 1))! : ℕ) : ℝ) * ((p - (m + 1))! : ℝ))) /
          (((p : ℝ) - ((m + 1 : ℕ) : ℝ) - k) * ((p : ℝ) + ((m + 1 : ℕ) : ℝ) + k + 1))) *
        assocLegendreFirst ((k + (m + 1) : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x) =
      (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
        ((-1 : ℝ) ^ ((k + m + 1) + 1) * (2 * ((k + m + 1 : ℕ) : ℝ) + 1) *
          assocLegendreFirst ((k + m + 1 : ℕ) : ℝ) (-((m + 1 : ℕ) : ℝ)) x) := by
  let j : ℕ := k + m + 1
  have hjm : m + 1 ≤ j := by dsimp only [j]; omega
  have hjp : j < p := by dsimp only [j]; omega
  have hP_neg := assocLegendreFirst_natCast_neg_natCast (p := j) (m := m + 1) hjm hx
  have hj_eq1 : (k + 1) + m = j := by dsimp only [j]; omega
  have hj_eq2 : k + (m + 1) = j := by dsimp only [j]; omega
  have hj_eq3 : k + 1 + 2 * m = j + m := by dsimp only [j]; omega
  have hj_eq4 : k + 2 * (m + 1) = j + m + 1 := by dsimp only [j]; omega
  have hj_eq5 : j - (m + 1) = k := by dsimp only [j]; omega
  have hP_pos : assocLegendreFirst (j : ℝ) ((m + 1 : ℕ) : ℝ) x =
      (((j + m + 1)! : ℕ) : ℝ) / (k ! : ℝ) *
        assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x := by
    rw [hj_eq5, show j + (m + 1) = j + m + 1 by dsimp only [j]; omega] at hP_neg
    have h1_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h2_ne : (((j + m + 1)! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (j + m + 1).factorial_ne_zero
    rw [hP_neg]
    field_simp [h1_ne, h2_ne]
  have hpow1 : (-1 : ℝ) ^ (p + m) * (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ p * (-1 : ℝ) ^ j := by
    rw [← pow_add, ← pow_add]
    have hpar : p + m + (k + 1) = p + j := by dsimp only [j]; omega
    rw [hpar]
  have hpow2 : (-1 : ℝ) ^ (p + (m + 1)) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ p * (-1 : ℝ) ^ j := by
    rw [← pow_add, ← pow_add]
    have hpar : p + (m + 1) + k = p + j := by dsimp only [j]; omega
    rw [hpar]
  have hf_k1 : (((k + 1)! : ℕ) : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf_jm1 : (((j + m + 1)! : ℕ) : ℝ) = ((j : ℝ) + m + 1) * (((j + m)! : ℕ) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf_pm1 : (((p + (m + 1))! : ℕ) : ℝ) = ((p : ℝ) + m + 1) * (((p + m)! : ℕ) : ℝ) := by
    rw [show p + (m + 1) = (p + m) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf_pm : (((p - m)! : ℕ) : ℝ) = ((p : ℝ) - m) * (((p - (m + 1))! : ℕ) : ℝ) := by
    have hsub : p - m = (p - (m + 1)) + 1 := by omega
    rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (by omega : m + 1 ≤ p), Nat.cast_add, Nat.cast_one]
    ring
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hjm_ne : (((j + m)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j + m).factorial_ne_zero
  have hpm_ne : (((p - (m + 1))! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (p - (m + 1)).factorial_ne_zero
  have hp_m_ne : (p : ℝ) - m ≠ 0 := by
    have : (m : ℝ) + 1 ≤ p := by exact_mod_cast hpm
    linarith
  have hpj_ne : (p : ℝ) - j ≠ 0 := by
    have : (j : ℝ) < p := by exact_mod_cast hjp
    linarith
  have hpj1_ne : (p : ℝ) + j + 1 ≠ 0 := by positivity
  have hj_cast : (j : ℝ) = (k : ℝ) + (m : ℝ) + 1 := by dsimp [j]; push_cast; ring
  have hfac_k : (((p : ℝ) - m - ((k + 1 : ℕ) : ℝ)) * ((p : ℝ) + m + ((k + 1 : ℕ) : ℝ) + 1)) =
      ((p : ℝ) - j) * ((p : ℝ) + j + 1) := by rw [hj_cast]; push_cast; ring
  have hfac_k2 : (((p : ℝ) - ((m + 1 : ℕ) : ℝ) - k) * ((p : ℝ) + ((m + 1 : ℕ) : ℝ) + k + 1)) =
      ((p : ℝ) - j) * ((p : ℝ) + j + 1) := by rw [hj_cast]; push_cast; ring
  have hlin1 : 2 * ((k + 1 : ℕ) : ℝ) + 2 * (m : ℝ) + 1 = 2 * (j : ℝ) + 1 := by
    rw [hj_cast]; push_cast; ring
  have hlin2 : 2 * (k : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) + 1 = 2 * (j : ℝ) + 1 := by
    rw [hj_cast]; push_cast; ring
  have hstep1 : (j : ℝ) + m + 1 ≠ 0 := by positivity
  rw [hj_eq1, hj_eq2, hj_eq3, hj_eq4, hP_pos,
    hfac_k, hfac_k2, hlin1, hlin2, hf_k1, hf_jm1, hf_pm1, hf_pm]
  have hp1_left :
      (-1 : ℝ) ^ (p + m) *
          ((-1 : ℝ) ^ (k + 1) *
              ((2 * (j : ℝ) + 1) *
                (1 + ((k : ℝ) + 1) * (k ! : ℝ) * ((p + m)! : ℝ) /
                  (((j + m)! : ℝ) * (((p : ℝ) - m) * ((p - (m + 1))! : ℝ)))) /
                (((p : ℝ) - j) * ((p : ℝ) + j + 1))) *
            ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) / (k ! : ℝ) *
              assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x)) =
        (-1 : ℝ) ^ p * (-1 : ℝ) ^ j *
          ((2 * (j : ℝ) + 1) *
            (1 + ((k : ℝ) + 1) * (k ! : ℝ) * ((p + m)! : ℝ) /
              (((j + m)! : ℝ) * (((p : ℝ) - m) * ((p - (m + 1))! : ℝ)))) /
            (((p : ℝ) - j) * ((p : ℝ) + j + 1))) *
          ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) / (k ! : ℝ) *
            assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x) := by
    rw [← mul_assoc ((-1 : ℝ) ^ (p + m)), ← mul_assoc ((-1 : ℝ) ^ (p + m)), hpow1]
  have hp2_left :
      (-1 : ℝ) ^ (p + (m + 1)) *
          ((-1 : ℝ) ^ k *
              ((2 * (j : ℝ) + 1) *
                (1 + (k ! : ℝ) * (((p : ℝ) + m + 1) * ((p + m)! : ℝ)) /
                  ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) * ((p - (m + 1))! : ℝ))) /
                (((p : ℝ) - j) * ((p : ℝ) + j + 1))) *
            ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) / (k ! : ℝ) *
              assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x)) =
        (-1 : ℝ) ^ p * (-1 : ℝ) ^ j *
          ((2 * (j : ℝ) + 1) *
            (1 + (k ! : ℝ) * (((p : ℝ) + m + 1) * ((p + m)! : ℝ)) /
              ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) * ((p - (m + 1))! : ℝ))) /
            (((p : ℝ) - j) * ((p : ℝ) + j + 1))) *
          ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) / (k ! : ℝ) *
            assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x) := by
    rw [← mul_assoc ((-1 : ℝ) ^ (p + (m + 1))), ← mul_assoc ((-1 : ℝ) ^ (p + (m + 1))), hpow2]
  rw [hp1_left, hp2_left, show (k + m + 1 : ℕ) = j by rfl]
  rw [show (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) by rw [pow_succ]; ring]
  have hL_alg :
      ((2 * (j : ℝ) + 1) *
          (1 + ((k : ℝ) + 1) * (k ! : ℝ) * ((p + m)! : ℝ) /
            (((j + m)! : ℝ) * (((p : ℝ) - m) * ((p - (m + 1))! : ℝ)))) /
          (((p : ℝ) - j) * ((p : ℝ) + j + 1))) *
        ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) / (k ! : ℝ)) -
      ((2 * (j : ℝ) + 1) *
          (1 + (k ! : ℝ) * (((p : ℝ) + m + 1) * ((p + m)! : ℝ)) /
            ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) * ((p - (m + 1))! : ℝ))) /
          (((p : ℝ) - j) * ((p : ℝ) + j + 1))) *
        ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) / (k ! : ℝ)) =
      -(((p + m)! : ℝ) / (((p : ℝ) - m) * ((p - (m + 1))! : ℝ)) * (2 * (j : ℝ) + 1)) := by
    field_simp [hk_ne, hjm_ne, hp_m_ne, hpm_ne, hpj_ne, hpj1_ne, hstep1]
    rw [hj_cast]
    ring
  calc (-1 : ℝ) ^ p * (-1 : ℝ) ^ j *
          ((2 * (j : ℝ) + 1) *
            (1 + ((k : ℝ) + 1) * (k ! : ℝ) * ((p + m)! : ℝ) /
              (((j + m)! : ℝ) * (((p : ℝ) - m) * ((p - (m + 1))! : ℝ)))) /
            (((p : ℝ) - j) * ((p : ℝ) + j + 1))) *
          ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) / (k ! : ℝ) *
            assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x) -
        (-1 : ℝ) ^ p * (-1 : ℝ) ^ j *
          ((2 * (j : ℝ) + 1) *
            (1 + (k ! : ℝ) * (((p : ℝ) + m + 1) * ((p + m)! : ℝ)) /
              ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) * ((p - (m + 1))! : ℝ))) /
            (((p : ℝ) - j) * ((p : ℝ) + j + 1))) *
          ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) / (k ! : ℝ) *
            assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x)
      = (-1 : ℝ) ^ p * (-1 : ℝ) ^ j *
          (((2 * (j : ℝ) + 1) *
              (1 + ((k : ℝ) + 1) * (k ! : ℝ) * ((p + m)! : ℝ) /
                (((j + m)! : ℝ) * (((p : ℝ) - m) * ((p - (m + 1))! : ℝ)))) /
              (((p : ℝ) - j) * ((p : ℝ) + j + 1))) *
            ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) / (k ! : ℝ)) -
            ((2 * (j : ℝ) + 1) *
              (1 + (k ! : ℝ) * (((p : ℝ) + m + 1) * ((p + m)! : ℝ)) /
                ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) * ((p - (m + 1))! : ℝ))) /
              (((p : ℝ) - j) * ((p : ℝ) + j + 1))) *
            ((((j : ℝ) + m + 1) * ((j + m)! : ℝ)) / (k ! : ℝ))) *
          assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x := by ring
    _ = (-1 : ℝ) ^ p * (-1 : ℝ) ^ j *
          (-(((p + m)! : ℝ) / (((p : ℝ) - m) * ((p - (m + 1))! : ℝ)) * (2 * (j : ℝ) + 1))) *
          assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x := by rw [hL_alg]
    _ = (-1 : ℝ) ^ p * (((p + m)! : ℝ) / (((p : ℝ) - m) * ((p - (m + 1))! : ℝ))) *
          (-((-1 : ℝ) ^ j) * (2 * (j : ℝ) + 1) *
            assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x) := by ring

private lemma szmytkowskiRhs_sum2_term_sub (p m k : ℕ) (hpm : m + 1 ≤ p) (hkm : k < m)
    (x : ℝ) :
    (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
        ((-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
          (((k : ℝ) - m) * ((k : ℝ) + m + 1) *
            assocLegendreFirst (k : ℝ) (-((m + 1 : ℕ) : ℝ)) x)) -
      (-1 : ℝ) ^ p * (((p + (m + 1))! : ℝ) / ((p - (m + 1))! : ℝ)) *
        ((-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
          assocLegendreFirst (k : ℝ) (-((m + 1 : ℕ) : ℝ)) x) =
      (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
        ((-1 : ℝ) ^ (k + 1) * (2 * (k : ℝ) + 1) *
          assocLegendreFirst (k : ℝ) (-((m + 1 : ℕ) : ℝ)) x) := by
  have hf_pm1 : (((p + (m + 1))! : ℕ) : ℝ) = ((p : ℝ) + m + 1) * ((p + m)! : ℝ) := by
    rw [show p + (m + 1) = (p + m) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf_pm : (((p - m)! : ℕ) : ℝ) = ((p : ℝ) - m) * ((p - (m + 1))! : ℝ) := by
    have hsub : p - m = (p - (m + 1)) + 1 := by omega
    rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (by omega : m + 1 ≤ p), Nat.cast_add, Nat.cast_one]; ring
  have hpm_ne : (p : ℝ) - m ≠ 0 := by
    have : (m : ℝ) + 1 ≤ p := by exact_mod_cast hpm
    linarith
  have hpm_fac_ne : ((p - (m + 1))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p - (m + 1)).factorial_ne_zero
  have hpk_ne : (p : ℝ) - k ≠ 0 := by
    have : (k : ℝ) < p := by exact_mod_cast lt_trans hkm (by omega : m < p)
    linarith
  have hpk1_ne : (p : ℝ) + k + 1 ≠ 0 := by positivity
  rw [hf_pm1, hf_pm, pow_succ (-1 : ℝ) k]; field_simp [hpm_ne, hpm_fac_ne, hpk_ne, hpk1_ne]; ring

private lemma szmytkowskiRhs_step (p m : ℕ) (hpm : m + 1 ≤ p) {x : ℝ} (hx : 1 < x) :
    raiseOp m (szmytkowskiRhs p m) x = szmytkowskiRhs p (m + 1) x := by
  have hp1 : 1 ≤ p := by omega
  have hdiff1 := differentiableAt_assocLegendreFirst_mul_log p m hx
  have hdiff2 : DifferentiableAt ℝ
      (fun y ↦ (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1) -
        Real.digamma ((p : ℝ) - m + 1)) * assocLegendreFirst (p : ℝ) (m : ℝ) y) x :=
    (differentiableAt_assocLegendreFirst_right (p : ℝ) (m : ℝ) hx).const_mul _
  have hdiff3 : DifferentiableAt ℝ
      (fun y ↦ (-1 : ℝ) ^ (p + m) * ∑ k ∈ range (p - m), (-1 : ℝ) ^ k *
        ((2 * (k : ℝ) + 2 * (m : ℝ) + 1) *
          (1 + (k ! : ℝ) * ((p + m)! : ℝ) / (((k + 2 * m)! : ℝ) * ((p - m)! : ℝ))) /
          (((p : ℝ) - m - k) * ((p : ℝ) + m + k + 1))) *
        assocLegendreFirst ((k + m : ℕ) : ℝ) (m : ℝ) y) x := by
    refine DifferentiableAt.const_mul ?_ _
    exact DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_assocLegendreFirst_right ((k + m : ℕ) : ℝ) (m : ℝ) hx).const_mul _
  have hdiff4 : DifferentiableAt ℝ
      (fun y ↦ (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
        ∑ k ∈ range m, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
          (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) (-(m : ℝ)) y) x := by
    refine DifferentiableAt.const_mul ?_ _
    exact DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_assocLegendreFirst_right (k : ℝ) (-(m : ℝ)) hx).const_mul _
  have hraise_rhs :
      raiseOp m (szmytkowskiRhs p m) x =
        (assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x * Real.log ((x + 1) / 2) +
          (Real.sqrt (x ^ 2 - 1) / (x + 1)) * assocLegendreFirst (p : ℝ) (m : ℝ) x) +
        (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1) - Real.digamma ((p : ℝ) - m + 1)) *
          assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x +
        (-1 : ℝ) ^ (p + m) * ∑ k ∈ range (p - m), (-1 : ℝ) ^ k *
          ((2 * (k : ℝ) + 2 * (m : ℝ) + 1) *
            (1 + (k ! : ℝ) * ((p + m)! : ℝ) / (((k + 2 * m)! : ℝ) * ((p - m)! : ℝ))) /
            (((p : ℝ) - m - k) * ((p : ℝ) + m + k + 1))) *
          assocLegendreFirst ((k + m : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x +
        (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
          ∑ k ∈ range m, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
            (((k : ℝ) - m) * ((k : ℝ) + m + 1) *
              assocLegendreFirst (k : ℝ) (-((m + 1 : ℕ) : ℝ)) x) := by
    let f1 : ℝ → ℝ := fun y ↦ assocLegendreFirst (p : ℝ) (m : ℝ) y * Real.log ((y + 1) / 2)
    let f2 : ℝ → ℝ := fun y ↦ (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1) -
      Real.digamma ((p : ℝ) - m + 1)) * assocLegendreFirst (p : ℝ) (m : ℝ) y
    let f3 : ℝ → ℝ := fun y ↦ (-1 : ℝ) ^ (p + m) * ∑ k ∈ range (p - m), (-1 : ℝ) ^ k *
      ((2 * (k : ℝ) + 2 * (m : ℝ) + 1) *
        (1 + (k ! : ℝ) * ((p + m)! : ℝ) / (((k + 2 * m)! : ℝ) * ((p - m)! : ℝ))) /
        (((p : ℝ) - m - k) * ((p : ℝ) + m + k + 1))) *
      assocLegendreFirst ((k + m : ℕ) : ℝ) (m : ℝ) y
    let f4 : ℝ → ℝ := fun y ↦ (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
      ∑ k ∈ range m, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
        (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) (-(m : ℝ)) y
    have hsplit : szmytkowskiRhs p m = (f1 + f2 + f3) + f4 := rfl
    have hadd1 : raiseOp m ((f1 + f2 + f3) + f4) x =
        raiseOp m (f1 + f2 + f3) x + raiseOp m f4 x :=
      raiseOp_add m ((hdiff1.add hdiff2).add hdiff3) hdiff4
    have hadd2 : raiseOp m (f1 + f2 + f3) x = raiseOp m (f1 + f2) x + raiseOp m f3 x :=
      raiseOp_add m (hdiff1.add hdiff2) hdiff3
    have hadd3 : raiseOp m (f1 + f2) x = raiseOp m f1 x + raiseOp m f2 x :=
      raiseOp_add m hdiff1 hdiff2
    have hf1_eq : raiseOp m f1 x =
        assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x * Real.log ((x + 1) / 2) +
          (Real.sqrt (x ^ 2 - 1) / (x + 1)) * assocLegendreFirst (p : ℝ) (m : ℝ) x :=
      raiseOp_assocLegendreFirst_mul_log p m hx
    have hf2_eq : raiseOp m f2 x =
        (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1) - Real.digamma ((p : ℝ) - m + 1)) *
          assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x := by
      dsimp only [f2]
      rw [raiseOp_const_mul m _ (differentiableAt_assocLegendreFirst_right (p : ℝ) (m : ℝ) hx),
        raiseOp_assocLegendreFirst (p : ℝ) m hx]
    have hf3_eq : raiseOp m f3 x =
        (-1 : ℝ) ^ (p + m) * ∑ k ∈ range (p - m), (-1 : ℝ) ^ k *
          ((2 * (k : ℝ) + 2 * (m : ℝ) + 1) *
            (1 + (k ! : ℝ) * ((p + m)! : ℝ) / (((k + 2 * m)! : ℝ) * ((p - m)! : ℝ))) /
            (((p : ℝ) - m - k) * ((p : ℝ) + m + k + 1))) *
          assocLegendreFirst ((k + m : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x := by
      dsimp only [f3]
      rw [raiseOp_const_mul m _ (DifferentiableAt.fun_sum fun k _ ↦
        (differentiableAt_assocLegendreFirst_right ((k + m : ℕ) : ℝ) (m : ℝ) hx).const_mul _)]
      congr 1
      rw [raiseOp_finset_sum m (range (p - m)) _ (fun k _ ↦
        (differentiableAt_assocLegendreFirst_right ((k + m : ℕ) : ℝ) (m : ℝ) hx).const_mul _)]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [raiseOp_const_mul m _ (differentiableAt_assocLegendreFirst_right _ _ hx),
        raiseOp_assocLegendreFirst ((k + m : ℕ) : ℝ) m hx]
    have hf4_eq : raiseOp m f4 x =
        (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
          ∑ k ∈ range m, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
            (((k : ℝ) - m) * ((k : ℝ) + m + 1) *
              assocLegendreFirst (k : ℝ) (-((m + 1 : ℕ) : ℝ)) x) := by
      let c4 : ℝ := (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ))
      let g4 : ℝ → ℝ := fun y ↦
        ∑ k ∈ range m, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
          (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) (-(m : ℝ)) y
      have hg4_diff : DifferentiableAt ℝ g4 x :=
        DifferentiableAt.fun_sum fun k _ ↦
          (differentiableAt_assocLegendreFirst_right (k : ℝ) (-(m : ℝ)) hx).const_mul _
      change raiseOp m (fun y ↦ c4 * g4 y) x = _
      rw [raiseOp_const_mul m c4 hg4_diff]
      congr 1
      rw [raiseOp_finset_sum m (range m) _ (fun k _ ↦
        (differentiableAt_assocLegendreFirst_right (k : ℝ) (-(m : ℝ)) hx).const_mul _)]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [raiseOp_const_mul m _ (differentiableAt_assocLegendreFirst_right _ _ hx),
        raiseOp_assocLegendreFirst_neg (k : ℝ) m hx]
    rw [hsplit, hadd1, hadd2, hadd3, hf1_eq, hf2_eq, hf3_eq, hf4_eq]
  have hdig : Real.digamma ((p : ℝ) - m + 1) =
      Real.digamma ((p : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) + 1 / ((p : ℝ) - m) := by
    have hpos : (0 : ℝ) < (p : ℝ) - m := by
      have : (m : ℝ) + 1 ≤ p := by exact_mod_cast hpm
      linarith
    have hne : ∀ k : ℕ, (p : ℝ) - m ≠ -(k : ℝ) := fun k h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [show (p : ℝ) - m + 1 = ((p : ℝ) - m) + 1 by ring, Real.digamma_apply_add_one hne]
    push_cast
    ring_nf
  have hsum1_split :
      (-1 : ℝ) ^ (p + m) * ∑ k ∈ range (p - m), (-1 : ℝ) ^ k *
          ((2 * (k : ℝ) + 2 * (m : ℝ) + 1) *
            (1 + (k ! : ℝ) * ((p + m)! : ℝ) / (((k + 2 * m)! : ℝ) * ((p - m)! : ℝ))) /
            (((p : ℝ) - m - k) * ((p : ℝ) + m + k + 1))) *
          assocLegendreFirst ((k + m : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x =
        (-1 : ℝ) ^ (p + m) * ∑ k ∈ range (p - (m + 1)), (-1 : ℝ) ^ (k + 1) *
          ((2 * ((k + 1 : ℕ) : ℝ) + 2 * (m : ℝ) + 1) *
            (1 + (((k + 1)! : ℕ) : ℝ) * ((p + m)! : ℝ) /
              ((((k + 1 + 2 * m)! : ℕ) : ℝ) * ((p - m)! : ℝ))) /
            (((p : ℝ) - m - ((k + 1 : ℕ) : ℝ)) * ((p : ℝ) + m + ((k + 1 : ℕ) : ℝ) + 1))) *
          assocLegendreFirst (((k + 1) + m : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x := by
    rw [show p - m = (p - (m + 1)) + 1 by omega, sum_range_succ']
    have hPm : assocLegendreFirst ((0 + m : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x = 0 := by
      simpa using assocLegendreFirst_natCast_eq_zero_of_lt (p := m) (m := m + 1)
        (Nat.lt_succ_self m) hx
    rw [hPm, mul_zero, add_zero]
  have hsum2_split :
      (-1 : ℝ) ^ p * (((p + (m + 1))! : ℝ) / ((p - (m + 1))! : ℝ)) *
          ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
            assocLegendreFirst (k : ℝ) (-((m + 1 : ℕ) : ℝ)) x =
        (-1 : ℝ) ^ p * (((p + (m + 1))! : ℝ) / ((p - (m + 1))! : ℝ)) *
          ∑ k ∈ range m, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
            assocLegendreFirst (k : ℝ) (-((m + 1 : ℕ) : ℝ)) x +
        (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
          ((-1 : ℝ) ^ m * (2 * (m : ℝ) + 1) *
            assocLegendreFirst (m : ℝ) (-((m + 1 : ℕ) : ℝ)) x) := by
    rw [sum_range_succ, mul_add]
    congr 1
    have hf_pm1 : (((p + (m + 1))! : ℕ) : ℝ) = ((p : ℝ) + m + 1) * ((p + m)! : ℝ) := by
      rw [show p + (m + 1) = (p + m) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hf_pm : (((p - m)! : ℕ) : ℝ) = ((p : ℝ) - m) * ((p - (m + 1))! : ℝ) := by
      have hsub : p - m = (p - (m + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (by omega : m + 1 ≤ p), Nat.cast_add, Nat.cast_one]
      ring
    have hpm_ne : (p : ℝ) - m ≠ 0 := by
      have : (m : ℝ) + 1 ≤ p := by exact_mod_cast hpm
      linarith
    have hpm1_ne : (p : ℝ) + m + 1 ≠ 0 := by positivity
    have hfac_ne : ((p - (m + 1))! : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (p - (m + 1)).factorial_ne_zero
    rw [hf_pm1, hf_pm]
    field_simp [hpm_ne, hpm1_ne, hfac_ne]
  have hcomb_sum :
      ((-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
          ∑ k ∈ range m, (-1 : ℝ) ^ (k + 1) * (2 * (k : ℝ) + 1) *
            assocLegendreFirst (k : ℝ) (-((m + 1 : ℕ) : ℝ)) x +
        (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
          ((-1 : ℝ) ^ (m + 1) * (2 * (m : ℝ) + 1) *
            assocLegendreFirst (m : ℝ) (-((m + 1 : ℕ) : ℝ)) x)) +
        (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
          ∑ k ∈ range (p - (m + 1)), (-1 : ℝ) ^ ((k + m + 1) + 1) *
            (2 * ((k + m + 1 : ℕ) : ℝ) + 1) *
            assocLegendreFirst ((k + m + 1 : ℕ) : ℝ) (-((m + 1 : ℕ) : ℝ)) x =
      (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
        ∑ j ∈ range p, (-1 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 1) *
          assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x := by
    let g : ℕ → ℝ := fun j ↦
      (-1 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 1) *
        assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x
    have hshift :
        ∑ k ∈ range (p - (m + 1)), g (k + m + 1) = ∑ j ∈ Ico (m + 1) p, g j := by
      refine sum_bij (fun k _ ↦ k + m + 1) (fun k hk ↦ ?_) (fun k1 _ k2 _ h ↦ ?_)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · rw [mem_range] at hk; rw [mem_Ico]; omega
      · omega
      · rw [mem_Ico] at hj; refine ⟨j - (m + 1), mem_range.mpr (by omega), by omega⟩
    have hleft : ∑ k ∈ range m, g k + g m = ∑ j ∈ Ico 0 (m + 1), g j := by
      rw [← sum_range_succ, range_eq_Ico]
    change (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) * ∑ k ∈ range m, g k +
        (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) * g m +
        (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
          ∑ k ∈ range (p - (m + 1)), g (k + m + 1) =
      (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) * ∑ j ∈ range p, g j
    rw [← mul_add, hleft, ← mul_add, hshift,
      sum_Ico_consecutive g (by omega : 0 ≤ m + 1) hpm, ← range_eq_Ico]
  have hT_simp :
      (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
          ∑ j ∈ range p, (-1 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 1) *
            assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x =
        (assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x +
          assocLegendreFirst ((p - 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x) /
          (((p : ℝ) - m) * (x + 1)) := by
    have hxp1_ne : x + 1 ≠ 0 := by linarith
    have htel := sum_neg_one_pow_two_mul_add_one_assocLegendreFirst_neg p m hp1 hx
    have hsum_eq :
        ∑ j ∈ range p, (-1 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 1) *
            assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x =
          (-1 : ℝ) ^ p *
            (((p : ℝ) + m + 1) * assocLegendreFirst (p : ℝ) (-((m + 1 : ℕ) : ℝ)) x +
              ((p : ℝ) - m - 1) *
                assocLegendreFirst ((p - 1 : ℕ) : ℝ) (-((m + 1 : ℕ) : ℝ)) x) / (x + 1) :=
      eq_div_of_mul_eq hxp1_ne (by linear_combination htel)
    have hPp : ((p : ℝ) + m + 1) * assocLegendreFirst (p : ℝ) (-((m + 1 : ℕ) : ℝ)) x =
        (((p - (m + 1))! : ℝ) / ((p + m)! : ℝ)) *
          assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x := by
      rw [assocLegendreFirst_natCast_neg_natCast hpm hx, show p + (m + 1) = (p + m) + 1 by omega,
        Nat.factorial_succ]
      have hfac1 : ((p + m + 1 : ℕ) : ℝ) = (p : ℝ) + m + 1 := by push_cast; ring
      have hfac_ne : (((p + m)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p + m).factorial_ne_zero
      have hp1_ne : (p : ℝ) + m + 1 ≠ 0 := by positivity
      rw [Nat.cast_mul, hfac1]
      field_simp [hfac_ne, hp1_ne]
    have hPpm1 : ((p : ℝ) - m - 1) *
          assocLegendreFirst ((p - 1 : ℕ) : ℝ) (-((m + 1 : ℕ) : ℝ)) x =
        (((p - (m + 1))! : ℝ) / ((p + m)! : ℝ)) *
          assocLegendreFirst ((p - 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x := by
      by_cases heq : m + 1 = p
      · have hzero : (p : ℝ) - m - 1 = 0 := by
          have : (m : ℝ) + 1 = p := by exact_mod_cast heq
          linarith
        have hPm : assocLegendreFirst ((p - 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x = 0 := by
          rw [heq]
          exact assocLegendreFirst_natCast_eq_zero_of_lt (Nat.sub_lt hp1 Nat.one_pos) hx
        rw [hzero, zero_mul, hPm, mul_zero]
      · have hlt : m + 1 ≤ p - 1 := by omega
        rw [assocLegendreFirst_natCast_neg_natCast hlt hx,
          show p - 1 + (m + 1) = p + m by omega,
          show p - 1 - (m + 1) = (p - (m + 1)) - 1 by omega]
        have hsub : p - (m + 1) = (p - (m + 1) - 1) + 1 := by omega
        have hfac : (((p - (m + 1))! : ℕ) : ℝ) =
            ((p : ℝ) - m - 1) * (((p - (m + 1) - 1)! : ℕ) : ℝ) := by
          conv_lhs => rw [hsub, Nat.factorial_succ]
          rw [Nat.cast_mul, ← hsub, Nat.cast_sub hpm, Nat.cast_add, Nat.cast_one]
          ring
        have hfac_ne : (((p + m)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p + m).factorial_ne_zero
        rw [hfac]
        field_simp [hfac_ne]
    rw [hsum_eq, hPp, hPpm1]
    have h2sq : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hfac_pm : (((p - m)! : ℕ) : ℝ) = ((p : ℝ) - m) * ((p - (m + 1))! : ℝ) := by
      have hsub : p - m = (p - (m + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub hpm, Nat.cast_add, Nat.cast_one]
      ring
    have hfac1_ne : (((p + m)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p + m).factorial_ne_zero
    have hfac2_ne : (((p - (m + 1))! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (p - (m + 1)).factorial_ne_zero
    have hpm_ne : (p : ℝ) - m ≠ 0 := by
      have : (m : ℝ) + 1 ≤ p := by exact_mod_cast hpm
      linarith
    rw [hfac_pm]
    calc (-1 : ℝ) ^ p * (((p + m)! : ℝ) / (((p : ℝ) - m) * ((p - (m + 1))! : ℝ))) *
          ((-1 : ℝ) ^ p * ((((p - (m + 1))! : ℝ) / ((p + m)! : ℝ)) *
              assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x +
            (((p - (m + 1))! : ℝ) / ((p + m)! : ℝ)) *
              assocLegendreFirst ((p - 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x) / (x + 1))
        = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ p) *
            ((assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x +
              assocLegendreFirst ((p - 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x) /
                (((p : ℝ) - m) * (x + 1))) := by
          field_simp [hfac1_ne, hfac2_ne, hpm_ne, hxp1_ne]
      _ = (assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x +
            assocLegendreFirst ((p - 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x) /
            (((p : ℝ) - m) * (x + 1)) := by rw [h2sq, one_mul]
  let S1 : ℝ :=
    (-1 : ℝ) ^ (p + m) * ∑ k ∈ range (p - (m + 1)), (-1 : ℝ) ^ (k + 1) *
      ((2 * ((k + 1 : ℕ) : ℝ) + 2 * (m : ℝ) + 1) *
        (1 + (((k + 1)! : ℕ) : ℝ) * ((p + m)! : ℝ) /
          ((((k + 1 + 2 * m)! : ℕ) : ℝ) * ((p - m)! : ℝ))) /
        (((p : ℝ) - m - ((k + 1 : ℕ) : ℝ)) * ((p : ℝ) + m + ((k + 1 : ℕ) : ℝ) + 1))) *
      assocLegendreFirst (((k + 1) + m : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x
  let S1' : ℝ :=
    (-1 : ℝ) ^ (p + (m + 1)) * ∑ k ∈ range (p - (m + 1)), (-1 : ℝ) ^ k *
      ((2 * (k : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) + 1) *
        (1 + (k ! : ℝ) * ((p + (m + 1))! : ℝ) /
          ((((k + 2 * (m + 1))! : ℕ) : ℝ) * ((p - (m + 1))! : ℝ))) /
        (((p : ℝ) - ((m + 1 : ℕ) : ℝ) - k) * ((p : ℝ) + ((m + 1 : ℕ) : ℝ) + k + 1))) *
      assocLegendreFirst ((k + (m + 1) : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x
  let S2 : ℝ :=
    (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
      ∑ k ∈ range m, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
        (((k : ℝ) - m) * ((k : ℝ) + m + 1) * assocLegendreFirst (k : ℝ) (-((m + 1 : ℕ) : ℝ)) x)
  let S2' : ℝ :=
    (-1 : ℝ) ^ p * (((p + (m + 1))! : ℝ) / ((p - (m + 1))! : ℝ)) *
      ∑ k ∈ range m, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
        assocLegendreFirst (k : ℝ) (-((m + 1 : ℕ) : ℝ)) x
  let M : ℝ :=
    (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
      ((-1 : ℝ) ^ m * (2 * (m : ℝ) + 1) * assocLegendreFirst (m : ℝ) (-((m + 1 : ℕ) : ℝ)) x)
  have hS1_eq :
      S1 - S1' = (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
        ∑ k ∈ range (p - (m + 1)), (-1 : ℝ) ^ ((k + m + 1) + 1) *
          (2 * ((k + m + 1 : ℕ) : ℝ) + 1) *
          assocLegendreFirst ((k + m + 1 : ℕ) : ℝ) (-((m + 1 : ℕ) : ℝ)) x := by
    dsimp only [S1, S1']
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k hk ↦ szmytkowskiRhs_sum1_term_sub p m k hpm (mem_range.mp hk) hx
  have hS2_eq :
      S2 - S2' = (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
        ∑ k ∈ range m, (-1 : ℝ) ^ (k + 1) * (2 * (k : ℝ) + 1) *
          assocLegendreFirst (k : ℝ) (-((m + 1 : ℕ) : ℝ)) x := by
    dsimp only [S2, S2']
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k hk ↦ szmytkowskiRhs_sum2_term_sub p m k hpm (mem_range.mp hk) x
  have hpowm : -((-1 : ℝ) ^ m) = (-1 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hcomb_eq : (S1 - S1') + (S2 - S2' - M) =
      (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
        ∑ j ∈ range p, (-1 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 1) *
          assocLegendreFirst (j : ℝ) (-((m + 1 : ℕ) : ℝ)) x := by
    have hM_eq : S2 - S2' - M =
        (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
            ∑ k ∈ range m, (-1 : ℝ) ^ (k + 1) * (2 * (k : ℝ) + 1) *
              assocLegendreFirst (k : ℝ) (-((m + 1 : ℕ) : ℝ)) x +
          (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
            ((-1 : ℝ) ^ (m + 1) * (2 * (m : ℝ) + 1) *
              assocLegendreFirst (m : ℝ) (-((m + 1 : ℕ) : ℝ)) x) := by
      dsimp only [M]; rw [hS2_eq, ← hpowm]; ring
    rw [hS1_eq, hM_eq]; linear_combination hcomb_sum
  have hdiff_split :
      raiseOp m (szmytkowskiRhs p m) x - szmytkowskiRhs p (m + 1) x =
        (Real.sqrt (x ^ 2 - 1) / (x + 1) * assocLegendreFirst (p : ℝ) (m : ℝ) x -
          1 / ((p : ℝ) - m) * assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x) +
        ((S1 - S1') + (S2 - S2' - M)) := by
    rw [hraise_rhs, hdig]; dsimp only [szmytkowskiRhs]; rw [hsum1_split, hsum2_split]
    dsimp only [S1, S1', S2, S2', M]; ring
  have hbd := legendre_boundary_cancel p m hpm hx
  have hxp1_ne : x + 1 ≠ 0 := by linarith
  have hpm_ne : (p : ℝ) - m ≠ 0 := by
    have : (m : ℝ) + 1 ≤ p := by exact_mod_cast hpm
    linarith
  have hPm_cancel :
      (Real.sqrt (x ^ 2 - 1) / (x + 1) * assocLegendreFirst (p : ℝ) (m : ℝ) x -
          1 / ((p : ℝ) - m) * assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x) +
        (assocLegendreFirst (p : ℝ) ((m + 1 : ℕ) : ℝ) x +
          assocLegendreFirst ((p - 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) x) /
          (((p : ℝ) - m) * (x + 1)) = 0 := by
    have hdiv := congrArg (· / (x + 1)) hbd
    rw [zero_div] at hdiv; rw [← hdiv]; field_simp [hxp1_ne, hpm_ne]; ring
  apply eq_of_sub_eq_zero; rw [hdiff_split, hcomb_eq, hT_simp]; exact hPm_cancel

/-- Szmytkowski degree derivative for `0 ≤ m ≤ p` on `(1, ∞)`:
$$\left[\frac{\partial}{\partial \nu} P_\nu^m(x)\right]_{\nu = p} =
P_p^m(x)\log\frac{x + 1}{2} +
\bigl[2\psi(2p + 1) - \psi(p + 1) - \psi(p - m + 1)\bigr]P_p^m(x) +
(-1)^{p+m} \sum_{k = 0}^{p - m - 1} (-1)^k
  \frac{(2k + 2m + 1)\left[1 + \frac{k!(p+m)!}{(k+2m)!(p-m)!}\right]}{(p - m - k)(p + m + k + 1)}
  P_{k + m}^m(x) +
(-1)^p \frac{(p+m)!}{(p-m)!} \sum_{k = 0}^{m - 1} (-1)^k
  \frac{2k + 1}{(p - k)(p + k + 1)} P_k^{-m}(x).$$ -/
theorem deriv_assocLegendreFirst_degree_natCast_of_le {p m : ℕ} (hmp : m ≤ p)
    {x : ℝ} (hx : 1 < x) :
    deriv (fun ν : ℝ ↦ assocLegendreFirst ν (m : ℝ) x) (p : ℝ) =
      assocLegendreFirst (p : ℝ) (m : ℝ) x * Real.log ((x + 1) / 2) +
        (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1) -
          Real.digamma ((p : ℝ) - m + 1)) *
          assocLegendreFirst (p : ℝ) (m : ℝ) x +
        (-1 : ℝ) ^ (p + m) *
          ∑ k ∈ range (p - m), (-1 : ℝ) ^ k *
            ((2 * (k : ℝ) + 2 * (m : ℝ) + 1) *
              (1 + (k ! : ℝ) * ((p + m)! : ℝ) / (((k + 2 * m)! : ℝ) * ((p - m)! : ℝ))) /
              (((p : ℝ) - m - k) * ((p : ℝ) + m + k + 1))) *
            assocLegendreFirst ((k + m : ℕ) : ℝ) (m : ℝ) x +
        (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
          ∑ k ∈ range m, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) (-(m : ℝ)) x := by
  change deriv (fun ν : ℝ ↦ assocLegendreFirst ν (m : ℝ) x) (p : ℝ) = szmytkowskiRhs p m x
  induction m generalizing x with
  | zero =>
    have h0 := deriv_assocLegendreFirst_degree_natCast_zero p hx
    simp only [szmytkowskiRhs, Nat.cast_zero, Nat.sub_zero, sub_zero, add_zero, mul_zero,
      range_zero, sum_empty, neg_zero]
    have hfac : ∀ k : ℕ, 1 + (k ! : ℝ) * (p ! : ℝ) / ((k ! : ℝ) * (p ! : ℝ)) = 2 := fun k ↦ by
      have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hp : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
      field_simp [hk, hp]; ring
    have hsum :
        (-1 : ℝ) ^ p * ∑ k ∈ range p, (-1 : ℝ) ^ k *
            ((2 * (k : ℝ) + 1) * (1 + (k ! : ℝ) * (p ! : ℝ) / ((k ! : ℝ) * (p ! : ℝ))) /
              (((p : ℝ) - k) * ((p : ℝ) + k + 1))) *
            assocLegendreFirst (k : ℝ) 0 x =
          2 * (-1 : ℝ) ^ p * ∑ k ∈ range p, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) 0 x := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [hfac k]
      ring
    rw [h0, hsum]
    ring
  | succ m ih =>
    have hmp' : m ≤ p := Nat.le_of_succ_le hmp
    rw [deriv_assocLegendreFirst_degree_succ_eq_raiseOp p m hx]
    have hev : (fun y : ℝ ↦ deriv (fun ν : ℝ ↦ assocLegendreFirst ν (m : ℝ) y) (p : ℝ)) =ᶠ[𝓝 x]
        szmytkowskiRhs p m := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih hmp' hy
    have hder_eq :
        deriv (fun y : ℝ ↦ deriv (fun ν : ℝ ↦ assocLegendreFirst ν (m : ℝ) y) (p : ℝ)) x =
          deriv (szmytkowskiRhs p m) x := hev.deriv_eq
    have hval_eq : deriv (fun ν : ℝ ↦ assocLegendreFirst ν (m : ℝ) x) (p : ℝ) =
        szmytkowskiRhs p m x := ih hmp' hx
    have hraise_eq :
        raiseOp m (fun y : ℝ ↦ deriv (fun ν : ℝ ↦ assocLegendreFirst ν (m : ℝ) y) (p : ℝ)) x =
          raiseOp m (szmytkowskiRhs p m) x := by
      simp only [raiseOp, hder_eq, hval_eq]
    rw [hraise_eq, szmytkowskiRhs_step p m hmp hx]

/-- Szmytkowski degree derivative for equal integer order and degree `m = p` on `(1, ∞)`:
$$\left[\frac{\partial}{\partial \nu} P_\nu^p(x)\right]_{\nu = p} =
P_p^p(x)\log\frac{x + 1}{2} +
\bigl[2\psi(2p + 1) - \psi(p + 1) + \gamma\bigr]P_p^p(x) +
(-1)^p (2p)! \sum_{k = 0}^{p - 1} (-1)^k
  \frac{2k + 1}{(p - k)(p + k + 1)} P_k^{-p}(x).$$ -/
theorem deriv_assocLegendreFirst_degree_natCast_self (p : ℕ) {x : ℝ} (hx : 1 < x) :
    deriv (fun ν : ℝ ↦ assocLegendreFirst ν (p : ℝ) x) (p : ℝ) =
      assocLegendreFirst (p : ℝ) (p : ℝ) x * Real.log ((x + 1) / 2) +
        (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1) +
          Real.eulerMascheroniConstant) *
          assocLegendreFirst (p : ℝ) (p : ℝ) x +
        (-1 : ℝ) ^ p * ((2 * p)! : ℝ) *
          ∑ k ∈ range p, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * assocLegendreFirst (k : ℝ) (-(p : ℝ)) x := by
  have h := deriv_assocLegendreFirst_degree_natCast_of_le (le_refl p) hx
  simp only [Nat.sub_self, range_zero, sum_empty, mul_zero, add_zero, sub_self, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one, show p + p = 2 * p by omega,
    Real.digamma_one] at h
  simpa [sub_neg_eq_add] using h

end Real
