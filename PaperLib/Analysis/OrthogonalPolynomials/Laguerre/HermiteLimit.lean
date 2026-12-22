module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite

import Mathlib.LinearAlgebra.Lagrange

/-!
# Hermite Scaling Limit of Generalized Laguerre Polynomials

This module establishes the asymptotic scaling limit taking generalized Laguerre polynomials
`Polynomial.genLaguerre` to physicists' Hermite polynomials `PaperLib.Polynomial.physicistsHermite`,
together with a universe-polymorphic pointwise-to-coefficient convergence criterion for
bounded-degree polynomials over topological fields via Lagrange interpolation.

1. **Hermite scaling limit of generalized Laguerre polynomials**: as `α → +∞` and `z → z₀` along
   any filter `F`, `(2 / α)^(n / 2) * L_n^{(α)}(α + √(2α) z)` converges to
   `((-1)^n / n!) * H_n(z₀)`, proved by two-step induction using the Laguerre and Hermite
   three-term recurrences.
2. **Pointwise-to-coefficient convergence for bounded-degree polynomials**: if `(P t).natDegree`
   is eventually at most `d`, `P₀.natDegree ≤ d`, and `(P t).eval x → P₀.eval x` on a finset of
   `d + 1` nodes in a topological field `K`, then `(P t).coeff j → P₀.coeff j` for every `j : ℕ`.

## Main declarations

* `Polynomial.tendsto_genLaguerre_to_physicistsHermite`: general filter limit from
  `Polynomial.genLaguerre` to `PaperLib.Polynomial.physicistsHermite`.
* `Polynomial.tendsto_genLaguerre_to_physicistsHermite_const`,
  `Polynomial.tendsto_genLaguerre_to_physicistsHermite_one`: constant-argument and `n = 1`
  specializations.
* `Polynomial.tendsto_coeff_of_tendsto_eval`: pointwise-to-coefficient filter convergence for
  polynomials of bounded degree over a topological field.
* `Polynomial.tendsto_coeff_of_tendsto_eval_linear`: two-node specialization on `{0, 1}` for
  polynomials of `natDegree ≤ 1`.

## References

* S. M. Nagiyev, A. M. Jafarova, E. I. Jafarov, *The Wigner function of a semiconfined harmonic
  oscillator model with a position-dependent effective mass*, arXiv:2302.12673 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset Filter
open scoped Nat Topology

namespace Polynomial

/-! ### 1. Hermite Scaling Limit of Generalized Laguerre Polynomials -/

section HermiteLimit

private lemma sqrt_two_div_mul_sqrt_two_mul {a : ℝ} (ha : 0 < a) :
    Real.sqrt (2 / a) * Real.sqrt (2 * a) = 2 := by
  rw [← Real.sqrt_mul (by positivity)]
  have hmul : 2 / a * (2 * a) = 4 := by field_simp [ha.ne']; norm_num
  rw [hmul]
  exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

/-- **Hermite scaling limit of generalized Laguerre polynomials**: for any filter `F` along which
`α → +∞` and `z → z₀`, `(2 / α) ^ (n / 2) * L_n^{(α)}(α + √(2α) z)` converges to
`((-1)^n / n!) * H_n(z₀)`. -/
theorem tendsto_genLaguerre_to_physicistsHermite {ι : Type*} {F : Filter ι} (n : ℕ)
    {α z : ι → ℝ} {z₀ : ℝ} (hα : Tendsto α F atTop) (hz : Tendsto z F (𝓝 z₀)) :
    Tendsto (fun t ↦ (2 / α t) ^ ((n : ℝ) / 2) *
        (genLaguerre ℝ (α t) n).eval (α t + Real.sqrt (2 * α t) * z t))
      F (𝓝 ((-1 : ℝ) ^ n / (n ! : ℝ) * aeval z₀ (physicistsHermite n))) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, genLaguerre_zero, eval_one, mul_one,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, physicistsHermite_zero, map_one]
    exact tendsto_const_nhds
  | one =>
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (2 / α t)) F (𝓝 0) := by
      have hdiv : Tendsto (fun t ↦ 2 / α t) F (𝓝 0) := tendsto_const_nhds.div_atTop hα
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hdiv
    have hlim : Tendsto (fun t ↦ Real.sqrt (2 / α t) - 2 * z t) F (𝓝 (-2 * z₀)) := by
      simpa using hsqrt.sub (tendsto_const_nhds.mul hz)
    have hfin : (-1 : ℝ) ^ 1 / (1 ! : ℝ) * aeval z₀ (physicistsHermite 1) = -2 * z₀ := by
      rw [physicistsHermite_one]
      simp [map_ofNat]
    rw [hfin]
    refine hlim.congr' ?_
    filter_upwards [hα.eventually (eventually_gt_atTop (0 : ℝ))] with t ht
    have h2 : Real.sqrt (2 / α t) * Real.sqrt (2 * α t) = 2 :=
      sqrt_two_div_mul_sqrt_two_mul ht
    rw [genLaguerre_one, eval_sub, eval_C, eval_X, Nat.cast_one, ← Real.sqrt_eq_rpow]
    linear_combination z t * h2
  | more n ih0 ih1 =>
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (2 / α t)) F (𝓝 0) := by
      have hdiv : Tendsto (fun t ↦ 2 / α t) F (𝓝 0) := tendsto_const_nhds.div_atTop hα
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hdiv
    have hcoef1 : Tendsto (fun t ↦ (2 * (n : ℝ) + 3) * Real.sqrt (2 / α t) - 2 * z t)
        F (𝓝 (-2 * z₀)) := by
      have h1 : Tendsto (fun t ↦ (2 * (n : ℝ) + 3) * Real.sqrt (2 / α t)) F (𝓝 0) := by
        simpa using hsqrt.const_mul (2 * (n : ℝ) + 3)
      simpa using h1.sub (hz.const_mul 2)
    have hcoef2 : Tendsto (fun t ↦ 2 + 2 * ((n : ℝ) + 1) / α t) F (𝓝 2) := by
      have hdiv : Tendsto (fun t ↦ 2 * ((n : ℝ) + 1) / α t) F (𝓝 0) :=
        tendsto_const_nhds.div_atTop hα
      simpa using tendsto_const_nhds.add hdiv
    have hcomb : Tendsto (fun t ↦
        (((2 * (n : ℝ) + 3) * Real.sqrt (2 / α t) - 2 * z t) *
            ((2 / α t) ^ (((n + 1 : ℕ) : ℝ) / 2) *
              (genLaguerre ℝ (α t) (n + 1)).eval (α t + Real.sqrt (2 * α t) * z t)) -
          (2 + 2 * ((n : ℝ) + 1) / α t) *
            ((2 / α t) ^ ((n : ℝ) / 2) *
              (genLaguerre ℝ (α t) n).eval (α t + Real.sqrt (2 * α t) * z t))) /
          ((n : ℝ) + 2))
        F (𝓝 (((-2 * z₀) * ((-1 : ℝ) ^ (n + 1) / ((n + 1)! : ℝ) *
            aeval z₀ (physicistsHermite (n + 1))) -
          2 * ((-1 : ℝ) ^ n / (n ! : ℝ) * aeval z₀ (physicistsHermite n))) /
            ((n : ℝ) + 2))) :=
      ((hcoef1.mul ih1).sub (hcoef2.mul ih0)).div_const ((n : ℝ) + 2)
    have htarget :
        ((-2 * z₀) * ((-1 : ℝ) ^ (n + 1) / ((n + 1)! : ℝ) *
            aeval z₀ (physicistsHermite (n + 1))) -
          2 * ((-1 : ℝ) ^ n / (n ! : ℝ) * aeval z₀ (physicistsHermite n))) /
            ((n : ℝ) + 2) =
        (-1 : ℝ) ^ (n + 2) / ((n + 2)! : ℝ) * aeval z₀ (physicistsHermite (n + 2)) := by
      rw [aeval_physicistsHermite_add_two, Nat.factorial_succ (n + 1), Nat.factorial_succ n]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
      have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      push_cast
      rw [pow_succ, pow_succ]
      field_simp
      ring
    rw [htarget] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hα.eventually (eventually_gt_atTop (0 : ℝ))] with t ht
    have hpos : 0 < 2 / α t := div_pos zero_lt_two ht
    have hrpow1 : (2 / α t) ^ (((n + 2 : ℕ) : ℝ) / 2) =
        Real.sqrt (2 / α t) * (2 / α t) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
      congr 1
      push_cast
      ring
    have hrpow2 : (2 / α t) ^ (((n + 2 : ℕ) : ℝ) / 2) =
        (2 / α t) * (2 / α t) ^ ((n : ℝ) / 2) := by
      conv_rhs => enter [1]; rw [← Real.rpow_one (2 / α t)]
      rw [← Real.rpow_add hpos]
      congr 1
      push_cast
      ring
    have h2 : Real.sqrt (2 / α t) * Real.sqrt (2 * α t) = 2 :=
      sqrt_two_div_mul_sqrt_two_mul ht
    have hrec := congrArg (eval (α t + Real.sqrt (2 * α t) * z t))
      (genLaguerre_mul_add_two ℝ (α t) n)
    simp only [eval_sub, eval_mul, eval_C, eval_X] at hrec
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [div_eq_iff hn2_ne]
    calc (((2 * (n : ℝ) + 3) * Real.sqrt (2 / α t) - 2 * z t) *
            ((2 / α t) ^ (((n + 1 : ℕ) : ℝ) / 2) *
              (genLaguerre ℝ (α t) (n + 1)).eval (α t + Real.sqrt (2 * α t) * z t)) -
          (2 + 2 * ((n : ℝ) + 1) / α t) *
            ((2 / α t) ^ ((n : ℝ) / 2) *
              (genLaguerre ℝ (α t) n).eval (α t + Real.sqrt (2 * α t) * z t)))
        = (2 * (n : ℝ) + (α t) + 3 - (α t + Real.sqrt (2 * α t) * z t)) *
            (Real.sqrt (2 / α t) * (2 / α t) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
              (genLaguerre ℝ (α t) (n + 1)).eval (α t + Real.sqrt (2 * α t) * z t) -
          ((n : ℝ) + α t + 1) * ((2 / α t) * (2 / α t) ^ ((n : ℝ) / 2)) *
              (genLaguerre ℝ (α t) n).eval (α t + Real.sqrt (2 * α t) * z t) := by
          have hterm1 : ((2 * (n : ℝ) + 3) * Real.sqrt (2 / α t) - 2 * z t) *
                (2 / α t) ^ (((n + 1 : ℕ) : ℝ) / 2) =
              (2 * (n : ℝ) + α t + 3 - (α t + Real.sqrt (2 * α t) * z t)) *
                (Real.sqrt (2 / α t) * (2 / α t) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
            linear_combination z t * (2 / α t) ^ (((n + 1 : ℕ) : ℝ) / 2) * h2
          have hterm2 : 2 + 2 * ((n : ℝ) + 1) / α t = ((n : ℝ) + α t + 1) * (2 / α t) := by
            field_simp [ht.ne']
            ring
          rw [← mul_assoc _ ((2 / α t) ^ (((n + 1 : ℕ) : ℝ) / 2)), hterm1,
            ← mul_assoc _ (2 / α t), hterm2]
          ring
      _ = (2 / α t) ^ (((n + 2 : ℕ) : ℝ) / 2) *
            ((2 * (n : ℝ) + α t + 3 - (α t + Real.sqrt (2 * α t) * z t)) *
              (genLaguerre ℝ (α t) (n + 1)).eval (α t + Real.sqrt (2 * α t) * z t) -
            ((n : ℝ) + α t + 1) *
              (genLaguerre ℝ (α t) n).eval (α t + Real.sqrt (2 * α t) * z t)) := by
          rw [← hrpow1, ← hrpow2]; ring
      _ = (2 / α t) ^ (((n + 2 : ℕ) : ℝ) / 2) *
            (((n : ℝ) + 2) *
              (genLaguerre ℝ (α t) (n + 2)).eval (α t + Real.sqrt (2 * α t) * z t)) := by
          rw [← hrec]
      _ = _ := by ring

/-- Constant-argument specialization of `tendsto_genLaguerre_to_physicistsHermite`:
`(2 / α) ^ (n / 2) * L_n^{(α)}(α + √(2α) z₀) → ((-1)^n / n!) * H_n(z₀)` as `α → +∞`. -/
theorem tendsto_genLaguerre_to_physicistsHermite_const (n : ℕ) (z₀ : ℝ) :
    Tendsto (fun α : ℝ ↦ (2 / α) ^ ((n : ℝ) / 2) *
        (genLaguerre ℝ α n).eval (α + Real.sqrt (2 * α) * z₀))
      atTop (𝓝 ((-1 : ℝ) ^ n / (n ! : ℝ) * aeval z₀ (physicistsHermite n))) :=
  tendsto_genLaguerre_to_physicistsHermite n tendsto_id tendsto_const_nhds

/-- Degree-one specialization of `tendsto_genLaguerre_to_physicistsHermite_const`:
`(2 / α) ^ (1 / 2) * L_1^{(α)}(α + √(2α) z₀) → -2 z₀` as `α → +∞`. -/
theorem tendsto_genLaguerre_to_physicistsHermite_one (z₀ : ℝ) :
    Tendsto (fun α : ℝ ↦ (2 / α) ^ ((1 : ℝ) / 2) *
        (genLaguerre ℝ α 1).eval (α + Real.sqrt (2 * α) * z₀))
      atTop (𝓝 (-2 * z₀)) := by
  have h := tendsto_genLaguerre_to_physicistsHermite_const 1 z₀
  rw [physicistsHermite_one] at h
  simpa [map_ofNat] using h

end HermiteLimit

/-! ### 2. Pointwise-to-Coefficient Convergence for Bounded-Degree Polynomials -/

section CoeffConvergence

private lemma coeff_eq_sum_eval_mul_lagrange_basis {K : Type*} [Field K] [DecidableEq K]
    {d : ℕ} {Q : K[X]} (hQ : Q.natDegree ≤ d) {s : Finset K} (hs : s.card = d + 1) (j : ℕ) :
    Q.coeff j = ∑ x ∈ s, Q.eval x * (Lagrange.basis s id x).coeff j := by
  have hdeg : Q.degree < s.card := by
    rw [hs, Nat.cast_withBot]
    exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hQ)).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
  have hinj : Set.InjOn (id : K → K) s := Function.injective_id.injOn
  conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg, Lagrange.interpolate_apply]
  rw [finsetSum_coeff]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [coeff_C_mul, id_eq]

/-- **Pointwise-to-coefficient convergence for bounded-degree polynomials**: if `(P t).natDegree`
is eventually at most `d` along a filter `F`, `P₀.natDegree ≤ d`, and `(P t).eval x` converges to
`P₀.eval x` on a finset `s` of `d + 1` nodes in a topological field `K`, then every coefficient
`(P t).coeff j` converges to `P₀.coeff j` along `F`. -/
theorem tendsto_coeff_of_tendsto_eval {ι K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {F : Filter ι} {d : ℕ} {P : ι → K[X]} {P₀ : K[X]}
    (hPdeg : ∀ᶠ t in F, (P t).natDegree ≤ d) (hP₀deg : P₀.natDegree ≤ d)
    {s : Finset K} (hs : s.card = d + 1)
    (heval : ∀ x ∈ s, Tendsto (fun t ↦ (P t).eval x) F (𝓝 (P₀.eval x))) (j : ℕ) :
    Tendsto (fun t ↦ (P t).coeff j) F (𝓝 (P₀.coeff j)) := by
  classical
  have hsum : Tendsto (fun t ↦ ∑ x ∈ s, (P t).eval x * (Lagrange.basis s id x).coeff j) F
      (𝓝 (∑ x ∈ s, P₀.eval x * (Lagrange.basis s id x).coeff j)) := by
    let w : K → K := fun x ↦ (Lagrange.basis s id x).coeff j
    have hind : ∀ u : Finset K, u ⊆ s →
        Tendsto (fun t ↦ ∑ x ∈ u, (P t).eval x * w x) F (𝓝 (∑ x ∈ u, P₀.eval x * w x)) := by
      intro u hu
      induction u using Finset.induction_on with
      | empty => simp only [sum_empty]; exact tendsto_const_nhds
      | insert a u ha ih =>
        simp only [sum_insert ha]
        exact ((heval a (hu (mem_insert_self a u))).mul_const (w a)).add
          (ih (Subset.trans (subset_insert a u) hu))
    exact hind s Subset.rfl
  rw [← coeff_eq_sum_eval_mul_lagrange_basis hP₀deg hs j] at hsum
  refine hsum.congr' ?_
  filter_upwards [hPdeg] with t ht
  exact (coeff_eq_sum_eval_mul_lagrange_basis ht hs j).symm

/-- Two-node specialization of `tendsto_coeff_of_tendsto_eval` on `{0, 1}` for polynomials of
`natDegree ≤ 1` over a topological field: convergence of `eval 0` and `eval 1` implies convergence
of every coefficient. -/
theorem tendsto_coeff_of_tendsto_eval_linear {ι K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {F : Filter ι} {P : ι → K[X]} {P₀ : K[X]}
    (hPdeg : ∀ᶠ t in F, (P t).natDegree ≤ 1) (hP₀deg : P₀.natDegree ≤ 1)
    (heval0 : Tendsto (fun t ↦ (P t).eval 0) F (𝓝 (P₀.eval 0)))
    (heval1 : Tendsto (fun t ↦ (P t).eval 1) F (𝓝 (P₀.eval 1))) (j : ℕ) :
    Tendsto (fun t ↦ (P t).coeff j) F (𝓝 (P₀.coeff j)) := by
  classical
  refine tendsto_coeff_of_tendsto_eval hPdeg hP₀deg (s := ({0, 1} : Finset K))
    (Finset.card_pair zero_ne_one) (fun x hx ↦ ?_) j
  rcases Finset.mem_insert.mp hx with rfl | hx1
  · exact heval0
  · rw [Finset.mem_singleton.mp hx1]
    exact heval1

end CoeffConvergence

end Polynomial
