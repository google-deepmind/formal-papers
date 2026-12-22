module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.Polynomial.Markov
import Mathlib.Topology.Algebra.Polynomial

/-!
# Positive-Ray Polynomial Bounds via Chebyshev Amplification

Hyperbolic evaluation identity for Chebyshev polynomials of the first kind and the Culiuc--Treil
origin bound for real algebraic polynomials controlled by $(1 + s)^N / s$ on $(0, \infty)$.

## Main declarations

- `Polynomial.eval_T_real_half_add_inv`: hyperbolic evaluation identity
  $T_n((r + r^{-1}) / 2) = (r^n + r^{-n}) / 2$ for $r \ne 0$.
- `Polynomial.eval_T_real_half_add_inv_le_pow`: upper bound
  $T_n((r + r^{-1}) / 2) \le r^n$ for $r \ge 1$.
- `Polynomial.degree_lt_of_abs_eval_le_add_one_pow_div`: growth bound $|p(s)| \le (1 + s)^N / s$
  on $(0, \infty)$ forces $\deg p < N$.
- `Polynomial.coeff_eq_zero_of_abs_eval_le_add_one_pow_div`: vanishing of coefficients of index
  $\ge N$ under the positive-ray bound.
- `Polynomial.eq_zero_of_abs_eval_le_inv`: the $N = 0$ boundary case $|p(s)| \le s^{-1}$ on
  $(0, \infty)$ forces $p = 0$.
- `Polynomial.abs_eval_zero_le_exp_sq_mul_sq_of_bound`: Culiuc--Treil origin bound
  $|p(0)| \le e^2 N^2$ under $|p(s)| \le (1 + s)^N / s$ on $(0, \infty)$.
- `Polynomial.abs_eval_C_one_le_add_one_div`, `Polynomial.not_forall_abs_eval_C_le_add_one_div`,
  `Polynomial.abs_eval_C_four_le_add_one_sq_div`: boundary and sharpness witnesses for $N = 1, 2$.

## References

* F. Nazarov, S. Petermichl, K. A. Škreb, S. Treil, *The matrix-weighted dyadic convex body
  maximal operator is not bounded*, arXiv:2201.10337 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

open Chebyshev (T)

section ChebyshevHyperbolic

/-- **Chebyshev hyperbolic evaluation identity**: for every $n \in \mathbb{N}$ and nonzero real
$r \ne 0$, $T_n\!\bigl((r + r^{-1}) / 2\bigr) = (r^n + r^{-n}) / 2$. -/
theorem eval_T_real_half_add_inv (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (T ℝ n).eval ((r + r⁻¹) / 2) = (r ^ n + r⁻¹ ^ n) / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hk2, Chebyshev.T_add_two, ← hk1, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X,
        ih (k + 1) (by omega), ih k (by omega)]
      have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
      have h1 : r * r⁻¹ ^ (k + 1) = r⁻¹ ^ k := by
        rw [pow_succ', ← mul_assoc, hmul, one_mul]
      have h2 : r⁻¹ * r ^ (k + 1) = r ^ k := by
        rw [pow_succ', ← mul_assoc, mul_comm r⁻¹ r, hmul, one_mul]
      calc
        2 * ((r + r⁻¹) / 2) * ((r ^ (k + 1) + r⁻¹ ^ (k + 1)) / 2) - (r ^ k + r⁻¹ ^ k) / 2
            = (r * r ^ (k + 1) + r * r⁻¹ ^ (k + 1) + r⁻¹ * r ^ (k + 1) + r⁻¹ * r⁻¹ ^ (k + 1) -
                r ^ k - r⁻¹ ^ k) / 2 := by ring
        _ = (r ^ (k + 2) + r⁻¹ ^ (k + 2)) / 2 := by
              rw [h1, h2, ← pow_succ', ← pow_succ']; ring

/-- **Chebyshev hyperbolic power bound**: for every $n \in \mathbb{N}$ and $r \ge 1$,
$T_n\!\bigl((r + r^{-1}) / 2\bigr) \le r^n$. -/
theorem eval_T_real_half_add_inv_le_pow (n : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    (T ℝ n).eval ((r + r⁻¹) / 2) ≤ r ^ n := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rw [eval_T_real_half_add_inv n hr_pos.ne']
  have hinv_le : r⁻¹ ≤ r := (inv_le_one_of_one_le₀ hr).trans hr
  have hpow : r⁻¹ ^ n ≤ r ^ n := pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) hinv_le n
  linarith

end ChebyshevHyperbolic

section PositiveRayBound

/-- **Degree bound from positive-ray rational growth**: if $p \in \mathbb{R}[X]$ satisfies
$|p(s)| \le (1 + s)^N / s$ for all $s > 0$, then $\deg p < N$. -/
theorem degree_lt_of_abs_eval_le_add_one_pow_div {N : ℕ} {p : ℝ[X]}
    (hp : ∀ s : ℝ, 0 < s → |p.eval s| ≤ (1 + s) ^ N / s) :
    p.degree < N := by
  by_cases hp0 : p = 0
  · simp [hp0]
  rw [degree_eq_natDegree hp0]
  norm_cast
  by_contra! hle
  set d := p.natDegree
  set B := ∑ k ∈ Finset.range d, |p.coeff k|
  have hlc_pos : 0 < |p.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hp0)
  have hlin : ∀ s : ℝ, 1 ≤ s → s * |p.leadingCoeff| ≤ (2 : ℝ) ^ N + B := by
    intro s hs
    have hs_pos : 0 < s := zero_lt_one.trans_le hs
    have hsplit :
        p.eval s = (∑ k ∈ Finset.range d, p.coeff k * s ^ k) + p.leadingCoeff * s ^ d := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree]
    have hlead_le : |p.leadingCoeff| * s ^ d ≤
        |p.eval s| + |∑ k ∈ Finset.range d, p.coeff k * s ^ k| := by
      have h1 : p.leadingCoeff * s ^ d = p.eval s - ∑ k ∈ Finset.range d, p.coeff k * s ^ k := by
        linarith
      calc
        |p.leadingCoeff| * s ^ d = |p.leadingCoeff * s ^ d| := by
          rw [abs_mul, abs_of_pos (pow_pos hs_pos d)]
        _ = |p.eval s - ∑ k ∈ Finset.range d, p.coeff k * s ^ k| := by rw [h1]
        _ ≤ |p.eval s| + |∑ k ∈ Finset.range d, p.coeff k * s ^ k| := abs_sub _ _
    have htail : s * |∑ k ∈ Finset.range d, p.coeff k * s ^ k| ≤ B * s ^ d := by
      calc
        s * |∑ k ∈ Finset.range d, p.coeff k * s ^ k|
            ≤ s * ∑ k ∈ Finset.range d, |p.coeff k * s ^ k| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hs_pos.le
        _ = ∑ k ∈ Finset.range d, |p.coeff k| * s ^ (k + 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [abs_mul, abs_of_pos (pow_pos hs_pos k), pow_succ']
              ring
        _ ≤ ∑ k ∈ Finset.range d, |p.coeff k| * s ^ d := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkd : k + 1 ≤ d := Finset.mem_range.mp hk
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hkd) (abs_nonneg _)
        _ = B * s ^ d := by rw [Finset.sum_mul]
    have hval : s * |p.eval s| ≤ (2 : ℝ) ^ N * s ^ d := by
      have h1 : s * |p.eval s| ≤ (1 + s) ^ N := by
        have h := hp s hs_pos
        rwa [le_div_iff₀ hs_pos, mul_comm] at h
      calc
        s * |p.eval s| ≤ (1 + s) ^ N := h1
        _ ≤ (2 * s) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
        _ = (2 : ℝ) ^ N * s ^ N := mul_pow 2 s N
        _ ≤ (2 : ℝ) ^ N * s ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hle) (by positivity)
    have hcomb : s * |p.leadingCoeff| * s ^ d ≤ ((2 : ℝ) ^ N + B) * s ^ d := by
      nlinarith [mul_le_mul_of_nonneg_left hlead_le hs_pos.le]
    exact le_of_mul_le_mul_right hcomb (pow_pos hs_pos d)
  set s₀ := max 1 (((2 : ℝ) ^ N + B + 1) / |p.leadingCoeff|)
  have hs₀_ge : 1 ≤ s₀ := le_max_left _ _
  have hs₀_mul : (2 : ℝ) ^ N + B + 1 ≤ s₀ * |p.leadingCoeff| := by
    have := (div_le_iff₀ hlc_pos).mp (le_max_right 1 (((2 : ℝ) ^ N + B + 1) / |p.leadingCoeff|))
    linarith
  linarith [hlin s₀ hs₀_ge]

/-- Coefficient vanishing corollary of `Polynomial.degree_lt_of_abs_eval_le_add_one_pow_div`:
if $|p(s)| \le (1 + s)^N / s$ for all $s > 0$, then every coefficient of index $j \ge N$ is $0$. -/
theorem coeff_eq_zero_of_abs_eval_le_add_one_pow_div {N : ℕ} {p : ℝ[X]}
    (hp : ∀ s : ℝ, 0 < s → |p.eval s| ≤ (1 + s) ^ N / s) {j : ℕ} (hj : N ≤ j) :
    p.coeff j = 0 :=
  coeff_eq_zero_of_degree_lt <|
    (degree_lt_of_abs_eval_le_add_one_pow_div hp).trans_le (WithBot.coe_le_coe.mpr hj)

/-- Boundary case $N = 0$: if $p \in \mathbb{R}[X]$ satisfies $|p(s)| \le s^{-1}$ for all $s > 0$,
then $p = 0$. -/
theorem eq_zero_of_abs_eval_le_inv {p : ℝ[X]} (hp : ∀ s : ℝ, 0 < s → |p.eval s| ≤ s⁻¹) :
    p = 0 := by
  have hdeg := degree_lt_of_abs_eval_le_add_one_pow_div (N := 0) (p := p) fun s hs ↦ by
    simpa [pow_zero, one_div] using hp s hs
  by_contra hp0
  rw [degree_eq_natDegree hp0] at hdeg
  exact not_lt_of_ge (Nat.zero_le p.natDegree) (WithBot.coe_lt_coe.mp hdeg)

private lemma natDegree_transform_le {N : ℕ} (p : ℝ[X]) :
    (∑ k ∈ Finset.range N, C (p.coeff k) * (1 - X) ^ k * X ^ (N - 1 - k)).natDegree ≤ N - 1 := by
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkN : k ≤ N - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
  have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have h1 : (C (p.coeff k) * (1 - X) ^ k).natDegree ≤ k :=
    natDegree_mul_le.trans (by simpa using natDegree_pow_le.trans (Nat.mul_le_mul_left k h1X))
  have h2 : (X ^ (N - 1 - k) : ℝ[X]).natDegree ≤ N - 1 - k := by simp
  exact natDegree_mul_le.trans (by omega)

private lemma eval_T_subinterval_le_exp_sq {N : ℕ} (hN : 2 ≤ N) :
    (T ℝ ((N - 1 : ℕ) : ℤ)).eval (2 * (1 - 0) / (1 - ((N : ℝ) ^ 2)⁻¹ - 0) - 1) ≤ Real.exp 2 := by
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by positivity
  set x : ℝ := (N : ℝ)⁻¹
  have hx_lt1 : x < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
  have h1x_add : 0 < 1 + x := by positivity
  have h1x2_pos : 0 < 1 - x ^ 2 := by nlinarith [inv_pos.mpr hN_pos]
  set r : ℝ := (1 + x) / (1 - x)
  have hr_ge1 : 1 ≤ r := (one_le_div h1x_pos).mpr (by linarith [inv_pos.mpr hN_pos])
  have harg : 2 * (1 - 0) / (1 - ((N : ℝ) ^ 2)⁻¹ - 0) - 1 = (r + r⁻¹) / 2 := by
    have hδ : ((N : ℝ) ^ 2)⁻¹ = x ^ 2 := by dsimp only [x]; rw [inv_pow]
    dsimp only [r]
    rw [hδ, inv_div]
    field_simp [h1x_pos.ne', h1x_add.ne', h1x2_pos.ne']
    ring
  rw [harg]
  have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by rw [hN1_cast]; linarith
  have hr_eq : r = 2 / ((N - 1 : ℕ) : ℝ) + 1 := by
    dsimp only [r, x]
    rw [hN1_cast]
    field_simp [hN_pos.ne', h1x_pos.ne', (show (N : ℝ) - 1 ≠ 0 by linarith)]
    ring
  refine (eval_T_real_half_add_inv_le_pow (N - 1) hr_ge1).trans ?_
  calc
    r ^ (N - 1) ≤ (Real.exp (2 / ((N - 1 : ℕ) : ℝ))) ^ (N - 1) :=
      pow_le_pow_left₀ (zero_le_one.trans hr_ge1) (hr_eq ▸ Real.add_one_le_exp _) (N - 1)
    _ = Real.exp (((N - 1 : ℕ) : ℝ) * (2 / ((N - 1 : ℕ) : ℝ))) := (Real.exp_natCast_mul _ _).symm
    _ = Real.exp 2 := by rw [mul_div_cancel₀ _ hN1_pos.ne']

/-- **Culiuc--Treil positive-ray origin bound**: if $p \in \mathbb{R}[X]$ satisfies
$|p(s)| \le (1 + s)^N / s$ for every $s > 0$, then $|p(0)| \le e^2 N^2$. -/
theorem abs_eval_zero_le_exp_sq_mul_sq_of_bound {N : ℕ} {p : ℝ[X]}
    (hp : ∀ s : ℝ, 0 < s → |p.eval s| ≤ (1 + s) ^ N / s) :
    |p.eval 0| ≤ Real.exp 2 * (N : ℝ) ^ 2 := by
  rcases N with _ | _ | m
  · simp [eq_zero_of_abs_eval_le_inv fun s hs ↦ by simpa [pow_zero, one_div] using hp s hs]
  · have hdeg := degree_lt_of_abs_eval_le_add_one_pow_div hp
    have hnd : p.natDegree = 0 := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · rw [degree_eq_natDegree hp0] at hdeg
        exact Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hdeg)
    have h1 := hp 1 zero_lt_one
    rw [eq_C_of_natDegree_eq_zero hnd] at h1 ⊢
    simp only [eval_C] at h1 ⊢
    norm_num at h1 ⊢
    linarith [Real.add_one_le_exp (2 : ℝ)]
  · set N := m + 2
    have hN2 : 2 ≤ N := by omega
    have hdeg : p.degree < N := degree_lt_of_abs_eval_le_add_one_pow_div hp
    have hnd : p.natDegree < N := by
      by_cases hp0 : p = 0
      · simp [hp0]; omega
      · rw [degree_eq_natDegree hp0] at hdeg
        exact WithBot.coe_lt_coe.mp hdeg
    let Q : ℝ[X] := ∑ k ∈ Finset.range N, C (p.coeff k) * (1 - X) ^ k * X ^ (N - 1 - k)
    have hQ_coeff : ∀ j > N - 1, Q.coeff j = 0 :=
      natDegree_le_iff_coeff_eq_zero.mp (natDegree_transform_le p)
    have hQ1 : Q.eval 1 = p.eval 0 := by
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X,
        sub_self, one_pow, mul_one]
      rw [Finset.sum_eq_single 0 (fun _ _ hk0 ↦ by rw [zero_pow hk0, mul_zero])
        (fun h0 ↦ (h0 (Finset.mem_range.mpr (by omega))).elim)]
      simp [coeff_zero_eq_eval_zero]
    have hQ_Ioo : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (1 - u) * |Q.eval u| ≤ 1 := by
      intro u hu
      have hu_pos : 0 < u := hu.1
      have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
      set s := (1 - u) / u
      have hQ_eval : Q.eval u = u ^ (N - 1) * p.eval s := by
        rw [eval_eq_sum_range' hnd, Finset.mul_sum]
        simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k ≤ N - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
        have hpow : u ^ (N - 1) * s ^ k = (1 - u) ^ k * u ^ (N - 1 - k) := by
          dsimp only [s]
          rw [div_pow, show u ^ (N - 1) = u ^ (N - 1 - k) * u ^ k by
            rw [← pow_add, Nat.sub_add_cancel hkN]]
          field_simp [pow_ne_zero k hu_pos.ne']
        linear_combination -p.coeff k * hpow
      have h1s : 1 + s = u⁻¹ := by dsimp only [s]; field_simp [hu_pos.ne']; ring
      rw [hQ_eval, abs_mul, abs_of_pos (pow_pos hu_pos (N - 1))]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp s (div_pos h1u_pos hu_pos))
        (pow_pos hu_pos _).le) h1u_pos.le).trans_eq ?_
      rw [h1s]
      have huN : u ^ N * u⁻¹ ^ N = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu_pos.ne', one_pow]
      dsimp only [s]
      calc
        (1 - u) * (u ^ (N - 1) * (u⁻¹ ^ N / ((1 - u) / u)))
            = ((1 - u) / (1 - u)) * ((u ^ (N - 1) * u) * u⁻¹ ^ N) := by
                field_simp [hu_pos.ne', h1u_pos.ne']
        _ = 1 := by rw [div_self h1u_pos.ne', ← pow_succ, show N - 1 + 1 = N by omega, one_mul, huN]
    have hQ_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 - u) * |Q.eval u| ≤ 1 := by
      have hsub : closure (Set.Ioo (0 : ℝ) 1) ⊆ {u : ℝ | (1 - u) * |Q.eval u| ≤ 1} :=
        (isClosed_le ((continuous_const.sub continuous_id).mul Q.continuous.abs)
          continuous_const).closure_subset_iff.mpr hQ_Ioo
      rwa [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at hsub
    set δ : ℝ := ((N : ℝ) ^ 2)⁻¹
    have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hδ_lt1 : δ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
    have hQ_sub : ∀ u ∈ Set.Icc (0 : ℝ) (1 - δ), |Q.eval u| ≤ (N : ℝ) ^ 2 := fun u hu ↦ by
      have h1 : δ * |Q.eval u| ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith [hu.2])
        (abs_nonneg _)).trans (hQ_Icc u ⟨hu.1, hu.2.trans (by linarith [inv_pos.mpr (by positivity :
        (0 : ℝ) < (N : ℝ) ^ 2)])⟩)
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : (N : ℝ) ^ 2 ≠ 0), one_mul, mul_one] at hmul
    have hmarkov := abs_eval_le_T_subinterval_of_mem_Icc hQ_coeff (a := 0) (b := 1) (c := 0)
      (d := 1 - δ) (M := (N : ℝ) ^ 2) le_rfl (sub_pos.mpr hδ_lt1)
      (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]) hQ_sub
      (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [hQ1] at hmarkov
    exact hmarkov.trans (mul_le_mul_of_nonneg_right (eval_T_subinterval_le_exp_sq hN2)
      (by positivity))

end PositiveRayBound

section Witnesses

/-- Active $N = 1$ witness: the constant polynomial $p = 1$ satisfies
$|p(s)| \le (1 + s)^1 / s$ for all $s > 0$ with $|p(0)| = 1$. -/
theorem abs_eval_C_one_le_add_one_div :
    (∀ s : ℝ, 0 < s → |(C (1 : ℝ)).eval s| ≤ (1 + s) ^ 1 / s) ∧
      |(C (1 : ℝ)).eval 0| = 1 := by
  refine ⟨fun s hs ↦ ?_, by simp⟩
  simp only [eval_C, abs_one, pow_one]
  exact (le_div_iff₀ hs).mpr (by linarith)

/-- Sharpness witness for $N = 1$: no constant $c > 1$ (in particular $c = 2$ or $c = 3$)
satisfies $|c| \le (1 + s)^1 / s$ for all $s > 0$. -/
theorem not_forall_abs_eval_C_le_add_one_div {c : ℝ} (hc : 1 < c) :
    ¬ ∀ s : ℝ, 0 < s → |(C c).eval s| ≤ (1 + s) ^ 1 / s := by
  intro h
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  set s := 2 / (c - 1)
  have hs : 0 < s := div_pos two_pos hc1
  have hbound := h s hs
  simp only [eval_C, pow_one, abs_of_pos (zero_lt_one.trans hc)] at hbound
  have hle : c * s ≤ 1 + s := (le_div_iff₀ hs).mp hbound
  have hcs : (c - 1) * s = 2 := by dsimp only [s]; field_simp [hc1.ne']
  linarith

/-- Active $N = 2$ witness: the constant polynomial $p = 4$ satisfies
$|p(s)| \le (1 + s)^2 / s$ for all $s > 0$ (sharp at $s = 1$) with $|p(0)| = 4$. -/
theorem abs_eval_C_four_le_add_one_sq_div :
    (∀ s : ℝ, 0 < s → |(C (4 : ℝ)).eval s| ≤ (1 + s) ^ 2 / s) ∧
      |(C (4 : ℝ)).eval 0| = 4 := by
  refine ⟨fun s hs ↦ ?_, by norm_num⟩
  simp only [eval_C]
  rw [show |(4 : ℝ)| = 4 by norm_num, le_div_iff₀ hs]
  nlinarith [sq_nonneg (s - 1)]

end Witnesses

end Polynomial
