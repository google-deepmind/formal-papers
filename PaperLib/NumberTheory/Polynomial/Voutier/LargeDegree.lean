module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import TauCeti.NumberTheory.Height.MahlerMeasure

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.NumberTheory.Polynomial.Voutier.NonReciprocal
import PaperLib.NumberTheory.Polynomial.Voutier.SmallDegree
import PaperLib.NumberTheory.Polynomial.Voutier.InterpolationForms
import PaperLib.NumberTheory.Polynomial.Voutier.Chebyshev30

/-!
# Voutier's Corollary 2 for Degree `d ≥ 10` and Full Strong Induction

This module completes the unconditional proof of Voutier's Corollary 2 lower bound
`2 / (Real.log (3 * d)) ^ 3 < Real.log (TauCeti.mahlerMeasure α)` for every nontorsion
algebraic element `α` of degree `d ≥ 2`:

* **Degree `d = 10`**: proved via `confluent_vandermonde_form2` with `m = 5`,
  `P = {5, 7, 11, 13, 17}`, `N = 100`, and `L₀ = 50833 / 1000000`.
* **Degrees `12 ≤ d ≤ 5 * 10^14`**: proved via `confluent_vandermonde_form1` using exact
  factorials for `d = 12, 14` and seven finite interval regimes with explicit prime sets
  `primeSet k` (`k ∈ {7, 10, 14, 20, 45, 100}`) and `Chebyshev30.log_factorial_le_stirling`.
* **Asymptotic regime `d ≥ 5 * 10^14`**: proved via `confluent_vandermonde_form1` combined with
  the explicit Chebyshev prime-sum bounds `Chebyshev30.sum_primes_Ioc_bounds` at
  `X = ⌊7 L² / log L⌋`, `Y = X / 8`, `m = ⌊4 L / log L⌋` (`L = log(3 d)`).
* **Master induction** (`voutier_cor2_log_mahlerMeasure_gt_of_d2`): strong induction on
  `d = (minpoly ℚ α).natDegree`, reducing non-units, non-reciprocal elements, and prime-power
  degree drops (`deg(α ^ p) < deg(α)`) via `NonReciprocal`, degrees `4, 6, 8` via `SmallDegree`,
  and all remaining even degrees `d ≥ 10` via the regimes above.

## References

* P. Voutier (1996), "An effective lower bound for the height of algebraic numbers",
  *Acta Arithmetica* **74** (1996), no. 1, 81–95, Corollary 2 (p. 83) and §§3–4,
  `doi:10.4064/aa-74-1-81-95`.
* M. Laurent (1991), "Sur quelques résultats récents de transcendance",
  *Astérisque* **198–200** (1991), 209–230.
* Richard Mandel, Alexander Ushakov, *The Diophantine problem for systems of algebraic equations
  with exponents*, arXiv:2210.00086 (2022) (CC BY 4.0).
-/

public section

namespace PaperLib.NumberField.Voutier

open Finset

/-! ### Section 1: Elementary logarithm, exponential, and hyperbolic bounds -/

private lemma log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  let g : ℝ → ℝ := fun s => s - s ^ 2 / 2 + s ^ 3 / 3 - Real.log (1 + s)
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · fun_prop
    · refine ContinuousOn.log (by fun_prop) fun s hs => ?_
      have : (0 : ℝ) ≤ s := hs; linarith
  have hg_deriv : ∀ s ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g s := by
    intro s hs
    rw [interior_Ici] at hs
    have hs_pos : (0 : ℝ) < s := hs
    have h1s : (0 : ℝ) < 1 + s := by linarith
    have hd : HasDerivAt g (1 - s + s ^ 2 - (1 + s)⁻¹) s := by
      have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3) (1 - s + s ^ 2) s := by
        have hp2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
          convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
        have hp3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := by
          convert (hasDerivAt_pow 3 s).div_const 3 using 1; ring
        exact ((hasDerivAt_id' s).sub hp2).add hp3
      have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 + s)⁻¹ s := by
        have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
          simpa using (hasDerivAt_id' s).const_add (1 : ℝ)
        simpa [div_eq_mul_inv] using hlin.log h1s.ne'
      exact h1.sub h2
    rw [hd.deriv]
    have hcalc : 1 - s + s ^ 2 - (1 + s)⁻¹ = s ^ 3 / (1 + s) := by
      field_simp [h1s.ne']; ring
    rw [hcalc]
    positivity
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont
      (fun s hs => by
        rw [interior_Ici] at hs
        have h1s : (0 : ℝ) < 1 + s := by linarith [Set.mem_Ioi.mp hs]
        have h1 : DifferentiableAt ℝ (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3) s := by fun_prop
        have h2 : DifferentiableAt ℝ (fun x : ℝ => Real.log (1 + x)) s :=
          ((differentiableAt_const 1).add differentiableAt_id).log h1s.ne'
        exact (h1.sub h2).differentiableWithinAt)
      hg_deriv
  have h0 : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [g, add_zero, Real.log_one] at h0
  linarith

private lemma log_one_add_ge_quartic {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 ≤ Real.log (1 + t) := by
  let g : ℝ → ℝ := fun s => Real.log (1 + s) - (s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4)
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    refine ContinuousOn.log (by fun_prop) fun s hs => ?_
    have : (0 : ℝ) ≤ s := hs; linarith
  have hg_deriv : ∀ s ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g s := by
    intro s hs
    rw [interior_Ici] at hs
    have hs_pos : (0 : ℝ) < s := hs
    have h1s : (0 : ℝ) < 1 + s := by linarith
    have hd : HasDerivAt g ((1 + s)⁻¹ - (1 - s + s ^ 2 - s ^ 3)) s := by
      have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 + s)⁻¹ s := by
        have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
          simpa using (hasDerivAt_id' s).const_add (1 : ℝ)
        simpa [div_eq_mul_inv] using hlin.log h1s.ne'
      have h2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)
          (1 - s + s ^ 2 - s ^ 3) s := by
        have hp2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
          convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
        have hp3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := by
          convert (hasDerivAt_pow 3 s).div_const 3 using 1; ring
        have hp4 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (s ^ 3) s := by
          convert (hasDerivAt_pow 4 s).div_const 4 using 1; ring
        exact (((hasDerivAt_id' s).sub hp2).add hp3).sub hp4
      exact h1.sub h2
    rw [hd.deriv]
    have hcalc : (1 + s)⁻¹ - (1 - s + s ^ 2 - s ^ 3) = s ^ 4 / (1 + s) := by
      field_simp [h1s.ne']; ring
    rw [hcalc]
    positivity
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont
      (fun s hs => by
        rw [interior_Ici] at hs
        have h1s : (0 : ℝ) < 1 + s := by linarith [Set.mem_Ioi.mp hs]
        have h1 : DifferentiableAt ℝ (fun x : ℝ => Real.log (1 + x)) s :=
          ((differentiableAt_const 1).add differentiableAt_id).log h1s.ne'
        have h2 : DifferentiableAt ℝ
            (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4) s := by fun_prop
        exact (h1.sub h2).differentiableWithinAt)
      hg_deriv
  have h0 : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [g, add_zero, Real.log_one] at h0
  linarith

private lemma log_four_div_pi_lt : Real.log (4 / Real.pi) < 2417 / 10000 := by
  have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; norm_num at this ⊢; exact this
  have hlt : 4 / Real.pi < (1 + 1 / 8 : ℝ) * (1 + 1 / 9 : ℝ) * (1 + 186 / 10000 : ℝ) := by
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith
  have hlog := Real.log_lt_log (div_pos (by norm_num) Real.pi_pos) hlt
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hlog
  have h1 := log_one_add_le_cubic (t := (1 / 8 : ℝ)) (by norm_num)
  have h2 := log_one_add_le_cubic (t := (1 / 9 : ℝ)) (by norm_num)
  have h3 := log_one_add_le_cubic (t := (186 / 10000 : ℝ)) (by norm_num)
  linarith

private lemma log_ge_of_pow_two_le {n r a : ℕ} (hr : 0 < r) (h : 2 ^ a ≤ n ^ r) :
    (a : ℝ) / (r : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hcast : ((2 : ℝ) ^ a) ≤ (n : ℝ) ^ r := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hcast
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]
  linarith

private lemma log_le_of_pow_le_pow_two {n r a : ℕ} (hr : 0 < r) (hn : 0 < n) (h : n ^ r ≤ 2 ^ a) :
    Real.log (n : ℝ) ≤ (a : ℝ) / (r : ℝ) * Real.log 2 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hcast : (n : ℝ) ^ r ≤ (2 : ℝ) ^ a := by exact_mod_cast h
  have hlog := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hn) r) hcast
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]
  linarith

private lemma log_cosh_le {x : ℝ} :
    Real.log (Real.cosh x) ≤ x - Real.log 2 + Real.exp (-(2 * x)) := by
  have hcosh : Real.cosh x = (Real.exp x / 2) * (1 + Real.exp (-(2 * x))) := by
    rw [Real.cosh_eq]
    have hmul : Real.exp x * Real.exp (-(2 * x)) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -hmul / 2
  rw [hcosh, Real.log_mul (by positivity) (by positivity),
    Real.log_div (Real.exp_pos x).ne' two_ne_zero, Real.log_exp]
  have h1 : Real.log (1 + Real.exp (-(2 * x))) ≤ Real.exp (-(2 * x)) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-(2 * x)) by positivity)
    linarith
  linarith

private lemma two_sinh_ge_of_le_exp {x E : ℝ} (hEpos : 0 < E) (hE : E ≤ Real.exp x) :
    E - E⁻¹ ≤ 2 * Real.sinh x := by
  have hsinh : 2 * Real.sinh x = Real.exp x - (Real.exp x)⁻¹ := by
    rw [Real.sinh_eq, Real.exp_neg]; ring
  rw [hsinh]
  have hinv : (Real.exp x)⁻¹ ≤ E⁻¹ := inv_anti₀ hEpos hE
  linarith

private lemma exp_ge_poly5 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at h
  linarith

private lemma rod_sum_nonneg (m : ℕ) :
    0 ≤ ∑ u ∈ Finset.range m,
      (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
        Real.log (u.factorial : ℝ)) := by
  refine Finset.sum_nonneg fun u _ => ?_
  have hle : u.factorial ^ 2 ≤ (2 * u).factorial * (2 * u + 1).factorial := by
    have h1 : u.factorial ≤ (2 * u).factorial := Nat.factorial_le (by omega)
    have h2 : u.factorial ≤ (2 * u + 1).factorial := Nat.factorial_le (by omega)
    simpa [sq] using Nat.mul_le_mul h1 h2
  have hcast : ((u.factorial : ℝ) ^ 2) ≤ (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hlog := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos u)) 2) hcast
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma rod_sum_ge_of_pow_two_le {m r a : ℕ} (hr : 0 < r)
    (h : 2 ^ a * (∏ u ∈ Finset.range m, u.factorial ^ 2) ^ r ≤
      (∏ u ∈ Finset.range m, (2 * u).factorial * (2 * u + 1).factorial) ^ r) :
    (a : ℝ) / (2 * (r : ℝ)) * Real.log 2 ≤
      ∑ u ∈ Finset.range m,
        (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
          Real.log (u.factorial : ℝ)) := by
  set A : ℕ := ∏ u ∈ Finset.range m, (2 * u).factorial * (2 * u + 1).factorial
  set B : ℕ := ∏ u ∈ Finset.range m, u.factorial ^ 2
  have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr (Finset.prod_pos fun u _ =>
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (Finset.prod_pos fun u _ =>
    pow_pos (Nat.factorial_pos _) 2)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hcast : (2 : ℝ) ^ a * (B : ℝ) ^ r ≤ (A : ℝ) ^ r := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hcast
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hlogA : Real.log (A : ℝ) =
      ∑ u ∈ Finset.range m, Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) := by
    simp only [A, Nat.cast_prod]
    exact Real.log_prod fun u _ =>
      (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))).ne'
  have hlogB : Real.log (B : ℝ) =
      2 * ∑ u ∈ Finset.range m, Real.log (u.factorial : ℝ) := by
    simp only [B, Nat.cast_prod, Nat.cast_pow]
    rw [Real.log_prod fun u _ => (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos u)) 2).ne']
    simp_rw [Real.log_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum]
  have hsum_eq :
      ∑ u ∈ Finset.range m,
        (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
          Real.log (u.factorial : ℝ)) = (Real.log (A : ℝ) - Real.log (B : ℝ)) / 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hlogA, hlogB]
    ring
  rw [hsum_eq, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

private lemma log_add_two_div_le {d_lo d : ℕ} (h1 : 1 ≤ d_lo) (hd : d_lo ≤ d) :
    (Real.log (d : ℝ) + 2) / (d : ℝ) ≤ (Real.log (d_lo : ℝ) + 2) / (d_lo : ℝ) := by
  have hlo_pos : (0 : ℝ) < d_lo := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hle : (d_lo : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_nn : 0 ≤ Real.log (d_lo : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
  have hstep : Real.log ((d : ℝ) / d_lo) ≤ (d : ℝ) / d_lo - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hd_pos hlo_pos)
  rw [Real.log_div hd_pos.ne' hlo_pos.ne'] at hstep
  rw [div_le_div_iff₀ hd_pos hlo_pos]
  have hmul : (Real.log (d : ℝ) - Real.log (d_lo : ℝ)) * (d_lo : ℝ) ≤ (d : ℝ) - (d_lo : ℝ) := by
    have hmul' := mul_le_mul_of_nonneg_right hstep hlo_pos.le
    have hrhs : ((d : ℝ) / d_lo - 1) * (d_lo : ℝ) = (d : ℝ) - (d_lo : ℝ) := by
      field_simp [hlo_pos.ne']
    linarith
  nlinarith

/-! ### Section 2: Critical degree `d = 10` via Form 2 -/

private lemma choose_101_3 : Nat.choose 101 3 = 166650 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose 101 3
  have hd : Nat.descFactorial 101 3 = Nat.factorial 3 * 166650 := by decide
  rw [hd] at h; exact (Nat.mul_left_cancel (Nat.factorial_pos 3) h).symm

private lemma choose_102_5 : Nat.choose 102 5 = 83291670 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose 102 5
  have hd : Nat.descFactorial 102 5 = Nat.factorial 5 * 83291670 := by decide
  rw [hd] at h; exact (Nat.mul_left_cancel (Nat.factorial_pos 5) h).symm

private lemma choose_103_7 : Nat.choose 103 7 = 19813501785 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose 103 7
  have hd : Nat.descFactorial 103 7 = Nat.factorial 7 * 19813501785 := by decide
  rw [hd] at h; exact (Nat.mul_left_cancel (Nat.factorial_pos 7) h).symm

private lemma choose_104_9 : Nat.choose 104 9 = 2747472247520 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose 104 9
  have hd : Nat.descFactorial 104 9 = Nat.factorial 9 * 2747472247520 := by decide
  rw [hd] at h; exact (Nat.mul_left_cancel (Nat.factorial_pos 9) h).symm

private lemma d10_ratio_nat :
    1331 * 10479 * (2 ^ 200 * 2 ^ 200 * 2 ^ 76) * ((Nat.factorial 10) ^ 30 * 100 ^ 24 *
      (166650 * 83291670 * 19813501785 * 2747472247520) ^ 5) ≤
    1000 * 10000 * (10 ^ 200 * 10 ^ 100 * 85085 ^ 50 * (2 * 6 * 20 * 70) ^ 5) := by
  decide

private lemma log_30_gt : (340119 / 100000 : ℝ) < Real.log 30 := by
  have h30 : (30 : ℝ) = (2 : ℝ) ^ 5 / (1 + 1 / 15 : ℝ) := by norm_num
  rw [h30, Real.log_div (by positivity) (by positivity), Real.log_pow]
  have h1 := log_one_add_le_cubic (t := (1 / 15 : ℝ)) (by norm_num)
  have h2 := Real.log_two_gt_d9
  push_cast; linarith

private lemma log_two_sinh_p_lb {p : ℕ} {x r : ℝ} (hx : 0 ≤ x)
    (hpx : (p : ℝ) * (50833 / 1000000 : ℝ) = x)
    (hrpos : 0 < r)
    (hr : r ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) -
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)⁻¹) :
    Real.log r ≤ Real.log (2 * Real.sinh ((p : ℝ) * (50833 / 1000000 : ℝ))) := by
  rw [hpx]
  have hEpos : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by positivity
  exact Real.log_le_log hrpos (hr.trans (two_sinh_ge_of_le_exp hEpos (exp_ge_poly5 hx)))

private lemma voutier_cor2_d10
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hd : (minpoly ℚ α).natDegree = 10)
    (hord : ¬IsOfFinOrder α)
    (hmon : (TauCeti.primitiveMinpoly α).Monic)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    (hP_deg : ∀ p ∈ ({5, 7, 11, 13, 17} : Finset ℕ),
      (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) :
    2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
      Real.log (TauCeti.mahlerMeasure α) := by
  set L₀ : ℝ := 50833 / 1000000
  have hthresh : 2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 < L₀ := by
    rw [hd, show (3 : ℝ) * (10 : ℕ) = 30 by norm_num]
    have h1 := log_30_gt
    have hcube : (340119 / 100000 : ℝ) ^ 3 < (Real.log 30) ^ 3 := by gcongr
    have hdiv : 2 / (Real.log 30) ^ 3 < 2 / (340119 / 100000 : ℝ) ^ 3 :=
      div_lt_div_of_pos_left two_pos (by positivity) hcube
    have hnum : (2 : ℝ) / (340119 / 100000 : ℝ) ^ 3 < L₀ := by norm_num [L₀]
    linarith
  by_contra hnot
  push Not at hnot
  have hL₀ : Real.log (TauCeti.mahlerMeasure α) ≤ L₀ := hnot.trans hthresh.le
  let P : Finset ℕ := {5, 7, 11, 13, 17}
  have hP_prime : ∀ p ∈ P, Nat.Prime p := by
    intro p hp; simp only [P, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have hform2 := confluent_vandermonde_form2 hα (by omega) hord hmon hc0 5 (by norm_num)
    P hP_prime hP_deg hL₀
  have hPcard : P.card = 5 := by decide
  have hIco : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
  rw [hd, hPcard, hIco] at hform2
  have hsumP1 : ∑ p ∈ P, Real.log (p : ℝ) =
      Real.log 5 + Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 := by
    simp only [P, sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Nat.cast_ofNat]
    ring
  have hsumIco :
      (∑ u ∈ ({1, 2, 3, 4} : Finset ℕ),
        ((((10 : ℕ) : ℝ) / 2) *
          Real.log ((Nat.choose ((5 + 5) * 10 + u) (2 * u + 1) : ℝ) / (Nat.choose (2 * u) u : ℝ)) +
          Real.log (Real.cosh ((((5 + 5) * 10 - 1 : ℕ) : ℝ) * L₀)))) =
      5 * (Real.log (166650 / 2 : ℝ) + Real.log (83291670 / 6 : ℝ) +
        Real.log (19813501785 / 20 : ℝ) + Real.log (2747472247520 / 70 : ℝ)) +
      4 * Real.log (Real.cosh (99 * L₀)) := by
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true]
    norm_num [choose_101_3, choose_102_5, choose_103_7, choose_104_9,
      show Nat.choose 2 1 = 2 by decide, show Nat.choose 4 2 = 6 by decide,
      show Nat.choose 6 3 = 20 by decide, show Nat.choose 8 4 = 70 by decide]
    ring
  have hsumP2 :
      (∑ p ∈ P,
        ((((10 - 2 : ℕ) : ℝ) / 2) * Real.log (((5 + 5) * 10 : ℕ) : ℝ) +
          (((5 + 5) * 10 : ℕ) : ℝ) * (p : ℝ) * L₀ - Real.log (2 * Real.sinh ((p : ℝ) * L₀)))) =
      20 * Real.log 100 + 5300 * L₀ -
        (Real.log (2 * Real.sinh (5 * L₀)) + Real.log (2 * Real.sinh (7 * L₀)) +
          Real.log (2 * Real.sinh (11 * L₀)) + Real.log (2 * Real.sinh (13 * L₀)) +
          Real.log (2 * Real.sinh (17 * L₀))) := by
    simp only [P, sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Nat.cast_ofNat]
    norm_num
    ring
  dsimp only at hform2
  rw [hsumP1, hsumIco, hsumP2] at hform2
  -- Combine all exact rational logarithms into a single inequality via `d10_ratio_nat`.
  set A : ℝ := (10 : ℝ) ^ 300 * (85085 : ℝ) ^ 50 * ((2 * 6 * 20 * 70 : ℝ) ^ 5)
  set B : ℝ := ((Nat.factorial 10 : ℝ) ^ 30) * (100 : ℝ) ^ 24 *
    ((166650 * 83291670 * 19813501785 * 2747472247520 : ℝ) ^ 5)
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have hfac10_pos : (0 : ℝ) < (Nat.factorial 10 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 10)
  have hlog_rat_eq :
      Real.log A - Real.log B =
        300 * Real.log 10 - 30 * Real.log (Nat.factorial 10 : ℝ) +
          50 * (Real.log 5 + Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17) -
          24 * Real.log 100 -
          5 * (Real.log (166650 / 2 : ℝ) + Real.log (83291670 / 6 : ℝ) +
            Real.log (19813501785 / 20 : ℝ) + Real.log (2747472247520 / 70 : ℝ)) := by
    have h85 : (85085 : ℝ) = 5 * 7 * 11 * 13 * 17 := by norm_num
    simp only [A, B]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      h85, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    push_cast; ring
  have hlog_AB_lb :
      476 * Real.log 2 + 3 * Real.log (1 + 1 / 10 : ℝ) + Real.log (1 + 479 / 10000 : ℝ) ≤
        Real.log A - Real.log B := by
    have hcast : (2 : ℝ) ^ 476 * (1 + 1 / 10 : ℝ) ^ 3 * (1 + 479 / 10000 : ℝ) * B ≤ A := by
      have hnat : (1331 * 10479 * (2 ^ 200 * 2 ^ 200 * 2 ^ 76) *
          ((Nat.factorial 10) ^ 30 * 100 ^ 24 *
            (166650 * 83291670 * 19813501785 * 2747472247520) ^ 5) : ℝ) ≤
          (1000 * 10000 * (10 ^ 200 * 10 ^ 100 * 85085 ^ 50 * (2 * 6 * 20 * 70) ^ 5) : ℝ) := by
        exact_mod_cast d10_ratio_nat
      have hpow2 : (2 : ℝ) ^ 476 = (2 : ℝ) ^ 200 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 76 := by
        rw [show (476 : ℕ) = 200 + 200 + 76 by norm_num, pow_add, pow_add]
      have hpow10 : (10 : ℝ) ^ 300 = (10 : ℝ) ^ 200 * (10 : ℝ) ^ 100 := by
        rw [show (300 : ℕ) = 200 + 100 by norm_num, pow_add]
      have hl : (2 : ℝ) ^ 476 * (1 + 1 / 10 : ℝ) ^ 3 * (1 + 479 / 10000 : ℝ) * B =
          ((1331 * 10479 * ((2 : ℝ) ^ 200 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 76) *
            ((Nat.factorial 10 : ℝ) ^ 30 * (100 : ℝ) ^ 24 *
              (166650 * 83291670 * 19813501785 * 2747472247520 : ℝ) ^ 5))) /
          (1000 * 10000) := by
        simp only [B, hpow2]; ring
      have hr : A = (1000 * 10000 * ((10 : ℝ) ^ 200 * (10 : ℝ) ^ 100 * (85085 : ℝ) ^ 50 *
          (2 * 6 * 20 * 70 : ℝ) ^ 5)) / (1000 * 10000) := by
        simp only [A, hpow10]; ring
      rw [hl, hr]
      exact div_le_div_of_nonneg_right hnat (by norm_num)
    have hlog := Real.log_le_log (by positivity) hcast
    rw [Real.log_mul (by positivity) hBpos.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hlog_AB_num : (3302707 / 10000 : ℝ) ≤ Real.log A - Real.log B := by
    have h1 := Real.log_two_gt_d9
    have h2 := log_one_add_ge_quartic (t := (1 / 10 : ℝ)) (by norm_num)
    have h3 := log_one_add_ge_quartic (t := (479 / 10000 : ℝ)) (by norm_num)
    linarith
  -- Upper bound on `log (cosh (99 * L₀))`
  have hcosh_ub : Real.log (Real.cosh (99 * L₀)) ≤ 99 * L₀ - Real.log 2 + 1 / 20000 := by
    have h1 := log_cosh_le (x := 99 * L₀)
    have hexp : (20000 : ℝ) ≤ Real.exp (2 * (99 * L₀)) := by
      have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (20000 : ℝ) ≤ (27 / 10 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := by gcongr
        _ = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ Real.exp (2 * (99 * L₀)) := Real.exp_le_exp.mpr (by norm_num [L₀])
    have hinv : Real.exp (-(2 * (99 * L₀))) ≤ 1 / 20000 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp
    exact h1.trans (add_le_add le_rfl hinv)
  -- Lower bounds on `log (2 * sinh (p * L₀))` for `p ∈ {1, 5, 7, 11, 13, 17}`
  have hs1 : -(22863 / 10000 : ℝ) ≤ Real.log (2 * Real.sinh L₀) := by
    have h0 := log_two_sinh_p_lb (p := 1) (x := L₀) (r := (2 : ℝ)⁻¹ ^ 3 / (1 + 229 / 1000 : ℝ))
      (by norm_num [L₀]) (by norm_num [L₀]) (by norm_num) (by norm_num [L₀])
    rw [Nat.cast_one, one_mul] at h0
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_inv] at h0
    have h1 := log_one_add_le_cubic (t := (229 / 1000 : ℝ)) (by norm_num)
    have h2 := Real.log_two_lt_d9
    push_cast at h0; linarith
  have hs5 : -(6660 / 10000 : ℝ) ≤ Real.log (2 * Real.sinh (5 * L₀)) := by
    have h0 := log_two_sinh_p_lb (p := 5) (x := 5 * L₀)
      (r := (2 : ℝ)⁻¹ * (1 + 69 / 2500 : ℝ))
      (by norm_num [L₀]) (by norm_num [L₀]) (by norm_num) (by norm_num [L₀])
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv] at h0
    have h1 := log_one_add_ge_quartic (t := (69 / 2500 : ℝ)) (by norm_num)
    have h2 := Real.log_two_lt_d9
    push_cast at h0; linarith
  have hs7 : -(3231 / 10000 : ℝ) ≤ Real.log (2 * Real.sinh (7 * L₀)) := by
    have h0 := log_two_sinh_p_lb (p := 7) (x := 7 * L₀)
      (r := (1 : ℝ) / (1 + 47 / 125 : ℝ))
      (by norm_num [L₀]) (by norm_num [L₀]) (by norm_num) (by norm_num [L₀])
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h0
    have h1 := log_one_add_le_cubic (t := (47 / 125 : ℝ)) (by norm_num)
    push_cast at h0; linarith
  have hs11 : (1632 / 10000 : ℝ) ≤ Real.log (2 * Real.sinh (11 * L₀)) := by
    have h0 := log_two_sinh_p_lb (p := 11) (x := 11 * L₀)
      (r := 1 + 887 / 5000)
      (by norm_num [L₀]) (by norm_num [L₀]) (by norm_num) (by norm_num [L₀])
    have h1 := log_one_add_ge_quartic (t := (887 / 5000 : ℝ)) (by norm_num)
    push_cast at h0; linarith
  have hs13 : (3452 / 10000 : ℝ) ≤ Real.log (2 * Real.sinh (13 * L₀)) := by
    have h0 := log_two_sinh_p_lb (p := 13) (x := 13 * L₀)
      (r := (2 : ℝ) / (1 + 4087 / 10000 : ℝ))
      (by norm_num [L₀]) (by norm_num [L₀]) (by norm_num) (by norm_num [L₀])
    rw [Real.log_div two_ne_zero (by positivity)] at h0
    have h1 := log_one_add_le_cubic (t := (4087 / 10000 : ℝ)) (by norm_num)
    have h2 := Real.log_two_gt_d9
    push_cast at h0; linarith
  have hs17 : (6681 / 10000 : ℝ) ≤ Real.log (2 * Real.sinh (17 * L₀)) := by
    have h0 := log_two_sinh_p_lb (p := 17) (x := 17 * L₀)
      (r := (2 : ℝ) / (1 + 253 / 10000 : ℝ))
      (by norm_num [L₀]) (by norm_num [L₀]) (by norm_num) (by norm_num [L₀])
    rw [Real.log_div two_ne_zero (by positivity)] at h0
    have h1 := log_one_add_le_cubic (t := (253 / 10000 : ℝ)) (by norm_num)
    have h2 := Real.log_two_gt_d9
    push_cast at h0; linarith
  have h4pi := log_four_div_pi_lt
  have hlog2 := Real.log_two_gt_d9
  norm_num [L₀] at hform2 hlog_rat_eq hcosh_ub hs1 hs5 hs7 hs11 hs13 hs17
  linarith

/-! ### Section 3: Explicit prime sets and finite Form-1 regimes (`12 ≤ d ≤ 5 * 10^14`) -/

private def hasNoDiv (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if n < d * d then true
    else if n % d == 0 then false
    else hasNoDiv n (d + 1) fuel'

private lemma hasNoDiv_sound {n d fuel : ℕ} (h : hasNoDiv n d fuel = true)
    (hfuel : ∀ k, d ≤ k → k * k ≤ n → k < d + fuel) :
    ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero => intro k hk hsq; have := hfuel k hk hsq; omega
  | succ f ih =>
    unfold hasNoDiv at h
    by_cases hlt : n < d * d
    · intro k hk hsq; nlinarith
    · simp only [hlt, ↓reduceIte] at h
      by_cases hmod : n % d = 0
      · simp [hmod] at h
      · have hmod' : (n % d == 0) = false := beq_false_of_ne hmod
        rw [hmod'] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        intro k hk hsq hdvd
        by_cases hkeq : k = d
        · subst hkeq; exact hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)
        · exact ih h (fun j hj jsq => by have := hfuel j (by omega) jsq; omega)
            k (by omega) hsq hdvd

private lemma prime_of_hasNoDiv {n : ℕ} (hn : 2 ≤ n) (h : hasNoDiv n 2 30 = true)
    (hle : n < 1024) : Nat.Prime n := by
  rw [Nat.prime_def_lt']
  refine ⟨hn, fun m hm2 hmlt hdvd => ?_⟩
  by_cases hle' : m ≤ n / m
  · have hsq : m * m ≤ n := by
      calc m * m ≤ m * (n / m) := Nat.mul_le_mul_left m hle'
        _ = n := Nat.mul_div_cancel' hdvd
    exact hasNoDiv_sound h (fun k _ ksq => by nlinarith) m hm2 hsq hdvd
  · have hsq : (n / m) * (n / m) ≤ n := by
      calc (n / m) * (n / m) ≤ m * (n / m) := Nat.mul_le_mul_right _ (by omega)
        _ = n := Nat.mul_div_cancel' hdvd
    have hq2 : 2 ≤ n / m := by
      have hmul := Nat.mul_div_cancel' hdvd
      nlinarith
    exact hasNoDiv_sound h (fun k _ ksq => by nlinarith) (n / m) hq2 hsq
      (Nat.div_dvd_of_dvd hdvd)

private def primeList100 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
   293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
   541, 547, 557]

private lemma primeList100_all_prime :
    primeList100.all (fun p => decide (2 ≤ p) && decide (p < 1024) && hasNoDiv p 2 30) = true := by
  decide

private lemma primeList100_nodup : primeList100.Nodup := by decide

private def primeSet (k : ℕ) : Finset ℕ := (primeList100.take k).toFinset

private lemma primeSet_prime {k p : ℕ} (hp : p ∈ primeSet k) : Nat.Prime p := by
  have hmem : p ∈ primeList100 := List.mem_of_mem_take (List.mem_toFinset.mp hp)
  have hall := List.all_eq_true.mp primeList100_all_prime p hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  exact prime_of_hasNoDiv hall.1.1 hall.2 hall.1.2

private lemma primeSet_card {k : ℕ} (hk : k ≤ 100) : (primeSet k).card = k := by
  have hnd : (primeList100.take k).Nodup := primeList100_nodup.take
  rw [primeSet, List.toFinset_card_of_nodup hnd, List.length_take]
  have hlen : primeList100.length = 100 := by decide
  omega

private lemma primeSet_sum_eq (k : ℕ) :
    ∑ p ∈ primeSet k, (p : ℝ) = ((primeList100.take k).sum : ℕ) := by
  have hnd : (primeList100.take k).Nodup := primeList100_nodup.take
  rw [primeSet, ← Nat.cast_sum, List.sum_toFinset _ hnd, List.map_id']

private lemma primeSet_prod_eq (k : ℕ) :
    ∏ p ∈ primeSet k, p = (primeList100.take k).prod := by
  have hnd : (primeList100.take k).Nodup := primeList100_nodup.take
  rw [primeSet, List.prod_toFinset _ hnd, List.map_id']

private lemma sum_log_primeSet_ge {k r a : ℕ} (hr : 0 < r)
    (h : 2 ^ a ≤ (primeList100.take k).prod ^ r) :
    (a : ℝ) / (r : ℝ) * Real.log 2 ≤ ∑ p ∈ primeSet k, Real.log (p : ℝ) := by
  have hlog := log_ge_of_pow_two_le hr h
  rw [← primeSet_prod_eq, Nat.cast_prod,
    Real.log_prod fun p hp => (Nat.cast_pos.mpr (primeSet_prime hp).pos).ne'] at hlog
  exact hlog

private lemma rod_prod_7_r4 :
    (2 ^ 200 * 2 ^ 200 * 2 ^ 119) * (∏ u ∈ Finset.range 7, u.factorial ^ 2) ^ 4 ≤
      (∏ u ∈ Finset.range 7, (2 * u).factorial * (2 * u + 1).factorial) ^ 4 := by decide

private lemma rod_prod_7_r1 :
    2 ^ 129 * (∏ u ∈ Finset.range 7, u.factorial ^ 2) ^ 1 ≤
      (∏ u ∈ Finset.range 7, (2 * u).factorial * (2 * u + 1).factorial) ^ 1 := by decide

private lemma rod_prod_10_r1 :
    (2 ^ 200 * 2 ^ 116) * (∏ u ∈ Finset.range 10, u.factorial ^ 2) ^ 1 ≤
      (∏ u ∈ Finset.range 10, (2 * u).factorial * (2 * u + 1).factorial) ^ 1 := by decide

private lemma rod_prod_14_r1 :
    (2 ^ 250 * 2 ^ 250 * 2 ^ 214) * (∏ u ∈ Finset.range 14, u.factorial ^ 2) ^ 1 ≤
      (∏ u ∈ Finset.range 14, (2 * u).factorial * (2 * u + 1).factorial) ^ 1 := by decide

private lemma rod_sum_7_r4 :
    (519 : ℝ) / 8 * Real.log 2 ≤
      ∑ u ∈ Finset.range 7,
        (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
          Real.log (u.factorial : ℝ)) := by
  have h : 2 ^ 519 * (∏ u ∈ Finset.range 7, u.factorial ^ 2) ^ 4 ≤
      (∏ u ∈ Finset.range 7, (2 * u).factorial * (2 * u + 1).factorial) ^ 4 := by
    rw [show (519 : ℕ) = 200 + 200 + 119 by norm_num, pow_add, pow_add]
    exact rod_prod_7_r4
  have h1 := rod_sum_ge_of_pow_two_le (m := 7) (r := 4) (a := 519) (by norm_num) h
  convert h1 using 2
  norm_num

private lemma rod_sum_7_r1 :
    (129 : ℝ) / 2 * Real.log 2 ≤
      ∑ u ∈ Finset.range 7,
        (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
          Real.log (u.factorial : ℝ)) := by
  have h1 := rod_sum_ge_of_pow_two_le (m := 7) (r := 1) (a := 129) one_pos rod_prod_7_r1
  have hc : (129 : ℝ) / (2 * (1 : ℕ)) = 129 / 2 := by norm_num
  simpa only [Nat.cast_ofNat, hc] using h1

private lemma rod_sum_10_r1 :
    (316 : ℝ) / 2 * Real.log 2 ≤
      ∑ u ∈ Finset.range 10,
        (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
          Real.log (u.factorial : ℝ)) := by
  have h : 2 ^ 316 * (∏ u ∈ Finset.range 10, u.factorial ^ 2) ^ 1 ≤
      (∏ u ∈ Finset.range 10, (2 * u).factorial * (2 * u + 1).factorial) ^ 1 := by
    rw [show (316 : ℕ) = 200 + 116 by norm_num, pow_add]
    exact rod_prod_10_r1
  have h1 := rod_sum_ge_of_pow_two_le (m := 10) (r := 1) (a := 316) one_pos h
  have hc : (316 : ℝ) / (2 * (1 : ℕ)) = 316 / 2 := by norm_num
  simpa only [Nat.cast_ofNat, hc] using h1

private lemma rod_sum_14_r1 :
    (714 : ℝ) / 2 * Real.log 2 ≤
      ∑ u ∈ Finset.range 14,
        (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
          Real.log (u.factorial : ℝ)) := by
  have h : 2 ^ 714 * (∏ u ∈ Finset.range 14, u.factorial ^ 2) ^ 1 ≤
      (∏ u ∈ Finset.range 14, (2 * u).factorial * (2 * u + 1).factorial) ^ 1 := by
    rw [show (714 : ℕ) = 250 + 250 + 214 by norm_num, pow_add, pow_add]
    exact rod_prod_14_r1
  have h1 := rod_sum_ge_of_pow_two_le (m := 14) (r := 1) (a := 714) one_pos h
  have hc : (714 : ℝ) / (2 * (1 : ℕ)) = 714 / 2 := by norm_num
  simpa only [Nat.cast_ofNat, hc] using h1

private lemma prime_prod_7_r10 :
    2 ^ 251 ≤ (primeList100.take 7).prod ^ 10 := by
  rw [show (251 : ℕ) = 200 + 51 by norm_num, pow_add]
  decide

private lemma prime_prod_7_r1 : 2 ^ 25 ≤ (primeList100.take 7).prod ^ 1 := by decide

private lemma prime_prod_10_r1 : 2 ^ 40 ≤ (primeList100.take 10).prod ^ 1 := by decide

private lemma prime_prod_14_r1 : 2 ^ 62 ≤ (primeList100.take 14).prod ^ 1 := by decide

private lemma prime_prod_20_r1 : 2 ^ 98 ≤ (primeList100.take 20).prod ^ 1 := by decide

private lemma prime_prod_45_r1 : 2 ^ 277 ≤ (primeList100.take 45).prod ^ 1 := by
  rw [show (277 : ℕ) = 200 + 77 by norm_num, pow_add]
  decide

private lemma prime_prod_100_r1 : 2 ^ 745 ≤ (primeList100.take 100).prod ^ 1 := by
  rw [show (745 : ℕ) = 250 + 250 + 245 by norm_num, pow_add, pow_add]
  decide

private lemma voutier_cor2_d12
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hd : (minpoly ℚ α).natDegree = 12)
    (hord : ¬IsOfFinOrder α)
    (hmon : (TauCeti.primitiveMinpoly α).Monic)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    (hP_deg : ∀ p ∈ primeSet 7, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) :
    2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
      Real.log (TauCeti.mahlerMeasure α) := by
  have hform := confluent_vandermonde_form1 hα (by omega) hord hmon hc0 7 (by norm_num)
    (primeSet 7) (fun _ hp => primeSet_prime hp) hP_deg
  have hcard : (primeSet 7).card = 7 := primeSet_card (by norm_num)
  have hsumP : ∑ p ∈ primeSet 7, (p : ℝ) = 95 := by
    rw [primeSet_sum_eq]; norm_cast
  have hlogP : (251 : ℝ) / 10 * Real.log 2 ≤ ∑ p ∈ primeSet 7, Real.log (p : ℝ) :=
    sum_log_primeSet_ge (k := 7) (r := 10) (a := 251) (by norm_num) prime_prod_7_r10
  have hrod := rod_sum_7_r4
  -- Bound `2 * log 12 - 2 * log(12!) / 12 - log(14 * 12) ≥ -(604 / 120) * log 2`
  have hF_nat : (14 ^ 12 * (Nat.factorial 12) ^ 2) ^ 10 ≤ (12 ^ 12) ^ 10 * 2 ^ 604 := by
    rw [show (604 : ℕ) = 200 + 200 + 204 by norm_num, pow_add, pow_add]
    decide
  have hF_log : -(604 / 120 : ℝ) * Real.log 2 ≤
      2 * Real.log 12 - 2 * Real.log (Nat.factorial 12 : ℝ) / 12 -
        Real.log (((7 + 7) * 12 : ℕ) : ℝ) := by
    have hcast : (((14 : ℝ) ^ 12 * (Nat.factorial 12 : ℝ) ^ 2) ^ 10) ≤
        ((12 : ℝ) ^ 12) ^ 10 * (2 : ℝ) ^ 604 := by exact_mod_cast hF_nat
    have hfac : (0 : ℝ) < (Nat.factorial 12 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 12)
    have hlog := Real.log_le_log (by positivity) hcast
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlog
    have h1412 : Real.log (((7 + 7) * 12 : ℕ) : ℝ) = Real.log 14 + Real.log 12 := by
      rw [Nat.cast_mul, Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [h1412]
    push_cast at hlog
    ring_nf at hlog
    linarith
  have hlog36 : (35835 / 10000 : ℝ) < Real.log (3 * ((minpoly ℚ α).natDegree : ℝ)) := by
    rw [hd, show (3 : ℝ) * (12 : ℕ) = (2 : ℝ) ^ 5 * (1 + 1 / 8 : ℝ) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 := log_one_add_ge_quartic (t := (1 / 8 : ℝ)) (by norm_num)
    have h2 := Real.log_two_gt_d9
    push_cast; linarith
  have hrhs_bound :
      2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 < 2 / (35835 / 10000 : ℝ) ^ 3 :=
    div_lt_div_of_pos_left two_pos (by positivity) (by gcongr)
  have h4pi := log_four_div_pi_lt
  have hlog2_lo := Real.log_two_gt_d9
  have hlog2_hi := Real.log_two_lt_d9
  simp only [hd, hcard, hsumP] at hform
  have hcoef : (0 : ℝ) < ((7 + 7 : ℕ) : ℝ) * ((7 : ℝ) + 95) := by norm_num
  have hstep :
      (2 / (35835 / 10000 : ℝ) ^ 3) * (((7 + 7 : ℕ) : ℝ) * ((7 : ℝ) + 95)) <
        (((7 + 7 : ℕ) : ℝ) * ((7 : ℝ) + 95)) * Real.log (TauCeti.mahlerMeasure α) := by
    have h1 : (2 / (35835 / 10000 : ℝ) ^ 3) * (((7 + 7 : ℕ) : ℝ) * ((7 : ℝ) + 95)) <
        (((7 ^ 2 + 7 : ℕ) : ℝ) / 2) *
            (2 * Real.log 12 - Real.log (4 / Real.pi) -
              2 * Real.log (Nat.factorial 12 : ℝ) / 12 - Real.log (((7 + 7) * 12 : ℕ) : ℝ)) +
          (7 : ℝ) * ∑ p ∈ primeSet 7, Real.log (p : ℝ) +
          ∑ u ∈ Finset.range 7,
            (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
              Real.log (u.factorial : ℝ)) := by
      have hc1 : (((7 ^ 2 + 7 : ℕ) : ℝ) / 2) = 28 := by norm_num
      have hc2 : (((7 + 7 : ℕ) : ℝ) * ((7 : ℝ) + 95)) = 1428 := by norm_num
      rw [hc1, hc2]
      linarith
    exact h1.trans_le (by simpa only [Nat.cast_ofNat] using hform)
  rw [mul_comm (((7 + 7 : ℕ) : ℝ) * ((7 : ℝ) + 95))] at hstep
  exact hrhs_bound.trans (lt_of_mul_lt_mul_right hstep hcoef.le)

private lemma voutier_cor2_d14
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hd : (minpoly ℚ α).natDegree = 14)
    (hord : ¬IsOfFinOrder α)
    (hmon : (TauCeti.primitiveMinpoly α).Monic)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    (hP_deg : ∀ p ∈ primeSet 7, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) :
    2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
      Real.log (TauCeti.mahlerMeasure α) := by
  have hform := confluent_vandermonde_form1 hα (by omega) hord hmon hc0 7 (by norm_num)
    (primeSet 7) (fun _ hp => primeSet_prime hp) hP_deg
  have hcard : (primeSet 7).card = 7 := primeSet_card (by norm_num)
  have hsumP : ∑ p ∈ primeSet 7, (p : ℝ) = 95 := by
    rw [primeSet_sum_eq]; norm_cast
  have hlogP : (25 : ℝ) * Real.log 2 ≤ ∑ p ∈ primeSet 7, Real.log (p : ℝ) := by
    simpa using sum_log_primeSet_ge (k := 7) (r := 1) (a := 25) one_pos prime_prod_7_r1
  have hrod := rod_sum_7_r1
  have hF_nat : (14 ^ 14 * (Nat.factorial 14) ^ 2) ^ 4 ≤ (14 ^ 14) ^ 4 * 2 ^ 291 := by
    rw [show (291 : ℕ) = 200 + 91 by norm_num, pow_add]
    decide
  have hF_log : -(291 / 56 : ℝ) * Real.log 2 ≤
      2 * Real.log 14 - 2 * Real.log (Nat.factorial 14 : ℝ) / 14 -
        Real.log (((7 + 7) * 14 : ℕ) : ℝ) := by
    have hcast : (((14 : ℝ) ^ 14 * (Nat.factorial 14 : ℝ) ^ 2) ^ 4) ≤
        ((14 : ℝ) ^ 14) ^ 4 * (2 : ℝ) ^ 291 := by exact_mod_cast hF_nat
    have hfac : (0 : ℝ) < (Nat.factorial 14 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 14)
    have hlog := Real.log_le_log (by positivity) hcast
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlog
    have h1414 : Real.log (((7 + 7) * 14 : ℕ) : ℝ) = Real.log 14 + Real.log 14 := by
      rw [Nat.cast_mul, Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [h1414]
    push_cast at hlog
    ring_nf at hlog
    linarith
  have hlog42 : (53 : ℝ) / 10 * Real.log 2 ≤ Real.log (3 * ((minpoly ℚ α).natDegree : ℝ)) := by
    rw [hd, show (3 : ℝ) * (14 : ℕ) = (42 : ℕ) by norm_num]
    exact log_ge_of_pow_two_le (n := 42) (r := 10) (a := 53) (by norm_num) (by decide)
  have hlog42_num : (36736 / 10000 : ℝ) < Real.log (3 * ((minpoly ℚ α).natDegree : ℝ)) := by
    have := Real.log_two_gt_d9; linarith
  have hrhs_bound :
      2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 < 2 / (36736 / 10000 : ℝ) ^ 3 :=
    div_lt_div_of_pos_left two_pos (by positivity) (by gcongr)
  have h4pi := log_four_div_pi_lt
  have hlog2_lo := Real.log_two_gt_d9
  have hlog2_hi := Real.log_two_lt_d9
  simp only [hd, hcard, hsumP] at hform
  have hcoef : (0 : ℝ) < ((7 + 7 : ℕ) : ℝ) * ((7 : ℝ) + 95) := by norm_num
  have hstep :
      (2 / (36736 / 10000 : ℝ) ^ 3) * (((7 + 7 : ℕ) : ℝ) * ((7 : ℝ) + 95)) <
        (((7 + 7 : ℕ) : ℝ) * ((7 : ℝ) + 95)) * Real.log (TauCeti.mahlerMeasure α) := by
    have h1 : (2 / (36736 / 10000 : ℝ) ^ 3) * (((7 + 7 : ℕ) : ℝ) * ((7 : ℝ) + 95)) <
        (((7 ^ 2 + 7 : ℕ) : ℝ) / 2) *
            (2 * Real.log 14 - Real.log (4 / Real.pi) -
              2 * Real.log (Nat.factorial 14 : ℝ) / 14 - Real.log (((7 + 7) * 14 : ℕ) : ℝ)) +
          (7 : ℝ) * ∑ p ∈ primeSet 7, Real.log (p : ℝ) +
          ∑ u ∈ Finset.range 7,
            (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
              Real.log (u.factorial : ℝ)) := by
      have hc1 : (((7 ^ 2 + 7 : ℕ) : ℝ) / 2) = 28 := by norm_num
      have hc2 : (((7 + 7 : ℕ) : ℝ) * ((7 : ℝ) + 95)) = 1428 := by norm_num
      rw [hc1, hc2]
      linarith
    exact h1.trans_le (by simpa only [Nat.cast_ofNat] using hform)
  rw [mul_comm (((7 + 7 : ℕ) : ℝ) * ((7 : ℝ) + 95))] at hstep
  exact hrhs_bound.trans (lt_of_mul_lt_mul_right hstep hcoef.le)

/-- Generic Form-1 interval solver using `Chebyshev30.log_factorial_le_stirling`,
`primeSet k`, and rational logarithm bounds certified by `2^a` inequalities. -/
private lemma voutier_cor2_form1_interval
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hord : ¬IsOfFinOrder α)
    (hmon : (TauCeti.primitiveMinpoly α).Monic)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    {d_lo d_hi m k sumP r_d aP aR a_dlo a_mkdhi a_3dlo : ℕ}
    (hdlo2 : 2 ≤ d_lo) (hdlo : d_lo ≤ (minpoly ℚ α).natDegree)
    (hdhi : (minpoly ℚ α).natDegree ≤ d_hi)
    (hm : 1 ≤ m) (hk : k ≤ 100) (hrd : 0 < r_d)
    (hP_deg : ∀ p ∈ primeSet k, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree)
    (hsumP : (primeList100.take k).sum = sumP)
    (haP : 2 ^ aP ≤ (primeList100.take k).prod ^ 1)
    (hrod : (aR : ℝ) / 2 * Real.log 2 ≤
      ∑ u ∈ Finset.range m,
        (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
          Real.log (u.factorial : ℝ)))
    (hdlo_ub : d_lo ^ r_d ≤ 2 ^ a_dlo)
    (hmkdhi_ub : ((m + k) * d_hi) ^ r_d ≤ 2 ^ a_mkdhi)
    (h3dlo_lb : 2 ^ a_3dlo ≤ (3 * d_lo) ^ r_d)
    (h3dlo_pos : 0 < a_3dlo)
    (hnum :
      (2 / (((a_3dlo : ℝ) / (r_d : ℝ)) * (6931471803 / 10000000000)) ^ 3) *
        (((m + k : ℕ) : ℝ) * ((m : ℝ) + (sumP : ℝ))) <
      (((m ^ 2 + k : ℕ) : ℝ) / 2) *
        (2 - 2417 / 10000 - (((a_dlo : ℝ) / (r_d : ℝ)) * (6931471808 / 10000000000) + 2) /
          (d_lo : ℝ) - ((a_mkdhi : ℝ) / (r_d : ℝ)) * (6931471808 / 10000000000)) +
      (m : ℝ) * ((aP : ℝ) * (6931471803 / 10000000000)) +
      ((aR : ℝ) / 2) * (6931471803 / 10000000000)) :
    2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
      Real.log (TauCeti.mahlerMeasure α) := by
  set d := (minpoly ℚ α).natDegree
  have hd2 : 2 ≤ d := hdlo2.trans hdlo
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hform := confluent_vandermonde_form1 hα hd2 hord hmon hc0 m hm
    (primeSet k) (fun _ hp => primeSet_prime hp) hP_deg
  have hcard : (primeSet k).card = k := primeSet_card hk
  have hsumP_real : ∑ p ∈ primeSet k, (p : ℝ) = (sumP : ℝ) := by
    rw [primeSet_sum_eq, hsumP]
  have hlogP : (aP : ℝ) * Real.log 2 ≤ ∑ p ∈ primeSet k, Real.log (p : ℝ) := by
    simpa using sum_log_primeSet_ge (k := k) (r := 1) (a := aP) one_pos haP
  have hlog2_lo : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  -- Stirling upper bound on `2 * log(d!) / d`
  have hstirl : 2 * Real.log (d.factorial : ℝ) / (d : ℝ) ≤
      2 * Real.log (d : ℝ) - 2 + (Real.log (d_lo : ℝ) + 2) / (d_lo : ℝ) := by
    have hs := log_factorial_le_stirling (n := d) (by omega)
    have hdiv : 2 * Real.log (d.factorial : ℝ) / (d : ℝ) ≤
        2 * (((d : ℝ) + 1 / 2) * Real.log (d : ℝ) - (d : ℝ) + 1) / (d : ℝ) := by
      gcongr
    have halg : 2 * (((d : ℝ) + 1 / 2) * Real.log (d : ℝ) - (d : ℝ) + 1) / (d : ℝ) =
        2 * Real.log (d : ℝ) - 2 + (Real.log (d : ℝ) + 2) / (d : ℝ) := by
      field_simp [hd_pos.ne']; ring
    have hmono := log_add_two_div_le (by omega : 1 ≤ d_lo) hdlo
    linarith
  have hdlo_log : Real.log (d_lo : ℝ) ≤ (a_dlo : ℝ) / (r_d : ℝ) * Real.log 2 :=
    log_le_of_pow_le_pow_two hrd (by omega) hdlo_ub
  have hmkd_log : Real.log (((m + k) * d : ℕ) : ℝ) ≤
      (a_mkdhi : ℝ) / (r_d : ℝ) * Real.log 2 := by
    have hle : (((m + k) * d : ℕ) : ℝ) ≤ (((m + k) * d_hi : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left (m + k) hdhi
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))) hle
    exact h1.trans (log_le_of_pow_le_pow_two hrd (Nat.mul_pos (by omega) (by omega)) hmkdhi_ub)
  have h3d_log : ((a_3dlo : ℝ) / (r_d : ℝ)) * (6931471803 / 10000000000) <
      Real.log (3 * (d : ℝ)) := by
    have h1 := log_ge_of_pow_two_le hrd h3dlo_lb
    have h2 : Real.log ((3 * d_lo : ℕ) : ℝ) ≤ Real.log (3 * (d : ℝ)) := by
      refine Real.log_le_log (by positivity) ?_
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdlo) (by norm_num)
    have ha_pos : (0 : ℝ) < (a_3dlo : ℝ) / (r_d : ℝ) := by positivity
    have h3 : ((a_3dlo : ℝ) / (r_d : ℝ)) * (6931471803 / 10000000000) <
        ((a_3dlo : ℝ) / (r_d : ℝ)) * Real.log 2 :=
      mul_lt_mul_of_pos_left hlog2_lo ha_pos
    linarith
  have h4pi := log_four_div_pi_lt
  have hbracket :
      2 - 2417 / 10000 - (((a_dlo : ℝ) / (r_d : ℝ)) * (6931471808 / 10000000000) + 2) /
          (d_lo : ℝ) - ((a_mkdhi : ℝ) / (r_d : ℝ)) * (6931471808 / 10000000000) ≤
        2 * Real.log (d : ℝ) - Real.log (4 / Real.pi) -
          2 * Real.log (d.factorial : ℝ) / (d : ℝ) - Real.log (((m + k) * d : ℕ) : ℝ) := by
    have hdlo_pos : (0 : ℝ) < d_lo := Nat.cast_pos.mpr (by omega)
    have h1 : Real.log (d_lo : ℝ) ≤ (a_dlo : ℝ) / (r_d : ℝ) * (6931471808 / 10000000000) :=
      hdlo_log.trans (mul_le_mul_of_nonneg_left hlog2_hi.le (by positivity))
    have h2 : (Real.log (d_lo : ℝ) + 2) / (d_lo : ℝ) ≤
        ((a_dlo : ℝ) / (r_d : ℝ) * (6931471808 / 10000000000) + 2) / (d_lo : ℝ) := by
      gcongr
    have h3 : Real.log (((m + k) * d : ℕ) : ℝ) ≤
        (a_mkdhi : ℝ) / (r_d : ℝ) * (6931471808 / 10000000000) :=
      hmkd_log.trans (mul_le_mul_of_nonneg_left hlog2_hi.le (by positivity))
    linarith
  have h_lhs_le :
      (((m ^ 2 + k : ℕ) : ℝ) / 2) *
          (2 - 2417 / 10000 - (((a_dlo : ℝ) / (r_d : ℝ)) * (6931471808 / 10000000000) + 2) /
            (d_lo : ℝ) - ((a_mkdhi : ℝ) / (r_d : ℝ)) * (6931471808 / 10000000000)) +
        (m : ℝ) * ((aP : ℝ) * (6931471803 / 10000000000)) +
        ((aR : ℝ) / 2) * (6931471803 / 10000000000) ≤
      (((m + k : ℕ) : ℝ) * ((m : ℝ) + (sumP : ℝ))) * Real.log (TauCeti.mahlerMeasure α) := by
    have h1 : (((m ^ 2 + k : ℕ) : ℝ) / 2) *
          (2 - 2417 / 10000 - (((a_dlo : ℝ) / (r_d : ℝ)) * (6931471808 / 10000000000) + 2) /
            (d_lo : ℝ) - ((a_mkdhi : ℝ) / (r_d : ℝ)) * (6931471808 / 10000000000)) ≤
        (((m ^ 2 + k : ℕ) : ℝ) / 2) *
          (2 * Real.log (d : ℝ) - Real.log (4 / Real.pi) -
            2 * Real.log (d.factorial : ℝ) / (d : ℝ) - Real.log (((m + k) * d : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hbracket (by positivity)
    have h2 : (m : ℝ) * ((aP : ℝ) * (6931471803 / 10000000000)) ≤
        (m : ℝ) * ∑ p ∈ primeSet k, Real.log (p : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
      exact (mul_le_mul_of_nonneg_left hlog2_lo.le (Nat.cast_nonneg aP)).trans hlogP
    have h3 : ((aR : ℝ) / 2) * (6931471803 / 10000000000) ≤
        ∑ u ∈ Finset.range m,
          (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
            Real.log (u.factorial : ℝ)) :=
      (mul_le_mul_of_nonneg_left hlog2_lo.le (by positivity)).trans hrod
    simp only [hcard, hsumP_real] at hform
    linarith
  have hcoef : (0 : ℝ) < ((m + k : ℕ) : ℝ) * ((m : ℝ) + (sumP : ℝ)) := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity
  have hstep :
      2 / (((a_3dlo : ℝ) / (r_d : ℝ)) * (6931471803 / 10000000000)) ^ 3 <
        Real.log (TauCeti.mahlerMeasure α) := by
    have hlt := hnum.trans_le h_lhs_le
    rw [mul_comm (((m + k : ℕ) : ℝ) * ((m : ℝ) + (sumP : ℝ)))] at hlt
    exact lt_of_mul_lt_mul_right hlt hcoef.le
  have hdiv :
      2 / (Real.log (3 * (d : ℝ))) ^ 3 <
        2 / (((a_3dlo : ℝ) / (r_d : ℝ)) * (6931471803 / 10000000000)) ^ 3 :=
    div_lt_div_of_pos_left two_pos (by positivity) (by gcongr)
  exact hdiv.trans hstep

/-! ### Section 4: Asymptotic regime `d ≥ 5 * 10^14` -/

private lemma voutier_cor2_large_degree_bracket {d m k : ℕ} (hd : 5 * 10 ^ 14 ≤ d)
    (hmk_pos_nat : 0 < m + k)
    (hL_ge : (3494 / 100 : ℝ) ≤ Real.log (3 * (d : ℝ)))
    (hu_le_lin : Real.log (Real.log (3 * (d : ℝ))) ≤
      2554 / 1000 + Real.log (3 * (d : ℝ)) / (3494 / 100))
    (hmk_le_L2 : ((m + k : ℕ) : ℝ) ≤ (Real.log (3 * (d : ℝ))) ^ 2) :
    -(1125 / 1000 : ℝ) * Real.log (3 * (d : ℝ)) ≤
      2 * Real.log (d : ℝ) - Real.log (4 / Real.pi) -
        2 * Real.log (d.factorial : ℝ) / (d : ℝ) - Real.log (((m + k) * d : ℕ) : ℝ) := by
  set L : ℝ := Real.log (3 * (d : ℝ))
  set u : ℝ := Real.log L
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hstirl : 2 * Real.log (d.factorial : ℝ) / (d : ℝ) ≤
      2 * Real.log (d : ℝ) - 2 + (Real.log (d : ℝ) + 2) / (d : ℝ) := by
    have hs := log_factorial_le_stirling (n := d) (by omega)
    have hdiv : 2 * Real.log (d.factorial : ℝ) / (d : ℝ) ≤
        2 * (((d : ℝ) + 1 / 2) * Real.log (d : ℝ) - (d : ℝ) + 1) / (d : ℝ) := by gcongr
    have halg : 2 * (((d : ℝ) + 1 / 2) * Real.log (d : ℝ) - (d : ℝ) + 1) / (d : ℝ) =
        2 * Real.log (d : ℝ) - 2 + (Real.log (d : ℝ) + 2) / (d : ℝ) := by
      field_simp [hd_pos.ne']; ring
    linarith
  have herr_d : (Real.log (d : ℝ) + 2) / (d : ℝ) ≤ 1 / 100 := by
    have h1 := log_add_two_div_le (d_lo := 1000) (d := d) (by norm_num) (by omega)
    rw [Nat.cast_ofNat] at h1
    have hlog1000 : Real.log (1000 : ℝ) ≤ 7 := by
      have hlt : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
      have h2 := Real.log_le_log (by norm_num) hlt
      rw [Real.log_pow] at h2
      have := Real.log_two_lt_d9
      push_cast at h2; linarith
    have h2 : (Real.log (1000 : ℝ) + 2) / (1000 : ℝ) ≤ 1 / 100 := by linarith
    exact h1.trans h2
  have hlog3 : (109 / 100 : ℝ) ≤ Real.log 3 := by
    have h3 : (3 : ℝ) = 2 * (1 + 1 / 2) := by norm_num
    rw [h3, Real.log_mul two_ne_zero (by norm_num)]
    have h1 := log_one_add_ge_quartic (t := (1 / 2 : ℝ)) (by norm_num)
    have h2 := Real.log_two_gt_d9
    linarith
  have hlogd : Real.log (d : ℝ) = L - Real.log 3 := by
    simp only [L]
    rw [Real.log_mul (by norm_num) hd_pos.ne']
    ring
  have hlogmk : Real.log (((m + k : ℕ) : ℝ)) ≤ 2 * u := by
    have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast hmk_pos_nat
    have h1 := Real.log_le_log hmk_pos hmk_le_L2
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    exact h1
  have hlogmkd : Real.log (((m + k) * d : ℕ) : ℝ) =
      Real.log ((m + k : ℕ) : ℝ) + Real.log (d : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hmk_pos_nat.ne') hd_pos.ne']
  have h4pi := log_four_div_pi_lt
  have h2u_lin : 2 * u - 283 / 100 ≤ (125 / 1000 : ℝ) * L := by linarith
  rw [hlogmkd]
  linarith

private lemma voutier_cor2_large_degree_finish
    {L u M sum_log sum_p brk : ℝ} {m k : ℕ}
    (hL_pos : 0 < L) (hu_ge : (355 / 100 : ℝ) ≤ u) (hm_pos : 0 < m)
    (hm_ge : (3898 / 1000 : ℝ) * (L / u) ≤ m)
    (hsum_log : (459 / 100 : ℝ) * (L ^ 2 / u) ≤ sum_log)
    (hmk_ub : ((m + k : ℕ) : ℝ) ≤ (517 / 100 : ℝ) * (L ^ 2 / u ^ 2))
    (hm2k_ub : ((m ^ 2 + k : ℕ) : ℝ) ≤ (2076 / 100 : ℝ) * (L ^ 2 / u ^ 2))
    (hsum_p_nn : 0 ≤ sum_p)
    (hmsump_ub : (m : ℝ) + sum_p ≤ (2421 / 100 : ℝ) * (L ^ 4 / u ^ 3))
    (hbrk : -(1125 / 1000 : ℝ) * L ≤ brk)
    (hform : (((m ^ 2 + k : ℕ) : ℝ) / 2) * brk + (m : ℝ) * sum_log ≤
      (((m + k : ℕ) : ℝ) * ((m : ℝ) + sum_p)) * M) :
    2 / L ^ 3 < M := by
  have hu_pos : 0 < u := by linarith
  have hterm1 : -(1038 / 100 : ℝ) * (1125 / 1000 : ℝ) * (L ^ 3 / u ^ 2) ≤
      (((m ^ 2 + k : ℕ) : ℝ) / 2) * brk := by
    have h1 := mul_le_mul_of_nonneg_left hbrk (div_nonneg (Nat.cast_nonneg (m ^ 2 + k)) two_pos.le)
    have h2 : (((m ^ 2 + k : ℕ) : ℝ) / 2) * ((1125 / 1000 : ℝ) * L) ≤
        ((2076 / 100 : ℝ) * (L ^ 2 / u ^ 2) / 2) * ((1125 / 1000 : ℝ) * L) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm2k_ub two_pos.le) (by positivity)
    have halg : ((2076 / 100 : ℝ) * (L ^ 2 / u ^ 2) / 2) * ((1125 / 1000 : ℝ) * L) =
        (1038 / 100 : ℝ) * (1125 / 1000 : ℝ) * (L ^ 3 / u ^ 2) := by ring
    linarith only [h1, h2, halg]
  have hterm2 : (3898 / 1000 : ℝ) * (459 / 100 : ℝ) * (L ^ 3 / u ^ 2) ≤ (m : ℝ) * sum_log := by
    have h1 := mul_le_mul hm_ge hsum_log (by positivity) (Nat.cast_nonneg m)
    have halg : (3898 / 1000 : ℝ) * (L / u) * ((459 / 100 : ℝ) * (L ^ 2 / u)) =
        (3898 / 1000 : ℝ) * (459 / 100 : ℝ) * (L ^ 3 / u ^ 2) := by ring
    linarith only [h1, halg]
  have hcoef_lb : (621 / 100 : ℝ) * (L ^ 3 / u ^ 2) ≤
      ((3898 / 1000 : ℝ) * (459 / 100 : ℝ) - (1038 / 100 : ℝ) * (1125 / 1000 : ℝ)) *
        (L ^ 3 / u ^ 2) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hlhs_lb : (621 / 100 : ℝ) * (L ^ 3 / u ^ 2) ≤
      (((m + k : ℕ) : ℝ) * ((m : ℝ) + sum_p)) * M := by
    linarith only [hform, hterm1, hterm2, hcoef_lb]
  have hprod : ((m + k : ℕ) : ℝ) * ((m : ℝ) + sum_p) ≤
      ((517 / 100 : ℝ) * (L ^ 2 / u ^ 2)) * ((2421 / 100 : ℝ) * (L ^ 4 / u ^ 3)) :=
    mul_le_mul hmk_ub hmsump_ub (add_nonneg (Nat.cast_nonneg m) hsum_p_nn) (by positivity)
  have h1 : (((m + k : ℕ) : ℝ) * ((m : ℝ) + sum_p)) * (2 / L ^ 3) ≤
      (2 * (517 / 100 : ℝ) * (2421 / 100 : ℝ)) * (L ^ 3 / u ^ 5) := by
    calc (((m + k : ℕ) : ℝ) * ((m : ℝ) + sum_p)) * (2 / L ^ 3)
        ≤ ((517 / 100 : ℝ) * (L ^ 2 / u ^ 2) * ((2421 / 100 : ℝ) * (L ^ 4 / u ^ 3))) *
            (2 / L ^ 3) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (2 * (517 / 100 : ℝ) * (2421 / 100 : ℝ)) * (L ^ 3 / u ^ 5) := by
          field_simp [hL_pos.ne', hu_pos.ne']
  have hu3 : (355 / 100 : ℝ) ^ 3 ≤ u ^ 3 := by gcongr
  have hstrict : (2 * (517 / 100 : ℝ) * (2421 / 100 : ℝ)) < (621 / 100 : ℝ) * u ^ 3 := by
    have hnum : (2 * (517 / 100 : ℝ) * (2421 / 100 : ℝ)) <
        (621 / 100 : ℝ) * (355 / 100 : ℝ) ^ 3 := by norm_num
    linarith only [hnum, mul_le_mul_of_nonneg_left hu3 (show (0 : ℝ) ≤ 621 / 100 by norm_num)]
  have h2 := mul_lt_mul_of_pos_right hstrict (div_pos (pow_pos hL_pos 3) (pow_pos hu_pos 5))
  have halg : ((621 / 100 : ℝ) * u ^ 3) * (L ^ 3 / u ^ 5) =
      (621 / 100 : ℝ) * (L ^ 3 / u ^ 2) := by field_simp [hu_pos.ne']
  have hrhs_ub : (((m + k : ℕ) : ℝ) * ((m : ℝ) + sum_p)) * (2 / L ^ 3) <
      (621 / 100 : ℝ) * (L ^ 3 / u ^ 2) := by linarith only [h1, h2, halg]
  have hcoef_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) * ((m : ℝ) + sum_p) :=
    mul_pos (Nat.cast_pos.mpr (by omega))
      (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hm_pos) hsum_p_nn)
  exact lt_of_mul_lt_mul_left (hrhs_ub.trans_le hlhs_lb) hcoef_pos.le

private lemma voutier_cor2_large_degree
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hd : 5 * 10 ^ 14 ≤ (minpoly ℚ α).natDegree)
    (hord : ¬IsOfFinOrder α)
    (hmon : (TauCeti.primitiveMinpoly α).Monic)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    (hP_deg : ∀ p ∈ (Nat.primesLE ⌊7 * (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 2 /
        Real.log (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ)))⌋₊).filter
        (fun p => ⌊7 * (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 2 /
          Real.log (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ)))⌋₊ / 8 < p),
      (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) :
    2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
      Real.log (TauCeti.mahlerMeasure α) := by
  set d := (minpoly ℚ α).natDegree
  set L : ℝ := Real.log (3 * (d : ℝ))
  set u : ℝ := Real.log L
  set X : ℕ := ⌊7 * L ^ 2 / u⌋₊
  set Y : ℕ := X / 8
  set m : ℕ := ⌊4 * L / u⌋₊
  set P : Finset ℕ := (Nat.primesLE X).filter (fun p => Y < p)
  set k : ℕ := P.card
  -- Lower bounds `L ≥ 34.94` and `u ≥ 3.55`
  have hL_ge : (3494 / 100 : ℝ) ≤ L := by
    have h1 : (2 : ℝ) ^ 50 * (1 + 33 / 100 : ℝ) ≤ 3 * (d : ℝ) := by
      have hd_r : (5 * 10 ^ 14 : ℝ) ≤ d := by exact_mod_cast hd
      linarith [show (2 : ℝ) ^ 50 * (1 + 33 / 100 : ℝ) ≤ 3 * (5 * 10 ^ 14 : ℝ) by norm_num]
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have h2 := log_one_add_ge_quartic (t := (33 / 100 : ℝ)) (by norm_num)
    have h3 := Real.log_two_gt_d9
    push_cast at hlog; linarith
  have hL_pos : 0 < L := by linarith
  have hu_ge : (355 / 100 : ℝ) ≤ u := by
    have h1 : (2 : ℝ) ^ 5 * (1 + 91 / 1000 : ℝ) ≤ L := by linarith
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have h2 := log_one_add_ge_quartic (t := (91 / 1000 : ℝ)) (by norm_num)
    have h3 := Real.log_two_gt_d9
    push_cast at hlog; linarith
  have hu_pos : 0 < u := by linarith
  -- Upper bound `u ≤ (3554 / 34940) * L` via `Real.log_le_sub_one_of_pos` at `L / 34.94`
  have hlog3494 : Real.log (3494 / 100 : ℝ) ≤ 3554 / 1000 := by
    have h1 : (3494 / 100 : ℝ) ≤ (2 : ℝ) ^ 5 * (1 + 92 / 1000 : ℝ) := by norm_num
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have h2 := log_one_add_le_cubic (t := (92 / 1000 : ℝ)) (by norm_num)
    have h3 := Real.log_two_lt_d9
    push_cast at hlog; linarith
  have hu_le_lin : u ≤ 2554 / 1000 + L / (3494 / 100) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hL_pos (show (0 : ℝ) < 3494 / 100 by norm_num))
    rw [Real.log_div hL_pos.ne' (by norm_num)] at h1
    linarith
  have hu_le_L : u ≤ (10172 / 100000 : ℝ) * L := by linarith
  -- Floor bounds for `X`, `Y`, `m`
  have hL2u_ge : (343 : ℝ) ≤ L ^ 2 / u := by
    rw [le_div_iff₀ hu_pos]
    nlinarith
  have hLu_ge : (983 / 100 : ℝ) ≤ L / u := by
    rw [le_div_iff₀ hu_pos]
    nlinarith
  have hX_ge_nat : 2400 ≤ X := by
    refine Nat.le_floor ?_
    have : (2400 : ℝ) ≤ 7 * (L ^ 2 / u) := by linarith
    simpa [mul_div_assoc] using this
  have hY_ge_nat : 300 ≤ Y := by omega
  have hYX : Y ≤ X := Nat.div_le_self X 8
  have hm_ge_nat : 39 ≤ m := by
    refine Nat.le_floor ?_
    have : (39 : ℝ) ≤ 4 * (L / u) := by linarith
    simpa [mul_div_assoc] using this
  have hX_le : (X : ℝ) ≤ 7 * L ^ 2 / u := Nat.floor_le (by positivity)
  have hX_ge : (6997 / 1000 : ℝ) * (L ^ 2 / u) ≤ X := by
    have hfl : 7 * L ^ 2 / u - 1 < X := by linarith [Nat.lt_floor_add_one (7 * L ^ 2 / u)]
    have : 7 * L ^ 2 / u = 7 * (L ^ 2 / u) := by ring
    linarith
  have hY_le : (Y : ℝ) ≤ (X : ℝ) / 8 := by
    have hnat : 8 * Y ≤ X := Nat.mul_div_le X 8
    have hcast : (8 : ℝ) * Y ≤ X := by exact_mod_cast hnat
    linarith
  have hY_ge : (872 / 1000 : ℝ) * (L ^ 2 / u) ≤ Y := by
    have hnat : X ≤ 8 * Y + 7 := by omega
    have hcast : (X : ℝ) ≤ 8 * Y + 7 := by exact_mod_cast hnat
    linarith
  have hm_le : (m : ℝ) ≤ 4 * L / u := Nat.floor_le (by positivity)
  have hm_ge : (3898 / 1000 : ℝ) * (L / u) ≤ m := by
    have hfl : 4 * L / u - 1 < m := by linarith [Nat.lt_floor_add_one (4 * L / u)]
    have : 4 * L / u = 4 * (L / u) := by ring
    linarith
  -- Lower bound `log Y ≥ (160 / 100) * u`
  have hlogY_ge : (160 / 100 : ℝ) * u ≤ Real.log (Y : ℝ) := by
    have hlog355 : Real.log (355 / 100 : ℝ) ≤ 1268 / 1000 := by
      have h1 : (355 / 100 : ℝ) ≤ (2 : ℝ) ^ 2 / (1 + 126 / 1000 : ℝ) := by norm_num
      have hlog := Real.log_le_log (by positivity) h1
      rw [Real.log_div (show (2 : ℝ) ^ 2 ≠ 0 by positivity) (by positivity), Real.log_pow] at hlog
      have h2 := log_one_add_ge_quartic (t := (126 / 1000 : ℝ)) (by norm_num)
      have h3 := Real.log_two_lt_d9
      push_cast at hlog; linarith
    have hlogu : Real.log u ≤ 268 / 1000 + u / (355 / 100) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos (show (0 : ℝ) < 355 / 100 by norm_num))
      rw [Real.log_div hu_pos.ne' (by norm_num)] at h1
      linarith
    have hlog872 : -(147 / 1000 : ℝ) ≤ Real.log (872 / 1000 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1000 / 872 by norm_num)
      have hinv : Real.log (872 / 1000 : ℝ) = -Real.log (1000 / 872 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    have hlogY : Real.log ((872 / 1000 : ℝ) * (L ^ 2 / u)) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by positivity) hY_ge
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity) hu_pos.ne',
      Real.log_pow] at hlogY
    push_cast at hlogY
    linarith
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  -- Apply `Chebyshev30.sum_primes_Ioc_bounds`
  obtain ⟨hsum_log_raw, hk_raw, hsum_p_raw⟩ := sum_primes_Ioc_bounds hX_ge_nat hY_ge_nat hYX
  have hsum_log : (459 / 100 : ℝ) * (L ^ 2 / u) ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
    have h1 : (65625 / 100000 : ℝ) * (X : ℝ) ≤ (82 / 100 : ℝ) * X - (131 / 100 : ℝ) * Y := by
      linarith
    linarith
  have hk_ub : (k : ℝ) ≤ (476 / 100 : ℝ) * (L ^ 2 / u ^ 2) := by
    have hnum_le : (115 / 100 : ℝ) * X - (50 / 100 : ℝ) * Y ≤ (7614 / 1000 : ℝ) * (L ^ 2 / u) := by
      have : 7 * L ^ 2 / u = 7 * (L ^ 2 / u) := by ring
      linarith
    have hdiv_le : ((115 / 100 : ℝ) * X - (50 / 100 : ℝ) * Y) / Real.log (Y : ℝ) ≤
        ((7614 / 1000 : ℝ) * (L ^ 2 / u)) / ((160 / 100 : ℝ) * u) := by
      calc ((115 / 100 : ℝ) * X - (50 / 100 : ℝ) * Y) / Real.log (Y : ℝ)
          ≤ ((7614 / 1000 : ℝ) * (L ^ 2 / u)) / Real.log (Y : ℝ) :=
            div_le_div_of_nonneg_right hnum_le hlogY_pos.le
        _ ≤ ((7614 / 1000 : ℝ) * (L ^ 2 / u)) / ((160 / 100 : ℝ) * u) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlogY_ge
    have halg : ((7614 / 1000 : ℝ) * (L ^ 2 / u)) / ((160 / 100 : ℝ) * u) =
        (7614 / 1600 : ℝ) * (L ^ 2 / u ^ 2) := by field_simp [hu_pos.ne']; ring
    have hcoef : (7614 / 1600 : ℝ) * (L ^ 2 / u ^ 2) ≤ (476 / 100 : ℝ) * (L ^ 2 / u ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact hk_raw.trans (hdiv_le.trans (halg.le.trans hcoef))
  have hsum_p_ub : ∑ p ∈ P, (p : ℝ) ≤ (2420 / 100 : ℝ) * (L ^ 4 / u ^ 3) := by
    have hX2 : (X : ℝ) ^ 2 ≤ (7 * L ^ 2 / u) ^ 2 := by gcongr
    have hdiv_le : (79 / 100 : ℝ) * (X : ℝ) ^ 2 / Real.log (Y : ℝ) ≤
        (79 / 100 : ℝ) * (7 * L ^ 2 / u) ^ 2 / ((160 / 100 : ℝ) * u) := by
      calc (79 / 100 : ℝ) * (X : ℝ) ^ 2 / Real.log (Y : ℝ)
          ≤ (79 / 100 : ℝ) * (7 * L ^ 2 / u) ^ 2 / Real.log (Y : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hX2 (by norm_num)) hlogY_pos.le
        _ ≤ (79 / 100 : ℝ) * (7 * L ^ 2 / u) ^ 2 / ((160 / 100 : ℝ) * u) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlogY_ge
    have halg : (79 / 100 : ℝ) * (7 * L ^ 2 / u) ^ 2 / ((160 / 100 : ℝ) * u) =
        (3871 / 160 : ℝ) * (L ^ 4 / u ^ 3) := by field_simp [hu_pos.ne']; ring
    have hcoef : (3871 / 160 : ℝ) * (L ^ 4 / u ^ 3) ≤ (2420 / 100 : ℝ) * (L ^ 4 / u ^ 3) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact hsum_p_raw.trans (hdiv_le.trans (halg.le.trans hcoef))
  -- Derived upper bounds on `m + k`, `m^2 + k`, `m + ∑ p`
  have hm_L2u2 : (m : ℝ) ≤ (41 / 100 : ℝ) * (L ^ 2 / u ^ 2) := by
    have h1 : 4 * L / u ≤ (41 / 100 : ℝ) * (L ^ 2 / u ^ 2) := by
      rw [div_le_iff₀ hu_pos]
      have hmul : (41 / 100 : ℝ) * (L ^ 2 / u ^ 2) * u = (41 / 100 : ℝ) * L * (L / u) := by
        field_simp [hu_pos.ne']
      rw [hmul]
      nlinarith
    exact hm_le.trans h1
  have hmk_ub : ((m + k : ℕ) : ℝ) ≤ (517 / 100 : ℝ) * (L ^ 2 / u ^ 2) := by
    rw [Nat.cast_add]; linarith
  have hmk_le_L2 : ((m + k : ℕ) : ℝ) ≤ L ^ 2 := by
    have h1 : (517 / 100 : ℝ) / u ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h2 : (517 / 100 : ℝ) * (L ^ 2 / u ^ 2) = ((517 / 100 : ℝ) / u ^ 2) * L ^ 2 := by ring
    nlinarith [sq_nonneg L]
  have hm2k_ub : ((m ^ 2 + k : ℕ) : ℝ) ≤ (2076 / 100 : ℝ) * (L ^ 2 / u ^ 2) := by
    rw [Nat.cast_add, Nat.cast_pow]
    have hm2 : (m : ℝ) ^ 2 ≤ (4 * L / u) ^ 2 := by gcongr
    have halg : (4 * L / u) ^ 2 = 16 * (L ^ 2 / u ^ 2) := by ring
    linarith
  have hmsump_ub : (m : ℝ) + ∑ p ∈ P, (p : ℝ) ≤ (2421 / 100 : ℝ) * (L ^ 4 / u ^ 3) := by
    have hm_small : (m : ℝ) ≤ (1 / 100 : ℝ) * (L ^ 4 / u ^ 3) := by
      have h1 : 4 * L / u ≤ (1 / 100 : ℝ) * (L ^ 4 / u ^ 3) := by
        rw [div_le_iff₀ hu_pos]
        have hmul : (1 / 100 : ℝ) * (L ^ 4 / u ^ 3) * u =
            (1 / 100 : ℝ) * L * (L / u) ^ 2 * L := by field_simp [hu_pos.ne']
        rw [hmul]
        have hsq : (983 / 100 : ℝ) ^ 2 ≤ (L / u) ^ 2 := by gcongr
        calc 4 * L ≤ (1 / 100 : ℝ) * L * (983 / 100 : ℝ) ^ 2 * (3494 / 100 : ℝ) := by linarith
          _ ≤ (1 / 100 : ℝ) * L * (L / u) ^ 2 * L := by gcongr
      exact hm_le.trans h1
    linarith
  -- Bracket lower bound: `-(1125 / 1000) * L ≤ bracket`
  have hbracket_lb : -(1125 / 1000 : ℝ) * L ≤
      2 * Real.log (d : ℝ) - Real.log (4 / Real.pi) -
        2 * Real.log (d.factorial : ℝ) / (d : ℝ) - Real.log (((m + k) * d : ℕ) : ℝ) :=
    voutier_cor2_large_degree_bracket hd (by omega) hL_ge hu_le_lin hmk_le_L2
  -- Apply `confluent_vandermonde_form1`
  have hP_prime : ∀ p ∈ P, Nat.Prime p := fun p hp =>
    (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  have hform := confluent_vandermonde_form1 hα (by omega) hord hmon hc0 m (by omega)
    P hP_prime hP_deg
  have hrod_nn := rod_sum_nonneg m
  have hform' :
      (((m ^ 2 + k : ℕ) : ℝ) / 2) *
          (2 * Real.log (d : ℝ) - Real.log (4 / Real.pi) -
            2 * Real.log (d.factorial : ℝ) / (d : ℝ) - Real.log (((m + k) * d : ℕ) : ℝ)) +
        (m : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) ≤
      (((m + k : ℕ) : ℝ) * ((m : ℝ) + ∑ p ∈ P, (p : ℝ))) * Real.log (TauCeti.mahlerMeasure α) :=
    (le_add_of_nonneg_right hrod_nn).trans hform
  exact voutier_cor2_large_degree_finish hL_pos hu_ge (by omega) hm_ge hsum_log hmk_ub hm2k_ub
    (Finset.sum_nonneg fun p _ => Nat.cast_nonneg p) hmsump_ub hbracket_lb hform'

/-! ### Section 5: Master strong-induction theorem -/

section
open PaperLib.NumberTheory.Polynomial.Voutier

private lemma voutier_cor2_with_prime_set
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree) (hord : ¬IsOfFinOrder α)
    (ih : ∀ β : F, IsAlgebraic ℚ β → 2 ≤ (minpoly ℚ β).natDegree →
      (minpoly ℚ β).natDegree < (minpoly ℚ α).natDegree → ¬IsOfFinOrder β →
      2 / (Real.log (3 * ((minpoly ℚ β).natDegree : ℝ))) ^ 3 <
        Real.log (TauCeti.mahlerMeasure β))
    (P : Finset ℕ) (hP_prime : ∀ p ∈ P, Nat.Prime p)
    (hmain : (∀ p ∈ P, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) →
      2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
        Real.log (TauCeti.mahlerMeasure α)) :
    2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
      Real.log (TauCeti.mahlerMeasure α) := by
  by_cases hall : ∀ p ∈ P, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree
  · exact hmain hall
  · push Not at hall
    obtain ⟨p, hpP, hne⟩ := hall
    have hle : (minpoly ℚ (α ^ p)).natDegree ≤ (minpoly ℚ α).natDegree := by
      have hαp : IsAlgebraic ℚ (α ^ p) := (hα.isIntegral.pow p).isAlgebraic
      have hsub : IntermediateField.adjoin ℚ ({α ^ p} : Set F) ≤
          IntermediateField.adjoin ℚ ({α} : Set F) := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]
        exact pow_mem (IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α)) p
      have h1 := IntermediateField.adjoin.finrank hαp.isIntegral
      have h2 := IntermediateField.adjoin.finrank hα.isIntegral
      have _ : Module.Finite ℚ (IntermediateField.adjoin ℚ ({α} : Set F)).toSubmodule :=
        IntermediateField.adjoin.finiteDimensional hα.isIntegral
      have h3 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α ^ p} : Set F)) ≤
          Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set F)) :=
        Submodule.finrank_mono (show (IntermediateField.adjoin ℚ ({α ^ p} : Set F)).toSubmodule ≤
          (IntermediateField.adjoin ℚ ({α} : Set F)).toSubmodule from hsub)
      omega
    have hlt : (minpoly ℚ (α ^ p)).natDegree < (minpoly ℚ α).natDegree :=
      lt_of_le_of_ne hle hne
    rcases exists_smaller_degree_of_natDegree_pow_prime_lt hα hd hord (hP_prime p hpP) hlt with
      hdone | ⟨β, hβ, hβ2, hβlt, hβord, hMle⟩
    · exact hdone
    · have hβ_bd := ih β hβ hβ2 hβlt hβord
      have hdeg_lt : (3 * ((minpoly ℚ β).natDegree : ℝ)) <
          3 * ((minpoly ℚ α).natDegree : ℝ) := by
        have : ((minpoly ℚ β).natDegree : ℝ) < ((minpoly ℚ α).natDegree : ℝ) := by
          exact_mod_cast hβlt
        linarith
      have hlog_pos : 0 < Real.log (3 * ((minpoly ℚ β).natDegree : ℝ)) :=
        Real.log_pos (by
          have : (2 : ℝ) ≤ (minpoly ℚ β).natDegree := by exact_mod_cast hβ2
          linarith)
      have hlog_lt : Real.log (3 * ((minpoly ℚ β).natDegree : ℝ)) <
          Real.log (3 * ((minpoly ℚ α).natDegree : ℝ)) :=
        Real.log_lt_log (by
          have : (2 : ℝ) ≤ (minpoly ℚ β).natDegree := by exact_mod_cast hβ2
          linarith) hdeg_lt
      have hdiv_lt :
          2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
            2 / (Real.log (3 * ((minpoly ℚ β).natDegree : ℝ))) ^ 3 :=
        div_lt_div_of_pos_left two_pos (by positivity) (by gcongr)
      have hMpos : 0 < TauCeti.mahlerMeasure β :=
        lt_of_lt_of_le zero_lt_one (TauCeti.one_le_mahlerMeasure β)
      exact (hdiv_lt.trans hβ_bd).trans_le (Real.log_le_log hMpos hMle)

/-- **Master Voutier Corollary 2 theorem**: given the quadratic base case (`d = 2`),
every nontorsion algebraic element `α` of degree `d ≥ 2` satisfies
`2 / (Real.log (3 * d)) ^ 3 < Real.log (TauCeti.mahlerMeasure α)`. -/
theorem voutier_cor2_log_mahlerMeasure_gt_of_d2
    {F : Type*} [Field F] [CharZero F]
    (h_d2 : ∀ {β : F}, IsAlgebraic ℚ β → (minpoly ℚ β).natDegree = 2 → ¬IsOfFinOrder β →
      2 / (Real.log (3 * ((minpoly ℚ β).natDegree : ℝ))) ^ 3 <
        Real.log (TauCeti.mahlerMeasure β))
    {α : F} (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree)
    (hord : ¬IsOfFinOrder α) :
    2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
      Real.log (TauCeti.mahlerMeasure α) := by
  suffices hstrong : ∀ d : ℕ, ∀ {β : F}, IsAlgebraic ℚ β →
      (minpoly ℚ β).natDegree = d → 2 ≤ d → ¬IsOfFinOrder β →
      2 / (Real.log (3 * ((minpoly ℚ β).natDegree : ℝ))) ^ 3 <
        Real.log (TauCeti.mahlerMeasure β) from
    hstrong (minpoly ℚ α).natDegree hα rfl hd hord
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro β hβ hβdeg hd2 hβord
    have ih' : ∀ γ : F, IsAlgebraic ℚ γ → 2 ≤ (minpoly ℚ γ).natDegree →
        (minpoly ℚ γ).natDegree < (minpoly ℚ β).natDegree → ¬IsOfFinOrder γ →
        2 / (Real.log (3 * ((minpoly ℚ γ).natDegree : ℝ))) ^ 3 <
          Real.log (TauCeti.mahlerMeasure γ) := by
      intro γ hγ hγ2 hγlt hγord
      exact ih (minpoly ℚ γ).natDegree (by omega) hγ rfl hγ2 hγord
    by_cases hd_eq2 : d = 2
    · exact h_d2 hβ (by omega) hβord
    by_cases hunit : (TauCeti.primitiveMinpoly β).Monic ∧
        |(TauCeti.primitiveMinpoly β).coeff 0| = 1
    · rcases hunit with ⟨hmon, hc0⟩
      by_cases hrec :
          TauCeti.primitiveMinpoly β =
            Polynomial.C ((TauCeti.primitiveMinpoly β).coeff 0) *
              (TauCeti.primitiveMinpoly β).reverse
      · obtain ⟨heven, hc0_one⟩ :=
          even_and_coeff_zero_eq_one_of_reciprocal hβ (by omega) hc0 hrec
        rw [hβdeg] at heven
        rcases heven with ⟨r, hr⟩
        by_cases hsmall : d = 4 ∨ d = 6 ∨ d = 8
        · have hrec_one : TauCeti.primitiveMinpoly β = (TauCeti.primitiveMinpoly β).reverse := by
            rw [hc0_one, map_one, one_mul] at hrec; exact hrec
          exact two_div_log_three_mul_cube_lt_log_of_natDegree_mem_four_six_eight
            hβ hβord hmon hc0_one hrec_one (by omega)
        · by_cases hd10 : d = 10
          · refine voutier_cor2_with_prime_set hβ (by omega) hβord ih'
              {5, 7, 11, 13, 17} ?_
              (fun hdeg => voutier_cor2_d10 hβ (by omega) hβord hmon hc0 hdeg)
            intro p hp; simp only [mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
          · by_cases hd12 : d = 12
            · exact voutier_cor2_with_prime_set hβ (by omega) hβord ih' (primeSet 7)
                (fun _ hp => primeSet_prime hp)
                (fun hdeg => voutier_cor2_d12 hβ (by omega) hβord hmon hc0 hdeg)
            · by_cases hd14 : d = 14
              · exact voutier_cor2_with_prime_set hβ (by omega) hβord ih' (primeSet 7)
                  (fun _ hp => primeSet_prime hp)
                  (fun hdeg => voutier_cor2_d14 hβ (by omega) hβord hmon hc0 hdeg)
              · by_cases h18 : d ≤ 18
                · exact voutier_cor2_with_prime_set hβ (by omega) hβord ih' (primeSet 7)
                    (fun _ hp => primeSet_prime hp) (fun hdeg =>
                      voutier_cor2_form1_interval hβ hβord hmon hc0
                        (d_lo := 16) (d_hi := 18) (m := 7) (k := 7) (sumP := 95) (r_d := 4)
                        (aP := 25) (aR := 129) (a_dlo := 16) (a_mkdhi := 32) (a_3dlo := 22)
                        (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)
                        (by norm_num) hdeg (by decide) prime_prod_7_r1 rod_sum_7_r1
                        (by decide) (by decide) (by decide) (by norm_num) (by norm_num))
                · by_cases h26 : d ≤ 26
                  · exact voutier_cor2_with_prime_set hβ (by omega) hβord ih' (primeSet 10)
                      (fun _ hp => primeSet_prime hp) (fun hdeg =>
                        voutier_cor2_form1_interval hβ hβord hmon hc0
                          (d_lo := 20) (d_hi := 26) (m := 7) (k := 10) (sumP := 192) (r_d := 10)
                          (aP := 40) (aR := 129) (a_dlo := 44) (a_mkdhi := 88) (a_3dlo := 59)
                          (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)
                          (by norm_num) hdeg (by decide) prime_prod_10_r1 rod_sum_7_r1
                          (by decide) (by decide) (by decide) (by norm_num) (by norm_num))
                  · by_cases h46 : d ≤ 46
                    · exact voutier_cor2_with_prime_set hβ (by omega) hβord ih' (primeSet 10)
                        (fun _ hp => primeSet_prime hp) (fun hdeg =>
                          voutier_cor2_form1_interval hβ hβord hmon hc0
                            (d_lo := 26) (d_hi := 46) (m := 7) (k := 10) (sumP := 192) (r_d := 4)
                            (aP := 40) (aR := 129) (a_dlo := 19) (a_mkdhi := 39) (a_3dlo := 25)
                            (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)
                            (by norm_num) hdeg (by decide) prime_prod_10_r1 rod_sum_7_r1
                            (by decide) (by decide) (by decide) (by norm_num) (by norm_num))
                    · by_cases h140 : d ≤ 140
                      · exact voutier_cor2_with_prime_set hβ (by omega) hβord ih' (primeSet 14)
                          (fun _ hp => primeSet_prime hp) (fun hdeg =>
                            voutier_cor2_form1_interval hβ hβord hmon hc0
                              (d_lo := 46) (d_hi := 140) (m := 10) (k := 14) (sumP := 376)
                              (r_d := 4) (aP := 62) (aR := 316) (a_dlo := 23) (a_mkdhi := 47)
                              (a_3dlo := 28) (by norm_num) (by omega) (by omega) (by norm_num)
                              (by norm_num) (by norm_num) hdeg (by decide) prime_prod_14_r1
                              rod_sum_10_r1 (by decide) (by decide) (by decide) (by norm_num)
                              (by norm_num))
                      · by_cases h1600 : d ≤ 1600
                        · exact voutier_cor2_with_prime_set hβ (by omega) hβord ih' (primeSet 20)
                            (fun _ hp => primeSet_prime hp) (fun hdeg =>
                              voutier_cor2_form1_interval hβ hβord hmon hc0
                                (d_lo := 140) (d_hi := 1600) (m := 10) (k := 20) (sumP := 786)
                                (r_d := 4) (aP := 98) (aR := 316) (a_dlo := 29) (a_mkdhi := 63)
                                (a_3dlo := 34) (by norm_num) (by omega) (by omega) (by norm_num)
                                (by norm_num) (by norm_num) hdeg (by decide) prime_prod_20_r1
                                rod_sum_10_r1 (by decide) (by decide) (by decide) (by norm_num)
                                (by norm_num))
                        · by_cases h1e6 : d ≤ 1000000
                          · exact voutier_cor2_with_prime_set hβ (by omega) hβord ih' (primeSet 45)
                              (fun _ hp => primeSet_prime hp) (fun hdeg =>
                                voutier_cor2_form1_interval hβ hβord hmon hc0
                                  (d_lo := 1600) (d_hi := 1000000) (m := 14) (k := 45)
                                  (sumP := 4433) (r_d := 4) (aP := 277) (aR := 714) (a_dlo := 43)
                                  (a_mkdhi := 104) (a_3dlo := 48) (by norm_num) (by omega)
                                  (by omega) (by norm_num) (by norm_num) (by norm_num) hdeg
                                  (by decide) prime_prod_45_r1 rod_sum_14_r1
                                  (by decide) (by decide) (by decide) (by norm_num) (by norm_num))
                          · by_cases h5e14 : d ≤ 5 * 10 ^ 14
                            · exact voutier_cor2_with_prime_set hβ (by omega) hβord ih'
                                (primeSet 100) (fun _ hp => primeSet_prime hp) (fun hdeg =>
                                  voutier_cor2_form1_interval hβ hβord hmon hc0
                                    (d_lo := 1000000) (d_hi := 5 * 10 ^ 14) (m := 14) (k := 100)
                                    (sumP := 25232) (r_d := 4) (aP := 745) (aR := 714)
                                    (a_dlo := 80) (a_mkdhi := 223) (a_3dlo := 86) (by norm_num)
                                    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
                                    hdeg (by decide) prime_prod_100_r1 rod_sum_14_r1
                                    (by decide) (by decide) (by decide) (by norm_num) (by norm_num))
                            · set X := ⌊7 * (Real.log (3 * ((minpoly ℚ β).natDegree : ℝ))) ^ 2 /
                                Real.log (Real.log (3 * ((minpoly ℚ β).natDegree : ℝ)))⌋₊
                              exact voutier_cor2_with_prime_set hβ (by omega) hβord ih'
                                ((Nat.primesLE X).filter (fun p => X / 8 < p))
                                (fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)
                                (fun hdeg =>
                                  voutier_cor2_large_degree hβ (by omega) hβord hmon hc0 hdeg)
      · exact two_div_log_three_mul_cube_lt_log_of_nonReciprocal hβ (by omega) hβord hmon hc0 hrec
    · push Not at hunit
      by_cases hmon : (TauCeti.primitiveMinpoly β).Monic
      · exact two_div_log_three_mul_cube_lt_log_of_nonUnit hβ (by omega) (Or.inr (hunit hmon))
      · exact two_div_log_three_mul_cube_lt_log_of_nonUnit hβ (by omega) (Or.inl hmon)

end

end PaperLib.NumberField.Voutier
