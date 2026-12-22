module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Complex, Real, and Modified Mathieu Functions

Develops the canonical even and odd Mathieu functions $\mathcal{M}c(c, q, z)$ and
$\mathcal{M}s(c, q, z)$ solving $y''(z) + (c - 2 q \cos(2 z))\, y(z) = 0$ around $z = 0$ with
initial data $(1, 0)$ and $(0, 1)$, proving entireness under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), Schwarz reflection, real- and imaginary-axis reality, the
modified Mathieu ODE $f''(u) + (-c + 2 q + 4 q \sinh^2 u) f(u) = 0$, unit Wronskians, linear
independence, solution-space basis theorems, and $q = 0$ closed-form reductions.

## References

* Yu-Qi Chen, Zhao-Feng Ge, *A Regularized $(XP)^2$ Model*, arXiv:2308.11648 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Nat Topology

namespace Complex

/-! ### Private power-series recursion, convergence, and Mathieu ODE engine -/

private def mathieuPrefix (c q a₀ a₁ : ℂ) : ℕ → ℕ → ℂ :=
  Nat.rec (fun k ↦ if k = 0 then a₀ else a₁)
    (fun m a k ↦
      if k = m + 2 then
        (-c * a m + 2 * q * ∑ j ∈ Finset.range (m / 2 + 1),
          ((-1 : ℂ) ^ j * (2 : ℂ) ^ (2 * j) / ((2 * j)! : ℂ)) * a (m - 2 * j)) /
          (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ))
      else a k)

private def mathieuCoeff (c q a₀ a₁ : ℂ) (n : ℕ) : ℂ := mathieuPrefix c q a₀ a₁ n n

private lemma mathieuPrefix_add_eq (c q a₀ a₁ : ℂ) (m d k : ℕ) (hk : k ≤ m + 1) :
    mathieuPrefix c q a₀ a₁ (m + d) k = mathieuPrefix c q a₀ a₁ m k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ]
    change (if k = m + d + 2 then _ else mathieuPrefix c q a₀ a₁ (m + d) k) = _
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ih]

private lemma mathieuPrefix_eq_coeff (c q a₀ a₁ : ℂ) {k n : ℕ} (hk : k ≤ n) :
    mathieuPrefix c q a₀ a₁ n k = mathieuCoeff c q a₀ a₁ k := by
  rw [← Nat.add_sub_of_le hk, mathieuPrefix_add_eq c q a₀ a₁ k (n - k) k (by omega)]; rfl

private lemma mathieuCoeff_zero (c q a₀ a₁ : ℂ) : mathieuCoeff c q a₀ a₁ 0 = a₀ := by
  simp [mathieuCoeff, mathieuPrefix]

private lemma mathieuCoeff_one (c q a₀ a₁ : ℂ) : mathieuCoeff c q a₀ a₁ 1 = a₁ := by
  simp [mathieuCoeff, mathieuPrefix]

private lemma mathieuCoeff_succ_succ_div (c q a₀ a₁ : ℂ) (n : ℕ) :
    mathieuCoeff c q a₀ a₁ (n + 2) =
      (-c * mathieuCoeff c q a₀ a₁ n +
        2 * q * ∑ k ∈ Finset.range (n / 2 + 1),
          ((-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) / ((2 * k)! : ℂ)) *
            mathieuCoeff c q a₀ a₁ (n - 2 * k)) /
        (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ)) := by
  have h1 : mathieuCoeff c q a₀ a₁ (n + 2) = mathieuPrefix c q a₀ a₁ (n + 1) (n + 2) :=
    mathieuPrefix_add_eq c q a₀ a₁ (n + 1) 1 (n + 2) (by omega)
  have hstep : mathieuPrefix c q a₀ a₁ (n + 1) (n + 2) =
      (-c * mathieuPrefix c q a₀ a₁ n n +
        2 * q * ∑ j ∈ Finset.range (n / 2 + 1),
          ((-1 : ℂ) ^ j * (2 : ℂ) ^ (2 * j) / ((2 * j)! : ℂ)) *
            mathieuPrefix c q a₀ a₁ n (n - 2 * j)) /
        (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ)) :=
    ite_eq_left rfl
  rw [h1, hstep, mathieuPrefix_eq_coeff c q a₀ a₁ (le_refl n)]
  congr 3; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mathieuPrefix_eq_coeff c q a₀ a₁ (Nat.sub_le n (2 * k))]

private lemma mathieuCoeff_succ_succ (c q a₀ a₁ : ℂ) (n : ℕ) :
    ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * mathieuCoeff c q a₀ a₁ (n + 2) =
      -c * mathieuCoeff c q a₀ a₁ n +
        2 * q * ∑ k ∈ Finset.range (n / 2 + 1),
          ((-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) / ((2 * k)! : ℂ)) *
            mathieuCoeff c q a₀ a₁ (n - 2 * k) := by
  rw [mathieuCoeff_succ_succ_div]
  exact mul_div_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))

private lemma mathieuCoeff_parity_eq_zero (c q a₀ a₁ : ℂ) (P : ℕ → Prop)
    (h0 : P 0 → a₀ = 0) (h1 : P 1 → a₁ = 0)
    (hsub : ∀ m k, P (m + 2) → 2 * k ≤ m → P (m - 2 * k)) :
    ∀ n, P n → mathieuCoeff c q a₀ a₁ n = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; rcases n with _ | _ | m
    · simp [mathieuCoeff_zero, h0 hn]
    · simp [mathieuCoeff_one, h1 hn]
    · have hm := ih m (by omega) (by simpa using hsub m 0 hn (Nat.zero_le m))
      have hsum : ∑ k ∈ Finset.range (m / 2 + 1),
          ((-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) / ((2 * k)! : ℂ)) *
            mathieuCoeff c q a₀ a₁ (m - 2 * k) = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have hkm : 2 * k ≤ m := by rw [Finset.mem_range] at hk; omega
        rw [ih (m - 2 * k) (by omega) (hsub m k hn hkm), mul_zero]
      simp [mathieuCoeff_succ_succ_div, hm, hsum]

private lemma mathieuCoeff_conj (c q a₀ a₁ : ℂ) :
    ∀ n : ℕ, starRingEnd ℂ (mathieuCoeff c q a₀ a₁ n) =
      mathieuCoeff (starRingEnd ℂ c) (starRingEnd ℂ q)
        (starRingEnd ℂ a₀) (starRingEnd ℂ a₁) n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [mathieuCoeff_zero]
    · simp [mathieuCoeff_one]
    · rw [mathieuCoeff_succ_succ_div, mathieuCoeff_succ_succ_div, map_div₀, map_mul,
        map_natCast, map_natCast, map_add, map_mul, map_neg, ih m (by omega), map_mul, map_mul,
        map_ofNat, map_sum]
      have hsum : ∑ k ∈ Finset.range (m / 2 + 1),
          starRingEnd ℂ (((-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) / ((2 * k)! : ℂ)) *
            mathieuCoeff c q a₀ a₁ (m - 2 * k)) =
          ∑ k ∈ Finset.range (m / 2 + 1),
            ((-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) / ((2 * k)! : ℂ)) *
              mathieuCoeff (starRingEnd ℂ c) (starRingEnd ℂ q)
                (starRingEnd ℂ a₀) (starRingEnd ℂ a₁) (m - 2 * k) :=
        Finset.sum_congr rfl fun k _ ↦ by simp [map_ofNat, ih (m - 2 * k) (by omega)]
      rw [hsum]

private lemma mathieuCoeff_norm_mul_pow_le (c q a₀ a₁ : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ‖mathieuCoeff c q a₀ a₁ n‖ * R ^ n ≤ M := by
  let B : ℝ := ‖c‖ + 2 * ‖q‖ * Real.exp (2 * R)
  let N : ℕ := Nat.ceil (R ^ 2 * B)
  let M : ℝ := max (1 : ℝ) (∑ m ∈ Finset.range (N + 2), ‖mathieuCoeff c q a₀ a₁ m‖ * R ^ m)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M, hM, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < N + 2
    · exact (Finset.single_le_sum (f := fun m ↦ ‖mathieuCoeff c q a₀ a₁ m‖ * R ^ m)
        (fun m _ ↦ by positivity) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hRB_le : R ^ 2 * B ≤ (m + 2 : ℝ) * (m + 1 : ℝ) := by
        have hN1 : R ^ 2 * B ≤ (N : ℝ) := Nat.le_ceil _
        have hm1 : (N : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : N ≤ m + 1)
        have hm2 : (m + 1 : ℝ) ≤ (m + 2 : ℝ) * (m + 1 : ℝ) := by nlinarith
        linarith
      let term (k : ℕ) : ℂ := ((-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) / ((2 * k)! : ℂ)) *
        mathieuCoeff c q a₀ a₁ (m - 2 * k)
      have hsum_exp : ∑ k ∈ Finset.range (m / 2 + 1),
          (2 * R) ^ (2 * k) / ((2 * k)! : ℝ) ≤ Real.exp (2 * R) := by
        have himg : (Finset.range (m / 2 + 1)).image (2 * ·) ⊆ Finset.range (m + 2) := by
          intro j hj; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          rw [Finset.mem_range] at hk ⊢; omega
        calc ∑ k ∈ Finset.range (m / 2 + 1), (2 * R) ^ (2 * k) / ((2 * k)! : ℝ)
            = ∑ j ∈ (Finset.range (m / 2 + 1)).image (2 * ·), (2 * R) ^ j / (j ! : ℝ) :=
                (Finset.sum_image (f := fun j ↦ (2 * R) ^ j / (j ! : ℝ))
                  (fun x _ y _ h ↦ by omega)).symm
          _ ≤ ∑ j ∈ Finset.range (m + 2), (2 * R) ^ j / (j ! : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ ↦ by positivity)
          _ ≤ Real.exp (2 * R) := Real.sum_le_exp_of_nonneg (by positivity) (m + 2)
      have hsum_bound :
          ‖∑ k ∈ Finset.range (m / 2 + 1), term k‖ * R ^ m ≤ Real.exp (2 * R) * M := by
        calc _ ≤ (∑ k ∈ Finset.range (m / 2 + 1), ‖term k‖) * R ^ m :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR.le m)
          _ = ∑ k ∈ Finset.range (m / 2 + 1), ((2 * R) ^ (2 * k) / ((2 * k)! : ℝ)) *
                (‖mathieuCoeff c q a₀ a₁ (m - 2 * k)‖ * R ^ (m - 2 * k)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkm : 2 * k ≤ m := by rw [Finset.mem_range] at hk; omega
              dsimp only [term]
              rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                norm_pow, Complex.norm_ofNat, Complex.norm_natCast, mul_pow,
                show R ^ m = R ^ (2 * k) * R ^ (m - 2 * k) by
                  rw [← pow_add, Nat.add_sub_of_le hkm]]
              ring
          _ ≤ ∑ k ∈ Finset.range (m / 2 + 1), ((2 * R) ^ (2 * k) / ((2 * k)! : ℝ)) * M :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                (ih (m - 2 * k) (by omega)) (by positivity)
          _ = (∑ k ∈ Finset.range (m / 2 + 1), (2 * R) ^ (2 * k) / ((2 * k)! : ℝ)) * M :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ Real.exp (2 * R) * M := mul_le_mul_of_nonneg_right hsum_exp hM.le
      have hrec := congrArg norm (mathieuCoeff_succ_succ_div c q a₀ a₁ m)
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at hrec
      have hnum : ‖-c * mathieuCoeff c q a₀ a₁ m + 2 * q * ∑ k ∈ Finset.range (m / 2 + 1),
          term k‖ * R ^ m ≤ B * M := by
        calc _ ≤ (‖-c * mathieuCoeff c q a₀ a₁ m‖ +
              ‖2 * q * ∑ k ∈ Finset.range (m / 2 + 1), term k‖) * R ^ m :=
              mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hR.le m)
          _ = ‖c‖ * (‖mathieuCoeff c q a₀ a₁ m‖ * R ^ m) +
              2 * ‖q‖ * (‖∑ k ∈ Finset.range (m / 2 + 1), term k‖ * R ^ m) := by
              rw [add_mul, norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat]; ring
          _ ≤ ‖c‖ * M + 2 * ‖q‖ * (Real.exp (2 * R) * M) :=
              add_le_add (mul_le_mul_of_nonneg_left (ih m (by omega)) (norm_nonneg c))
                (mul_le_mul_of_nonneg_left hsum_bound (by positivity))
          _ = B * M := by dsimp [B]; ring
      calc ‖mathieuCoeff c q a₀ a₁ (m + 2)‖ * R ^ (m + 2)
          = (‖-c * mathieuCoeff c q a₀ a₁ m + 2 * q * ∑ k ∈ Finset.range (m / 2 + 1),
              term k‖ * R ^ m) * R ^ 2 / ((m + 2 : ℝ) * (m + 1 : ℝ)) := by
              rw [hrec, pow_add]; push_cast; ring
        _ ≤ (B * M) * R ^ 2 / ((m + 2 : ℝ) * (m + 1 : ℝ)) := by gcongr
        _ = (R ^ 2 * B / ((m + 2 : ℝ) * (m + 1 : ℝ))) * M := by ring
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hRB_le) hM.le
        _ = M := one_mul M

private lemma summable_norm_mathieuCoeff_mul_pow (c q a₀ a₁ z : ℂ) :
    Summable fun n : ℕ ↦ ‖mathieuCoeff c q a₀ a₁ n‖ * ‖z‖ ^ n := by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨M, _, hbound⟩ := mathieuCoeff_norm_mul_pow_le c q a₀ a₁ hR
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hR).mpr (lt_add_one ‖z‖))).mul_left
      M)
  rw [show ‖mathieuCoeff c q a₀ a₁ n‖ * ‖z‖ ^ n =
    (‖mathieuCoeff c q a₀ a₁ n‖ * R ^ n) * (‖z‖ / R) ^ n by rw [div_pow]; field_simp [hR.ne']]
  exact mul_le_mul_of_nonneg_right (hbound n) (by positivity)

private lemma summable_mathieuCoeff_mul_pow (c q a₀ a₁ z : ℂ) :
    Summable fun n : ℕ ↦ mathieuCoeff c q a₀ a₁ n * z ^ n :=
  Summable.of_norm ((summable_norm_mathieuCoeff_mul_pow c q a₀ a₁ z).congr fun n ↦ by
    rw [norm_mul, norm_pow])

private def mathieuSeries (c q a₀ a₁ z : ℂ) : ℂ :=
  ∑' n : ℕ, mathieuCoeff c q a₀ a₁ n * z ^ n

private lemma hasFPowerSeriesOnBall_mathieuSeries (c q a₀ a₁ : ℂ) :
    HasFPowerSeriesOnBall (mathieuSeries c q a₀ a₁)
      (FormalMultilinearSeries.ofScalars ℂ (mathieuCoeff c q a₀ a₁)) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℂ (mathieuCoeff c q a₀ a₁)
  have hrad : p.radius = ⊤ :=
    FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦
      (summable_norm_mathieuCoeff_mul_pow c q a₀ a₁ (r : ℂ)).congr fun n ↦ by simp [p]
  refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
  rw [zero_add, mathieuSeries]
  exact (summable_mathieuCoeff_mul_pow c q a₀ a₁ y).hasSum.congr_fun fun n ↦ by simp [mul_comm]

private lemma iteratedDeriv_mathieuSeries_zero (c q a₀ a₁ : ℂ) (n : ℕ) :
    iteratedDeriv n (mathieuSeries c q a₀ a₁) 0 / (n ! : ℂ) = mathieuCoeff c q a₀ a₁ n := by
  have h := (hasFPowerSeriesOnBall_mathieuSeries c q a₀ a₁)
    |>.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := 0) (by simp) n
  rw [h, tsum_eq_single n]
  · simp [Nat.descFactorial_self, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · intro k hk; rcases hk.lt_or_gt with hlt | hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp [zero_pow (by omega : k - n ≠ 0)]

private lemma analyticOnNhd_mathieuSeries (c q a₀ a₁ : ℂ) :
    AnalyticOnNhd ℂ (mathieuSeries c q a₀ a₁) Set.univ := by
  simpa using (hasFPowerSeriesOnBall_mathieuSeries c q a₀ a₁).analyticOnNhd

private lemma deriv_deriv_mathieuSeries (c q a₀ a₁ z : ℂ) :
    deriv (deriv (mathieuSeries c q a₀ a₁)) z +
      (c - 2 * q * cos (2 * z)) * mathieuSeries c q a₀ a₁ z = 0 := by
  let a := mathieuCoeff c q a₀ a₁
  let f := mathieuSeries c q a₀ a₁
  have h2 := (hasFPowerSeriesOnBall_mathieuSeries c q a₀ a₁)
    |>.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := z) (by simp) 2
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hs_d2_norm : Summable fun k : ℕ ↦ ‖(k.descFactorial 2 : ℂ) * a k * z ^ (k - 2)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_norm_mathieuCoeff_mul_pow c q a₀ a₁ (((4 * (‖z‖ + 1) : ℝ) : ℂ)))
    have hk2 : (k.descFactorial 2 : ℝ) ≤ (4 : ℝ) ^ k := by
      have h1 : (k.descFactorial 2 : ℝ) ≤ (k : ℝ) ^ 2 := by
        exact_mod_cast Nat.descFactorial_le_pow k 2
      have h2' : (k : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (Nat.lt_pow_self (a := 2) (by omega) (n := k)).le
      calc (k.descFactorial 2 : ℝ) ≤ (k : ℝ) ^ 2 := h1
        _ ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) h2' 2
        _ = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have hzk : ‖z‖ ^ (k - 2) ≤ (‖z‖ + 1) ^ k :=
      (pow_le_pow_left₀ (norm_nonneg z) (by linarith) (k - 2)).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Nat.sub_le k 2))
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc (k.descFactorial 2 : ℝ) * ‖a k‖ * ‖z‖ ^ (k - 2)
        = ‖a k‖ * ((k.descFactorial 2 : ℝ) * ‖z‖ ^ (k - 2)) := by ring
      _ ≤ ‖a k‖ * ((4 : ℝ) ^ k * (‖z‖ + 1) ^ k) := by gcongr
      _ = ‖a k‖ * (4 * (‖z‖ + 1)) ^ k := by rw [mul_pow]
  have hd2_sum : HasSum
      (fun n : ℕ ↦ (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * a (n + 2)) * z ^ n)
      (deriv (deriv f) z) := by
    have hshift := (hs_d2_norm.of_norm.comp_injective (add_left_injective 2)).hasSum
    rw [h2, ← hs_d2_norm.of_norm.sum_add_tsum_nat_add 2,
      show ∑ i ∈ Finset.range 2, (i.descFactorial 2 : ℂ) * a i * z ^ (i - 2) = 0 by
        simp [Finset.sum_range_succ], zero_add]
    refine hshift.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.add_sub_cancel]; push_cast; ring
  have hc_sum : HasSum (fun n : ℕ ↦ (c * a n) * z ^ n) (c * f z) :=
    ((summable_mathieuCoeff_mul_pow c q a₀ a₁ z).hasSum.mul_left c).congr_fun fun _ ↦ by ring
  let b : ℕ → ℂ := fun m ↦ if Even m then (-1 : ℂ) ^ (m / 2) * (2 : ℂ) ^ m / (m ! : ℂ) else 0
  have hb_norm : Summable fun m : ℕ ↦ ‖b m * z ^ m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (Real.summable_pow_div_factorial (2 * ‖z‖))
    rw [norm_mul, norm_pow]; dsimp only [b]; split_ifs
    · rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        Complex.norm_ofNat, Complex.norm_natCast, mul_pow, mul_div_right_comm]
    · simp only [norm_zero, zero_mul]; positivity
  have hb_sum : cos (2 * z) = ∑' m : ℕ, b m * z ^ m := by
    have hmul : Function.Injective (2 * · : ℕ → ℕ) :=
      fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left zero_lt_two h
    refine ((hmul.hasSum_iff fun m hm ↦ ?_).mp ((Complex.hasSum_cos (2 * z)).congr_fun
      fun k ↦ ?_)).tsum_eq.symm
    · have hodd : ¬ Even m := fun ⟨k, hk⟩ ↦ hm ⟨k, by dsimp; omega⟩
      simp [b, hodd]
    · simp only [Function.comp_apply, b, even_two_mul, ↓reduceIte, Nat.mul_div_right _ zero_lt_two]
      rw [mul_pow]; ring
  have hf_norm : Summable fun l : ℕ ↦ ‖a l * z ^ l‖ :=
    (summable_norm_mathieuCoeff_mul_pow c q a₀ a₁ z).congr fun n ↦ by rw [norm_mul, norm_pow]
  have hprod := (hasSum_sum_range_mul_of_summable_norm hb_norm hf_norm).mul_left (2 * q)
  rw [← hb_sum, show (∑' l : ℕ, a l * z ^ l) = f z from rfl] at hprod
  have hq_sum : HasSum (fun n : ℕ ↦ (2 * q * ∑ k ∈ Finset.range (n / 2 + 1),
        ((-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) / ((2 * k)! : ℂ)) * a (n - 2 * k)) * z ^ n)
      (2 * q * (cos (2 * z) * f z)) := by
    refine hprod.congr_fun fun n ↦ ?_
    have hpow : ∑ m ∈ Finset.range (n + 1), (b m * z ^ m) * (a (n - m) * z ^ (n - m)) =
        (∑ m ∈ Finset.range (n + 1), b m * a (n - m)) * z ^ n := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      calc (b m * z ^ m) * (a (n - m) * z ^ (n - m))
          = (b m * a (n - m)) * (z ^ m * z ^ (n - m)) := by ring
        _ = (b m * a (n - m)) * z ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
    have hsplit : ∑ m ∈ Finset.range (n + 1), b m * a (n - m) = ∑ k ∈ Finset.range (n / 2 + 1),
        ((-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) / ((2 * k)! : ℂ)) * a (n - 2 * k) := by
      have hev_eq : ∑ m ∈ Finset.range (n + 1), b m * a (n - m) =
          ∑ m ∈ (Finset.range (n + 1)).filter Even, b m * a (n - m) := by
        symm; refine Finset.sum_filter_of_ne fun m _ hm ↦ ?_
        by_contra hodd; apply hm; dsimp only [b]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), zero_mul]
      rw [hev_eq]
      refine Finset.sum_nbij' (fun m ↦ m / 2) (fun k ↦ 2 * k) ?_ ?_ ?_ ?_ ?_
      · intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmr, _⟩
        rw [Finset.mem_range] at hmr ⊢; omega
      · intro k hk; rw [Finset.mem_filter, Finset.mem_range]; rw [Finset.mem_range] at hk
        exact ⟨by omega, even_two_mul k⟩
      · intro m hm; rcases Finset.mem_filter.mp hm with ⟨_, ⟨r, rfl⟩⟩; omega
      · intro k _; exact Nat.mul_div_right k zero_lt_two
      · intro m hm; rcases Finset.mem_filter.mp hm with ⟨_, ⟨r, rfl⟩⟩
        rw [show r + r = 2 * r by omega]; simp [b]
    rw [hpow, hsplit]; ring
  have hzero : HasSum (fun n : ℕ ↦ ((((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * a (n + 2)) +
      c * a n - 2 * q * ∑ k ∈ Finset.range (n / 2 + 1),
        ((-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) / ((2 * k)! : ℂ)) * a (n - 2 * k)) * z ^ n) 0 := by
    refine hasSum_zero.congr_fun fun n ↦ ?_
    have hrec := mathieuCoeff_succ_succ c q a₀ a₁ n; dsimp only [a]; rw [hrec]; ring_nf
  have heq := (((hd2_sum.add hc_sum).sub hq_sum).congr_fun fun _ ↦ by ring).unique hzero
  linear_combination heq

/-! ### Part 1: Canonical complex Mathieu functions, regularity, origin values, and parity -/

/-- Canonical complex even Mathieu function $\mathcal{M}c(c, q, z)$ solving
$y''(z) + (c - 2 q \cos(2 z))\, y(z) = 0$ with $y(0) = 1$ and $y'(0) = 0$. -/
def mathieuEven (c q z : ℂ) : ℂ :=
  ∑' n : ℕ, (Nat.rec (fun k ↦ if k = 0 then (1 : ℂ) else 0) (fun m a k ↦
    if k = m + 2 then (-c * a m + 2 * q * ∑ j ∈ Finset.range (m / 2 + 1),
      ((-1 : ℂ) ^ j * (2 : ℂ) ^ (2 * j) / ((2 * j)! : ℂ)) * a (m - 2 * j)) /
      (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) else a k) n n) * z ^ n

/-- Definitional Taylor-series formula for `Complex.mathieuEven`. -/
theorem mathieuEven_def (c q z : ℂ) : mathieuEven c q z =
    ∑' n : ℕ, (Nat.rec (fun k ↦ if k = 0 then (1 : ℂ) else 0) (fun m a k ↦
      if k = m + 2 then (-c * a m + 2 * q * ∑ j ∈ Finset.range (m / 2 + 1),
        ((-1 : ℂ) ^ j * (2 : ℂ) ^ (2 * j) / ((2 * j)! : ℂ)) * a (m - 2 * j)) /
        (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) else a k) n n) * z ^ n := by rfl

/-- Canonical complex odd Mathieu function $\mathcal{M}s(c, q, z)$ solving
$y''(z) + (c - 2 q \cos(2 z))\, y(z) = 0$ with $y(0) = 0$ and $y'(0) = 1$. -/
def mathieuOdd (c q z : ℂ) : ℂ :=
  ∑' n : ℕ, (Nat.rec (fun k ↦ if k = 0 then (0 : ℂ) else 1) (fun m a k ↦
    if k = m + 2 then (-c * a m + 2 * q * ∑ j ∈ Finset.range (m / 2 + 1),
      ((-1 : ℂ) ^ j * (2 : ℂ) ^ (2 * j) / ((2 * j)! : ℂ)) * a (m - 2 * j)) /
      (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) else a k) n n) * z ^ n

/-- Definitional Taylor-series formula for `Complex.mathieuOdd`. -/
theorem mathieuOdd_def (c q z : ℂ) : mathieuOdd c q z =
    ∑' n : ℕ, (Nat.rec (fun k ↦ if k = 0 then (0 : ℂ) else 1) (fun m a k ↦
      if k = m + 2 then (-c * a m + 2 * q * ∑ j ∈ Finset.range (m / 2 + 1),
        ((-1 : ℂ) ^ j * (2 : ℂ) ^ (2 * j) / ((2 * j)! : ℂ)) * a (m - 2 * j)) /
        (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) else a k) n n) * z ^ n := by rfl

private lemma mathieuEven_eq_series (c q : ℂ) : mathieuEven c q = mathieuSeries c q 1 0 := rfl

private lemma mathieuOdd_eq_series (c q : ℂ) : mathieuOdd c q = mathieuSeries c q 0 1 := rfl

/-- Global Maclaurin power series expansion of `Complex.mathieuEven c q` on `ℂ`. -/
theorem hasFPowerSeriesOnBall_mathieuEven (c q : ℂ) :
    HasFPowerSeriesOnBall (mathieuEven c q)
      (FormalMultilinearSeries.ofScalars ℂ
        fun n ↦ iteratedDeriv n (mathieuEven c q) 0 / (n ! : ℂ)) 0 ⊤ := by
  have heq : (fun n ↦ iteratedDeriv n (mathieuEven c q) 0 / (n ! : ℂ)) = mathieuCoeff c q 1 0 :=
    funext fun n ↦ iteratedDeriv_mathieuSeries_zero c q 1 0 n
  rw [heq, mathieuEven_eq_series]; exact hasFPowerSeriesOnBall_mathieuSeries c q 1 0

/-- Global Maclaurin power series expansion of `Complex.mathieuOdd c q` on `ℂ`. -/
theorem hasFPowerSeriesOnBall_mathieuOdd (c q : ℂ) :
    HasFPowerSeriesOnBall (mathieuOdd c q)
      (FormalMultilinearSeries.ofScalars ℂ
        fun n ↦ iteratedDeriv n (mathieuOdd c q) 0 / (n ! : ℂ)) 0 ⊤ := by
  have heq : (fun n ↦ iteratedDeriv n (mathieuOdd c q) 0 / (n ! : ℂ)) = mathieuCoeff c q 0 1 :=
    funext fun n ↦ iteratedDeriv_mathieuSeries_zero c q 0 1 n
  rw [heq, mathieuOdd_eq_series]; exact hasFPowerSeriesOnBall_mathieuSeries c q 0 1

/-- `Complex.mathieuEven c q` is complex analytic at every `z : ℂ`. -/
@[fun_prop] theorem analyticAt_mathieuEven (c q z : ℂ) : AnalyticAt ℂ (mathieuEven c q) z :=
  analyticOnNhd_mathieuSeries c q 1 0 z (Set.mem_univ z)

/-- `Complex.mathieuEven c q` is entire on `ℂ`. -/
theorem analyticOnNhd_mathieuEven (c q : ℂ) : AnalyticOnNhd ℂ (mathieuEven c q) Set.univ :=
  analyticOnNhd_mathieuSeries c q 1 0

/-- `Complex.mathieuEven c q` is `ℂ`-differentiable on `ℂ`. -/
@[fun_prop] theorem differentiable_mathieuEven (c q : ℂ) : Differentiable ℂ (mathieuEven c q) :=
  fun z ↦ (analyticAt_mathieuEven c q z).differentiableAt

/-- `deriv (Complex.mathieuEven c q)` is `ℂ`-differentiable on `ℂ`. -/
@[fun_prop] theorem differentiable_deriv_mathieuEven (c q : ℂ) :
    Differentiable ℂ (deriv (mathieuEven c q)) :=
  fun z ↦ (analyticAt_mathieuEven c q z).deriv.differentiableAt

/-- `Complex.mathieuEven c q` is `C^n` on `ℂ` for every order `n`. -/
@[fun_prop] theorem contDiff_mathieuEven {n : WithTop ℕ∞} (c q : ℂ) :
    ContDiff ℂ n (mathieuEven c q) := (analyticOnNhd_mathieuEven c q).contDiff

/-- `Complex.mathieuEven c q` is continuous on `ℂ`. -/
@[fun_prop] theorem continuous_mathieuEven (c q : ℂ) : Continuous (mathieuEven c q) :=
  (differentiable_mathieuEven c q).continuous

/-- `Complex.mathieuOdd c q` is complex analytic at every `z : ℂ`. -/
@[fun_prop] theorem analyticAt_mathieuOdd (c q z : ℂ) : AnalyticAt ℂ (mathieuOdd c q) z :=
  analyticOnNhd_mathieuSeries c q 0 1 z (Set.mem_univ z)

/-- `Complex.mathieuOdd c q` is entire on `ℂ`. -/
theorem analyticOnNhd_mathieuOdd (c q : ℂ) : AnalyticOnNhd ℂ (mathieuOdd c q) Set.univ :=
  analyticOnNhd_mathieuSeries c q 0 1

/-- `Complex.mathieuOdd c q` is `ℂ`-differentiable on `ℂ`. -/
@[fun_prop] theorem differentiable_mathieuOdd (c q : ℂ) : Differentiable ℂ (mathieuOdd c q) :=
  fun z ↦ (analyticAt_mathieuOdd c q z).differentiableAt

/-- `deriv (Complex.mathieuOdd c q)` is `ℂ`-differentiable on `ℂ`. -/
@[fun_prop] theorem differentiable_deriv_mathieuOdd (c q : ℂ) :
    Differentiable ℂ (deriv (mathieuOdd c q)) :=
  fun z ↦ (analyticAt_mathieuOdd c q z).deriv.differentiableAt

/-- `Complex.mathieuOdd c q` is `C^n` on `ℂ` for every order `n`. -/
@[fun_prop] theorem contDiff_mathieuOdd {n : WithTop ℕ∞} (c q : ℂ) :
    ContDiff ℂ n (mathieuOdd c q) := (analyticOnNhd_mathieuOdd c q).contDiff

/-- `Complex.mathieuOdd c q` is continuous on `ℂ`. -/
@[fun_prop] theorem continuous_mathieuOdd (c q : ℂ) : Continuous (mathieuOdd c q) :=
  (differentiable_mathieuOdd c q).continuous

/-- Origin value $\mathcal{M}c(c, q, 0) = 1$. -/
@[simp, grind =] theorem mathieuEven_zero (c q : ℂ) : mathieuEven c q 0 = 1 := by
  rw [mathieuEven_eq_series, mathieuSeries, tsum_eq_single 0]
  · simp [mathieuCoeff_zero]
  · exact fun n hn ↦ by simp [zero_pow hn]

/-- Origin derivative $\mathcal{M}c'(c, q, 0) = 0$. -/
@[simp, grind =] theorem deriv_mathieuEven_zero (c q : ℂ) : deriv (mathieuEven c q) 0 = 0 := by
  have h := iteratedDeriv_mathieuSeries_zero c q 1 0 1
  rw [iteratedDeriv_one, ← mathieuEven_eq_series, mathieuCoeff_one] at h; simpa using h

/-- Origin value $\mathcal{M}s(c, q, 0) = 0$. -/
@[simp, grind =] theorem mathieuOdd_zero (c q : ℂ) : mathieuOdd c q 0 = 0 := by
  rw [mathieuOdd_eq_series, mathieuSeries, tsum_eq_single 0]
  · simp [mathieuCoeff_zero]
  · exact fun n hn ↦ by simp [zero_pow hn]

/-- Origin derivative $\mathcal{M}s'(c, q, 0) = 1$. -/
@[simp, grind =] theorem deriv_mathieuOdd_zero (c q : ℂ) : deriv (mathieuOdd c q) 0 = 1 := by
  have h := iteratedDeriv_mathieuSeries_zero c q 0 1 1
  rw [iteratedDeriv_one, ← mathieuOdd_eq_series, mathieuCoeff_one] at h; simpa using h

/-- Even parity $\mathcal{M}c(c, q, -z) = \mathcal{M}c(c, q, z)$. -/
@[simp, grind =] theorem mathieuEven_neg (c q z : ℂ) :
    mathieuEven c q (-z) = mathieuEven c q z := by
  rw [mathieuEven_eq_series, mathieuSeries, mathieuSeries]; congr 1; ext n
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_pow]
  · have hz := mathieuCoeff_parity_eq_zero c q 1 0 Odd (fun h ↦ absurd h (by decide))
      (fun _ ↦ rfl) (fun m k ⟨r, hr⟩ hkm ↦ ⟨r - 1 - k, by omega⟩) n hn
    rw [hz, zero_mul, zero_mul]

/-- Odd parity $\mathcal{M}s(c, q, -z) = -\mathcal{M}s(c, q, z)$. -/
@[simp, grind =] theorem mathieuOdd_neg (c q z : ℂ) : mathieuOdd c q (-z) = -mathieuOdd c q z := by
  rw [mathieuOdd_eq_series, mathieuSeries, mathieuSeries, ← tsum_neg]; congr 1; ext n
  rcases Nat.even_or_odd n with hn | hn
  · have hz := mathieuCoeff_parity_eq_zero c q 0 1 Even (fun _ ↦ rfl)
      (fun h ↦ absurd h (by decide)) (fun m k ⟨r, hr⟩ hkm ↦ ⟨r - 1 - k, by omega⟩) n hn
    rw [hz, zero_mul, zero_mul, neg_zero]
  · rw [hn.neg_pow, mul_neg]

/-! ### Part 2: Schwarz reflection, real-axis, and imaginary-axis reality -/

/-- Schwarz reflection $\mathcal{M}c(c, q, \overline{z}) = \overline{\mathcal{M}c(c, q, z)}$ for
$c, q \in \mathbb{R}$. -/
theorem mathieuEven_conj (c q : ℝ) (z : ℂ) :
    mathieuEven c q (starRingEnd ℂ z) = starRingEnd ℂ (mathieuEven c q z) := by
  rw [mathieuEven_eq_series, mathieuSeries]
  exact (summable_mathieuCoeff_mul_pow c q 1 0 (starRingEnd ℂ z)).hasSum.unique
    ((conjCLE.toContinuousLinearMap.hasSum
      (summable_mathieuCoeff_mul_pow c q 1 0 z).hasSum).congr_fun
      fun _ ↦ by simp [mathieuCoeff_conj])

/-- Schwarz reflection $\mathcal{M}s(c, q, \overline{z}) = \overline{\mathcal{M}s(c, q, z)}$ for
$c, q \in \mathbb{R}$. -/
theorem mathieuOdd_conj (c q : ℝ) (z : ℂ) :
    mathieuOdd c q (starRingEnd ℂ z) = starRingEnd ℂ (mathieuOdd c q z) := by
  rw [mathieuOdd_eq_series, mathieuSeries]
  exact (summable_mathieuCoeff_mul_pow c q 0 1 (starRingEnd ℂ z)).hasSum.unique
    ((conjCLE.toContinuousLinearMap.hasSum
      (summable_mathieuCoeff_mul_pow c q 0 1 z).hasSum).congr_fun
      fun _ ↦ by simp [mathieuCoeff_conj])

/-- Real-axis reality of `Complex.mathieuEven`. -/
@[grind =] theorem mathieuEven_ofReal_im (c q x : ℝ) : (mathieuEven c q x).im = 0 := by
  have h := mathieuEven_conj c q x; rw [conj_ofReal] at h; exact conj_eq_iff_im.mp h.symm

/-- Real-axis reality of `Complex.mathieuOdd`. -/
@[grind =] theorem mathieuOdd_ofReal_im (c q x : ℝ) : (mathieuOdd c q x).im = 0 := by
  have h := mathieuOdd_conj c q x; rw [conj_ofReal] at h; exact conj_eq_iff_im.mp h.symm

/-- Imaginary-axis reality of `Complex.mathieuEven (c : ℂ) (q : ℂ) (I * u)`. -/
@[grind =] theorem mathieuEven_I_mul_ofReal_im (c q u : ℝ) :
    (mathieuEven c q (I * u)).im = 0 := by
  refine conj_eq_iff_im.mp ?_
  calc starRingEnd ℂ (mathieuEven c q (I * u))
      = mathieuEven c q (starRingEnd ℂ (I * u)) := (mathieuEven_conj c q (I * u)).symm
    _ = mathieuEven c q (-(I * u)) := by simp [map_mul, conj_I, conj_ofReal]
    _ = mathieuEven c q (I * u) := mathieuEven_neg c q _

/-- Imaginary-axis reality of `-I * Complex.mathieuOdd (c : ℂ) (q : ℂ) (I * u)`. -/
@[grind =] theorem neg_I_mul_mathieuOdd_I_mul_ofReal_im (c q u : ℝ) :
    (-I * mathieuOdd c q (I * u)).im = 0 := by
  refine conj_eq_iff_im.mp ?_
  calc starRingEnd ℂ (-I * mathieuOdd c q (I * u))
      = I * starRingEnd ℂ (mathieuOdd c q (I * u)) := by simp [map_mul, map_neg, conj_I]
    _ = I * mathieuOdd c q (starRingEnd ℂ (I * u)) := by rw [mathieuOdd_conj]
    _ = I * mathieuOdd c q (-(I * u)) := by simp [map_mul, conj_I, conj_ofReal]
    _ = -I * mathieuOdd c q (I * u) := by rw [mathieuOdd_neg]; ring

end Complex

namespace Real

/-- Canonical real even Mathieu function $\mathcal{M}c(c, q, x)$. -/
def mathieuEven (c q x : ℝ) : ℝ := (Complex.mathieuEven c q x).re

/-- Definitional unfolding of `Real.mathieuEven`. -/
theorem mathieuEven_def (c q x : ℝ) : mathieuEven c q x = (Complex.mathieuEven c q x).re := by rfl

/-- Canonical real odd Mathieu function $\mathcal{M}s(c, q, x)$. -/
def mathieuOdd (c q x : ℝ) : ℝ := (Complex.mathieuOdd c q x).re

/-- Definitional unfolding of `Real.mathieuOdd`. -/
theorem mathieuOdd_def (c q x : ℝ) : mathieuOdd c q x = (Complex.mathieuOdd c q x).re := by rfl

/-- Canonical real even modified Mathieu function $\mathcal{M}c(c, q, i u)$. -/
def mathieuEvenModified (c q u : ℝ) : ℝ := (Complex.mathieuEven c q (Complex.I * u)).re

/-- Definitional unfolding of `Real.mathieuEvenModified`. -/
theorem mathieuEvenModified_def (c q u : ℝ) :
    mathieuEvenModified c q u = (Complex.mathieuEven c q (Complex.I * u)).re := by rfl

/-- Canonical real odd modified Mathieu function $-i\,\mathcal{M}s(c, q, i u)$. -/
def mathieuOddModified (c q u : ℝ) : ℝ := (-Complex.I * Complex.mathieuOdd c q (Complex.I * u)).re

/-- Definitional unfolding of `Real.mathieuOddModified`. -/
theorem mathieuOddModified_def (c q u : ℝ) :
    mathieuOddModified c q u = (-Complex.I * Complex.mathieuOdd c q (Complex.I * u)).re := by rfl

end Real

namespace Complex

/-- Compatibility of `Complex.mathieuEven` and `Real.mathieuEven` along `ℝ`. -/
@[simp, grind =] theorem mathieuEven_ofReal (c q x : ℝ) :
    mathieuEven c q x = (Real.mathieuEven c q x : ℂ) :=
  Complex.ext (by rw [Real.mathieuEven_def, ofReal_re]) (by rw [ofReal_im, mathieuEven_ofReal_im])

/-- Compatibility of `Complex.mathieuOdd` and `Real.mathieuOdd` along `ℝ`. -/
@[simp, grind =] theorem mathieuOdd_ofReal (c q x : ℝ) :
    mathieuOdd c q x = (Real.mathieuOdd c q x : ℂ) :=
  Complex.ext (by rw [Real.mathieuOdd_def, ofReal_re]) (by rw [ofReal_im, mathieuOdd_ofReal_im])

/-- Compatibility of `Complex.mathieuEven` on $i\mathbb{R}$ with `Real.mathieuEvenModified`. -/
@[simp, grind =] theorem mathieuEven_I_mul_ofReal (c q u : ℝ) :
    mathieuEven c q (I * u) = (Real.mathieuEvenModified c q u : ℂ) :=
  Complex.ext (by rw [Real.mathieuEvenModified_def, ofReal_re])
    (by rw [ofReal_im, mathieuEven_I_mul_ofReal_im])

/-- Compatibility of `-I * Complex.mathieuOdd (I * ·)` with `Real.mathieuOddModified`. -/
@[grind =] theorem neg_I_mul_mathieuOdd_I_mul_ofReal (c q u : ℝ) :
    -I * mathieuOdd c q (I * u) = (Real.mathieuOddModified c q u : ℂ) :=
  Complex.ext (by rw [Real.mathieuOddModified_def, ofReal_re])
    (by rw [ofReal_im, neg_I_mul_mathieuOdd_I_mul_ofReal_im])

/-- Simp-normal compatibility of `-(I * Complex.mathieuOdd (I * ·))` with
`Real.mathieuOddModified`. -/
@[simp] theorem neg_mul_I_mathieuOdd_I_mul_ofReal (c q u : ℝ) :
    -(I * mathieuOdd c q (I * u)) = (Real.mathieuOddModified c q u : ℂ) := by
  simpa [neg_mul] using neg_I_mul_mathieuOdd_I_mul_ofReal c q u

/-- **Complex Mathieu ODE for `Complex.mathieuEven`**. -/
theorem deriv_deriv_mathieuEven (c q z : ℂ) :
    deriv (deriv (mathieuEven c q)) z + (c - 2 * q * cos (2 * z)) * mathieuEven c q z = 0 :=
  deriv_deriv_mathieuSeries c q 1 0 z

/-- **Complex Mathieu ODE for `Complex.mathieuOdd`**. -/
theorem deriv_deriv_mathieuOdd (c q z : ℂ) :
    deriv (deriv (mathieuOdd c q)) z + (c - 2 * q * cos (2 * z)) * mathieuOdd c q z = 0 :=
  deriv_deriv_mathieuSeries c q 0 1 z

/-- **Imaginary-axis modified Mathieu reduction**: if $y''(z) + (c - 2 q \cos(2 z))\, y(z) = 0$ on
$\mathbb{C}$, then $f(u) = y(i u)$ solves $f''(u) + (-c + 2 q + 4 q \sinh^2 u)\, f(u) = 0$. -/
theorem deriv_deriv_comp_I_mul_of_mathieu_ode {c q : ℂ} {y : ℂ → ℂ} (hy : Differentiable ℂ y)
    (hy' : Differentiable ℂ (deriv y))
    (hode : ∀ z : ℂ, deriv (deriv y) z + (c - 2 * q * cos (2 * z)) * y z = 0) (u : ℝ) :
    deriv (deriv fun t : ℝ ↦ y (I * t)) u +
      (-c + 2 * q + 4 * q * (Real.sinh u : ℂ) ^ 2) * y (I * u) = 0 := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ I * (s : ℂ)) I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul I
  have hd1 : deriv (fun t : ℝ ↦ y (I * t)) = fun t : ℝ ↦ I * deriv y (I * t) := by
    ext t
    simpa [Function.comp_def, smul_eq_mul] using ((hy (I * t)).hasDerivAt.scomp t (hline t)).deriv
  have hd2 : deriv (deriv fun t : ℝ ↦ y (I * t)) u = -deriv (deriv y) (I * u) := by
    rw [hd1]
    have hder := (((hy' (I * u)).hasDerivAt.scomp u (hline u)).const_mul I).deriv
    simpa [Function.comp_def, smul_eq_mul, ← mul_assoc, I_mul_I] using hder
  have hcos : cos (2 * (I * (u : ℂ))) = 1 + 2 * (Real.sinh u : ℂ) ^ 2 := by
    rw [show (2 : ℂ) * (I * (u : ℂ)) = ((2 * u : ℝ) : ℂ) * I by push_cast; ring, cos_mul_I,
      ← ofReal_cosh, Real.cosh_two_mul, Real.cosh_sq, ofReal_add, ofReal_add, ofReal_one,
      ofReal_pow]
    ring
  rw [hd2]; have hzu := hode (I * u); rw [hcos] at hzu; linear_combination -hzu

end Complex

private lemma deriv_ofReal_bridge {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : Differentiable ℂ F) (hf : Differentiable ℝ f)
    (hbridge : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ)) (x : ℝ) :
    deriv F (x : ℂ) = ((deriv f x : ℝ) : ℂ) := by
  have hc := (hF (x : ℂ)).hasDerivAt.comp_ofReal
  rw [funext hbridge] at hc; exact hc.unique (hf x).hasDerivAt.ofReal_comp

private lemma deriv_I_mul_ofReal_bridge {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : Differentiable ℂ F) (hf : Differentiable ℝ f)
    (hbridge : ∀ u : ℝ, F (Complex.I * (u : ℂ)) = (f u : ℂ)) (u : ℝ) :
    Complex.I * deriv F (Complex.I * (u : ℂ)) = ((deriv f u : ℝ) : ℂ) := by
  have hline : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I
  have hc := (hF (Complex.I * u)).hasDerivAt.scomp u hline
  rw [Function.comp_def, funext hbridge] at hc
  simpa [smul_eq_mul] using hc.unique (hf u).hasDerivAt.ofReal_comp

private lemma deriv_deriv_real_of_complex {c q : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : Differentiable ℂ F) (hF' : Differentiable ℂ (deriv F))
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hbridge : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ))
    (hode : ∀ z : ℂ, deriv (deriv F) z + ((c : ℂ) - 2 * q * Complex.cos (2 * z)) * F z = 0)
    (x : ℝ) : deriv (deriv f) x + (c - 2 * q * Real.cos (2 * x)) * f x = 0 := by
  have hd2 := deriv_ofReal_bridge hF' hf' (deriv_ofReal_bridge hF hf hbridge) x
  have hzu := hode x; rw [hd2, hbridge x] at hzu
  apply Complex.ofReal_injective; push_cast; exact hzu

private lemma deriv_deriv_real_of_complex_imag {c q : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : Differentiable ℂ F) (hF' : Differentiable ℂ (deriv F))
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hbridge : ∀ u : ℝ, F (Complex.I * u) = (f u : ℂ))
    (hode : ∀ z : ℂ, deriv (deriv F) z + ((c : ℂ) - 2 * q * Complex.cos (2 * z)) * F z = 0)
    (u : ℝ) : deriv (deriv f) u + (-c + 2 * q + 4 * q * Real.sinh u ^ 2) * f u = 0 := by
  have hcomp := Complex.deriv_deriv_comp_I_mul_of_mathieu_ode hF hF' hode u
  have hd : deriv (deriv fun t : ℝ ↦ (f t : ℂ)) u = ((deriv (deriv f) u : ℝ) : ℂ) := by
    rw [show deriv (fun t : ℝ ↦ (f t : ℂ)) = fun t : ℝ ↦ ((deriv f t : ℝ) : ℂ) from
      funext fun t ↦ ((hf t).hasDerivAt.ofReal_comp).deriv]
    exact ((hf' u).hasDerivAt.ofReal_comp).deriv
  rw [funext hbridge, hd, hbridge u] at hcomp
  apply Complex.ofReal_injective; push_cast at hcomp ⊢; exact hcomp

namespace Real

/-! ### Real regularity, origin values, parity, and ODEs -/

/-- `Real.mathieuEven c q` is `C^n` on `ℝ` for every `n : WithTop ℕ∞`. -/
@[fun_prop] theorem contDiff_mathieuEven {n : WithTop ℕ∞} (c q : ℝ) :
    ContDiff ℝ n (mathieuEven c q) := by
  rw [funext (mathieuEven_def c q)]
  exact (Complex.contDiff_mathieuEven (n := n) (c : ℂ) (q : ℂ)).real_of_complex

/-- `Real.mathieuEven c q` is real analytic at every `x : ℝ`. -/
@[fun_prop] theorem analyticAt_mathieuEven (c q x : ℝ) : AnalyticAt ℝ (mathieuEven c q) x :=
  (contDiff_mathieuEven (n := ω) c q).contDiffAt.analyticAt

/-- `Real.mathieuEven c q` is real analytic on `Set.univ`. -/
theorem analyticOnNhd_mathieuEven (c q : ℝ) : AnalyticOnNhd ℝ (mathieuEven c q) Set.univ :=
  fun x _ ↦ analyticAt_mathieuEven c q x

/-- `Real.mathieuEven c q` is differentiable on `ℝ`. -/
@[fun_prop] theorem differentiable_mathieuEven (c q : ℝ) : Differentiable ℝ (mathieuEven c q) :=
  (contDiff_mathieuEven (n := 1) c q).differentiable (by simp)

/-- `deriv (Real.mathieuEven c q)` is differentiable on `ℝ`. -/
@[fun_prop] theorem differentiable_deriv_mathieuEven (c q : ℝ) :
    Differentiable ℝ (deriv (mathieuEven c q)) :=
  (contDiff_mathieuEven (n := 2) c q).differentiable_deriv_two

/-- `Real.mathieuEven c q` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_mathieuEven (c q : ℝ) : Continuous (mathieuEven c q) :=
  (differentiable_mathieuEven c q).continuous

/-- `Real.mathieuOdd c q` is `C^n` on `ℝ` for every `n : WithTop ℕ∞`. -/
@[fun_prop] theorem contDiff_mathieuOdd {n : WithTop ℕ∞} (c q : ℝ) :
    ContDiff ℝ n (mathieuOdd c q) := by
  rw [funext (mathieuOdd_def c q)]
  exact (Complex.contDiff_mathieuOdd (n := n) (c : ℂ) (q : ℂ)).real_of_complex

/-- `Real.mathieuOdd c q` is real analytic at every `x : ℝ`. -/
@[fun_prop] theorem analyticAt_mathieuOdd (c q x : ℝ) : AnalyticAt ℝ (mathieuOdd c q) x :=
  (contDiff_mathieuOdd (n := ω) c q).contDiffAt.analyticAt

/-- `Real.mathieuOdd c q` is real analytic on `Set.univ`. -/
theorem analyticOnNhd_mathieuOdd (c q : ℝ) : AnalyticOnNhd ℝ (mathieuOdd c q) Set.univ :=
  fun x _ ↦ analyticAt_mathieuOdd c q x

/-- `Real.mathieuOdd c q` is differentiable on `ℝ`. -/
@[fun_prop] theorem differentiable_mathieuOdd (c q : ℝ) : Differentiable ℝ (mathieuOdd c q) :=
  (contDiff_mathieuOdd (n := 1) c q).differentiable (by simp)

/-- `deriv (Real.mathieuOdd c q)` is differentiable on `ℝ`. -/
@[fun_prop] theorem differentiable_deriv_mathieuOdd (c q : ℝ) :
    Differentiable ℝ (deriv (mathieuOdd c q)) :=
  (contDiff_mathieuOdd (n := 2) c q).differentiable_deriv_two

/-- `Real.mathieuOdd c q` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_mathieuOdd (c q : ℝ) : Continuous (mathieuOdd c q) :=
  (differentiable_mathieuOdd c q).continuous

/-- `Real.mathieuEvenModified c q` is `C^n` on `ℝ` for every `n : WithTop ℕ∞`. -/
@[fun_prop] theorem contDiff_mathieuEvenModified {n : WithTop ℕ∞} (c q : ℝ) :
    ContDiff ℝ n (mathieuEvenModified c q) := by
  rw [funext (mathieuEvenModified_def c q)]
  exact ((Complex.contDiff_mathieuEven (n := n) (c : ℂ) (q : ℂ)).comp
    (contDiff_const.mul contDiff_id)).real_of_complex

/-- `Real.mathieuEvenModified c q` is real analytic at every `u : ℝ`. -/
@[fun_prop] theorem analyticAt_mathieuEvenModified (c q u : ℝ) :
    AnalyticAt ℝ (mathieuEvenModified c q) u :=
  (contDiff_mathieuEvenModified (n := ω) c q).contDiffAt.analyticAt

/-- `Real.mathieuEvenModified c q` is real analytic on `Set.univ`. -/
theorem analyticOnNhd_mathieuEvenModified (c q : ℝ) :
    AnalyticOnNhd ℝ (mathieuEvenModified c q) Set.univ :=
  fun u _ ↦ analyticAt_mathieuEvenModified c q u

/-- `Real.mathieuEvenModified c q` is differentiable on `ℝ`. -/
@[fun_prop] theorem differentiable_mathieuEvenModified (c q : ℝ) :
    Differentiable ℝ (mathieuEvenModified c q) :=
  (contDiff_mathieuEvenModified (n := 1) c q).differentiable (by simp)

/-- `deriv (Real.mathieuEvenModified c q)` is differentiable on `ℝ`. -/
@[fun_prop] theorem differentiable_deriv_mathieuEvenModified (c q : ℝ) :
    Differentiable ℝ (deriv (mathieuEvenModified c q)) :=
  (contDiff_mathieuEvenModified (n := 2) c q).differentiable_deriv_two

/-- `Real.mathieuEvenModified c q` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_mathieuEvenModified (c q : ℝ) :
    Continuous (mathieuEvenModified c q) := (differentiable_mathieuEvenModified c q).continuous

/-- `Real.mathieuOddModified c q` is `C^n` on `ℝ` for every `n : WithTop ℕ∞`. -/
@[fun_prop] theorem contDiff_mathieuOddModified {n : WithTop ℕ∞} (c q : ℝ) :
    ContDiff ℝ n (mathieuOddModified c q) := by
  rw [funext (mathieuOddModified_def c q)]
  exact (contDiff_const.mul ((Complex.contDiff_mathieuOdd (n := n) (c : ℂ) (q : ℂ)).comp
    (contDiff_const.mul contDiff_id))).real_of_complex

/-- `Real.mathieuOddModified c q` is real analytic at every `u : ℝ`. -/
@[fun_prop] theorem analyticAt_mathieuOddModified (c q u : ℝ) :
    AnalyticAt ℝ (mathieuOddModified c q) u :=
  (contDiff_mathieuOddModified (n := ω) c q).contDiffAt.analyticAt

/-- `Real.mathieuOddModified c q` is real analytic on `Set.univ`. -/
theorem analyticOnNhd_mathieuOddModified (c q : ℝ) :
    AnalyticOnNhd ℝ (mathieuOddModified c q) Set.univ :=
  fun u _ ↦ analyticAt_mathieuOddModified c q u

/-- `Real.mathieuOddModified c q` is differentiable on `ℝ`. -/
@[fun_prop] theorem differentiable_mathieuOddModified (c q : ℝ) :
    Differentiable ℝ (mathieuOddModified c q) :=
  (contDiff_mathieuOddModified (n := 1) c q).differentiable (by simp)

/-- `deriv (Real.mathieuOddModified c q)` is differentiable on `ℝ`. -/
@[fun_prop] theorem differentiable_deriv_mathieuOddModified (c q : ℝ) :
    Differentiable ℝ (deriv (mathieuOddModified c q)) :=
  (contDiff_mathieuOddModified (n := 2) c q).differentiable_deriv_two

/-- `Real.mathieuOddModified c q` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_mathieuOddModified (c q : ℝ) :
    Continuous (mathieuOddModified c q) := (differentiable_mathieuOddModified c q).continuous

end Real

namespace Complex

/-- Compatibility of `deriv (Complex.mathieuEven c q)` and `deriv (Real.mathieuEven c q)`. -/
@[simp, grind =] theorem deriv_mathieuEven_ofReal (c q x : ℝ) :
    deriv (mathieuEven c q) x = ((deriv (Real.mathieuEven c q) x : ℝ) : ℂ) :=
  deriv_ofReal_bridge (differentiable_mathieuEven c q) (Real.differentiable_mathieuEven c q)
    (mathieuEven_ofReal c q) x

/-- Compatibility of `deriv (Complex.mathieuOdd c q)` and `deriv (Real.mathieuOdd c q)`. -/
@[simp, grind =] theorem deriv_mathieuOdd_ofReal (c q x : ℝ) :
    deriv (mathieuOdd c q) x = ((deriv (Real.mathieuOdd c q) x : ℝ) : ℂ) :=
  deriv_ofReal_bridge (differentiable_mathieuOdd c q) (Real.differentiable_mathieuOdd c q)
    (mathieuOdd_ofReal c q) x

end Complex

namespace Real

/-- Origin value $\mathcal{M}c(c, q, 0) = 1$ on `ℝ`. -/
@[simp, grind =] theorem mathieuEven_zero (c q : ℝ) : mathieuEven c q 0 = 1 := by
  rw [mathieuEven_def]; simp

/-- Origin derivative $\mathcal{M}c'(c, q, 0) = 0$ on `ℝ`. -/
@[simp, grind =] theorem deriv_mathieuEven_zero (c q : ℝ) : deriv (mathieuEven c q) 0 = 0 := by
  apply Complex.ofReal_injective
  rw [← Complex.deriv_mathieuEven_ofReal, Complex.ofReal_zero, Complex.deriv_mathieuEven_zero]

/-- Origin value $\mathcal{M}s(c, q, 0) = 0$ on `ℝ`. -/
@[simp, grind =] theorem mathieuOdd_zero (c q : ℝ) : mathieuOdd c q 0 = 0 := by
  rw [mathieuOdd_def]; simp

/-- Origin derivative $\mathcal{M}s'(c, q, 0) = 1$ on `ℝ`. -/
@[simp, grind =] theorem deriv_mathieuOdd_zero (c q : ℝ) : deriv (mathieuOdd c q) 0 = 1 := by
  apply Complex.ofReal_injective
  rw [← Complex.deriv_mathieuOdd_ofReal, Complex.ofReal_zero, Complex.deriv_mathieuOdd_zero,
    Complex.ofReal_one]

/-- Even parity $\mathcal{M}c(c, q, -x) = \mathcal{M}c(c, q, x)$ on `ℝ`. -/
@[simp, grind =] theorem mathieuEven_neg (c q x : ℝ) :
    mathieuEven c q (-x) = mathieuEven c q x := by
  rw [mathieuEven_def, mathieuEven_def, Complex.ofReal_neg, Complex.mathieuEven_neg]

/-- Odd parity $\mathcal{M}s(c, q, -x) = -\mathcal{M}s(c, q, x)$ on `ℝ`. -/
@[simp, grind =] theorem mathieuOdd_neg (c q x : ℝ) : mathieuOdd c q (-x) = -mathieuOdd c q x := by
  rw [mathieuOdd_def, mathieuOdd_def, Complex.ofReal_neg, Complex.mathieuOdd_neg, Complex.neg_re]

/-- Origin value of `Real.mathieuEvenModified`. -/
@[simp, grind =] theorem mathieuEvenModified_zero (c q : ℝ) : mathieuEvenModified c q 0 = 1 := by
  rw [mathieuEvenModified_def]; simp

/-- Origin derivative of `Real.mathieuEvenModified`. -/
@[simp, grind =] theorem deriv_mathieuEvenModified_zero (c q : ℝ) :
    deriv (mathieuEvenModified c q) 0 = 0 := by
  apply Complex.ofReal_injective
  rw [← deriv_I_mul_ofReal_bridge (Complex.differentiable_mathieuEven c q)
    (differentiable_mathieuEvenModified c q) (Complex.mathieuEven_I_mul_ofReal c q) 0]
  simp

/-- Origin value of `Real.mathieuOddModified`. -/
@[simp, grind =] theorem mathieuOddModified_zero (c q : ℝ) : mathieuOddModified c q 0 = 0 := by
  rw [mathieuOddModified_def]; simp

/-- Origin derivative of `Real.mathieuOddModified`. -/
@[simp, grind =] theorem deriv_mathieuOddModified_zero (c q : ℝ) :
    deriv (mathieuOddModified c q) 0 = 1 := by
  apply Complex.ofReal_injective
  have hb := deriv_I_mul_ofReal_bridge
    ((Complex.differentiable_mathieuOdd c q).const_mul (-Complex.I))
    (differentiable_mathieuOddModified c q) (Complex.neg_I_mul_mathieuOdd_I_mul_ofReal c q) 0
  have hd : deriv (fun z : ℂ ↦ -Complex.I * Complex.mathieuOdd c q z) 0 = -Complex.I := by
    simp
  rw [← hb, Complex.ofReal_zero, mul_zero, hd]; simp

/-- Even parity of `Real.mathieuEvenModified`. -/
@[simp, grind =] theorem mathieuEvenModified_neg (c q u : ℝ) :
    mathieuEvenModified c q (-u) = mathieuEvenModified c q u := by
  rw [mathieuEvenModified_def, mathieuEvenModified_def, Complex.ofReal_neg, mul_neg,
    Complex.mathieuEven_neg]

/-- Odd parity of `Real.mathieuOddModified`. -/
@[simp, grind =] theorem mathieuOddModified_neg (c q u : ℝ) :
    mathieuOddModified c q (-u) = -mathieuOddModified c q u := by
  rw [mathieuOddModified_def, mathieuOddModified_def, Complex.ofReal_neg, mul_neg,
    Complex.mathieuOdd_neg, mul_neg, Complex.neg_re]

/-- **Real Mathieu ODE for `Real.mathieuEven`**. -/
theorem deriv_deriv_mathieuEven (c q x : ℝ) :
    deriv (deriv (mathieuEven c q)) x + (c - 2 * q * cos (2 * x)) * mathieuEven c q x = 0 :=
  deriv_deriv_real_of_complex (Complex.differentiable_mathieuEven c q)
    (Complex.differentiable_deriv_mathieuEven c q) (differentiable_mathieuEven c q)
    (differentiable_deriv_mathieuEven c q) (Complex.mathieuEven_ofReal c q)
    (Complex.deriv_deriv_mathieuEven c q) x

/-- **Real Mathieu ODE for `Real.mathieuOdd`**. -/
theorem deriv_deriv_mathieuOdd (c q x : ℝ) :
    deriv (deriv (mathieuOdd c q)) x + (c - 2 * q * cos (2 * x)) * mathieuOdd c q x = 0 :=
  deriv_deriv_real_of_complex (Complex.differentiable_mathieuOdd c q)
    (Complex.differentiable_deriv_mathieuOdd c q) (differentiable_mathieuOdd c q)
    (differentiable_deriv_mathieuOdd c q) (Complex.mathieuOdd_ofReal c q)
    (Complex.deriv_deriv_mathieuOdd c q) x

/-- **Modified Mathieu ODE for `Real.mathieuEvenModified`**. -/
theorem deriv_deriv_mathieuEvenModified (c q u : ℝ) :
    deriv (deriv (mathieuEvenModified c q)) u +
      (-c + 2 * q + 4 * q * sinh u ^ 2) * mathieuEvenModified c q u = 0 :=
  deriv_deriv_real_of_complex_imag (Complex.differentiable_mathieuEven c q)
    (Complex.differentiable_deriv_mathieuEven c q) (differentiable_mathieuEvenModified c q)
    (differentiable_deriv_mathieuEvenModified c q) (Complex.mathieuEven_I_mul_ofReal c q)
    (Complex.deriv_deriv_mathieuEven c q) u

/-- **Modified Mathieu ODE for `Real.mathieuOddModified`**. -/
theorem deriv_deriv_mathieuOddModified (c q u : ℝ) :
    deriv (deriv (mathieuOddModified c q)) u +
      (-c + 2 * q + 4 * q * sinh u ^ 2) * mathieuOddModified c q u = 0 := by
  let y : ℂ → ℂ := fun z ↦ -Complex.I * Complex.mathieuOdd c q z
  have hd_y : deriv y = fun w ↦ -Complex.I * deriv (Complex.mathieuOdd c q) w := funext fun w ↦
    ((Complex.differentiable_mathieuOdd c q w).hasDerivAt.const_mul (-Complex.I)).deriv
  refine deriv_deriv_real_of_complex_imag
    ((Complex.differentiable_mathieuOdd c q).const_mul _)
    (by rw [hd_y]; exact (Complex.differentiable_deriv_mathieuOdd c q).const_mul _)
    (differentiable_mathieuOddModified c q) (differentiable_deriv_mathieuOddModified c q)
    (Complex.neg_I_mul_mathieuOdd_I_mul_ofReal c q) (fun z ↦ ?_) u
  have hd2 : deriv (deriv y) z = -Complex.I * deriv (deriv (Complex.mathieuOdd c q)) z := by
    rw [hd_y]
    exact ((Complex.differentiable_deriv_mathieuOdd c q z).hasDerivAt.const_mul (-Complex.I)).deriv
  rw [hd2]; linear_combination -Complex.I * Complex.deriv_deriv_mathieuOdd (c : ℂ) (q : ℂ) z

end Real

/-! ### Part 4: Wronskians, linear independence, and solution-space basis theorems -/

private lemma wronskian_eq_at_zero_of_ode {𝕜 : Type*} [RCLike 𝕜] {P u v : 𝕜 → 𝕜}
    (hu : Differentiable 𝕜 u) (hu' : Differentiable 𝕜 (deriv u))
    (hv : Differentiable 𝕜 v) (hv' : Differentiable 𝕜 (deriv v))
    (hode_u : ∀ z, deriv (deriv u) z + P z * u z = 0)
    (hode_v : ∀ z, deriv (deriv v) z + P z * v z = 0) (z : 𝕜) :
    u z * deriv v z - deriv u z * v z = u 0 * deriv v 0 - deriv u 0 * v 0 := by
  let W : 𝕜 → 𝕜 := fun w ↦ u w * deriv v w - deriv u w * v w
  have hW_deriv (w : 𝕜) : HasDerivAt W 0 w := by
    refine (((hu w).hasDerivAt.mul (hv' w).hasDerivAt).sub
      ((hu' w).hasDerivAt.mul (hv w).hasDerivAt)).congr_deriv ?_
    linear_combination u w * hode_v w - v w * hode_u w
  exact is_const_of_deriv_eq_zero (fun w ↦ (hW_deriv w).differentiableAt)
    (fun w ↦ (hW_deriv w).deriv) z 0

private lemma eq_zero_of_wronskian_eq_one {𝕜 : Type*} [RCLike 𝕜] {u v : 𝕜 → 𝕜}
    (hu : Differentiable 𝕜 u) (hv : Differentiable 𝕜 v)
    (hW : u 0 * deriv v 0 - deriv u 0 * v 0 = 1) {c₁ c₂ : 𝕜}
    (h : ∀ z : 𝕜, c₁ * u z + c₂ * v z = 0) : c₁ = 0 ∧ c₂ = 0 := by
  have hder : c₁ * deriv u 0 + c₂ * deriv v 0 = 0 := by
    have hd := (((hu 0).hasDerivAt.const_mul c₁).add ((hv 0).hasDerivAt.const_mul c₂)).deriv
    rw [Pi.add_def, funext h, deriv_const] at hd; exact hd.symm
  exact ⟨by linear_combination -c₁ * hW + deriv v 0 * h 0 - v 0 * hder,
    by linear_combination -c₂ * hW + u 0 * hder - deriv u 0 * h 0⟩

private lemma eq_mul_add_mul_of_ode {𝕜 : Type*} [RCLike 𝕜] {P u v y : 𝕜 → 𝕜}
    (hu : Differentiable 𝕜 u) (hu' : Differentiable 𝕜 (deriv u))
    (hv : Differentiable 𝕜 v) (hv' : Differentiable 𝕜 (deriv v))
    (hode_u : ∀ z, deriv (deriv u) z + P z * u z = 0)
    (hode_v : ∀ z, deriv (deriv v) z + P z * v z = 0)
    (hu0 : u 0 = 1) (hu'0 : deriv u 0 = 0) (hv0 : v 0 = 0) (hv'0 : deriv v 0 = 1)
    (hW : ∀ z, u z * deriv v z - deriv u z * v z = 1)
    (hy : Differentiable 𝕜 y) (hy' : Differentiable 𝕜 (deriv y))
    (hode_y : ∀ z, deriv (deriv y) z + P z * y z = 0) (z : 𝕜) :
    y z = y 0 * u z + deriv y 0 * v z := by
  have hWyv := wronskian_eq_at_zero_of_ode hy hy' hv hv' hode_y hode_v z
  have hWuy := wronskian_eq_at_zero_of_ode hu hu' hy hy' hode_u hode_y z
  rw [hv0, hv'0, mul_one, mul_zero, sub_zero] at hWyv
  rw [hu0, hu'0, one_mul, zero_mul, sub_zero] at hWuy
  linear_combination u z * hWyv + v z * hWuy - y z * hW z

private lemma existsUnique_of_ode {𝕜 : Type*} [RCLike 𝕜] {P u v y : 𝕜 → 𝕜}
    (hu : Differentiable 𝕜 u) (hu' : Differentiable 𝕜 (deriv u))
    (hv : Differentiable 𝕜 v) (hv' : Differentiable 𝕜 (deriv v))
    (hode_u : ∀ z, deriv (deriv u) z + P z * u z = 0)
    (hode_v : ∀ z, deriv (deriv v) z + P z * v z = 0)
    (hu0 : u 0 = 1) (hu'0 : deriv u 0 = 0) (hv0 : v 0 = 0) (hv'0 : deriv v 0 = 1)
    (hW : ∀ z, u z * deriv v z - deriv u z * v z = 1)
    (hy : Differentiable 𝕜 y) (hy' : Differentiable 𝕜 (deriv y))
    (hode_y : ∀ z, deriv (deriv y) z + P z * y z = 0) :
    ∃! p : 𝕜 × 𝕜, ∀ z : 𝕜, y z = p.1 * u z + p.2 * v z := by
  refine ⟨(y 0, deriv y 0), fun z ↦ eq_mul_add_mul_of_ode hu hu' hv hv' hode_u hode_v hu0 hu'0
    hv0 hv'0 hW hy hy' hode_y z, ?_⟩
  rintro ⟨c₁, c₂⟩ hc
  obtain ⟨h1, h2⟩ := eq_zero_of_wronskian_eq_one hu hv (hW 0)
    (c₁ := y 0 - c₁) (c₂ := deriv y 0 - c₂) fun z ↦ by
      have hz1 := eq_mul_add_mul_of_ode hu hu' hv hv' hode_u hode_v hu0 hu'0 hv0 hv'0 hW hy hy'
        hode_y z
      have hcz := hc z; dsimp only at hcz
      linear_combination hcz - hz1
  exact Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm

private lemma span_mem_of_ode {𝕜 : Type*} [RCLike 𝕜] {P u v : 𝕜 → 𝕜}
    (hu : Differentiable 𝕜 u) (hu' : Differentiable 𝕜 (deriv u))
    (hv : Differentiable 𝕜 v) (hv' : Differentiable 𝕜 (deriv v))
    (hode_u : ∀ z, deriv (deriv u) z + P z * u z = 0)
    (hode_v : ∀ z, deriv (deriv v) z + P z * v z = 0) (c₁ c₂ : 𝕜) :
    Differentiable 𝕜 (c₁ • u + c₂ • v) ∧ Differentiable 𝕜 (deriv (c₁ • u + c₂ • v)) ∧
      ∀ z : 𝕜, deriv (deriv (c₁ • u + c₂ • v)) z + P z * (c₁ • u + c₂ • v) z = 0 := by
  have hd : deriv (c₁ • u + c₂ • v) = c₁ • deriv u + c₂ • deriv v := funext fun z ↦
    (((hu z).hasDerivAt.const_smul c₁).add ((hv z).hasDerivAt.const_smul c₂)).deriv
  refine ⟨(hu.const_smul c₁).add (hv.const_smul c₂),
    (by rw [hd]; exact (hu'.const_smul c₁).add (hv'.const_smul c₂)), fun z ↦ ?_⟩
  have hadd : deriv (fun w ↦ c₁ * deriv u w + c₂ * deriv v w) z =
      c₁ * deriv (deriv u) z + c₂ * deriv (deriv v) z :=
    ((((hu' z).hasDerivAt.const_mul c₁).add
      ((hv' z).hasDerivAt.const_mul c₂)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp)).deriv
  rw [hd, show (c₁ • deriv u + c₂ • deriv v) = fun w ↦ c₁ * deriv u w + c₂ * deriv v w from
    funext fun w ↦ by simp [smul_eq_mul], hadd]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination c₁ * hode_u z + c₂ * hode_v z

private lemma mem_span_pair_iff_of_ode {𝕜 : Type*} [RCLike 𝕜] {P u v y : 𝕜 → 𝕜}
    (hu : Differentiable 𝕜 u) (hu' : Differentiable 𝕜 (deriv u))
    (hv : Differentiable 𝕜 v) (hv' : Differentiable 𝕜 (deriv v))
    (hode_u : ∀ z, deriv (deriv u) z + P z * u z = 0)
    (hode_v : ∀ z, deriv (deriv v) z + P z * v z = 0)
    (hu0 : u 0 = 1) (hu'0 : deriv u 0 = 0) (hv0 : v 0 = 0) (hv'0 : deriv v 0 = 1)
    (hW : ∀ z, u z * deriv v z - deriv u z * v z = 1) :
    y ∈ Submodule.span 𝕜 ({u, v} : Set (𝕜 → 𝕜)) ↔
      Differentiable 𝕜 y ∧ Differentiable 𝕜 (deriv y) ∧
        ∀ z : 𝕜, deriv (deriv y) z + P z * y z = 0 := by
  rw [Submodule.mem_span_pair]; constructor
  · rintro ⟨c₁, c₂, rfl⟩
    exact span_mem_of_ode hu hu' hv hv' hode_u hode_v c₁ c₂
  · rintro ⟨hy, hy', hode_y⟩; refine ⟨y 0, deriv y 0, ?_⟩; ext z
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (eq_mul_add_mul_of_ode hu hu' hv hv' hode_u
      hode_v hu0 hu'0 hv0 hv'0 hW hy hy' hode_y z).symm]

namespace Complex

/-- **Constant unit Wronskian on `ℂ`**. -/
theorem wronskian_mathieuEven_mathieuOdd (c q z : ℂ) :
    mathieuEven c q z * deriv (mathieuOdd c q) z -
      deriv (mathieuEven c q) z * mathieuOdd c q z = 1 := by
  rw [wronskian_eq_at_zero_of_ode (differentiable_mathieuEven c q)
    (differentiable_deriv_mathieuEven c q) (differentiable_mathieuOdd c q)
    (differentiable_deriv_mathieuOdd c q) (deriv_deriv_mathieuEven c q)
    (deriv_deriv_mathieuOdd c q) z]; simp

/-- `Complex.mathieuEven c q` and `Complex.mathieuOdd c q` have no common zero in `ℂ`. -/
theorem mathieuEven_ne_zero_or_mathieuOdd_ne_zero (c q z : ℂ) :
    mathieuEven c q z ≠ 0 ∨ mathieuOdd c q z ≠ 0 := by
  by_contra! h; have hW := wronskian_mathieuEven_mathieuOdd c q z
  rw [h.1, h.2, zero_mul, mul_zero, sub_self] at hW; exact zero_ne_one hW

/-- `Complex.mathieuEven c q` and `Complex.mathieuOdd c q` are `ℂ`-linearly independent. -/
theorem linearIndependent_mathieuEven_mathieuOdd (c q : ℂ) :
    LinearIndependent ℂ ![mathieuEven c q, mathieuOdd c q] := by
  rw [Fintype.linearIndependent_iff]; intro coef hc
  obtain ⟨hc0, hc1⟩ := eq_zero_of_wronskian_eq_one (differentiable_mathieuEven c q)
    (differentiable_mathieuOdd c q) (wronskian_mathieuEven_mathieuOdd c q 0) fun z ↦ by
      simpa [Fin.sum_univ_two] using congr_fun hc z
  intro i; fin_cases i <;> [exact hc0; exact hc1]

/-- **Complex Mathieu ODE solution representation**. -/
theorem eq_mul_mathieuEven_add_mul_mathieuOdd_of_deriv_deriv_eq {c q : ℂ} {y : ℂ → ℂ}
    (hy : Differentiable ℂ y) (hy' : Differentiable ℂ (deriv y))
    (hode : ∀ z : ℂ, deriv (deriv y) z + (c - 2 * q * cos (2 * z)) * y z = 0) (z : ℂ) :
    y z = y 0 * mathieuEven c q z + deriv y 0 * mathieuOdd c q z :=
  eq_mul_add_mul_of_ode (differentiable_mathieuEven c q) (differentiable_deriv_mathieuEven c q)
    (differentiable_mathieuOdd c q) (differentiable_deriv_mathieuOdd c q)
    (deriv_deriv_mathieuEven c q) (deriv_deriv_mathieuOdd c q) (mathieuEven_zero c q)
    (deriv_mathieuEven_zero c q) (mathieuOdd_zero c q) (deriv_mathieuOdd_zero c q)
    (wronskian_mathieuEven_mathieuOdd c q) hy hy' hode z

/-- **Unique complex Mathieu basis coordinates**. -/
theorem existsUnique_mathieuEven_mathieuOdd_of_deriv_deriv_eq {c q : ℂ} {y : ℂ → ℂ}
    (hy : Differentiable ℂ y) (hy' : Differentiable ℂ (deriv y))
    (hode : ∀ z : ℂ, deriv (deriv y) z + (c - 2 * q * cos (2 * z)) * y z = 0) :
    ∃! p : ℂ × ℂ, ∀ z : ℂ, y z = p.1 * mathieuEven c q z + p.2 * mathieuOdd c q z :=
  existsUnique_of_ode (differentiable_mathieuEven c q) (differentiable_deriv_mathieuEven c q)
    (differentiable_mathieuOdd c q) (differentiable_deriv_mathieuOdd c q)
    (deriv_deriv_mathieuEven c q) (deriv_deriv_mathieuOdd c q) (mathieuEven_zero c q)
    (deriv_mathieuEven_zero c q) (mathieuOdd_zero c q) (deriv_mathieuOdd_zero c q)
    (wronskian_mathieuEven_mathieuOdd c q) hy hy' hode

/-- **Complex Mathieu ODE solution-space span characterization**. -/
theorem mem_span_mathieuEven_mathieuOdd_iff (c q : ℂ) (y : ℂ → ℂ) :
    y ∈ Submodule.span ℂ ({mathieuEven c q, mathieuOdd c q} : Set (ℂ → ℂ)) ↔
      Differentiable ℂ y ∧ Differentiable ℂ (deriv y) ∧
        ∀ z : ℂ, deriv (deriv y) z + (c - 2 * q * cos (2 * z)) * y z = 0 :=
  mem_span_pair_iff_of_ode (differentiable_mathieuEven c q) (differentiable_deriv_mathieuEven c q)
    (differentiable_mathieuOdd c q) (differentiable_deriv_mathieuOdd c q)
    (deriv_deriv_mathieuEven c q) (deriv_deriv_mathieuOdd c q) (mathieuEven_zero c q)
    (deriv_mathieuEven_zero c q) (mathieuOdd_zero c q) (deriv_mathieuOdd_zero c q)
    (wronskian_mathieuEven_mathieuOdd c q)

end Complex

namespace Real

/-- **Constant unit Wronskian on `ℝ`**. -/
theorem wronskian_mathieuEven_mathieuOdd (c q x : ℝ) :
    mathieuEven c q x * deriv (mathieuOdd c q) x -
      deriv (mathieuEven c q) x * mathieuOdd c q x = 1 := by
  rw [wronskian_eq_at_zero_of_ode (differentiable_mathieuEven c q)
    (differentiable_deriv_mathieuEven c q) (differentiable_mathieuOdd c q)
    (differentiable_deriv_mathieuOdd c q) (deriv_deriv_mathieuEven c q)
    (deriv_deriv_mathieuOdd c q) x]; simp

/-- `Real.mathieuEven c q` and `Real.mathieuOdd c q` have no common zero on `ℝ`. -/
theorem mathieuEven_ne_zero_or_mathieuOdd_ne_zero (c q x : ℝ) :
    mathieuEven c q x ≠ 0 ∨ mathieuOdd c q x ≠ 0 := by
  by_contra! h; have hW := wronskian_mathieuEven_mathieuOdd c q x
  rw [h.1, h.2, zero_mul, mul_zero, sub_self] at hW; exact zero_ne_one hW

/-- `Real.mathieuEven c q` and `Real.mathieuOdd c q` are `ℝ`-linearly independent. -/
theorem linearIndependent_mathieuEven_mathieuOdd (c q : ℝ) :
    LinearIndependent ℝ ![mathieuEven c q, mathieuOdd c q] := by
  rw [Fintype.linearIndependent_iff]; intro coef hc
  obtain ⟨hc0, hc1⟩ := eq_zero_of_wronskian_eq_one (differentiable_mathieuEven c q)
    (differentiable_mathieuOdd c q) (wronskian_mathieuEven_mathieuOdd c q 0) fun x ↦ by
      simpa [Fin.sum_univ_two] using congr_fun hc x
  intro i; fin_cases i <;> [exact hc0; exact hc1]

/-- **Real Mathieu ODE solution representation**. -/
theorem eq_mul_mathieuEven_add_mul_mathieuOdd_of_deriv_deriv_eq {c q : ℝ} {y : ℝ → ℝ}
    (hy : Differentiable ℝ y) (hy' : Differentiable ℝ (deriv y))
    (hode : ∀ x : ℝ, deriv (deriv y) x + (c - 2 * q * cos (2 * x)) * y x = 0) (x : ℝ) :
    y x = y 0 * mathieuEven c q x + deriv y 0 * mathieuOdd c q x :=
  eq_mul_add_mul_of_ode (differentiable_mathieuEven c q) (differentiable_deriv_mathieuEven c q)
    (differentiable_mathieuOdd c q) (differentiable_deriv_mathieuOdd c q)
    (deriv_deriv_mathieuEven c q) (deriv_deriv_mathieuOdd c q) (mathieuEven_zero c q)
    (deriv_mathieuEven_zero c q) (mathieuOdd_zero c q) (deriv_mathieuOdd_zero c q)
    (wronskian_mathieuEven_mathieuOdd c q) hy hy' hode x

/-- **Unique real Mathieu basis coordinates**. -/
theorem existsUnique_mathieuEven_mathieuOdd_of_deriv_deriv_eq {c q : ℝ} {y : ℝ → ℝ}
    (hy : Differentiable ℝ y) (hy' : Differentiable ℝ (deriv y))
    (hode : ∀ x : ℝ, deriv (deriv y) x + (c - 2 * q * cos (2 * x)) * y x = 0) :
    ∃! p : ℝ × ℝ, ∀ x : ℝ, y x = p.1 * mathieuEven c q x + p.2 * mathieuOdd c q x :=
  existsUnique_of_ode (differentiable_mathieuEven c q) (differentiable_deriv_mathieuEven c q)
    (differentiable_mathieuOdd c q) (differentiable_deriv_mathieuOdd c q)
    (deriv_deriv_mathieuEven c q) (deriv_deriv_mathieuOdd c q) (mathieuEven_zero c q)
    (deriv_mathieuEven_zero c q) (mathieuOdd_zero c q) (deriv_mathieuOdd_zero c q)
    (wronskian_mathieuEven_mathieuOdd c q) hy hy' hode

/-- **Real Mathieu ODE solution-space span characterization**. -/
theorem mem_span_mathieuEven_mathieuOdd_iff (c q : ℝ) (y : ℝ → ℝ) :
    y ∈ Submodule.span ℝ ({mathieuEven c q, mathieuOdd c q} : Set (ℝ → ℝ)) ↔
      Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
        ∀ x : ℝ, deriv (deriv y) x + (c - 2 * q * cos (2 * x)) * y x = 0 :=
  mem_span_pair_iff_of_ode (differentiable_mathieuEven c q) (differentiable_deriv_mathieuEven c q)
    (differentiable_mathieuOdd c q) (differentiable_deriv_mathieuOdd c q)
    (deriv_deriv_mathieuEven c q) (deriv_deriv_mathieuOdd c q) (mathieuEven_zero c q)
    (deriv_mathieuEven_zero c q) (mathieuOdd_zero c q) (deriv_mathieuOdd_zero c q)
    (wronskian_mathieuEven_mathieuOdd c q)

/-- **Constant unit Wronskian for modified Mathieu functions on `ℝ`**. -/
theorem wronskian_mathieuEvenModified_mathieuOddModified (c q u : ℝ) :
    mathieuEvenModified c q u * deriv (mathieuOddModified c q) u -
      deriv (mathieuEvenModified c q) u * mathieuOddModified c q u = 1 := by
  rw [wronskian_eq_at_zero_of_ode (differentiable_mathieuEvenModified c q)
    (differentiable_deriv_mathieuEvenModified c q) (differentiable_mathieuOddModified c q)
    (differentiable_deriv_mathieuOddModified c q) (deriv_deriv_mathieuEvenModified c q)
    (deriv_deriv_mathieuOddModified c q) u]; simp

/-- `Real.mathieuEvenModified` and `Real.mathieuOddModified` have no common zero on `ℝ`. -/
theorem mathieuEvenModified_ne_zero_or_mathieuOddModified_ne_zero (c q u : ℝ) :
    mathieuEvenModified c q u ≠ 0 ∨ mathieuOddModified c q u ≠ 0 := by
  by_contra! h; have hW := wronskian_mathieuEvenModified_mathieuOddModified c q u
  rw [h.1, h.2, zero_mul, mul_zero, sub_self] at hW; exact zero_ne_one hW

/-- `Real.mathieuEvenModified` and `Real.mathieuOddModified` are `ℝ`-linearly independent. -/
theorem linearIndependent_mathieuEvenModified_mathieuOddModified (c q : ℝ) :
    LinearIndependent ℝ ![mathieuEvenModified c q, mathieuOddModified c q] := by
  rw [Fintype.linearIndependent_iff]; intro coef hc
  obtain ⟨hc0, hc1⟩ := eq_zero_of_wronskian_eq_one (differentiable_mathieuEvenModified c q)
    (differentiable_mathieuOddModified c q)
    (wronskian_mathieuEvenModified_mathieuOddModified c q 0) fun u ↦ by
      simpa [Fin.sum_univ_two] using congr_fun hc u
  intro i; fin_cases i <;> [exact hc0; exact hc1]

/-- **Modified Mathieu ODE solution representation on `ℝ`**. -/
theorem eq_mul_mathieuEvenModified_add_mul_mathieuOddModified_of_deriv_deriv_eq {c q : ℝ}
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hode : ∀ u : ℝ, deriv (deriv f) u + (-c + 2 * q + 4 * q * sinh u ^ 2) * f u = 0)
    (u : ℝ) :
    f u = f 0 * mathieuEvenModified c q u + deriv f 0 * mathieuOddModified c q u :=
  eq_mul_add_mul_of_ode (differentiable_mathieuEvenModified c q)
    (differentiable_deriv_mathieuEvenModified c q) (differentiable_mathieuOddModified c q)
    (differentiable_deriv_mathieuOddModified c q) (deriv_deriv_mathieuEvenModified c q)
    (deriv_deriv_mathieuOddModified c q) (mathieuEvenModified_zero c q)
    (deriv_mathieuEvenModified_zero c q) (mathieuOddModified_zero c q)
    (deriv_mathieuOddModified_zero c q) (wronskian_mathieuEvenModified_mathieuOddModified c q)
    hf hf' hode u

/-- **Unique modified Mathieu basis coordinates**. -/
theorem existsUnique_mathieuEvenModified_mathieuOddModified_of_deriv_deriv_eq {c q : ℝ}
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hode : ∀ u : ℝ, deriv (deriv f) u + (-c + 2 * q + 4 * q * sinh u ^ 2) * f u = 0) :
    ∃! p : ℝ × ℝ,
      ∀ u : ℝ, f u = p.1 * mathieuEvenModified c q u + p.2 * mathieuOddModified c q u := by
  refine ⟨(f 0, deriv f 0),
    eq_mul_mathieuEvenModified_add_mul_mathieuOddModified_of_deriv_deriv_eq hf hf' hode, ?_⟩
  rintro ⟨c₁, c₂⟩ hfp
  have hsub := eq_zero_of_wronskian_eq_one (differentiable_mathieuEvenModified c q)
    (differentiable_mathieuOddModified c q)
    (wronskian_mathieuEvenModified_mathieuOddModified c q 0)
    (c₁ := c₁ - f 0) (c₂ := c₂ - deriv f 0) fun u ↦ by
      have h1 :=
        eq_mul_mathieuEvenModified_add_mul_mathieuOddModified_of_deriv_deriv_eq hf hf' hode u
      have h2 := hfp u
      linear_combination h1 - h2
  exact Prod.ext (sub_eq_zero.mp hsub.1) (sub_eq_zero.mp hsub.2)

/-- **Modified Mathieu ODE solution-space span characterization**. -/
theorem mem_span_mathieuEvenModified_mathieuOddModified_iff (c q : ℝ) (f : ℝ → ℝ) :
    f ∈ Submodule.span ℝ ({mathieuEvenModified c q, mathieuOddModified c q} : Set (ℝ → ℝ)) ↔
      Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
        ∀ u : ℝ, deriv (deriv f) u + (-c + 2 * q + 4 * q * sinh u ^ 2) * f u = 0 := by
  rw [Submodule.mem_span_pair]; constructor
  · rintro ⟨c₁, c₂, rfl⟩
    exact span_mem_of_ode (differentiable_mathieuEvenModified c q)
      (differentiable_deriv_mathieuEvenModified c q) (differentiable_mathieuOddModified c q)
      (differentiable_deriv_mathieuOddModified c q) (deriv_deriv_mathieuEvenModified c q)
      (deriv_deriv_mathieuOddModified c q) c₁ c₂
  · rintro ⟨hf, hf', hode⟩; refine ⟨f 0, deriv f 0, ?_⟩; ext u
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      (eq_mul_mathieuEvenModified_add_mul_mathieuOddModified_of_deriv_deriv_eq hf hf' hode u).symm]

/-! ### Part 5: `q = 0` trigonometric, linear, and hyperbolic reductions -/

private lemma cos_scaled_deriv_deriv (κ : ℝ) :
    deriv (fun t : ℝ ↦ cos (κ * t)) = (fun t ↦ -(κ * sin (κ * t))) ∧
      ∀ t, deriv (deriv (fun s : ℝ ↦ cos (κ * s))) t + κ ^ 2 * cos (κ * t) = 0 := by
  have hd1 : deriv (fun t : ℝ ↦ cos (κ * t)) = fun t ↦ -(κ * sin (κ * t)) := funext fun t ↦ by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul κ).cos).deriv
  refine ⟨hd1, fun t ↦ ?_⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ κ * s) κ t := by
    simpa using (hasDerivAt_id t).const_mul κ
  have hd2 : HasDerivAt (fun s : ℝ ↦ -(κ * sin (κ * s))) (-(κ * (cos (κ * t) * κ))) t :=
    (hlin.sin.const_mul κ).neg
  rw [hd1, hd2.deriv]; ring

private lemma sin_div_scaled_deriv_deriv {κ : ℝ} (hκ : κ ≠ 0) :
    deriv (fun t : ℝ ↦ sin (κ * t) / κ) = (fun t ↦ cos (κ * t)) ∧
      ∀ t, deriv (deriv (fun s : ℝ ↦ sin (κ * s) / κ)) t + κ ^ 2 * (sin (κ * t) / κ) = 0 := by
  have hd1 : deriv (fun t : ℝ ↦ sin (κ * t) / κ) = fun t ↦ cos (κ * t) := by
    ext t; exact (show HasDerivAt (fun s ↦ sin (κ * s) / κ) (cos (κ * t)) t by
      simpa [hκ] using (((hasDerivAt_id t).const_mul κ).sin).div_const κ).deriv
  refine ⟨hd1, fun t ↦ ?_⟩
  rw [hd1, (show HasDerivAt (fun s ↦ cos (κ * s)) (-(κ * sin (κ * t))) t by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul κ).cos).deriv]
  field_simp [hκ]; ring

private lemma cosh_scaled_deriv_deriv (κ : ℝ) :
    deriv (fun t : ℝ ↦ cosh (κ * t)) = (fun t ↦ κ * sinh (κ * t)) ∧
      ∀ t, deriv (deriv (fun s : ℝ ↦ cosh (κ * s))) t - κ ^ 2 * cosh (κ * t) = 0 := by
  have hd1 : deriv (fun t : ℝ ↦ cosh (κ * t)) = fun t ↦ κ * sinh (κ * t) := funext fun t ↦ by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul κ).cosh).deriv
  refine ⟨hd1, fun t ↦ ?_⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ κ * s) κ t := by
    simpa using (hasDerivAt_id t).const_mul κ
  have hd2 : HasDerivAt (fun s : ℝ ↦ κ * sinh (κ * s)) (κ * (cosh (κ * t) * κ)) t :=
    hlin.sinh.const_mul κ
  rw [hd1, hd2.deriv]; ring

private lemma sinh_div_scaled_deriv_deriv {κ : ℝ} (hκ : κ ≠ 0) :
    deriv (fun t : ℝ ↦ sinh (κ * t) / κ) = (fun t ↦ cosh (κ * t)) ∧
      ∀ t, deriv (deriv (fun s : ℝ ↦ sinh (κ * s) / κ)) t - κ ^ 2 * (sinh (κ * t) / κ) = 0 := by
  have hd1 : deriv (fun t : ℝ ↦ sinh (κ * t) / κ) = fun t ↦ cosh (κ * t) := by
    ext t; exact (show HasDerivAt (fun s ↦ sinh (κ * s) / κ) (cosh (κ * t)) t by
      simpa [hκ] using (((hasDerivAt_id t).const_mul κ).sinh).div_const κ).deriv
  refine ⟨hd1, fun t ↦ ?_⟩
  rw [hd1, (show HasDerivAt (fun s ↦ cosh (κ * s)) (κ * sinh (κ * t)) t by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul κ).cosh).deriv]
  field_simp [hκ]; ring

/-- Closed form at $q = 0, c > 0$: $\mathcal{M}c(c, 0, x) = \cos(\sqrt{c}\, x)$. -/
theorem mathieuEven_zero_q {c : ℝ} (hc : 0 < c) (x : ℝ) : mathieuEven c 0 x = cos (√c * x) := by
  obtain ⟨hd1, hd2⟩ := cos_scaled_deriv_deriv √c
  have h := eq_mul_mathieuEven_add_mul_mathieuOdd_of_deriv_deriv_eq (c := c) (q := 0)
    (y := fun t ↦ cos (√c * t)) (by fun_prop) (by rw [hd1]; fun_prop)
    (fun t ↦ by have ht := hd2 t; rw [sq_sqrt hc.le] at ht; simpa using ht) x
  rw [hd1] at h; simpa using h.symm

/-- Closed form at $q = 0, c > 0$: $\mathcal{M}s(c, 0, x) = \sin(\sqrt{c}\, x) / \sqrt{c}$. -/
theorem mathieuOdd_zero_q {c : ℝ} (hc : 0 < c) (x : ℝ) :
    mathieuOdd c 0 x = sin (√c * x) / √c := by
  obtain ⟨hd1, hd2⟩ := sin_div_scaled_deriv_deriv (sqrt_pos.mpr hc).ne'
  have h := eq_mul_mathieuEven_add_mul_mathieuOdd_of_deriv_deriv_eq (c := c) (q := 0)
    (y := fun t ↦ sin (√c * t) / √c) (by fun_prop) (by rw [hd1]; fun_prop)
    (fun t ↦ by have ht := hd2 t; rw [sq_sqrt hc.le] at ht; simpa using ht) x
  rw [hd1] at h; simpa using h.symm

/-- Constant reduction at $(c, q) = (0, 0)$: $\mathcal{M}c(0, 0, x) = 1$. -/
@[simp, grind =] theorem mathieuEven_zero_zero (x : ℝ) : mathieuEven 0 0 x = 1 := by
  have h := eq_mul_mathieuEven_add_mul_mathieuOdd_of_deriv_deriv_eq (c := 0) (q := 0)
    (y := fun _ ↦ (1 : ℝ)) (differentiable_const 1) (by simp) (fun _ ↦ by simp) x
  simpa using h.symm

/-- Linear reduction at $(c, q) = (0, 0)$: $\mathcal{M}s(0, 0, x) = x$. -/
@[simp, grind =] theorem mathieuOdd_zero_zero (x : ℝ) : mathieuOdd 0 0 x = x := by
  have h := eq_mul_mathieuEven_add_mul_mathieuOdd_of_deriv_deriv_eq (c := 0) (q := 0)
    (y := id) differentiable_id (by simp) (fun _ ↦ by simp) x
  simpa using h.symm

/-- Modified closed form at $c = -\kappa^2, q = 0$: $\cos(\kappa u)$. -/
theorem mathieuEvenModified_zero_q_neg (κ u : ℝ) :
    mathieuEvenModified (-(κ ^ 2)) 0 u = cos (κ * u) := by
  obtain ⟨hd1, hd2⟩ := cos_scaled_deriv_deriv κ
  have h := eq_mul_mathieuEvenModified_add_mul_mathieuOddModified_of_deriv_deriv_eq
    (c := -(κ ^ 2)) (q := 0) (f := fun t ↦ cos (κ * t)) (by fun_prop) (by rw [hd1]; fun_prop)
    (fun t ↦ by simpa using hd2 t) u
  rw [hd1] at h; simpa using h.symm

/-- Modified closed form at $c = -\kappa^2, q = 0$ ($\kappa \ne 0$): $\sin(\kappa u) / \kappa$. -/
theorem mathieuOddModified_zero_q_neg {κ : ℝ} (hκ : κ ≠ 0) (u : ℝ) :
    mathieuOddModified (-(κ ^ 2)) 0 u = sin (κ * u) / κ := by
  obtain ⟨hd1, hd2⟩ := sin_div_scaled_deriv_deriv hκ
  have h := eq_mul_mathieuEvenModified_add_mul_mathieuOddModified_of_deriv_deriv_eq
    (c := -(κ ^ 2)) (q := 0) (f := fun t ↦ sin (κ * t) / κ) (by fun_prop)
    (by rw [hd1]; fun_prop) (fun t ↦ by simpa using hd2 t) u
  rw [hd1] at h; simpa using h.symm

/-- Modified closed form at $c = \kappa^2, q = 0$: $\cosh(\kappa u)$. -/
theorem mathieuEvenModified_zero_q_pos (κ u : ℝ) :
    mathieuEvenModified (κ ^ 2) 0 u = cosh (κ * u) := by
  obtain ⟨hd1, hd2⟩ := cosh_scaled_deriv_deriv κ
  have h := eq_mul_mathieuEvenModified_add_mul_mathieuOddModified_of_deriv_deriv_eq
    (c := κ ^ 2) (q := 0) (f := fun t ↦ cosh (κ * t)) (by fun_prop) (by rw [hd1]; fun_prop)
    (fun t ↦ by simpa [sub_eq_add_neg] using hd2 t) u
  rw [hd1] at h; simpa using h.symm

/-- Modified closed form at $c = \kappa^2, q = 0$ ($\kappa \ne 0$): $\sinh(\kappa u) / \kappa$. -/
theorem mathieuOddModified_zero_q_pos {κ : ℝ} (hκ : κ ≠ 0) (u : ℝ) :
    mathieuOddModified (κ ^ 2) 0 u = sinh (κ * u) / κ := by
  obtain ⟨hd1, hd2⟩ := sinh_div_scaled_deriv_deriv hκ
  have h := eq_mul_mathieuEvenModified_add_mul_mathieuOddModified_of_deriv_deriv_eq
    (c := κ ^ 2) (q := 0) (f := fun t ↦ sinh (κ * t) / κ) (by fun_prop)
    (by rw [hd1]; fun_prop) (fun t ↦ by simpa [sub_eq_add_neg] using hd2 t) u
  rw [hd1] at h; simpa using h.symm

end Real
