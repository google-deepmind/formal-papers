/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Divisors

/-!
# Divisor-Function Sums, Mean Values, and Functional-Equation Bounds

This module provides elementary divisor-sum bounds, Dirichlet-series mean-value estimates for
$\zeta(s)^2$, and functional-equation Stirling bounds in `namespace PaperLib.RiemannZeta` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Elementary divisor-sum inequalities**: `divCount` (linked to `Nat.ArithmeticFunction.sigma 0`
  via `divCount_eq_sigma_zero`), submultiplicativity `divCount_mul_le`, harmonic and reciprocal
  square-root bounds (`harmonic_sum_le`, `sum_inv_sqrt_le`), and moment upper bounds
  `sum_divCount_div_le`, `sum_divCount_le`, `sum_divCount_div_sqrt_le`,
  `sum_divCount_sq_mul_le`, `sum_divCount_sq_div_le`, `sum_divCount_sq_le`, and
  `sum_divCount_sq_div_sqrt_le`.
- **Dirichlet-series decomposition of $\zeta(s)^2$**: `headDiv` and `tailDiv`, entire
  holomorphy (`differentiable_headDiv`), half-plane bounds (`norm_headDiv_le_of_re_nonneg`,
  `norm_tailDiv_le`), and `riemannZeta_sq_eq_headDiv_add_tailDiv` for `1 < Re s`.
- **Vertical-segment $L^2$ mean-value bounds**: `integral_norm_headDiv_sq_le` and
  `integral_norm_headDiv_symm_sq_le` on arbitrary vertical segments `[a, b]` (including `0 ≤ T`),
  and `integral_norm_tailDiv_sq_le` and `integral_norm_tailDiv_symm_sq_le` with explicit
  $\sigma$-dependent constant for arbitrary `1 < σ`, `1 ≤ M`, and `a ≤ b`.
- **Functional-equation factor**: `chiFactor`, holomorphy on `Re z < 1`
  (`differentiableOn_chiFactor`), `riemannZeta_eq_chiFactor_mul`, and Stirling vertical-strip
  bounds (`exists_norm_chiFactor_le_on_strip`, `exists_norm_chiFactor_le`).
-/

public section

open Complex Real MeasureTheory Filter Topology Set

namespace PaperLib.RiemannZeta

/-! ### Section 1: Elementary divisor-sum bounds -/

/-- The divisor-counting function `d(n) = |{d : ℕ | d ∣ n}|`. -/
@[expose] def divCount (n : ℕ) : ℕ := (Nat.divisors n).card

/-- Definitional unfolding of `divCount`. -/
lemma divCount_def (n : ℕ) : divCount n = (Nat.divisors n).card := rfl

/-- `d(0) = 0`. -/
@[simp] lemma divCount_zero : divCount 0 = 0 := by simp [divCount]

/-- `d(1) = 1`. -/
@[simp] lemma divCount_one : divCount 1 = 1 := by simp [divCount]

/-- Compatibility with Mathlib's divisor-sum function `ArithmeticFunction.sigma 0`. -/
lemma divCount_eq_sigma_zero (n : ℕ) : divCount n = ArithmeticFunction.sigma 0 n := by
  rw [divCount, ArithmeticFunction.sigma_zero_apply]

/-- Submultiplicativity of the divisor count: `d(a * b) ≤ d(a) * d(b)`. -/
lemma divCount_mul_le (a b : ℕ) : divCount (a * b) ≤ divCount a * divCount b := by
  by_cases ha : a = 0
  · subst ha; simp [divCount]
  by_cases hb : b = 0
  · subst hb; simp [divCount]
  have hsub : Nat.divisors (a * b) ⊆
      (Nat.divisors a ×ˢ Nat.divisors b).image (fun p : ℕ × ℕ ↦ p.1 * p.2) := by
    intro d hd
    have hd_dvd : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    have hd_ne : d ≠ 0 := by
      intro h0; subst h0; exact (Nat.mem_divisors.mp hd).2 (zero_dvd_iff.mp hd_dvd)
    set g : ℕ := Nat.gcd d a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hd_ne)
    have hga : g ∣ a := Nat.gcd_dvd_right d a
    have hgd : g ∣ d := Nat.gcd_dvd_left d a
    have hdg_dvd : d / g ∣ b := by
      have hmul : d / g * g ∣ a / g * g * b := by
        rwa [Nat.div_mul_cancel hgd, Nat.div_mul_cancel hga]
      have h1 : d / g ∣ a / g * b := by
        rw [mul_comm (a / g) g, mul_assoc, mul_comm (d / g) g] at hmul
        exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul
      exact (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_left h1
    refine Finset.mem_image.mpr ⟨(g, d / g), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hga, ha⟩, Nat.mem_divisors.mpr ⟨hdg_dvd, hb⟩⟩, ?_⟩
    exact Nat.mul_div_cancel' hgd
  calc divCount (a * b)
      ≤ ((Nat.divisors a ×ˢ Nat.divisors b).image (fun p : ℕ × ℕ ↦ p.1 * p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Nat.divisors a ×ˢ Nat.divisors b).card := Finset.card_image_le
    _ = divCount a * divCount b := Finset.card_product _ _

/-- Harmonic partial-sum bound `∑_{1 ≤ n ≤ N} 1 / n ≤ 1 + log N`. -/
lemma harmonic_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
      have h1 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp [hk1_pos.ne']; ring
      linarith
    linarith

/-- Reciprocal square-root partial-sum bound `∑_{1 ≤ n ≤ N} 1 / √n ≤ 2 √N`. -/
lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt n ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt k) := by
      have hpos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hle : Real.sqrt k ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
      rw [div_le_iff₀ hpos]
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt k ^ 2 = 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
          Nat.cast_add, Nat.cast_one]; ring
      nlinarith [Real.sqrt_nonneg (k : ℝ)]
    linarith

private lemma sum_Icc_divisors_eq (N : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Nat.divisors n, g d (n / d) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), g a b := by
  rw [← Finset.sum_sigma (f := fun p : Σ _n : ℕ, ℕ ↦ g p.2 (p.1 / p.2)),
    ← Finset.sum_sigma (f := fun q : Σ _a : ℕ, ℕ ↦ g q.1 q.2)]
  refine Finset.sum_nbij' (fun p : Σ _n : ℕ, ℕ ↦ (⟨p.2, p.1 / p.2⟩ : Σ _a : ℕ, ℕ))
    (fun q : Σ _a : ℕ, ℕ ↦ (⟨q.1 * q.2, q.1⟩ : Σ _n : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    rcases Nat.mem_divisors.mp hd with ⟨hdn, _⟩
    have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hd_le : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hdn
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le.trans hnN⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_div_right hnN⟩⟩
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨ha, hb⟩
    rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbN⟩
    have hmul_pos : 1 ≤ q.1 * q.2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hmul_le : q.1 * q.2 ≤ N :=
      (Nat.mul_le_mul_left q.1 hbN).trans (Nat.mul_div_le N q.1)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, Nat.ne_of_gt hmul_pos⟩⟩
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hd⟩
    exact Sigma.ext (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1) (heq_of_eq rfl)
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨ha, _⟩
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 (Finset.mem_Icc.mp ha).1))
  · intro _ _; rfl

/-- Upper bound `∑_{1 ≤ n ≤ N} d(n) / n ≤ (1 + log N) ^ 2`. -/
lemma sum_divCount_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) / (n : ℝ) ≤ (1 + Real.log N) ^ 2 := by
  have heq : ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) / (n : ℝ) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)) := by
    rw [← sum_Icc_divisors_eq]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hterm : ∀ d ∈ Nat.divisors n,
        ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / ((n / d : ℕ) : ℝ)) =
          (1 : ℝ) / (n : ℝ) := fun d hd ↦ by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      rw [← mul_div_mul_comm, mul_one, ← Nat.cast_mul, hmul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, divCount, mul_one_div]
  rw [heq]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ))
      ≤ ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)) :=
        Finset.sum_le_sum fun a _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self N a))
            fun _ _ _ ↦ by positivity
    _ = (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ)) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    _ ≤ (1 + Real.log N) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (harmonic_sum_le N hN) 2

/-- Upper bound on the divisor summatory function `∑_{1 ≤ n ≤ N} d(n) ≤ N (1 + log N)`. -/
lemma sum_divCount_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ≤ (N : ℝ) * (1 + Real.log N) := by
  have heq : ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) =
      ∑ a ∈ Finset.Icc 1 N, ∑ _b ∈ Finset.Icc 1 (N / a), (1 : ℝ) := by
    rw [← sum_Icc_divisors_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [divCount]
  rw [heq]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ _b ∈ Finset.Icc 1 (N / a), (1 : ℝ)
      = ∑ a ∈ Finset.Icc 1 N, ((N / a : ℕ) : ℝ) := by simp
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (N : ℝ) * ((1 : ℝ) / (a : ℝ)) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
        rw [mul_one_div, le_div_iff₀ ha_pos]
        exact_mod_cast (Nat.div_mul_le_self N a)
    _ = (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le N hN) (Nat.cast_nonneg N)

/-- Upper bound `∑_{1 ≤ n ≤ N} d(n) / √n ≤ 2 √N (1 + log N)`. -/
lemma sum_divCount_div_sqrt_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) / Real.sqrt n ≤
      2 * Real.sqrt N * (1 + Real.log N) := by
  have heq : ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) / Real.sqrt n =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((1 : ℝ) / Real.sqrt a) * ((1 : ℝ) / Real.sqrt b) := by
    rw [← sum_Icc_divisors_eq]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hterm : ∀ d ∈ Nat.divisors n,
        ((1 : ℝ) / Real.sqrt d) * ((1 : ℝ) / Real.sqrt ((n / d : ℕ) : ℝ)) =
          (1 : ℝ) / Real.sqrt n := fun d hd ↦ by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      rw [← mul_div_mul_comm, mul_one, ← Real.sqrt_mul (Nat.cast_nonneg d), ← Nat.cast_mul, hmul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, divCount, mul_one_div]
  rw [heq]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((1 : ℝ) / Real.sqrt a) * ((1 : ℝ) / Real.sqrt b)
      = ∑ a ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt a) *
          ∑ b ∈ Finset.Icc 1 (N / a), (1 : ℝ) / Real.sqrt b :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt a) * (2 * Real.sqrt (N / a : ℕ)) :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le (N / a)) (by positivity)
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (2 * Real.sqrt N) * ((1 : ℝ) / (a : ℝ)) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
        have hdiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ ha_pos]; exact_mod_cast (Nat.div_mul_le_self N a)
        have hsq : Real.sqrt (N / a : ℕ) ≤ Real.sqrt N / Real.sqrt a := by
          rw [← Real.sqrt_div (Nat.cast_nonneg N)]; exact Real.sqrt_le_sqrt hdiv
        calc ((1 : ℝ) / Real.sqrt a) * (2 * Real.sqrt (N / a : ℕ))
            ≤ ((1 : ℝ) / Real.sqrt a) * (2 * (Real.sqrt N / Real.sqrt a)) := by gcongr
          _ = (2 * Real.sqrt N) * ((1 : ℝ) / (Real.sqrt a * Real.sqrt a)) := by ring
          _ = (2 * Real.sqrt N) * ((1 : ℝ) / (a : ℝ)) := by rw [Real.mul_self_sqrt ha_pos.le]
    _ = 2 * Real.sqrt N * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * Real.sqrt N * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le N hN) (by positivity)

/-- Hyperbola factorization inequality for `∑ d(n)^2 f(n)` when `f` is nonnegative and
multiplicative on positive integers. -/
lemma sum_divCount_sq_mul_le (N : ℕ) {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf_mul : ∀ a b, 1 ≤ a → 1 ≤ b → f (a * b) = f a * f b) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 * f n ≤
      ∑ a ∈ Finset.Icc 1 N, ((divCount a : ℝ) * f a) *
        ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ) * f b := by
  have hstep1 : ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 * f n ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Nat.divisors n,
        ((divCount d : ℝ) * f d) * ((divCount (n / d) : ℝ) * f (n / d)) := by
    calc ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 * f n
        = ∑ n ∈ Finset.Icc 1 N, ∑ _d ∈ Nat.divisors n, (divCount n : ℝ) * f n :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [Finset.sum_const, nsmul_eq_mul, divCount, sq, mul_assoc]
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Nat.divisors n,
            ((divCount d : ℝ) * f d) * ((divCount (n / d) : ℝ) * f (n / d)) := by
          refine Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun d hd ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd1
          have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
          have hfn : f n = f d * f (n / d) := by
            rw [← hf_mul d (n / d) hd1 hq1, hmul]
          have hdc : (divCount n : ℝ) ≤ (divCount d : ℝ) * (divCount (n / d) : ℝ) := by
            have h := divCount_mul_le d (n / d)
            rw [hmul] at h; exact_mod_cast h
          rw [hfn]
          calc (divCount n : ℝ) * (f d * f (n / d))
              ≤ ((divCount d : ℝ) * (divCount (n / d) : ℝ)) * (f d * f (n / d)) :=
                mul_le_mul_of_nonneg_right hdc (mul_nonneg (hf_nn d) (hf_nn (n / d)))
            _ = ((divCount d : ℝ) * f d) * ((divCount (n / d) : ℝ) * f (n / d)) := by ring
  refine hstep1.trans_eq ?_
  rw [sum_Icc_divisors_eq N (fun a b ↦ ((divCount a : ℝ) * f a) * ((divCount b : ℝ) * f b))]
  exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm

/-- Upper bound `∑_{1 ≤ n ≤ N} d(n) ^ 2 / n ≤ (1 + log N) ^ 4`. -/
lemma sum_divCount_sq_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 / (n : ℝ) ≤ (1 + Real.log N) ^ 4 := by
  have h1 := sum_divCount_sq_mul_le N (f := fun n ↦ (1 : ℝ) / (n : ℝ)) (fun _ ↦ by positivity)
    fun a b _ _ ↦ by rw [Nat.cast_mul]; field_simp
  simp_rw [mul_one_div] at h1
  refine h1.trans ?_
  calc ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ) *
        ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ) / (b : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ) *
          ∑ b ∈ Finset.Icc 1 N, (divCount b : ℝ) / (b : ℝ) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.div_le_self N a)) fun _ _ _ ↦ by positivity)
          (by positivity)
    _ = (∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
    _ ≤ ((1 + Real.log N) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (sum_divCount_div_le N hN) 2
    _ = (1 + Real.log N) ^ 4 := by ring

/-- Upper bound `∑_{1 ≤ n ≤ N} d(n) ^ 2 ≤ N (1 + log N) ^ 3`. -/
lemma sum_divCount_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 ≤ (N : ℝ) * (1 + Real.log N) ^ 3 := by
  have h1 := sum_divCount_sq_mul_le N (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    fun _ _ _ _ ↦ (mul_one 1).symm
  simp_rw [mul_one] at h1
  refine h1.trans ?_
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  calc ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) * ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) * ((N : ℝ) / (a : ℝ) * (1 + Real.log N)) := by
        refine Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hq1 : 1 ≤ N / a := Nat.div_pos (Finset.mem_Icc.mp ha).2 ha1
        have hdiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr ha1)]; exact_mod_cast (Nat.div_mul_le_self N a)
        have hlg : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log N :=
          Real.log_le_log (Nat.cast_pos.mpr hq1) (Nat.cast_le.mpr (Nat.div_le_self N a))
        calc ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ)
            ≤ ((N / a : ℕ) : ℝ) * (1 + Real.log (N / a : ℕ)) := sum_divCount_le (N / a) hq1
          _ ≤ ((N : ℝ) / (a : ℝ)) * (1 + Real.log N) :=
              mul_le_mul hdiv (by linarith) (by positivity) (by positivity)
    _ = (N : ℝ) * (1 + Real.log N) * ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ ≤ (N : ℝ) * (1 + Real.log N) * (1 + Real.log N) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divCount_div_le N hN) (by positivity)
    _ = (N : ℝ) * (1 + Real.log N) ^ 3 := by ring

/-- Upper bound `∑_{1 ≤ n ≤ N} d(n) ^ 2 / √n ≤ 2 √N (1 + log N) ^ 3`. -/
lemma sum_divCount_sq_div_sqrt_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 / Real.sqrt n ≤
      2 * Real.sqrt N * (1 + Real.log N) ^ 3 := by
  have h1 := sum_divCount_sq_mul_le N (f := fun n ↦ (1 : ℝ) / Real.sqrt n)
    (fun _ ↦ by positivity) fun a b _ _ ↦ by
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), div_mul_div_comm, one_mul]
  simp_rw [mul_one_div] at h1
  refine h1.trans ?_
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  calc ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / Real.sqrt a *
        ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ) / Real.sqrt b
      ≤ ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / Real.sqrt a *
          (2 * (Real.sqrt N / Real.sqrt a) * (1 + Real.log N)) := by
        refine Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hq1 : 1 ≤ N / a := Nat.div_pos (Finset.mem_Icc.mp ha).2 ha1
        have hdiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr ha1)]; exact_mod_cast (Nat.div_mul_le_self N a)
        have hsq : Real.sqrt (N / a : ℕ) ≤ Real.sqrt N / Real.sqrt a := by
          rw [← Real.sqrt_div (Nat.cast_nonneg N)]; exact Real.sqrt_le_sqrt hdiv
        have hlg : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log N :=
          Real.log_le_log (Nat.cast_pos.mpr hq1) (Nat.cast_le.mpr (Nat.div_le_self N a))
        calc ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ) / Real.sqrt b
            ≤ 2 * Real.sqrt (N / a : ℕ) * (1 + Real.log (N / a : ℕ)) :=
              sum_divCount_div_sqrt_le (N / a) hq1
          _ ≤ 2 * (Real.sqrt N / Real.sqrt a) * (1 + Real.log N) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq zero_le_two) (by linarith)
                (by positivity) (by positivity)
    _ = 2 * Real.sqrt N * (1 + Real.log N) *
          ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        calc (divCount a : ℝ) / Real.sqrt a *
              (2 * (Real.sqrt N / Real.sqrt a) * (1 + Real.log N))
            = 2 * Real.sqrt N * (1 + Real.log N) *
                ((divCount a : ℝ) / (Real.sqrt a * Real.sqrt a)) := by ring
          _ = 2 * Real.sqrt N * (1 + Real.log N) * ((divCount a : ℝ) / (a : ℝ)) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg a)]
    _ ≤ 2 * Real.sqrt N * (1 + Real.log N) * (1 + Real.log N) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divCount_div_le N hN) (by positivity)
    _ = 2 * Real.sqrt N * (1 + Real.log N) ^ 3 := by ring

/-! ### Section 2: Dirichlet series of `ζ(s) ^ 2` and `L²` mean-value bounds -/

/-- The truncated Dirichlet polynomial `∑_{1 ≤ n ≤ M} d(n) n ^ (-z)`. -/
@[expose] noncomputable def headDiv (M : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, (divCount n : ℂ) * (n : ℂ) ^ (-z)

/-- Definitional unfolding of `headDiv`. -/
lemma headDiv_def (M : ℕ) (z : ℂ) :
    headDiv M z = ∑ n ∈ Finset.Icc 1 M, (divCount n : ℂ) * (n : ℂ) ^ (-z) := rfl

/-- `headDiv 0 z = 0`. -/
@[simp] lemma headDiv_zero (z : ℂ) : headDiv 0 z = 0 := by simp [headDiv]

/-- The tail Dirichlet series `∑_{n > M} d(n) n ^ (-z)`. -/
@[expose] noncomputable def tailDiv (M : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, if M < n then (divCount n : ℂ) * (n : ℂ) ^ (-z) else 0

/-- Definitional unfolding of `tailDiv`. -/
lemma tailDiv_def (M : ℕ) (z : ℂ) :
    tailDiv M z = ∑' n : ℕ, if M < n then (divCount n : ℂ) * (n : ℂ) ^ (-z) else 0 := rfl

private lemma norm_nat_cpow_eq {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]

/-- `headDiv M` is an entire function. -/
lemma differentiable_headDiv (M : ℕ) : Differentiable ℂ (headDiv M) := fun z ↦ by
  change DifferentiableAt ℂ (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 M, (divCount n : ℂ) * (n : ℂ) ^ (-w)) z
  refine DifferentiableAt.fun_sum fun n hn ↦ (differentiableAt_const _).mul ?_
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  exact differentiableAt_id.neg.const_cpow (Or.inl hn_ne)

/-- Pointwise bound on `headDiv M z` whenever `0 ≤ z.re`. -/
lemma norm_headDiv_le_of_re_nonneg {M : ℕ} (hM : 1 ≤ M) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖headDiv M z‖ ≤ (M : ℝ) * (1 + Real.log M) := by
  dsimp only [headDiv]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc 1 M, ‖(divCount n : ℂ) * (n : ℂ) ^ (-z)‖
      ≤ ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) := Finset.sum_le_sum fun n hn ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1, Complex.neg_re]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn1) (by linarith))
    _ ≤ (M : ℝ) * (1 + Real.log M) := sum_divCount_le M hM

private lemma summable_divCount_mul_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖(divCount n : ℂ) * (n : ℂ) ^ (-s)‖) ∧
      (riemannZeta s) ^ 2 = ∑' n : ℕ, (divCount n : ℂ) * (n : ℂ) ^ (-s) := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; linarith
  have h1s : Summable (fun n : ℕ ↦ ‖(n : ℂ) ^ (-s)‖) := by
    refine (Real.summable_nat_rpow_inv.mpr hs).congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      simp [Complex.zero_cpow (neg_ne_zero.mpr hs0), Real.zero_rpow (by linarith : s.re ≠ 0)]
    · rw [norm_nat_cpow_eq (Nat.pos_of_ne_zero hn), Complex.neg_re,
        Real.rpow_neg (Nat.cast_nonneg n)]
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖(p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s)‖) := by
    simp_rw [norm_mul]
    exact h1s.mul_of_nonneg h1s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hprod : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s)) :=
    hprod_norm.of_norm
  have hfiber_zero : ∀ p : {p : ℕ × ℕ // p.1 * p.2 = 0},
      (p.val.1 : ℂ) ^ (-s) * (p.val.2 : ℂ) ^ (-s) = 0 := fun p ↦ by
    rcases mul_eq_zero.mp p.property with h1 | h2
    · rw [h1, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0), zero_mul]
    · rw [h2, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0), mul_zero]
  have hfiber : ∀ n : ℕ, ∑' p : {p : ℕ × ℕ // p.1 * p.2 = n},
      (p.val.1 : ℂ) ^ (-s) * (p.val.2 : ℂ) ^ (-s) = (divCount n : ℂ) * (n : ℂ) ^ (-s) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; rw [divCount_zero, Nat.cast_zero, zero_mul]
      rw [tsum_congr hfiber_zero, tsum_zero]
    · set e : (Nat.divisors n) ≃ {p : ℕ × ℕ // p.1 * p.2 = n} :=
        { toFun := fun d ↦ ⟨(d.val, n / d.val), Nat.mul_div_cancel'
            (Nat.mem_divisors.mp d.property).1⟩
          invFun := fun p ↦ ⟨p.val.1, Nat.mem_divisors.mpr ⟨⟨p.val.2, p.property.symm⟩, hn⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun p ↦ Subtype.ext <| Prod.ext rfl <| by
            dsimp only
            have hp1 : 0 < p.val.1 :=
                Nat.pos_of_ne_zero fun h0 ↦ hn (by rw [← p.property, h0, zero_mul])
            exact Nat.div_eq_of_eq_mul_right hp1 p.property.symm }
      rw [← Equiv.tsum_eq e, tsum_fintype]
      have hterm : ∀ d : Nat.divisors n,
          ((e d).val.1 : ℂ) ^ (-s) * ((e d).val.2 : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := fun d ↦ by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_mul_cpow (Nat.cast_nonneg _),
          ← Complex.ofReal_mul, ← Nat.cast_mul, show (e d).val.1 * (e d).val.2 =
              n from (e d).property,
          Complex.ofReal_natCast]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, divCount]
  have hfiber_norm : ∀ n : ℕ, ∑' p : {p : ℕ × ℕ // p.1 * p.2 = n},
      ‖(p.val.1 : ℂ) ^ (-s) * (p.val.2 : ℂ) ^ (-s)‖ = ‖(divCount n : ℂ) * (n : ℂ) ^ (-s)‖ :=
          fun n ↦ by
    by_cases hn : n = 0
    · subst hn; rw [divCount_zero, Nat.cast_zero, zero_mul, norm_zero]
      rw [tsum_congr fun p ↦ by rw [hfiber_zero p, norm_zero], tsum_zero]
    · set e : (Nat.divisors n) ≃ {p : ℕ × ℕ // p.1 * p.2 = n} :=
        { toFun := fun d ↦ ⟨(d.val, n / d.val), Nat.mul_div_cancel'
            (Nat.mem_divisors.mp d.property).1⟩
          invFun := fun p ↦ ⟨p.val.1, Nat.mem_divisors.mpr ⟨⟨p.val.2, p.property.symm⟩, hn⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun p ↦ Subtype.ext <| Prod.ext rfl <| by
            dsimp only
            have hp1 : 0 < p.val.1 :=
                Nat.pos_of_ne_zero fun h0 ↦ hn (by rw [← p.property, h0, zero_mul])
            exact Nat.div_eq_of_eq_mul_right hp1 p.property.symm }
      rw [← Equiv.tsum_eq e, tsum_fintype]
      have hterm : ∀ d : Nat.divisors n,
          ‖((e d).val.1 : ℂ) ^ (-s) * ((e d).val.2 : ℂ) ^ (-s)‖ = ‖(n : ℂ) ^ (-s)‖ := fun d ↦ by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_mul_cpow (Nat.cast_nonneg _),
          ← Complex.ofReal_mul, ← Nat.cast_mul, show (e d).val.1 * (e d).val.2 =
              n from (e d).property,
          Complex.ofReal_natCast]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        norm_mul, Complex.norm_natCast, divCount]
  set eF := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 * p.2)
  refine ⟨?_, ?_⟩
  · have hsig_norm := (eF.hasSum_iff.mpr hprod_norm.hasSum).sigma fun n ↦
      (hprod_norm.comp_injective Subtype.val_injective).hasSum
    exact hsig_norm.summable.congr hfiber_norm
  · rw [sq, zeta_eq_tsum_one_div_nat_cpow hs]
    have hrew : (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ s) = fun n : ℕ ↦ (n : ℂ) ^ (-s) :=
      funext fun n ↦ by rw [one_div, Complex.cpow_neg]
    have hsig := (eF.hasSum_iff.mpr hprod.hasSum).sigma fun n ↦
      (hprod.comp_injective Subtype.val_injective).hasSum
    rw [hrew, Summable.tsum_mul_tsum h1s.of_norm h1s.of_norm hprod, ← hsig.tsum_eq]
    exact tsum_congr hfiber

/-- Summability of `∑ d(n) / n ^ σ` for `1 < σ`. -/
lemma summable_divCount_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ (divCount n : ℝ) / (n : ℝ) ^ σ) := by
  have hsn : Summable (fun n : ℕ ↦ ‖(divCount n : ℂ) * (n : ℂ) ^ (-(σ : ℂ))‖) :=
    (summable_divCount_mul_cpow (s := (σ : ℂ)) (by simpa using hσ)).1
  refine hsn.congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [divCount_zero]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1, Complex.neg_re,
      Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

/-- For `Re s > 1`, `ζ(s) ^ 2` splits into `headDiv M s + tailDiv M s`. -/
lemma riemannZeta_sq_eq_headDiv_add_tailDiv (M : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s) ^ 2 = headDiv M s + tailDiv M s := by
  obtain ⟨hsn, hsq⟩ := summable_divCount_mul_cpow hs
  rw [hsq]
  have hsum : Summable (fun n : ℕ ↦ (divCount n : ℂ) * (n : ℂ) ^ (-s)) := hsn.of_norm
  rw [← hsum.sum_add_tsum_compl (s := Finset.Icc 1 M)]
  congr 1
  dsimp only [tailDiv]
  rw [tsum_subtype (Finset.Icc 1 M : Set ℕ)ᶜ (fun n : ℕ ↦ (divCount n : ℂ) * (n : ℂ) ^ (-s))]
  refine tsum_congr fun n ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; simp [divCount_zero]
  · have hiff : (n ∈ ((Finset.Icc 1 M : Set ℕ)ᶜ)) ↔ M < n := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]; omega
    simp only [Set.indicator, hiff]

/-- Uniform bound on `‖tailDiv M z‖` on the closed half-plane `σ ≤ Re z` for any `1 < σ`. -/
lemma norm_tailDiv_le (M : ℕ) {σ : ℝ} (hσ : 1 < σ) {z : ℂ} (hz : σ ≤ z.re) :
    ‖tailDiv M z‖ ≤ ∑' n : ℕ, (divCount n : ℝ) / (n : ℝ) ^ σ := by
  have hsn : Summable (fun n : ℕ ↦ (divCount n : ℝ) / (n : ℝ) ^ σ) :=
    summable_divCount_div_rpow hσ
  have hdom : ∀ n : ℕ,
      ‖if M < n then (divCount n : ℂ) * (n : ℂ) ^ (-z) else 0‖ ≤
        (divCount n : ℝ) / (n : ℝ) ^ σ := fun n ↦ by
    split_ifs with hMn
    · have hn1 : 1 ≤ n := by omega
      rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1, Complex.neg_re,
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith))
        (Nat.cast_nonneg _)
    · rw [norm_zero]; positivity
  have hsum_t : Summable (fun n : ℕ ↦
      ‖if M < n then (divCount n : ℂ) * (n : ℂ) ^ (-z) else 0‖) :=
    hsn.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  exact (norm_tsum_le_tsum_norm hsum_t).trans (hsum_t.tsum_le_tsum hdom hsn)

private lemma integral_norm_dirichletSum_sq_le_of_nonneg (N : ℕ) (a : ℕ → ℂ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  by_cases hT1 : 1 ≤ T
  · exact _root_.RiemannZeta.integral_norm_dirichletSum_sq_le N a hT1
  have hT_lt : T < 1 := lt_of_not_ge hT1
  set S : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)
  have hpt : ∀ t : ℝ, ‖S t‖ ^ 2 ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := fun t ↦ by
    have hnorm : ‖S t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n hn ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have h1 : ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
          rw [norm_nat_cpow_eq hn1]
          simp [Real.rpow_zero]
        rw [norm_mul, h1, mul_one]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N) (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖a n‖)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hcs
    rw [show N + 1 - 1 = N by omega] at hcs
    exact hsq.trans hcs
  have hS_cont : Continuous S := continuous_finsetSum _ fun n hn ↦ by
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    exact continuous_const.mul ((Continuous.const_cpow (by fun_prop) (Or.inl hn_ne)))
  have hInt : IntervalIntegrable (fun t : ℝ ↦ ‖S t‖ ^ 2) volume (-T) T :=
    ((hS_cont.norm.pow 2).intervalIntegrable (-T) T)
  have hconst := intervalIntegral.integral_mono_on (by linarith) hInt
    (intervalIntegrable_const (μ := volume) (a := -T) (b := T)
      (c := (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2))
    fun t _ ↦ hpt t
  rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
  refine hconst.trans ?_
  have hcoef : (T - -T) * (N : ℝ) ≤ 10 * (T + (N : ℝ)) := by
    have h1 : T - -T = 2 * T := by ring
    rw [h1]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc (T - -T) * ((N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
      = ((T - -T) * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    _ ≤ 10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef hsum_nn

/-- Mean-square bound for `headDiv M` along an arbitrary vertical segment `σ + it`
(`a ≤ t ≤ b`). -/
lemma integral_norm_headDiv_sq_le (M : ℕ) (σ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖headDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      10 * ((b - a) / 2 + (M : ℝ)) *
        ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * σ) := by
  set v : ℝ := (a + b) / 2
  set T : ℝ := (b - a) / 2
  have hT : 0 ≤ T := by dsimp only [T]; linarith
  have ha_eq : a - v = -T := by dsimp only [v, T]; ring
  have hb_eq : b - v = T := by dsimp only [v, T]; ring
  have hshift :
      ∫ t in a..b, ‖headDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 =
        ∫ u in (-T)..T, ‖headDiv M ((σ : ℂ) + ((u + v : ℝ) : ℂ) * I)‖ ^ 2 := by
    have h := intervalIntegral.integral_comp_add_right
      (f := fun t : ℝ ↦ ‖headDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) v (a := -T) (b := T)
    simpa [T, v, show -T + v = a by dsimp only [T, v]; ring,
      show T + v = b by dsimp only [T, v]; ring] using h.symm
  rw [hshift]
  set c : ℕ → ℂ := fun n ↦ (divCount n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I))
  have hpoint : ∀ u : ℝ, ‖headDiv M ((σ : ℂ) + ((u + v : ℝ) : ℂ) * I)‖ ^ 2 =
      ‖∑ n ∈ Finset.Icc 1 M, c n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 := fun u ↦ by
    congr 2; dsimp only [headDiv]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    dsimp only [c]; rw [mul_assoc, ← Complex.cpow_add _ _ hn_ne]; congr 2; push_cast; ring
  simp_rw [hpoint]
  refine (integral_norm_dirichletSum_sq_le_of_nonneg M c hT).trans_eq ?_
  congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  dsimp only [c]
  rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1,
    show (-((σ : ℂ) + (v : ℂ) * I)).re = -σ by simp, mul_pow,
    ← Real.rpow_natCast ((n : ℝ) ^ (-σ)), ← Real.rpow_mul hn_pos.le,
    show -σ * (2 : ℕ) = -(2 * σ) by push_cast; ring, Real.rpow_neg hn_pos.le, div_eq_mul_inv]

/-- Symmetric vertical-segment mean-square bound for `headDiv M` on `[-T, T]` for `0 ≤ T`. -/
lemma integral_norm_headDiv_symm_sq_le (M : ℕ) (σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (-T)..T, ‖headDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      10 * (T + (M : ℝ)) *
        ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * σ) := by
  have h := integral_norm_headDiv_sq_le M σ (a := -T) (b := T) (by linarith)
  simpa only [show (T - -T) / 2 = T by ring] using h

private lemma six_mul_antidiag_succ_sum (k : ℕ) :
    6 * ∑ i ∈ Finset.range (k + 1), (i + 1) * (k + 1 - i) = (k + 1) * (k + 2) * (k + 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show k + 1 + 1 - (k + 1) = 1 by omega, mul_one]
    have hsplit : ∑ i ∈ Finset.range (k + 1), (i + 1) * (k + 1 + 1 - i) =
        ∑ i ∈ Finset.range (k + 1), ((i + 1) * (k + 1 - i) + (i + 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show k + 1 + 1 - i = (k + 1 - i) + 1 by omega, mul_add, mul_one]
    have htri : 2 * ∑ i ∈ Finset.range (k + 1), (i + 1) = (k + 1) * (k + 2) := by
      clear ih hsplit
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, mul_add, ihm]
        ring
    rw [hsplit, Finset.sum_add_distrib]
    linarith

private lemma tsum_cube_mul_geometric_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 3) * θ ^ k) ∧
      ∑' k : ℕ, ((k + 1 : ℝ) ^ 3) * θ ^ k ≤ 6 / (1 - θ) ^ 4 := by
  have h0 : Summable (fun k : ℕ ↦ θ ^ k) := summable_geometric_of_lt_one hθ0 hθ1
  have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 1) * θ ^ k) := by
    refine summable_pow_mul_geometric_of_norm_lt_one 1 ?_
    rwa [Real.norm_of_nonneg hθ0]
  have h2 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2) * θ ^ k) := by
    refine summable_pow_mul_geometric_of_norm_lt_one 2 ?_
    rwa [Real.norm_of_nonneg hθ0]
  have h3 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 3) * θ ^ k) := by
    refine summable_pow_mul_geometric_of_norm_lt_one 3 ?_
    rwa [Real.norm_of_nonneg hθ0]
  have hsum_k3 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 3) * θ ^ k) :=
    (((h3.add (h2.mul_left 3)).add (h1.mul_left 3)).add h0).congr fun k ↦ by ring
  refine ⟨hsum_k3, ?_⟩
  have hsum_lin : Summable (fun n : ℕ ↦ (n + 1 : ℝ) * θ ^ n) :=
    (h1.add h0).congr fun n ↦ by ring
  have hlin_val : ∑' n : ℕ, (n + 1 : ℝ) * θ ^ n = 1 / (1 - θ) ^ 2 := by
    have hmul := Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal h0 h0
      (h0.mul_of_nonneg h0 (fun _ ↦ by positivity) (fun _ ↦ by positivity))
    rw [tsum_geometric_of_lt_one hθ0 hθ1] at hmul
    have hdiag : ∀ n : ℕ,
        (∑ p ∈ Finset.antidiagonal n, θ ^ p.1 * θ ^ p.2) = (n + 1 : ℝ) * θ ^ n := fun n ↦ by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ θ ^ a * θ ^ b)]
      have hterm : ∀ i ∈ Finset.range (n + 1), θ ^ i * θ ^ (n - i) = θ ^ n := fun i hi ↦ by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
    simp_rw [hdiag] at hmul
    rw [← hmul, one_div, ← mul_inv, ← sq]
  have hS_val : ∑' k : ℕ,
      (∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k =
        1 / (1 - θ) ^ 4 := by
    have hmul := Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsum_lin hsum_lin
      (hsum_lin.mul_of_nonneg hsum_lin (fun _ ↦ by positivity) (fun _ ↦ by positivity))
    rw [hlin_val] at hmul
    have hdiag : ∀ k : ℕ,
        (∑ p ∈ Finset.antidiagonal k,
          ((p.1 + 1 : ℝ) * θ ^ p.1) * ((p.2 + 1 : ℝ) * θ ^ p.2)) =
          (∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k :=
      fun k ↦ by
      rw [Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ ((a + 1 : ℝ) * θ ^ a) * ((b + 1 : ℝ) * θ ^ b))]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Nat.cast_add_one (k - i), show k - i + 1 = k + 1 - i by omega]
      calc ((i : ℝ) + 1) * θ ^ i * (((k + 1 - i : ℕ) : ℝ) * θ ^ (k - i))
          = ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ) * (θ ^ i * θ ^ (k - i)) := by ring
        _ = ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ) * θ ^ k := by
            rw [← pow_add, Nat.add_sub_of_le hi_le]
    simp_rw [hdiag] at hmul
    rw [← hmul]
    field_simp [sub_ne_zero.mpr hθ1.ne']
  have hsum_S : Summable (fun k : ℕ ↦
      (∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k) := by
    refine (hsum_k3.mul_left 27).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hnat : ∑ i ∈ Finset.range (k + 1), (i + 1) * (k + 1 - i) ≤ 27 * (k + 1) ^ 3 := by
      have h6 := six_mul_antidiag_succ_sum k
      have hbd : (k + 1) * (k + 2) * (k + 3) ≤ 27 * (k + 1) ^ 3 := by
        calc (k + 1) * (k + 2) * (k + 3)
            ≤ (3 * (k + 1)) * (3 * (k + 1)) * (3 * (k + 1)) := by gcongr <;> omega
          _ = 27 * (k + 1) ^ 3 := by ring
      omega
    have hreal : ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ) ≤
        27 * (k + 1 : ℝ) ^ 3 := by
      exact_mod_cast hnat
    calc (∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k
        ≤ (27 * (k + 1 : ℝ) ^ 3) * θ ^ k :=
          mul_le_mul_of_nonneg_right hreal (pow_nonneg hθ0 k)
      _ = 27 * (((k + 1 : ℝ) ^ 3) * θ ^ k) := by ring
  have hle : ∀ k : ℕ, ((k + 1 : ℝ) ^ 3) * θ ^ k ≤
      6 * ((∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k) :=
    fun k ↦ by
    have hnat : (k + 1) ^ 3 ≤ 6 * ∑ i ∈ Finset.range (k + 1), (i + 1) * (k + 1 - i) := by
      rw [six_mul_antidiag_succ_sum]
      calc (k + 1) ^ 3 = (k + 1) * (k + 1) * (k + 1) := by ring
        _ ≤ (k + 1) * (k + 2) * (k + 3) := by gcongr <;> omega
    have hreal : (k + 1 : ℝ) ^ 3 ≤
        6 * ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc ((k + 1 : ℝ) ^ 3) * θ ^ k
        ≤ (6 * ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k :=
          mul_le_mul_of_nonneg_right hreal (pow_nonneg hθ0 k)
      _ = 6 * ((∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k) := by
          ring
  calc ∑' k : ℕ, ((k + 1 : ℝ) ^ 3) * θ ^ k
      ≤ ∑' k : ℕ, 6 * ((∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) *
          θ ^ k) :=
        hsum_k3.tsum_le_tsum hle (hsum_S.mul_left 6)
    _ = 6 * (1 / (1 - θ) ^ 4) := by rw [tsum_mul_left, hS_val]
    _ = 6 / (1 - θ) ^ 4 := by ring

/-- Explicit mean-square bound for `tailDiv M` along an arbitrary vertical segment `σ + it`
(`a ≤ t ≤ b`) for any `1 < σ` and `1 ≤ M`. -/
lemma integral_norm_tailDiv_sq_le {M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 1 < σ)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖tailDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      (2240 / (1 - (2 : ℝ) ^ (-(σ - 1))) ^ 5) * ((b - a) / 2 + (M : ℝ)) *
        (1 + Real.log M) ^ 3 / (M : ℝ) ^ (2 * σ - 1) := by
  set v : ℝ := (a + b) / 2
  set T : ℝ := (b - a) / 2
  have hT : 0 ≤ T := by dsimp only [T]; linarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  set θ : ℝ := (2 : ℝ) ^ (-(σ - 1))
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have h1θ_le1 : 1 - θ ≤ 1 := by linarith
  obtain ⟨hsum_k3, hk3_le⟩ := tsum_cube_mul_geometric_le hθ_pos.le hθ_lt1
  have hsum_g0 : Summable (fun k : ℕ ↦ θ ^ k) := summable_geometric_of_lt_one hθ_pos.le hθ_lt1
  have hθ_inv : θ⁻¹ = (2 : ℝ) ^ (σ - 1) := by
    dsimp only [θ]; rw [← Real.rpow_neg (by norm_num), neg_neg]
  set f : ℝ → ℂ := fun t ↦ tailDiv M ((σ : ℂ) + (t : ℂ) * I)
  set D : ℕ → ℝ → ℂ := fun k t ↦
    ∑ n ∈ Finset.Ioc (2 ^ k * M) (2 ^ (k + 1) * M),
      (divCount n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))
  have hf_cont : Continuous f := by
    have heq : f = fun t : ℝ ↦
        (riemannZeta ((σ : ℂ) + (t : ℂ) * I)) ^ 2 -
          headDiv M ((σ : ℂ) + (t : ℂ) * I) := funext fun t ↦ by
      dsimp only [f]
      have hre : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
      linear_combination -(riemannZeta_sq_eq_headDiv_add_tailDiv M hre)
    rw [heq]
    have hζc : Continuous (fun t : ℝ ↦ riemannZeta ((σ : ℂ) + (t : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I)
          (differentiableAt_riemannZeta hne1).continuousAt (by fun_prop)
    have hhc : Continuous (fun t : ℝ ↦ headDiv M ((σ : ℂ) + (t : ℂ) * I)) :=
      (differentiable_headDiv M).continuous.comp (by fun_prop)
    exact (hζc.pow 2).sub hhc
  have hD_cont : ∀ k : ℕ, Continuous (D k) := fun k ↦ by
    have hdiff : Differentiable ℂ (fun z : ℂ ↦
        ∑ n ∈ Finset.Ioc (2 ^ k * M) (2 ^ (k + 1) * M), (divCount n : ℂ) * (n : ℂ) ^ (-z)) :=
      fun z ↦ DifferentiableAt.fun_sum fun n hn ↦ (differentiableAt_const _).mul <|
        differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by
          have := (Finset.mem_Ioc.mp hn).1; omega)))
    exact hdiff.continuous.comp (by fun_prop)
  have hDk_int : ∀ k : ℕ,
      ∫ t in a..b, ‖D k t‖ ^ 2 ≤
        20 * (T + 2 * ((2 ^ k * M : ℕ) : ℝ)) *
          (1 + Real.log (2 ^ (k + 1) * M : ℕ)) ^ 3 /
            ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1) := fun k ↦ by
    set Nk : ℕ := 2 ^ k * M
    have hNk1 : 1 ≤ Nk := Nat.mul_pos (pow_pos (by norm_num) k) hM
    have hNk_pos : (0 : ℝ) < Nk := Nat.cast_pos.mpr hNk1
    have h2Nk : 2 ^ (k + 1) * M = 2 * Nk := by dsimp only [Nk]; ring
    have hshift :
        ∫ t in a..b, ‖D k t‖ ^ 2 =
          ∫ u in (-T)..T, ‖D k (u + v)‖ ^ 2 := by
      have h := intervalIntegral.integral_comp_add_right
        (f := fun t : ℝ ↦ ‖D k t‖ ^ 2) v (a := -T) (b := T)
      simpa [T, v, show -T + v = a by dsimp only [T, v]; ring,
        show T + v = b by dsimp only [T, v]; ring] using h.symm
    rw [hshift]
    set ak : ℕ → ℂ := fun n ↦
      if n ∈ Finset.Ioc Nk (2 * Nk) then
        (divCount n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I))
      else 0
    have hsub_Ioc : Finset.Ioc Nk (2 * Nk) ⊆ Finset.Icc 1 (2 * Nk) := fun n hn ↦ by
      have := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    have hDeq : ∀ u : ℝ, ‖D k (u + v)‖ ^ 2 =
        ‖∑ n ∈ Finset.Icc 1 (2 * Nk), ak n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 := fun u ↦ by
      congr 2; dsimp only [D]; rw [h2Nk]
      rw [← Finset.sum_subset hsub_Ioc
        (fun n _ hn ↦ by simp only [ak, hn, ↓reduceIte, zero_mul])]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
      simp only [ak, hn, ↓reduceIte]
      rw [mul_assoc, ← Complex.cpow_add _ _ hn_ne]; congr 2; push_cast; ring
    simp_rw [hDeq]
    have hmv := integral_norm_dirichletSum_sq_le_of_nonneg (2 * Nk) ak hT
    have hsum_ak : ∑ n ∈ Finset.Icc 1 (2 * Nk), ‖ak n‖ ^ 2 ≤
        2 * (1 + Real.log (2 * Nk : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ - 1) := by
      rw [← Finset.sum_subset hsub_Ioc
        (fun n _ hn ↦ by simp only [ak, hn, ↓reduceIte, norm_zero, sq, mul_zero])]
      calc ∑ n ∈ Finset.Ioc Nk (2 * Nk), ‖ak n‖ ^ 2
          = ∑ n ∈ Finset.Ioc Nk (2 * Nk), (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * σ) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
            simp only [ak, hn, ↓reduceIte, norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1,
              mul_pow]
            rw [show (-((σ : ℂ) + (v : ℂ) * I)).re = -σ by simp,
              ← Real.rpow_natCast ((n : ℝ) ^ (-σ)), ← Real.rpow_mul hn_pos.le,
              show -σ * (2 : ℕ) = -(2 * σ) by push_cast; ring,
              Real.rpow_neg hn_pos.le, div_eq_mul_inv]
        _ ≤ ∑ n ∈ Finset.Ioc Nk (2 * Nk), (divCount n : ℝ) ^ 2 / (Nk : ℝ) ^ (2 * σ) :=
            Finset.sum_le_sum fun n hn ↦ div_le_div_of_nonneg_left (sq_nonneg _)
              (by positivity)
              (Real.rpow_le_rpow hNk_pos.le
                (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1.le) (by linarith))
        _ ≤ ∑ n ∈ Finset.Icc 1 (2 * Nk), (divCount n : ℝ) ^ 2 / (Nk : ℝ) ^ (2 * σ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc fun _ _ _ ↦ by positivity
        _ = (∑ n ∈ Finset.Icc 1 (2 * Nk), (divCount n : ℝ) ^ 2) / (Nk : ℝ) ^ (2 * σ) :=
            (Finset.sum_div _ _ _).symm
        _ ≤ ((2 * Nk : ℕ) : ℝ) * (1 + Real.log (2 * Nk : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ) :=
            div_le_div_of_nonneg_right (sum_divCount_sq_le (2 * Nk) (by omega)) (by positivity)
        _ = 2 * (1 + Real.log (2 * Nk : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ - 1) := by
            have hpow : (Nk : ℝ) ^ (2 * σ) = (Nk : ℝ) * (Nk : ℝ) ^ (2 * σ - 1) := by
              conv_lhs => rw [show (2 * σ : ℝ) = 1 + (2 * σ - 1) by ring]
              rw [Real.rpow_add hNk_pos, Real.rpow_one]
            rw [Nat.cast_mul, Nat.cast_ofNat, hpow]
            field_simp [hNk_pos.ne']
    calc ∫ u in (-T)..T, ‖∑ n ∈ Finset.Icc 1 (2 * Nk), ak n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2
        ≤ 10 * (T + ((2 * Nk : ℕ) : ℝ)) * ∑ n ∈ Finset.Icc 1 (2 * Nk), ‖ak n‖ ^ 2 := hmv
      _ ≤ 10 * (T + ((2 * Nk : ℕ) : ℝ)) *
            (2 * (1 + Real.log (2 * Nk : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ - 1)) :=
          mul_le_mul_of_nonneg_left hsum_ak (by positivity)
      _ = 20 * (T + 2 * (Nk : ℝ)) *
            (1 + Real.log (2 ^ (k + 1) * M : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ - 1) := by
          rw [h2Nk, Nat.cast_mul, Nat.cast_ofNat]; ring
  have htail_bound : ∀ t : ℝ, Summable (fun k : ℕ ↦ θ⁻¹ ^ k * ‖D k t‖ ^ 2) ∧
      ‖f t‖ ^ 2 ≤ (1 - θ)⁻¹ * ∑' k : ℕ, θ⁻¹ ^ k * ‖D k t‖ ^ 2 := fun t ↦ by
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs : 1 < s.re := by simpa [s] using hσ
    have hsn := (summable_divCount_mul_cpow hs).1
    have htail_sum : Summable (fun n : ℕ ↦
        if M < n then (divCount n : ℂ) * (n : ℂ) ^ (-s) else 0) :=
      (hsn.of_norm).indicator {n : ℕ | M < n} |>.congr fun _ ↦ by
        simp only [Set.indicator, Set.mem_ofPred_eq]
    have hpart_tend : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, D k t) atTop (𝓝 (f t)) := by
      have hsum_K : ∀ K : ℕ, ∑ k ∈ Finset.range K, D k t =
          ∑ n ∈ Finset.Ioc M (2 ^ K * M), (divCount n : ℂ) * (n : ℂ) ^ (-s) := fun K ↦ by
        induction K with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]; dsimp only [D]
          have hdisj : Disjoint (Finset.Ioc M (2 ^ k * M))
              (Finset.Ioc (2 ^ k * M) (2 ^ (k + 1) * M)) :=
            Finset.disjoint_left.mpr fun n h1 h2 ↦ by
              have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
          have hunion : Finset.Ioc M (2 ^ k * M) ∪ Finset.Ioc (2 ^ k * M) (2 ^ (k + 1) * M) =
              Finset.Ioc M (2 ^ (k + 1) * M) := by
            ext n; simp only [Finset.mem_union, Finset.mem_Ioc]
            have hle1 : M ≤ 2 ^ k * M := Nat.le_mul_of_pos_left M (by positivity)
            have hle2 : 2 ^ k * M ≤ 2 ^ (k + 1) * M :=
              Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
            omega
          rw [← Finset.sum_union hdisj, hunion]
      simp_rw [hsum_K]
      have hsub_tend : Tendsto (fun K : ℕ ↦ 2 ^ K * M + 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ by
          have h1 : K < 2 ^ K := Nat.lt_two_pow_self
          have h2 : 2 ^ K ≤ 2 ^ K * M := Nat.le_mul_of_pos_right _ hM
          omega⟩
      refine (htail_sum.hasSum.tendsto_sum_nat.comp hsub_tend).congr fun K ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]; omega
    have hsum_rhs : Summable (fun k : ℕ ↦ θ⁻¹ ^ k * ‖D k t‖ ^ 2) := by
      have hbd_k : ∀ k : ℕ, ‖D k t‖ ≤
          ((2 ^ (k + 1) * M : ℕ) : ℝ) * (1 + Real.log (2 ^ (k + 1) * M : ℕ)) /
            ((2 ^ k * M : ℕ) : ℝ) ^ σ := fun k ↦ by
        set Nk : ℕ := 2 ^ k * M
        have hNk1 : 1 ≤ Nk := Nat.mul_pos (pow_pos (by norm_num) k) hM
        have hNk_pos : (0 : ℝ) < Nk := Nat.cast_pos.mpr hNk1
        have h2Nk : 2 ^ (k + 1) * M = 2 * Nk := by dsimp only [Nk]; ring
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ Finset.Ioc Nk (2 ^ (k + 1) * M),
              ‖(divCount n : ℂ) * (n : ℂ) ^ (-s)‖
            ≤ ∑ n ∈ Finset.Ioc Nk (2 * Nk), (divCount n : ℝ) / (Nk : ℝ) ^ σ := by
              rw [h2Nk]
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
              rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1,
                show (-s).re = -σ by simp [s], Real.rpow_neg (Nat.cast_nonneg n),
                ← div_eq_mul_inv]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
                (Real.rpow_le_rpow hNk_pos.le (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1.le)
                  (by linarith))
          _ ≤ ∑ n ∈ Finset.Icc 1 (2 * Nk), (divCount n : ℝ) / (Nk : ℝ) ^ σ :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
                have := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩)
                fun _ _ _ ↦ by positivity
          _ = (∑ n ∈ Finset.Icc 1 (2 * Nk), (divCount n : ℝ)) / (Nk : ℝ) ^ σ :=
              (Finset.sum_div _ _ _).symm
          _ ≤ ((2 * Nk : ℕ) : ℝ) * (1 + Real.log (2 * Nk : ℕ)) / (Nk : ℝ) ^ σ :=
              div_le_div_of_nonneg_right (sum_divCount_le (2 * Nk) (by omega)) (by positivity)
          _ = _ := by rw [h2Nk]
      have hgeom : Summable (fun k : ℕ ↦ (4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2) * θ ^ k) := by
        have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2) * θ ^ k) := by
          refine summable_pow_mul_geometric_of_norm_lt_one 2 ?_
          rwa [Real.norm_of_nonneg hθ_pos.le]
        have h2 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 1) * θ ^ k) := by
          refine summable_pow_mul_geometric_of_norm_lt_one 1 ?_
          rwa [Real.norm_of_nonneg hθ_pos.le]
        exact (((h1.mul_left 4).add (h2.mul_left (8 * (2 + Real.log M)))).add
          (hsum_g0.mul_left (4 * (2 + Real.log M) ^ 2))).congr fun k ↦ by ring
      refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      have hNk_pos : (0 : ℝ) < (2 ^ k * M : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos (by positivity) hM)
      have hlg : 1 + Real.log (2 ^ (k + 1) * M : ℕ) ≤ 1 + Real.log M + (k + 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.log_mul (by positivity) hMpos.ne', Real.log_pow, Nat.cast_add, Nat.cast_one]
        have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hbd1 : ‖D k t‖ ≤ 2 * (1 + Real.log M + (k + 1 : ℝ)) /
          ((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1) := by
        have h2eq : ((2 ^ (k + 1) * M : ℕ) : ℝ) = 2 * ((2 ^ k * M : ℕ) : ℝ) := by
          push_cast; ring
        have hpow_s : ((2 ^ k * M : ℕ) : ℝ) ^ σ =
            ((2 ^ k * M : ℕ) : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1) := by
          conv_lhs => rw [show σ = 1 + (σ - 1) by ring]
          rw [Real.rpow_add hNk_pos, Real.rpow_one]
        calc ‖D k t‖
            ≤ ((2 ^ (k + 1) * M : ℕ) : ℝ) * (1 + Real.log (2 ^ (k + 1) * M : ℕ)) /
                ((2 ^ k * M : ℕ) : ℝ) ^ σ := hbd_k k
          _ ≤ ((2 ^ (k + 1) * M : ℕ) : ℝ) * (1 + Real.log M + (k + 1 : ℝ)) /
                ((2 ^ k * M : ℕ) : ℝ) ^ σ :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg _)) (by positivity)
          _ = 2 * (1 + Real.log M + (k + 1 : ℝ)) / ((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1) := by
              rw [h2eq, hpow_s]
              field_simp [hNk_pos.ne', (Real.rpow_pos_of_pos hNk_pos (σ - 1)).ne']
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hbd1 2
      have hden_ge : ((2 : ℝ) ^ (σ - 1)) ^ (2 * k) ≤
          (((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1)) ^ 2 := by
        have hpow_eq : (((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1)) ^ 2 =
            ((2 : ℝ) ^ (σ - 1)) ^ (2 * k) * ((M : ℝ) ^ (σ - 1)) ^ 2 := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
            Real.mul_rpow (by positivity) (by positivity), mul_pow,
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show (k : ℝ) * (σ - 1) * (2 : ℕ) = (σ - 1) * ((2 * k : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [hpow_eq]
        have hM1_rpow : 1 ≤ ((M : ℝ) ^ (σ - 1)) ^ 2 :=
          one_le_pow₀ (Real.one_le_rpow (Nat.one_le_cast.mpr hM) (by linarith))
        exact le_mul_of_one_le_right (by positivity) hM1_rpow
      have hsq_D : ‖D k t‖ ^ 2 ≤
          4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 / ((2 : ℝ) ^ (σ - 1)) ^ (2 * k) := by
        rw [div_pow, mul_pow] at hsq1
        refine (hsq1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          hden_ge)).trans_eq (by ring)
      calc θ⁻¹ ^ k * ‖D k t‖ ^ 2
          ≤ θ⁻¹ ^ k * (4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 / ((2 : ℝ) ^ (σ - 1)) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left hsq_D (by positivity)
        _ = 4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 * θ ^ k := by
            have h2s_ne : ((2 : ℝ) ^ (σ - 1)) ^ k ≠ 0 := by positivity
            rw [hθ_inv]
            calc ((2 : ℝ) ^ (σ - 1)) ^ k *
                  (4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 / ((2 : ℝ) ^ (σ - 1)) ^ (2 * k))
                = ((2 : ℝ) ^ (σ - 1)) ^ k * (4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2) /
                    (((2 : ℝ) ^ (σ - 1)) ^ k * ((2 : ℝ) ^ (σ - 1)) ^ k) := by
                  rw [mul_div_assoc', ← pow_add, show k + k = 2 * k by ring]
              _ = 4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 * (((2 : ℝ) ^ (σ - 1))⁻¹) ^ k := by
                  rw [inv_pow]; field_simp [h2s_ne]
              _ = 4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 * θ ^ k := by
                  dsimp only [θ]; rw [← Real.rpow_neg (by norm_num)]
    have hK_le : ∀ K : ℕ, ‖∑ k ∈ Finset.range K, D k t‖ ^ 2 ≤
        (1 - θ)⁻¹ * ∑' k : ℕ, θ⁻¹ ^ k * ‖D k t‖ ^ 2 := fun K ↦ by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
        (fun k ↦ (θ ^ k) ^ (1 / 2 : ℝ))
        (fun k ↦ (θ⁻¹ ^ k) ^ (1 / 2 : ℝ) * ‖D k t‖)
      have hprod1 : ∀ k : ℕ,
          (θ ^ k) ^ (1 / 2 : ℝ) * ((θ⁻¹ ^ k) ^ (1 / 2 : ℝ) * ‖D k t‖) = ‖D k t‖ := fun k ↦ by
        rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), ← mul_pow,
          mul_inv_cancel₀ hθ_pos.ne', one_pow, Real.one_rpow, one_mul]
      have hsq1 : ∀ k : ℕ, ((θ ^ k) ^ (1 / 2 : ℝ)) ^ 2 = θ ^ k := fun k ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hsq2 : ∀ k : ℕ, ((θ⁻¹ ^ k) ^ (1 / 2 : ℝ) * ‖D k t‖) ^ 2 = θ⁻¹ ^ k * ‖D k t‖ ^ 2 :=
        fun k ↦ by rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      simp_rw [hprod1, hsq1, hsq2] at hcs
      have hgeomθ : ∑ k ∈ Finset.range K, θ ^ k ≤ (1 - θ)⁻¹ := by
        have h := hsum_g0.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity
        rwa [tsum_geometric_of_lt_one hθ_pos.le hθ_lt1] at h
      have htail2 : ∑ k ∈ Finset.range K, θ⁻¹ ^ k * ‖D k t‖ ^ 2 ≤
          ∑' k : ℕ, θ⁻¹ ^ k * ‖D k t‖ ^ 2 :=
        hsum_rhs.sum_le_tsum _ fun _ _ ↦ by positivity
      calc ‖∑ k ∈ Finset.range K, D k t‖ ^ 2
          ≤ (∑ k ∈ Finset.range K, ‖D k t‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (∑ k ∈ Finset.range K, θ ^ k) *
              (∑ k ∈ Finset.range K, θ⁻¹ ^ k * ‖D k t‖ ^ 2) := hcs
        _ ≤ (1 - θ)⁻¹ * ∑' k : ℕ, θ⁻¹ ^ k * ‖D k t‖ ^ 2 :=
            mul_le_mul hgeomθ htail2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    exact ⟨hsum_rhs, le_of_tendsto ((hpart_tend.norm).pow 2) (Eventually.of_forall hK_le)⟩
  set A_coeff : ℝ := 320 * (T + (M : ℝ)) / (M : ℝ) ^ (2 * σ - 1)
  have hA_nn : 0 ≤ A_coeff := by positivity
  have hsum_dom : Summable (fun k : ℕ ↦
      A_coeff * ((1 + Real.log M) ^ 3 * θ ^ k + ((k + 1 : ℝ) ^ 3) * θ ^ k)) :=
    ((hsum_g0.mul_left ((1 + Real.log M) ^ 3)).add hsum_k3).mul_left A_coeff
  have hterm_int_le : ∀ k : ℕ,
      ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ ≤
        A_coeff * ((1 + Real.log M) ^ 3 * θ ^ k + ((k + 1 : ℝ) ^ 3) * θ ^ k) := fun k ↦ by
    have hnn : ∀ t : ℝ, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ = θ⁻¹ ^ k * ‖D k t‖ ^ 2 :=
      fun _ ↦ Real.norm_of_nonneg (by positivity)
    simp_rw [hnn, integral_const_mul, ← intervalIntegral.integral_of_le hab]
    have hlg3 : (1 + Real.log (2 ^ (k + 1) * M : ℕ)) ^ 3 ≤
        8 * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3) := by
      have hlg : 1 + Real.log (2 ^ (k + 1) * M : ℕ) ≤ (1 + Real.log M) + (k + 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.log_mul (by positivity) hMpos.ne', Real.log_pow, Nat.cast_add, Nat.cast_one]
        have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have ha : 0 ≤ 1 + Real.log M := by linarith
      have hb : 0 ≤ (k + 1 : ℝ) := by positivity
      have hcub : ((1 + Real.log M) + (k + 1 : ℝ)) ^ 3 ≤
          8 * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3) := by
        nlinarith [mul_nonneg (sq_nonneg ((1 + Real.log M) - (k + 1 : ℝ))) (add_nonneg ha hb),
          pow_nonneg ha 3, pow_nonneg hb 3]
      exact (pow_le_pow_left₀ (by positivity) hlg 3).trans hcub
    have hT_bd : T + 2 * ((2 ^ k * M : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k * (T + (M : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hratio : θ⁻¹ ^ k * (2 * (2 : ℝ) ^ k) / ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1) =
        2 * θ ^ k / (M : ℝ) ^ (2 * σ - 1) := by
      have hpow_Nk : ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1) =
          (2 : ℝ) ^ ((k : ℝ) * (2 * σ - 1)) * (M : ℝ) ^ (2 * σ - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.mul_rpow (by positivity) hMpos.le,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num)]
      have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      have hθinv_k : θ⁻¹ ^ k = (2 : ℝ) ^ ((k : ℝ) * (σ - 1)) := by
        rw [hθ_inv, ← Real.rpow_natCast ((2 : ℝ) ^ (σ - 1)) k,
          ← Real.rpow_mul (by norm_num), mul_comm]
      have hθ_k : θ ^ k = (2 : ℝ) ^ (-((k : ℝ) * (σ - 1))) := by
        dsimp only [θ]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(σ - 1))) k, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hpow_Nk, h2k, hθinv_k, hθ_k]
      have hcombine : (2 : ℝ) ^ ((k : ℝ) * (σ - 1)) * (2 : ℝ) ^ (k : ℝ) /
          (2 : ℝ) ^ ((k : ℝ) * (2 * σ - 1)) = (2 : ℝ) ^ (-((k : ℝ) * (σ - 1))) := by
        rw [← Real.rpow_add (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      calc (2 : ℝ) ^ ((k : ℝ) * (σ - 1)) * (2 * (2 : ℝ) ^ (k : ℝ)) /
            ((2 : ℝ) ^ ((k : ℝ) * (2 * σ - 1)) * (M : ℝ) ^ (2 * σ - 1))
          = 2 * ((2 : ℝ) ^ ((k : ℝ) * (σ - 1)) * (2 : ℝ) ^ (k : ℝ) /
              (2 : ℝ) ^ ((k : ℝ) * (2 * σ - 1))) / (M : ℝ) ^ (2 * σ - 1) := by ring
        _ = 2 * (2 : ℝ) ^ (-((k : ℝ) * (σ - 1))) / (M : ℝ) ^ (2 * σ - 1) := by rw [hcombine]
    calc θ⁻¹ ^ k * ∫ t in a..b, ‖D k t‖ ^ 2
        ≤ θ⁻¹ ^ k * (20 * (T + 2 * ((2 ^ k * M : ℕ) : ℝ)) *
            (1 + Real.log (2 ^ (k + 1) * M : ℕ)) ^ 3 /
              ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1)) :=
          mul_le_mul_of_nonneg_left (hDk_int k) (by positivity)
      _ ≤ θ⁻¹ ^ k * (20 * (2 * (2 : ℝ) ^ k * (T + (M : ℝ))) *
            (8 * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3)) /
              ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1)) := by gcongr
      _ = (θ⁻¹ ^ k * (2 * (2 : ℝ) ^ k) / ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1)) *
            (160 * (T + (M : ℝ)) * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3)) := by ring
      _ = (2 * θ ^ k / (M : ℝ) ^ (2 * σ - 1)) *
            (160 * (T + (M : ℝ)) * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3)) := by rw [hratio]
      _ = A_coeff * ((1 + Real.log M) ^ 3 * θ ^ k + ((k + 1 : ℝ) ^ 3) * θ ^ k) := by
          dsimp only [A_coeff]; ring
  have hsum_int_D : Summable (fun k : ℕ ↦
      ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖) :=
    hsum_dom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hterm_int_le
  have hD_intOn : ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦ θ⁻¹ ^ k * ‖D k t‖ ^ 2)
      (Set.Ioc a b) := fun k ↦
    ((continuous_const.mul ((continuous_pow 2).comp (hD_cont k).norm)).continuousOn.integrableOn_Icc
      ).mono_set Set.Ioc_subset_Icc_self
  have hf_intOn : IntegrableOn (fun t : ℝ ↦ ‖f t‖ ^ 2) (Set.Ioc a b) :=
    (((continuous_pow 2).comp hf_cont.norm).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have h1le : (1 : ℝ) ≤ (1 + Real.log M) ^ 3 := one_le_pow₀ (by linarith)
  have hstep_lint : ∫ t in Set.Ioc a b, ‖f t‖ ^ 2 ≤
      (1 - θ)⁻¹ * ∑' k : ℕ, ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ := by
    have hsum3 : Summable
        (fun k : ℕ ↦ (1 - θ)⁻¹ * ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖) :=
      hsum_int_D.mul_left (1 - θ)⁻¹
    rw [← tsum_mul_left, ← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦
      mul_nonneg (inv_nonneg.mpr h1θ_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal hf_intOn (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (inv_nonneg.mpr h1θ_pos.le)
        (integral_nonneg fun _ ↦ norm_nonneg _)) hsum3]
    have hlhs_le : ∫⁻ t in Set.Ioc a b, ENNReal.ofReal (‖f t‖ ^ 2) ≤
        ∫⁻ t in Set.Ioc a b, ∑' k : ℕ,
          ENNReal.ofReal ((1 - θ)⁻¹ * (θ⁻¹ ^ k * ‖D k t‖ ^ 2)) := by
      refine lintegral_mono fun t ↦ ?_
      have hterm_nn : ∀ k : ℕ, 0 ≤ (1 - θ)⁻¹ * (θ⁻¹ ^ k * ‖D k t‖ ^ 2) := fun _ ↦ by positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn ((htail_bound t).1.mul_left _), tsum_mul_left]
      exact ENNReal.ofReal_le_ofReal (htail_bound t).2
    refine hlhs_le.trans_eq ?_
    have hmeas_k : ∀ k : ℕ, AEMeasurable
        (fun t : ℝ ↦ ENNReal.ofReal ((1 - θ)⁻¹ * (θ⁻¹ ^ k * ‖D k t‖ ^ 2)))
        (volume.restrict (Set.Ioc a b)) := fun k ↦
      (ENNReal.continuous_ofReal.comp
        (continuous_const.mul
          (continuous_const.mul ((hD_cont k).norm.pow 2)))).measurable.aemeasurable
    rw [lintegral_tsum hmeas_k]
    refine tsum_congr fun k ↦ ?_
    have heq_k : ∀ t : ℝ, (1 - θ)⁻¹ * (θ⁻¹ ^ k * ‖D k t‖ ^ 2) =
        (1 - θ)⁻¹ * ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ := fun _ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
    simp_rw [heq_k]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hD_intOn k).norm.const_mul (1 - θ)⁻¹)
      (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr h1θ_pos.le) (norm_nonneg _)),
      integral_const_mul]
  rw [intervalIntegral.integral_of_le hab]
  have h1θ_pow : (1 - θ) ^ 4 ≤ (1 - θ) := by
    calc (1 - θ) ^ 4 = (1 - θ) * (1 - θ) ^ 3 := by ring
      _ ≤ (1 - θ) * 1 ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1θ_pos.le h1θ_le1 3) h1θ_pos.le
      _ = 1 - θ := by ring
  calc ∫ t in Set.Ioc a b, ‖f t‖ ^ 2
      ≤ (1 - θ)⁻¹ * ∑' k : ℕ, ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ := hstep_lint
    _ ≤ (1 - θ)⁻¹ * ∑' k : ℕ,
          A_coeff * ((1 + Real.log M) ^ 3 * θ ^ k + ((k + 1 : ℝ) ^ 3) * θ ^ k) :=
        mul_le_mul_of_nonneg_left (hsum_int_D.tsum_le_tsum hterm_int_le hsum_dom)
          (inv_nonneg.mpr h1θ_pos.le)
    _ = (1 - θ)⁻¹ * (A_coeff * ((1 + Real.log M) ^ 3 / (1 - θ) +
          ∑' k : ℕ, ((k + 1 : ℝ) ^ 3) * θ ^ k)) := by
        rw [tsum_mul_left, Summable.tsum_add (hsum_g0.mul_left _) hsum_k3, tsum_mul_left,
          tsum_geometric_of_lt_one hθ_pos.le hθ_lt1, div_eq_mul_inv]
    _ ≤ (1 - θ)⁻¹ * (A_coeff * ((1 + Real.log M) ^ 3 / (1 - θ) + 6 / (1 - θ) ^ 4)) := by
        gcongr
    _ ≤ (1 - θ)⁻¹ * (A_coeff * (7 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4)) := by
        have hterm1 : (1 + Real.log M) ^ 3 / (1 - θ) ≤ (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos h1θ_pos 4) h1θ_pow
        have hterm2 : 6 / (1 - θ) ^ 4 ≤ 6 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hcomb : (1 + Real.log M) ^ 3 / (1 - θ) + 6 / (1 - θ) ^ 4 ≤
            7 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 := by
          calc (1 + Real.log M) ^ 3 / (1 - θ) + 6 / (1 - θ) ^ 4
              ≤ (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 + 6 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 :=
                add_le_add hterm1 hterm2
            _ = 7 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 := by ring
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hA_nn)
          (inv_nonneg.mpr h1θ_pos.le)
    _ = (2240 / (1 - θ) ^ 5) * (T + (M : ℝ)) * (1 + Real.log M) ^ 3 / (M : ℝ) ^ (2 * σ - 1) := by
        dsimp only [A_coeff]
        rw [show (1 - θ) ^ 5 = (1 - θ) * (1 - θ) ^ 4 by ring]
        field_simp [h1θ_pos.ne', (Real.rpow_pos_of_pos hMpos (2 * σ - 1)).ne']
        ring

/-- Symmetric vertical-segment mean-square bound for `tailDiv M` on `[-T, T]` for `0 ≤ T`,
`1 < σ`, and `1 ≤ M`. -/
lemma integral_norm_tailDiv_symm_sq_le {M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 1 < σ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (-T)..T, ‖tailDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      (2240 / (1 - (2 : ℝ) ^ (-(σ - 1))) ^ 5) * (T + (M : ℝ)) *
        (1 + Real.log M) ^ 3 / (M : ℝ) ^ (2 * σ - 1) := by
  have h := integral_norm_tailDiv_sq_le hM hσ (a := -T) (b := T) (by linarith)
  simpa only [show (T - -T) / 2 = T by ring] using h

/-! ### Section 3: Functional equation factor `chiFactor` and Stirling bounds -/

/-- The functional-equation factor `χ(z) = 2 (2π) ^ (-(1-z)) Γ(1-z) cos(π(1-z)/2)`. -/
@[expose] noncomputable def chiFactor (z : ℂ) : ℂ :=
  (2 : ℂ) * (2 * (π : ℂ)) ^ (-(1 - z)) * Complex.Gamma (1 - z) *
    Complex.cos ((π : ℂ) * (1 - z) / 2)

/-- Definitional unfolding of `chiFactor`. -/
lemma chiFactor_def (z : ℂ) :
    chiFactor z = (2 : ℂ) * (2 * (π : ℂ)) ^ (-(1 - z)) * Complex.Gamma (1 - z) *
      Complex.cos ((π : ℂ) * (1 - z) / 2) := rfl

/-- `chiFactor` is holomorphic on the half-plane `{z : ℂ | z.re < 1}`. -/
lemma differentiableOn_chiFactor :
    DifferentiableOn ℂ chiFactor {z : ℂ | z.re < 1} := fun z hz ↦ by
  have hz' : z.re < 1 := hz
  have h1z_pos : 0 < (1 - z).re := by simp [hz']
  have h2pi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w) z :=
    (differentiableAt_const 1).sub differentiableAt_id
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (2 * (π : ℂ)) ^ (-(1 - w))) z :=
    hsub.neg.const_cpow (Or.inl h2pi)
  have hG : DifferentiableAt ℂ Complex.Gamma (1 - z) :=
    Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (1 - w)) z :=
    DifferentiableAt.comp (f := fun w : ℂ ↦ 1 - w) (g := Complex.Gamma) z hG hsub
  have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.cos ((π : ℂ) * (1 - w) / 2)) z :=
    Complex.differentiable_cos.differentiableAt.comp z
      (((differentiableAt_const _).mul hsub).div_const 2)
  exact (((differentiableAt_const 2).mul h1).mul h2 |>.mul h3).differentiableWithinAt

/-- Functional equation `ζ(z) = χ(z) ζ(1 - z)` for `z.re < 1` and `z ≠ 0`. -/
lemma riemannZeta_eq_chiFactor_mul {z : ℂ} (hz : z.re < 1) (hz0 : z ≠ 0) :
    riemannZeta z = chiFactor z * riemannZeta (1 - z) := by
  have h1z_pos : 0 < (1 - z).re := by simp [hz]
  have hnot_neg : ∀ n : ℕ, 1 - z ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne1 : 1 - z ≠ 1 := fun h ↦ hz0 (by linear_combination -h)
  have hfe := riemannZeta_one_sub hnot_neg hne1
  rw [show 1 - (1 - z) = z by ring] at hfe
  exact hfe

/-- Stirling bound for `χ(z)` across any vertical strip `a ≤ Re z ≤ b` with `b ≤ 3 / 4`. -/
lemma exists_norm_chiFactor_le_on_strip {a b : ℝ} (hb : b ≤ 3 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖chiFactor z‖ ≤ C * (1 + |z.im|) ^ (1 / 2 - z.re) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ :=
    _root_.RiemannZeta.exists_stirling_bounds_on_strip (B := max (1 / 4) (1 - a)) (le_max_left _ _)
  refine ⟨2 * c₂, by positivity, fun z hz_lo hz_hi ↦ ?_⟩
  set w : ℂ := 1 - z
  have hw_lo : (1 / 4 : ℝ) ≤ w.re := by simp [w]; linarith
  have hw_hi : w.re ≤ max (1 / 4) (1 - a) := by
    simp only [w, Complex.sub_re, Complex.one_re]
    exact le_trans (by linarith) (le_max_right _ _)
  have hw_im : |w.im| = |z.im| := by simp [w]
  have hGamma := (hst w hw_lo hw_hi).2
  rw [hw_im, show w.re - 1 / 2 = 1 / 2 - z.re by simp [w]; ring] at hGamma
  have h2pi : ‖(2 * (π : ℂ)) ^ (-w)‖ ≤ 1 := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  have hcos : ‖Complex.cos ((π : ℂ) * w / 2)‖ ≤ Real.exp (π * |z.im| / 2) := by
    rw [Complex.cos]
    have him1 : ((π : ℂ) * w / 2 * I).re = -(π * w.im / 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have him2 : (-((π : ℂ) * w / 2) * I).re = π * w.im / 2 := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    rw [norm_div, Complex.norm_ofNat]
    have h1 := norm_add_le (Complex.exp ((π : ℂ) * w / 2 * I))
      (Complex.exp (-((π : ℂ) * w / 2) * I))
    rw [Complex.norm_exp, Complex.norm_exp, him1, him2] at h1
    have he1 : Real.exp (-(π * w.im / 2)) ≤ Real.exp (π * |z.im| / 2) :=
      Real.exp_le_exp.mpr (by rw [← hw_im]; nlinarith [neg_abs_le w.im, Real.pi_pos])
    have he2 : Real.exp (π * w.im / 2) ≤ Real.exp (π * |z.im| / 2) :=
      Real.exp_le_exp.mpr (by rw [← hw_im]; nlinarith [le_abs_self w.im, Real.pi_pos])
    linarith
  dsimp only [chiFactor]
  change ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-w) * Complex.Gamma w *
    Complex.cos ((π : ℂ) * w / 2)‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ * ‖Complex.cos ((π : ℂ) * w / 2)‖
      ≤ 2 * 1 * (c₂ * (1 + |z.im|) ^ (1 / 2 - z.re) * Real.exp (-π * |z.im| / 2)) *
          Real.exp (π * |z.im| / 2) := by gcongr
    _ = 2 * c₂ * (1 + |z.im|) ^ (1 / 2 - z.re) *
          (Real.exp (-π * |z.im| / 2) * Real.exp (π * |z.im| / 2)) := by ring
    _ = 2 * c₂ * (1 + |z.im|) ^ (1 / 2 - z.re) := by
          rw [← Real.exp_add, show -π * |z.im| / 2 + π * |z.im| / 2 = 0 by ring,
            Real.exp_zero, mul_one]

/-- Stirling bound for `χ(z)` across the vertical strip `-1 / 2 ≤ Re z ≤ 3 / 4`. -/
lemma exists_norm_chiFactor_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ C * (1 + |z.im|) ^ (1 / 2 - z.re) :=
  exists_norm_chiFactor_le_on_strip (a := -(1 / 2)) (b := 3 / 4) le_rfl

end PaperLib.RiemannZeta
