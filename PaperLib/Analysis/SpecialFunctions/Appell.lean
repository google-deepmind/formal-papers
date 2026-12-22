module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Appell's Second Hypergeometric Function $F_2$

This module defines Appell's second two-variable hypergeometric series `Hypergeometric.appellF2`
and its general term `Hypergeometric.appellF2Term` over topological fields, and develops its
foundational analytic and algebraic theory:

1. **Definitions and basic API**: `appellF2Term`, `appellF2`, defining equations, `(0, 0)` value,
   axis reductions at `x = 0` and `y = 0` to Gauss's ordinary hypergeometric function
   `ordinaryHypergeometric`, parameter-variable exchange symmetry `appellF2_symm`, and
   real-to-complex compatibility `ofReal_appellF2`.
2. **Absolute convergence on `‖x‖ + ‖y‖ < 1`**: over any `[RCLike 𝕂]`, domination by an
   antidiagonal binomial-geometric series yields `summable_norm_appellF2Term` and
   `summable_appellF2Term` for all parameters `a b₁ b₂ c₁ c₂ : 𝕂` whenever `‖x‖ + ‖y‖ < 1`.
3. **Iterated `₂F₁` expansions and polynomial truncation**: Fubini-type iterated series reductions
   expressing `appellF2` as an infinite series of shifted `ordinaryHypergeometric` functions
   (`appellF2_eq_tsum_ordinaryHypergeometric_of_summable`,
   `appellF2_eq_tsum_ordinaryHypergeometric`, `appellF2_eq_tsum_ordinaryHypergeometric_left`), and
   finite-sum polynomial truncation over `Finset.range (M + 1) ×ˢ Finset.range (M + 1)` when
   `a = -(M : K)` (`appellF2Term_neg_natCast_eq_zero`, `appellF2_polynomial_left`).

## Main declarations

* `Hypergeometric.appellF2Term`, `Hypergeometric.appellF2Term_def`,
  `Hypergeometric.appellF2`, `Hypergeometric.appellF2_def`.
* `Hypergeometric.appellF2Term_zero_zero`, `Hypergeometric.appellF2Term_zero_left`,
  `Hypergeometric.appellF2Term_zero_right`, `Hypergeometric.appellF2_zero_left`,
  `Hypergeometric.appellF2_zero_right`, `Hypergeometric.appellF2_zero_zero`,
  `Hypergeometric.appellF2_symm`, `Hypergeometric.ofReal_appellF2`.
* `Hypergeometric.summable_norm_appellF2Term`, `Hypergeometric.summable_appellF2Term`.
* `Hypergeometric.appellF2_eq_tsum_ordinaryHypergeometric_of_summable`,
  `Hypergeometric.appellF2_eq_tsum_ordinaryHypergeometric`,
  `Hypergeometric.appellF2_eq_tsum_ordinaryHypergeometric_left`,
  `Hypergeometric.appellF2Term_neg_natCast_eq_zero`, `Hypergeometric.appellF2_polynomial_left`,
  `Hypergeometric.appellF2Term_neg_natCast_right_eq_zero`,
  `Hypergeometric.appellF2_polynomial_right`, `Hypergeometric.appellF2_neg_one`.

## References

* M. A. Pathan, M. I. Qureshi, Javid Majid, *Analytical expression for the exact curved surface
  area of a frustum of hemiellipsoid, through hypergeometric function approach*,
  arXiv:2210.07964 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Hypergeometric

open Filter Finset Polynomial
open scoped Nat Topology

section Helpers

private lemma ascPochhammer_eval_add_nat {R : Type*} [CommSemiring R] (m n : ℕ) (a : R) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + m) := by
  have h1 : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]
  simp

private lemma ofReal_eval_ascPochhammer (k : ℕ) (r : ℝ) :
    (((ascPochhammer ℝ k).eval r : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (r : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma norm_ascPochhammer_le_natCast {𝕂 : Type*} [RCLike 𝕂] (a : 𝕂) (k : ℕ) :
    ‖(ascPochhammer 𝕂 k).eval a‖ ≤
      (((ascPochhammer ℕ k).eval (Nat.ceil ‖a‖ + 1) : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, norm_mul, ascPochhammer_succ_eval, Nat.cast_mul]
    refine mul_le_mul ih ?_ (norm_nonneg _) (Nat.cast_nonneg _)
    calc
      ‖a + (k : 𝕂)‖ ≤ ‖a‖ + ‖(k : 𝕂)‖ := norm_add_le a (k : 𝕂)
      _ = ‖a‖ + (k : ℝ) := by simp
      _ ≤ (Nat.ceil ‖a‖ : ℝ) + (k : ℝ) := add_le_add (Nat.le_ceil ‖a‖) le_rfl
      _ ≤ (((Nat.ceil ‖a‖ + 1 + k : ℕ) : ℝ)) := by push_cast; linarith

private lemma add_factorial_le_mul_pow (N k : ℕ) :
    (N + k)! ≤ k ! * N ! * (k + 1) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmul : N + k + 1 ≤ (k + 1) * (N + 1) := by nlinarith
    calc
      (N + 1 + k)! = (N + k + 1) * (N + k)! := by
        rw [show N + 1 + k = (N + k) + 1 by omega, Nat.factorial_succ]
      _ ≤ ((k + 1) * (N + 1)) * (k ! * N ! * (k + 1) ^ N) :=
        Nat.mul_le_mul hmul ih
      _ = k ! * (N + 1)! * (k + 1) ^ (N + 1) := by
        rw [Nat.factorial_succ, pow_succ]
        ring

private lemma norm_ascPochhammer_le_factorial_mul_pow {𝕂 : Type*} [RCLike 𝕂] (a : 𝕂) (k : ℕ) :
    ‖(ascPochhammer 𝕂 k).eval a‖ ≤ (k ! : ℝ) * ((k : ℝ) + 1) ^ Nat.ceil ‖a‖ := by
  set N : ℕ := Nat.ceil ‖a‖
  have h1 : ‖(ascPochhammer 𝕂 k).eval a‖ ≤
      (((ascPochhammer ℕ k).eval (N + 1) : ℕ) : ℝ) :=
    norm_ascPochhammer_le_natCast a k
  have h2 : (N ! : ℝ) * (((ascPochhammer ℕ k).eval (N + 1) : ℕ) : ℝ) ≤
      (N ! : ℝ) * ((k ! : ℝ) * ((k : ℝ) + 1) ^ N) := by
    have hfac : N ! * (ascPochhammer ℕ k).eval (N + 1) = (N + k)! := by
      simpa using factorial_mul_ascPochhammer ℕ N k
    have hnat : N ! * (ascPochhammer ℕ k).eval (N + 1) ≤ N ! * (k ! * (k + 1) ^ N) := by
      rw [hfac]
      exact (add_factorial_le_mul_pow N k).trans_eq (by ring)
    exact_mod_cast hnat
  have hN_pos : (0 : ℝ) < (N ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  exact h1.trans (le_of_mul_le_mul_left h2 hN_pos)

private lemma exists_bound_norm_ascPochhammer_div {𝕂 : Type*} [RCLike 𝕂] (b c : 𝕂)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C ≥ 0, ∀ m : ℕ,
      ‖(ascPochhammer 𝕂 m).eval b / (ascPochhammer 𝕂 m).eval c‖ ≤ C * r⁻¹ ^ m := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries 𝕂 b 1 c
  have hmem :
      (r : 𝕂) ∈ Metric.eball (0 : 𝕂) (ordinaryHypergeometricSeries 𝕂 b 1 c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, RCLike.norm_ofReal,
        abs_of_nonneg hr0.le]
      exact ENNReal.ofReal_lt_one.mpr hr1)
  have hsum : Summable (fun m : ℕ ↦
      ‖(ascPochhammer 𝕂 m).eval b / (ascPochhammer 𝕂 m).eval c‖ * r ^ m) := by
    refine ((ordinaryHypergeometricSeries 𝕂 b 1 c).summable_norm_apply hmem).congr fun m ↦ ?_
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow,
      RCLike.norm_ofReal, abs_of_nonneg hr0.le]
    congr 1
    have hm : (m ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [ascPochhammer_eval_one, div_eq_mul_inv]
    congr 1
    field_simp [hm]
  obtain ⟨C, hC0, hC⟩ := hsum.tendsto_atTop_zero.bddAbove_range.exists_ge (0 : ℝ)
  refine ⟨C, hC0, fun m ↦ ?_⟩
  have hm_le : ‖(ascPochhammer 𝕂 m).eval b / (ascPochhammer 𝕂 m).eval c‖ * r ^ m ≤ C :=
    hC _ ⟨m, rfl⟩
  have hr_pow_pos : 0 < r ^ m := pow_pos hr0 m
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hr_pow_pos]
  exact hm_le

private lemma exists_bound_add_one_pow_mul_pow (N : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C ≥ 0, ∀ k : ℕ, ((k : ℝ) + 1) ^ N * q ^ k ≤ C := by
  have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ N * q ^ k) atTop (𝓝 0) := by
    have h0 := ((tendsto_pow_const_mul_const_pow_of_lt_one N hq0.le hq1).comp
      (tendsto_add_atTop_nat 1)).mul_const q⁻¹
    rw [zero_mul] at h0
    refine h0.congr fun k ↦ ?_
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hq0.ne']
  obtain ⟨C, hC0, hC⟩ := htend.bddAbove_range.exists_ge (0 : ℝ)
  exact ⟨C, hC0, fun k ↦ hC _ ⟨k, rfl⟩⟩

private lemma summable_choose_mul_pow_mul_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v < 1) :
    Summable (fun p : ℕ × ℕ ↦ ((p.1 + p.2).choose p.1 : ℝ) * u ^ p.1 * v ^ p.2) := by
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff,
    summable_sigma_of_nonneg (fun x ↦ by dsimp; positivity)]
  refine ⟨fun _ ↦ Summable.of_finite,
    (summable_geometric_of_lt_one (add_nonneg hu hv) huv).congr fun k ↦ ?_⟩
  simp only [Function.comp_def, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal k)
    (fun p : ℕ × ℕ ↦ ((p.1 + p.2).choose p.1 : ℝ) * u ^ p.1 * v ^ p.2),
    Commute.add_pow' (Commute.all u v) k]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal.mp hp, nsmul_eq_mul, mul_assoc]

private lemma hasSum_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] (a b c : 𝕂) {z : 𝕂}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * z ^ n)
      (ordinaryHypergeometric a b c z) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries 𝕂 a b c
  have hmem : z ∈ Metric.eball (0 : 𝕂) (ordinaryHypergeometricSeries 𝕂 a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr hz)
  simpa only [ordinaryHypergeometric, ordinaryHypergeometricSeries_apply_eq', smul_eq_mul] using
    (ordinaryHypergeometricSeries 𝕂 a b c).hasSum hmem

end Helpers

/-! ### 1. Definitions and Basic Specializations -/
section Basic

/-- The `(p.1, p.2)`-th term of Appell's second hypergeometric series `F₂(a, b₁, b₂; c₁, c₂; x, y)`
over a field `K`. -/
def appellF2Term {K : Type*} [Field K] (a b₁ b₂ c₁ c₂ x y : K) (p : ℕ × ℕ) : K :=
  (ascPochhammer K (p.1 + p.2)).eval a * (ascPochhammer K p.1).eval b₁ *
      (ascPochhammer K p.2).eval b₂ /
    ((ascPochhammer K p.1).eval c₁ * (ascPochhammer K p.2).eval c₂ *
      (p.1 ! : K) * (p.2 ! : K)) * x ^ p.1 * y ^ p.2

/-- Appell's second hypergeometric function `F₂(a, b₁, b₂; c₁, c₂; x, y)` over a topological field
`K`, defined as the double sum `∑' p : ℕ × ℕ, appellF2Term a b₁ b₂ c₁ c₂ x y p`. -/
def appellF2 {K : Type*} [Field K] [TopologicalSpace K] (a b₁ b₂ c₁ c₂ x y : K) : K :=
  ∑' p : ℕ × ℕ, appellF2Term a b₁ b₂ c₁ c₂ x y p

/-- Definitional unfolding lemma for `appellF2Term`. -/
theorem appellF2Term_def {K : Type*} [Field K] (a b₁ b₂ c₁ c₂ x y : K) (p : ℕ × ℕ) :
    appellF2Term a b₁ b₂ c₁ c₂ x y p =
      (ascPochhammer K (p.1 + p.2)).eval a * (ascPochhammer K p.1).eval b₁ *
          (ascPochhammer K p.2).eval b₂ /
        ((ascPochhammer K p.1).eval c₁ * (ascPochhammer K p.2).eval c₂ *
          (p.1 ! : K) * (p.2 ! : K)) * x ^ p.1 * y ^ p.2 := by
  rfl

/-- Definitional unfolding lemma for `appellF2`. -/
theorem appellF2_def {K : Type*} [Field K] [TopologicalSpace K] (a b₁ b₂ c₁ c₂ x y : K) :
    appellF2 a b₁ b₂ c₁ c₂ x y = ∑' p : ℕ × ℕ, appellF2Term a b₁ b₂ c₁ c₂ x y p := by
  rfl

/-- The `(0, 0)`-th term of `appellF2Term` equals `1`. -/
@[simp, grind =]
theorem appellF2Term_zero_zero {K : Type*} [Field K] (a b₁ b₂ c₁ c₂ x y : K) :
    appellF2Term a b₁ b₂ c₁ c₂ x y (0, 0) = 1 := by
  simp [appellF2Term_def]

/-- Evaluation of `appellF2Term` along `x = 0`. -/
theorem appellF2Term_zero_left {K : Type*} [Field K] (a b₁ b₂ c₁ c₂ y : K) (m n : ℕ) :
    appellF2Term a b₁ b₂ c₁ c₂ 0 y (m, n) =
      if m = 0 then ordinaryHypergeometricCoefficient a b₂ c₂ n * y ^ n else 0 := by
  rw [appellF2Term_def]
  rcases m with _ | m
  · simp only [↓reduceIte, zero_add, ascPochhammer_zero, Polynomial.eval_one, mul_one,
      Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, ordinaryHypergeometricCoefficient]
    ring
  · simp

/-- Evaluation of `appellF2Term` along `y = 0`. -/
theorem appellF2Term_zero_right {K : Type*} [Field K] (a b₁ b₂ c₁ c₂ x : K) (m n : ℕ) :
    appellF2Term a b₁ b₂ c₁ c₂ x 0 (m, n) =
      if n = 0 then ordinaryHypergeometricCoefficient a b₁ c₁ m * x ^ m else 0 := by
  rw [appellF2Term_def]
  rcases n with _ | n
  · simp only [↓reduceIte, add_zero, ascPochhammer_zero, Polynomial.eval_one, mul_one,
      Nat.factorial_zero, Nat.cast_one, pow_zero, ordinaryHypergeometricCoefficient]
    ring
  · simp

/-- Specialization of `appellF2` at `x = 0` to `ordinaryHypergeometric a b₂ c₂ y`. -/
theorem appellF2_zero_left {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (a b₁ b₂ c₁ c₂ y : K) :
    appellF2 a b₁ b₂ c₁ c₂ 0 y = ordinaryHypergeometric a b₂ c₂ y := by
  rw [appellF2_def, ordinaryHypergeometric_eq_tsum]
  refine (Eq.trans ?_ (Function.Injective.tsum_eq (g := fun n : ℕ ↦ ((0, n) : ℕ × ℕ))
    (fun m n h ↦ (Prod.mk.inj h).2) ?_)).symm
  · refine tsum_congr fun n ↦ ?_
    rw [appellF2Term_zero_left, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul]
  · rintro ⟨m, n⟩ hp
    by_cases hm : m = 0
    · exact ⟨n, by simp [hm]⟩
    · exfalso
      apply hp
      rw [appellF2Term_zero_left, ite_eq_right_iff]
      exact fun h ↦ absurd h hm

/-- Specialization of `appellF2` at `y = 0` to `ordinaryHypergeometric a b₁ c₁ x`. -/
theorem appellF2_zero_right {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (a b₁ b₂ c₁ c₂ x : K) :
    appellF2 a b₁ b₂ c₁ c₂ x 0 = ordinaryHypergeometric a b₁ c₁ x := by
  rw [appellF2_def, ordinaryHypergeometric_eq_tsum]
  refine (Eq.trans ?_ (Function.Injective.tsum_eq (g := fun m : ℕ ↦ ((m, 0) : ℕ × ℕ))
    (fun m n h ↦ (Prod.mk.inj h).1) ?_)).symm
  · refine tsum_congr fun m ↦ ?_
    rw [appellF2Term_zero_right, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul]
  · rintro ⟨m, n⟩ hp
    by_cases hn : n = 0
    · exact ⟨m, by simp [hn]⟩
    · exfalso
      apply hp
      rw [appellF2Term_zero_right, ite_eq_right_iff]
      exact fun h ↦ absurd h hn

/-- Specialization of `appellF2` at `(0, 0)` equals `1`. -/
@[simp, grind =]
theorem appellF2_zero_zero {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (a b₁ b₂ c₁ c₂ : K) :
    appellF2 a b₁ b₂ c₁ c₂ 0 0 = 1 := by
  rw [appellF2_zero_left, ordinaryHypergeometric_zero]

/-- Simultaneous parameter and variable exchange symmetry for `appellF2`. -/
theorem appellF2_symm {K : Type*} [Field K] [TopologicalSpace K] (a b₁ b₂ c₁ c₂ x y : K) :
    appellF2 a b₁ b₂ c₁ c₂ x y = appellF2 a b₂ b₁ c₂ c₁ y x := by
  rw [appellF2_def, appellF2_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [appellF2Term_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    add_comm p.2 p.1]
  ring

/-- Compatibility of `appellF2` with the coercion from `ℝ` to `ℂ`. -/
theorem ofReal_appellF2 (a b₁ b₂ c₁ c₂ x y : ℝ) :
    ((appellF2 a b₁ b₂ c₁ c₂ x y : ℝ) : ℂ) =
      appellF2 (a : ℂ) (b₁ : ℂ) (b₂ : ℂ) (c₁ : ℂ) (c₂ : ℂ) (x : ℂ) (y : ℂ) := by
  rw [appellF2_def, appellF2_def, Complex.ofReal_tsum]
  refine tsum_congr fun p ↦ ?_
  simp only [appellF2Term_def, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast]
  simp_rw [ofReal_eval_ascPochhammer]

end Basic

/-! ### 2. Absolute Convergence on `‖x‖ + ‖y‖ < 1` -/
section Convergence

/-- Absolute summability of `appellF2Term` on the domain `‖x‖ + ‖y‖ < 1` over `[RCLike 𝕂]`. -/
theorem summable_norm_appellF2Term {𝕂 : Type*} [RCLike 𝕂] (a b₁ b₂ c₁ c₂ : 𝕂)
    {x y : 𝕂} (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖appellF2Term a b₁ b₂ c₁ c₂ x y p‖) := by
  obtain ⟨r₁, hr₁_def⟩ : ∃ r : ℝ, r = (‖x‖ + ‖y‖ + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂_def⟩ : ∃ r : ℝ, r = (r₁ + 1) / 2 := ⟨_, rfl⟩
  have hr₁_pos : 0 < r₁ := by linarith [norm_nonneg x, norm_nonneg y]
  have hxy_lt : ‖x‖ + ‖y‖ < r₁ := by linarith
  have hr₁_lt : r₁ < r₂ := by linarith
  have hr₂_lt : r₂ < 1 := by linarith
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt
  have hq_pos : 0 < r₁ / r₂ := div_pos hr₁_pos hr₂_pos
  have hq_lt : r₁ / r₂ < 1 := (div_lt_one hr₂_pos).mpr hr₁_lt
  obtain ⟨C₀, _, hbound₀⟩ := exists_bound_add_one_pow_mul_pow (Nat.ceil ‖a‖) hq_pos hq_lt
  obtain ⟨C₁, _, hbound₁⟩ := exists_bound_norm_ascPochhammer_div b₁ c₁ hr₂_pos hr₂_lt
  obtain ⟨C₂, _, hbound₂⟩ := exists_bound_norm_ascPochhammer_div b₂ c₂ hr₂_pos hr₂_lt
  have hterm_le : ∀ p : ℕ × ℕ, ‖appellF2Term a b₁ b₂ c₁ c₂ x y p‖ ≤
      (C₀ * C₁ * C₂) *
        (((p.1 + p.2).choose p.1 : ℝ) * (‖x‖ / r₁) ^ p.1 * (‖y‖ / r₁) ^ p.2) := by
    intro p
    have hsplit : appellF2Term a b₁ b₂ c₁ c₂ x y p =
        ((ascPochhammer 𝕂 (p.1 + p.2)).eval a / ((p.1 ! : 𝕂) * (p.2 ! : 𝕂))) *
          ((ascPochhammer 𝕂 p.1).eval b₁ / (ascPochhammer 𝕂 p.1).eval c₁) *
          ((ascPochhammer 𝕂 p.2).eval b₂ / (ascPochhammer 𝕂 p.2).eval c₂) *
          x ^ p.1 * y ^ p.2 := by
      rw [appellF2Term_def]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have hm_pos : (0 : ℝ) < (p.1 ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p.1)
    have hn_pos : (0 : ℝ) < (p.2 ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p.2)
    have hchoose : ((p.1 + p.2)! : ℝ) / ((p.1 ! : ℝ) * (p.2 ! : ℝ)) =
        ((p.1 + p.2).choose p.1 : ℝ) := by
      have hnat : (p.1 + p.2).choose p.1 * p.1 ! * p.2 ! = (p.1 + p.2)! := by
        simpa only [Nat.add_sub_cancel_left] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p.1 p.2)
      have hreal : ((p.1 + p.2).choose p.1 : ℝ) * (p.1 ! : ℝ) * (p.2 ! : ℝ) =
          ((p.1 + p.2)! : ℝ) := by
        exact_mod_cast hnat
      rw [← hreal]
      field_simp [hm_pos.ne', hn_pos.ne']
    have ha_bound : ‖(ascPochhammer 𝕂 (p.1 + p.2)).eval a‖ / ((p.1 ! : ℝ) * (p.2 ! : ℝ)) ≤
        ((p.1 + p.2).choose p.1 : ℝ) * (C₀ * (r₂ / r₁) ^ (p.1 + p.2)) := by
      have ha0 := norm_ascPochhammer_le_factorial_mul_pow a (p.1 + p.2)
      have hC₀_le : (((p.1 + p.2 : ℕ) : ℝ) + 1) ^ Nat.ceil ‖a‖ ≤
          C₀ * (r₂ / r₁) ^ (p.1 + p.2) := by
        have hq_pow_pos : 0 < (r₁ / r₂) ^ (p.1 + p.2) := pow_pos hq_pos _
        rw [show (r₂ / r₁) ^ (p.1 + p.2) = ((r₁ / r₂) ^ (p.1 + p.2))⁻¹ by
          rw [← inv_pow, inv_div]]
        exact (le_div_iff₀ hq_pow_pos).mpr (hbound₀ (p.1 + p.2))
      calc
        ‖(ascPochhammer 𝕂 (p.1 + p.2)).eval a‖ / ((p.1 ! : ℝ) * (p.2 ! : ℝ))
            ≤ (((p.1 + p.2)! : ℝ) * (((p.1 + p.2 : ℕ) : ℝ) + 1) ^ Nat.ceil ‖a‖) /
                ((p.1 ! : ℝ) * (p.2 ! : ℝ)) :=
              div_le_div_of_nonneg_right ha0 (mul_pos hm_pos hn_pos).le
        _ = (((p.1 + p.2)! : ℝ) / ((p.1 ! : ℝ) * (p.2 ! : ℝ))) *
              (((p.1 + p.2 : ℕ) : ℝ) + 1) ^ Nat.ceil ‖a‖ := by ring
        _ ≤ ((p.1 + p.2).choose p.1 : ℝ) * (C₀ * (r₂ / r₁) ^ (p.1 + p.2)) := by
            rw [hchoose]
            exact mul_le_mul_of_nonneg_left hC₀_le (Nat.cast_nonneg _)
    rw [hsplit, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_mul,
      norm_pow, norm_pow, RCLike.norm_natCast, RCLike.norm_natCast]
    have h1 := hbound₁ p.1
    have h2 := hbound₂ p.2
    have hmul : (‖(ascPochhammer 𝕂 (p.1 + p.2)).eval a‖ / ((p.1 ! : ℝ) * (p.2 ! : ℝ))) *
          ‖(ascPochhammer 𝕂 p.1).eval b₁ / (ascPochhammer 𝕂 p.1).eval c₁‖ *
          ‖(ascPochhammer 𝕂 p.2).eval b₂ / (ascPochhammer 𝕂 p.2).eval c₂‖ *
          ‖x‖ ^ p.1 * ‖y‖ ^ p.2 ≤
        (((p.1 + p.2).choose p.1 : ℝ) * (C₀ * (r₂ / r₁) ^ (p.1 + p.2))) *
          (C₁ * r₂⁻¹ ^ p.1) * (C₂ * r₂⁻¹ ^ p.2) * ‖x‖ ^ p.1 * ‖y‖ ^ p.2 := by
      gcongr
    refine hmul.trans_eq ?_
    rw [pow_add, div_pow, div_pow, div_pow, div_pow, inv_pow, inv_pow]
    have hr₁_ne : r₁ ≠ 0 := hr₁_pos.ne'
    have hr₂_ne : r₂ ≠ 0 := hr₂_pos.ne'
    field_simp [hr₁_ne, hr₂_ne]
  refine Summable.of_nonneg_of_le (fun p ↦ norm_nonneg _) hterm_le ?_
  exact (summable_choose_mul_pow_mul_pow (div_nonneg (norm_nonneg x) hr₁_pos.le)
    (div_nonneg (norm_nonneg y) hr₁_pos.le)
    (by rw [← add_div, div_lt_one hr₁_pos]; exact hxy_lt)).mul_left (C₀ * C₁ * C₂)

/-- Summability of `appellF2Term` on `‖x‖ + ‖y‖ < 1` over `[RCLike 𝕂]`. -/
theorem summable_appellF2Term {𝕂 : Type*} [RCLike 𝕂] (a b₁ b₂ c₁ c₂ : 𝕂)
    {x y : 𝕂} (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (appellF2Term a b₁ b₂ c₁ c₂ x y) :=
  (summable_norm_appellF2Term a b₁ b₂ c₁ c₂ hxy).of_norm

end Convergence

/-! ### 3. Iterated `₂F₁` Reductions and Polynomial Truncation -/
section Reductions

/-- Iterated `₂F₁` series reduction of `appellF2` assuming summability of `appellF2Term` and
`‖x‖ < 1`. -/
theorem appellF2_eq_tsum_ordinaryHypergeometric_of_summable {𝕂 : Type*} [RCLike 𝕂]
    (a b₁ b₂ c₁ c₂ : 𝕂) {x y : 𝕂} (hs : Summable (appellF2Term a b₁ b₂ c₁ c₂ x y))
    (hx : ‖x‖ < 1) :
    appellF2 a b₁ b₂ c₁ c₂ x y =
      ∑' n : ℕ, ((ascPochhammer 𝕂 n).eval a * (ascPochhammer 𝕂 n).eval b₂ /
        ((ascPochhammer 𝕂 n).eval c₂ * (n ! : 𝕂)) * y ^ n) *
        ordinaryHypergeometric (a + n) b₁ c₁ x := by
  have hs' : Summable (fun q : ℕ × ℕ ↦ appellF2Term a b₁ b₂ c₁ c₂ x y (q.2, q.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs
  rw [appellF2_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  dsimp only [Equiv.prodComm_apply, Prod.swap]
  rw [hs'.tsum_prod]
  refine tsum_congr fun n ↦ ?_
  dsimp only
  rw [← ((hasSum_ordinaryHypergeometric (a + n) b₁ c₁ hx).mul_left
    ((ascPochhammer 𝕂 n).eval a * (ascPochhammer 𝕂 n).eval b₂ /
      ((ascPochhammer 𝕂 n).eval c₂ * (n ! : 𝕂)) * y ^ n)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [appellF2Term_def, add_comm m n, ascPochhammer_eval_add_nat n m a]
  simp only [ordinaryHypergeometricCoefficient, div_eq_mul_inv, mul_inv]
  ring

/-- Iterated `₂F₁` series reduction of `appellF2` on `‖x‖ + ‖y‖ < 1`, summing over the second
index outside and `ordinaryHypergeometric (a + n) b₁ c₁ x` inside. -/
theorem appellF2_eq_tsum_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂]
    (a b₁ b₂ c₁ c₂ : 𝕂) {x y : 𝕂} (hxy : ‖x‖ + ‖y‖ < 1) :
    appellF2 a b₁ b₂ c₁ c₂ x y =
      ∑' n : ℕ, ((ascPochhammer 𝕂 n).eval a * (ascPochhammer 𝕂 n).eval b₂ /
        ((ascPochhammer 𝕂 n).eval c₂ * (n ! : 𝕂)) * y ^ n) *
        ordinaryHypergeometric (a + n) b₁ c₁ x :=
  appellF2_eq_tsum_ordinaryHypergeometric_of_summable a b₁ b₂ c₁ c₂
    (summable_appellF2Term a b₁ b₂ c₁ c₂ hxy)
    (lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg y)) hxy)

/-- Symmetric iterated `₂F₁` series reduction of `appellF2` on `‖x‖ + ‖y‖ < 1`, summing over the
first index outside and `ordinaryHypergeometric (a + m) b₂ c₂ y` inside. -/
theorem appellF2_eq_tsum_ordinaryHypergeometric_left {𝕂 : Type*} [RCLike 𝕂]
    (a b₁ b₂ c₁ c₂ : 𝕂) {x y : 𝕂} (hxy : ‖x‖ + ‖y‖ < 1) :
    appellF2 a b₁ b₂ c₁ c₂ x y =
      ∑' m : ℕ, ((ascPochhammer 𝕂 m).eval a * (ascPochhammer 𝕂 m).eval b₁ /
        ((ascPochhammer 𝕂 m).eval c₁ * (m ! : 𝕂)) * x ^ m) *
        ordinaryHypergeometric (a + m) b₂ c₂ y := by
  rw [appellF2_symm]
  exact appellF2_eq_tsum_ordinaryHypergeometric a b₂ b₁ c₂ c₁ (by simpa [add_comm] using hxy)

/-- Vanishing of `appellF2Term (-(M : K))` outside
`Finset.range (M + 1) ×ˢ Finset.range (M + 1)`. -/
theorem appellF2Term_neg_natCast_eq_zero {K : Type*} [Field K] (M : ℕ)
    (b₁ b₂ c₁ c₂ x y : K) {p : ℕ × ℕ}
    (hp : p ∉ Finset.range (M + 1) ×ˢ Finset.range (M + 1)) :
    appellF2Term (-(M : K)) b₁ b₂ c₁ c₂ x y p = 0 := by
  have hM : M < p.1 + p.2 := by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
    omega
  simp [appellF2Term_def, ascPochhammer_eval_neg_natCast_of_lt hM]

/-- Polynomial truncation of `appellF2` when `a = -(M : K)` (`M : ℕ`), reducing the double series
to a finite sum over `Finset.range (M + 1) ×ˢ Finset.range (M + 1)`. -/
theorem appellF2_polynomial_left {K : Type*} [Field K] [TopologicalSpace K] (M : ℕ)
    (b₁ b₂ c₁ c₂ x y : K) :
    appellF2 (-(M : K)) b₁ b₂ c₁ c₂ x y =
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        appellF2Term (-(M : K)) b₁ b₂ c₁ c₂ x y p := by
  rw [appellF2_def]
  exact tsum_eq_sum fun p hp ↦ appellF2Term_neg_natCast_eq_zero M b₁ b₂ c₁ c₂ x y hp

/-- Vanishing of `appellF2Term a (-(M : K)) (-(N : K))` outside
`Finset.range (M + 1) ×ˢ Finset.range (N + 1)`. -/
theorem appellF2Term_neg_natCast_right_eq_zero {K : Type*} [Field K] (a : K) (M N : ℕ)
    (c₁ c₂ x y : K) {p : ℕ × ℕ}
    (hp : p ∉ Finset.range (M + 1) ×ˢ Finset.range (N + 1)) :
    appellF2Term a (-(M : K)) (-(N : K)) c₁ c₂ x y p = 0 := by
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
  rcases hp with hM | hN
  · have hlt : M < p.1 := by omega
    simp [appellF2Term_def, ascPochhammer_eval_neg_natCast_of_lt hlt]
  · have hlt : N < p.2 := by omega
    simp [appellF2Term_def, ascPochhammer_eval_neg_natCast_of_lt hlt]

/-- Polynomial truncation of `appellF2` when `b₁ = -(M : K)` and `b₂ = -(N : K)` (`M, N : ℕ`),
reducing the double series to a finite sum over `Finset.range (M + 1) ×ˢ Finset.range (N + 1)`. -/
theorem appellF2_polynomial_right {K : Type*} [Field K] [TopologicalSpace K] (a : K) (M N : ℕ)
    (c₁ c₂ x y : K) :
    appellF2 a (-(M : K)) (-(N : K)) c₁ c₂ x y =
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (N + 1),
        appellF2Term a (-(M : K)) (-(N : K)) c₁ c₂ x y p := by
  rw [appellF2_def]
  exact tsum_eq_sum fun p hp ↦ appellF2Term_neg_natCast_right_eq_zero a M N c₁ c₂ x y hp

/-- Closed-form degree-1 polynomial evaluation `F₂(-1, b₁, b₂; c₁, c₂; x, y)`. -/
theorem appellF2_neg_one {K : Type*} [Field K] [TopologicalSpace K] (b₁ b₂ c₁ c₂ x y : K) :
    appellF2 (-1 : K) b₁ b₂ c₁ c₂ x y = 1 - b₁ / c₁ * x - b₂ / c₂ * y := by
  have h := appellF2_polynomial_left 1 b₁ b₂ c₁ c₂ x y
  have h2 : (ascPochhammer K (1 + 1)).eval (-1 : K) = 0 := by
    simpa only [Nat.cast_one] using
      ascPochhammer_eval_neg_natCast_of_lt (R := K) (k := 1) (by omega)
  rw [Nat.cast_one] at h
  rw [h, Finset.sum_product]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, appellF2Term_def,
    h2, zero_mul, zero_div, add_zero, ascPochhammer_one, Polynomial.eval_X,
    ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, pow_zero, pow_one, mul_one, one_mul]
  ring

end Reductions

end Hypergeometric

end
