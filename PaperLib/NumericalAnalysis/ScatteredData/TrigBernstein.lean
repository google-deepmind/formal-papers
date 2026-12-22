module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Lagrange

/-!
# Chebyshev Extremal Growth and Trigonometric Bernstein Inequalities

This module establishes the univariate polynomial and real trigonometric polynomial approximation
inequalities underlying explicit multivariate polynomial norming bounds on axis-aligned hypercubes
(Rivlin 1990; Bernstein 1912; Borwein and Erdélyi 1995):

1. **Chebyshev algebraic representation, monotonicity, derivative bound, and extremal growth
   (`Polynomial.Chebyshev`)**: the radical identity
   $T_n(x) = \frac{1}{2}((x + \sqrt{x^2 - 1})^n + (x - \sqrt{x^2 - 1})^n)$ on $[1, \infty)$, the
   bound $T_n(x) \le (2 x)^n$, monotonicity on $[1, \infty)$, the derivative-radical inequality
   $T_n'(z)\sqrt{z^2 - 1} \le n\,T_n(z)$ for $z > 1$, and the extremal growth inequality
   $|P(t)| \le T_\ell(|t| / \theta)\,\sup_{|s| \le \theta} |P(s)|$ for $|t| \ge \theta > 0$.
2. **Real trigonometric polynomials, zero counting, cosine comparison, and Bernstein's inequality
   (`RadialBasis`)**: `RadialBasis.IsTrigPolyDegLe`, algebraic closure, period zero counting,
   cosine comparison at global maxima, and Bernstein's derivative and Lipschitz inequalities.

## Main declarations

* `Polynomial.Chebyshev.eval_T_real_eq_half_pow_add_pow`,
  `Polynomial.Chebyshev.eval_T_real_le_two_mul_pow`,
  `Polynomial.Chebyshev.monotoneOn_eval_T_real_Ici_one`,
  `Polynomial.Chebyshev.eval_derivative_T_real_mul_sqrt_le`,
  `Polynomial.Chebyshev.abs_eval_le_eval_T_real_div`.
* `RadialBasis.IsTrigPolyDegLe`, `RadialBasis.isTrigPolyDegLe_def`,
  `RadialBasis.isTrigPolyDegLe_iff`, `RadialBasis.IsTrigPolyDegLe.mono`,
  `RadialBasis.isTrigPolyDegLe_const`, `RadialBasis.isTrigPolyDegLe_cos`,
  `RadialBasis.isTrigPolyDegLe_sin`, `RadialBasis.IsTrigPolyDegLe.add`,
  `RadialBasis.IsTrigPolyDegLe.neg`, `RadialBasis.IsTrigPolyDegLe.sub`,
  `RadialBasis.IsTrigPolyDegLe.const_mul`, `RadialBasis.IsTrigPolyDegLe.comp_add_right`,
  `RadialBasis.IsTrigPolyDegLe.comp_neg`, `RadialBasis.IsTrigPolyDegLe.mul`,
  `RadialBasis.IsTrigPolyDegLe.pow`, `RadialBasis.IsTrigPolyDegLe.differentiable`,
  `RadialBasis.IsTrigPolyDegLe.continuous`, `RadialBasis.isTrigPolyDegLe_deriv`,
  `RadialBasis.IsTrigPolyDegLe.eq_zero_of_card_zeros_gt`,
  `RadialBasis.IsTrigPolyDegLe.cos_mul_le_of_eq_max`,
  `RadialBasis.IsTrigPolyDegLe.abs_deriv_le`, `RadialBasis.IsTrigPolyDegLe.abs_sub_le`.

## References

* Chris. J. Oates, Toni Karvonen, Aretha L. Teckentrup, Marina Strocchi, Steven A. Niederer,
  *Probabilistic Richardson Extrapolation*, arXiv:2401.07562 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Set Function Filter

/-! ### 1. Chebyshev Algebraic Identity and Univariate Extremal Growth -/

namespace Polynomial.Chebyshev

/-- Explicit radical formula for `T_n(x)` on `[1, ∞)` (Rivlin 1990). -/
theorem eval_T_real_eq_half_pow_add_pow (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (T ℝ n).eval x =
      ((x + Real.sqrt (x ^ 2 - 1)) ^ n + (x - Real.sqrt (x ^ 2 - 1)) ^ n) / 2 := by
  have hsq : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp
    · simp
    · have h0 := ih k (by omega); have h1 := ih (k + 1) (by omega)
      set s := Real.sqrt (x ^ 2 - 1)
      have hmul : (x + s) * (x - s) = 1 := by nlinarith [hsq]
      have hrec : (T ℝ ((k + 2 : ℕ) : ℤ)).eval x =
          2 * x * (T ℝ ((k + 1 : ℕ) : ℤ)).eval x - (T ℝ (k : ℤ)).eval x := by
        rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega,
          show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]; simp [T_add_two]
      have hstep : (x + s) ^ (k + 2) + (x - s) ^ (k + 2) =
          2 * x * ((x + s) ^ (k + 1) + (x - s) ^ (k + 1)) -
            ((x + s) * (x - s)) * ((x + s) ^ k + (x - s) ^ k) := by ring
      rw [hrec, h1, h0]; rw [hmul, one_mul] at hstep; linarith

/-- Exponential upper bound `(T ℝ n).eval x ≤ (2 * x) ^ n` for `1 ≤ x`. -/
theorem eval_T_real_le_two_mul_pow (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (T ℝ n).eval x ≤ (2 * x) ^ n := by
  rw [eval_T_real_eq_half_pow_add_pow n hx]
  set s := Real.sqrt (x ^ 2 - 1)
  have hs_le : s ≤ x := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ x)]; exact Real.sqrt_le_sqrt (by linarith)
  linarith [Real.sqrt_nonneg (x ^ 2 - 1),
    pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]) (by linarith : x + s ≤ 2 * x) n,
    pow_le_pow_left₀ (by linarith) (by linarith [Real.sqrt_nonneg (x ^ 2 - 1)] : x - s ≤ 2 * x) n]

/-- Monotonicity of `x ↦ (T ℝ n).eval x` on `[1, ∞)`. -/
theorem monotoneOn_eval_T_real_Ici_one (n : ℕ) :
    MonotoneOn (fun x : ℝ ↦ (T ℝ n).eval x) (Set.Ici 1) := by
  intro x₁ hx₁ x₂ hx₂ hle; change (T ℝ n).eval x₁ ≤ (T ℝ n).eval x₂
  rw [← Real.cosh_arcosh hx₁, ← Real.cosh_arcosh hx₂, T_real_cosh, T_real_cosh]
  have hu₁ := Real.arcosh_nonneg hx₁
  have hu₂ := (Real.arcosh_le_arcosh (lt_of_lt_of_le zero_lt_one hx₁)
    (lt_of_lt_of_le zero_lt_one hx₂)).mpr hle
  refine Real.cosh_le_cosh.mpr ?_
  rw [Int.cast_natCast, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hu₁),
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hu₁.trans hu₂))]
  exact mul_le_mul_of_nonneg_left hu₂ (Nat.cast_nonneg n)

/-- Derivative-radical bound `(Polynomial.derivative (T ℝ n)).eval z * √(z^2 - 1) ≤ n * T_n(z)`
for `1 < z`. -/
theorem eval_derivative_T_real_mul_sqrt_le (n : ℕ) {z : ℝ} (hz : 1 < z) :
    (Polynomial.derivative (T ℝ n)).eval z * Real.sqrt (z ^ 2 - 1) ≤
      (n : ℝ) * (T ℝ n).eval z := by
  obtain ⟨θ, hcosh, hsinh⟩ : ∃ θ : ℝ, Real.cosh θ = z ∧ Real.sinh θ = Real.sqrt (z ^ 2 - 1) :=
    ⟨Real.arcosh z, Real.cosh_arcosh hz.le, Real.sinh_arcosh hz.le⟩
  rw [T_derivative_eq_U, Polynomial.eval_mul, Polynomial.eval_intCast, Int.cast_natCast,
    mul_assoc, ← hsinh, ← hcosh, U_real_cosh, T_real_cosh, Int.cast_sub, Int.cast_natCast,
    Int.cast_one, sub_add_cancel]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-((n : ℝ) * θ))]

/-- **Chebyshev Extremal Growth Bound** (Rivlin 1990): if `P.natDegree ≤ ℓ` and `|P(s)| ≤ B` on
`[-θ, θ]` (`0 < θ`), then `|P(t)| ≤ T_ℓ(|t| / θ) * B` for all `θ ≤ |t|`. -/
theorem abs_eval_le_eval_T_real_div {ℓ : ℕ} {P : Polynomial ℝ} (hP : P.natDegree ≤ ℓ)
    {θ t B : ℝ} (hθ : 0 < θ) (ht : θ ≤ |t|)
    (hB : ∀ s ∈ Set.Icc (-θ) θ, |P.eval s| ≤ B) :
    |P.eval t| ≤ (T ℝ ℓ).eval (|t| / θ) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg (P.eval 0)).trans (hB 0 ⟨by linarith, by linarith⟩)
  set x := |t| / θ; have hx1 : 1 ≤ x := (one_le_div hθ).mpr ht
  have hTx_pos : 0 < (T ℝ ℓ).eval x := lt_of_lt_of_le zero_lt_one (one_le_eval_T_real ℓ hx1)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set M := B + ε / (T ℝ ℓ).eval x
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos hB0 (div_pos hε hTx_pos)
  set c : ℝ := if 0 ≤ t then θ else -θ
  have hc_abs : |c| = θ := by dsimp [c]; split_ifs <;> simp [abs_of_pos hθ]
  have hcx : c * x = t := by
    dsimp [c, x]; split_ifs with ht0
    · rw [abs_of_nonneg ht0, mul_div_cancel₀ _ hθ.ne']
    · rw [abs_of_neg (lt_of_not_ge ht0)]; field_simp [hθ.ne']
  let Q : Polynomial ℝ := Polynomial.C M⁻¹ * P.comp (Polynomial.C c * Polynomial.X)
  have hQ_deg : Q.degree ≤ (ℓ : WithBot ℕ) := Polynomial.degree_le_of_natDegree_le <|
    (Polynomial.natDegree_mul_le).trans <| by
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_comp]
      exact (Nat.mul_le_mul hP ((Polynomial.natDegree_mul_le).trans (by simp))).trans_eq
        (Nat.mul_one ℓ)
  have hQ_bnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |Q.eval u| ≤ 1 := fun u hu ↦ by
    have hcu : c * u ∈ Set.Icc (-θ) θ := abs_le.mp <| by
      rw [abs_mul, hc_abs]; simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hu) hθ.le
    rw [show Q.eval u = M⁻¹ * P.eval (c * u) by simp [Q, Polynomial.eval_comp],
      abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
    exact (inv_mul_le_one₀ hM_pos).mpr
      ((hB _ hcu).trans (le_add_of_nonneg_right (div_pos hε hTx_pos).le))
  have hQ_pos := eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hx1 hQ_deg hQ_bnd
  have hQ_neg := eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hx1
    (by simpa using hQ_deg : (-Q).degree ≤ (ℓ : WithBot ℕ)) (fun u hu ↦ by simpa using hQ_bnd u hu)
  simp only [Function.iterate_zero, id_eq, Polynomial.eval_neg] at hQ_pos hQ_neg
  have hQ_abs : |Q.eval x| ≤ (T ℝ ℓ).eval x := abs_le.mpr ⟨by linarith, hQ_pos⟩
  rw [show Q.eval x = M⁻¹ * P.eval t by simp [Q, Polynomial.eval_comp, hcx],
    abs_mul, abs_of_pos (inv_pos.mpr hM_pos), inv_mul_le_iff₀ hM_pos] at hQ_abs
  calc |P.eval t| ≤ M * (T ℝ ℓ).eval x := hQ_abs
    _ = (T ℝ ℓ).eval x * B + ε := by dsimp [M]; field_simp [hTx_pos.ne']

end Polynomial.Chebyshev

/-! ### 2. Real Trigonometric Polynomials, Zero Counting, and Bernstein's Inequality -/

namespace RadialBasis

/-- Real trigonometric polynomials of degree at most `N`. -/
def IsTrigPolyDegLe (N : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ a b : Fin (N + 1) → ℝ, ∀ φ : ℝ,
    f φ = ∑ k : Fin (N + 1), (a k * Real.cos ((k : ℝ) * φ) + b k * Real.sin ((k : ℝ) * φ))

/-- Definitional unfolding of `RadialBasis.IsTrigPolyDegLe`. -/
theorem isTrigPolyDegLe_def (N : ℕ) (f : ℝ → ℝ) :
    IsTrigPolyDegLe N f ↔ ∃ a b : Fin (N + 1) → ℝ, ∀ φ : ℝ,
      f φ = ∑ k : Fin (N + 1), (a k * Real.cos ((k : ℝ) * φ) + b k * Real.sin ((k : ℝ) * φ)) :=
  Iff.rfl

@[simp, grind =]
theorem isTrigPolyDegLe_iff {N : ℕ} {f : ℝ → ℝ} :
    IsTrigPolyDegLe N f ↔ ∃ a b : Fin (N + 1) → ℝ, ∀ φ : ℝ,
      f φ = ∑ k : Fin (N + 1), (a k * Real.cos ((k : ℝ) * φ) + b k * Real.sin ((k : ℝ) * φ)) :=
  Iff.rfl

/-- Degree monotonicity for `RadialBasis.IsTrigPolyDegLe`. -/
theorem IsTrigPolyDegLe.mono {M N : ℕ} (hMN : M ≤ N) {f : ℝ → ℝ}
    (hf : IsTrigPolyDegLe M f) : IsTrigPolyDegLe N f := by
  obtain ⟨a, b, hfab⟩ := hf
  refine ⟨fun k ↦ if hk : k.val < M + 1 then a ⟨k.val, hk⟩ else 0,
    fun k ↦ if hk : k.val < M + 1 then b ⟨k.val, hk⟩ else 0, fun φ ↦ ?_⟩
  rw [hfab φ]; symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (N + 1) ↦ k.val < M + 1)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ ¬k.val < M + 1),
      ((if hk : k.val < M + 1 then a ⟨k.val, hk⟩ else 0) * Real.cos ((k : ℝ) * φ) +
       (if hk : k.val < M + 1 then b ⟨k.val, hk⟩ else 0) * Real.sin ((k : ℝ) * φ)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
  rw [hzero, add_zero]
  exact Finset.sum_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    (fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2])

/-- Constant functions are trigonometric polynomials of degree `0`. -/
theorem isTrigPolyDegLe_const (c : ℝ) : IsTrigPolyDegLe 0 (fun _ ↦ c) :=
  ⟨fun _ ↦ c, fun _ ↦ 0, fun _ ↦ by simp⟩

private lemma isTrigPolyDegLe_cos_nat {N k : ℕ} (hk : k ≤ N) :
    IsTrigPolyDegLe N (fun φ ↦ Real.cos ((k : ℝ) * φ)) := by
  classical
  let k₀ : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  refine ⟨Pi.single k₀ 1, 0, fun φ ↦ ?_⟩
  rw [Fintype.sum_eq_single k₀] <;> [simp [k₀]; (intro j hj; simp [Pi.single_eq_of_ne hj])]

private lemma isTrigPolyDegLe_sin_nat {N k : ℕ} (hk : k ≤ N) :
    IsTrigPolyDegLe N (fun φ ↦ Real.sin ((k : ℝ) * φ)) := by
  classical
  let k₀ : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  refine ⟨0, Pi.single k₀ 1, fun φ ↦ ?_⟩
  rw [Fintype.sum_eq_single k₀] <;> [simp [k₀]; (intro j hj; simp [Pi.single_eq_of_ne hj])]

/-- `Real.cos` is a trigonometric polynomial of degree at most `1`. -/
theorem isTrigPolyDegLe_cos : IsTrigPolyDegLe 1 Real.cos := by
  simpa using isTrigPolyDegLe_cos_nat (le_rfl : 1 ≤ 1)

/-- `Real.sin` is a trigonometric polynomial of degree at most `1`. -/
theorem isTrigPolyDegLe_sin : IsTrigPolyDegLe 1 Real.sin := by
  simpa using isTrigPolyDegLe_sin_nat (le_rfl : 1 ≤ 1)

/-- Pointwise sum of trigonometric polynomials of degree at most `N`. -/
theorem IsTrigPolyDegLe.add {N : ℕ} {f g : ℝ → ℝ}
    (hf : IsTrigPolyDegLe N f) (hg : IsTrigPolyDegLe N g) :
    IsTrigPolyDegLe N (fun φ ↦ f φ + g φ) := by
  obtain ⟨af, bf, hf'⟩ := hf; obtain ⟨ag, bg, hg'⟩ := hg
  refine ⟨af + ag, bf + bg, fun φ ↦ ?_⟩
  dsimp only; rw [hf' φ, hg' φ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.add_apply]; ring

/-- Scalar multiple of a trigonometric polynomial of degree at most `N`. -/
theorem IsTrigPolyDegLe.const_mul {N : ℕ} {f : ℝ → ℝ}
    (hf : IsTrigPolyDegLe N f) (c : ℝ) : IsTrigPolyDegLe N (fun φ ↦ c * f φ) := by
  obtain ⟨a, b, hf'⟩ := hf
  refine ⟨fun k ↦ c * a k, fun k ↦ c * b k, fun φ ↦ ?_⟩
  dsimp only; rw [hf' φ, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Pointwise negation of a trigonometric polynomial of degree at most `N`. -/
theorem IsTrigPolyDegLe.neg {N : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyDegLe N f) :
    IsTrigPolyDegLe N (fun φ ↦ -f φ) := by simpa using hf.const_mul (-1)

/-- Pointwise difference of trigonometric polynomials of degree at most `N`. -/
theorem IsTrigPolyDegLe.sub {N : ℕ} {f g : ℝ → ℝ}
    (hf : IsTrigPolyDegLe N f) (hg : IsTrigPolyDegLe N g) :
    IsTrigPolyDegLe N (fun φ ↦ f φ - g φ) := by simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Translation invariance of `RadialBasis.IsTrigPolyDegLe`. -/
theorem IsTrigPolyDegLe.comp_add_right {N : ℕ} {f : ℝ → ℝ}
    (hf : IsTrigPolyDegLe N f) (c : ℝ) : IsTrigPolyDegLe N (fun φ ↦ f (φ + c)) := by
  obtain ⟨a, b, hf'⟩ := hf
  refine ⟨fun k ↦ a k * Real.cos ((k : ℝ) * c) + b k * Real.sin ((k : ℝ) * c),
    fun k ↦ -a k * Real.sin ((k : ℝ) * c) + b k * Real.cos ((k : ℝ) * c), fun φ ↦ ?_⟩
  dsimp only; rw [hf' (φ + c)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_add, Real.cos_add, Real.sin_add]; ring

/-- Reflection invariance of `RadialBasis.IsTrigPolyDegLe`. -/
theorem IsTrigPolyDegLe.comp_neg {N : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyDegLe N f) :
    IsTrigPolyDegLe N (fun φ ↦ f (-φ)) := by
  obtain ⟨a, b, hf'⟩ := hf
  refine ⟨a, fun k ↦ -b k, fun φ ↦ ?_⟩
  dsimp only; rw [hf' (-φ)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_neg, Real.cos_neg, Real.sin_neg]; ring

private lemma isTrigPolyDegLe_sum {ι : Type*} (s : Finset ι) {N : ℕ} {F : ι → ℝ → ℝ}
    (hF : ∀ i ∈ s, IsTrigPolyDegLe N (F i)) : IsTrigPolyDegLe N (fun φ ↦ ∑ i ∈ s, F i φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isTrigPolyDegLe_const 0).mono (Nat.zero_le N)
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma isTrigPolyDegLe_cos_sin_int {N : ℕ} (m : ℤ) (hm : m.natAbs ≤ N) :
    IsTrigPolyDegLe N (fun φ ↦ Real.cos ((m : ℝ) * φ)) ∧
      IsTrigPolyDegLe N (fun φ ↦ Real.sin ((m : ℝ) * φ)) := by
  rcases Int.natAbs_eq m with h | h
  · have hc : (m : ℝ) = ((m.natAbs : ℕ) : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h
    simp_rw [hc]; exact ⟨isTrigPolyDegLe_cos_nat hm, isTrigPolyDegLe_sin_nat hm⟩
  · have hc : (m : ℝ) = -((m.natAbs : ℕ) : ℝ) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h
    simp_rw [hc, neg_mul, Real.cos_neg, Real.sin_neg]
    exact ⟨isTrigPolyDegLe_cos_nat hm, (isTrigPolyDegLe_sin_nat hm).neg⟩

/-- Product of trigonometric polynomials of degrees at most `M` and `N` has degree `≤ M + N`. -/
theorem IsTrigPolyDegLe.mul {M N : ℕ} {f g : ℝ → ℝ}
    (hf : IsTrigPolyDegLe M f) (hg : IsTrigPolyDegLe N g) :
    IsTrigPolyDegLe (M + N) (fun φ ↦ f φ * g φ) := by
  obtain ⟨af, bf, hf'⟩ := hf; obtain ⟨ag, bg, hg'⟩ := hg
  let d : Fin (M + 1) → Fin (N + 1) → ℤ := fun j k ↦ (j.val : ℤ) - (k.val : ℤ)
  have hexpand : (fun φ ↦ f φ * g φ) = fun φ ↦
      ∑ j : Fin (M + 1), ∑ k : Fin (N + 1),
        ((af j * ag k / 2) *
            (Real.cos (((j.val + k.val : ℕ) : ℝ) * φ) + Real.cos ((d j k : ℝ) * φ)) +
         (af j * bg k / 2) *
            (Real.sin (((j.val + k.val : ℕ) : ℝ) * φ) - Real.sin ((d j k : ℝ) * φ)) +
         (bf j * ag k / 2) *
            (Real.sin (((j.val + k.val : ℕ) : ℝ) * φ) + Real.sin ((d j k : ℝ) * φ)) +
         (bf j * bg k / 2) *
            (Real.cos ((d j k : ℝ) * φ) - Real.cos (((j.val + k.val : ℕ) : ℝ) * φ))) := by
    ext φ; rw [hf' φ, hg' φ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp : ((j.val + k.val : ℕ) : ℝ) * φ = (j : ℝ) * φ + (k : ℝ) * φ := by push_cast; ring
    have hm : (d j k : ℝ) * φ = (j : ℝ) * φ - (k : ℝ) * φ := by dsimp [d]; push_cast; ring
    rw [hp, hm, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
  rw [hexpand]
  refine isTrigPolyDegLe_sum Finset.univ fun j _ ↦ isTrigPolyDegLe_sum Finset.univ fun k _ ↦ ?_
  have hc_p := isTrigPolyDegLe_cos_nat (N := M + N) (k := j.val + k.val) (by omega)
  have hs_p := isTrigPolyDegLe_sin_nat (N := M + N) (k := j.val + k.val) (by omega)
  obtain ⟨hc_m, hs_m⟩ := isTrigPolyDegLe_cos_sin_int (N := M + N) (d j k) (by dsimp [d]; omega)
  exact (((hc_p.add hc_m).const_mul _).add ((hs_p.sub hs_m).const_mul _)).add
    ((hs_p.add hs_m).const_mul _) |>.add ((hc_m.sub hc_p).const_mul _)

/-- Pointwise `m`-th power of a trigonometric polynomial of degree at most `N`. -/
theorem IsTrigPolyDegLe.pow {N : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyDegLe N f) (m : ℕ) :
    IsTrigPolyDegLe (m * N) (fun φ ↦ f φ ^ m) := by
  induction m with
  | zero => simpa using isTrigPolyDegLe_const 1
  | succ m ih => simp_rw [pow_succ, Nat.succ_mul]; exact ih.mul hf

private lemma hasDerivAt_of_trig_sum {N : ℕ} (a b : Fin (N + 1) → ℝ) (φ : ℝ) :
    HasDerivAt
      (fun ψ ↦ ∑ k : Fin (N + 1), (a k * Real.cos ((k : ℝ) * ψ) + b k * Real.sin ((k : ℝ) * ψ)))
      (∑ k : Fin (N + 1),
        (((k : ℝ) * b k) * Real.cos ((k : ℝ) * φ) + (-(k : ℝ) * a k) * Real.sin ((k : ℝ) * φ)))
      φ := by
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hlin : HasDerivAt (fun ψ ↦ (k : ℝ) * ψ) (k : ℝ) φ := by
    simpa using (hasDerivAt_id φ).const_mul (k : ℝ)
  convert ((hlin.cos).const_mul (a k)).add ((hlin.sin).const_mul (b k)) using 1; ring

/-- Every trigonometric polynomial is differentiable on `ℝ`. -/
theorem IsTrigPolyDegLe.differentiable {N : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyDegLe N f) :
    Differentiable ℝ f := by
  obtain ⟨a, b, hf'⟩ := hf; rw [funext hf']
  exact fun φ ↦ (hasDerivAt_of_trig_sum a b φ).differentiableAt

/-- Every trigonometric polynomial is continuous on `ℝ`. -/
theorem IsTrigPolyDegLe.continuous {N : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyDegLe N f) :
    Continuous f := hf.differentiable.continuous

/-- The derivative of a trigonometric polynomial of degree at most `N` has degree at most `N`. -/
theorem isTrigPolyDegLe_deriv {N : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyDegLe N f) :
    IsTrigPolyDegLe N (deriv f) := by
  obtain ⟨a, b, hf'⟩ := hf
  refine ⟨fun k ↦ (k : ℝ) * b k, fun k ↦ -(k : ℝ) * a k, fun φ ↦ ?_⟩
  rw [funext hf']; exact (hasDerivAt_of_trig_sum a b φ).deriv

private lemma injOn_exp_mul_I_Ico (c : ℝ) :
    Set.InjOn (fun φ : ℝ ↦ Complex.exp ((φ : ℂ) * Complex.I)) (Set.Ico c (c + 2 * Real.pi)) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hexp
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hm_re : φ₁ = φ₂ + (m : ℝ) * (2 * Real.pi) := by
    have : (φ₁ : ℂ) = (φ₂ : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ)) :=
      mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hm)
    exact_mod_cast this
  have h1r : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith [hφ₁.2, hφ₂.1]) (by positivity)
  have h2r : (-1 : ℝ) < (m : ℝ) :=
    lt_of_mul_lt_mul_right (by linarith [hφ₁.1, hφ₂.2]) (by positivity)
  have h1 : m < 1 := by exact_mod_cast h1r
  have h2 : -1 < m := by exact_mod_cast h2r
  have hm0 : m = 0 := by omega
  simpa [hm0] using hm_re

/-- **Period Zero-Counting Theorem for Trigonometric Polynomials** (Borwein and Erdélyi 1995):
any real trigonometric polynomial of degree at most `N` with strictly more than `2 * N` distinct
zeros in `[c, c + 2π)` is identically zero. -/
theorem IsTrigPolyDegLe.eq_zero_of_card_zeros_gt {N : ℕ} {f : ℝ → ℝ}
    (hf : IsTrigPolyDegLe N f) {c : ℝ} {S : Finset ℝ}
    (hS_sub : ∀ φ ∈ S, φ ∈ Set.Ico c (c + 2 * Real.pi))
    (hS_zero : ∀ φ ∈ S, f φ = 0) (hcard : 2 * N < S.card) : f = 0 := by
  classical
  obtain ⟨a, b, hf'⟩ := hf
  let z : ℝ → ℂ := fun φ ↦ Complex.exp ((φ : ℂ) * Complex.I)
  let R : Polynomial ℂ :=
    ∑ k : Fin (N + 1),
      (Polynomial.C ((a k : ℂ) / 2 + (b k : ℂ) / (2 * Complex.I)) * Polynomial.X ^ (N + k.val) +
       Polynomial.C ((a k : ℂ) / 2 - (b k : ℂ) / (2 * Complex.I)) * Polynomial.X ^ (N - k.val))
  have hR_deg : R.natDegree ≤ 2 * N :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)))
  have hR_eval : ∀ φ : ℝ, R.eval (z φ) = z φ ^ N * (f φ : ℂ) := fun φ ↦ by
    rw [hf' φ, Complex.ofReal_sum, Finset.mul_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set k₀ : ℕ := k.val; set w : ℂ := (((k₀ : ℝ) * φ : ℝ) : ℂ)
    have hzk : z φ ^ k₀ = Complex.exp (w * Complex.I) := by
      dsimp [z, w]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    have hzk_inv : (z φ ^ k₀)⁻¹ = Complex.exp (-w * Complex.I) := by
      rw [hzk, ← Complex.exp_neg, neg_mul]
    have hN_sub : z φ ^ (N - k₀) = z φ ^ N * (z φ ^ k₀)⁻¹ := by
      rw [← mul_inv_cancel_right₀ (pow_ne_zero k₀ (Complex.exp_ne_zero _)) (z φ ^ (N - k₀)),
        ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp k.isLt)]
    have hcos : (Real.cos ((k₀ : ℝ) * φ) : ℂ) = (z φ ^ k₀ + (z φ ^ k₀)⁻¹) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, show (((k₀ : ℝ) * φ : ℝ) : ℂ) = w from rfl,
        ← hzk, ← hzk_inv]
    have hsin : (Real.sin ((k₀ : ℝ) * φ) : ℂ) = (z φ ^ k₀ - (z φ ^ k₀)⁻¹) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin, show (((k₀ : ℝ) * φ : ℝ) : ℂ) = w from rfl,
        ← hzk, ← hzk_inv]
      field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_add, Complex.ofReal_mul]
    rw [pow_add, hN_sub, hcos, hsin]; field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]; ring
  have hcard_img : (R.degree : WithBot ℕ) < ((S.image z).card : WithBot ℕ) := by
    rw [Finset.card_image_of_injOn ((injOn_exp_mul_I_Ico c).mono fun φ hφ ↦ hS_sub φ hφ)]
    exact (Polynomial.degree_le_of_natDegree_le hR_deg).trans_lt (by exact_mod_cast hcard)
  have hR_zero : R = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero _ hcard_img <| by
    intro w hw; obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hw
    rw [hR_eval φ, hS_zero φ hφ, Complex.ofReal_zero, mul_zero]
  ext φ
  have h0 : z φ ^ N * (f φ : ℂ) = 0 := by rw [← hR_eval φ, hR_zero, Polynomial.eval_zero]
  exact Complex.ofReal_eq_zero.mp <|
    (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))

private lemma exists_zero_Ioo_of_mul_neg {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ}
    (hab : a < b) (hmul : g a * g b < 0) : ∃ z ∈ Set.Ioo a b, g z = 0 := by
  rcases lt_trichotomy (g a) 0 with hga | hga0 | hga
  · exact intermediate_value_Ioo hab.le hg.continuousOn ⟨hga, pos_of_mul_neg_right hmul hga.le⟩
  · exfalso; rw [hga0, zero_mul] at hmul; exact lt_irrefl 0 hmul
  · exact intermediate_value_Ioo' hab.le hg.continuousOn ⟨neg_of_mul_neg_right hmul hga.le, hga⟩

private lemma false_of_three_zeros_and_alternating_grid {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg : IsTrigPolyDegLe N g) {c z₁ z₂ z₃ : ℝ}
    (hz0 : c < z₁) (hz12 : z₁ < z₂) (hz23 : z₂ < z₃) (hz3 : z₃ < c + Real.pi / (N : ℝ))
    (hgz1 : g z₁ = 0) (hgz2 : g z₂ = 0) (hgz3 : g z₃ = 0)
    (halt : ∀ k : ℕ, 1 ≤ k → k < 2 * N →
      g (c + (k : ℝ) * (Real.pi / (N : ℝ))) *
        g (c + ((k + 1 : ℕ) : ℝ) * (Real.pi / (N : ℝ))) < 0) : False := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set h := Real.pi / (N : ℝ); have hh_pos : 0 < h := div_pos Real.pi_pos hN_pos
  have hg_ne_zero : g (c + h) ≠ 0 := fun h0 ↦ by
    have hm := halt 1 le_rfl (by omega)
    rw [Nat.cast_one, one_mul, h0, zero_mul] at hm; exact lt_irrefl 0 hm
  have hex_w : ∀ j : Fin (2 * N - 1),
      ∃ w ∈ Set.Ioo (c + ((j.val + 1 : ℕ) : ℝ) * h) (c + ((j.val + 2 : ℕ) : ℝ) * h), g w = 0 :=
    fun j ↦ exists_zero_Ioo_of_mul_neg hg.continuous
      (by have : ((j.val + 1 : ℕ) : ℝ) < ((j.val + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
          nlinarith) (halt (j.val + 1) (by omega) (by omega))
  choose w hw_mem hw_zero using hex_w
  have hw_mono : StrictMono w := fun i j hij ↦ by
    have hle : ((i.val + 2 : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i.val + 2 ≤ j.val + 1)
    exact (hw_mem i).2.trans_le ((show c + ((i.val + 2 : ℕ) : ℝ) * h ≤
      c + ((j.val + 1 : ℕ) : ℝ) * h by nlinarith).trans (hw_mem j).1.le)
  have hw_gt : ∀ j : Fin (2 * N - 1), c + h < w j := fun j ↦ by
    have h1 : (1 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.val + 1)
    exact (show c + h ≤ c + ((j.val + 1 : ℕ) : ℝ) * h by nlinarith).trans_lt (hw_mem j).1
  have hw_lt : ∀ j : Fin (2 * N - 1), w j < c + 2 * Real.pi := fun j ↦ by
    have hcast : ((j.val + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (by omega : j.val + 2 ≤ 2 * N)
    have h2Nh : 2 * (N : ℝ) * h = 2 * Real.pi := by dsimp [h]; field_simp [hN_pos.ne']
    exact (hw_mem j).2.trans_le (by nlinarith)
  let W : Finset ℝ := Finset.univ.image w
  have hz3_nm : z₃ ∉ W := fun hm ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hm; linarith [hw_gt j, hz3]
  have hz2_nm : z₂ ∉ insert z₃ W := by
    rw [Finset.mem_insert, not_or]; refine ⟨by linarith, fun hm ↦ ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hm; linarith [hw_gt j, hz23, hz3]
  have hz1_nm : z₁ ∉ insert z₂ (insert z₃ W) := by
    rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
    refine ⟨by linarith, ⟨by linarith, fun hm ↦ ?_⟩⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hm; linarith [hw_gt j, hz12, hz23, hz3]
  let S : Finset ℝ := insert z₁ (insert z₂ (insert z₃ W))
  have hS_card : 2 * N < S.card := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hz1_nm, Finset.card_insert_of_notMem hz2_nm,
      Finset.card_insert_of_notMem hz3_nm, Finset.card_image_of_injective _ hw_mono.injective,
      Finset.card_fin]; omega
  have h2pi_gt : h < 2 * Real.pi :=
    (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_one (by exact_mod_cast hN)).trans_lt
      (by linarith [Real.pi_pos])
  have hS_sub : ∀ φ ∈ S, φ ∈ Set.Ico c (c + 2 * Real.pi) := fun φ hφ ↦ by
    simp only [S, W, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hφ
    rcases hφ with rfl | rfl | rfl | ⟨j, rfl⟩
    · exact ⟨hz0.le, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith [hw_gt j], hw_lt j⟩
  have hS_zero : ∀ φ ∈ S, g φ = 0 := fun φ hφ ↦ by
    simp only [S, W, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hφ
    rcases hφ with rfl | rfl | rfl | ⟨j, rfl⟩
    · exact hgz1
    · exact hgz2
    · exact hgz3
    · exact hw_zero j
  exact hg_ne_zero (congrFun (hg.eq_zero_of_card_zeros_gt hS_sub hS_zero hS_card) (c + h))

private lemma negOnePow_mul_cos_grid_pos {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} {M r : ℝ}
    (hf_bnd : ∀ ψ, |f ψ| ≤ M) (hM_pos : 0 < M) (hr_nonneg : 0 ≤ r) (hr_lt : r < 1)
    (β : ℝ) (k : ℕ) :
    0 < (-1 : ℝ) ^ k * (M * Real.cos ((N : ℝ) * ((β + (k : ℝ) * (Real.pi / (N : ℝ))) - β)) -
        r * f (β + (k : ℝ) * (Real.pi / (N : ℝ)))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set ψ := β + (k : ℝ) * (Real.pi / (N : ℝ))
  have hcos_k : Real.cos ((N : ℝ) * (ψ - β)) = (-1 : ℝ) ^ k := by
    rw [show (N : ℝ) * (ψ - β) = (k : ℝ) * Real.pi by dsimp [ψ]; field_simp [hN_pos.ne']; ring,
      Real.cos_nat_mul_pi]
  have hle : (-1 : ℝ) ^ k * f ψ ≤ M :=
    (abs_le.mp (by rw [abs_mul, abs_neg_one_pow, one_mul]; exact hf_bnd ψ)).2
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [hcos_k]; nlinarith

private lemma mul_cos_grid_succ_neg {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} {M r : ℝ}
    (hf_bnd : ∀ ψ, |f ψ| ≤ M) (hM_pos : 0 < M) (hr_nonneg : 0 ≤ r) (hr_lt : r < 1)
    (β : ℝ) (k : ℕ) :
    (M * Real.cos ((N : ℝ) * ((β + (k : ℝ) * (Real.pi / (N : ℝ))) - β)) -
      r * f (β + (k : ℝ) * (Real.pi / (N : ℝ)))) *
    (M * Real.cos ((N : ℝ) * ((β + ((k + 1 : ℕ) : ℝ) * (Real.pi / (N : ℝ))) - β)) -
      r * f (β + ((k + 1 : ℕ) : ℝ) * (Real.pi / (N : ℝ)))) < 0 := by
  set a := M * Real.cos ((N : ℝ) * ((β + (k : ℝ) * (Real.pi / (N : ℝ))) - β)) -
    r * f (β + (k : ℝ) * (Real.pi / (N : ℝ)))
  set b := M * Real.cos ((N : ℝ) * ((β + ((k + 1 : ℕ) : ℝ) * (Real.pi / (N : ℝ))) - β)) -
    r * f (β + ((k + 1 : ℕ) : ℝ) * (Real.pi / (N : ℝ)))
  have hk1 := negOnePow_mul_cos_grid_pos hN hf_bnd hM_pos hr_nonneg hr_lt β k
  have hk2 := negOnePow_mul_cos_grid_pos hN hf_bnd hM_pos hr_nonneg hr_lt β (k + 1)
  have hk2' : (-1 : ℝ) ^ k * b < 0 := by
    change 0 < (-1 : ℝ) ^ (k + 1) * b at hk2; rw [pow_succ, mul_neg_one, neg_mul] at hk2; linarith
  have hprod := mul_neg_of_pos_of_neg hk1 hk2'
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hrew : ((-1 : ℝ) ^ k * a) * ((-1 : ℝ) ^ k * b) =
      ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (a * b) := by ring
  rw [hrew, hsq, one_mul] at hprod; exact hprod

/-- **Trigonometric Cosine Comparison at a Global Maximum**: if `f` has degree `≤ N` (`1 ≤ N`),
`∀ φ, |f φ| ≤ M`, and `f φ₀ = M`, then `M * cos (N * s) ≤ f (φ₀ + s)` for `|s| ≤ π / N`. -/
theorem IsTrigPolyDegLe.cos_mul_le_of_eq_max {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf : IsTrigPolyDegLe N f) {M φ₀ s : ℝ} (hM : ∀ φ, |f φ| ≤ M) (hmax : f φ₀ = M)
    (hs : |s| ≤ Real.pi / (N : ℝ)) : M * Real.cos ((N : ℝ) * s) ≤ f (φ₀ + s) := by
  have hM0 : 0 ≤ M := (abs_nonneg (f φ₀)).trans (hM φ₀)
  rcases hM0.eq_or_lt with rfl | hM_pos
  · simp [abs_nonpos_iff.mp (hM (φ₀ + s))]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let f₁ : ℝ → ℝ := fun ψ ↦ if 0 ≤ s then f (ψ + φ₀) else f (-ψ + φ₀)
  have hf₁ : IsTrigPolyDegLe N f₁ := by
    by_cases hs0 : 0 ≤ s
    · simpa [f₁, hs0] using hf.comp_add_right φ₀
    · simpa [f₁, hs0] using (hf.comp_add_right φ₀).comp_neg
  have hf₁_bnd : ∀ ψ, |f₁ ψ| ≤ M := fun ψ ↦ by dsimp [f₁]; split_ifs <;> exact hM _
  have hf₁_zero : f₁ 0 = M := by dsimp [f₁]; split_ifs <;> simp [hmax]
  set u := |s|
  have hf₁_u : f₁ u = f (φ₀ + s) := by
    dsimp [f₁, u]; split_ifs with hs0
    · rw [abs_of_nonneg hs0, add_comm]
    · rw [abs_of_neg (lt_of_not_ge hs0)]; ring_nf
  have hcos_u : Real.cos ((N : ℝ) * u) = Real.cos ((N : ℝ) * s) := by
    dsimp [u]; rcases le_or_gt 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0]
    · rw [abs_of_neg hs0, mul_neg, Real.cos_neg]
  rw [← hf₁_u, ← hcos_u]
  rcases (abs_nonneg s).eq_or_lt with hu0 | hu_pos
  · rw [show u = 0 from hu0.symm]; simp [hf₁_zero]
  rcases hs.eq_or_lt with hu_top | hu_lt
  · change M * Real.cos ((N : ℝ) * u) ≤ f₁ u
    rw [hu_top, mul_div_cancel₀ _ hN_pos.ne', Real.cos_pi, mul_neg_one]
    exact neg_le_of_abs_le (hf₁_bnd (Real.pi / (N : ℝ)))
  by_contra! hlt
  set gap₀ := M * Real.cos ((N : ℝ) * u) - f₁ u
  have hcont : ContinuousAt (fun δ : ℝ ↦ M * Real.cos ((N : ℝ) * (u + δ)) - f₁ u) 0 := by fun_prop
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.eventually_nhds_iff.mp <|
    (tendsto_order.mp hcont.tendsto).1 (gap₀ / 2) (by dsimp [gap₀]; simp; linarith)
  set δ := min (ε₀ / 2) (min (u / 2) ((Real.pi / (N : ℝ) - u) / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hε₀_pos) (lt_min (half_pos hu_pos) (by linarith))
  have huδ_lt : u + δ < Real.pi / (N : ℝ) := by
    have : δ ≤ (Real.pi / (N : ℝ) - u) / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
  set gap := M * Real.cos ((N : ℝ) * (u + δ)) - f₁ u
  have hgap_pos : 0 < gap := lt_trans (half_pos (sub_pos.mpr hlt)) <| hε₀ <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε₀_pos)
  have hNδ_lt_pi : (N : ℝ) * δ < Real.pi := by
    have : (u + δ) * (N : ℝ) < Real.pi := (lt_div_iff₀ hN_pos).mp huδ_lt
    nlinarith [mul_pos hN_pos hu_pos]
  have hcos_lt_one : Real.cos ((N : ℝ) * δ) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hNδ_lt_pi.le (mul_pos hN_pos hδ_pos)
  set r₀ := max (max 0 (Real.cos ((N : ℝ) * δ))) (1 - gap / (2 * M))
  have hr₀_lt_one : r₀ < 1 := max_lt (max_lt zero_lt_one hcos_lt_one)
    (sub_lt_self 1 (div_pos hgap_pos (by positivity)))
  set r := (r₀ + 1) / 2
  have hr_gt_r₀ : r₀ < r := by dsimp [r]; linarith
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt ((le_max_left 0 _).trans (le_max_left _ _)) hr_gt_r₀
  have hcos_lt_r : Real.cos ((N : ℝ) * δ) < r :=
    lt_of_le_of_lt ((le_max_right 0 _).trans (le_max_left _ _)) hr_gt_r₀
  have h1mr_lt : (1 - r) * M < gap := by
    have h1 : 1 - gap / (2 * M) < r := lt_of_le_of_lt (le_max_right _ _) hr_gt_r₀
    have h3 : (1 - r) * M < (gap / (2 * M)) * M := mul_lt_mul_of_pos_right (by linarith) hM_pos
    have h4 : (gap / (2 * M)) * M = gap / 2 := by field_simp [hM_pos.ne']
    linarith
  let g : ℝ → ℝ := fun φ ↦ M * Real.cos ((N : ℝ) * (φ - (-δ))) - r * f₁ φ
  have hg_trig : IsTrigPolyDegLe N g :=
    ((by simpa [sub_neg_eq_add] using (isTrigPolyDegLe_cos_nat (le_rfl : N ≤ N)).comp_add_right δ :
      IsTrigPolyDegLe N (fun φ ↦ Real.cos ((N : ℝ) * (φ - (-δ))))).const_mul M).sub
      (hf₁.const_mul r)
  have hg_negδ : 0 < g (-δ) := by
    simpa [g] using negOnePow_mul_cos_grid_pos hN hf₁_bnd hM_pos hr_pos.le hr_lt_one (-δ) 0
  have hg_zero : g 0 < 0 := by dsimp [g]; rw [sub_neg_eq_add, zero_add, hf₁_zero]; nlinarith
  have hg_u : 0 < g u := by
    dsimp [g]; rw [sub_neg_eq_add]; have := neg_le_of_abs_le (hf₁_bnd u); nlinarith
  have hg_one : g (-δ + Real.pi / (N : ℝ)) < 0 := by
    simpa [g] using negOnePow_mul_cos_grid_pos hN hf₁_bnd hM_pos hr_pos.le hr_lt_one (-δ) 1
  obtain ⟨z₁, hz₁, hgz₁⟩ := exists_zero_Ioo_of_mul_neg hg_trig.continuous (by linarith)
    (mul_neg_of_pos_of_neg hg_negδ hg_zero)
  obtain ⟨z₂, hz₂, hgz₂⟩ := exists_zero_Ioo_of_mul_neg hg_trig.continuous hu_pos
    (mul_neg_of_neg_of_pos hg_zero hg_u)
  obtain ⟨z₃, hz₃, hgz₃⟩ := exists_zero_Ioo_of_mul_neg hg_trig.continuous (by linarith)
    (mul_neg_of_pos_of_neg hg_u hg_one)
  exact false_of_three_zeros_and_alternating_grid hN hg_trig hz₁.1 (hz₁.2.trans hz₂.1)
    (hz₂.2.trans hz₃.1) hz₃.2 hgz₁ hgz₂ hgz₃ fun k _ _ ↦
      mul_cos_grid_succ_neg hN hf₁_bnd hM_pos hr_pos.le hr_lt_one (-δ) k

/-- **Trigonometric Bernstein Inequality** (Bernstein 1912; Borwein and Erdélyi 1995):
if `f` has degree `≤ N` and `∀ φ, |f φ| ≤ M`, then `|deriv f φ₀| ≤ N * M`. -/
theorem IsTrigPolyDegLe.abs_deriv_le {N : ℕ} {f : ℝ → ℝ}
    (hf : IsTrigPolyDegLe N f) {M : ℝ} (hM : ∀ φ, |f φ| ≤ M) (φ₀ : ℝ) :
    |deriv f φ₀| ≤ (N : ℝ) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos_nat
  · obtain ⟨a, b, hf'⟩ := hf
    have hconst : f = fun _ ↦ a 0 := funext fun ψ ↦ by rw [hf' ψ, Fin.sum_univ_one]; simp
    rw [hconst, deriv_const, abs_zero, Nat.cast_zero, zero_mul]
  rcases hM0.eq_or_lt with rfl | hM_pos
  · rw [show f = fun _ ↦ 0 from funext fun ψ ↦ abs_nonpos_iff.mp (hM ψ), deriv_const, abs_zero,
      mul_zero]
  have hN : 1 ≤ N := hN_pos_nat; have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let f₁ : ℝ → ℝ := fun ψ ↦ if 0 ≤ deriv f φ₀ then f (ψ + φ₀) else -f (ψ + φ₀)
  have hf₁ : IsTrigPolyDegLe N f₁ := by
    by_cases hd0 : 0 ≤ deriv f φ₀
    · simpa [f₁, hd0] using hf.comp_add_right φ₀
    · simpa [f₁, hd0] using (hf.comp_add_right φ₀).neg
  have hf₁_bnd : ∀ ψ, |f₁ ψ| ≤ M := fun ψ ↦ by dsimp only [f₁]; split_ifs <;> simp [hM]
  have hf₁_deriv : deriv f₁ 0 = |deriv f φ₀| := by
    have hshift : deriv (fun ψ ↦ f (ψ + φ₀)) 0 = deriv f φ₀ := by
      simpa using deriv_comp_add_const f φ₀ 0
    by_cases hd0 : 0 ≤ deriv f φ₀
    · rw [show f₁ = fun ψ ↦ f (ψ + φ₀) from funext fun ψ ↦ by simp [f₁, hd0], hshift,
        abs_of_nonneg hd0]
    · rw [show f₁ = -(fun ψ ↦ f (ψ + φ₀)) from funext fun ψ ↦ by simp [f₁, hd0], deriv.neg,
        hshift, abs_of_neg (lt_of_not_ge hd0)]
  rw [← hf₁_deriv]; by_contra! hgt
  have hd_pos : 0 < deriv f₁ 0 := lt_trans (mul_pos hN_pos hM_pos) hgt
  set r := ((N : ℝ) * M / deriv f₁ 0 + 1) / 2
  have hratio_lt : (N : ℝ) * M / deriv f₁ 0 < 1 := (div_lt_one hd_pos).mpr hgt
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  have hr_pos : 0 < r := by have := div_pos (mul_pos hN_pos hM_pos) hd_pos; dsimp [r]; linarith
  have hr_deriv : (N : ℝ) * M < r * deriv f₁ 0 := (div_lt_iff₀ hd_pos).mp (by dsimp [r]; linarith)
  set qval := r * f₁ 0 / M
  have hqval_abs : |qval| ≤ r := by
    dsimp [qval]; rw [abs_div, abs_mul, abs_of_pos hr_pos, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
    exact mul_le_mul_of_nonneg_left (hf₁_bnd 0) hr_pos.le
  have hqval_gt : -1 < qval := lt_of_lt_of_le (by linarith) (neg_le_of_abs_le hqval_abs)
  have hqval_lt : qval < 1 := (le_abs_self qval).trans_lt (hqval_abs.trans_lt hr_lt_one)
  set θ₀ := Real.arccos qval; set α := θ₀ / (N : ℝ)
  have hα_pos : 0 < α := div_pos (Real.arccos_pos.mpr hqval_lt) hN_pos
  have hα_lt : α < Real.pi / (N : ℝ) :=
    div_lt_div_of_pos_right (Real.arccos_lt_pi.mpr hqval_gt) hN_pos
  let h : ℝ → ℝ := fun φ ↦ M * Real.cos ((N : ℝ) * (φ - α)) - r * f₁ φ
  have hh_trig : IsTrigPolyDegLe N h := by
    have hcos_t : IsTrigPolyDegLe N (fun φ ↦ Real.cos ((N : ℝ) * (φ - α))) := by
      simpa [sub_eq_add_neg] using (isTrigPolyDegLe_cos_nat (le_rfl : N ≤ N)).comp_add_right (-α)
    exact (hcos_t.const_mul M).sub (hf₁.const_mul r)
  have hh_zero : h 0 = 0 := by
    dsimp [h, α]
    rw [zero_sub, mul_neg, mul_div_cancel₀ _ hN_pos.ne', Real.cos_neg,
      Real.cos_arccos hqval_gt.le hqval_lt.le]
    dsimp [qval]; field_simp [hM_pos.ne']; ring
  have hh_deriv : HasDerivAt h (M * (N : ℝ) * Real.sin θ₀ - r * deriv f₁ 0) 0 := by
    have hlin : HasDerivAt (fun φ ↦ (N : ℝ) * (φ - α)) (N : ℝ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).sub_const α).const_mul (N : ℝ)
    convert (hlin.cos.const_mul M).sub ((hf₁.differentiable 0).hasDerivAt.const_mul r) using 1
    rw [show (N : ℝ) * (0 - α) = -θ₀ by dsimp [α]; field_simp [hN_pos.ne']; ring, Real.sin_neg]
    ring
  have hL_neg : M * (N : ℝ) * Real.sin θ₀ - r * deriv f₁ 0 < 0 := by
    have := mul_le_mul_of_nonneg_left (Real.sin_le_one θ₀) (by positivity : 0 ≤ M * (N : ℝ))
    linarith
  set c := α - Real.pi / (N : ℝ); have hc_neg : c < 0 := sub_neg.mpr hα_lt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    (tendsto_order.mp hh_deriv.tendsto_slope_zero).2 0 hL_neg
  set ε := min (δ₀ / 2) (min (-c / 2) (α / 2))
  have hε_pos : 0 < ε := lt_min (half_pos hδ₀_pos)
    (lt_min (half_pos (neg_pos.mpr hc_neg)) (half_pos hα_pos))
  have hc_lt_negε : c < -ε := by
    have : ε ≤ -c / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hε_lt_α : ε < α :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hα_pos))
  have hε_lt_δ₀ : ε < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hh_pos_ε : h ε < 0 := by
    have hsl := hδ₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_δ₀)
      (Set.mem_compl_singleton_iff.mpr hε_pos.ne')
    rw [zero_add, hh_zero, sub_zero, smul_eq_mul, inv_mul_lt_iff₀ hε_pos, mul_zero] at hsl
    exact hsl
  have hh_neg_ε : 0 < h (-ε) := by
    have hsl := hδ₀ (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε_pos]; exact hε_lt_δ₀)
      (Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr hε_pos.ne'))
    rw [zero_add, hh_zero, sub_zero, smul_eq_mul] at hsl
    exact pos_of_mul_neg_right hsl (inv_nonpos.mpr (by linarith))
  have hh_c : h c < 0 := by
    have hcos_c : Real.cos ((N : ℝ) * (c - α)) = -1 := by
      rw [show (N : ℝ) * (c - α) = -Real.pi by dsimp [c]; field_simp [hN_pos.ne']; ring,
        Real.cos_neg, Real.cos_pi]
    have := neg_le_of_abs_le (hf₁_bnd c); dsimp [h]; rw [hcos_c]; nlinarith
  have hc1_eq : c + Real.pi / (N : ℝ) = α := by dsimp [c]; ring
  have hh_c1 : 0 < h (c + Real.pi / (N : ℝ)) := by
    rw [hc1_eq]
    simpa [h] using negOnePow_mul_cos_grid_pos hN hf₁_bnd hM_pos hr_pos.le hr_lt_one α 0
  obtain ⟨z₁, hz₁, hhz₁⟩ := exists_zero_Ioo_of_mul_neg hh_trig.continuous hc_lt_negε
    (mul_neg_of_neg_of_pos hh_c hh_neg_ε)
  obtain ⟨z₃, hz₃, hhz₃⟩ := exists_zero_Ioo_of_mul_neg hh_trig.continuous
    (by linarith : ε < c + Real.pi / (N : ℝ)) (mul_neg_of_neg_of_pos hh_pos_ε hh_c1)
  refine false_of_three_zeros_and_alternating_grid hN hh_trig hz₁.1
    (hz₁.2.trans (neg_lt_zero.mpr hε_pos)) (hε_pos.trans hz₃.1) hz₃.2 hhz₁ hh_zero hhz₃ ?_
  intro k hk1 _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [show c + ((m + 1 : ℕ) : ℝ) * (Real.pi / (N : ℝ)) = α + (m : ℝ) * (Real.pi / (N : ℝ)) by
      dsimp [c]; push_cast; ring,
    show c + ((m + 1 + 1 : ℕ) : ℝ) * (Real.pi / (N : ℝ)) =
      α + ((m + 1 : ℕ) : ℝ) * (Real.pi / (N : ℝ)) by dsimp [c]; push_cast; ring]
  exact mul_cos_grid_succ_neg hN hf₁_bnd hM_pos hr_pos.le hr_lt_one α m

/-- **Trigonometric Bernstein Lipschitz Bound**: `|f φ₁ - f φ₂| ≤ N * M * |φ₁ - φ₂|`. -/
theorem IsTrigPolyDegLe.abs_sub_le {N : ℕ} {f : ℝ → ℝ}
    (hf : IsTrigPolyDegLe N f) {M : ℝ} (hM : ∀ φ, |f φ| ≤ M) (φ₁ φ₂ : ℝ) :
    |f φ₁ - f φ₂| ≤ (N : ℝ) * M * |φ₁ - φ₂| := by
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun φ _ ↦ hf.differentiable φ)
      (fun φ _ ↦ by simpa [Real.norm_eq_abs] using hf.abs_deriv_le hM φ)
      (Set.mem_univ φ₂) (Set.mem_univ φ₁)

end RadialBasis
