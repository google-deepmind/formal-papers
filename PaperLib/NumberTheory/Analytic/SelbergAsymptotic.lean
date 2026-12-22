module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Selberg's Asymptotic Formula and Elementary Prime-Number Estimates

This module develops Selberg's second von Mangoldt function $\Lambda_2 = \mu * \log^2$, the
associated convolution weight $\vartheta(n) = (\Lambda * \Lambda)(n) / \log n$, and the
elementary summatory asymptotics for $\log n$, $\log(x/n)$, $(\log n)^2$, $(\log(x/n))^2$,
$\mu(n)/n$, $(\mu(n)/n)\log(x/n)$, $\Lambda(n)/n$ (Mertens' first theorem), $\Lambda_2(n)$
(Selberg's asymptotic formula), and $\Lambda(n) + \vartheta(n)$.

## Main declarations

- `ArithmeticFunction.selbergLambdaTwo`: Selberg's second von Mangoldt function
  $\Lambda_2 = \mu * \log^2$.
- `ArithmeticFunction.selbergLambdaTwo_def`, `ArithmeticFunction.selbergLambdaTwo_apply`:
  unfolding lemmas for `selbergLambdaTwo`.
- `ArithmeticFunction.selbergLambdaTwo_eq_vonMangoldt_mul_add`: the fundamental identity
  $\Lambda_2(n) = (\Lambda * \Lambda)(n) + \Lambda(n) \log n$.
- `ArithmeticFunction.selbergTheta`: the weighted convolution function
  $\vartheta(n) = (\Lambda * \Lambda)(n) / \log n$.
- `ArithmeticFunction.selbergTheta_def`, `ArithmeticFunction.selbergTheta_apply`,
  `ArithmeticFunction.selbergTheta_nonneg`, `ArithmeticFunction.selbergTheta_mul_log`:
  basic API for `selbergTheta`.
- `ArithmeticFunction.sum_Ioc_log_sub_isBigO`, `ArithmeticFunction.sum_Ioc_log_div_sub_isBigO`,
  `ArithmeticFunction.sum_Ioc_log_sq_sub_isBigO`,
  `ArithmeticFunction.sum_Ioc_log_div_sq_sub_isBigO`: elementary logarithmic summatory
  asymptotics.
- `ArithmeticFunction.sum_Ioc_moebius_div_isBigO`,
  `ArithmeticFunction.sum_Ioc_moebius_div_mul_log_div_isBigO`,
  `ArithmeticFunction.sum_Ioc_vonMangoldt_div_sub_log_isBigO`: Möbius and Mertens summatory
  bounds.
- `ArithmeticFunction.sum_Ioc_selbergLambdaTwo_sub_isBigO`: Selberg's asymptotic formula
  $\sum_{n \le x} \Lambda_2(n) = 2 x \log x + \mathcal{O}(x)$.
- `ArithmeticFunction.sum_Ioc_vonMangoldt_add_selbergTheta_sub_isBigO`: the consequence
  $\sum_{n \le x} (\Lambda(n) + \vartheta(n)) = 2 x + \mathcal{O}(x / \log x)$ via Abel
  summation.

## References

* Junda Pan, *An Elementary Proof of the Prime Number Theorem based on M\"obius Function*,
  arXiv:2302.12218 (2023) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter Finset MeasureTheory Set
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ArithmeticFunction

/-! ### Selberg's Second von Mangoldt Function and Convolution Weight -/

/-- Selberg's second von Mangoldt function $\Lambda_2 = \mu * \log^2$, defined as the Dirichlet
convolution of the Möbius function $\mu$ with the pointwise square $n \mapsto (\log n)^2$. -/
@[expose] noncomputable def selbergLambdaTwo : ArithmeticFunction ℝ :=
  μ * (log.pmul log)

/-- Unfolding identity for `ArithmeticFunction.selbergLambdaTwo`. -/
theorem selbergLambdaTwo_def : selbergLambdaTwo = μ * (log.pmul log) :=
  rfl

/-- Evaluation of `ArithmeticFunction.selbergLambdaTwo` at a natural number `n`. -/
@[simp]
theorem selbergLambdaTwo_apply (n : ℕ) : selbergLambdaTwo n = (μ * (log.pmul log)) n :=
  rfl

private lemma pmul_log_mul_add_mul_pmul_log (f g : ArithmeticFunction ℝ) (n : ℕ) :
    ((f.pmul log) * g + f * (g.pmul log)) n = ((f * g).pmul log) n := by
  by_cases hn : n = 0
  · simp [hn]
  simp only [add_apply, ArithmeticFunction.mul_apply, pmul_apply, log_apply,
    ← Finset.sum_add_distrib]
  have hsum : ∑ xy ∈ n.divisorsAntidiagonal,
      (f xy.1 * Real.log xy.1 * g xy.2 + f xy.1 * (g xy.2 * Real.log xy.2)) =
      ∑ xy ∈ n.divisorsAntidiagonal, f xy.1 * g xy.2 * Real.log n := by
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    rcases Nat.mem_divisorsAntidiagonal.mp hxy with ⟨hprod, _⟩
    have hx1 : (xy.1 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr fun h0 ↦ by simp [h0] at hprod; exact hn hprod.symm
    have hx2 : (xy.2 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr fun h0 ↦ by simp [h0] at hprod; exact hn hprod.symm
    have hlog : Real.log (xy.1 : ℝ) + Real.log (xy.2 : ℝ) = Real.log (n : ℝ) := by
      rw [← Real.log_mul hx1 hx2, ← Nat.cast_mul, hprod]
    calc f xy.1 * Real.log xy.1 * g xy.2 + f xy.1 * (g xy.2 * Real.log xy.2)
        = f xy.1 * g xy.2 * (Real.log (xy.1 : ℝ) + Real.log (xy.2 : ℝ)) := by ring
      _ = f xy.1 * g xy.2 * Real.log (n : ℝ) := by rw [hlog]
  rw [hsum, ← Finset.sum_mul]

/-- Selberg's identity $\Lambda_2(n) = (\Lambda * \Lambda)(n) + \Lambda(n)\log n$. -/
theorem selbergLambdaTwo_eq_vonMangoldt_mul_add (n : ℕ) :
    selbergLambdaTwo n = (Λ * Λ) n + Λ n * Real.log n := by
  have hzeta : (ζ : ArithmeticFunction ℝ).pmul log = log := by
    ext k; by_cases hk : k = 0 <;> simp [hk]
  have hid : (ArithmeticFunction.pmul Λ log) * (ζ : ArithmeticFunction ℝ) + Λ * log =
      log.pmul log := by
    ext k
    have h := pmul_log_mul_add_mul_pmul_log Λ (ζ : ArithmeticFunction ℝ) k
    rw [hzeta, vonMangoldt_mul_zeta] at h
    exact h
  have hconv : (μ : ArithmeticFunction ℝ) * (log.pmul log) =
      ArithmeticFunction.pmul Λ log + Λ * Λ := by
    calc (μ : ArithmeticFunction ℝ) * (log.pmul log)
        = (μ : ArithmeticFunction ℝ) *
            ((ArithmeticFunction.pmul Λ log) * (ζ : ArithmeticFunction ℝ) + Λ * log) := by
          rw [hid]
      _ = (ArithmeticFunction.pmul Λ log) *
            ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) +
            ((μ : ArithmeticFunction ℝ) * Λ) * log := by ring
      _ = ArithmeticFunction.pmul Λ log + Λ * Λ := by
          rw [coe_moebius_mul_coe_zeta, mul_one, mul_comm (μ : ArithmeticFunction ℝ) Λ,
            mul_assoc, moebius_mul_log_eq_vonMangoldt]
  rw [selbergLambdaTwo_apply, hconv, add_apply, pmul_apply, log_apply, add_comm]

/-- Selberg's weighted convolution function $\vartheta(n) = (\Lambda * \Lambda)(n) / \log n$. -/
@[expose] noncomputable def selbergTheta : ArithmeticFunction ℝ :=
  ⟨fun n ↦ (Λ * Λ) n / Real.log n, by simp⟩

/-- Unfolding identity for `ArithmeticFunction.selbergTheta`. -/
theorem selbergTheta_def : selbergTheta = ⟨fun n ↦ (Λ * Λ) n / Real.log n, by simp⟩ :=
  rfl

/-- Evaluation of `ArithmeticFunction.selbergTheta` at a natural number `n`. -/
@[simp]
theorem selbergTheta_apply (n : ℕ) : selbergTheta n = (Λ * Λ) n / Real.log n :=
  rfl

/-- Nonnegativity of `ArithmeticFunction.selbergTheta`. -/
theorem selbergTheta_nonneg (n : ℕ) : 0 ≤ selbergTheta n := by
  rw [selbergTheta_apply]
  refine div_nonneg ?_ (Real.log_natCast_nonneg n)
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

/-- Multiplying `ArithmeticFunction.selbergTheta n` by `Real.log n` recovers `(Λ * Λ) n`. -/
theorem selbergTheta_mul_log (n : ℕ) : selbergTheta n * Real.log n = (Λ * Λ) n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [ArithmeticFunction.mul_apply]
  rw [selbergTheta_apply, div_mul_cancel₀]
  refine Real.log_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr hn0, ?_, ?_⟩
  · exact_mod_cast hn1
  · norm_cast

/-! ### Elementary Logarithmic Summatory Asymptotics -/

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h
  linarith

private lemma sum_Ioc_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b : ℕ}
    (hab : a ≤ b) :
    (∑ k ∈ Finset.Ioc 0 a, f k) + (∑ k ∈ Finset.Ioc a b, f k) =
      ∑ k ∈ Finset.Ioc 0 b, f k := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le (le_refl a)),
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab]

private lemma sum_Ioc_mono_bounds {g G : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Set.Ici 1))
    (hG : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → ∫ t in a..b, g t = G b - G a)
    {N : ℕ} (hN : 1 ≤ N) :
    G (N : ℝ) - G 1 ≤ (∑ n ∈ Finset.Ioc 0 N, g n) - g 1 ∧
      ∑ n ∈ Finset.Ioc 0 N, g n ≤ G ((N : ℝ) + 1) - G 1 := by
  have hmono_Icc : ∀ a b : ℕ, 1 ≤ a → a ≤ b → MonotoneOn g (Set.Icc (a : ℝ) (b : ℝ)) :=
    fun a _ ha _ ↦ hg_mono.mono fun _ ht ↦ (by exact_mod_cast ha : (1 : ℝ) ≤ a).trans ht.1
  have hsum_shift : (∑ n ∈ Finset.Ico 1 N, g ↑(n + 1)) = (∑ n ∈ Finset.Ioc 0 N, g n) - g 1 := by
    have hsplit := sum_Ioc_split (fun k ↦ g k) hN
    have hIoc1 : Finset.Ioc 0 1 = {1} := by ext k; simp
    have hIoc2 : Finset.Ioc 1 N = Finset.Ico 2 (N + 1) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [← hsplit, hIoc1, Finset.sum_singleton, Nat.cast_one, add_sub_cancel_left, hIoc2,
      ← Finset.sum_Ico_add' (fun k : ℕ ↦ g (k : ℝ)) 1 N 1]
  have hlo : G (N : ℝ) - G 1 ≤ ∑ n ∈ Finset.Ico 1 N, g ↑(n + 1) := by
    have h1 := (hmono_Icc 1 N le_rfl hN).integral_le_sum_Ico hN
    rw [Nat.cast_one, hG 1 N le_rfl (by exact_mod_cast hN)] at h1
    exact h1
  have hhi : (∑ n ∈ Finset.Ico 1 (N + 1), g n) ≤ G ((N : ℝ) + 1) - G 1 := by
    have h1 := (hmono_Icc 1 (N + 1) le_rfl (by omega)).sum_le_integral_Ico (by omega : 1 ≤ N + 1)
    rw [Nat.cast_one, hG 1 ((N + 1 : ℕ) : ℝ) le_rfl (by exact_mod_cast (by omega : 1 ≤ N + 1)),
      Nat.cast_add, Nat.cast_one] at h1
    exact h1
  have hIco : Finset.Ioc 0 N = Finset.Ico 1 (N + 1) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [hIco]
  exact ⟨hlo.trans (by rw [hsum_shift, hIco]), hhi⟩

private lemma log_np1_sub_log_le {x : ℝ} (hx : 0 < x) {N : ℕ} (hN_le : (N : ℝ) ≤ x) :
    Real.log ((N : ℝ) + 1) - Real.log x ≤ 1 / x := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hN1 hx)
  rw [Real.log_div hN1.ne' hx.ne'] at h1
  have h2 : ((N : ℝ) + 1) / x - 1 ≤ 1 / x := by
    rw [div_sub_one hx.ne']; gcongr; linarith
  linarith

private lemma sum_Ioc_log_bounds {x : ℝ} (hx : 2 ≤ x) :
    x * Real.log x - x - Real.log x - 1 ≤ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n) ∧
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n) ≤ x * Real.log x - x + Real.log x + 3 := by
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmono_bds := sum_Ioc_mono_bounds (g := Real.log) (G := fun t ↦ t * Real.log t - t)
    (fun _ hs _ _ hst ↦ Real.log_le_log (by linarith [Set.mem_Ici.mp hs]) hst)
    (fun a b _ _ ↦ by rw [integral_log]; ring) (by omega : 1 ≤ N)
  simp only [Real.log_one, mul_zero, zero_sub, sub_zero, sub_neg_eq_add] at hmono_bds
  have hlog_upper := log_np1_sub_log_le (by linarith : 0 < x) hN_le
  have hlog_lower : Real.log x - 2 / x ≤ Real.log N := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < x) hN_pos)
    rw [Real.log_div (by linarith) hN_pos.ne'] at h1
    have h2 : x / N - 1 ≤ 2 / x := by
      rw [div_sub_one hN_pos.ne', div_le_div_iff₀ hN_pos (by linarith : (0 : ℝ) < x)]
      nlinarith
    linarith
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog_np1_nn : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlogN_le : Real.log N ≤ Real.log x := Real.log_le_log hN_pos hN_le
  refine ⟨?_, ?_⟩
  · have h1 : (x - 1) * Real.log N ≤ (N : ℝ) * Real.log N := by nlinarith
    have h2 : x * (Real.log x - 2 / x) ≤ x * Real.log N := by nlinarith
    have hx2 : x * (2 / x) = 2 := mul_div_cancel₀ 2 (by linarith)
    linarith [hmono_bds.1]
  · have h1 : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ≤ (x + 1) * (Real.log x + 1 / x) := by
      nlinarith
    have hx1 : (x + 1) * (1 / x) = 1 + 1 / x := by field_simp
    have h1x : 1 / x ≤ 1 := (div_le_one (by linarith : 0 < x)).mpr (by linarith)
    linarith [hmono_bds.2]

private lemma sum_Ioc_log_err_le {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n) - (x * Real.log x - x)| ≤ Real.log x + 3 := by
  by_cases hx2 : x < 2
  · have hfl : ⌊x⌋₊ = 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by exact_mod_cast hx, by exact_mod_cast hx2⟩
    have hIoc1 : Finset.Ioc 0 1 = {1} := by ext k; simp
    rw [hfl, hIoc1, Finset.sum_singleton, Nat.cast_one, Real.log_one]
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hlog_le : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  · push Not at hx2
    obtain ⟨hl, hu⟩ := sum_Ioc_log_bounds hx2
    rw [abs_le]
    constructor <;> linarith

/-- Elementary logarithmic summatory asymptotic:
$\sum_{1 \le n \le x} \log n = x \log x - x + \mathcal{O}(\log x)$. -/
theorem sum_Ioc_log_sub_isBigO :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n) - (x * Real.log x - x))
      =O[atTop] Real.log := by
  refine IsBigO.of_bound 7 ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have herr := sum_Ioc_log_err_le (by linarith : 1 ≤ x)
  have hlog : (1 : ℝ) / 2 ≤ Real.log x := half_le_log_two.trans (Real.log_le_log (by norm_num) hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log x)]
  linarith

/-- Elementary logarithmic quotient summatory asymptotic:
$\sum_{1 \le n \le x} \log(x/n) = x + \mathcal{O}(\log x)$. -/
theorem sum_Ioc_log_div_sub_isBigO :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x / n)) - x) =O[atTop] Real.log := by
  have hdiff : (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x / n)) - x) =ᶠ[atTop]
      fun x : ℝ ↦ ((⌊x⌋₊ : ℝ) - x) * Real.log x -
        ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n) - (x * Real.log x - x)) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hsum : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x / n)) =
        (⌊x⌋₊ : ℝ) * Real.log x - ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n := by
      have hterm : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x / n) = Real.log x - Real.log n := fun n hn ↦
        Real.log_div (by linarith) (Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hn).1.ne')
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc,
        Nat.sub_zero, nsmul_eq_mul]
    rw [hsum]; ring
  refine (IsBigO.sub ?_ sum_Ioc_log_sub_isBigO).congr' hdiff.symm EventuallyEq.rfl
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have habs : |(⌊x⌋₊ : ℝ) - x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x],
      by linarith [Nat.floor_le (by linarith : 0 ≤ x)]⟩
  rw [norm_mul, Real.norm_eq_abs]
  nlinarith [norm_nonneg (Real.log x)]

private lemma integral_log_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, Real.log t ^ 2) =
      (b * Real.log b ^ 2 - 2 * b * Real.log b + 2 * b) -
        (a * Real.log a ^ 2 - 2 * a * Real.log a + 2 * a) := by
  let F : ℝ → ℝ := fun t ↦ t * Real.log t ^ 2 - 2 * t * Real.log t + 2 * t
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t ht ↦ ?_) ?_
  · have ht_pos : 0 < t := by rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hlog := Real.hasDerivAt_log ht_pos.ne'
    have h1 := ((hasDerivAt_id t).mul (hlog.pow 2)).sub (((hasDerivAt_id t).const_mul 2).mul hlog)
    have h3 := h1.add ((hasDerivAt_id t).const_mul 2)
    have hd_eq : (1 * Real.log t ^ 2 + t * (2 * Real.log t ^ 1 * t⁻¹)) -
        (2 * 1 * Real.log t + 2 * t * t⁻¹) + 2 * 1 = Real.log t ^ 2 := by
      field_simp [ht_pos.ne']; ring
    exact hd_eq ▸ h3
  · refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have ht_pos : 0 < t := by rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    exact ((Real.differentiableAt_log ht_pos.ne').continuousAt.pow 2).continuousWithinAt

private lemma sum_Ioc_log_sq_bounds {x : ℝ} (hx : 2 ≤ x) :
    let F := fun t : ℝ ↦ t * Real.log t ^ 2 - 2 * t * Real.log t + 2 * t
    F x - Real.log x ^ 2 - 2 ≤ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n ^ 2) ∧
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n ^ 2) ≤ F x + (Real.log x + 1) ^ 2 - 2 := by
  intro F
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmono_log_sq : MonotoneOn (fun t ↦ Real.log t ^ 2) (Set.Ici 1) := by
    intro s hs t _ hst
    have hlog_le := Real.log_le_log (by linarith [Set.mem_Ici.mp hs]) hst
    have hlog_nn := Real.log_nonneg (Set.mem_Ici.mp hs)
    nlinarith
  have hmono_bds := sum_Ioc_mono_bounds hmono_log_sq
    (fun a b ha hb ↦ integral_log_sq (by linarith) (by linarith)) (by omega : 1 ≤ N)
  simp only [Real.log_one, zero_pow two_ne_zero, mul_zero, sub_zero, mul_one,
    zero_add] at hmono_bds
  have hint_fn : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun t ↦ Real.log t ^ 2) volume a b := fun a b ha hab ↦
    ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht
      exact ((Real.differentiableAt_log (by linarith [ht.1] : t ≠ 0)).continuousAt.pow
        2).continuousWithinAt
  have hFxN : F x - F (N : ℝ) ≤ Real.log x ^ 2 := by
    rw [← integral_log_sq hN_pos (by linarith)]
    calc (∫ t in (N : ℝ)..x, Real.log t ^ 2)
        ≤ ∫ _ in (N : ℝ)..x, Real.log x ^ 2 :=
          intervalIntegral.integral_mono_on hN_le
            (hint_fn N x hN1_real hN_le)
            intervalIntegrable_const fun t ht ↦ hmono_log_sq
              (hN1_real.trans (Set.mem_Icc.mp ht).1)
              (hN1_real.trans hN_le) (Set.mem_Icc.mp ht).2
      _ = (x - (N : ℝ)) * Real.log x ^ 2 := by rw [intervalIntegral.integral_const]; ring
      _ ≤ Real.log x ^ 2 := by nlinarith [sq_nonneg (Real.log x)]
  have hFNx : F ((N : ℝ) + 1) - F x ≤ (Real.log x + 1) ^ 2 := by
    rw [← integral_log_sq (by linarith) (by linarith)]
    have hlog_np1 : Real.log ((N : ℝ) + 1) ≤ Real.log x + 1 := by
      have h1 := log_np1_sub_log_le (by linarith : 0 < x) hN_le
      have h1x : 1 / x ≤ 1 := (div_le_one (by linarith : 0 < x)).mpr (by linarith)
      linarith
    calc (∫ t in x..((N : ℝ) + 1), Real.log t ^ 2)
        ≤ ∫ _ in x..((N : ℝ) + 1), (Real.log x + 1) ^ 2 := by
          refine intervalIntegral.integral_mono_on hx_lt.le
            (hint_fn x (N + 1) (by linarith) hx_lt.le) intervalIntegrable_const fun t ht ↦ ?_
          have ht1 : (1 : ℝ) ≤ t := by linarith [(Set.mem_Icc.mp ht).1]
          have h1 := hmono_log_sq ht1 (ht1.trans (Set.mem_Icc.mp ht).2) (Set.mem_Icc.mp ht).2
          have hlog_t_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
          have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
          nlinarith
      _ = ((N : ℝ) + 1 - x) * (Real.log x + 1) ^ 2 := by rw [intervalIntegral.integral_const]; ring
      _ ≤ (Real.log x + 1) ^ 2 := by nlinarith [sq_nonneg (Real.log x + 1)]
  exact ⟨by linarith [hmono_bds.1], by linarith [hmono_bds.2]⟩

/-- Elementary squared-logarithm summatory asymptotic:
$\sum_{1 \le n \le x} (\log n)^2 = x (\log x)^2 - 2 x \log x + 2 x + \mathcal{O}((\log x)^2)$. -/
theorem sum_Ioc_log_sq_sub_isBigO :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n ^ 2) -
      (x * Real.log x ^ 2 - 2 * x * Real.log x + 2 * x))
      =O[atTop] (fun x : ℝ ↦ Real.log x ^ 2) := by
  refine IsBigO.of_bound 18 ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  obtain ⟨hl, hu⟩ := sum_Ioc_log_sq_bounds hx
  have hlog : (1 : ℝ) / 2 ≤ Real.log x := half_le_log_two.trans (Real.log_le_log (by norm_num) hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log x)), abs_le]
  constructor <;> nlinarith

/-- Elementary squared logarithmic quotient summatory asymptotic:
$\sum_{1 \le n \le x} (\log(x/n))^2 = 2 x + \mathcal{O}((\log x)^2)$. -/
theorem sum_Ioc_log_div_sq_sub_isBigO :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x / n) ^ 2) - 2 * x)
      =O[atTop] (fun x : ℝ ↦ Real.log x ^ 2) := by
  have hdiff : (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x / n) ^ 2) - 2 * x) =ᶠ[atTop]
      fun x : ℝ ↦ ((⌊x⌋₊ : ℝ) - x) * Real.log x ^ 2 -
        2 * Real.log x * ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n) - (x * Real.log x - x)) +
        ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n ^ 2) -
          (x * Real.log x ^ 2 - 2 * x * Real.log x + 2 * x)) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hsum : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x / n) ^ 2) =
        (⌊x⌋₊ : ℝ) * Real.log x ^ 2 -
          2 * Real.log x * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n) +
          ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n ^ 2 := by
      have hterm : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x / n) ^ 2 =
          Real.log x ^ 2 - 2 * Real.log x * Real.log n + Real.log n ^ 2 := fun n hn ↦ by
        rw [Real.log_div (by linarith) (Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hn).1.ne')]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, Finset.mul_sum]
    rw [hsum]; ring
  refine (IsBigO.add (IsBigO.sub ?_ ?_) sum_Ioc_log_sq_sub_isBigO).congr'
    hdiff.symm EventuallyEq.rfl
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have habs : |(⌊x⌋₊ : ℝ) - x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x],
        by linarith [Nat.floor_le (by linarith : 0 ≤ x)]⟩
    rw [norm_mul, Real.norm_eq_abs]
    nlinarith [norm_nonneg (Real.log x ^ 2)]
  · have hmul : (fun x : ℝ ↦ (2 * Real.log x) *
        ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n) - (x * Real.log x - x)))
        =O[atTop] (fun x : ℝ ↦ (2 * Real.log x) * Real.log x) :=
      (isBigO_refl _ _).mul sum_Ioc_log_sub_isBigO
    refine hmul.trans (IsBigO.of_bound 2 ?_)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log x))]
    have hsq : 2 * Real.log x * Real.log x = 2 * Real.log x ^ 2 := by ring
    rw [hsq, abs_of_nonneg (by positivity)]

/-! ### Divisor Switching, Möbius Sums, and Mertens' First Theorem -/

private lemma sum_Ioc_mul_eq (f g : ArithmeticFunction ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (f * g) n) =
      ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, f d * ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, g k := by
  set N := ⌊x⌋₊
  have h1 : (∑ n ∈ Finset.Ioc 0 N, (f * g) n) =
      ∑ p ∈ (Finset.Ioc 0 N).sigma (fun n ↦ n.divisorsAntidiagonal), f p.2.1 * g p.2.2 := by
    rw [Finset.sum_sigma]; rfl
  have h2 : (∑ d ∈ Finset.Ioc 0 N, f d * ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, g k) =
      ∑ q ∈ (Finset.Ioc 0 N).sigma (fun d ↦ Finset.Ioc 0 ⌊x / d⌋₊), f q.1 * g q.2 := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun d _ ↦ Finset.mul_sum _ _ _
  rw [h1, h2]
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2.1, p.2.2⟩) (fun q ↦ ⟨q.1 * q.2, (q.1, q.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, ⟨d, k⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal] at hp ⊢
    rcases hp with ⟨⟨_, hnN⟩, ⟨hdk, _⟩⟩
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hdk; omega
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hdk; omega
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
    have hk_le : (k : ℝ) ≤ x / d := by
      rw [le_div_iff₀ hdpos]
      have hdk_le : ((d * k : ℕ) : ℝ) ≤ x := by
        rw [hdk]; exact (Nat.cast_le.mpr hnN).trans (Nat.floor_le hx)
      push_cast at hdk_le; linarith
    exact ⟨⟨hd0, by nlinarith⟩, ⟨hk0, Nat.le_floor hk_le⟩⟩
  · rintro ⟨d, k⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal] at hq ⊢
    rcases hq with ⟨⟨hd0, _⟩, ⟨hk0, hk_fl⟩⟩
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
    have hk_le : (k : ℝ) ≤ x / d := (Nat.cast_le.mpr hk_fl).trans (Nat.floor_le (by positivity))
    have hdk_le : ((d * k : ℕ) : ℝ) ≤ x := by
      push_cast; rw [le_div_iff₀ hdpos] at hk_le; linarith
    exact ⟨⟨Nat.mul_pos hd0 hk0, Nat.le_floor hdk_le⟩, ⟨trivial, (Nat.mul_pos hd0 hk0).ne'⟩⟩
  · rintro ⟨n, ⟨d, k⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal] at hp
    rcases hp with ⟨_, ⟨rfl, _⟩⟩; rfl
  · rintro ⟨d, k⟩ _; rfl
  · rintro ⟨n, ⟨d, k⟩⟩ _; rfl

private lemma sum_Ioc_zeta_real (M : ℕ) :
    (∑ k ∈ Finset.Ioc 0 M, (ζ : ArithmeticFunction ℝ) k) = (M : ℝ) := by
  have hterm : ∀ k ∈ Finset.Ioc 0 M, (ζ : ArithmeticFunction ℝ) k = 1 := fun k hk ↦ by
    simp [natCoe_apply, zeta_apply_ne (Finset.mem_Ioc.mp hk).1.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul,
    mul_one]

private lemma sum_Ioc_mul_zeta_eq (f : ArithmeticFunction ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (f * (ζ : ArithmeticFunction ℝ)) n) =
      ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, f d * (⌊x / d⌋₊ : ℝ) := by
  rw [sum_Ioc_mul_eq f (ζ : ArithmeticFunction ℝ) hx]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [sum_Ioc_zeta_real]

private lemma abs_sum_Ioc_moebius_div_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (μ n : ℝ) / n| ≤ 2 := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hconv : (∑ n ∈ Finset.Ioc 0 N, ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) n) =
      1 := by
    rw [coe_moebius_mul_coe_zeta, Finset.sum_eq_single 1]
    · simp
    · intro k _ hk1; simp [hk1]
    · intro habs; exact absurd (Finset.mem_Ioc.mpr ⟨zero_lt_one, hN1⟩) habs
  have hdiv : (∑ n ∈ Finset.Ioc 0 N, ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) n) =
      ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * (⌊x / d⌋₊ : ℝ) := by
    simpa [intCoe_apply] using sum_Ioc_mul_zeta_eq (μ : ArithmeticFunction ℝ) (by linarith)
  have hsum_id : x * (∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d) =
      1 + ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * (x / d - (⌊x / d⌋₊ : ℝ)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ d ∈ Finset.Ioc 0 N, x * ((μ d : ℝ) / d) =
        (μ d : ℝ) * (⌊x / d⌋₊ : ℝ) + (μ d : ℝ) * (x / d - (⌊x / d⌋₊ : ℝ)) := fun d _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← hdiv, hconv]
  have hbound : |x * ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d| ≤ 1 + (N : ℝ) := by
    rw [hsum_id]
    calc |1 + ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * (x / d - (⌊x / d⌋₊ : ℝ))|
        ≤ 1 + ∑ d ∈ Finset.Ioc 0 N, |(μ d : ℝ) * (x / d - (⌊x / d⌋₊ : ℝ))| := by
          linarith [abs_add_le (1 : ℝ)
            (∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * (x / d - (⌊x / d⌋₊ : ℝ))),
            abs_one (α := ℝ), Finset.abs_sum_le_sum_abs
            (fun d ↦ (μ d : ℝ) * (x / d - (⌊x / d⌋₊ : ℝ))) (Finset.Ioc 0 N)]
      _ ≤ 1 + ∑ _d ∈ Finset.Ioc 0 N, (1 : ℝ) := by
          gcongr with d hd
          have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hd).1
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hfl_nn : 0 ≤ x / d - (⌊x / d⌋₊ : ℝ) := by
            linarith [Nat.floor_le (by positivity : 0 ≤ x / d)]
          have hfl_le : x / d - (⌊x / d⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (x / d)]
          rw [abs_mul, abs_of_nonneg hfl_nn]
          exact (mul_le_mul hmu hfl_le hfl_nn zero_le_one).trans_eq (one_mul 1)
      _ = 1 + (N : ℝ) := by simp [Nat.card_Ioc]
  rw [abs_mul, abs_of_pos (by linarith : 0 < x)] at hbound
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hdiv_le : |∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d| ≤ (1 + (N : ℝ)) / x :=
    (le_div_iff₀' (by linarith : 0 < x)).mpr hbound
  calc |∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d| ≤ (1 + (N : ℝ)) / x := hdiv_le
    _ ≤ (x + x) / x := by gcongr
    _ = 2 := by rw [← two_mul, mul_div_cancel_right₀ _ (by linarith)]

/-- Boundedness of the weighted Möbius sum $\sum_{1 \le n \le x} \mu(n)/n = \mathcal{O}(1)$. -/
theorem sum_Ioc_moebius_div_isBigO :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (μ n : ℝ) / n) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  exact abs_sum_Ioc_moebius_div_le hx

private lemma sum_Ioc_rpow_neg_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (N : ℕ) :
    (∑ d ∈ Finset.Ioc 0 N, (d : ℝ) ^ (-s)) ≤ (N : ℝ) ^ (1 - s) / (1 - s) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [Finset.Ioc_eq_empty_of_le (le_refl 0), Finset.sum_empty, Nat.cast_zero]
    exact div_nonneg (Real.rpow_nonneg le_rfl _) (by linarith)
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  have hsplit := sum_Ioc_split (fun d ↦ (d : ℝ) ^ (-s)) hN1
  have hIoc1 : Finset.Ioc 0 1 = {1} := by ext k; simp
  rw [hIoc1, Finset.sum_singleton, Nat.cast_one, Real.one_rpow] at hsplit
  have hIco : Finset.Ioc 1 N = Finset.Ico 2 (N + 1) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hshift : (∑ d ∈ Finset.Ioc 1 N, (d : ℝ) ^ (-s)) =
      ∑ i ∈ Finset.Ico 1 N, ((i + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [hIco, ← Finset.sum_Ico_add' (fun d : ℕ ↦ (d : ℝ) ^ (-s)) 1 N 1]
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ (-s)) (Set.Icc ((1 : ℕ) : ℝ) N) := by
    intro a ha b hb hab
    have ha1 : (1 : ℝ) ≤ a := by simpa using ha.1
    have hb1 : (1 : ℝ) ≤ b := by simpa using hb.1
    dsimp only
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow (by linarith) hab hs0.le)
  have hint := hanti.sum_le_integral_Ico hN1
  rw [Nat.cast_one, integral_rpow (Or.inl (by linarith)), Real.one_rpow] at hint
  have hs_nn : 0 ≤ s / (1 - s) := div_nonneg hs0.le (by linarith)
  have hring : 1 + ((N : ℝ) ^ (-s + 1) - 1) / (-s + 1) =
      (N : ℝ) ^ (1 - s) / (1 - s) - s / (1 - s) := by
    have h1s : -s + 1 = 1 - s := by ring
    rw [h1s]; field_simp [show (1 - s : ℝ) ≠ 0 by linarith]; ring
  linarith

private lemma log_add_one_le_four_rpow {y : ℝ} (hy : 1 ≤ y) :
    Real.log y + 1 ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have hy4 : 0 < y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h1 := Real.log_le_sub_one_of_pos hy4
  rw [Real.log_rpow (by linarith)] at h1
  linarith

/-- Boundedness of $\sum_{1 \le n \le x} (\mu(n)/n)\log(x/n) = \mathcal{O}(1)$. -/
theorem sum_Ioc_moebius_div_mul_log_div_isBigO :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (μ n : ℝ) / n * Real.log (x / n))
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (Real.log 4 + 16) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  set N := ⌊x⌋₊
  have hpsi_eq : Chebyshev.psi x = ∑ n ∈ Finset.Ioc 0 N, Λ n := by
    rw [Chebyshev.psi_eq_sum_Icc]
    have h0 : Finset.Icc 0 N = insert 0 (Finset.Ioc 0 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  have hconv : (∑ n ∈ Finset.Ioc 0 N, Λ n) =
      ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, Real.log k := by
    rw [← moebius_mul_log_eq_vonMangoldt]
    simpa [N, intCoe_apply, log_apply] using
      sum_Ioc_mul_eq (μ : ArithmeticFunction ℝ) log (by linarith)
  set E : ℝ → ℝ := fun y ↦ (∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, Real.log k) - (y * Real.log y - y)
  have hexpand : Chebyshev.psi x =
      x * (∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d * Real.log (x / d)) -
        x * (∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d) +
        ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * E (x / d) := by
    rw [hpsi_eq, hconv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hd).1
    dsimp [E]; field_simp [hdpos.ne']; ring
  have herr_bound : |∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * E (x / d)| ≤ 10 * x := by
    calc |∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * E (x / d)|
        ≤ ∑ d ∈ Finset.Ioc 0 N, |(μ d : ℝ) * E (x / d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Ioc 0 N, 5 * (x / d) ^ (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hd).1
          have hd_le_x : (d : ℝ) ≤ x :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le (by linarith))
          have hy : 1 ≤ x / d := (one_le_div hdpos).mpr hd_le_x
          have hlog_le : Real.log (x / d) ≤ 2 * (x / d) ^ (1 / 2 : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) (1 / 2))
            rw [Real.log_rpow (by linarith)] at h1; linarith
          have hE : |E (x / d)| ≤ 5 * (x / d) ^ (1 / 2 : ℝ) := by
            have h1 := sum_Ioc_log_err_le hy
            have hsq : 1 ≤ (x / d) ^ (1 / 2 : ℝ) := Real.one_le_rpow hy (by norm_num)
            dsimp [E]; linarith
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          rw [abs_mul]
          exact (mul_le_mul hmu hE (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = 5 * x ^ (1 / 2 : ℝ) * ∑ d ∈ Finset.Ioc 0 N, (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hd).1
          rw [Real.div_rpow (by linarith) hdpos.le, Real.rpow_neg hdpos.le]; ring
      _ ≤ 5 * x ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 - (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) := by
          gcongr; exact sum_Ioc_rpow_neg_le (by norm_num) (by norm_num) N
      _ ≤ 10 * x := by
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          have hNpow : (N : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.floor_le (by linarith)) (by norm_num)
          have hxx : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
            rw [← Real.rpow_add (by linarith : 0 < x)]; norm_num
          nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ x) (1 / 2 : ℝ)]
  have hmain : x * |∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d * Real.log (x / d)| ≤
      (Real.log 4 + 16) * x := by
    have hsolve : x * (∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d * Real.log (x / d)) =
        Chebyshev.psi x + x * (∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d) -
          ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * E (x / d) := by linarith
    have habs : |x| * |∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d * Real.log (x / d)| ≤
        |Chebyshev.psi x| + |x * (∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d)| +
          |∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * E (x / d)| := by
      rw [← abs_mul, hsolve]
      linarith [abs_sub (Chebyshev.psi x + x * ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d)
        (∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * E (x / d)),
        abs_add_le (Chebyshev.psi x) (x * ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d)]
    rw [abs_of_pos (by linarith : 0 < x)] at habs
    have hpsi_bd : |Chebyshev.psi x| ≤ (Real.log 4 + 4) * x := by
      rw [abs_of_nonneg (Chebyshev.psi_nonneg x)]
      exact Chebyshev.psi_le_const_mul_self (by linarith)
    have hmu_bd : |x * ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) / d| ≤ 2 * x := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < x)]
      nlinarith [abs_sum_Ioc_moebius_div_le hx]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  exact (mul_le_mul_iff_of_pos_left (by linarith : 0 < x)).mp (by nlinarith)

/-- Mertens' first theorem for the von Mangoldt function:
$\sum_{1 \le n \le x} \Lambda(n)/n = \log x + \mathcal{O}(1)$. -/
theorem sum_Ioc_vonMangoldt_div_sub_log_isBigO :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x)
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (Real.log 4 + 12) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  set N := ⌊x⌋₊
  have hconv : (∑ n ∈ Finset.Ioc 0 N, Real.log n) =
      ∑ d ∈ Finset.Ioc 0 N, Λ d * (⌊x / d⌋₊ : ℝ) := by
    have h1 : (∑ n ∈ Finset.Ioc 0 N, Real.log n) =
        ∑ n ∈ Finset.Ioc 0 N, (Λ * (ζ : ArithmeticFunction ℝ)) n := by
      rw [vonMangoldt_mul_zeta]; rfl
    rw [h1, sum_Ioc_mul_zeta_eq Λ (by linarith)]
  have hsum_id : x * ((∑ d ∈ Finset.Ioc 0 N, Λ d / d) - Real.log x) =
      ((∑ n ∈ Finset.Ioc 0 N, Real.log n) - (x * Real.log x - x)) - x +
        ∑ d ∈ Finset.Ioc 0 N, Λ d * (x / d - (⌊x / d⌋₊ : ℝ)) := by
    rw [mul_sub, Finset.mul_sum]
    have hterm : ∀ d ∈ Finset.Ioc 0 N,
        x * (Λ d / d) = Λ d * (⌊x / d⌋₊ : ℝ) + Λ d * (x / d - (⌊x / d⌋₊ : ℝ)) := fun d _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← hconv]; ring
  have herr_log := sum_Ioc_log_err_le (by linarith : 1 ≤ x)
  rw [abs_le] at herr_log
  have hlog_le_x : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
  have herr_nn : 0 ≤ ∑ d ∈ Finset.Ioc 0 N, Λ d * (x / d - (⌊x / d⌋₊ : ℝ)) := by
    refine Finset.sum_nonneg fun d hd ↦ mul_nonneg vonMangoldt_nonneg ?_
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hd).1
    linarith [Nat.floor_le (by positivity : 0 ≤ x / d)]
  have herr_le : (∑ d ∈ Finset.Ioc 0 N, Λ d * (x / d - (⌊x / d⌋₊ : ℝ))) ≤ (Real.log 4 + 4) * x := by
    calc (∑ d ∈ Finset.Ioc 0 N, Λ d * (x / d - (⌊x / d⌋₊ : ℝ)))
        ≤ ∑ d ∈ Finset.Ioc 0 N, Λ d := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hd).1
          nlinarith [Nat.lt_floor_add_one (x / d), vonMangoldt_nonneg (n := d)]
      _ = Chebyshev.psi x := by
          rw [Chebyshev.psi_eq_sum_Icc]
          have h0 : Finset.Icc 0 N = insert 0 (Finset.Ioc 0 N) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
      _ ≤ (Real.log 4 + 4) * x := Chebyshev.psi_le_const_mul_self (by linarith)
  have hmain : x * |(∑ d ∈ Finset.Ioc 0 N, Λ d / d) - Real.log x| ≤ (Real.log 4 + 12) * x := by
    rw [← abs_of_pos (by linarith : 0 < x), ← abs_mul, abs_of_pos (by linarith : 0 < x),
      hsum_id, abs_le]
    constructor <;> nlinarith [Real.log_pos (by linarith : (1 : ℝ) < 4)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  exact (mul_le_mul_iff_of_pos_left (by linarith : 0 < x)).mp (by nlinarith)

/-! ### Dirichlet's Hyperbola Method and Selberg's Asymptotic Formula -/

private lemma sum_Ioc_inv_asymp :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ {x : ℝ}, 1 ≤ x →
      |(∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, (k : ℝ)⁻¹) - (Real.log x + c)| ≤ 2 / x := by
  refine ⟨Real.eulerMascheroniConstant, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
    Real.one_half_lt_eulerMascheroniConstant.le,
    Real.eulerMascheroniConstant_lt_two_thirds.le.trans (by norm_num), ?_⟩
  intro x hx
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hharm : (∑ k ∈ Finset.Ioc 0 N, (k : ℝ)⁻¹) = (harmonic N : ℝ) := by
    have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hIoc, harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
  have hlo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
  have hhi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
  rw [Real.eulerMascheroniSeq] at hlo
  rw [Real.eulerMascheroniSeq', ite_eq_right (by omega)] at hhi
  have hlog_le1 : Real.log N ≤ Real.log x := Real.log_le_log hN_pos hN_le
  have hlog_le2 : Real.log x ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log (by linarith) hx_lt.le
  have hlog_gap : Real.log ((N : ℝ) + 1) - Real.log N ≤ 2 / x := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1) hN_pos)
    rw [Real.log_div (by positivity) hN_pos.ne'] at h1
    have h2 : ((N : ℝ) + 1) / N - 1 = 1 / N := by field_simp [hN_pos.ne']; ring
    have h3 : (1 : ℝ) / N ≤ 2 / x := by
      rw [div_le_div_iff₀ hN_pos (by linarith : 0 < x)]
      have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      nlinarith
    linarith
  rw [hharm, abs_le]
  constructor <;> linarith

private lemma sqrt_le_of_one_le {y : ℝ} (hy : 1 ≤ y) : Real.sqrt y ≤ y :=
  (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)

private lemma sum_Ioc_mul_hyperbola (f g : ArithmeticFunction ℝ) {y : ℝ} (hy : 1 ≤ y) :
    (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, (f * g) n) =
      (∑ b ∈ Finset.Ioc 0 ⌊Real.sqrt y⌋₊, g b * ∑ a ∈ Finset.Ioc 0 ⌊y / b⌋₊, f a) +
        ∑ a ∈ Finset.Ioc 0 ⌊Real.sqrt y⌋₊, f a * ∑ b ∈ Finset.Ioc ⌊Real.sqrt y⌋₊ ⌊y / a⌋₊, g b := by
  rw [sum_Ioc_mul_eq f g (by linarith)]
  set N := ⌊y⌋₊
  set u := ⌊Real.sqrt y⌋₊
  have huN : u ≤ N := Nat.floor_mono (sqrt_le_of_one_le hy)
  have hy_lt_u1 : y < ((u : ℝ) + 1) ^ 2 := by
    have h1 : Real.sqrt y < (u : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt y)
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ y), Real.sqrt_nonneg y]
  have hu_le_div : ∀ c ∈ Finset.Ioc 0 u, u ≤ ⌊y / c⌋₊ := fun c hc ↦ by
    have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hc).1
    have hcu : (c : ℝ) ≤ u := Nat.cast_le.mpr (Finset.mem_Ioc.mp hc).2
    have hu_sq : (u : ℝ) ^ 2 ≤ y := by
      have := Nat.floor_le (Real.sqrt_nonneg y)
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ y)]
    exact Nat.le_floor ((le_div_iff₀ hcpos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) u]))
  rw [← sum_Ioc_split (fun a ↦ f a * ∑ b ∈ Finset.Ioc 0 ⌊y / a⌋₊, g b) huN]
  have hpart1 : (∑ a ∈ Finset.Ioc 0 u, f a * ∑ b ∈ Finset.Ioc 0 ⌊y / a⌋₊, g b) =
      (∑ a ∈ Finset.Ioc 0 u, ∑ b ∈ Finset.Ioc 0 u, f a * g b) +
        ∑ a ∈ Finset.Ioc 0 u, f a * ∑ b ∈ Finset.Ioc u ⌊y / a⌋₊, g b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← sum_Ioc_split g (hu_le_div a ha), mul_add, Finset.mul_sum]
  have hpart2 : (∑ a ∈ Finset.Ioc u N, f a * ∑ b ∈ Finset.Ioc 0 ⌊y / a⌋₊, g b) =
      ∑ b ∈ Finset.Ioc 0 u, g b * ∑ a ∈ Finset.Ioc u ⌊y / b⌋₊, f a := by
    have hs1 : (∑ a ∈ Finset.Ioc u N, f a * ∑ b ∈ Finset.Ioc 0 ⌊y / a⌋₊, g b) =
        ∑ p ∈ (Finset.Ioc u N).sigma (fun a ↦ Finset.Ioc 0 ⌊y / a⌋₊), f p.1 * g p.2 := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    have hs2 : (∑ b ∈ Finset.Ioc 0 u, g b * ∑ a ∈ Finset.Ioc u ⌊y / b⌋₊, f a) =
        ∑ q ∈ (Finset.Ioc 0 u).sigma (fun b ↦ Finset.Ioc u ⌊y / b⌋₊), f q.2 * g q.1 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [hs1, hs2]
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp ⊢
      rcases hp with ⟨⟨hau, _⟩, ⟨hb0, hba⟩⟩
      have hapos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
      have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb0
      have hba_le : (b : ℝ) * (a : ℝ) ≤ y := by
        have := (Nat.cast_le.mpr hba).trans (Nat.floor_le (by positivity))
        rw [le_div_iff₀ hapos] at this; linarith
      have hbu : b ≤ u := by
        by_contra hbu'
        have h1 : (u : ℝ) + 1 ≤ a := by exact_mod_cast hau
        have h2 : (u : ℝ) + 1 ≤ b := by exact_mod_cast Nat.lt_of_not_le hbu'
        nlinarith [Nat.cast_nonneg (α := ℝ) u]
      exact ⟨⟨hb0, hbu⟩, ⟨hau, Nat.le_floor ((le_div_iff₀ hbpos).mpr (by linarith))⟩⟩
    · rintro ⟨b, a⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Ioc] at hq ⊢
      rcases hq with ⟨⟨hb0, hbu⟩, ⟨hau, hab⟩⟩
      have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb0
      have hapos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
      have hab_le : (a : ℝ) * (b : ℝ) ≤ y := by
        have := (Nat.cast_le.mpr hab).trans (Nat.floor_le (by positivity))
        rw [le_div_iff₀ hbpos] at this; linarith
      have haN : a ≤ N := by
        refine Nat.le_floor ?_
        have h1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
        nlinarith [Nat.cast_nonneg (α := ℝ) a]
      exact ⟨⟨hau, haN⟩, ⟨hb0, Nat.le_floor ((le_div_iff₀ hapos).mpr (by linarith))⟩⟩
    · rintro ⟨a, b⟩ _; rfl
    · rintro ⟨b, a⟩ _; rfl
    · rintro ⟨a, b⟩ _; rfl
  rw [hpart1, hpart2, add_right_comm]
  congr 1
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [← sum_Ioc_split f (hu_le_div b hb), mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

private lemma divisor_sum_hyperbola_bound {c : ℝ}
    (hc : ∀ {x : ℝ}, 1 ≤ x → |(∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, (k : ℝ)⁻¹) - (Real.log x + c)| ≤ 2 / x)
    {y : ℝ} (hy : 1 ≤ y) :
    |(∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) n) -
      (y * Real.log y + (2 * c - 1) * y)| ≤ 12 * Real.sqrt y := by
  have hhyp := sum_Ioc_mul_hyperbola (ζ : ArithmeticFunction ℝ) (ζ : ArithmeticFunction ℝ) hy
  set u := ⌊Real.sqrt y⌋₊
  have hu_le : (u : ℝ) ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg y)
  have hsqrt_lt : Real.sqrt y < (u : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt y)
  have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
  have hsimpl : (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
      ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) n) =
      2 * (∑ b ∈ Finset.Ioc 0 u, (⌊y / b⌋₊ : ℝ)) - (u : ℝ) ^ 2 := by
    rw [hhyp]
    have hs1 : (∑ b ∈ Finset.Ioc 0 u,
        (ζ : ArithmeticFunction ℝ) b * ∑ a ∈ Finset.Ioc 0 ⌊y / b⌋₊, (ζ : ArithmeticFunction ℝ) a) =
        ∑ b ∈ Finset.Ioc 0 u, (⌊y / b⌋₊ : ℝ) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [sum_Ioc_zeta_real]
      simp [natCoe_apply, zeta_apply_ne (Finset.mem_Ioc.mp hb).1.ne']
    have hs2 : (∑ a ∈ Finset.Ioc 0 u,
        (ζ : ArithmeticFunction ℝ) a * ∑ b ∈ Finset.Ioc u ⌊y / a⌋₊, (ζ : ArithmeticFunction ℝ) b) =
        (∑ a ∈ Finset.Ioc 0 u, (⌊y / a⌋₊ : ℝ)) - (u : ℝ) ^ 2 := by
      have hterm : ∀ a ∈ Finset.Ioc 0 u,
          (ζ : ArithmeticFunction ℝ) a * ∑ b ∈ Finset.Ioc u ⌊y / a⌋₊, (ζ : ArithmeticFunction ℝ) b =
            (⌊y / a⌋₊ : ℝ) - (u : ℝ) := fun a ha ↦ by
        have hapos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Ioc.mp ha).1
        have hu_le_a : u ≤ ⌊y / a⌋₊ := by
          refine Nat.le_floor ((le_div_iff₀ hapos).mpr ?_)
          have ha_le_u : (a : ℝ) ≤ u := Nat.cast_le.mpr (Finset.mem_Ioc.mp ha).2
          nlinarith [Nat.cast_nonneg (α := ℝ) u]
        have h1 := sum_Ioc_split (fun k ↦ (ζ : ArithmeticFunction ℝ) k) hu_le_a
        rw [sum_Ioc_zeta_real, sum_Ioc_zeta_real] at h1
        have hinner : (∑ b ∈ Finset.Ioc u ⌊y / a⌋₊, (ζ : ArithmeticFunction ℝ) b) =
            (⌊y / a⌋₊ : ℝ) - (u : ℝ) := by linarith
        rw [hinner]
        simp [natCoe_apply, zeta_apply_ne (Finset.mem_Ioc.mp ha).1.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc,
        Nat.sub_zero, nsmul_eq_mul]
      ring
    rw [hs1, hs2]; ring
  rw [hsimpl]
  have hharm := hc (Real.one_le_sqrt.mpr hy)
  rw [Real.log_sqrt (by linarith)] at hharm
  have hfl_diff : |(∑ b ∈ Finset.Ioc 0 u, (⌊y / b⌋₊ : ℝ)) -
      y * (∑ b ∈ Finset.Ioc 0 u, (b : ℝ)⁻¹)| ≤ Real.sqrt y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ b ∈ Finset.Ioc 0 u, ((⌊y / b⌋₊ : ℝ) - y * (b : ℝ)⁻¹)|
        ≤ ∑ b ∈ Finset.Ioc 0 u, |(⌊y / b⌋₊ : ℝ) - y * (b : ℝ)⁻¹| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ Finset.Ioc 0 u, (1 : ℝ) := by
          gcongr with b hb
          have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hb).1
          rw [← div_eq_mul_inv, abs_le]
          constructor <;> linarith [Nat.floor_le (by positivity : 0 ≤ y / b),
            Nat.lt_floor_add_one (y / b)]
      _ = (u : ℝ) := by simp [Nat.card_Ioc]
      _ ≤ Real.sqrt y := hu_le
  have husq_diff : |(u : ℝ) ^ 2 - y| ≤ 2 * Real.sqrt y := by
    have h1 : (Real.sqrt y - 1) ^ 2 ≤ (u : ℝ) ^ 2 := by
      have : 0 ≤ Real.sqrt y - 1 := sub_nonneg.mpr (Real.one_le_sqrt.mpr hy)
      nlinarith
    rw [abs_le]; constructor <;> nlinarith
  have hmain : |y * (∑ b ∈ Finset.Ioc 0 u, (b : ℝ)⁻¹) - y * (Real.log y / 2 + c)| ≤
      2 * Real.sqrt y := by
    rw [← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < y)]
    calc y * |(∑ b ∈ Finset.Ioc 0 u, (b : ℝ)⁻¹) - (Real.log y / 2 + c)|
        ≤ y * (2 / Real.sqrt y) := by gcongr
      _ = 2 * Real.sqrt y := by
          have hspos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
          field_simp [hspos.ne']; linarith
  rw [abs_le] at hfl_diff husq_diff hmain ⊢
  constructor <;> linarith

private lemma log_conv_zeta_hyperbola_ident {y : ℝ} (hy : 1 ≤ y) :
    let E : ℝ → ℝ := fun z ↦ (∑ k ∈ Finset.Ioc 0 ⌊z⌋₊, Real.log k) - (z * Real.log z - z)
    (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, (log * (ζ : ArithmeticFunction ℝ)) n) =
      y * (Real.log y - 1) * (∑ b ∈ Finset.Ioc 0 ⌊Real.sqrt y⌋₊, (b : ℝ)⁻¹) -
        (⌊Real.sqrt y⌋₊ : ℝ) * (∑ a ∈ Finset.Ioc 0 ⌊Real.sqrt y⌋₊, Real.log a) +
        (∑ b ∈ Finset.Ioc 0 ⌊Real.sqrt y⌋₊, E (y / b)) -
        ∑ a ∈ Finset.Ioc 0 ⌊Real.sqrt y⌋₊, Real.log a * (y / a - (⌊y / a⌋₊ : ℝ)) := by
  intro E
  have hhyp := sum_Ioc_mul_hyperbola log (ζ : ArithmeticFunction ℝ) hy
  set u := ⌊Real.sqrt y⌋₊
  have hs1 : (∑ b ∈ Finset.Ioc 0 u,
      (ζ : ArithmeticFunction ℝ) b * ∑ a ∈ Finset.Ioc 0 ⌊y / b⌋₊, log a) =
      y * (Real.log y - 1) * (∑ b ∈ Finset.Ioc 0 u, (b : ℝ)⁻¹) -
        y * (∑ b ∈ Finset.Ioc 0 u, Real.log b / b) +
        ∑ b ∈ Finset.Ioc 0 u, E (y / b) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb1 : 1 ≤ b := (Finset.mem_Ioc.mp hb).1
    have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
    simp only [natCoe_apply, zeta_apply_ne (by omega : b ≠ 0), Nat.cast_one, one_mul, log_apply]
    dsimp [E]; rw [Real.log_div (by linarith) hbpos.ne']; field_simp [hbpos.ne']; ring
  have hs2 : (∑ a ∈ Finset.Ioc 0 u,
      log a * ∑ b ∈ Finset.Ioc u ⌊y / a⌋₊, (ζ : ArithmeticFunction ℝ) b) =
      y * (∑ a ∈ Finset.Ioc 0 u, Real.log a / a) -
        (u : ℝ) * (∑ a ∈ Finset.Ioc 0 u, Real.log a) -
        ∑ a ∈ Finset.Ioc 0 u, Real.log a * (y / a - (⌊y / a⌋₊ : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hapos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Ioc.mp ha).1
    have hu_le_a : u ≤ ⌊y / a⌋₊ := by
      refine Nat.le_floor ((le_div_iff₀ hapos).mpr ?_)
      have ha_le_u : (a : ℝ) ≤ u := Nat.cast_le.mpr (Finset.mem_Ioc.mp ha).2
      have h1 : (u : ℝ) ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg y)
      have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) u]
    have h1 := sum_Ioc_split (fun k ↦ (ζ : ArithmeticFunction ℝ) k) hu_le_a
    rw [sum_Ioc_zeta_real, sum_Ioc_zeta_real] at h1
    have hinner : (∑ b ∈ Finset.Ioc u ⌊y / a⌋₊, (ζ : ArithmeticFunction ℝ) b) =
        (⌊y / a⌋₊ : ℝ) - (u : ℝ) := by linarith
    rw [hinner, log_apply]; field_simp [hapos.ne']; ring
  rw [hhyp, hs1, hs2]; ring

private lemma log_conv_zeta_hyperbola_bound {c : ℝ}
    (hc : ∀ {x : ℝ}, 1 ≤ x → |(∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, (k : ℝ)⁻¹) - (Real.log x + c)| ≤ 2 / x)
    {y : ℝ} (hy : 1 ≤ y) :
    |(∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, (log * (ζ : ArithmeticFunction ℝ)) n) -
      (1 / 2 * y * Real.log y ^ 2 + (c - 1) * y * Real.log y + (1 - c) * y)| ≤
      12 * Real.sqrt y * (Real.log y + 1) := by
  rw [log_conv_zeta_hyperbola_ident hy]
  set u := ⌊Real.sqrt y⌋₊
  have hu_le : (u : ℝ) ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg y)
  have hsqrt_lt : Real.sqrt y < (u : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt y)
  have hsqrt_ge1 : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr hy
  have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
  set E : ℝ → ℝ := fun z ↦ (∑ k ∈ Finset.Ioc 0 ⌊z⌋₊, Real.log k) - (z * Real.log z - z)
  have herr1 : |∑ b ∈ Finset.Ioc 0 u, E (y / b)| ≤ Real.sqrt y * (Real.log y + 3) := by
    calc |∑ b ∈ Finset.Ioc 0 u, E (y / b)|
        ≤ ∑ b ∈ Finset.Ioc 0 u, |E (y / b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ Finset.Ioc 0 u, (Real.log y + 3) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          have hb1 : 1 ≤ b := (Finset.mem_Ioc.mp hb).1
          have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
          have hb_le_y : (b : ℝ) ≤ y :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hb).2).trans
              (hu_le.trans (sqrt_le_of_one_le hy))
          have hE := sum_Ioc_log_err_le ((one_le_div hbpos).mpr hb_le_y)
          have hlog_div : Real.log (y / b) ≤ Real.log y :=
            Real.log_le_log (div_pos (by linarith) hbpos)
              (div_le_self (by linarith) (by exact_mod_cast hb1))
          dsimp [E]; linarith
      _ = (u : ℝ) * (Real.log y + 3) := by simp [Nat.card_Ioc]; ring
      _ ≤ Real.sqrt y * (Real.log y + 3) := by gcongr
  have herr2 : |∑ a ∈ Finset.Ioc 0 u, Real.log a * (y / a - (⌊y / a⌋₊ : ℝ))| ≤
      Real.sqrt y * Real.log y := by
    calc |∑ a ∈ Finset.Ioc 0 u, Real.log a * (y / a - (⌊y / a⌋₊ : ℝ))|
        ≤ ∑ a ∈ Finset.Ioc 0 u, |Real.log a * (y / a - (⌊y / a⌋₊ : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Finset.Ioc 0 u, Real.log y := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha1 : 1 ≤ a := (Finset.mem_Ioc.mp ha).1
          have hapos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
          have ha_le_y : (a : ℝ) ≤ y :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp ha).2).trans
              (hu_le.trans (sqrt_le_of_one_le hy))
          have hfl_nn : 0 ≤ y / a - (⌊y / a⌋₊ : ℝ) := by
            linarith [Nat.floor_le (by positivity : 0 ≤ y / a)]
          have hfl_le : y / a - (⌊y / a⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (y / a)]
          rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast ha1)),
            abs_of_nonneg hfl_nn]
          exact (mul_le_mul_of_nonneg_left hfl_le
            (Real.log_nonneg (by exact_mod_cast ha1))).trans
            (by rw [mul_one]; exact Real.log_le_log hapos ha_le_y)
      _ = (u : ℝ) * Real.log y := by simp [Nat.card_Ioc]
      _ ≤ Real.sqrt y * Real.log y := by gcongr
  have hharm := hc hsqrt_ge1
  rw [Real.log_sqrt (by linarith)] at hharm
  have h1 : |y * (Real.log y - 1) * (∑ b ∈ Finset.Ioc 0 u, (b : ℝ)⁻¹) -
      y * (Real.log y - 1) * (Real.log y / 2 + c)| ≤ 2 * Real.sqrt y * (Real.log y + 1) := by
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < y)]
    have hlog1 : |Real.log y - 1| ≤ Real.log y + 1 := by rw [abs_le]; constructor <;> linarith
    calc y * |Real.log y - 1| * |(∑ b ∈ Finset.Ioc 0 u, (b : ℝ)⁻¹) - (Real.log y / 2 + c)|
        ≤ y * (Real.log y + 1) * (2 / Real.sqrt y) := by gcongr
      _ = 2 * Real.sqrt y * (Real.log y + 1) := by
          have hspos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
          field_simp [hspos.ne']; linarith
  have herr3 : |(∑ a ∈ Finset.Ioc 0 u, Real.log a) - (Real.sqrt y * Real.log y / 2 - Real.sqrt y)| ≤
      Real.log y + 3 := by
    have h := sum_Ioc_log_err_le hsqrt_ge1
    rw [Real.log_sqrt (by linarith)] at h
    have hhalf : Real.log y / 2 + 3 ≤ Real.log y + 3 := by linarith
    simpa [u, mul_div_assoc] using h.trans hhalf
  have h2 : |(u : ℝ) * (∑ a ∈ Finset.Ioc 0 u, Real.log a) -
      Real.sqrt y * (Real.sqrt y * Real.log y / 2 - Real.sqrt y)| ≤
      2 * Real.sqrt y * Real.log y + 3 * Real.sqrt y := by
    have hsum_nn : 0 ≤ ∑ a ∈ Finset.Ioc 0 u, Real.log a :=
      Finset.sum_nonneg fun a ha ↦ Real.log_nonneg (by exact_mod_cast (Finset.mem_Ioc.mp ha).1)
    have hsum_ub : (∑ a ∈ Finset.Ioc 0 u, Real.log a) ≤ Real.sqrt y * Real.log y := by
      calc (∑ a ∈ Finset.Ioc 0 u, Real.log a)
          ≤ ∑ _a ∈ Finset.Ioc 0 u, Real.log y := by
            refine Finset.sum_le_sum fun a ha ↦ Real.log_le_log
              (Nat.cast_pos.mpr (Finset.mem_Ioc.mp ha).1) ?_
            exact (Nat.cast_le.mpr (Finset.mem_Ioc.mp ha).2).trans
              (hu_le.trans (sqrt_le_of_one_le hy))
        _ = (u : ℝ) * Real.log y := by simp [Nat.card_Ioc]
        _ ≤ Real.sqrt y * Real.log y := by gcongr
    have hdiff_u : |(u : ℝ) * (∑ a ∈ Finset.Ioc 0 u, Real.log a) -
        Real.sqrt y * (∑ a ∈ Finset.Ioc 0 u, Real.log a)| ≤ Real.sqrt y * Real.log y := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hsum_nn]
      have habs_u : |(u : ℝ) - Real.sqrt y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc |(u : ℝ) - Real.sqrt y| * ∑ a ∈ Finset.Ioc 0 u, Real.log a
          ≤ 1 * (Real.sqrt y * Real.log y) := by gcongr
        _ = Real.sqrt y * Real.log y := one_mul _
    have hdiff_s : |Real.sqrt y * (∑ a ∈ Finset.Ioc 0 u, Real.log a) -
        Real.sqrt y * (Real.sqrt y * Real.log y / 2 - Real.sqrt y)| ≤
        Real.sqrt y * (Real.log y + 3) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg y)]
      gcongr
    linarith [abs_sub_le ((u : ℝ) * ∑ a ∈ Finset.Ioc 0 u, Real.log a)
      (Real.sqrt y * ∑ a ∈ Finset.Ioc 0 u, Real.log a)
      (Real.sqrt y * (Real.sqrt y * Real.log y / 2 - Real.sqrt y))]
  have halg : y * (Real.log y - 1) * (Real.log y / 2 + c) -
      Real.sqrt y * (Real.sqrt y * Real.log y / 2 - Real.sqrt y) =
      1 / 2 * y * Real.log y ^ 2 + (c - 1) * y * Real.log y + (1 - c) * y := by
    calc y * (Real.log y - 1) * (Real.log y / 2 + c) -
          Real.sqrt y * (Real.sqrt y * Real.log y / 2 - Real.sqrt y)
        = y * (Real.log y - 1) * (Real.log y / 2 + c) -
            (Real.sqrt y * Real.sqrt y) * (Real.log y / 2 - 1) := by ring
      _ = y * (Real.log y - 1) * (Real.log y / 2 + c) - y * (Real.log y / 2 - 1) := by rw [hsq]
      _ = 1 / 2 * y * Real.log y ^ 2 + (c - 1) * y * Real.log y + (1 - c) * y := by ring
  rw [abs_le] at herr1 herr2 h1 h2 ⊢
  constructor <;> nlinarith

private lemma selberg_aux_bound {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : ∀ {x : ℝ}, 1 ≤ x → |(∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, (k : ℝ)⁻¹) - (Real.log x + c)| ≤ 2 / x)
    {y : ℝ} (hy : 1 ≤ y) :
    let G : ArithmeticFunction ℝ :=
      log.pmul log - (2 : ℝ) • (log * (ζ : ArithmeticFunction ℝ)) +
        (2 * c) • ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) -
        (4 * c ^ 2) • (ζ : ArithmeticFunction ℝ)
    |∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, G k| ≤ 600 * y ^ (3 / 4 : ℝ) := by
  intro G
  have hsumG : (∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, G k) =
      ((∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, Real.log k ^ 2) -
        (y * Real.log y ^ 2 - 2 * y * Real.log y + 2 * y)) -
        2 * ((∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, (log * (ζ : ArithmeticFunction ℝ)) k) -
          (1 / 2 * y * Real.log y ^ 2 + (c - 1) * y * Real.log y + (1 - c) * y)) +
        (2 * c) * ((∑ k ∈ Finset.Ioc 0 ⌊y⌋₊,
          ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) k) -
          (y * Real.log y + (2 * c - 1) * y)) -
        (4 * c ^ 2) * ((⌊y⌋₊ : ℝ) - y) := by
    have hterm : ∀ k ∈ Finset.Ioc 0 ⌊y⌋₊, G k =
        Real.log k ^ 2 - 2 * (log * (ζ : ArithmeticFunction ℝ)) k +
          (2 * c) * ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) k -
          (4 * c ^ 2) * 1 := by
      intro k hk
      simp only [G, sub_apply, add_apply, smul_apply, smul_eq_mul, pmul_apply, log_apply,
        natCoe_apply, zeta_apply_ne (Finset.mem_Ioc.mp hk).1.ne', Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]
    ring
  have hlogsq_err : |(∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, Real.log k ^ 2) -
      (y * Real.log y ^ 2 - 2 * y * Real.log y + 2 * y)| ≤ 18 * (Real.log y + 1) ^ 2 := by
    by_cases hy2 : y < 2
    · have hfl : ⌊y⌋₊ = 1 :=
        (Nat.floor_eq_iff (by linarith)).mpr ⟨by exact_mod_cast hy, by exact_mod_cast hy2⟩
      have hIoc1 : Finset.Ioc 0 1 = {1} := by ext k; simp
      rw [hfl, hIoc1, Finset.sum_singleton, Nat.cast_one, Real.log_one, zero_pow two_ne_zero]
      have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
      have hlog1 : Real.log y ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < y)]
      rw [abs_le]; constructor <;> nlinarith
    · push Not at hy2
      obtain ⟨hl, hu⟩ := sum_Ioc_log_sq_bounds hy2
      have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
      rw [abs_le]; constructor <;> nlinarith
  have h1 := log_conv_zeta_hyperbola_bound hc hy
  have h2 := divisor_sum_hyperbola_bound hc hy
  have hy_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlog1_rpow := log_add_one_le_four_rpow hy
  have hprod34 : Real.sqrt y * y ^ (1 / 4 : ℝ) = y ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith : 0 < y)]; norm_num
  have hy34_ge1 : 1 ≤ y ^ (3 / 4 : ℝ) := Real.one_le_rpow hy (by norm_num)
  have hy24 : y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) = Real.sqrt y := by
    rw [← Real.rpow_add (by linarith : 0 < y), Real.sqrt_eq_rpow]; norm_num
  have hsq_rpow : (Real.log y + 1) ^ 2 ≤ 16 * y ^ (3 / 4 : ℝ) := by
    calc (Real.log y + 1) ^ 2 ≤ (4 * y ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
      _ = 16 * Real.sqrt y := by rw [← hy24]; ring
      _ ≤ 16 * (Real.sqrt y * y ^ (1 / 4 : ℝ)) := by
          nlinarith [Real.one_le_rpow hy (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      _ = 16 * y ^ (3 / 4 : ℝ) := by rw [hprod34]
  have h2_rpow : Real.sqrt y ≤ y ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  have h1_rpow : Real.sqrt y * (Real.log y + 1) ≤ 4 * y ^ (3 / 4 : ℝ) := by
    calc Real.sqrt y * (Real.log y + 1) ≤ Real.sqrt y * (4 * y ^ (1 / 4 : ℝ)) := by gcongr
      _ = 4 * y ^ (3 / 4 : ℝ) := by rw [← hprod34]; ring
  have hcomb : |∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, G k| ≤
      |(∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, Real.log k ^ 2) -
        (y * Real.log y ^ 2 - 2 * y * Real.log y + 2 * y)| +
      2 * |(∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, (log * (ζ : ArithmeticFunction ℝ)) k) -
        (1 / 2 * y * Real.log y ^ 2 + (c - 1) * y * Real.log y + (1 - c) * y)| +
      2 * c * |(∑ k ∈ Finset.Ioc 0 ⌊y⌋₊,
        ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) k) -
        (y * Real.log y + (2 * c - 1) * y)| +
      4 * c ^ 2 * |(⌊y⌋₊ : ℝ) - y| := by
    rw [hsumG]
    set A := (∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, Real.log k ^ 2) -
      (y * Real.log y ^ 2 - 2 * y * Real.log y + 2 * y)
    set B := (∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, (log * (ζ : ArithmeticFunction ℝ)) k) -
      (1 / 2 * y * Real.log y ^ 2 + (c - 1) * y * Real.log y + (1 - c) * y)
    set D := (∑ k ∈ Finset.Ioc 0 ⌊y⌋₊,
      ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) k) -
      (y * Real.log y + (2 * c - 1) * y)
    set E := (⌊y⌋₊ : ℝ) - y
    calc |A - 2 * B + 2 * c * D - 4 * c ^ 2 * E|
        ≤ |A - 2 * B + 2 * c * D| + |4 * c ^ 2 * E| := abs_sub _ _
      _ ≤ |A - 2 * B| + |2 * c * D| + |4 * c ^ 2 * E| := by gcongr; exact abs_add_le _ _
      _ ≤ |A| + |2 * B| + |2 * c * D| + |4 * c ^ 2 * E| := by gcongr; exact abs_sub _ _
      _ = |A| + 2 * |B| + 2 * c * |D| + 4 * c ^ 2 * |E| := by
          simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * c),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * c ^ 2)]
  have hfl_abs : |(⌊y⌋₊ : ℝ) - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc_term : 2 * c * |∑ k ∈ Finset.Ioc 0 ⌊y⌋₊,
      ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) k -
        (y * Real.log y + (2 * c - 1) * y)| ≤ 24 * y ^ (3 / 4 : ℝ) := by
    calc 2 * c * _ ≤ 2 * 1 * (12 * Real.sqrt y) := by gcongr
      _ ≤ 24 * y ^ (3 / 4 : ℝ) := by linarith
  have h4c_term : 4 * c ^ 2 * |(⌊y⌋₊ : ℝ) - y| ≤ 4 * y ^ (3 / 4 : ℝ) := by
    calc 4 * c ^ 2 * |(⌊y⌋₊ : ℝ) - y| ≤ 4 * 1 * 1 := by gcongr; nlinarith
      _ ≤ 4 * y ^ (3 / 4 : ℝ) := by linarith
  linarith

/-- Selberg's asymptotic formula:
$\sum_{1 \le n \le x} \Lambda_2(n) = 2 x \log x + \mathcal{O}(x)$. -/
theorem sum_Ioc_selbergLambdaTwo_sub_isBigO :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, selbergLambdaTwo n) - 2 * x * Real.log x)
      =O[atTop] (fun x : ℝ ↦ x) := by
  obtain ⟨c, hc0, hc1, hc⟩ := sum_Ioc_inv_asymp
  let G : ArithmeticFunction ℝ :=
    log.pmul log - (2 : ℝ) • (log * (ζ : ArithmeticFunction ℝ)) +
      (2 * c) • ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) -
      (4 * c ^ 2) • (ζ : ArithmeticFunction ℝ)
  have hmuG : (μ : ArithmeticFunction ℝ) * G =
      selbergLambdaTwo - (2 : ℝ) • log + (2 * c) • (ζ : ArithmeticFunction ℝ) -
        (4 * c ^ 2) • (1 : ArithmeticFunction ℝ) := by
    dsimp only [G]
    rw [mul_sub, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      ← mul_assoc (μ : ArithmeticFunction ℝ) log (ζ : ArithmeticFunction ℝ),
      mul_comm (μ : ArithmeticFunction ℝ) log,
      mul_assoc log (μ : ArithmeticFunction ℝ) (ζ : ArithmeticFunction ℝ),
      coe_moebius_mul_coe_zeta, mul_one,
      ← mul_assoc (μ : ArithmeticFunction ℝ) (ζ : ArithmeticFunction ℝ) (ζ : ArithmeticFunction ℝ),
      coe_moebius_mul_coe_zeta, one_mul]
    rfl
  refine IsBigO.of_bound 2500 ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ x))
  have hconv : (∑ n ∈ Finset.Ioc 0 N, ((μ : ArithmeticFunction ℝ) * G) n) =
      ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, G k := by
    simpa [N, intCoe_apply] using sum_Ioc_mul_eq (μ : ArithmeticFunction ℝ) G (by linarith)
  have hleft : (∑ n ∈ Finset.Ioc 0 N, ((μ : ArithmeticFunction ℝ) * G) n) =
      (∑ n ∈ Finset.Ioc 0 N, selbergLambdaTwo n) -
        2 * (∑ n ∈ Finset.Ioc 0 N, Real.log n) + (2 * c) * (N : ℝ) - 4 * c ^ 2 := by
    rw [hmuG]
    have hterm : ∀ n ∈ Finset.Ioc 0 N,
        (selbergLambdaTwo - (2 : ℝ) • log + (2 * c) • (ζ : ArithmeticFunction ℝ) -
          (4 * c ^ 2) • (1 : ArithmeticFunction ℝ)) n =
          selbergLambdaTwo n - 2 * Real.log n + (2 * c) * 1 -
            (4 * c ^ 2) * (if n = 1 then (1 : ℝ) else 0) := by
      intro n hn
      simp [smul_eq_mul, natCoe_apply, zeta_apply_ne (Finset.mem_Ioc.mp hn).1.ne',
        ArithmeticFunction.one_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]
    have h1_sum : (∑ n ∈ Finset.Ioc 0 N, if n = 1 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Ioc.mpr ⟨zero_lt_one, hN1⟩)]
    rw [h1_sum]; ring
  have hmuG_bound : |∑ n ∈ Finset.Ioc 0 N, ((μ : ArithmeticFunction ℝ) * G) n| ≤ 2400 * x := by
    rw [hconv]
    calc |∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, G k|
        ≤ ∑ d ∈ Finset.Ioc 0 N, |(μ d : ℝ) * ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, G k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Ioc 0 N, 600 * (x / d) ^ (3 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hd).1
          have hd_le_x : (d : ℝ) ≤ x :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le (by linarith))
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          rw [abs_mul]
          exact (mul_le_mul hmu
            (selberg_aux_bound hc0 hc1 hc ((one_le_div hdpos).mpr hd_le_x))
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = 600 * x ^ (3 / 4 : ℝ) * ∑ d ∈ Finset.Ioc 0 N, (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hd).1
          rw [Real.div_rpow (by linarith) hdpos.le, Real.rpow_neg hdpos.le]; ring
      _ ≤ 600 * x ^ (3 / 4 : ℝ) * ((N : ℝ) ^ (1 - (3 / 4 : ℝ)) / (1 - (3 / 4 : ℝ))) := by
          gcongr; exact sum_Ioc_rpow_neg_le (by norm_num) (by norm_num) N
      _ ≤ 2400 * x := by
          rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]
          have hNpow : (N : ℝ) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.floor_le (by linarith)) (by norm_num)
          have hxx : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
            rw [← Real.rpow_add (by linarith : 0 < x)]; norm_num
          nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ x) (3 / 4 : ℝ)]
  have herr_log := sum_Ioc_log_err_le (by linarith : 1 ≤ x)
  rw [abs_le] at herr_log
  have hlog_le_x : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  rw [hleft, abs_le] at hmuG_bound
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < x), abs_le]
  constructor <;> nlinarith

/-! ### Abel Summation for `Λ + selbergTheta` -/

private lemma integral_sum_Ioc_selbergLambdaTwo_div_isBigO :
    (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x,
      (∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k) / (t * Real.log t ^ 2))
      =O[atTop] (fun x : ℝ ↦ x / Real.log x) := by
  obtain ⟨C, _, hC⟩ := sum_Ioc_selbergLambdaTwo_sub_isBigO.exists_pos
  have hC_ev := hC.bound
  rw [eventually_atTop] at hC_ev
  obtain ⟨X₀, hX₀⟩ := hC_ev
  let M : ℝ := max 2 X₀
  have hM2 : 2 ≤ M := le_max_left 2 X₀
  have hint_fn : ∀ x : ℝ, 2 ≤ x →
      IntervalIntegrable
        (fun t : ℝ ↦ (∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k) / (t * Real.log t ^ 2))
        volume 2 x := by
    intro x hx
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx, ← integrableOn_Icc_iff_integrableOn_Ioc]
    have hsplit : (fun t : ℝ ↦
        (∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k) / (t * Real.log t ^ 2)) =
        fun t : ℝ ↦ (t * Real.log t ^ 2)⁻¹ *
          ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, selbergLambdaTwo k := by
      ext t
      have h0 : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Ioc 0 ⌊t⌋₊) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add, div_eq_inv_mul]
    rw [hsplit]
    refine integrableOn_mul_sum_Icc (c := fun k ↦ selbergLambdaTwo k) zero_le_two ?_
    refine ContinuousOn.integrableOn_Icc fun t ht ↦ ?_
    have ht2 : 2 ≤ t := ht.1
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  let I₀ : ℝ := ∫ t in (2 : ℝ)..M,
    |(∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k) / (t * Real.log t ^ 2)|
  have h1 : (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x,
      (∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k) / (t * Real.log t ^ 2))
      =O[atTop] (fun x : ℝ ↦
        I₀ + (2 * Real.log x + C) * ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop M] with x hxM
    have hx2 : 2 ≤ x := hM2.trans hxM
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have habs : |∫ t in (2 : ℝ)..x,
        (∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k) / (t * Real.log t ^ 2)| ≤
        ∫ t in (2 : ℝ)..x,
          |(∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k) / (t * Real.log t ^ 2)| :=
      intervalIntegral.abs_integral_le_integral_abs hx2
    have hsub_uIcc : Set.uIcc M x ⊆ Set.uIcc (2 : ℝ) x := by
      rw [Set.uIcc_of_le hxM, Set.uIcc_of_le hx2]
      exact Set.Icc_subset_Icc_left hM2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_fn M hM2).abs ((hint_fn x hx2).abs.mono_set hsub_uIcc)] at habs
    have htail : (∫ t in M..x,
        |(∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k) / (t * Real.log t ^ 2)|) ≤
        (2 * Real.log x + C) * ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
      calc (∫ t in M..x,
            |(∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k) / (t * Real.log t ^ 2)|)
          ≤ ∫ t in M..x, (2 * Real.log x + C) * (1 / Real.log t ^ 2) := by
            refine intervalIntegral.integral_mono_on hxM
              ((hint_fn x hx2).abs.mono_set hsub_uIcc)
              ((Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith)).const_mul
                _)
              fun t ht ↦ ?_
            have ht2 : 2 ≤ t := hM2.trans ht.1
            have htX : X₀ ≤ t := (le_max_right 2 X₀).trans ht.1
            have ht_pos : 0 < t := by linarith
            have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
            have hS := hX₀ t htX
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht_pos] at hS
            have hS_ub : |∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k| ≤
                (2 * Real.log x + C) * t := by
              rw [abs_le] at hS ⊢
              have hlog_le : Real.log t ≤ Real.log x := Real.log_le_log ht_pos ht.2
              constructor <;> nlinarith
            rw [abs_div, abs_of_pos (by positivity : 0 < t * Real.log t ^ 2),
              div_le_iff₀ (by positivity)]
            calc |∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k|
                ≤ (2 * Real.log x + C) * t := hS_ub
              _ = (2 * Real.log x + C) * (1 / Real.log t ^ 2) * (t * Real.log t ^ 2) := by
                  field_simp [hlogt_pos.ne']
        _ = (2 * Real.log x + C) * ∫ t in M..x, 1 / Real.log t ^ 2 :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (2 * Real.log x + C) * ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
            have hint1 := Chebyshev.intervalIntegrable_one_div_log_sq
              (by norm_num : (1 : ℝ) < 2) (by linarith : 1 < M)
            have hint2 := Chebyshev.intervalIntegrable_one_div_log_sq
              (by linarith : 1 < M) (by linarith : 1 < x)
            have h2M := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
            have hnonneg : 0 ≤ ∫ t in (2 : ℝ)..M, 1 / Real.log t ^ 2 :=
              intervalIntegral.integral_nonneg hM2 fun u _ ↦ by positivity
            have hle_int : (∫ t in M..x, 1 / Real.log t ^ 2) ≤
                ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by linarith
            exact mul_le_mul_of_nonneg_left hle_int (by positivity)
    have hI₀_nn : 0 ≤ I₀ := intervalIntegral.integral_nonneg hM2 fun u _ ↦ abs_nonneg _
    have hint_nn : 0 ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 :=
      intervalIntegral.integral_nonneg hx2 fun u _ ↦ by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (add_nonneg hI₀_nn (mul_nonneg (by positivity) hint_nn))]
    linarith
  refine h1.trans (IsBigO.add ?_ ?_)
  · refine IsBigO.of_bound (I₀ + 1) ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hI₀_nn : 0 ≤ I₀ := intervalIntegral.integral_nonneg hM2 fun u _ ↦ abs_nonneg _
    have hlog_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have h1_le : 1 ≤ x / Real.log x := (one_le_div hlog_pos).mpr hlog_le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hI₀_nn,
      abs_of_nonneg (by positivity : 0 ≤ x / Real.log x)]
    nlinarith
  · have hmul : (fun x : ℝ ↦ (2 * Real.log x + C) * ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2)
        =O[atTop] (fun x : ℝ ↦ (2 * Real.log x + C) * (x / Real.log x ^ 2)) :=
      (isBigO_refl _ _).mul Chebyshev.integral_one_div_log_sq_isBigO
    refine hmul.trans (IsBigO.of_bound (2 + 2 * C) ?_)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlog_ge : (1 : ℝ) / 2 ≤ Real.log x :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) hx)
    have hlog_pos : 0 < Real.log x := by linarith
    have hx_nn : 0 ≤ x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    calc (2 * Real.log x + C) * (x / Real.log x ^ 2)
        = 2 * (x / Real.log x) + C * (x / Real.log x ^ 2) := by field_simp [hlog_pos.ne']
      _ ≤ 2 * (x / Real.log x) + C * (2 * (x / Real.log x)) := by
          gcongr
          rw [sq, ← div_div, div_le_iff₀ hlog_pos]
          nlinarith [div_nonneg hx_nn hlog_pos.le]
      _ = (2 + 2 * C) * (x / Real.log x) := by ring

/-- Summatory asymptotic for $\Lambda + \vartheta$:
$\sum_{1 \le n \le x} (\Lambda(n) + \vartheta(n)) = 2 x + \mathcal{O}(x / \log x)$. -/
theorem sum_Ioc_vonMangoldt_add_selbergTheta_sub_isBigO :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ n + selbergTheta n)) - 2 * x)
      =O[atTop] (fun x : ℝ ↦ x / Real.log x) := by
  have habel : (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ n + selbergTheta n)) - 2 * x) =ᶠ[atTop]
      fun x : ℝ ↦
        ((∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, selbergLambdaTwo k) - 2 * x * Real.log x) / Real.log x +
          ∫ t in (2 : ℝ)..x,
            (∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k) / (t * Real.log t ^ 2) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hc0 : selbergLambdaTwo 0 = 0 := selbergLambdaTwo.map_zero
    have hc1 : selbergLambdaTwo 1 = 0 := by
      rw [selbergLambdaTwo_eq_vonMangoldt_mul_add]; simp [ArithmeticFunction.mul_apply]
    have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ (fun s : ℝ ↦ (Real.log s)⁻¹) t := by
      intro t ht
      exact (Real.differentiableAt_log (by linarith [ht.1])).inv
        (Real.log_pos (by linarith [ht.1])).ne'
    have hint : IntegrableOn (deriv (fun s : ℝ ↦ (Real.log s)⁻¹)) (Set.Icc (2 : ℝ) x) := by
      have hderiv_eq : Set.EqOn (deriv (fun s : ℝ ↦ (Real.log s)⁻¹))
          (fun s : ℝ ↦ -(s * Real.log s ^ 2)⁻¹) (Set.Icc (2 : ℝ) x) := by
        intro s hs
        have hs0 : s ≠ 0 := by linarith [hs.1]
        have hlogs : Real.log s ≠ 0 := (Real.log_pos (by linarith [hs.1])).ne'
        have hhd := ((Real.hasDerivAt_log hs0).inv hlogs).deriv
        change deriv (fun s ↦ (Real.log s)⁻¹) s = _ at hhd
        rw [hhd]; field_simp [hs0, hlogs]
      refine IntegrableOn.congr_fun ?_ hderiv_eq.symm measurableSet_Icc
      refine ContinuousOn.integrableOn_Icc fun t ht ↦ ?_
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
    have hsum_eq : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ n + selbergTheta n)) =
        ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log k)⁻¹ * selbergLambdaTwo k := by
      have h0 : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Ioc 0 ⌊x⌋₊) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [h0, Finset.sum_insert (by simp), hc0, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ioc.mp hk).1
      rcases eq_or_ne k 1 with rfl | hkne1
      · simp [hc1, selbergTheta_apply, ArithmeticFunction.mul_apply]
      · have hlogk : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
        rw [selbergLambdaTwo_eq_vonMangoldt_mul_add, ← selbergTheta_mul_log]
        field_simp [hlogk]; ring
    have hS_eq : ∀ t : ℝ, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, selbergLambdaTwo k) =
        ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k := by
      intro t
      have h0 : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Ioc 0 ⌊t⌋₊) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [h0, Finset.sum_insert (by simp), hc0, zero_add]
    have habel_raw := sum_mul_eq_sub_integral_mul₁
      (c := fun k ↦ selbergLambdaTwo k) hc0 hc1 x hdiff hint
    rw [hsum_eq, habel_raw, hS_eq x, intervalIntegral.integral_of_le (by linarith)]
    have hint_congr : (∫ t in Set.Ioc (2 : ℝ) x,
        deriv (fun s : ℝ ↦ (Real.log s)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, selbergLambdaTwo k) =
        -∫ t in Set.Ioc (2 : ℝ) x,
          (∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, selbergLambdaTwo k) / (t * Real.log t ^ 2) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hhd := ((Real.hasDerivAt_log ht_pos.ne').inv hlogt).deriv
      change deriv (fun s ↦ (Real.log s)⁻¹) t = _ at hhd
      rw [hhd, hS_eq t]; field_simp [ht_pos.ne', hlogt]
    rw [hint_congr]
    field_simp [hlogx_pos.ne']; ring
  refine (IsBigO.add ?_ integral_sum_Ioc_selbergLambdaTwo_div_isBigO).congr'
    habel.symm EventuallyEq.rfl
  simpa [div_eq_mul_inv] using sum_Ioc_selbergLambdaTwo_sub_isBigO.mul (isBigO_refl
    (fun x : ℝ ↦ (Real.log x)⁻¹) atTop)

end ArithmeticFunction
