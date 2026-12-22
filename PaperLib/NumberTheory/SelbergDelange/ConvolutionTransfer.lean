module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.LSeries.Basic

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Logarithmic and Natural Dirichlet Convolution Transfer

This module establishes quantitative and asymptotic Dirichlet convolution transfer theorems on
logarithmic and natural summatory scales: if $L(g, \sigma_0)$ converges absolutely at some real
$\sigma_0 < 1$, summatory asymptotics and logarithmic-scale error bounds for $a$ transfer to
$g * a$ with leading factor $L(g, 1) = \sum_{d = 1}^\infty g(d) / d$.

## Main declarations

- `ArithmeticFunction.sum_Icc_mul_eq_sum_sum`,
  `ArithmeticFunction.sum_Icc_mul_div_eq_sum_sum`
- `Real.log_rpow_le_of_sqrt_le`
- `ArithmeticFunction.LSeriesSummable_ofReal_iff_summable_norm_mul_rpow`,
  `ArithmeticFunction.LSeries_one_eq_tsum_div`
- `ArithmeticFunction.exists_norm_sum_Icc_mul_div_sub_le`
- `ArithmeticFunction.exists_norm_sum_Icc_mul_sub_le`,
  `ArithmeticFunction.tendsto_sum_Icc_mul`
-/

@[expose] public section

open scoped ArithmeticFunction Topology
open ArithmeticFunction
open Filter Finset Real
open Complex hiding exp log norm_natCast log_inv log_exp exp_zero exp_add dist_eq I

/-! ### Convolution Summatory Identities and Logarithmic Power Comparison -/

/-- Double-sum expansion of the Dirichlet convolution summatory function over $1 \le n \le x$:
$\sum_{1 \le n \le x} (f * g)(n) = \sum_{1 \le d \le x} f(d) \sum_{1 \le m \le x / d} g(m)$. -/
theorem ArithmeticFunction.sum_Icc_mul_eq_sum_sum {R : Type*} [Semiring R]
    (f g : ArithmeticFunction R) (x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (f * g) n = ∑ d ∈ Icc 1 ⌊x⌋₊, f d * ∑ m ∈ Icc 1 ⌊x / d⌋₊, g m := by
  have hIcc (N : ℕ) : Icc 1 N = Ioc 0 N := Icc_add_one_left_eq_Ioc 0 N
  rw [hIcc ⌊x⌋₊, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  exact sum_congr rfl fun d _ ↦ by rw [← hIcc, Nat.floor_div_natCast]

/-- Logarithmic-weight double-sum expansion of a Dirichlet convolution over $1 \le n \le x$:
$\sum_{1 \le n \le x} (f * g)(n) / n =
\sum_{1 \le d \le x} (f(d) / d) \sum_{1 \le m \le x / d} g(m) / m$. -/
theorem ArithmeticFunction.sum_Icc_mul_div_eq_sum_sum {𝕜 : Type*} [Semifield 𝕜]
    (f g : ArithmeticFunction 𝕜) (x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (f * g) n / (n : 𝕜) =
      ∑ d ∈ Icc 1 ⌊x⌋₊, (f d / (d : 𝕜)) * ∑ m ∈ Icc 1 ⌊x / d⌋₊, g m / (m : 𝕜) := by
  let f' : ArithmeticFunction 𝕜 := ⟨fun n ↦ f n / (n : 𝕜), by simp⟩
  let g' : ArithmeticFunction 𝕜 := ⟨fun n ↦ g n / (n : 𝕜), by simp⟩
  have hfg (n : ℕ) : (f * g) n / (n : 𝕜) = (f' * g') n := by
    rcases eq_or_ne n 0 with rfl | hn; · simp
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, sum_div]
    refine sum_congr rfl fun uv huv ↦ ?_
    simp only [f', g', coe_mk, div_mul_div_comm, ← Nat.cast_mul,
      (Nat.mem_divisorsAntidiagonal.mp huv).1]
  simp_rw [hfg]; exact sum_Icc_mul_eq_sum_sum f' g' x

/-- For any real exponent $e \in \mathbb{R}$ and reals $1 < x$ and $\sqrt{x} \le y \le x$,
$(\log y)^e \le 2^{|e|} (\log x)^e$. -/
theorem Real.log_rpow_le_of_sqrt_le (e : ℝ) {y x : ℝ} (hx : 1 < x) (hys : sqrt x ≤ y)
    (hyx : y ≤ x) : log y ^ e ≤ 2 ^ |e| * log x ^ e := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < log x := log_pos hx
  have hy0 : 0 < y := (sqrt_pos.mpr hx0).trans_le hys
  have hlo : (2 : ℝ)⁻¹ * log x ≤ log y := by
    simpa [log_sqrt hx0.le, div_eq_inv_mul] using log_le_log (sqrt_pos.mpr hx0) hys
  have hlogy : 0 < log y := lt_of_lt_of_le (by positivity) hlo
  rcases le_or_gt e 0 with he | he
  · exact (rpow_le_rpow_of_nonpos (by positivity) hlo he).trans_eq
      (by rw [mul_rpow (by positivity) hlogx.le, inv_rpow zero_le_two,
        ← rpow_neg zero_le_two, abs_of_nonpos he])
  · calc log y ^ e ≤ 1 * log x ^ e := by
          rw [one_mul]; exact rpow_le_rpow hlogy.le (log_le_log hy0 hyx) he.le
      _ ≤ 2 ^ |e| * log x ^ e :=
          mul_le_mul_of_nonneg_right (one_le_rpow one_le_two (abs_nonneg _)) (by positivity)

/-! ### Internal Arithmetic and Analytic Helpers -/

private lemma log_rpow_le_one_add_log (e : ℝ) {y x : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    log y ^ e ≤ (log 2 ^ (-|e|) + 1) * (1 + log x) ^ |e| := by
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hlo : log 2 ≤ log y := log_le_log zero_lt_two hy
  have hhi : log y ≤ 1 + log x := by linarith [log_le_log (by linarith) hyx]
  have hlogx : 0 < log x := hlog2.trans_le (hlo.trans (log_le_log (by linarith) hyx))
  rcases le_or_gt e 0 with he | he
  · calc log y ^ e ≤ log 2 ^ (-|e|) * 1 := by
          rw [abs_of_nonpos he, neg_neg, mul_one]; exact rpow_le_rpow_of_nonpos hlog2 hlo he
      _ ≤ (log 2 ^ (-|e|) + 1) * (1 + log x) ^ |e| :=
          mul_le_mul (by linarith) (one_le_rpow (by linarith) (abs_nonneg _)) zero_le_one
            (by positivity)
  · calc log y ^ e ≤ 1 * (1 + log x) ^ |e| := by
          rw [one_mul, abs_of_pos he]; exact rpow_le_rpow (hlog2.trans_le hlo).le hhi he.le
      _ ≤ (log 2 ^ (-|e|) + 1) * (1 + log x) ^ |e| :=
          mul_le_mul_of_nonneg_right (by linarith [rpow_pos_of_pos hlog2 (-|e|)]) (by positivity)

private lemma rpow_neg_mul_log_le {δ : ℝ} (hδ : 0 < δ) (α β : ℝ) {x : ℝ} (hx : 4 ≤ x) :
    x ^ (-δ) * (1 + log x) ^ α * log x ^ β ≤
      2 ^ |α| * (δ / (|α| + |β| + 1)) ^ (-(|α| + |β| + 1)) := by
  let m : ℝ := |α| + |β| + 1; have hm : 0 < m := by positivity
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ log x := by
    simpa using log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9] : exp 1 ≤ x)
  have hlog0 : 0 < log x := by linarith
  have h1 : (1 + log x) ^ α ≤ 2 ^ |α| * log x ^ |α| :=
    (rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self _)).trans
      ((rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _)).trans_eq
        (mul_rpow zero_le_two hlog0.le))
  have h2 : log x ^ β ≤ log x ^ (|β| + 1) :=
    rpow_le_rpow_of_exponent_le hlog1 (by linarith [le_abs_self β])
  have h3 : log x ^ m ≤ (δ / m) ^ (-m) * x ^ δ := by
    calc log x ^ m ≤ (x ^ (δ / m) / (δ / m)) ^ m :=
          rpow_le_rpow hlog0.le (log_le_rpow_div hx0.le (by positivity)) hm.le
      _ = (δ / m) ^ (-m) * x ^ δ := by
          rw [div_rpow (rpow_nonneg hx0.le _) (by positivity), ← rpow_mul hx0.le,
            div_mul_cancel₀ _ hm.ne', div_eq_mul_inv, ← rpow_neg (by positivity), mul_comm]
  have hcancel : x ^ (-δ) * x ^ δ = 1 := by rw [← rpow_add hx0, neg_add_cancel, rpow_zero]
  calc x ^ (-δ) * (1 + log x) ^ α * log x ^ β
      ≤ x ^ (-δ) * (2 ^ |α| * log x ^ |α|) * log x ^ (|β| + 1) := by gcongr
    _ = 2 ^ |α| * x ^ (-δ) * log x ^ m := by
        rw [mul_assoc, mul_assoc, ← rpow_add hlog0]; dsimp only [m]; ring_nf
    _ ≤ 2 ^ |α| * x ^ (-δ) * ((δ / m) ^ (-m) * x ^ δ) := by gcongr
    _ = 2 ^ |α| * (δ / m) ^ (-m) := by linear_combination 2 ^ |α| * (δ / m) ^ (-m) * hcancel

private lemma tendsto_rpow_neg_mul_log_atTop {δ : ℝ} (hδ : 0 < δ) (α β : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (-δ) * (1 + log x) ^ α * log x ^ β) atTop (𝓝 0) := by
  let C : ℝ := 2 ^ |α| * ((δ / 2) / (|α| + |β| + 1)) ^ (-(|α| + |β| + 1))
  refine squeeze_zero' ?_ ?_ (by simpa using (tendsto_rpow_neg_atTop (half_pos hδ)).const_mul C)
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have : 0 < log x := log_pos (by linarith); positivity
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hsplit : x ^ (-δ) = x ^ (-(δ / 2)) * x ^ (-(δ / 2)) := by
      rw [← rpow_add (by linarith)]; congr 1; ring
    rw [hsplit, show x ^ (-(δ / 2)) * x ^ (-(δ / 2)) * (1 + log x) ^ α * log x ^ β =
      (x ^ (-(δ / 2)) * (1 + log x) ^ α * log x ^ β) * x ^ (-(δ / 2)) by ring]
    exact mul_le_mul_of_nonneg_right (rpow_neg_mul_log_le (half_pos hδ) α β hx) (by positivity)

/-! ### Logarithmic and Natural Dirichlet Convolution Transfer Theorems -/

/-- For any arithmetic function $g : \mathbb{N} \to \mathbb{C}$ and real $\sigma_0 \in \mathbb{R}$,
`LSeriesSummable (g ·) σ₀` holds iff $\sum_{d=0}^\infty \|g(d)\|\,d^{-\sigma_0} < \infty$. -/
theorem ArithmeticFunction.LSeriesSummable_ofReal_iff_summable_norm_mul_rpow
    (g : ArithmeticFunction ℂ) (σ₀ : ℝ) :
    LSeriesSummable (g ·) (σ₀ : ℂ) ↔ Summable (fun d : ℕ ↦ ‖g d‖ * (d : ℝ) ^ (-σ₀)) := by
  rw [LSeriesSummable, ← summable_norm_iff]; refine summable_congr fun d ↦ ?_
  rcases eq_or_ne d 0 with rfl | hd; · simp
  rw [LSeries.norm_term_eq, ite_eq_right hd, ofReal_re, div_eq_mul_inv, ← rpow_neg d.cast_nonneg]

/-- At $s = 1$, $L(g, 1) = \sum_{d=0}^\infty g(d) / d$ for every complex arithmetic function $g$. -/
theorem ArithmeticFunction.LSeries_one_eq_tsum_div (g : ArithmeticFunction ℂ) :
    LSeries (g ·) 1 = ∑' d : ℕ, g d / (d : ℂ) := by
  rw [LSeries]; congr 1 with d
  rcases eq_or_ne d 0 with rfl | hd; · simp
  rw [LSeries.term_of_ne_zero hd, cpow_one]

private lemma exists_norm_cpow_log_div_sub_le (w : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 4 ≤ x → ∀ d ∈ Icc 1 ⌊sqrt x⌋₊,
      ‖(log (x / (d : ℝ)) : ℂ) ^ w - (log x : ℂ) ^ w‖ ≤ C * log x ^ (w.re - 1) * log (d : ℝ) := by
  let M : ℝ := ‖w‖ * 2 ^ |w.re - 1|
  have h1_sub : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), ‖(1 - (u : ℂ)) ^ w - 1‖ ≤ M * u := fun u hu ↦ by
    let f : ℝ → ℂ := fun t ↦ Complex.exp (w * (log (1 - t) : ℂ)) - 1
    let f' : ℝ → ℂ := fun t ↦ Complex.exp (w * (log (1 - t) : ℂ)) * (w * (-(1 - t)⁻¹ : ℝ))
    have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f (f' t) t := fun t ht ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hd2 : HasDerivAt (fun s : ℝ ↦ log (1 - s)) (-(1 - t)⁻¹) t := by
        simpa [div_eq_mul_inv] using hd1.log (by linarith [ht.2])
      exact ((hd2.ofReal_comp.const_mul w).cexp).sub_const 1
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) u, ‖f' t‖ ≤ M := fun t ht ↦ by
      have ht_half : t ≤ 1 / 2 := ht.2.le.trans hu.2; have h1t : 0 < 1 - t := by linarith
      rw [norm_mul, norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
        norm_real, norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr h1t), mul_comm w.re,
        ← rpow_def_of_pos h1t, mul_left_comm _ ‖w‖, ← rpow_neg_one (1 - t), ← rpow_add h1t,
        ← sub_eq_add_neg]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
      rcases le_or_gt (w.re - 1) 0 with hre | hre
      · exact (rpow_le_rpow_of_nonpos (by positivity) (by linarith : (2 : ℝ)⁻¹ ≤ 1 - t)
          hre).trans_eq (by rw [inv_rpow zero_le_two, ← rpow_neg zero_le_two, abs_of_nonpos hre])
      · exact (rpow_le_rpow h1t.le (by linarith [ht.1] : 1 - t ≤ 1) hre.le).trans
          (by rw [one_rpow]; exact one_le_rpow one_le_two (abs_nonneg _))
    have h1u : 0 < 1 - u := by linarith [hu.2]
    rw [(show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr h1u.ne'), ← ofReal_log h1u.le, mul_comm]
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun t ht ↦ (hf_deriv t ⟨ht.1, ht.2.trans hu.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf_deriv t ⟨ht.1, ht.2.le.trans hu.2⟩).hasDerivWithinAt) (by simp [f])
      (Continuous.continuousOn (by fun_prop : Continuous fun s : ℝ ↦ M * s))
      (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul M).hasDerivWithinAt) hbound
      (Set.right_mem_Icc.mpr hu.1)
  refine ⟨M, by positivity, fun x hx d hd ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < log x := log_pos (by linarith)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
  have hd_sqrt : (d : ℝ) ≤ sqrt x := (Nat.le_floor_iff (sqrt_nonneg x)).mp (mem_Icc.mp hd).2
  let u : ℝ := log (d : ℝ) / log x
  have hu_mem : u ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨div_nonneg (log_natCast_nonneg d) hlogx_pos.le,
      (div_le_iff₀ hlogx_pos).mpr (by
        have := log_le_log hd_pos hd_sqrt; rw [log_sqrt hx_pos.le] at this; linarith)⟩
  rw [show log (x / (d : ℝ)) = log x * (1 - u) by
      simp only [u]; rw [log_div hx_pos.ne' hd_pos.ne']; field_simp [hlogx_pos.ne'],
    ofReal_mul, ofReal_mul_cpow hlogx_pos.le,
    ofReal_sub, ofReal_one, ← mul_sub_one, norm_mul, norm_cpow_eq_rpow_re_of_pos hlogx_pos]
  calc log x ^ w.re * ‖(1 - (u : ℂ)) ^ w - 1‖
      ≤ log x ^ w.re * (M * (log (d : ℝ) / log x)) :=
        mul_le_mul_of_nonneg_left (h1_sub u hu_mem) (by positivity)
    _ = M * (log x ^ w.re * log x ^ (-1 : ℝ)) * log (d : ℝ) := by rw [rpow_neg_one]; ring
    _ = M * log x ^ (w.re - 1) * log (d : ℝ) := by rw [← rpow_add hlogx_pos, ← sub_eq_add_neg]

private lemma LSeriesSummable_transfer_bounds {g : ArithmeticFunction ℂ} {σ₀ : ℝ} (hσ₀ : σ₀ < 1)
    (hg : LSeriesSummable (g ·) (σ₀ : ℂ)) :
    ∃ δ : ℝ, 0 < δ ∧ Summable (fun d : ℕ ↦ ‖g d‖ / (d : ℝ)) ∧
      Summable (fun d : ℕ ↦ ‖g d‖ * log (d : ℝ) / (d : ℝ)) ∧
      ∃ C_g : ℝ, 0 ≤ C_g ∧ ∀ x : ℝ, 1 ≤ x →
        (∑ d ∈ Ioc ⌊sqrt x⌋₊ ⌊x⌋₊, ‖g d‖ / (d : ℝ) ≤ C_g * x ^ (-δ)) ∧
        (‖LSeries (g ·) 1 - ∑ d ∈ Icc 1 ⌊sqrt x⌋₊, g d / (d : ℂ)‖ ≤ C_g * x ^ (-δ)) := by
  let σ₁ : ℝ := max σ₀ (1 / 2); have hσ₁_lt : σ₁ < 1 := max_lt hσ₀ (by norm_num)
  have hg₁ : LSeriesSummable (g ·) (σ₁ : ℂ) := hg.of_re_le_re (by simp [σ₁])
  let δ : ℝ := (1 - σ₁) / 2; have hδ : 0 < δ := by positivity
  have hg_one : LSeriesSummable (g ·) 1 := hg₁.of_re_le_re (by simp [hσ₁_lt.le])
  have hsum_div : Summable (fun d : ℕ ↦ ‖g d‖ / (d : ℝ)) := hg_one.norm.congr fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd <;> simp [*]
  have hsum_log : Summable (fun d : ℕ ↦ ‖g d‖ * log (d : ℝ) / (d : ℝ)) := by
    have habs : LSeries.abscissaOfAbsConv (g ·) < (1 : ℂ).re :=
      lt_of_le_of_lt hg₁.abscissaOfAbsConv_le (by exact_mod_cast hσ₁_lt)
    refine (LSeriesSummable_logMul_of_lt_re habs).norm.congr fun d ↦ ?_
    rcases eq_or_ne d 0 with rfl | hd; · simp
    rw [LSeries.norm_term_eq, ite_eq_right hd, one_re, rpow_one, LSeries.logMul, norm_mul, mul_comm,
      ← ofReal_natCast, ← ofReal_log d.cast_nonneg, norm_real,
      Real.norm_of_nonneg (log_natCast_nonneg d)]
  let C_g : ℝ := ∑' d : ℕ, ‖LSeries.term (g ·) (σ₁ : ℂ) d‖
  refine ⟨δ, hδ, hsum_div, hsum_log, C_g, tsum_nonneg fun _ ↦ norm_nonneg _, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hterm_tail (d : ℕ) (hd : ⌊sqrt x⌋₊ < d) :
      ‖g d‖ / (d : ℝ) ≤ x ^ (-δ) * ‖LSeries.term (g ·) (σ₁ : ℂ) d‖ := by
    have hd0 : d ≠ 0 := by omega
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have hpow : x ^ δ ≤ (d : ℝ) ^ (1 - σ₁) := by
      simpa [sqrt_eq_rpow, ← rpow_mul hx_pos.le,
        show (2 : ℝ)⁻¹ * (1 - σ₁) = δ by dsimp only [δ]; ring] using
        rpow_le_rpow (sqrt_nonneg x) (Nat.lt_of_floor_lt hd).le (by linarith : 0 ≤ 1 - σ₁)
    have hinv : (d : ℝ) ^ (σ₁ - 1) ≤ x ^ (-δ) := by
      simpa [← rpow_neg hx_pos.le, ← rpow_neg hd_pos.le, neg_sub] using
        inv_anti₀ (rpow_pos_of_pos hx_pos δ) hpow
    rw [LSeries.norm_term_eq, ite_eq_right hd0, ofReal_re]
    exact (le_of_eq (by rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_left_comm ‖g d‖,
      ← rpow_neg hd_pos.le, ← rpow_add hd_pos, (show σ₁ - 1 + -σ₁ = -1 by ring),
      rpow_neg_one])).trans (mul_le_mul_of_nonneg_right hinv (by positivity))
  refine ⟨((sum_le_sum fun d hd ↦ hterm_tail d (mem_Ioc.mp hd).1).trans
    ((hg₁.norm.mul_left _).sum_le_tsum _ fun _ _ ↦ by positivity)).trans_eq
    (by rw [tsum_mul_left, mul_comm]), ?_⟩
  let s := Icc 1 ⌊sqrt x⌋₊
  let f_head : ℕ → ℂ := fun d ↦ if d ∈ s then LSeries.term (g ·) 1 d else 0
  let f_tail : ℕ → ℂ := fun d ↦ if d ∈ s then 0 else LSeries.term (g ·) 1 d
  have hf_head_sum : Summable f_head := summable_of_ne_finset_zero fun d hd ↦ ite_eq_right hd
  have hf_tail_norm (d : ℕ) : ‖f_tail d‖ ≤ x ^ (-δ) * ‖LSeries.term (g ·) (σ₁ : ℂ) d‖ := by
    simp only [f_tail]; split_ifs with hd
    · rw [norm_zero]; positivity
    · rcases eq_or_ne d 0 with rfl | hd0; · simp
      simpa [hd0] using hterm_tail d (by
        by_contra hle
        exact hd (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hd0, not_lt.mp hle⟩))
  have hf_tail_sum : Summable f_tail :=
    .of_norm ((hg₁.norm.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_tail_norm)
  have hhead_eq : ∑' d : ℕ, f_head d = ∑ d ∈ s, g d / (d : ℂ) := by
    rw [tsum_eq_sum (s := s) fun d hd ↦ ite_eq_right hd]
    exact sum_congr rfl fun d hd ↦ by
      have hd0 : d ≠ 0 := by linarith [(mem_Icc.mp hd).1]
      simp [hd, hd0]
  have hadd (d : ℕ) : LSeries.term (g ·) 1 d = f_head d + f_tail d := by
    simp only [f_head, f_tail]; split_ifs <;> simp
  rw [LSeries]; simp_rw [hadd]; rw [hf_head_sum.tsum_add hf_tail_sum, hhead_eq, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hf_tail_sum.norm).trans
    ((hf_tail_sum.norm.tsum_le_tsum hf_tail_norm (hg₁.norm.mul_left _)).trans_eq
      (by rw [tsum_mul_left, mul_comm]))

private lemma norm_add4_le {z₁ z₂ z₃ z₄ : ℂ} {b₁ b₂ b₃ b₄ : ℝ}
    (h₁ : ‖z₁‖ ≤ b₁) (h₂ : ‖z₂‖ ≤ b₂) (h₃ : ‖z₃‖ ≤ b₃) (h₄ : ‖z₄‖ ≤ b₄) :
    ‖z₁ + z₂ + z₃ + z₄‖ ≤ b₁ + b₂ + b₃ + b₄ :=
  (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)

private lemma sum_Icc_kernel_sub_eq (g : ArithmeticFunction ℂ) (B : ℝ → ℂ) (w c : ℂ) {x : ℝ}
    (hx4 : 4 ≤ x) :
    (∑ d ∈ Icc 1 ⌊x⌋₊, (g d / (d : ℂ)) * B (x / (d : ℝ))) - LSeries (g ·) 1 * c * (log x : ℂ) ^ w =
      (∑ d ∈ Icc 1 ⌊sqrt x⌋₊,
        (g d / (d : ℂ)) * (B (x / (d : ℝ)) - c * (log (x / (d : ℝ)) : ℂ) ^ w)) +
      (∑ d ∈ Icc 1 ⌊sqrt x⌋₊,
        (g d / (d : ℂ)) * c * ((log (x / (d : ℝ)) : ℂ) ^ w - (log x : ℂ) ^ w)) +
      (∑ d ∈ Ioc ⌊sqrt x⌋₊ ⌊x⌋₊, (g d / (d : ℂ)) * B (x / (d : ℝ))) +
      ((∑ d ∈ Icc 1 ⌊sqrt x⌋₊, g d / (d : ℂ)) - LSeries (g ·) 1) * c * (log x : ℂ) ^ w := by
  rw [show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_add_one_left_eq_Ioc 0 _,
    ← sum_Ioc_consecutive _ (Nat.zero_le _)
      (Nat.floor_mono (sqrt_le_self_iff.mpr (.inr (by linarith)))),
    show Ioc 0 ⌊sqrt x⌋₊ = Icc 1 ⌊sqrt x⌋₊ from (Icc_add_one_left_eq_Ioc 0 _).symm,
    show ∑ d ∈ Icc 1 ⌊sqrt x⌋₊,
      (g d / (d : ℂ)) * B (x / (d : ℝ)) = (∑ d ∈ Icc 1 ⌊sqrt x⌋₊, (g d / (d : ℂ)) *
      (B (x / (d : ℝ)) - c * (log (x / (d : ℝ)) : ℂ) ^ w)) + (∑ d ∈ Icc 1 ⌊sqrt x⌋₊,
      (g d / (d : ℂ)) * c * ((log (x / (d : ℝ)) : ℂ) ^ w - (log x : ℂ) ^ w)) +
      (∑ d ∈ Icc 1 ⌊sqrt x⌋₊, g d / (d : ℂ)) * c * (log x : ℂ) ^ w by
    rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring]; ring

private lemma norm_sum_div_mul_le (g : ArithmeticFunction ℂ) (s : Finset ℕ) (F : ℕ → ℂ) {M : ℝ}
    (hF : ∀ d ∈ s, ‖F d‖ ≤ M) :
    ‖∑ d ∈ s, (g d / (d : ℂ)) * F d‖ ≤ (∑ d ∈ s, ‖g d‖ / (d : ℝ)) * M := by
  rw [sum_mul]; refine (norm_sum_le _ _).trans (sum_le_sum fun d hd ↦ ?_)
  rw [norm_mul, norm_div, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hF d hd) (by positivity)

private lemma norm_sum_Icc_kernel_sub_le {g : ArithmeticFunction ℂ} {B : ℝ → ℂ} {w c : ℂ}
    {δ C_g C_w Y E u M_B x : ℝ} (hx4 : 4 ≤ x) (hsqrtY : Y ≤ sqrt x) (hE : 0 ≤ E) (hC_w : 0 ≤ C_w)
    (hsum_div : Summable (fun d : ℕ ↦ ‖g d‖ / (d : ℝ)))
    (hsum_log : Summable (fun d : ℕ ↦ ‖g d‖ * log (d : ℝ) / (d : ℝ)))
    (htails : (∑ d ∈ Ioc ⌊sqrt x⌋₊ ⌊x⌋₊, ‖g d‖ / (d : ℝ) ≤ C_g * x ^ (-δ)) ∧
      (‖LSeries (g ·) 1 - ∑ d ∈ Icc 1 ⌊sqrt x⌋₊, g d / (d : ℂ)‖ ≤ C_g * x ^ (-δ)))
    (hcpow : ∀ d ∈ Icc 1 ⌊sqrt x⌋₊,
      ‖(log (x / (d : ℝ)) : ℂ) ^ w - (log x : ℂ) ^ w‖ ≤ C_w * log x ^ (w.re - 1) * log (d : ℝ))
    (hB_near : ∀ y : ℝ, Y ≤ y → ‖B y - c * (log y : ℂ) ^ w‖ ≤ E * log y ^ u)
    (hB_far : ∀ y : ℝ, 1 ≤ y → y ≤ x → ‖B y‖ ≤ M_B) :
    ‖(∑ d ∈ Icc 1 ⌊x⌋₊, (g d / (d : ℂ)) * B (x / (d : ℝ))) -
        LSeries (g ·) 1 * c * (log x : ℂ) ^ w‖ ≤
      E * 2 ^ |u| * (∑' d : ℕ, ‖g d‖ / (d : ℝ)) * log x ^ u +
      ‖c‖ * C_w * (∑' d : ℕ, ‖g d‖ * log (d : ℝ) / (d : ℝ)) * log x ^ (w.re - 1) +
      C_g * M_B * x ^ (-δ) + C_g * ‖c‖ * x ^ (-δ) * log x ^ w.re := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < log x := log_pos (by linarith)
  have hM_B : 0 ≤ M_B := (norm_nonneg (B 1)).trans (hB_far 1 le_rfl (by linarith))
  let s₁ := Icc 1 ⌊sqrt x⌋₊; let s₂ := Ioc ⌊sqrt x⌋₊ ⌊x⌋₊
  have hp1 : ‖∑ d ∈ s₁, (g d / (d : ℂ)) * (B (x / (d : ℝ)) - c * (log (x / (d : ℝ)) : ℂ) ^ w)‖ ≤
      E * 2 ^ |u| * (∑' d : ℕ, ‖g d‖ / (d : ℝ)) * log x ^ u := by
    refine ((norm_sum_div_mul_le g s₁ _ (M := E * 2 ^ |u| * log x ^ u) fun d hd ↦ ?_).trans
      (mul_le_mul_of_nonneg_right (hsum_div.sum_le_tsum _ fun _ _ ↦ by positivity)
        (by positivity))).trans_eq (by ring)
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hxd_sq : sqrt x ≤ x / d := (le_div_iff₀ hd_pos).mpr ((mul_le_mul_of_nonneg_left
      ((Nat.le_floor_iff (sqrt_nonneg x)).mp (mem_Icc.mp hd).2) (sqrt_nonneg x)).trans_eq
      (mul_self_sqrt hx_pos.le))
    exact (hB_near _ (hsqrtY.trans hxd_sq)).trans ((mul_le_mul_of_nonneg_left
      (log_rpow_le_of_sqrt_le u (by linarith) hxd_sq
        (div_le_self hx_pos.le (by exact_mod_cast hd1)))
      hE).trans_eq (by ring))
  have hp2 : ‖∑ d ∈ s₁, (g d / (d : ℂ)) * c * ((log (x / (d : ℝ)) : ℂ) ^ w - (log x : ℂ) ^ w)‖ ≤
      ‖c‖ * C_w * (∑' d : ℕ, ‖g d‖ * log (d : ℝ) / (d : ℝ)) * log x ^ (w.re - 1) := by
    refine (((norm_sum_le _ _).trans ?_).trans (mul_le_mul_of_nonneg_right
      (hsum_log.sum_le_tsum s₁ fun _ _ ↦
        div_nonneg (mul_nonneg (norm_nonneg _) (log_natCast_nonneg _)) (Nat.cast_nonneg _))
      (by positivity : 0 ≤ ‖c‖ * C_w * log x ^ (w.re - 1)))).trans_eq (by ring)
    rw [sum_mul]; refine sum_le_sum fun d hd ↦ ?_
    rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (hcpow d hd) (by positivity)).trans_eq (by ring)
  have hp3 : ‖∑ d ∈ s₂, (g d / (d : ℂ)) * B (x / (d : ℝ))‖ ≤ C_g * M_B * x ^ (-δ) := by
    refine ((norm_sum_div_mul_le g s₂ _ fun d hd ↦ ?_).trans
      (mul_le_mul_of_nonneg_right htails.1 hM_B)).trans_eq (by ring)
    have hd1 : 1 ≤ d := by have := (mem_Ioc.mp hd).1; omega
    exact hB_far _ ((one_le_div (by exact_mod_cast hd1)).mpr
      ((Nat.le_floor_iff hx_pos.le).mp (mem_Ioc.mp hd).2))
      (div_le_self hx_pos.le (by exact_mod_cast hd1))
  have hp4 : ‖((∑ d ∈ s₁, g d / (d : ℂ)) - LSeries (g ·) 1) * c * (log x : ℂ) ^ w‖ ≤
      C_g * ‖c‖ * x ^ (-δ) * log x ^ w.re := by
    rw [norm_mul, norm_mul, norm_sub_rev, norm_cpow_eq_rpow_re_of_pos hlogx_pos]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htails.2 (norm_nonneg c))
      (by positivity)).trans_eq (by ring)
  rw [sum_Icc_kernel_sub_eq g B w c hx4]; exact norm_add4_le hp1 hp2 hp3 hp4

private lemma exists_norm_sum_Icc_kernel_sub_le {g : ArithmeticFunction ℂ} {w c : ℂ}
    {σ₀ M₁ K : ℝ} (hσ₀ : σ₀ < 1) (hg : LSeriesSummable (g ·) (σ₀ : ℂ)) (hM₁ : 0 ≤ M₁)
    {B : ℝ → ℂ} (hB1 : ∀ y : ℝ, 1 ≤ y → y < 2 → ‖B y‖ ≤ M₁)
    (hB2 : ∀ y : ℝ, 2 ≤ y → ‖B y - c * (log y : ℂ) ^ w‖ ≤ K * log y ^ (w.re - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ‖(∑ d ∈ Icc 1 ⌊x⌋₊, (g d / (d : ℂ)) * B (x / (d : ℝ))) -
        LSeries (g ·) 1 * c * (log x : ℂ) ^ w‖ ≤ C * log x ^ (w.re - 1) := by
  obtain ⟨δ, hδ, hsum_div, hsum_log, C_g, hC_g_nn, htails⟩ := LSeriesSummable_transfer_bounds hσ₀ hg
  obtain ⟨C_w, hC_w_nn, hcpow_sub⟩ := exists_norm_cpow_log_div_sub_le w
  let K' : ℝ := max K 0
  let α : ℝ := |w.re| + |w.re - 1|
  let K_B : ℝ := M₁ + ‖c‖ * (log 2 ^ (-|w.re|) + 1) + K' * (log 2 ^ (-|w.re - 1|) + 1)
  have hlog2_pos : 0 < log 2 := log_pos one_lt_two
  have hlog4_pos : 0 < log 4 := log_pos (by norm_num)
  have hK_B_nn : 0 ≤ K_B := by positivity
  have hB_all (x y : ℝ) (hx : 2 ≤ x) (hy1 : 1 ≤ y) (hyx : y ≤ x) :
      ‖B y‖ ≤ K_B * (1 + log x) ^ α := by
    have h1log : 1 ≤ 1 + log x := by linarith [log_pos (by linarith : 1 < x)]
    rcases lt_or_ge y 2 with hy2 | hy2
    · have hM₁_le : M₁ ≤ K_B := by
        have : 0 ≤ ‖c‖ * (log 2 ^ (-|w.re|) + 1) + K' * (log 2 ^ (-|w.re - 1|) + 1) := by positivity
        dsimp only [K_B]; linarith
      exact ((hB1 y hy1 hy2).trans_eq (mul_one M₁).symm).trans
        (mul_le_mul hM₁_le (one_le_rpow h1log (by positivity)) zero_le_one hK_B_nn)
    · have hdiff := (hB2 y hy2).trans
        (mul_le_mul_of_nonneg_right (le_max_left K 0)
          (rpow_pos_of_pos (log_pos (by linarith)) _).le)
      have htri : ‖B y‖ ≤ ‖c‖ * log y ^ w.re + K' * log y ^ (w.re - 1) := by
        rw [(show B y = (B y - c * (log y : ℂ) ^ w) + c * (log y : ℂ) ^ w by ring)]
        exact (norm_add_le _ _).trans (by
          rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (log_pos (by linarith))]; linarith)
      have hr1 := (log_rpow_le_one_add_log w.re hy2 hyx).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le h1log (le_add_of_nonneg_right (abs_nonneg (w.re - 1))))
        (by positivity))
      have hr2 := (log_rpow_le_one_add_log (w.re - 1) hy2 hyx).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le h1log (le_add_of_nonneg_left (abs_nonneg w.re)))
        (by positivity))
      have : 0 ≤ M₁ * (1 + log x) ^ α := by positivity
      exact (htri.trans (add_le_add (mul_le_mul_of_nonneg_left hr1 (norm_nonneg c))
        (mul_le_mul_of_nonneg_left hr2 (le_max_right K 0)))).trans (by dsimp only [K_B]; linarith)
  let B_t1 : ℝ := 2 ^ |α| * (δ / (|α| + |-(w.re - 1)| + 1)) ^ (-(|α| + |-(w.re - 1)| + 1))
  let S_div : ℝ := ∑' d : ℕ, ‖g d‖ / (d : ℝ)
  let S_log : ℝ := ∑' d : ℕ, ‖g d‖ * log (d : ℝ) / (d : ℝ)
  have hS_div_nn : 0 ≤ S_div := tsum_nonneg fun _ ↦ by positivity
  have hS_log_nn : 0 ≤ S_log := tsum_nonneg fun _ ↦
    div_nonneg (mul_nonneg (norm_nonneg _) (log_natCast_nonneg _)) (Nat.cast_nonneg _)
  let C₄ : ℝ := K' * 2 ^ |w.re - 1| * S_div + ‖c‖ * C_w * S_log + C_g * (K_B + ‖c‖) * B_t1 + 1
  let M_low : ℝ := S_div * (K_B * (1 + log 4) ^ α) +
    ‖LSeries (g ·) 1 * c‖ * ((log 2 ^ (-|w.re|) + 1) * (1 + log 4) ^ |w.re|) + 1
  let L_min : ℝ := min (log 2 ^ (w.re - 1)) (log 4 ^ (w.re - 1))
  have hL_min_pos : 0 < L_min := lt_min (rpow_pos_of_pos hlog2_pos _) (rpow_pos_of_pos hlog4_pos _)
  refine ⟨C₄ + M_low / L_min, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < log x := log_pos (by linarith)
  rcases lt_or_ge x 4 with hx4 | hx4
  · have hlhs : ‖(∑ d ∈ Icc 1 ⌊x⌋₊, (g d / (d : ℂ)) * B (x / (d : ℝ))) -
        LSeries (g ·) 1 * c * (log x : ℂ) ^ w‖ ≤ M_low := by
      have h1 : ‖∑ d ∈ Icc 1 ⌊x⌋₊, (g d / (d : ℂ)) * B (x / (d : ℝ))‖ ≤
          S_div * (K_B * (1 + log 4) ^ α) :=
        (norm_sum_div_mul_le g _ _ fun d hd ↦ hB_all 4 (x / d) (by norm_num)
          ((one_le_div (by exact_mod_cast (mem_Icc.mp hd).1)).mpr
            ((Nat.le_floor_iff hx_pos.le).mp (mem_Icc.mp hd).2))
          ((div_le_self hx_pos.le (by exact_mod_cast (mem_Icc.mp hd).1)).trans hx4.le)).trans
          (mul_le_mul_of_nonneg_right (hsum_div.sum_le_tsum _ fun _ _ ↦ by positivity)
            (by positivity))
      have h2 : ‖LSeries (g ·) 1 * c * (log x : ℂ) ^ w‖ ≤
          ‖LSeries (g ·) 1 * c‖ * ((log 2 ^ (-|w.re|) + 1) * (1 + log 4) ^ |w.re|) := by
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hlogx_pos]
        exact mul_le_mul_of_nonneg_left (log_rpow_le_one_add_log w.re hx hx4.le) (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by dsimp only [M_low]; linarith)
    have hrhs_lo : L_min ≤ log x ^ (w.re - 1) := by
      rcases le_or_gt (w.re - 1) 0 with hre | hre
      · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos hlogx_pos (log_le_log hx_pos hx4.le)
          hre)
      · exact (min_le_left _ _).trans (rpow_le_rpow hlog2_pos.le (log_le_log zero_lt_two hx) hre.le)
    have hM_nn : 0 ≤ M_low := (norm_nonneg _).trans hlhs
    have : 0 ≤ C₄ * log x ^ (w.re - 1) := by positivity
    calc ‖_ - _‖ ≤ (M_low / L_min) * L_min := hlhs.trans_eq (by field_simp [hL_min_pos.ne'])
      _ ≤ (M_low / L_min) * log x ^ (w.re - 1) :=
          mul_le_mul_of_nonneg_left hrhs_lo (div_nonneg hM_nn hL_min_pos.le)
      _ ≤ (C₄ + M_low / L_min) * log x ^ (w.re - 1) := by linarith
  · have hmain := norm_sum_Icc_kernel_sub_le hx4
      ((le_sqrt (by norm_num) (by linarith)).mpr (by linarith)) (le_max_right K 0)
      hC_w_nn hsum_div hsum_log (htails x (by linarith)) (hcpow_sub x hx4)
      (fun y hy ↦ (hB2 y hy).trans (mul_le_mul_of_nonneg_right (le_max_left K 0)
        (rpow_pos_of_pos (log_pos (by linarith)) _).le)) (hB_all x · hx)
    have ht1 : x ^ (-δ) * (1 + log x) ^ α ≤ B_t1 * log x ^ (w.re - 1) := by
      have hm := mul_le_mul_of_nonneg_right (rpow_neg_mul_log_le hδ α (-(w.re - 1)) hx4)
        (rpow_pos_of_pos hlogx_pos (w.re - 1)).le
      rwa [mul_assoc (x ^ (-δ) * _), ← rpow_add hlogx_pos, neg_add_cancel, rpow_zero, mul_one] at hm
    have ht2 : x ^ (-δ) * log x ^ w.re ≤ B_t1 * log x ^ (w.re - 1) := by
      have hlog1 : 1 ≤ log x := by
        simpa using log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9] : exp 1 ≤ x)
      have hrw : log x ^ w.re ≤ (1 + log x) ^ α :=
        (rpow_le_rpow_of_exponent_le hlog1
          (le_trans (le_abs_self _) (le_add_of_nonneg_right (abs_nonneg _)))).trans
          (rpow_le_rpow hlogx_pos.le (by linarith) (by positivity))
      exact (mul_le_mul_of_nonneg_left hrw (by positivity)).trans ht1
    have hp3 : C_g * (K_B * (1 + log x) ^ α) * x ^ (-δ) ≤ C_g * K_B * B_t1 * log x ^ (w.re - 1) :=
      (le_of_eq (by ring : _ = C_g * K_B * (x ^ (-δ) * (1 + log x) ^ α))).trans
        ((mul_le_mul_of_nonneg_left ht1 (by positivity)).trans_eq (by ring))
    have hp4 : C_g * ‖c‖ * x ^ (-δ) * log x ^ w.re ≤ C_g * ‖c‖ * B_t1 * log x ^ (w.re - 1) :=
      (le_of_eq (by ring : _ = C_g * ‖c‖ * (x ^ (-δ) * log x ^ w.re))).trans
        ((mul_le_mul_of_nonneg_left ht2 (by positivity)).trans_eq (by ring))
    have hM_div_nn : 0 ≤ (M_low / L_min) * log x ^ (w.re - 1) := by positivity
    have hlog_nn : 0 ≤ log x ^ (w.re - 1) := by positivity
    exact hmain.trans (by dsimp only [C₄, S_div, S_log]; linarith)

/-- **Logarithmic Dirichlet convolution transfer theorem**: if $L(g, \sigma_0)$ converges
absolutely for some $\sigma_0 < 1$ and
$\sum_{1 \le m \le y} a(m) / m = c (\log y)^z + O((\log y)^{\mathrm{Re}(z) - 1})$ for $y \ge 2$,
then $\sum_{1 \le n \le x} (g * a)(n) / n = L(g, 1)\,c\,(\log x)^z +
O((\log x)^{\mathrm{Re}(z) - 1})$ for $x \ge 2$. -/
theorem ArithmeticFunction.exists_norm_sum_Icc_mul_div_sub_le {a g : ArithmeticFunction ℂ}
    {z c : ℂ} {σ₀ K : ℝ} (hσ₀ : σ₀ < 1) (hg : LSeriesSummable (g ·) (σ₀ : ℂ))
    (ha : ∀ y : ℝ, 2 ≤ y → ‖(∑ m ∈ Icc 1 ⌊y⌋₊, a m / (m : ℂ)) - c * (Real.log y : ℂ) ^ z‖ ≤
        K * Real.log y ^ (z.re - 1)) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      ‖(∑ n ∈ Icc 1 ⌊x⌋₊, (g * a) n / (n : ℂ)) - LSeries (g ·) 1 * c * (Real.log x : ℂ) ^ z‖ ≤
        C * Real.log x ^ (z.re - 1) := by
  obtain ⟨C, hC, h⟩ := exists_norm_sum_Icc_kernel_sub_le hσ₀ hg (norm_nonneg (a 1))
    (fun y hy1 hy2 ↦ by
      simp [Nat.floor_eq_on_Ico 1 y ⟨by norm_num; exact hy1, by norm_num; exact hy2⟩]) ha
  exact ⟨C, hC, fun x hx ↦ by rw [sum_Icc_mul_div_eq_sum_sum g a x]; exact h x hx⟩

private lemma sum_Icc_mul_eq_mul_sum_div (g a : ArithmeticFunction ℂ) {x : ℝ} (hx : x ≠ 0) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (g * a) n = (x : ℂ) * ∑ d ∈ Icc 1 ⌊x⌋₊,
      (g d / (d : ℂ)) * ((((x / (d : ℝ) : ℝ) : ℂ))⁻¹ * ∑ m ∈ Icc 1 ⌊x / (d : ℝ)⌋₊, a m) := by
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  rw [sum_Icc_mul_eq_sum_sum g a x, mul_sum]; refine sum_congr rfl fun d hd ↦ ?_
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(mem_Icc.mp hd).1])
  simp only [ofReal_div, ofReal_natCast]; field_simp [hx_ne, hd_ne]

/-- **Quantitative natural Dirichlet convolution transfer theorem**: if $L(g, \sigma_0)$ converges
absolutely for some $\sigma_0 < 1$ and
$\sum_{1 \le m \le y} a(m) = c\,y (\log y)^{z - 1} + O(y (\log y)^{\mathrm{Re}(z) - 2})$ for
$y \ge 2$, then $\sum_{1 \le n \le x} (g * a)(n) = L(g, 1)\,c\,x (\log x)^{z - 1} +
O(x (\log x)^{\mathrm{Re}(z) - 2})$ for $x \ge 2$. -/
theorem ArithmeticFunction.exists_norm_sum_Icc_mul_sub_le {a g : ArithmeticFunction ℂ}
    {z c : ℂ} {σ₀ K : ℝ} (hσ₀ : σ₀ < 1) (hg : LSeriesSummable (g ·) (σ₀ : ℂ))
    (ha : ∀ y : ℝ, 2 ≤ y → ‖(∑ m ∈ Icc 1 ⌊y⌋₊, a m) - c * (y : ℂ) * (Real.log y : ℂ) ^ (z - 1)‖ ≤
        K * y * Real.log y ^ (z.re - 2)) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → ‖(∑ n ∈ Icc 1 ⌊x⌋₊, (g * a) n) -
        LSeries (g ·) 1 * c * (x : ℂ) * (Real.log x : ℂ) ^ (z - 1)‖ ≤
          C * x * Real.log x ^ (z.re - 2) := by
  let B : ℝ → ℂ := fun y ↦ (y : ℂ)⁻¹ * ∑ m ∈ Icc 1 ⌊y⌋₊, a m
  have hB1 (y : ℝ) (hy1 : 1 ≤ y) (hy2 : y < 2) : ‖B y‖ ≤ ‖a 1‖ := by
    simp only [B, Nat.floor_eq_on_Ico 1 y ⟨by norm_num; exact hy1, by norm_num; exact hy2⟩,
      Icc_self, sum_singleton, norm_mul, norm_inv, norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ y)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hy1)
  have hB2 (y : ℝ) (hy : 2 ≤ y) :
      ‖B y - c * (Real.log y : ℂ) ^ (z - 1)‖ ≤ K * Real.log y ^ ((z - 1).re - 1) := by
    have hy_pos : 0 < y := by linarith
    have hy_ne : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy_pos.ne'
    rw [show B y - c * (Real.log y : ℂ) ^ (z - 1) = (y : ℂ)⁻¹ * ((∑ m ∈ Icc 1 ⌊y⌋₊, a m) -
        c * (y : ℂ) * (Real.log y : ℂ) ^ (z - 1)) by simp only [B, mul_sub]; congr 1; field_simp,
      (show (z - 1).re - 1 = z.re - 2 by simp; ring), norm_mul, norm_inv, norm_real,
      Real.norm_of_nonneg hy_pos.le]
    exact (mul_le_mul_of_nonneg_left (ha y hy) (inv_nonneg.mpr hy_pos.le)).trans_eq (by field_simp)
  obtain ⟨C, hC, h⟩ := exists_norm_sum_Icc_kernel_sub_le hσ₀ hg (norm_nonneg (a 1)) hB1 hB2
  refine ⟨C, hC, fun x hx ↦ ?_⟩; have hx_pos : 0 < x := by linarith
  rw [show (∑ n ∈ Icc 1 ⌊x⌋₊, (g * a) n) - LSeries (g ·) 1 * c * (x : ℂ) *
        (Real.log x : ℂ) ^ (z - 1) = (x : ℂ) * ((∑ d ∈ Icc 1 ⌊x⌋₊, (g d / (d : ℂ)) *
        B (x / (d : ℝ))) - LSeries (g ·) 1 * c * (Real.log x : ℂ) ^ (z - 1)) by
      rw [sum_Icc_mul_eq_mul_sum_div g a hx_pos.ne']; dsimp only [B]; ring,
    norm_mul, norm_real, Real.norm_of_nonneg hx_pos.le]
  exact (mul_le_mul_of_nonneg_left (h x hx) hx_pos.le).trans_eq
    (by rw [(show (z - 1).re - 1 = z.re - 2 by simp; ring)]; ring)

/-- **Asymptotic natural Dirichlet convolution transfer theorem**: if $L(g, \sigma_0)$ converges
absolutely for some $\sigma_0 < 1$, $\big\|\sum_{1 \le m \le y} a(m)\big\| \le K y (1 + \log y)^M$
for $y \ge 1$, and $\lim_{y \to \infty} (y (\log y)^{z - 1})^{-1} \sum_{1 \le m \le y} a(m) = c$,
then $\lim_{x \to \infty} (x (\log x)^{z - 1})^{-1} \sum_{1 \le n \le x} (g * a)(n) =
L(g, 1)\,c$. -/
theorem ArithmeticFunction.tendsto_sum_Icc_mul {a g : ArithmeticFunction ℂ}
    {z c : ℂ} {σ₀ K M : ℝ} (hσ₀ : σ₀ < 1) (hg : LSeriesSummable (g ·) (σ₀ : ℂ))
    (ha_bound : ∀ y : ℝ, 1 ≤ y → ‖∑ m ∈ Icc 1 ⌊y⌋₊, a m‖ ≤ K * y * (1 + Real.log y) ^ M)
    (ha_lim : Tendsto (fun y : ℝ ↦
      ((y : ℂ) * (Real.log y : ℂ) ^ (z - 1))⁻¹ * ∑ m ∈ Icc 1 ⌊y⌋₊, a m) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ ((x : ℂ) * (Real.log x : ℂ) ^ (z - 1))⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (g * a) n)
      atTop (𝓝 (LSeries (g ·) 1 * c)) := by
  let w : ℂ := z - 1; let B : ℝ → ℂ := fun y ↦ (y : ℂ)⁻¹ * ∑ m ∈ Icc 1 ⌊y⌋₊, a m
  obtain ⟨δ, hδ, hsum_div, hsum_log, C_g, hC_g_nn, htails⟩ := LSeriesSummable_transfer_bounds hσ₀ hg
  obtain ⟨C_w, hC_w_nn, hcpow_sub⟩ := exists_norm_cpow_log_div_sub_le w
  let S_div : ℝ := ∑' d : ℕ, ‖g d‖ / (d : ℝ); let K' : ℝ := max K 0
  let S_log : ℝ := ∑' d : ℕ, ‖g d‖ * Real.log (d : ℝ) / (d : ℝ)
  have hS_div_nn : 0 ≤ S_div := tsum_nonneg fun _ ↦ by positivity
  have hcpow_ne {y : ℝ} (hy : 0 < Real.log y) : (Real.log y : ℂ) ^ w ≠ 0 := fun h0 ↦
    (rpow_pos_of_pos hy w.re).ne'
      (by simpa [norm_cpow_eq_rpow_re_of_pos hy] using congrArg (‖·‖) h0)
  have hB_all (x y : ℝ) (hy1 : 1 ≤ y) (hyx : y ≤ x) : ‖B y‖ ≤ K' * (1 + Real.log x) ^ |M| := by
    have hy_pos : 0 < y := by linarith
    have h1logy : 1 ≤ 1 + Real.log y := by linarith [log_nonneg hy1]
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hy_pos.le]
    exact ((mul_le_mul_of_nonneg_left (ha_bound y hy1) (inv_nonneg.mpr hy_pos.le)).trans_eq
      (by field_simp)).trans ((mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)).trans
      (mul_le_mul_of_nonneg_left ((rpow_le_rpow_of_exponent_le h1logy (le_abs_self M)).trans
        (rpow_le_rpow (by positivity) (by linarith [log_le_log hy_pos hyx]) (abs_nonneg M)))
        (le_max_right K 0)))
  rw [Metric.tendsto_nhds]; intro ε hε; let η : ℝ := (ε / 4) / (2 ^ |w.re| * (S_div + 1))
  have hη : 0 < η := by positivity
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ha_lim) η hη)
  let Y : ℝ := max 2 Y₀; have hY2 : 2 ≤ Y := le_max_left _ _
  have hB_lim (y : ℝ) (hy : Y ≤ y) : ‖B y - c * (Real.log y : ℂ) ^ w‖ ≤ η * Real.log y ^ w.re := by
    have hlogy_pos : 0 < Real.log y := log_pos (by linarith)
    have hdist := hY₀ y ((le_max_right _ _).trans hy); rw [dist_eq_norm] at hdist
    rw [show B y - c * (Real.log y : ℂ) ^ w = (Real.log y : ℂ) ^ w *
        (((y : ℂ) * (Real.log y : ℂ) ^ w)⁻¹ * (∑ m ∈ Icc 1 ⌊y⌋₊, a m) - c) by
      simp only [B, mul_inv, mul_sub]; field_simp [hcpow_ne hlogy_pos],
      norm_mul, norm_cpow_eq_rpow_re_of_pos hlogy_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hdist.le (by positivity)
  have herr_lim : Tendsto (fun x : ℝ ↦ ‖c‖ * C_w * S_log * (Real.log x)⁻¹ +
      C_g * K' * (x ^ (-δ) * (1 + Real.log x) ^ |M| * Real.log x ^ (-w.re)) +
      C_g * ‖c‖ * x ^ (-δ)) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.comp tendsto_log_atTop).const_mul (‖c‖ * C_w * S_log)).add
      ((tendsto_rpow_neg_mul_log_atTop hδ |M| (-w.re)).const_mul (C_g * K'))).add
      ((tendsto_rpow_neg_atTop hδ).const_mul (C_g * ‖c‖))
  filter_upwards [eventually_ge_atTop (max 4 (Y ^ 2)),
    (Metric.tendsto_nhds.mp herr_lim) (3 * (ε / 4)) (by positivity)] with x hx_top hx_err
  rw [dist_eq, sub_zero] at hx_err
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx_top; have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := log_pos (by linarith)
  have hsqrtY : Y ≤ sqrt x := (le_sqrt (by linarith) hx_pos.le).mpr
    ((le_max_right _ _).trans hx_top)
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx_pos.ne'
  rw [dist_eq_norm, show ((x : ℂ) * (Real.log x : ℂ) ^ w)⁻¹ * (∑ n ∈ Icc 1 ⌊x⌋₊, (g * a) n) -
      LSeries (g ·) 1 * c = ((Real.log x : ℂ) ^ w)⁻¹ * ((∑ d ∈ Icc 1 ⌊x⌋₊, (g d / (d : ℂ)) *
        B (x / (d : ℝ))) - LSeries (g ·) 1 * c * (Real.log x : ℂ) ^ w) by
    rw [sum_Icc_mul_eq_mul_sum_div g a hx_pos.ne']; dsimp only [B]
    field_simp [hx_ne, hcpow_ne hlogx_pos],
    norm_mul, norm_inv, norm_cpow_eq_rpow_re_of_pos hlogx_pos, ← rpow_neg hlogx_pos.le]
  have htot := mul_le_mul_of_nonneg_left (norm_sum_Icc_kernel_sub_le hx4 hsqrtY hη.le hC_w_nn
    hsum_div hsum_log (htails x (by linarith)) (hcpow_sub x hx4) hB_lim (hB_all x ·))
    (rpow_pos_of_pos hlogx_pos (-w.re)).le
  have hc1 : Real.log x ^ (-w.re) * Real.log x ^ w.re = 1 := by
    rw [← rpow_add hlogx_pos, neg_add_cancel, rpow_zero]
  have hc2 : Real.log x ^ (-w.re) * Real.log x ^ (w.re - 1) = (Real.log x)⁻¹ := by
    rw [← rpow_add hlogx_pos, (show -w.re + (w.re - 1) = -1 by ring), rpow_neg_one]
  have htot' := htot.trans_eq (show _ = η * 2 ^ |w.re| * S_div + (‖c‖ * C_w * S_log *
      (Real.log x)⁻¹ + C_g * K' * (x ^ (-δ) * (1 + Real.log x) ^ |M| * Real.log x ^ (-w.re)) +
      C_g * ‖c‖ * x ^ (-δ)) by
    dsimp only [S_div, S_log]; calc _ = η * 2 ^ |w.re| * S_div *
        (Real.log x ^ (-w.re) * Real.log x ^ w.re) + (‖c‖ * C_w * S_log *
        (Real.log x ^ (-w.re) * Real.log x ^ (w.re - 1)) + C_g * K' *
        (x ^ (-δ) * (1 + Real.log x) ^ |M| * Real.log x ^ (-w.re)) + C_g * ‖c‖ * x ^ (-δ) *
        (Real.log x ^ (-w.re) * Real.log x ^ w.re)) := by ring
      _ = _ := by rw [hc1, hc2, mul_one, mul_one])
  have h1_lt : η * 2 ^ |w.re| * S_div < ε / 4 := (mul_lt_mul_of_pos_left (lt_add_one S_div)
    (by positivity)).trans_eq
    (by simp only [η]; field_simp [show 2 ^ |w.re| * (S_div + 1) ≠ 0 by positivity])
  have h2_lt := (le_abs_self _).trans_lt hx_err
  dsimp only [S_div, S_log] at htot' h1_lt h2_lt; linarith
