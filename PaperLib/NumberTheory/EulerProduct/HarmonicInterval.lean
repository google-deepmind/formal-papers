module

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens

import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Euler-Product Harmonic Lower Bounds and Interval Prime Reciprocal Sums

This module establishes the elementary harmonic lower bounds and divergence to $+\infty$ for the
truncated prime Euler product $\prod_{p \le x} (1 - 1 / p)^{-1} = \prod_{p \le x} \frac{p}{p - 1}$,
together with explicit $O(1 / \log x)$ real-cutoff and $O(1 / \log y)$ interval prime reciprocal
sum estimates built on `EulerProduct.meisselMertensConstant`:
* finite Euler-product domination of harmonic sums
  $\log(N + 1) \le \sum_{n=1}^N \frac{1}{n} \le \prod_{p \le N} (1 - 1 / p)^{-1} =
  \prod_{p \le N} \frac{p}{p - 1}$;
* real-cutoff logarithmic lower bounds $\log x \le \prod_{p \le \lfloor x \rfloor} (1 - 1 / p)^{-1}$
  for $x > 0$ and $\log(x + 1) \le \prod_{p \le \lfloor x \rfloor} (1 - 1 / p)^{-1}$ for $x \ge 2$,
  yielding divergence to $+\infty$ along both $\mathbb{N}$ and $\mathbb{R}$;
* real-cutoff prime reciprocal asymptotics over `(Icc 1 ⌊x⌋₊).filter Nat.Prime` with error bounded
  by $15 / \log x$ for $x \ge 2$, and interval prime reciprocal estimates on $(y, z]$ with error
  bounded by $30 / \log y$ for $2 \le y \le z$.

## Main declarations

- `EulerProduct.sum_Icc_one_div_le_prod_prime_one_sub_inv`,
  `EulerProduct.sum_Icc_one_div_le_prod_prime_div_sub_one`,
  `EulerProduct.log_add_one_le_prod_prime_one_sub_inv`,
  `EulerProduct.log_add_one_le_prod_prime_div_sub_one`,
  `EulerProduct.log_le_prod_floor_prime_one_sub_inv`,
  `EulerProduct.log_le_prod_floor_prime_div_sub_one`,
  `EulerProduct.log_add_one_le_prod_floor_prime_one_sub_inv`,
  `EulerProduct.log_add_one_le_prod_floor_prime_div_sub_one`: harmonic and logarithmic lower bounds
  for the truncated prime Euler product.
- `EulerProduct.tendsto_prod_prime_one_sub_inv_atTop`,
  `EulerProduct.tendsto_prod_prime_div_sub_one_atTop`,
  `EulerProduct.tendsto_prod_floor_prime_one_sub_inv_atTop`,
  `EulerProduct.tendsto_prod_floor_prime_div_sub_one_atTop`: divergence of the prime Euler product
  to $+\infty$ along $\mathbb{N}$ and $\mathbb{R}$.
- `EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le`,
  `EulerProduct.exists_abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le`,
  `EulerProduct.tendsto_sum_prime_one_div_sub_log_log`,
  `EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le`,
  `EulerProduct.exists_abs_sum_sdiff_prime_one_div_sub_log_div_le`,
  `EulerProduct.sum_sdiff_prime_one_div_two_five`: explicit real-cutoff and interval prime
  reciprocal sum estimates and concrete evaluation on $(2, 5]$.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace EulerProduct

/-! ### Euler-Product Harmonic Lower Bound and Divergence -/

section HarmonicLowerBound

/-- For every natural number `N`, the primes in `Finset.Icc 1 N` coincide with `Nat.primesLE N`. -/
lemma filter_Icc_one_prime_eq_primesLE (N : ℕ) :
    (Icc 1 N).filter Nat.Prime = Nat.primesLE N :=
  (Nat.primesLE_eq_filter_Icc_one N).symm

private lemma one_sub_one_div_inv_eq_div_sub_one {p : ℕ} (hp : p.Prime) :
    (1 - 1 / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  field_simp

/-- For every natural number `N`, the truncated prime Euler product
`∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / p)⁻¹` equals
`∏ p ∈ (Icc 1 N).filter Nat.Prime, (p / (p - 1))`. -/
theorem prod_prime_one_sub_inv_eq_prod_div_sub_one (N : ℕ) :
    (∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹) =
      ∏ p ∈ (Icc 1 N).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) :=
  prod_congr rfl fun _ hp ↦ one_sub_one_div_inv_eq_div_sub_one (mem_filter.mp hp).2

/-- **Euler-product harmonic lower bound**: for every natural number `N`,
`∑ n ∈ Icc 1 N, (1 / n) ≤ ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / p)⁻¹`. -/
theorem sum_Icc_one_div_le_prod_prime_one_sub_inv (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) ≤
      ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun n ↦ 1 / (n : ℝ)
      map_one' := by norm_num
      map_mul' := fun m n ↦ by push_cast; ring }
  have hf_norm : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := fun {p} hp ↦ by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hf_eq : f p = 1 / (p : ℝ) := rfl
    rw [hf_eq, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hp_pos)]
    exact (div_lt_one hp_pos).mpr (by exact_mod_cast hp.one_lt)
  have h_ep := summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hf_norm (Icc 1 N)
  have h_mem : ∀ n ∈ Icc 1 N, n ∈ Nat.factoredNumbers (Icc 1 N) := fun n hn ↦ by
    rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
    rw [Nat.mem_factoredNumbers_iff_forall_le]
    exact ⟨by omega, fun p hpn hp _ ↦ mem_Icc.mpr ⟨hp.one_le, hpn.trans hnN⟩⟩
  let s_sub : Finset (Nat.factoredNumbers (Icc 1 N)) :=
    (Icc 1 N).attach.map ⟨fun x ↦ ⟨x.val, h_mem x.val x.property⟩, fun a b h ↦ by
      ext; exact Subtype.mk.inj h⟩
  have hle := h_ep.1.of_norm.sum_le_tsum s_sub
    fun m _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg (m : ℕ))
  rw [h_ep.2.tsum_eq] at hle
  have hlhs : ∑ m ∈ s_sub, f m = ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) := by
    rw [sum_map]
    exact sum_attach (Icc 1 N) (fun n ↦ 1 / (n : ℝ))
  rwa [hlhs] at hle

/-- Fraction form of the Euler-product harmonic lower bound: for every natural number `N`,
`∑ n ∈ Icc 1 N, (1 / n) ≤ ∏ p ∈ (Icc 1 N).filter Nat.Prime, (p / (p - 1))`. -/
theorem sum_Icc_one_div_le_prod_prime_div_sub_one (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) ≤
      ∏ p ∈ (Icc 1 N).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) := by
  rw [← prod_prime_one_sub_inv_eq_prod_div_sub_one]
  exact sum_Icc_one_div_le_prod_prime_one_sub_inv N

private lemma cast_harmonic_eq_sum_Icc_one_div (N : ℕ) :
    (harmonic N : ℝ) = ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

/-- Harmonic lower bound `log (N + 1) ≤ ∑ n ∈ Icc 1 N, (1 / n)` for every natural number `N`. -/
theorem log_add_one_le_sum_Icc_one_div (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) := by
  have h := log_add_one_le_harmonic N
  rwa [cast_harmonic_eq_sum_Icc_one_div, Nat.cast_add, Nat.cast_one] at h

private lemma log_add_two_le_sum_Icc_one_div {N : ℕ} (hN : 3 ≤ N) :
    Real.log ((N : ℝ) + 2) ≤ ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) := by
  rw [← cast_harmonic_eq_sum_Icc_one_div]
  induction N, hN using Nat.le_induction with
  | base =>
    have h3 : (harmonic 3 : ℝ) = 11 / 6 := by norm_num [harmonic]
    have h32 : ((3 : ℕ) : ℝ) + 2 = 5 := by norm_num
    rw [h3, h32, ← Real.exp_le_exp, Real.exp_log (by norm_num)]
    have hpow : (5 : ℝ) ^ (6 : ℕ) ≤ (Real.exp (11 / 6)) ^ (6 : ℕ) := by
      have h6 : (6 : ℕ) * (11 / 6 : ℝ) = (11 : ℕ) * (1 : ℝ) := by norm_num
      rw [← Real.exp_natCast_mul, h6, Real.exp_natCast_mul]
      have h27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (5 : ℝ) ^ (6 : ℕ) ≤ (27 / 10 : ℝ) ^ (11 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (11 : ℕ) := pow_le_pow_left₀ (by norm_num) h27 11
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow
  | succ m hm ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hstep : Real.log (((m + 1 : ℕ) : ℝ) + 2) - Real.log ((m : ℝ) + 2) ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ := by
      have heq : (((m + 1 : ℕ) : ℝ) + 2) = ((m : ℝ) + 2) + 1 := by push_cast; ring
      rw [heq, ← Real.log_div (by positivity) hm_pos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      have h1 : ((m : ℝ) + 2 + 1) / ((m : ℝ) + 2) - 1 = ((m : ℝ) + 2)⁻¹ := by
        field_simp; ring
      rw [h1]
      exact inv_anti₀ (by positivity) (by push_cast; linarith)
    linarith

/-- For every natural number `N`,
`log (N + 1) ≤ ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / p)⁻¹`. -/
theorem log_add_one_le_prod_prime_one_sub_inv (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤
      ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ :=
  (log_add_one_le_sum_Icc_one_div N).trans (sum_Icc_one_div_le_prod_prime_one_sub_inv N)

/-- For every natural number `N`,
`log (N + 1) ≤ ∏ p ∈ (Icc 1 N).filter Nat.Prime, (p / (p - 1))`. -/
theorem log_add_one_le_prod_prime_div_sub_one (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤
      ∏ p ∈ (Icc 1 N).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) :=
  (log_add_one_le_sum_Icc_one_div N).trans (sum_Icc_one_div_le_prod_prime_div_sub_one N)

/-- For every positive real number `x > 0`,
`log x ≤ ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / p)⁻¹`. -/
theorem log_le_prod_floor_prime_one_sub_inv {x : ℝ} (hx : 0 < x) :
    Real.log x ≤
      ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ := by
  have h1 := log_le_harmonic_floor x hx.le
  rw [cast_harmonic_eq_sum_Icc_one_div] at h1
  exact h1.trans (sum_Icc_one_div_le_prod_prime_one_sub_inv ⌊x⌋₊)

/-- For every positive real number `x > 0`,
`log x ≤ ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (p / (p - 1))`. -/
theorem log_le_prod_floor_prime_div_sub_one {x : ℝ} (hx : 0 < x) :
    Real.log x ≤
      ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) := by
  rw [← prod_prime_one_sub_inv_eq_prod_div_sub_one]
  exact log_le_prod_floor_prime_one_sub_inv hx

/-- For every real number `x ≥ 2`,
`log (x + 1) ≤ ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / p)⁻¹`. -/
theorem log_add_one_le_prod_floor_prime_one_sub_inv {x : ℝ} (hx : 2 ≤ x) :
    Real.log (x + 1) ≤
      ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ := by
  have hfl2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hxlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  rcases eq_or_lt_of_le hfl2 with hfl_eq | hfl3
  · rw [← hfl_eq] at hxlt ⊢
    have hset : (Icc 1 2).filter Nat.Prime = {2} := by decide
    rw [hset, prod_singleton]
    have hval : (1 - 1 / ((2 : ℕ) : ℝ))⁻¹ = 2 := by norm_num
    rw [hval, ← Real.exp_le_exp, Real.exp_log (by linarith)]
    have h2 : (2 : ℝ) = (2 : ℕ) * 1 := by norm_num
    rw [h2, Real.exp_natCast_mul]
    have he : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans_le' (by norm_num)
    nlinarith
  · have hlog : Real.log (x + 1) ≤ Real.log ((⌊x⌋₊ : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    exact hlog.trans ((log_add_two_le_sum_Icc_one_div hfl3).trans
      (sum_Icc_one_div_le_prod_prime_one_sub_inv ⌊x⌋₊))

/-- For every real number `x ≥ 2`,
`log (x + 1) ≤ ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (p / (p - 1))`. -/
theorem log_add_one_le_prod_floor_prime_div_sub_one {x : ℝ} (hx : 2 ≤ x) :
    Real.log (x + 1) ≤
      ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) := by
  rw [← prod_prime_one_sub_inv_eq_prod_div_sub_one]
  exact log_add_one_le_prod_floor_prime_one_sub_inv hx

/-- The prime Euler product `∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / p)⁻¹` diverges to `+∞`
as `N → ∞` in `ℕ`. -/
theorem tendsto_prod_prime_one_sub_inv_atTop :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹)
      atTop atTop :=
  tendsto_atTop_mono log_add_one_le_prod_prime_one_sub_inv <|
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

/-- The prime Euler product `∏ p ∈ (Icc 1 N).filter Nat.Prime, (p / (p - 1))` diverges to `+∞`
as `N → ∞` in `ℕ`. -/
theorem tendsto_prod_prime_div_sub_one_atTop :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ (Icc 1 N).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)))
      atTop atTop := by
  simpa only [prod_prime_one_sub_inv_eq_prod_div_sub_one] using
    tendsto_prod_prime_one_sub_inv_atTop

/-- The real-cutoff prime Euler product `∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / p)⁻¹`
diverges to `+∞` as `x → ∞` in `ℝ`. -/
theorem tendsto_prod_floor_prime_one_sub_inv_atTop :
    Tendsto (fun x : ℝ ↦ ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹)
      atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact log_le_prod_floor_prime_one_sub_inv hx

/-- The real-cutoff prime Euler product `∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (p / (p - 1))`
diverges to `+∞` as `x → ∞` in `ℝ`. -/
theorem tendsto_prod_floor_prime_div_sub_one_atTop :
    Tendsto (fun x : ℝ ↦ ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)))
      atTop atTop := by
  simpa only [prod_prime_one_sub_inv_eq_prod_div_sub_one] using
    tendsto_prod_floor_prime_one_sub_inv_atTop

/-- Concrete evaluation witness: at `N = 3`, the truncated prime Euler product over `{2, 3}`
evaluates to `(1 - 1 / 2)⁻¹ * (1 - 1 / 3)⁻¹ = 3`. -/
theorem prod_prime_one_sub_inv_three :
    (∏ p ∈ (Icc 1 3).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹) = 3 := by
  have hset : (Icc 1 3).filter Nat.Prime = {2, 3} := by decide
  rw [hset, prod_pair (by decide)]
  norm_num

end HarmonicLowerBound

/-! ### Real-Cutoff and Interval Prime Reciprocal Sums -/

section IntervalPrimeReciprocalSum

/-- Quantitative Mertens second estimate for the filtered real-cutoff prime sum: for every real
number `x ≥ 2`,
`|∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / p) - log (log x) - meisselMertensConstant| ≤
  15 / log x`. -/
theorem abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
        Real.log (Real.log x) - meisselMertensConstant| ≤
      15 / Real.log x := by
  rw [filter_Icc_one_prime_eq_primesLE, ← mertensSecondSum_eq]
  exact abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx

/-- Existential `O(1 / log x)` form of Mertens's second theorem over `(Icc 1 ⌊x⌋₊).filter Nat.Prime`
with `EulerProduct.meisselMertensConstant`: there exists `C > 0` such that for all `x ≥ 2`,
`|∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / p) - log (log x) - meisselMertensConstant| ≤
  C / log x`. -/
theorem exists_abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          Real.log (Real.log x) - meisselMertensConstant| ≤
        C / Real.log x :=
  ⟨15, by norm_num, fun _ hx ↦
    abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hx⟩

/-- Asymptotic limit form of Mertens's second theorem over `(Icc 1 ⌊x⌋₊).filter Nat.Prime`:
`∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / p) - log (log x)` converges to
`EulerProduct.meisselMertensConstant` as `x → ∞`. -/
theorem tendsto_sum_prime_one_div_sub_log_log :
    Tendsto (fun x : ℝ ↦
        (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))) - Real.log (Real.log x))
      atTop (𝓝 meisselMertensConstant) :=
  tendsto_mertensSecondSum_sub_log_log.congr fun x ↦ by
    rw [mertensSecondSum_eq, filter_Icc_one_prime_eq_primesLE]

/-- **Interval prime reciprocal sum estimate**: for all real numbers `y` and `z` with
`2 ≤ y ≤ z`,
`|∑ p ∈ (Icc 1 ⌊z⌋₊).filter Nat.Prime \ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 / p) -
  log (log z / log y)| ≤ 30 / log y`. -/
theorem abs_sum_sdiff_prime_one_div_sub_log_div_le {y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z) :
    |(∑ p ∈ (Icc 1 ⌊z⌋₊).filter Nat.Prime \ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
        Real.log (Real.log z / Real.log y)| ≤ 30 / Real.log y := by
  have hz : 2 ≤ z := hy.trans hyz
  have hly_pos : 0 < Real.log y := Real.log_pos (one_lt_two.trans_le hy)
  have hlz_pos : 0 < Real.log z := Real.log_pos (one_lt_two.trans_le hz)
  have hly_le_hlz : Real.log y ≤ Real.log z := Real.log_le_log (by linarith) hyz
  have hsub : (Icc 1 ⌊y⌋₊).filter Nat.Prime ⊆ (Icc 1 ⌊z⌋₊).filter Nat.Prime := fun p hp ↦ by
    simp only [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hyz)⟩, hp.2⟩
  rw [sum_sdiff_eq_sub hsub, Real.log_div hlz_pos.ne' hly_pos.ne']
  have h_y := abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hy
  have h_z := (abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hz).trans
    (div_le_div_of_nonneg_left (by norm_num) hly_pos hly_le_hlz)
  have h_alg :
      ((∑ p ∈ (Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
        (Real.log (Real.log z) - Real.log (Real.log y)) =
      ((∑ p ∈ (Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          Real.log (Real.log z) - meisselMertensConstant) -
        ((∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          Real.log (Real.log y) - meisselMertensConstant) := by ring
  rw [h_alg]
  calc |((∑ p ∈ (Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          Real.log (Real.log z) - meisselMertensConstant) -
        ((∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          Real.log (Real.log y) - meisselMertensConstant)|
      ≤ |(∑ p ∈ (Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          Real.log (Real.log z) - meisselMertensConstant| +
        |(∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          Real.log (Real.log y) - meisselMertensConstant| := abs_sub _ _
    _ ≤ 15 / Real.log y + 15 / Real.log y := add_le_add h_z h_y
    _ = 30 / Real.log y := by ring

/-- Existential `O(1 / log y)` interval prime reciprocal sum estimate: there exists `C > 0` such
that for all real numbers `2 ≤ y ≤ z`,
`|∑ p ∈ (Icc 1 ⌊z⌋₊).filter Nat.Prime \ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 / p) -
  log (log z / log y)| ≤ C / log y`. -/
theorem exists_abs_sum_sdiff_prime_one_div_sub_log_div_le :
    ∃ C > 0, ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |(∑ p ∈ (Icc 1 ⌊z⌋₊).filter Nat.Prime \ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          Real.log (Real.log z / Real.log y)| ≤ C / Real.log y :=
  ⟨30, by norm_num, fun _ _ hy hyz ↦ abs_sum_sdiff_prime_one_div_sub_log_div_le hy hyz⟩

/-- Concrete evaluation witness: on the interval `(2, 5]`, the prime reciprocal sum over
`{3, 5}` evaluates to `1 / 3 + 1 / 5 = 8 / 15`. -/
theorem sum_sdiff_prime_one_div_two_five :
    (∑ p ∈ (Icc 1 ⌊(5 : ℝ)⌋₊).filter Nat.Prime \ (Icc 1 ⌊(2 : ℝ)⌋₊).filter Nat.Prime,
      (1 / (p : ℝ))) = 8 / 15 := by
  have h5 : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
  have h2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hset : (Icc 1 5).filter Nat.Prime \ (Icc 1 2).filter Nat.Prime = {3, 5} := by decide
  rw [h5, h2, hset, sum_pair (by decide)]
  norm_num

end IntervalPrimeReciprocalSum

end EulerProduct
