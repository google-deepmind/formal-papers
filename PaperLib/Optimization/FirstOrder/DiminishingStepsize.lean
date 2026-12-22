/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Diminishing-Stepsize Descent Recurrences and Horizon Round Complexity

Finite-horizon Chung–Robbins–Monro $O(1 / (t + \nu + l))$ convergence recurrences for noisy
sublinear descent, zero-origin specialization, objective suboptimality bounds for smooth strongly
convex descent under general linear contraction rate $\alpha > 0$, remaining-horizon ceiling
round-count inversion, and a sharpness counterexample for $\gamma \le 1$.

## Main declarations

* `Optimization.noisySublinearRecurrence_le`: finite-horizon $O(1 / (t + \nu + l))$ bound for
  `Δ (n + 1) ≤ (1 - γ / (n + ν)) * Δ n + (β / (n + ν) ^ 2) * D n` with `γ > 1`, `β ≥ 0`,
  `γ / (t + ν) ≤ 1`, and `D n ≤ Ξ`.
* `Optimization.noisySublinearRecurrence_le_add`: additive-numerator form of
  `Optimization.noisySublinearRecurrence_le` when `Ξ ≥ 0` and `Δ t ≥ 0`.
* `Optimization.noisySublinearRecurrence_zero_origin`: specialization of
  `Optimization.noisySublinearRecurrence_le` at initial index `t = 0`.
* `Optimization.lipschitzSmooth_strongConvex_diminishing_rate`,
  `Optimization.strongConvex_pointwise_diminishing_rate`: objective-gap bounds
  `((ℓ * (t + ν) / μ) * initGap + (ℓ * χ ^ 2 / (2 * (α * χ - 1))) * Ξ) / (t + ν + l)` under
  general contraction rate `α > 0` with `α * χ > 1` and stepsize scale `χ`.
* `Optimization.horizonRounds_sufficient`, `Optimization.nat_ceil_horizonRounds_le`,
  `Optimization.nat_ceil_horizonRounds_lt_add_one`,
  `Optimization.nat_ceil_horizonRounds_eq_of_eq_intCast`,
  `Optimization.isLeast_nat_ceil_horizonRounds`: remaining-horizon round-count inversion and
  natural-number ceiling bounds for target suboptimality `ε > 0`.
* `Optimization.not_noisySublinearRecurrence_of_gamma_le_one`: sharpness counterexample
  demonstrating failure of the `O(1 / (t + ν + l))` rate when `γ ≤ 1`.

## References

* Maojun Zhang, Yang Li, Dongzhu Liu, Richeng Jin, Guangxu Zhu, et al., *Joint Compression and
  Deadline Optimization for Wireless Federated Learning*, arXiv:2305.03969 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Optimization

/-! ### Diminishing-stepsize Chung–Robbins–Monro recurrences -/

/-- Finite-horizon Chung–Robbins–Monro `O(1 / (t + ν + l))` convergence recurrence: if
`0 < (t : ℝ) + ν`, `1 < γ`, `0 ≤ β`, `γ / ((t : ℝ) + ν) ≤ 1`, and over `t ≤ n < t + l` we have
`0 ≤ Δ n`, `D n ≤ Ξ`, and
`Δ (n + 1) ≤ (1 - γ / ((n : ℝ) + ν)) * Δ n + β / ((n : ℝ) + ν) ^ 2 * D n`, then
`Δ (t + l) ≤ max (β * Ξ / (γ - 1)) (((t : ℝ) + ν) * Δ t) / ((t : ℝ) + ν + l)`. -/
theorem noisySublinearRecurrence_le {Δ D : ℕ → ℝ} {t l : ℕ} {ν γ β Ξ : ℝ}
    (htν : 0 < (t : ℝ) + ν) (hγ : 1 < γ) (hβ : 0 ≤ β) (hstep : γ / ((t : ℝ) + ν) ≤ 1)
    (hΔ : ∀ n, t ≤ n → n < t + l → 0 ≤ Δ n)
    (hD : ∀ n, t ≤ n → n < t + l → D n ≤ Ξ)
    (hrec : ∀ n, t ≤ n → n < t + l →
      Δ (n + 1) ≤ (1 - γ / ((n : ℝ) + ν)) * Δ n + β / ((n : ℝ) + ν) ^ 2 * D n) :
    Δ (t + l) ≤ max (β * Ξ / (γ - 1)) (((t : ℝ) + ν) * Δ t) / ((t : ℝ) + ν + l) := by
  induction l with
  | zero =>
    simp only [add_zero, CharP.cast_eq_zero]
    rw [le_div_iff₀ htν, mul_comm]
    exact le_max_right _ _
  | succ k ih =>
    have hk_lt : ∀ n, t ≤ n → n < t + k → n < t + (k + 1) :=
      fun n _ hn ↦ Nat.lt_succ_of_lt hn
    have hih := ih (fun n htn hnk ↦ hΔ n htn (hk_lt n htn hnk))
      (fun n htn hnk ↦ hD n htn (hk_lt n htn hnk))
      (fun n htn hnk ↦ hrec n htn (hk_lt n htn hnk))
    set M : ℝ := max (β * Ξ / (γ - 1)) (((t : ℝ) + ν) * Δ t)
    have hΔt_nn : 0 ≤ Δ t := hΔ t le_rfl (by omega)
    have hM_nn : 0 ≤ M := le_trans (mul_nonneg htν.le hΔt_nn) (le_max_right _ _)
    set n : ℕ := t + k
    set u : ℝ := (n : ℝ) + ν
    have hu_eq : u = (t : ℝ) + ν + k := by
      simp only [u, n, Nat.cast_add]
      ring
    have hu_pos : 0 < u := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have htu_le : (t : ℝ) + ν ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hγ_pos : 0 < γ := zero_lt_one.trans hγ
    have h1_sub_nn : 0 ≤ 1 - γ / u := by
      rw [sub_nonneg]
      exact (div_le_div_of_nonneg_left hγ_pos.le htν htu_le).trans hstep
    have hΔn_le : Δ n ≤ M / u := by simpa [n, hu_eq] using hih
    have hDn_le : D n ≤ Ξ := hD n (Nat.le_add_right t k) (Nat.lt_succ_self n)
    have hrec_n : Δ (n + 1) ≤ (1 - γ / u) * Δ n + β / u ^ 2 * D n :=
      hrec n (Nat.le_add_right t k) (Nat.lt_succ_self n)
    have hβΞ : β * Ξ ≤ (γ - 1) * M := by
      rw [← div_le_iff₀' (sub_pos.mpr hγ)]
      exact le_max_left _ _
    have hstep1 : Δ (n + 1) ≤ (1 - γ / u) * (M / u) + ((γ - 1) * M) / u ^ 2 := by
      have h1 : (1 - γ / u) * Δ n ≤ (1 - γ / u) * (M / u) :=
        mul_le_mul_of_nonneg_left hΔn_le h1_sub_nn
      have h2 : β / u ^ 2 * D n ≤ ((γ - 1) * M) / u ^ 2 := by
        calc β / u ^ 2 * D n ≤ β / u ^ 2 * Ξ :=
              mul_le_mul_of_nonneg_left hDn_le (by positivity)
          _ = (β * Ξ) / u ^ 2 := by ring
          _ ≤ ((γ - 1) * M) / u ^ 2 :=
              div_le_div_of_nonneg_right hβΞ (sq_nonneg u)
      linarith
    have hid : (1 - γ / u) * (M / u) + ((γ - 1) * M) / u ^ 2 = ((u - 1) / u ^ 2) * M := by
      field_simp [hu_pos.ne']
      ring
    have hfrac : (u - 1) / u ^ 2 ≤ 1 / (u + 1) := by
      have hu1_pos : 0 < u + 1 := by linarith
      rw [div_le_div_iff₀ (sq_pos_of_pos hu_pos) hu1_pos]
      nlinarith
    have hu1_eq : u + 1 = (t : ℝ) + ν + ((k + 1 : ℕ) : ℝ) := by
      rw [hu_eq, Nat.cast_succ]
      ring
    calc Δ (t + (k + 1)) = Δ (n + 1) := by simp [n, add_assoc]
      _ ≤ ((u - 1) / u ^ 2) * M := by linarith [hstep1, hid]
      _ ≤ (1 / (u + 1)) * M := mul_le_mul_of_nonneg_right hfrac hM_nn
      _ = M / ((t : ℝ) + ν + ((k + 1 : ℕ) : ℝ)) := by rw [hu1_eq]; ring

/-- Additive-numerator corollary of `Optimization.noisySublinearRecurrence_le` when `0 ≤ Ξ` and
`0 ≤ Δ t`:
`Δ (t + l) ≤ (((t : ℝ) + ν) * Δ t + β * Ξ / (γ - 1)) / ((t : ℝ) + ν + l)`. -/
theorem noisySublinearRecurrence_le_add {Δ D : ℕ → ℝ} {t l : ℕ} {ν γ β Ξ : ℝ}
    (htν : 0 < (t : ℝ) + ν) (hγ : 1 < γ) (hβ : 0 ≤ β) (hstep : γ / ((t : ℝ) + ν) ≤ 1)
    (hΞ : 0 ≤ Ξ) (hΔt : 0 ≤ Δ t)
    (hΔ : ∀ n, t ≤ n → n < t + l → 0 ≤ Δ n)
    (hD : ∀ n, t ≤ n → n < t + l → D n ≤ Ξ)
    (hrec : ∀ n, t ≤ n → n < t + l →
      Δ (n + 1) ≤ (1 - γ / ((n : ℝ) + ν)) * Δ n + β / ((n : ℝ) + ν) ^ 2 * D n) :
    Δ (t + l) ≤ (((t : ℝ) + ν) * Δ t + β * Ξ / (γ - 1)) / ((t : ℝ) + ν + l) := by
  have hle := noisySublinearRecurrence_le htν hγ hβ hstep hΔ hD hrec
  have hden : 0 < (t : ℝ) + ν + l := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have h1 : 0 ≤ β * Ξ / (γ - 1) := div_nonneg (mul_nonneg hβ hΞ) (sub_pos.mpr hγ).le
  have h2 : 0 ≤ ((t : ℝ) + ν) * Δ t := mul_nonneg htν.le hΔt
  have hmax : max (β * Ξ / (γ - 1)) (((t : ℝ) + ν) * Δ t) ≤
      ((t : ℝ) + ν) * Δ t + β * Ξ / (γ - 1) :=
    max_le (le_add_of_nonneg_left h2) (le_add_of_nonneg_right h1)
  exact hle.trans (div_le_div_of_nonneg_right hmax hden.le)

/-- Zero-origin specialization of `Optimization.noisySublinearRecurrence_le` at `t = 0`:
`Δ l ≤ max (β * Ξ / (γ - 1)) (ν * Δ 0) / (ν + l)`. -/
theorem noisySublinearRecurrence_zero_origin {Δ D : ℕ → ℝ} {l : ℕ} {ν γ β Ξ : ℝ}
    (hν : 0 < ν) (hγ : 1 < γ) (hβ : 0 ≤ β) (hstep : γ / ν ≤ 1)
    (hΔ : ∀ n, n < l → 0 ≤ Δ n)
    (hD : ∀ n, n < l → D n ≤ Ξ)
    (hrec : ∀ n, n < l →
      Δ (n + 1) ≤ (1 - γ / ((n : ℝ) + ν)) * Δ n + β / ((n : ℝ) + ν) ^ 2 * D n) :
    Δ l ≤ max (β * Ξ / (γ - 1)) (ν * Δ 0) / (ν + l) := by
  have hle := noisySublinearRecurrence_le (Δ := Δ) (D := D) (t := 0) (l := l)
    (ν := ν) (γ := γ) (β := β) (Ξ := Ξ)
    (by simpa using hν) hγ hβ (by simpa using hstep)
    (fun n _ hn ↦ hΔ n (by simpa using hn))
    (fun n _ hn ↦ hD n (by simpa using hn))
    (fun n _ hn ↦ hrec n (by simpa using hn))
  simpa using hle

/-! ### Specialization to smooth and strongly convex objectives -/

/-- Suboptimality-gap bound for diminishing-stepsize descent with contraction rate `α` and
stepsize scale `χ` satisfying `1 < α * χ` and `α * χ / ((t : ℝ) + ν) ≤ 1`: combining
`expGap (t + l) ≤ (ℓ / 2) * Δ (t + l)` with `Δ t ≤ (2 / μ) * initGap` yields
`expGap (t + l) ≤ ((ℓ * (t + ν) / μ) * initGap + (ℓ * χ ^ 2 / (2 * (α * χ - 1))) * Ξ) /`
`(t + ν + l)`. -/
theorem lipschitzSmooth_strongConvex_diminishing_rate
    {ℓ μ α χ ν Ξ initGap : ℝ} {Δ D expGap : ℕ → ℝ} {t l : ℕ}
    (hℓ : 0 < ℓ) (hμ : 0 < μ) (htν : 0 < (t : ℝ) + ν)
    (hαχ : 1 < α * χ) (hstep : α * χ / ((t : ℝ) + ν) ≤ 1)
    (hΞ : 0 ≤ Ξ) (hΔt_nn : 0 ≤ Δ t)
    (hexpGap : expGap (t + l) ≤ (ℓ / 2) * Δ (t + l))
    (hΔt : Δ t ≤ (2 / μ) * initGap)
    (hΔ : ∀ n, t ≤ n → n < t + l → 0 ≤ Δ n)
    (hD : ∀ n, t ≤ n → n < t + l → D n ≤ Ξ)
    (hrec : ∀ n, t ≤ n → n < t + l →
      Δ (n + 1) ≤ (1 - α * χ / ((n : ℝ) + ν)) * Δ n +
        χ ^ 2 / ((n : ℝ) + ν) ^ 2 * D n) :
    expGap (t + l) ≤
      ((ℓ * ((t : ℝ) + ν) / μ) * initGap +
        (ℓ * χ ^ 2 / (2 * (α * χ - 1))) * Ξ) / ((t : ℝ) + ν + l) := by
  have hrec_le := noisySublinearRecurrence_le_add htν hαχ (sq_nonneg χ) hstep hΞ hΔt_nn hΔ hD hrec
  have hexp_le : expGap (t + l) ≤
      (ℓ / 2) * ((((t : ℝ) + ν) * Δ t + χ ^ 2 * Ξ / (α * χ - 1)) / ((t : ℝ) + ν + l)) :=
    hexpGap.trans (mul_le_mul_of_nonneg_left hrec_le (by positivity))
  have hterm1 : (ℓ / 2) * ((t : ℝ) + ν) * Δ t ≤ (ℓ * ((t : ℝ) + ν) / μ) * initGap := by
    have hid1 : (ℓ / 2) * ((t : ℝ) + ν) * Δ t =
        (ℓ * ((t : ℝ) + ν) / μ) * (μ / 2 * Δ t) := by
      field_simp [hμ.ne']
    have hquad : μ / 2 * Δ t ≤ initGap := by
      have h1 := mul_le_mul_of_nonneg_left hΔt (by positivity : 0 ≤ μ / 2)
      have hid2 : μ / 2 * ((2 / μ) * initGap) = initGap := by
        field_simp [hμ.ne']
      linarith
    rw [hid1]
    exact mul_le_mul_of_nonneg_left hquad (by positivity)
  have hterm2 : (ℓ / 2) * (χ ^ 2 * Ξ / (α * χ - 1)) =
      (ℓ * χ ^ 2 / (2 * (α * χ - 1))) * Ξ := by
    have hne : α * χ - 1 ≠ 0 := by linarith
    field_simp [hne]
  have hden_pos : 0 < (t : ℝ) + ν + l := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hnum_le : (ℓ / 2) * (((t : ℝ) + ν) * Δ t + χ ^ 2 * Ξ / (α * χ - 1)) ≤
      (ℓ * ((t : ℝ) + ν) / μ) * initGap + (ℓ * χ ^ 2 / (2 * (α * χ - 1))) * Ξ := by
    linarith
  calc expGap (t + l)
      ≤ ((ℓ / 2) * (((t : ℝ) + ν) * Δ t + χ ^ 2 * Ξ / (α * χ - 1))) /
          ((t : ℝ) + ν + l) := by
        simpa only [mul_div_assoc'] using hexp_le
    _ ≤ ((ℓ * ((t : ℝ) + ν) / μ) * initGap +
          (ℓ * χ ^ 2 / (2 * (α * χ - 1))) * Ξ) / ((t : ℝ) + ν + l) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le

/-- Pointwise inner-product-space specialization of
`Optimization.lipschitzSmooth_strongConvex_diminishing_rate` for an `ℓ`-smooth
(`TauCeti.HasLipschitzGrad ℓ f gradF`, `0 < ℓ`) and `μ`-strongly convex
(`StrongConvexOn Set.univ μ f`, `0 < μ`) objective on a nontrivial real inner product space `E`
with global minimizer `xStar` and iterate `x_t` satisfying `Δ t ≤ ‖x_t - xStar‖ ^ 2`. -/
theorem strongConvex_pointwise_diminishing_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {f : E → ℝ} {gradF : E → E} {ℓ μ : ℝ}
    (hℓ : 0 < ℓ) (hsmooth : TauCeti.HasLipschitzGrad ℓ f gradF)
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f)
    {xStar x_t : E} (hmin : IsMinOn f Set.univ xStar)
    {Δ D expGap : ℕ → ℝ} {t l : ℕ} {α χ ν Ξ : ℝ}
    (htν : 0 < (t : ℝ) + ν) (hα : 0 < α) (hα_le : α ≤ 2 * μ)
    (hαχ : 1 < α * χ) (hstep : χ / ((t : ℝ) + ν) ≤ 1 / (2 * ℓ))
    (hΞ : 0 ≤ Ξ) (hΔt_nn : 0 ≤ Δ t)
    (hexpGap : expGap (t + l) ≤ (ℓ / 2) * Δ (t + l))
    (hΔt : Δ t ≤ ‖x_t - xStar‖ ^ 2)
    (hΔ : ∀ n, t ≤ n → n < t + l → 0 ≤ Δ n)
    (hD : ∀ n, t ≤ n → n < t + l → D n ≤ Ξ)
    (hrec : ∀ n, t ≤ n → n < t + l →
      Δ (n + 1) ≤ (1 - α * χ / ((n : ℝ) + ν)) * Δ n +
        χ ^ 2 / ((n : ℝ) + ν) ^ 2 * D n) :
    expGap (t + l) ≤
      ((ℓ * ((t : ℝ) + ν) / μ) * (f x_t - f xStar) +
        (ℓ * χ ^ 2 / (2 * (α * χ - 1))) * Ξ) / ((t : ℝ) + ν + l) := by
  have hμℓ : μ ≤ ℓ := hconv.le_of_hasLipschitzGrad hsmooth
  have hχ_pos : 0 < χ := by nlinarith
  have hstep' : α * χ / ((t : ℝ) + ν) ≤ 1 := by
    have h1 : α * χ / ((t : ℝ) + ν) = α * (χ / ((t : ℝ) + ν)) := by ring
    have h2 : α * (χ / ((t : ℝ) + ν)) ≤ (2 * μ) * (1 / (2 * ℓ)) :=
      mul_le_mul hα_le hstep (by positivity) (by positivity)
    have h3 : (2 * μ) * (1 / (2 * ℓ)) = μ / ℓ := by field_simp [hℓ.ne']
    have h4 : μ / ℓ ≤ 1 := (div_le_one hℓ).mpr hμℓ
    linarith
  have hquad : μ / 2 * ‖x_t - xStar‖ ^ 2 ≤ f x_t - f xStar :=
    hconv.half_mul_norm_sub_sq_le_of_isMin hmin x_t
  have hΔt' : Δ t ≤ (2 / μ) * (f x_t - f xStar) := by
    have h1 : Δ t ≤ (2 / μ) * (μ / 2 * ‖x_t - xStar‖ ^ 2) := by
      have hid : (2 / μ) * (μ / 2 * ‖x_t - xStar‖ ^ 2) = ‖x_t - xStar‖ ^ 2 := by
        field_simp [hμ.ne']
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hquad (by positivity))
  exact lipschitzSmooth_strongConvex_diminishing_rate hℓ hμ htν hαχ hstep' hΞ hΔt_nn
    hexpGap hΔt' hΔ hD hrec

/-! ### Remaining-horizon round-count inversion -/

/-- Sufficient remaining-horizon round bound: for `0 < ε` and `0 < t_plus_nu`, any `l : ℕ` with
`(C0 + C1) / ε - t_plus_nu ≤ l` satisfies `(C0 + C1) / (t_plus_nu + l) ≤ ε`. -/
theorem horizonRounds_sufficient {C0 C1 ε t_plus_nu : ℝ} (hε : 0 < ε) (htν : 0 < t_plus_nu)
    {l : ℕ} (hl : (C0 + C1) / ε - t_plus_nu ≤ l) :
    (C0 + C1) / (t_plus_nu + l) ≤ ε := by
  have hden : 0 < t_plus_nu + l := by linarith [Nat.cast_nonneg (α := ℝ) l]
  rw [div_le_iff₀ hden, mul_comm]
  have h1 : (C0 + C1) / ε ≤ t_plus_nu + l := sub_le_iff_le_add'.mp hl
  rwa [div_le_iff₀ hε] at h1

/-- The natural-number ceiling `⌈(C0 + C1) / ε - t_plus_nu⌉₊` achieves the target accuracy
`(C0 + C1) / (t_plus_nu + ⌈(C0 + C1) / ε - t_plus_nu⌉₊) ≤ ε`. -/
theorem nat_ceil_horizonRounds_le {C0 C1 ε t_plus_nu : ℝ} (hε : 0 < ε) (htν : 0 < t_plus_nu) :
    (C0 + C1) / (t_plus_nu + ⌈(C0 + C1) / ε - t_plus_nu⌉₊) ≤ ε :=
  horizonRounds_sufficient hε htν (Nat.le_ceil _)

/-- When `0 ≤ (C0 + C1) / ε - t_plus_nu`, the natural-number ceiling
`⌈(C0 + C1) / ε - t_plus_nu⌉₊` strictly precedes `(C0 + C1) / ε - t_plus_nu + 1`. -/
theorem nat_ceil_horizonRounds_lt_add_one {C0 C1 ε t_plus_nu : ℝ}
    (hl : 0 ≤ (C0 + C1) / ε - t_plus_nu) :
    (⌈(C0 + C1) / ε - t_plus_nu⌉₊ : ℝ) < (C0 + C1) / ε - t_plus_nu + 1 :=
  Nat.ceil_lt_add_one hl

/-- When `(C0 + C1) / ε - t_plus_nu` is a nonnegative integer `k : ℤ`, its natural-number ceiling
equals `(C0 + C1) / ε - t_plus_nu` exactly. -/
theorem nat_ceil_horizonRounds_eq_of_eq_intCast {C0 C1 ε t_plus_nu : ℝ} {k : ℤ}
    (hk_nn : 0 ≤ k) (hk : (C0 + C1) / ε - t_plus_nu = k) :
    (⌈(C0 + C1) / ε - t_plus_nu⌉₊ : ℝ) = (C0 + C1) / ε - t_plus_nu := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nn
  rw [hk]
  simp

/-- `⌈(C0 + C1) / ε - t_plus_nu⌉₊` is the least natural number `l` satisfying
`(C0 + C1) / ε - t_plus_nu ≤ l`. -/
theorem isLeast_nat_ceil_horizonRounds (C0 C1 ε t_plus_nu : ℝ) :
    IsLeast {l : ℕ | (C0 + C1) / ε - t_plus_nu ≤ l} ⌈(C0 + C1) / ε - t_plus_nu⌉₊ :=
  ⟨Nat.le_ceil ((C0 + C1) / ε - t_plus_nu), fun _ hl ↦ Nat.ceil_le.mpr hl⟩

/-! ### Sharpness counterexample for `γ ≤ 1` -/

private noncomputable def badRecurrenceSeq (γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 1 => (1 - γ / (n : ℝ)) * badRecurrenceSeq γ n + 1 / (n : ℝ) ^ 2

private lemma harmonic_sum_le (m : ℕ) :
    (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1)) ≤ m := by
  calc (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1))
      ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
    _ = m := by simp

private lemma half_nat_le_harmonic_two_pow :
    ∀ m : ℕ, (m : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ m), (1 : ℝ) / ((k : ℝ) + 1)
  | 0 => by norm_num
  | m + 1 => by
    have ih := half_nat_le_harmonic_two_pow m
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have htail : (1 : ℝ) / 2 ≤
        ∑ k ∈ Finset.range (2 ^ m), (1 : ℝ) / (((2 ^ m + k : ℕ) : ℝ) + 1) := by
      have hterm : ∀ k ∈ Finset.range (2 ^ m),
          (1 : ℝ) / (2 * ((2 ^ m : ℕ) : ℝ)) ≤ (1 : ℝ) / (((2 ^ m + k : ℕ) : ℝ) + 1) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hpos : (0 : ℝ) < ((2 ^ m + k : ℕ) : ℝ) + 1 := by positivity
        refine one_div_le_one_div_of_le hpos ?_
        exact_mod_cast (by omega : 2 ^ m + k + 1 ≤ 2 * 2 ^ m)
      calc (1 : ℝ) / 2
          = ∑ _k ∈ Finset.range (2 ^ m), (1 : ℝ) / (2 * ((2 ^ m : ℕ) : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have h2m : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [h2m]
        _ ≤ ∑ k ∈ Finset.range (2 ^ m), (1 : ℝ) / (((2 ^ m + k : ℕ) : ℝ) + 1) :=
            Finset.sum_le_sum hterm
    rw [Nat.cast_succ]
    linarith

private lemma harmonic_div_le_badRecurrenceSeq {γ : ℝ} (hγ : γ ≤ 1) :
    ∀ m : ℕ, (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1)) / (2 * ((m : ℝ) + 1)) ≤
      badRecurrenceSeq γ (m + 1)
  | 0 => by simp [badRecurrenceSeq]
  | m + 1 => by
    set n : ℕ := m + 1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos m)
    have h_ih := harmonic_div_le_badRecurrenceSeq hγ m
    have h_hm : (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1)) ≤ m := harmonic_sum_le m
    have h_nn : 0 ≤ (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1)) / (2 * ((m : ℝ) + 1)) := by
      refine div_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity) (by positivity)
    have h_coeff : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 - γ / (n : ℝ) := by
      have h1 : γ / (n : ℝ) ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hγ hn_pos.le
      have h2 : ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    have h_coeff_nn : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      have hm1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_pos m
      exact div_nonneg (sub_nonneg.mpr hm1) hn_pos.le
    have h_step : badRecurrenceSeq γ (n + 1) =
        (1 - γ / (n : ℝ)) * badRecurrenceSeq γ n + 1 / (n : ℝ) ^ 2 := by
      simp [badRecurrenceSeq, n]
    rw [show m + 1 + 1 = n + 1 by rfl, h_step]
    have h_mul : ((n : ℝ) - 1) / (n : ℝ) *
        ((∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1)) / (2 * ((m : ℝ) + 1))) ≤
        (1 - γ / (n : ℝ)) * badRecurrenceSeq γ n := by
      calc ((n : ℝ) - 1) / (n : ℝ) *
            ((∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1)) / (2 * ((m : ℝ) + 1)))
          ≤ ((n : ℝ) - 1) / (n : ℝ) * badRecurrenceSeq γ n :=
            mul_le_mul_of_nonneg_left h_ih h_coeff_nn
        _ ≤ (1 - γ / (n : ℝ)) * badRecurrenceSeq γ n :=
            mul_le_mul_of_nonneg_right h_coeff (h_nn.trans h_ih)
    set H : ℝ := ∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1)
    have h_sum_succ :
        (∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k : ℝ) + 1)) / (2 * (((m + 1 : ℕ) : ℝ) + 1)) =
        (H + 1 / (n : ℝ)) / (2 * ((n : ℝ) + 1)) := by
      rw [Finset.sum_range_succ]
      simp [H, n, Nat.cast_succ]
    rw [h_sum_succ]
    have h_alg : (H + 1 / (n : ℝ)) / (2 * ((n : ℝ) + 1)) ≤
        ((n : ℝ) - 1) / (n : ℝ) * (H / (2 * ((m : ℝ) + 1))) + 1 / (n : ℝ) ^ 2 := by
      have hm_eq : ((m : ℝ) + 1) = n := by simp [n, Nat.cast_succ]
      rw [hm_eq]
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      rw [← sub_nonneg]
      have hdiff : ((n : ℝ) - 1) / (n : ℝ) * (H / (2 * (n : ℝ))) + 1 / (n : ℝ) ^ 2 -
          (H + 1 / (n : ℝ)) / (2 * ((n : ℝ) + 1)) =
          ((n : ℝ) + 2 - H) / (2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1)) := by
        field_simp [hn_pos.ne', hn1_pos.ne']
        ring
      rw [hdiff]
      have hH_le : H ≤ (n : ℝ) + 2 := by
        have hm_le : (m : ℝ) ≤ n := by simp [n, Nat.cast_succ]
        linarith [h_hm]
      exact div_nonneg (sub_nonneg.mpr hH_le) (by positivity)
    linarith

/-- Sharpness counterexample for `1 < γ`: for any `γ ≤ 1`, there exist sequences `Δ, D` and
parameters `t, ν, β, Ξ` satisfying all hypotheses of `Optimization.noisySublinearRecurrence_le`
except `1 < γ` for every `n ≥ t`, yet for every constant `C : ℝ` there exists `l : ℕ` with
`C / ((t : ℝ) + ν + l) < Δ (t + l)` (so `Δ (t + l)` is not `O(1 / (t + ν + l))`). -/
theorem not_noisySublinearRecurrence_of_gamma_le_one {γ : ℝ} (hγ : γ ≤ 1) :
    ∃ (Δ D : ℕ → ℝ) (t : ℕ) (ν β Ξ : ℝ),
      0 < (t : ℝ) + ν ∧ 0 ≤ β ∧ γ / ((t : ℝ) + ν) ≤ 1 ∧
      (∀ n, t ≤ n → 0 ≤ Δ n) ∧
      (∀ n, t ≤ n → D n ≤ Ξ) ∧
      (∀ n, t ≤ n →
        Δ (n + 1) ≤ (1 - γ / ((n : ℝ) + ν)) * Δ n + β / ((n : ℝ) + ν) ^ 2 * D n) ∧
      ∀ C : ℝ, ∃ l : ℕ, C / ((t : ℝ) + ν + l) < Δ (t + l) := by
  refine ⟨badRecurrenceSeq γ, fun _ ↦ 1, 1, 0, 1, 1, ?_⟩
  have hnonneg : ∀ k : ℕ, 0 ≤ badRecurrenceSeq γ (k + 1) := fun k ↦
    le_trans (div_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity) (by positivity))
      (harmonic_div_le_badRecurrenceSeq hγ k)
  refine ⟨by norm_num, zero_le_one, by simpa using hγ, fun n hn ↦ ?_, fun _ _ ↦ le_rfl,
    fun n hn ↦ ?_, fun C ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [add_comm] using hnonneg k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [badRecurrenceSeq]
  · set m : ℕ := ⌈4 * max C 0 + 1⌉₊
    set l : ℕ := 2 ^ m
    refine ⟨l, ?_⟩
    have hm_ge : 4 * max C 0 + 1 ≤ m := Nat.le_ceil _
    have hl_ge : 2 * C + 1 / 2 ≤ ∑ k ∈ Finset.range l, (1 : ℝ) / ((k : ℝ) + 1) := by
      have h1 := half_nat_le_harmonic_two_pow m
      have hC : C ≤ max C 0 := le_max_left C 0
      linarith
    have hbound := harmonic_div_le_badRecurrenceSeq hγ l
    have hlt : C / (l + 1 : ℝ) <
        (∑ k ∈ Finset.range l, (1 : ℝ) / ((k : ℝ) + 1)) / (2 * ((l : ℝ) + 1)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      nlinarith
    have h_eq1 : ((1 : ℕ) : ℝ) + 0 + l = (l : ℝ) + 1 := by ring
    have h_eq2 : badRecurrenceSeq γ (1 + l) = badRecurrenceSeq γ (l + 1) := by ring_nf
    rw [h_eq1, h_eq2]
    exact hlt.trans_le hbound

end Optimization

end
