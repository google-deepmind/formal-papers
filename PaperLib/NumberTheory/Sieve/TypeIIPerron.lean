module

public import PaperLib.NumberTheory.Sieve.BombieriVinogradov

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

/-!
# Vaughan Type I/II Character-Sum Bounds via Truncated Perron Integrals

This module develops the large-conductor Vaughan Type I/II machinery needed for the full-moduli
Bombieri–Vinogradov theorem in `PaperLib.NumberTheory.Sieve.FullBombieriVinogradov`:

- **Logarithmic absorption and primitive-character counts**: `Real.exists_threshold_rpow_log_le`
  and `Chebyshev.inv_totient_mul_card_primitive_le_one`.
- **Uniform Type I and short Vaughan bounds**: `Chebyshev.norm_psiTwist_sub_vaughanTypeII_le`,
  bounding the difference between $\psi(y, \chi)$ and Vaughan's bilinear Type II sum uniformly over
  $2 \le y \le x$ by Pólya–Vinogradov.
- **Truncated Perron separation and dyadic bilinear Large Sieve**:
  `Chebyshev.integral_inv_norm_ofReal_add_mul_I_le`,
  `Chebyshev.norm_vaughanTypeII_block_le_perron`,
  `Chebyshev.sum_dyadic_shell_vaughanTypeII_le`, and
  `Chebyshev.exists_large_conductor_psiTwist_sup_le`.

## Main declarations

- `Real.exists_threshold_rpow_log_le`.
- `Chebyshev.inv_totient_mul_card_primitive_le_one`.
- `Chebyshev.norm_psiTwist_sub_vaughanTypeII_le`.
- `Chebyshev.integral_inv_norm_ofReal_add_mul_I_le`.
- `Chebyshev.norm_vaughanTypeII_block_le_perron`.
- `Chebyshev.sum_dyadic_shell_vaughanTypeII_le`.
- `Chebyshev.exists_large_conductor_psiTwist_sup_le`.

## References

* Giulio Malavolta, Alon Rosen, *Uncertainty Principles for the Number Theoretic Transform*,
  arXiv:2606.08662 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset DirichletCharacter ArithmeticFunction LargeSieve

/-! ### Logarithmic-power absorption threshold -/

/-- For every real $K \in \mathbb{R}$ and $\delta > 0$, there exists $X_0 \ge e^{20}$ such that
$(\log x)^K \le x^\delta$ for all $x \ge X_0$. -/
theorem Real.exists_threshold_rpow_log_le (K δ : ℝ) (hδ : 0 < δ) :
    ∃ X₀ : ℝ, Real.exp 20 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → (Real.log x) ^ K ≤ x ^ δ := by
  let m : ℕ := Nat.ceil (max K 0)
  let C : ℝ := (m.factorial : ℝ) / (δ / 2) ^ m
  have hC_pos : 0 < C := by positivity
  refine ⟨max (Real.exp 20) (C ^ (2 / δ)), le_max_left _ _, fun x hx ↦ ?_⟩
  have hexp20 : Real.exp 20 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := (Real.exp_pos 20).trans_le hexp20
  have hlog_ge1 : 1 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      ((Real.exp_le_exp.mpr (by norm_num)).trans hexp20)
  have hpow_le : (Real.log x) ^ K ≤ (Real.log x) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 ((le_max_left K 0).trans (Nat.le_ceil _))
  have hexp_taylor : ((δ / 2) * Real.log x) ^ m / (m.factorial : ℝ) ≤ x ^ (δ / 2) := by
    simpa [Real.rpow_def_of_pos hx_pos, mul_comm] using
      Real.pow_div_factorial_le_exp ((δ / 2) * Real.log x) (by positivity) m
  have hlogm_le : (Real.log x) ^ m ≤ C * x ^ (δ / 2) := by
    rw [mul_pow] at hexp_taylor
    have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hexp_taylor
    dsimp [C]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [show (Real.log x) ^ m * (δ / 2) ^ m = (δ / 2) ^ m * (Real.log x) ^ m by ring,
      show x ^ (δ / 2) * (m.factorial : ℝ) = (m.factorial : ℝ) * x ^ (δ / 2) by ring]
  have hC_le_x : C ≤ x ^ (δ / 2) := by
    have hpow := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hx)
      (by positivity : 0 ≤ δ / 2)
    rwa [← Real.rpow_mul hC_pos.le, show (2 / δ) * (δ / 2) = 1 by field_simp, Real.rpow_one] at hpow
  calc (Real.log x) ^ K ≤ (Real.log x) ^ m := hpow_le
    _ ≤ C * x ^ (δ / 2) := hlogm_le
    _ ≤ x ^ (δ / 2) * x ^ (δ / 2) := mul_le_mul_of_nonneg_right hC_le_x (by positivity)
    _ = x ^ δ := by rw [← Real.rpow_add hx_pos, add_halves]

namespace Chebyshev

private lemma two_le_exp_twenty : (2 : ℝ) ≤ Real.exp 20 :=
  Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num))

/-- For any positive modulus $d \ge 1$, the number of primitive complex Dirichlet characters
modulo $d$ is at most $\varphi(d)$, so
$\varphi(d)^{-1} \#\{\chi \bmod d \text{ primitive}\} \le 1$. -/
theorem inv_totient_mul_card_primitive_le_one {d : ℕ} (hd : 1 ≤ d) :
    (d.totient : ℝ)⁻¹ *
      (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive).card : ℝ) ≤ 1 := by
  have hnd : NeZero d := ⟨by omega⟩
  have htot_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  rw [inv_mul_le_one₀ htot_pos]
  have h1 := Finset.card_le_univ
    ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive)
  rw [Fintype.card_eq_nat_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at h1
  exact_mod_cast h1

private lemma continuous_cpow_neg_line {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    Continuous fun t : ℝ ↦ (m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) :=
  Continuous.const_cpow (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
    (Or.inl (Nat.cast_ne_zero.mpr (by omega)))

private lemma norm_natCast_cpow_neg_line_le_one {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c)
    (t : ℝ) : ‖(m : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ ≤ 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hm, show (-((c : ℂ) + t * Complex.I)).re = -c by simp]
  exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hm) (by linarith)

/-! ### Uniform Vaughan Type I/II reduction for primitive characters -/

/-- Uniform Vaughan Type I and short-sum bound for primitive characters modulo $d \ge 2$:
for $x \ge e^{20}$, $2 \le y \le x$, $d \le x$, and $U \ge 1$, the difference between
$\psi(y, \chi)$ and Vaughan's Type II bilinear sum is bounded by
$10 U^2 \sqrt{d} (\log x)^2$. -/
theorem norm_psiTwist_sub_vaughanTypeII_le {d : ℕ} (hd : 2 ≤ d) {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive) {x y : ℝ} (hx : Real.exp 20 ≤ x) (hy2 : 2 ≤ y) (hyx : y ≤ x)
    (hdx : (d : ℝ) ≤ x) {U : ℕ} (hU1 : 1 ≤ U) :
    ‖Chebyshev.psiTwist χ y -
        ∑ m ∈ Ioc U ⌊y⌋₊, ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
          (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)‖ ≤
      10 * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by
  let N : ℕ := ⌊y⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNx : (N : ℝ) ≤ x := (Nat.floor_le (by linarith)).trans hyx
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx
  have hlogN_le : Real.log N ≤ Real.log x := Real.log_le_log (Nat.cast_pos.mpr hN1) hNx
  have h1logd : 1 + Real.log d ≤ 2 * Real.log x := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    linarith [Real.log_le_log hd_pos hdx]
  have hIoc_eq : Ioc 0 N = Icc 1 N := by ext n; simp [mem_Ioc, mem_Icc]; omega
  rw [show Chebyshev.psiTwist χ y = ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod d) by
    rw [Chebyshev.psiTwist_def, hIoc_eq], DirichletCharacter.vonMangoldt_sum_eq_vaughan U U N χ]
  rw [show ((∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)) +
        vaughanTypeISum U U N χ -
        (∑ b ∈ Ioc U (min N (U * U)),
          (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod d) *
            ∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)) +
        (∑ m ∈ Ioc U N, ∑ r ∈ (Ioc U N).filter (fun r ↦ m * r ≤ N),
          (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d))) -
        (∑ m ∈ Ioc U N, ∑ r ∈ (Ioc U N).filter (fun r ↦ m * r ≤ N),
          (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)) =
      (∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)) + vaughanTypeISum U U N χ -
        (∑ b ∈ Ioc U (min N (U * U)),
          (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod d) *
            ∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)) by ring]
  have hU_ge1 : (1 : ℝ) ≤ U := Nat.one_le_cast.mpr hU1
  have hsqrt_d1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]; exact_mod_cast (by omega : 1 ≤ d)
  have hshort : ‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
      (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by
    calc ‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)‖
        ≤ ∑ _n ∈ Icc 1 (min N U), Real.log x := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun n hn ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
            exact (mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)).trans
              (vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
                ((Nat.cast_le.mpr ((mem_Icc.mp hn).2.trans (min_le_left _ _))).trans hNx))))
      _ ≤ (U : ℝ) * Real.log x := by
          simpa using mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (min_le_right N U)) (by linarith [hlogx_ge20] : 0 ≤ Real.log x)
      _ ≤ (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by
          have h1 : (U : ℝ) ≤ (U : ℝ) ^ 2 := le_self_pow₀ hU_ge1 (by omega)
          have h2 : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
          calc (U : ℝ) * Real.log x ≤ (U : ℝ) ^ 2 * (Real.log x) ^ 2 :=
                mul_le_mul h1 h2 (by linarith) (by positivity)
            _ = (U : ℝ) ^ 2 * 1 * (Real.log x) ^ 2 := by ring
            _ ≤ (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_d1 (by positivity))
                  (by positivity)
  have hpv_unw : ∀ K : ℕ, ‖∑ m ∈ Icc 1 K, χ (m : ZMod d)‖ ≤ 2 * Real.sqrt d * Real.log x :=
    fun K ↦ by
    have hbij : (∑ m ∈ Icc 1 K, χ (m : ZMod d)) = ∑ n ∈ Finset.Ioc (0 : ℤ) (K : ℤ), χ n :=
      Finset.sum_nbij (fun m : ℕ ↦ (m : ℤ))
        (fun m hm ↦ Finset.mem_Ioc.mpr ⟨by have := (mem_Icc.mp hm).1; omega,
          by have := (mem_Icc.mp hm).2; omega⟩)
        (fun _ _ _ _ h ↦ Int.ofNat.inj h)
        (fun n hn ↦ ⟨n.toNat, mem_coe.mpr (mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega,
          by have := (Finset.mem_Ioc.mp hn).2; omega⟩), by
          dsimp; have := (Finset.mem_Ioc.mp hn).1; omega⟩)
        fun _ _ ↦ by simp
    rw [hbij]
    exact (hχ.norm_sum_Ioc_le_polyaVinogradov hd 0 K).trans
      ((mul_le_mul_of_nonneg_left h1logd (Real.sqrt_nonneg _)).trans_eq (by ring))
  have hwa_le : ∀ b ∈ Icc 1 N,
      ‖(vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod d)‖ ≤ Real.log x := fun b hb ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
      ((abs_vaughanWeightA_le_log_nat (U : ℝ) (U : ℝ) b).trans (Real.log_le_log
        (Nat.cast_pos.mpr (mem_Icc.mp hb).1) ((Nat.cast_le.mpr (mem_Icc.mp hb).2).trans hNx)))
  have hwa_pv : ∀ s : Finset ℕ, (∀ b ∈ s, b ∈ Icc 1 N) →
      ‖∑ b ∈ s, (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod d) *
        ∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)‖ ≤
        (s.card : ℝ) * (Real.log x * (2 * Real.sqrt d * Real.log x)) := fun s hs ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b hb ↦
      (norm_mul_le _ _).trans (mul_le_mul (hwa_le b (hs b hb)) (hpv_unw (N / b))
        (norm_nonneg _) (by linarith [hlogx_ge20]))).trans (by simp))
  have hTI_short : ‖vaughanTypeISum U U N χ‖ ≤
      4 * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by
    rw [vaughanTypeISum_def]
    have hb1 : ‖∑ a ∈ Icc 1 (min N U), ((moebius a : ℤ) : ℂ) * χ (a : ZMod d) *
        ∑ m ∈ Icc 1 (N / a), (Real.log m : ℂ) * χ (m : ZMod d)‖ ≤
        2 * (U : ℝ) * Real.sqrt d * (Real.log x) ^ 2 := by
      calc ‖_‖ ≤ ∑ a ∈ Icc 1 (min N U), ‖((moebius a : ℤ) : ℂ) * χ (a : ZMod d)‖ *
              ‖∑ m ∈ Icc 1 (N / a), (Real.log m : ℂ) * χ (m : ZMod d)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ by rw [norm_mul])
        _ ≤ ∑ _a ∈ Icc 1 (min N U), (2 * Real.sqrt d * (Real.log x) ^ 2) :=
            Finset.sum_le_sum fun a _ ↦ by
              have hmu : ‖((moebius a : ℤ) : ℂ) * χ (a : ZMod d)‖ ≤ 1 := by
                rw [norm_mul, Complex.norm_intCast]
                have hm1 : |(moebius a : ℝ)| ≤ 1 := by
                  rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
                exact (mul_le_mul hm1 (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq
                  (one_mul 1)
              have hpv_log : ‖∑ m ∈ Icc 1 (N / a), (Real.log m : ℂ) * χ (m : ZMod d)‖ ≤
                  2 * Real.sqrt d * (Real.log x) ^ 2 := by
                rcases Nat.eq_zero_or_pos (N / a) with h0 | hpos
                · rw [h0, Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, norm_zero]
                  positivity
                · have hpv := hχ.norm_sum_Icc_log_mul_le_polyaVinogradov hd (Y := ((N / a : ℕ) : ℝ))
                    (Nat.one_le_cast.mpr hpos)
                  rw [Nat.floor_natCast] at hpv
                  have hlog_div : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log x :=
                    (Real.log_le_log (Nat.cast_pos.mpr hpos)
                      (Nat.cast_le.mpr (Nat.div_le_self N a))).trans hlogN_le
                  exact (by simpa using hpv : ‖∑ m ∈ Icc 1 (N / a),
                    (Real.log m : ℂ) * χ (m : ZMod d)‖ ≤ _).trans
                    ((mul_le_mul (mul_le_mul_of_nonneg_left h1logd (Real.sqrt_nonneg _))
                      hlog_div (Real.log_natCast_nonneg _) (by positivity)).trans_eq (by ring))
              exact (mul_le_mul hmu hpv_log (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ ≤ 2 * (U : ℝ) * Real.sqrt d * (Real.log x) ^ 2 := by
            calc ∑ _a ∈ Icc 1 (min N U), (2 * Real.sqrt d * (Real.log x) ^ 2)
                = ((min N U : ℕ) : ℝ) * (2 * Real.sqrt d * (Real.log x) ^ 2) := by simp
              _ ≤ (U : ℝ) * (2 * Real.sqrt d * (Real.log x) ^ 2) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right N U)) (by positivity)
              _ = 2 * (U : ℝ) * Real.sqrt d * (Real.log x) ^ 2 := by ring
    have hb2 : ‖∑ b ∈ Icc 1 (min N U),
        (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod d) *
          ∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)‖ ≤
        2 * (U : ℝ) * Real.sqrt d * (Real.log x) ^ 2 := by
      refine (hwa_pv (Icc 1 (min N U)) fun b hb ↦ mem_Icc.mpr
        ⟨(mem_Icc.mp hb).1, (mem_Icc.mp hb).2.trans (min_le_left _ _)⟩).trans ?_
      have hcard : ((Icc 1 (min N U)).card : ℝ) ≤ U := by simp
      calc _ ≤ (U : ℝ) * (Real.log x * (2 * Real.sqrt d * Real.log x)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * (U : ℝ) * Real.sqrt d * (Real.log x) ^ 2 := by ring
    have hU_sq : (U : ℝ) ≤ (U : ℝ) ^ 2 := le_self_pow₀ hU_ge1 (by omega)
    exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans (by
      have h_nn : 0 ≤ Real.sqrt d * (Real.log x) ^ 2 := by positivity
      nlinarith))
  have hTI_long : ‖∑ b ∈ Ioc U (min N (U * U)),
      (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod d) *
        ∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)‖ ≤
      2 * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by
    refine (hwa_pv (Ioc U (min N (U * U))) fun b hb ↦ mem_Icc.mpr
      ⟨by have := (mem_Ioc.mp hb).1; omega, (mem_Ioc.mp hb).2.trans (min_le_left _ _)⟩).trans ?_
    have hcard : ((Ioc U (min N (U * U))).card : ℝ) ≤ (U : ℝ) ^ 2 := by
      have hc : (Ioc U (min N (U * U))).card ≤ U * U :=
        (Nat.card_Ioc U _).le.trans ((Nat.sub_le _ _).trans (min_le_right _ _))
      exact_mod_cast hc.trans_eq (sq U).symm
    calc _ ≤ (U : ℝ) ^ 2 * (Real.log x * (2 * Real.sqrt d * Real.log x)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by ring
  have h_nn : (0 : ℝ) ≤ (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by positivity
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hshort hTI_short))
    hTI_long)).trans (by nlinarith)

/-! ### Perron separation and dyadic Type II Large Sieve estimate -/

/-- Vertical integral bound $\int_{-T}^T \|c + i t\|^{-1}\,dt \le 2 + 2 \log(T / c)$ for
$0 < c \le T$. -/
theorem integral_inv_norm_ofReal_add_mul_I_le {c T : ℝ} (hc : 0 < c) (hT : c ≤ T) :
    ∫ t in (-T)..T, ‖(c : ℂ) + t * Complex.I‖⁻¹ ≤ 2 + 2 * Real.log (T / c) := by
  have hne : ∀ t : ℝ, (c : ℂ) + t * Complex.I ≠ 0 := fun t h ↦
    hc.ne' (by simpa using congr_arg Complex.re h)
  have hcont : Continuous fun t : ℝ ↦ ‖(c : ℂ) + t * Complex.I‖⁻¹ :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.inv₀
      fun t ↦ norm_ne_zero_iff.mpr (hne t)
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ ‖(c : ℂ) + t * Complex.I‖⁻¹)
      MeasureTheory.volume a b := fun a b ↦ hcont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-T) 0) (hint 0 T)]
  have hneg_eq : ∫ t in (-T)..(0 : ℝ), ‖(c : ℂ) + t * Complex.I‖⁻¹ =
      ∫ t in (0 : ℝ)..T, ‖(c : ℂ) + t * Complex.I‖⁻¹ := by
    have h1 := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ ↦ ‖(c : ℂ) + t * Complex.I‖⁻¹) (a := (0 : ℝ)) (b := T)
    simp only [neg_zero] at h1; rw [← h1]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.norm_add_mul_I, Complex.norm_add_mul_I, neg_sq]
  rw [hneg_eq, ← two_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 c) (hint c T)]
  have hpart1 : ∫ t in (0 : ℝ)..c, ‖(c : ℂ) + t * Complex.I‖⁻¹ ≤ 1 := by
    have hmono := intervalIntegral.integral_mono_on hc.le (hint 0 c)
      (intervalIntegrable_const (c := c⁻¹)) fun t _ ↦ inv_anti₀ hc (by
        rw [Complex.norm_add_mul_I]
        exact (Real.sqrt_sq hc.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg t])))
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_inv_cancel₀ hc.ne'] at hmono
  have hpart2 : ∫ t in c..T, ‖(c : ℂ) + t * Complex.I‖⁻¹ ≤ Real.log (T / c) := by
    have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) MeasureTheory.volume c T :=
      (continuousOn_id.inv₀ fun t ht ↦ by
        rw [Set.uIcc_of_le hT] at ht; exact ne_of_gt (lt_of_lt_of_le hc ht.1)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hT (hint c T) hinv_int fun t ht ↦
      inv_anti₀ (lt_of_lt_of_le hc ht.1) (by
        rw [Complex.norm_add_mul_I]
        exact (Real.sqrt_sq (lt_of_lt_of_le hc ht.1).le).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg c])))
    rwa [integral_inv_of_pos hc (hc.trans_le hT)] at hmono
  linarith

private lemma bddAbove_vaughanTypeII_blk {d : ℕ} (χ : DirichletCharacter ℂ d)
    (U M M' R_max : ℕ) (x : ℝ) :
    BddAbove ((fun y ↦
      ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)‖) ''
      Set.Icc 2 x) := by
  refine ⟨∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max, |vaughanWeightB (U : ℝ) m| * vonMangoldt r, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun r _ _ ↦ by positivity))).trans
    (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun r _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)

/-- Truncated Perron separation on a dyadic block $(M, M'] \times (U, R_{\max}]$: for $x \ge e^{20}$
and any $y \in [2, x]$, the truncated Type II sum is bounded by a $y$-independent vertical integral
over $[-x^5, x^5]$ plus $48 (\log x)^2 / x^3$. -/
theorem norm_vaughanTypeII_block_le_perron {x : ℝ} (hx : Real.exp 20 ≤ x) {U M M' R_max : ℕ}
    (hU1 : 1 ≤ U) (hUM : U ≤ M) (hM' : M' ≤ 2 * M) (hMR : M * R_max ≤ ⌊x⌋₊)
    {d : ℕ} (χ : DirichletCharacter ℂ d) {y : ℝ} (hy2 : 2 ≤ y) (hyx : y ≤ x) :
    let c : ℝ := 1 / Real.log x
    let T : ℝ := x ^ 5
    let A_blk : ℝ → ℂ := fun t ↦ ∑ m ∈ Ioc M M',
      (vaughanWeightB (U : ℝ) m : ℂ) * χ (m : ZMod d) * (m : ℂ) ^ (-((c : ℂ) + t * Complex.I))
    let B_blk : ℝ → ℂ := fun t ↦ ∑ r ∈ Ioc U R_max,
      (vonMangoldt r : ℂ) * χ (r : ZMod d) * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))
    ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)‖ ≤
      (∫ t in (-T)..T, ‖A_blk t‖ * ‖B_blk t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹) +
        48 * (Real.log x) ^ 2 / x ^ 3 := by
  dsimp only
  let N : ℕ := ⌊y⌋₊
  let y' : ℝ := (N : ℝ) + 1 / 2
  let c : ℝ := 1 / Real.log x
  let T : ℝ := x ^ 5
  let A_blk : ℝ → ℂ := fun t ↦ ∑ m ∈ Ioc M M',
    (vaughanWeightB (U : ℝ) m : ℂ) * χ (m : ZMod d) * (m : ℂ) ^ (-((c : ℂ) + t * Complex.I))
  let B_blk : ℝ → ℂ := fun t ↦ ∑ r ∈ Ioc U R_max,
    (vonMangoldt r : ℂ) * χ (r : ZMod d) * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hx_pos : 0 < x := (Real.exp_pos 20).trans_le hx
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have h_int_nn : 0 ≤ ∫ t in (-T)..T, ‖A_blk t‖ * ‖B_blk t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  rcases Nat.eq_zero_or_pos R_max with rfl | hR1
  · rw [show (∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U 0).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)) = 0 from
      Finset.sum_eq_zero fun m _ ↦ by
        rw [Ioc_eq_empty (Nat.not_lt_zero _), filter_empty, sum_empty], norm_zero]
    exact add_nonneg h_int_nn (by positivity)
  have hM_le_x : (M : ℝ) ≤ x :=
    ((Nat.cast_le.mpr ((Nat.le_mul_of_pos_right M hR1).trans hMR)).trans (Nat.floor_le hx_pos.le))
  have hy'_pos : 0 < y' := by dsimp [y']; positivity
  have hy'_le_2x : y' ≤ 2 * x := by
    have hNx : (N : ℝ) ≤ x := (Nat.floor_le (by linarith)).trans hyx
    dsimp [y']; linarith
  have hy'c_le6 : y' ^ c ≤ 6 := by
    have hc_le1 : c ≤ 1 := by dsimp [c]; rw [div_le_one hlogx_pos]; linarith
    have h2c : (2 : ℝ) ^ c ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hc_le1).trans_eq (Real.rpow_one 2)
    have hxc : x ^ c = Real.exp 1 := by
      dsimp [c]; rw [Real.rpow_def_of_pos hx_pos, mul_one_div_cancel hlogx_pos.ne']
    calc y' ^ c ≤ (2 * x) ^ c := Real.rpow_le_rpow hy'_pos.le hy'_le_2x hc_pos.le
      _ = (2 : ℝ) ^ c * x ^ c := Real.mul_rpow zero_le_two hx_pos.le
      _ ≤ 2 * 3 := mul_le_mul h2c (hxc ▸ Real.exp_one_lt_three.le) (by positivity) (by norm_num)
      _ = 6 := by norm_num
  have hstep_id : ∀ m ∈ Ioc M M', ∀ r ∈ Ioc U R_max,
      (if m * r ≤ N then (1 : ℂ) else 0) = TauCeti.perronStep (y' / ((m * r : ℕ) : ℝ)) := by
    intro m hm r hr
    have hmr_pos : (0 : ℝ) < ((m * r : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by have := (mem_Ioc.mp hm).1; omega)
        (by have := (mem_Ioc.mp hr).1; omega)
    split_ifs with hle
    · rw [TauCeti.perronStep_of_one_lt ((one_lt_div hmr_pos).mpr (by
        have h1 : ((m * r : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hle; dsimp [y']; linarith))]
    · rw [TauCeti.perronStep_of_lt_one ((div_lt_one hmr_pos).mpr (by
        have h1 : (N : ℝ) + 1 ≤ ((m * r : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ m * r)
        dsimp [y']; linarith))]
  have hsum_step :
      (∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ N),
        (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)) =
      ∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
        (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d) *
          TauCeti.perronStep (y' / ((m * r : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [← hstep_id m hm r hr]; split_ifs <;> simp
  have hperron_int :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T, A_blk t * B_blk t * TauCeti.perronIntegrand y' c t =
      ∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
        (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d) *
          TauCeti.truncatedPerronKernel (y' / ((m * r : ℕ) : ℝ)) c T := by
    have hfun : (fun t : ℝ ↦ A_blk t * B_blk t * TauCeti.perronIntegrand y' c t) =
        fun t ↦ ∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
          ((vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)) *
            TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t := by
      ext t; dsimp [A_blk, B_blk]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_def]
      conv_rhs => rw [Complex.ofReal_div]
      rw [Complex.div_cpow_ofReal_nonneg hy'_pos.le (Nat.cast_nonneg (m * r)),
        Complex.ofReal_natCast]
      have hχ_mul : χ ((m * r : ℕ) : ZMod d) = χ (m : ZMod d) * χ (r : ZMod d) := by
        rw [Nat.cast_mul, map_mul]
      have hmr_cpow : (m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
          (r : ℂ) ^ (-((c : ℂ) + t * Complex.I)) =
          (((m * r : ℕ) : ℂ) ^ ((c : ℂ) + t * Complex.I))⁻¹ := by
        rw [← Complex.cpow_neg, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast r,
          ← Complex.ofReal_mul_cpow (Nat.cast_nonneg m),
          ← Complex.ofReal_mul, ← Nat.cast_mul, Complex.ofReal_natCast]
      rw [hχ_mul, div_eq_mul_inv, div_eq_mul_inv]
      calc (vaughanWeightB (U : ℝ) m : ℂ) * χ (m : ZMod d) *
            (m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
            ((vonMangoldt r : ℂ) * χ (r : ZMod d) * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))) *
            ((y' : ℂ) ^ ((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I)⁻¹)
          = (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) *
              (χ (m : ZMod d) * χ (r : ZMod d)) *
              ((y' : ℂ) ^ ((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I)⁻¹ *
                ((m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
                  (r : ℂ) ^ (-((c : ℂ) + t * Complex.I)))) := by ring
        _ = _ := by rw [hmr_cpow]; ring
    have hint_mr : ∀ m ∈ Ioc M M', ∀ r ∈ Ioc U R_max,
        IntervalIntegrable (fun t ↦ ((vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) *
          χ ((m * r : ℕ) : ZMod d)) * TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t)
          MeasureTheory.volume (-T) T := fun m hm r hr ↦ by
      have hmr_ne : y' / ((m * r : ℕ) : ℝ) ≠ 0 := div_ne_zero hy'_pos.ne' (by
        exact_mod_cast (Nat.mul_pos (by have := (mem_Ioc.mp hm).1; omega)
          (by have := (mem_Ioc.mp hr).1; omega)).ne')
      exact (TauCeti.intervalIntegrable_perronIntegrand hmr_ne hc_pos.ne' _ _).const_mul _
    rw [hfun]
    have hsum_m : ∫ t in (-T)..T, ∑ m ∈ Ioc M M', (fun t ↦ ∑ r ∈ Ioc U R_max,
        ((vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)) *
          TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t) t =
        ∑ m ∈ Ioc M M', ∫ t in (-T)..T, ∑ r ∈ Ioc U R_max,
          ((vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)) *
            TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t := by
      refine intervalIntegral.integral_finsetSum fun m hm ↦ ?_
      have hfn : (fun t ↦ ∑ r ∈ Ioc U R_max,
          ((vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)) *
            TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t) =
          ∑ r ∈ Ioc U R_max, fun t ↦
            ((vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)) *
              TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t := by ext t; simp
      rw [hfn]; exact IntervalIntegrable.sum _ (hint_mr m hm)
    rw [hsum_m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsum_r : ∫ t in (-T)..T, ∑ r ∈ Ioc U R_max, (fun t ↦
        ((vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)) *
          TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t) t =
        ∑ r ∈ Ioc U R_max, ∫ t in (-T)..T,
          ((vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)) *
            TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t :=
      intervalIntegral.integral_finsetSum (hint_mr m hm)
    rw [hsum_r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [intervalIntegral.integral_const_mul, TauCeti.truncatedPerronKernel_def]; ring
  have herr_pt : ∀ m ∈ Ioc M M', ∀ r ∈ Ioc U R_max,
      ‖TauCeti.truncatedPerronKernel (y' / ((m * r : ℕ) : ℝ)) c T -
        TauCeti.perronStep (y' / ((m * r : ℕ) : ℝ))‖ ≤ 8 / x ^ 4 := by
    intro m hm r hr
    have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
    have hr1 : 1 ≤ r := by have := (mem_Ioc.mp hr).1; omega
    have hm_le : m ≤ 2 * M := (mem_Ioc.mp hm).2.trans hM'
    have hr_le : r ≤ R_max := (mem_Ioc.mp hr).2
    have hmr_le_2x : ((m * r : ℕ) : ℝ) ≤ 2 * x := by
      have h1 : m * r ≤ 2 * (M * R_max) := by nlinarith
      exact ((Nat.cast_le.mpr (h1.trans (by omega) : m * r ≤ 2 * ⌊x⌋₊)).trans
        (by push_cast; linarith [Nat.floor_le hx_pos.le]))
    have hmr_pos : (0 : ℝ) < ((m * r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm1 hr1
    have hmr_ge1 : (1 : ℝ) ≤ ((m * r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm1 hr1
    have hne1 : y' / ((m * r : ℕ) : ℝ) ≠ 1 := fun heq ↦ by
      have h1 : y' = ((m * r : ℕ) : ℝ) := (div_eq_one_iff_eq hmr_pos.ne').mp heq
      have h2 : (2 * N + 1 : ℕ) = 2 * (m * r) := by
        dsimp [y'] at h1
        exact_mod_cast (by push_cast at h1 ⊢; linarith :
          ((2 * N + 1 : ℕ) : ℝ) = ((2 * (m * r) : ℕ) : ℝ))
      omega
    have hlog_ge : 1 / (4 * x) ≤ |Real.log (y' / ((m * r : ℕ) : ℝ))| := by
      by_cases hkN : m * r ≤ N
      · have hlog1 := Real.one_sub_inv_le_log_of_pos (div_pos hy'_pos hmr_pos)
        rw [inv_div] at hlog1
        have hsub : 1 - ((m * r : ℕ) : ℝ) / y' = (y' - ((m * r : ℕ) : ℝ)) / y' := by field_simp
        have hy'_sub : 1 / 2 ≤ y' - ((m * r : ℕ) : ℝ) := by
          have : ((m * r : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hkN; dsimp [y']; linarith
        exact (((by rw [div_le_div_iff₀ (by positivity) hy'_pos]; nlinarith :
          1 / (4 * x) ≤ (y' - ((m * r : ℕ) : ℝ)) / y')).trans (hsub ▸ hlog1)).trans
          (le_abs_self _)
      · have hgt : N + 1 ≤ m * r := by omega
        have hlog1 := Real.one_sub_inv_le_log_of_pos (div_pos hmr_pos hy'_pos)
        rw [inv_div] at hlog1
        have hsub : 1 - y' / ((m * r : ℕ) : ℝ) = (((m * r : ℕ) : ℝ) - y') / ((m * r : ℕ) : ℝ) := by
          field_simp
        have hk1 : (N : ℝ) + 1 ≤ ((m * r : ℕ) : ℝ) := by exact_mod_cast hgt
        have hk_sub : 1 / 2 ≤ ((m * r : ℕ) : ℝ) - y' := by dsimp [y']; linarith
        have hlog_neg : |Real.log (y' / ((m * r : ℕ) : ℝ))| =
            |Real.log (((m * r : ℕ) : ℝ) / y')| := by
          rw [Real.log_div hy'_pos.ne' hmr_pos.ne', Real.log_div hmr_pos.ne' hy'_pos.ne',
            ← neg_sub (Real.log _), abs_neg]
        rw [hlog_neg]
        exact (((by rw [div_le_div_iff₀ (by positivity) hmr_pos]; nlinarith :
          1 / (4 * x) ≤ (((m * r : ℕ) : ℝ) - y') / ((m * r : ℕ) : ℝ))).trans
          (hsub ▸ hlog1)).trans (le_abs_self _)
    have hratio_c : (y' / ((m * r : ℕ) : ℝ)) ^ c ≤ 6 := by
      rw [Real.div_rpow hy'_pos.le hmr_pos.le]
      exact (div_le_self (by positivity) (Real.one_le_rpow hmr_ge1 hc_pos.le)).trans hy'c_le6
    refine (TauCeti.norm_truncatedPerronKernel_sub_step_le (div_pos hy'_pos hmr_pos) hne1 hc_pos
      hT_pos).trans ?_
    have hpi3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hT_nn : 0 ≤ T := hT_pos.le
    calc (y' / ((m * r : ℕ) : ℝ)) ^ c / (Real.pi * T * |Real.log (y' / ((m * r : ℕ) : ℝ))|)
        ≤ 6 / (3 * x ^ 5 * (1 / (4 * x))) :=
          div_le_div₀ (by positivity) hratio_c (by positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_right hpi3 hT_nn)
              hlog_ge (by positivity) (by positivity))
      _ = 8 / x ^ 4 := by field_simp; ring
  have herr_sum :
      ‖(∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
          (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d) *
            TauCeti.perronStep (y' / ((m * r : ℕ) : ℝ))) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T, A_blk t * B_blk t * TauCeti.perronIntegrand y' c t‖ ≤
      48 * (Real.log x) ^ 2 / x ^ 3 := by
    rw [hperron_int, ← Finset.sum_sub_distrib]
    have hsum_m : (∑ m ∈ Ioc M M', |vaughanWeightB (U : ℝ) m|) ≤ 6 * M * Real.log x := by
      have hlog4 : 1 + Real.log (2 * (2 * M : ℝ)) ≤ 3 * Real.log x := by
        have hlog_le := Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * (2 * M)))
          (by linarith : 2 * (2 * (M : ℝ)) ≤ 4 * x)
        rw [Real.log_mul (by norm_num) hx_pos.ne',
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog_le
        push_cast at hlog_le
        linarith [Real.log_two_lt_d9]
      calc ∑ m ∈ Ioc M M', |vaughanWeightB (U : ℝ) m|
          ≤ ∑ m ∈ Icc 1 (2 * M), (m.divisors.card : ℝ) :=
            (Finset.sum_le_sum fun m _ ↦ abs_vaughanWeightB_le_card_divisors (U : ℝ) m).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ mem_Icc.mpr
                ⟨by have := (mem_Ioc.mp hm).1; omega, (mem_Ioc.mp hm).2.trans hM'⟩)
                fun _ _ _ ↦ Nat.cast_nonneg _)
        _ ≤ (2 * M : ℝ) * (1 + Real.log (2 * (2 * M : ℝ))) := by
            have hdiv := Nat.sum_Icc_card_divisors_le (M := 2 * M) (by omega)
            push_cast at hdiv; exact hdiv
        _ ≤ (2 * M : ℝ) * (3 * Real.log x) := mul_le_mul_of_nonneg_left hlog4 (by positivity)
        _ = 6 * M * Real.log x := by ring
    have hsum_r : (∑ r ∈ Ioc U R_max, vonMangoldt r) ≤ R_max * Real.log x := by
      have hRx : (R_max : ℝ) ≤ x :=
        (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left R_max (by omega : 0 < M)).trans hMR)).trans
          (Nat.floor_le hx_pos.le)
      calc ∑ r ∈ Ioc U R_max, vonMangoldt r
          ≤ ∑ r ∈ Icc 1 R_max, vonMangoldt r := Finset.sum_le_sum_of_subset_of_nonneg
            (fun r hr ↦ mem_Icc.mpr ⟨by have := (mem_Ioc.mp hr).1; omega, (mem_Ioc.mp hr).2⟩)
            fun _ _ _ ↦ vonMangoldt_nonneg
        _ = ∑ r ∈ Icc 1 ⌊(R_max : ℝ)⌋₊, vonMangoldt r := by rw [Nat.floor_natCast]
        _ ≤ (R_max : ℝ) * Real.log (R_max : ℝ) :=
            ArithmeticFunction.sum_Icc_vonMangoldt_le (Nat.one_le_cast.mpr hR1)
        _ ≤ R_max * Real.log x := mul_le_mul_of_nonneg_left
            (Real.log_le_log (Nat.cast_pos.mpr hR1) hRx) (Nat.cast_nonneg _)
    calc ‖_‖ ≤ ∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
            |vaughanWeightB (U : ℝ) m| * vonMangoldt r * (8 / x ^ 4) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
          rw [← mul_sub, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_of_nonneg vonMangoldt_nonneg, norm_sub_rev]
          exact mul_le_mul (mul_le_of_le_one_right (by positivity) (χ.norm_le_one _))
            (herr_pt m hm r hr) (norm_nonneg _) (by positivity)
      _ = (8 / x ^ 4) * ((∑ m ∈ Ioc M M', |vaughanWeightB (U : ℝ) m|) *
            ∑ r ∈ Ioc U R_max, vonMangoldt r) := by
          have hs : ∀ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
              |vaughanWeightB (U : ℝ) m| * vonMangoldt r * (8 / x ^ 4) =
              (|vaughanWeightB (U : ℝ) m| * (8 / x ^ 4)) *
                ∑ r ∈ Ioc U R_max, vonMangoldt r := fun m _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
          rw [Finset.sum_congr rfl hs, ← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ (8 / x ^ 4) * ((6 * M * Real.log x) * (R_max * Real.log x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsum_m hsum_r
            (Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg) (by positivity)) (by positivity)
      _ ≤ 48 * x * (Real.log x) ^ 2 / x ^ 4 := by
          have hMRx : (M : ℝ) * R_max ≤ x := by
            have h1 : ((M * R_max : ℕ) : ℝ) ≤ x :=
              (Nat.cast_le.mpr hMR).trans (Nat.floor_le hx_pos.le)
            simpa only [Nat.cast_mul] using h1
          calc (8 / x ^ 4) * ((6 * M * Real.log x) * (R_max * Real.log x))
              = 48 * ((M : ℝ) * R_max) * (Real.log x) ^ 2 / x ^ 4 := by ring
            _ ≤ 48 * x * (Real.log x) ^ 2 / x ^ 4 := by gcongr
      _ = 48 * (Real.log x) ^ 2 / x ^ 3 := by field_simp
  have hint_bd :
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T, A_blk t * B_blk t * TauCeti.perronIntegrand y' c t‖ ≤
        ∫ t in (-T)..T, ‖A_blk t‖ * ‖B_blk t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹ := by
    have hcontA : Continuous A_blk := continuous_finsetSum _ fun m hm ↦
      continuous_const.mul (continuous_cpow_neg_line (by have := (mem_Ioc.mp hm).1; omega) c)
    have hcontB : Continuous B_blk := continuous_finsetSum _ fun r hr ↦
      continuous_const.mul (continuous_cpow_neg_line (by have := (mem_Ioc.mp hr).1; omega) c)
    have hcontN : Continuous fun t : ℝ ↦ ‖(c : ℂ) + t * Complex.I‖⁻¹ :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.inv₀
        fun t ↦ norm_ne_zero_iff.mpr fun h ↦ hc_pos.ne' (by simpa using congr_arg Complex.re h)
    have hpt_bd : ∀ t : ℝ, ‖A_blk t * B_blk t * TauCeti.perronIntegrand y' c t‖ ≤
        6 * (‖A_blk t‖ * ‖B_blk t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹) := fun t ↦ by
      rw [norm_mul, norm_mul, TauCeti.norm_perronIntegrand hy'_pos c t, ← Complex.norm_add_mul_I]
      have h1 : y' ^ c / ‖(c : ℂ) + t * Complex.I‖ ≤ 6 * ‖(c : ℂ) + t * Complex.I‖⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hy'c_le6 (by positivity)
      calc ‖A_blk t‖ * ‖B_blk t‖ * (y' ^ c / ‖(c : ℂ) + t * Complex.I‖)
          ≤ ‖A_blk t‖ * ‖B_blk t‖ * (6 * ‖(c : ℂ) + t * Complex.I‖⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 6 * (‖A_blk t‖ * ‖B_blk t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹) := by ring
    have hbound : IntervalIntegrable
        (fun t : ℝ ↦ 6 * (‖A_blk t‖ * ‖B_blk t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹))
        MeasureTheory.volume (-T) T :=
      (((hcontA.norm.mul hcontB.norm).mul hcontN).const_mul 6).intervalIntegrable (-T) T
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T)
      (Filter.Eventually.of_forall fun t _ ↦ hpt_bd t) hbound
    rw [intervalIntegral.integral_const_mul] at hnorm_int
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3pi : (2 * Real.pi)⁻¹ * 6 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
    calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ ((2 * Real.pi)⁻¹ * 6) * ∫ t in (-T)..T, _ :=
          (mul_le_mul_of_nonneg_left hnorm_int (by positivity)).trans_eq (by ring)
      _ ≤ 1 * ∫ t in (-T)..T, _ := mul_le_mul_of_nonneg_right h3pi h_int_nn
      _ = _ := one_mul _
  rw [hsum_step]
  have htri := norm_add_le
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, A_blk t * B_blk t * TauCeti.perronIntegrand y' c t)
    ((∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
        (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d) *
          TauCeti.perronStep (y' / ((m * r : ℕ) : ℝ))) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, A_blk t * B_blk t * TauCeti.perronIntegrand y' c t)
  rw [add_sub_cancel] at htri
  exact htri.trans (add_le_add hint_bd herr_sum)

private lemma vaughanTypeII_l2_core_le {x Q P₀_r : ℝ} (hx : 0 ≤ x) (hP₀ : 0 < P₀_r)
    {D₁ D₂ U M R_max : ℕ} (hD₁ : 1 ≤ D₁) (hD_P₀ : P₀_r ≤ D₁) (hD_2 : D₂ ≤ 2 * D₁)
    (hD_Q : (D₂ : ℝ) ≤ Q) (hU1 : 1 ≤ U) (hM_xU : (M : ℝ) ≤ x / U)
    (hMRx : (M : ℝ) * R_max ≤ x) (hR_x : (R_max : ℝ) ≤ x / U) :
    (D₁ : ℝ)⁻¹ * Real.sqrt (((D₂ : ℝ) ^ 2 + M) * M) *
        Real.sqrt (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * R_max) ≤
      4 * Q * Real.sqrt x + 3 * x / Real.sqrt U + x / P₀_r := by
  let E : ℝ := 4 * Q * Real.sqrt x + 3 * x / Real.sqrt U + x / P₀_r
  have hQ_nn : 0 ≤ Q := (Nat.cast_nonneg D₂).trans hD_Q
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have hD₁_pos : (0 : ℝ) < D₁ := by exact_mod_cast hD₁
  have h1 : Real.sqrt (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * R_max) ≤
      Real.sqrt (((D₂ : ℝ) ^ 2 + R_max) * R_max) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (by linarith [show ((R_max - U : ℕ) : ℝ) ≤ R_max from Nat.cast_le.mpr (Nat.sub_le R_max U)])
      (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [mul_assoc, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_sq (inv_nonneg.mpr hD₁_pos.le), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_iff.mpr ⟨hE_nn, ?_⟩
  have hD_rat : (D₂ : ℝ) / D₁ ≤ 2 := (div_le_iff₀ hD₁_pos).mpr (by exact_mod_cast hD_2)
  have hD_rat_sq : ((D₂ : ℝ) / D₁) ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (by positivity) hD_rat 2).trans_eq (by norm_num)
  have h_exp : ((D₁ : ℝ)⁻¹) ^ 2 * (((D₂ : ℝ) ^ 2 + M) * M * (((D₂ : ℝ) ^ 2 + R_max) * R_max)) =
      ((D₂ : ℝ) / D₁) ^ 2 * (D₂ : ℝ) ^ 2 * (M * R_max) +
      ((D₂ : ℝ) / D₁) ^ 2 * (M * R_max) * (M + R_max) +
      (M * R_max) ^ 2 / (D₁ : ℝ) ^ 2 := by field_simp; ring
  rw [h_exp]
  have ht1 : ((D₂ : ℝ) / D₁) ^ 2 * (D₂ : ℝ) ^ 2 * (M * R_max) ≤ 4 * Q ^ 2 * x :=
    (mul_le_mul (mul_le_mul hD_rat_sq (pow_le_pow_left₀ (Nat.cast_nonneg _) hD_Q 2)
      (by positivity) (by positivity)) hMRx (by positivity) (by positivity)).trans_eq (by ring)
  have ht2 : ((D₂ : ℝ) / D₁) ^ 2 * (M * R_max) * (M + R_max) ≤ 8 * x ^ 2 / U := by
    have hsum_mr : (M : ℝ) + R_max ≤ 2 * (x / U) := by linarith
    calc ((D₂ : ℝ) / D₁) ^ 2 * (M * R_max) * (M + R_max)
        ≤ (4 * x) * (2 * (x / U)) :=
          mul_le_mul (mul_le_mul hD_rat_sq hMRx (by positivity) (by positivity))
            hsum_mr (by positivity) (by positivity)
      _ = 8 * x ^ 2 / U := by ring
  have ht3 : (M * R_max) ^ 2 / (D₁ : ℝ) ^ 2 ≤ x ^ 2 / P₀_r ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hMRx 2)
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ hP₀ hD_P₀) 2) (by positivity) (by positivity)
  have hE_sq : E ^ 2 = 16 * Q ^ 2 * x + 9 * x ^ 2 / U + x ^ 2 / P₀_r ^ 2 +
      24 * Q * Real.sqrt x * (x / Real.sqrt U) + 8 * Q * Real.sqrt x * (x / P₀_r) +
      6 * (x / Real.sqrt U) * (x / P₀_r) := by
    dsimp [E]
    calc (4 * Q * Real.sqrt x + 3 * x / Real.sqrt U + x / P₀_r) ^ 2
        = 16 * Q ^ 2 * (Real.sqrt x) ^ 2 + 9 * x ^ 2 / (Real.sqrt U) ^ 2 + x ^ 2 / P₀_r ^ 2 +
            24 * Q * Real.sqrt x * (x / Real.sqrt U) + 8 * Q * Real.sqrt x * (x / P₀_r) +
            6 * (x / Real.sqrt U) * (x / P₀_r) := by ring
      _ = _ := by rw [Real.sq_sqrt hx, Real.sq_sqrt (Nat.cast_nonneg U)]
  calc _ ≤ 4 * Q ^ 2 * x + 8 * x ^ 2 / U + x ^ 2 / P₀_r ^ 2 := add_le_add (add_le_add ht1 ht2) ht3
    _ ≤ E ^ 2 := by
        rw [hE_sq]
        have hu : 8 * x ^ 2 / (U : ℝ) ≤ 9 * x ^ 2 / (U : ℝ) := by
          have : 8 * (x ^ 2 / (U : ℝ)) ≤ 9 * (x ^ 2 / (U : ℝ)) :=
            by linarith [show 0 ≤ x ^ 2 / (U : ℝ) by positivity]
          simpa only [mul_div_assoc'] using this
        linarith [show 0 ≤ 24 * Q * Real.sqrt x * (x / Real.sqrt U) by positivity,
          show 0 ≤ 8 * Q * Real.sqrt x * (x / P₀_r) by positivity,
          show 0 ≤ 6 * (x / Real.sqrt U) * (x / P₀_r) by positivity,
          show 0 ≤ Q ^ 2 * x by positivity]

private lemma sum_Ioc_vaughanWeightB_sq_le {U M M' : ℕ} (hUM : U ≤ M) (hU1 : 1 ≤ U)
    {x : ℝ} (hx : Real.exp 20 ≤ x) (hMx : (M : ℝ) ≤ x) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    (∑ m ∈ Ioc M (M + M), ‖if m ≤ M' then (vaughanWeightB (U : ℝ) m : ℂ) *
        (m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) else 0‖ ^ 2) ≤
      54 * (M : ℝ) * (Real.log x) ^ 3 := by
  have hx_pos : 0 < x := (Real.exp_pos 20).trans_le hx
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx
  have hlog4 : 1 + Real.log (2 * (2 * (M : ℝ))) ≤ 3 * Real.log x := by
    have hlog_le := Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * (2 * M)))
      (by linarith : 2 * (2 * (M : ℝ)) ≤ 4 * x)
    rw [Real.log_mul (by norm_num) hx_pos.ne',
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog_le
    push_cast at hlog_le
    linarith [Real.log_two_lt_d9]
  have h1 : (∑ m ∈ Ioc M (M + M), ‖if m ≤ M' then (vaughanWeightB (U : ℝ) m : ℂ) *
      (m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) else 0‖ ^ 2) ≤
      ∑ m ∈ Icc 1 (2 * M), (m.divisors.card : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun m hm ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm ↦ mem_Icc.mpr ⟨by have := (mem_Ioc.mp hm).1; omega,
        by have := (mem_Ioc.mp hm).2; omega⟩) fun _ _ _ ↦ sq_nonneg _)
    have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_right (abs_nonneg _)
        (norm_natCast_cpow_neg_line_le_one hm1 hc t)).trans
        (abs_vaughanWeightB_le_card_divisors (U : ℝ) m)) 2
    · simp
  have h2 := Nat.sum_Icc_card_divisors_sq_le_two_mul (M := 2 * M) (by omega)
  have h3 : ((2 * M : ℕ) : ℝ) * (1 + Real.log (2 * ((2 * M : ℕ) : ℝ))) ^ 3 ≤
      (2 * (M : ℝ)) * (3 * Real.log x) ^ 3 := by
    have hlog_nn : 0 ≤ Real.log (2 * (2 * (M : ℝ))) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * (2 * M)))
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlog4 3) (by positivity)
  exact (h1.trans h2).trans (h3.trans_eq (by ring))

private lemma sum_Ioc_vonMangoldt_sq_le_mul {U R_max : ℕ} (hR1 : 1 ≤ R_max)
    {x : ℝ} (hRx : (R_max : ℝ) ≤ x) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    (∑ r ∈ Ioc U R_max,
      ‖(vonMangoldt r : ℂ) * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ ^ 2) ≤
      (R_max : ℝ) * (Real.log x) ^ 2 := by
  have h1 : (∑ r ∈ Ioc U R_max,
      ‖(vonMangoldt r : ℂ) * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ ^ 2) ≤
      ∑ r ∈ Icc 1 R_max, (vonMangoldt r) ^ 2 :=
    (Finset.sum_le_sum fun r hr ↦ by
      have hr1 : 1 ≤ r := by have := (mem_Ioc.mp hr).1; omega
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right vonMangoldt_nonneg
        (norm_natCast_cpow_neg_line_le_one hr1 hc t)) 2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr ↦ mem_Icc.mpr ⟨by have := (mem_Ioc.mp hr).1; omega, (mem_Ioc.mp hr).2⟩)
        fun _ _ _ ↦ sq_nonneg _)
  have h2 := ArithmeticFunction.sum_Icc_vonMangoldt_sq_le (Nat.one_le_cast.mpr hR1)
  rw [Nat.floor_natCast] at h2
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.log_natCast_nonneg _) (Real.log_le_log (Nat.cast_pos.mpr hR1) hRx) 2)
    (Nat.cast_nonneg _))

/-- Dyadic modulus-shell Type II large-sieve estimate on $(D_1, D_2] \subseteq [P_0, Q]$
uniformly over $y \in [2, x]$. -/
theorem sum_dyadic_shell_vaughanTypeII_le {x Q P₀_r : ℝ} (hx : Real.exp 20 ≤ x)
    (hP₀_r : 1 ≤ P₀_r) {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD_le : D₁ ≤ D₂)
    (hD_P₀ : P₀_r ≤ D₁) (hD_2 : D₂ ≤ 2 * D₁) (hD_Q : (D₂ : ℝ) ≤ Q)
    {U M M' R_max : ℕ} (hU1 : 1 ≤ U) (hUM : U ≤ M) (hM' : M' ≤ 2 * M)
    (hM'_x : (M' : ℝ) ≤ x / U) (hMR : M * R_max ≤ ⌊x⌋₊) (hR_x : (R_max : ℝ) ≤ x / U) :
    (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          sSup ((fun y ↦
            ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
              (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) *
                χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x)) ≤
      416 * (Real.log x) ^ 4 * (4 * Q * Real.sqrt x + 3 * x / Real.sqrt U + x / P₀_r) +
        ((D₂ - D₁ : ℕ) : ℝ) * (48 * (Real.log x) ^ 2 / x ^ 3) := by
  have hx2 : 2 ≤ x := two_le_exp_twenty.trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  let E : ℝ := 4 * Q * Real.sqrt x + 3 * x / Real.sqrt U + x / P₀_r
  have hQ_pos : 0 < Q := ((by exact_mod_cast hD₁ : (0 : ℝ) < D₁).trans_le
    (Nat.cast_le.mpr hD_le)).trans_le hD_Q
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  by_cases h_empty : R_max = 0 ∨ M' ≤ M
  · have hzero : ∀ d ∈ Finset.Ioc D₁ D₂,
        ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive,
        sSup ((fun y ↦ ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
          (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) *
            χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x) = 0 := fun d _ χ _ ↦ by
      have hconst : (fun y ↦ ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
          (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) *
            χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x = {0} := by
        ext z; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
        rcases h_empty with rfl | hMM'
        · constructor
          · rintro ⟨_, _, rfl⟩; simp
          · rintro rfl; exact ⟨2, ⟨le_rfl, hx2⟩, by simp⟩
        · constructor
          · rintro ⟨_, _, rfl⟩; simp [Ioc_eq_empty (not_lt.mpr hMM')]
          · rintro rfl; exact ⟨2, ⟨le_rfl, hx2⟩, by simp [Ioc_eq_empty (not_lt.mpr hMM')]⟩
      rw [hconst, csSup_singleton]
    rw [Finset.sum_eq_zero fun d hd ↦ by
      rw [Finset.sum_eq_zero fun χ hχ ↦ hzero d hd χ hχ, mul_zero]]
    positivity
  push Not at h_empty
  rcases h_empty with ⟨hR0, hMM'⟩
  have hR1 : 1 ≤ R_max := Nat.pos_of_ne_zero hR0
  have hM_xU : (M : ℝ) ≤ x / U := (Nat.cast_le.mpr hMM'.le).trans hM'_x
  let c : ℝ := 1 / Real.log x
  let T : ℝ := x ^ 5
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le_T : c ≤ T := by
    have hc1 : c ≤ 1 := by dsimp [c]; rw [div_le_one hlogx_pos]; linarith
    exact hc1.trans (one_le_pow₀ (by linarith))
  let A_blk (d : ℕ) (χ : DirichletCharacter ℂ d) (t : ℝ) : ℂ := ∑ m ∈ Ioc M M',
    (vaughanWeightB (U : ℝ) m : ℂ) * χ (m : ZMod d) * (m : ℂ) ^ (-((c : ℂ) + t * Complex.I))
  let B_blk (d : ℕ) (χ : DirichletCharacter ℂ d) (t : ℝ) : ℂ := ∑ r ∈ Ioc U R_max,
    (vonMangoldt r : ℂ) * χ (r : ZMod d) * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))
  let f_int (d : ℕ) (χ : DirichletCharacter ℂ d) (t : ℝ) : ℝ :=
    ‖A_blk d χ t‖ * ‖B_blk d χ t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹
  have hcontN : Continuous fun t : ℝ ↦ ‖(c : ℂ) + t * Complex.I‖⁻¹ :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.inv₀
      fun t ↦ norm_ne_zero_iff.mpr fun h ↦ hc_pos.ne' (by simpa using congr_arg Complex.re h)
  have hf_int_able : ∀ d : ℕ, ∀ χ : DirichletCharacter ℂ d,
      IntervalIntegrable (f_int d χ) MeasureTheory.volume (-T) T := fun d χ ↦ by
    have hcontA : Continuous (A_blk d χ) := continuous_finsetSum _ fun m hm ↦
      continuous_const.mul (continuous_cpow_neg_line (by have := (mem_Ioc.mp hm).1; omega) c)
    have hcontB : Continuous (B_blk d χ) := continuous_finsetSum _ fun r hr ↦
      continuous_const.mul (continuous_cpow_neg_line (by have := (mem_Ioc.mp hr).1; omega) c)
    exact ((hcontA.norm.mul hcontB.norm).mul hcontN).intervalIntegrable (-T) T
  have hsSup_le : ∀ d : ℕ, ∀ χ : DirichletCharacter ℂ d,
      sSup ((fun y ↦
        ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
          (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) *
            χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x) ≤
      (∫ t in (-T)..T, f_int d χ t) + 48 * (Real.log x) ^ 2 / x ^ 3 := fun d χ ↦ by
    refine csSup_le ((Set.nonempty_Icc.mpr hx2).image _) ?_
    rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
    exact norm_vaughanTypeII_block_le_perron hx hU1 hUM hM' hMR χ hy2 hyx
  have hsum_step1 :
      (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            sSup ((fun y ↦
              ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
                (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) *
                  χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x)) ≤
      (∫ t in (-T)..T,
        (∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖) *
          ‖(c : ℂ) + t * Complex.I‖⁻¹) +
        ((D₂ - D₁ : ℕ) : ℝ) * (48 * (Real.log x) ^ 2 / x ^ 3) := by
    have h1 :
        (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, sSup ((fun y ↦
                ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
                  (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) *
                    χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x)) ≤
        (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ∫ t in (-T)..T, f_int d χ t) +
        ∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, (48 * (Real.log x) ^ 2 / x ^ 3) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ ↦ hsSup_le d χ) (by positivity)
    have herr :
        (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, (48 * (Real.log x) ^ 2 / x ^ 3)) ≤
          ((D₂ - D₁ : ℕ) : ℝ) * (48 * (Real.log x) ^ 2 / x ^ 3) := by
      calc ∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
            ∑ _χ ∈ _, (48 * (Real.log x) ^ 2 / x ^ 3)
          ≤ ∑ _d ∈ Finset.Ioc D₁ D₂, (48 * (Real.log x) ^ 2 / x ^ 3) :=
            Finset.sum_le_sum fun d hd ↦ by
            rw [sum_const, nsmul_eq_mul, ← mul_assoc]
            exact (mul_le_mul_of_nonneg_right
              (inv_totient_mul_card_primitive_le_one (by have := (mem_Ioc.mp hd).1; omega))
              (by positivity)).trans_eq (one_mul _)
        _ = ((D₂ - D₁ : ℕ) : ℝ) * (48 * (Real.log x) ^ 2 / x ^ 3) := by simp [Nat.card_Ioc]
    have hsub_sum :
        (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ∫ t in (-T)..T, f_int d χ t) ≤
        ∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ∫ t in (-T)..T, f_int d χ t :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.Ioc_subset_Icc_self fun d _ _ ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun χ _ ↦
          intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by dsimp [f_int]; positivity)
    have hpull : ∀ d ∈ Finset.Icc D₁ D₂,
        (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ∫ t in (-T)..T, f_int d χ t =
        ∫ t in (-T)..T, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, f_int d χ t := fun d _ ↦ by
      rw [← intervalIntegral.integral_finsetSum (fun χ _ ↦ hf_int_able d χ),
        ← intervalIntegral.integral_const_mul]
    have hswap : (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ∫ t in (-T)..T, f_int d χ t) ≤
        ∫ t in (-T)..T, (∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖) *
          ‖(c : ℂ) + t * Complex.I‖⁻¹ := by
      refine hsub_sum.trans_eq ?_
      have hint_d : ∫ t in (-T)..T, ∑ d ∈ Finset.Icc D₁ D₂, (fun t ↦ (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, f_int d χ t) t =
          ∑ d ∈ Finset.Icc D₁ D₂, ∫ t in (-T)..T, (d.totient : ℝ)⁻¹ *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive, f_int d χ t := by
        refine intervalIntegral.integral_finsetSum fun d _ ↦ ?_
        have hfn : (fun t ↦ (d.totient : ℝ)⁻¹ *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, f_int d χ t) = fun t ↦ (d.totient : ℝ)⁻¹ *
              (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive, fun t ↦ f_int d χ t) t := by ext t; simp
        rw [hfn]
        exact (IntervalIntegrable.sum _ fun χ _ ↦ hf_int_able d χ).const_mul _
      rw [Finset.sum_congr rfl hpull, ← hint_d]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp [f_int]; rw [← Finset.sum_mul, mul_assoc]
    exact h1.trans (add_le_add hswap herr)
  have hMRx : (M : ℝ) * R_max ≤ x := by
    have h1 : ((M * R_max : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr hMR).trans (Nat.floor_le hx_pos.le)
    simpa only [Nat.cast_mul] using h1
  have hM_le_x : (M : ℝ) ≤ x :=
    (Nat.cast_le.mpr ((Nat.le_mul_of_pos_right M hR1).trans hMR)).trans (Nat.floor_le hx_pos.le)
  have h_pt_t : ∀ t : ℝ,
      (∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖) ≤
        32 * (Real.log x) ^ 3 * E := fun t ↦ by
    let a_t : ℕ → ℂ := fun m ↦
      if m ≤ M' then (vaughanWeightB (U : ℝ) m : ℂ) * (m : ℂ) ^ (-((c : ℂ) + t * Complex.I))
      else 0
    let b_t : ℕ → ℂ := fun r ↦ (vonMangoldt r : ℂ) * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))
    have h_eq : ∀ d ∈ Finset.Icc D₁ D₂, ∀ χ : DirichletCharacter ℂ d,
        ‖A_blk d χ t‖ * ‖B_blk d χ t‖ =
          ‖∑ m ∈ Ioc M (M + M), ∑ r ∈ Ioc U R_max,
            a_t m * b_t r * χ ((m * r : ℕ) : ZMod d)‖ := fun d _ χ ↦ by
      have hA_eq : A_blk d χ t = ∑ m ∈ Ioc M (M + M), a_t m * χ (m : ZMod d) := by
        have hdom : Ioc M M' = (Ioc M (M + M)).filter (· ≤ M') := by
          ext m; simp only [mem_Ioc, mem_filter]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (by omega)⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
        dsimp [A_blk]
        rw [hdom, Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp [a_t]; split_ifs <;> [ring; simp]
      have hB_eq : B_blk d χ t = ∑ r ∈ Ioc U R_max, b_t r * χ (r : ZMod d) :=
        Finset.sum_congr rfl fun _ _ ↦ by dsimp [b_t]; ring
      rw [hA_eq, hB_eq, ← norm_mul, Finset.sum_mul_sum]
      refine congr_arg norm (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [Nat.cast_mul, map_mul]; ring
    have hlhs_eq :
        (∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖) =
        ∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ‖∑ m ∈ Ioc M (M + M), ∑ r ∈ Ioc U R_max,
              a_t m * b_t r * χ ((m * r : ℕ) : ZMod d)‖ :=
      Finset.sum_congr rfl fun d hd ↦ congr_arg _ (Finset.sum_congr rfl fun χ _ ↦ h_eq d hd χ)
    rw [hlhs_eq]
    have ha_l2 : (∑ m ∈ Ioc M (M + M), ‖a_t m‖ ^ 2) ≤ 54 * (M : ℝ) * (Real.log x) ^ 3 :=
      sum_Ioc_vaughanWeightB_sq_le hUM hU1 hx hM_le_x hc_pos.le t
    have hRx : (R_max : ℝ) ≤ x :=
      (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left R_max (by omega : 0 < M)).trans hMR)).trans
        (Nat.floor_le hx_pos.le)
    have hb_l2 : (∑ r ∈ Ioc U R_max, ‖b_t r‖ ^ 2) ≤ (R_max : ℝ) * (Real.log x) ^ 2 :=
      sum_Ioc_vonMangoldt_sq_le_mul hR1 hRx hc_pos.le t
    have hlog_fac : Real.sqrt (54 * (Real.log x) ^ 3) * Real.sqrt ((Real.log x) ^ 2) ≤
        8 * (Real.log x) ^ 3 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h56 : 54 * (Real.log x) ^ 3 * (Real.log x) ^ 2 ≤ (8 * (Real.log x) ^ 3) ^ 2 := by
        have h1 : (Real.log x) ^ 5 ≤ (Real.log x) ^ 6 :=
          pow_le_pow_right₀ (by linarith) (by decide)
        nlinarith [pow_nonneg hlogx_pos.le 5]
      exact (Real.sqrt_le_sqrt h56).trans_eq (Real.sqrt_sq (by positivity))
    have hE_core := vaughanTypeII_l2_core_le hx_pos.le (by linarith) hD₁ hD_P₀ hD_2 hD_Q hU1 hM_xU
      hMRx hR_x
    have hsqrt_a : Real.sqrt (((D₂ : ℝ) ^ 2 + M) * ∑ m ∈ Ioc M (M + M), ‖a_t m‖ ^ 2) ≤
        Real.sqrt (54 * (Real.log x) ^ 3) * Real.sqrt (((D₂ : ℝ) ^ 2 + M) * M) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha_l2 (by positivity))).trans_eq (by
        rw [show ((D₂ : ℝ) ^ 2 + M) * (54 * M * (Real.log x) ^ 3) =
          (54 * (Real.log x) ^ 3) * (((D₂ : ℝ) ^ 2 + M) * M) by ring,
          Real.sqrt_mul (by positivity)])
    have hsqrt_b : Real.sqrt (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) *
          ∑ r ∈ Ioc U R_max, ‖b_t r‖ ^ 2) ≤
        Real.sqrt ((Real.log x) ^ 2) * Real.sqrt (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * R_max) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb_l2 (by positivity))).trans_eq (by
        rw [show ((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * (R_max * (Real.log x) ^ 2) =
          (Real.log x) ^ 2 * (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * R_max) by ring,
          Real.sqrt_mul (by positivity)])
    refine (LargeSieve.rectBilinear_largeSieve_le hD₁ hD_le M M U R_max a_t b_t).trans ?_
    calc (4 / (D₁ : ℝ)) * Real.sqrt _ * Real.sqrt _
        ≤ (4 / (D₁ : ℝ)) * (Real.sqrt (54 * (Real.log x) ^ 3) *
              Real.sqrt (((D₂ : ℝ) ^ 2 + M) * M)) *
            (Real.sqrt ((Real.log x) ^ 2) *
              Real.sqrt (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * R_max)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_a (by positivity)) hsqrt_b
            (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * (Real.sqrt (54 * (Real.log x) ^ 3) * Real.sqrt ((Real.log x) ^ 2)) *
            ((D₁ : ℝ)⁻¹ * Real.sqrt (((D₂ : ℝ) ^ 2 + M) * M) *
              Real.sqrt (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * R_max)) := by ring
      _ ≤ 4 * (8 * (Real.log x) ^ 3) * E :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_fac (by positivity)) hE_core
            (by positivity) (by positivity)
      _ = 32 * (Real.log x) ^ 3 * E := by ring
  have hint_t : ∫ t in (-T)..T, ‖(c : ℂ) + t * Complex.I‖⁻¹ ≤ 13 * Real.log x := by
    refine (integral_inv_norm_ofReal_add_mul_I_le hc_pos hc_le_T).trans ?_
    have hTc : T / c = x ^ 5 * Real.log x := by dsimp [T, c]; field_simp
    have hlog_log : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
    rw [hTc, Real.log_mul (by positivity) hlogx_pos.ne', Real.log_pow]
    push_cast; linarith
  have hint_able_lhs : IntervalIntegrable
      (fun t : ℝ ↦ (∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖) *
        ‖(c : ℂ) + t * Complex.I‖⁻¹) MeasureTheory.volume (-T) T := by
    have h1 : Continuous fun t : ℝ ↦
        ∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖ :=
      continuous_finsetSum _ fun d _ ↦ continuous_const.mul (continuous_finsetSum _ fun χ _ ↦
        (continuous_finsetSum _ fun m hm ↦ continuous_const.mul
          (continuous_cpow_neg_line (by have := (mem_Ioc.mp hm).1; omega) c)).norm.mul
        (continuous_finsetSum _ fun r hr ↦ continuous_const.mul
          (continuous_cpow_neg_line (by have := (mem_Ioc.mp hr).1; omega) c)).norm)
    exact (h1.mul hcontN).intervalIntegrable (-T) T
  have hint_mono := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hint_able_lhs
    ((hcontN.intervalIntegrable (-T) T).const_mul (32 * (Real.log x) ^ 3 * E)) fun t _ ↦
      mul_le_mul_of_nonneg_right (h_pt_t t) (by positivity)
  rw [intervalIntegral.integral_const_mul] at hint_mono
  have hmain : (∫ t in (-T)..T,
      (∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖) *
        ‖(c : ℂ) + t * Complex.I‖⁻¹) ≤ 416 * (Real.log x) ^ 4 * E :=
    hint_mono.trans ((mul_le_mul_of_nonneg_left hint_t (by positivity)).trans_eq (by ring))
  exact hsum_step1.trans (add_le_add hmain le_rfl)

private noncomputable def vaughanBlkSup (U N₀ d : ℕ) (χ : DirichletCharacter ℂ d)
    (i : ℕ) (x : ℝ) : ℝ :=
  sSup ((fun y ↦
    ‖∑ m ∈ Ioc (2 ^ i * U) (min (2 ^ (i + 1) * U) (N₀ / U)),
      ∑ r ∈ (Ioc U (N₀ / (2 ^ i * U))).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) *
          χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x)

/-- Large-conductor Bombieri–Vinogradov bound for $(\log x)^{2A+20} < d \le Q \le \sqrt{x} /
(\log x)^{A+10}$: for every $A > 0$, there exist $X_3 \ge e^{20}$ and $C_{\mathrm{lg}} > 0$
bounding $\sum_{(\log x)^{2A+20} < d \le Q} \varphi(d)^{-1} \sum_{\chi \bmod d}^*
\sup_{2 \le y \le x} \|\psi(y, \chi)\| \le C_{\mathrm{lg}} x / (\log x)^{A + 2}$. -/
theorem exists_large_conductor_psiTwist_sup_le (A : ℝ) (hA : 0 < A) :
    ∃ X₃ C_lg : ℝ, Real.exp 20 ≤ X₃ ∧ 0 < C_lg ∧ ∀ x Q : ℝ, X₃ ≤ x →
      Q ≤ Real.sqrt x / (Real.log x) ^ (A + 10) →
      (∑ d ∈ (Finset.Icc (2 : ℕ) ⌊Q⌋₊).filter
          (fun d : ℕ ↦ (Real.log x) ^ (2 * A + 20) < (d : ℝ)),
        (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x)) ≤
        C_lg * x / (Real.log x) ^ (A + 2) := by
  obtain ⟨X_ti, hX_ti, hlog_ti⟩ :=
    Real.exists_threshold_rpow_log_le (9 * A + 85) (1 / 4) (by norm_num)
  refine ⟨X_ti, 20000, hX_ti, by norm_num, fun x Q hx hQ ↦ ?_⟩
  have hx20 : Real.exp 20 ≤ x := hX_ti.trans hx
  have hx_pos : 0 < x := (Real.exp_pos 20).trans_le hx20
  have hx2 : 2 ≤ x := two_le_exp_twenty.trans hx20
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx20
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogB_ge1 : 1 ≤ (Real.log x) ^ (A + 10) := Real.one_le_rpow (by linarith) (by positivity)
  have hQ_sqrt : Q ≤ Real.sqrt x := hQ.trans (div_le_self (Real.sqrt_nonneg x) hlogB_ge1)
  let P₀_r : ℝ := (Real.log x) ^ (2 * A + 20)
  let P₀ : ℕ := ⌊P₀_r⌋₊
  let U : ℕ := ⌊(Real.log x) ^ (4 * A + 40)⌋₊
  have hP₀_r_ge2 : 2 ≤ P₀_r := calc (2 : ℝ) ≤ 20 ^ (2 : ℝ) := by norm_num
    _ ≤ (Real.log x) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hlogx_ge20 (by norm_num)
    _ ≤ P₀_r := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hP₀_1 : 1 ≤ P₀ := Nat.le_floor (by norm_num; linarith)
  have hP₀_ge_half : P₀_r / 2 ≤ (P₀ : ℝ) := by
    have hfl : P₀_r < (P₀ : ℝ) + 1 := Nat.lt_floor_add_one P₀_r
    linarith [hP₀_r_ge2]
  have hU_ge2 : 2 ≤ U := Nat.le_floor (calc (2 : ℝ) ≤ 20 ^ (2 : ℝ) := by norm_num
    _ ≤ (Real.log x) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hlogx_ge20 (by norm_num)
    _ ≤ (Real.log x) ^ (4 * A + 40) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hU1 : 1 ≤ U := by omega
  have hU_le_r : (U : ℝ) ≤ (Real.log x) ^ (4 * A + 40) := Nat.floor_le (by positivity)
  let S_big : Finset ℕ := (Finset.Icc (2 : ℕ) ⌊Q⌋₊).filter (fun d : ℕ ↦ P₀_r < (d : ℝ))
  rcases Nat.eq_zero_or_pos ⌊Q⌋₊ with hQ0 | hQ_pos
  · have hemp : S_big = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro d hd
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      omega
    dsimp [S_big] at hemp
    rw [hemp, Finset.sum_empty]; positivity
  have hQ_nn : 0 ≤ Q := by
    by_contra hc; rw [Nat.floor_of_nonpos (not_le.mp hc).le] at hQ_pos; omega
  have hQ_fl_le : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ_nn
  have hQx : (⌊Q⌋₊ : ℝ) ≤ x := hQ_fl_le.trans (hQ_sqrt.trans
    (Real.sqrt_le_iff.mpr ⟨hx_pos.le, by nlinarith⟩))
  let N₀ : ℕ := ⌊x⌋₊
  let L_N : ℕ := Nat.log 2 N₀ + 1
  let L_Q : ℕ := Nat.log 2 ⌊Q⌋₊ + 1
  have hS_sub : S_big ⊆ Finset.Ioc P₀ ⌊Q⌋₊ := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hI, hgt⟩
    refine mem_Ioc.mpr ⟨?_, (Finset.mem_Icc.mp hI).2⟩
    by_contra hle
    exact absurd (hgt.trans_le
      ((Nat.cast_le.mpr (not_lt.mp hle)).trans (Nat.floor_le (by positivity)))) (lt_irrefl _)
  have hTI_pt : ∀ d ∈ S_big, ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
      DirichletCharacter.IsPrimitive,
      sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x) ≤
        10 * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 +
          ∑ i ∈ Finset.range L_N, vaughanBlkSup U N₀ d χ i x := by
    intro d hd χ hχ
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_x : (d : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2).trans hQx
    have hχ_prim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
    refine csSup_le ((Set.nonempty_Icc.mpr hx2).image _) ?_
    rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
    have hyN₀ : ⌊y⌋₊ ≤ N₀ := Nat.floor_mono hyx
    have hsplit_T2 :
        (∑ m ∈ Ioc U ⌊y⌋₊, ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
          (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)) =
        ∑ i ∈ Finset.range L_N,
          ∑ m ∈ Ioc (2 ^ i * U) (min (2 ^ (i + 1) * U) (N₀ / U)),
            ∑ r ∈ (Ioc U (N₀ / (2 ^ i * U))).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
              (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d) := by
      let g (m : ℕ) : ℂ := ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)
      have hg_eq : (∑ m ∈ Ioc U ⌊y⌋₊, g m) = ∑ m ∈ Ioc U (N₀ / U), g m := by
        have h1 : (∑ m ∈ Ioc U ⌊y⌋₊, g m) = ∑ m ∈ Ioc U N₀, g m :=
          Finset.sum_subset (Ioc_subset_Ioc_right hyN₀) fun m hm hnot ↦
            Finset.sum_eq_zero fun r hr ↦ by
              have hr1 : 1 ≤ r := by have := (mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega
              have := (Nat.le_mul_of_pos_right m hr1).trans (Finset.mem_filter.mp hr).2
              rw [mem_Ioc] at hm hnot; omega
        rw [h1]; symm
        exact Finset.sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self N₀ U)) fun m hm hnot ↦
          Finset.sum_eq_zero fun r hr ↦ by
            have hm_gt : N₀ / U < m := by rw [mem_Ioc] at hm hnot; omega
            have hbad : N₀ < m * U := by linarith [(Nat.div_lt_iff_lt_mul hU1).mp hm_gt]
            have hr_ge := (mem_Ioc.mp (Finset.mem_filter.mp hr).1).1.le
            exact absurd (hbad.trans_le (Nat.mul_le_mul_left m hr_ge))
              (not_lt.mpr ((Finset.mem_filter.mp hr).2.trans hyN₀))
      rw [hg_eq]
      have hbi := biUnion_Ioc_pow_two_mul U (Nat.log 2 N₀)
      have hdisj := pairwiseDisjoint_Ioc_pow_two_mul U (Nat.log 2 N₀)
      have hpow_N : N₀ < 2 ^ L_N := Nat.lt_pow_succ_log_self one_lt_two N₀
      have hsub_u : Ioc U (N₀ / U) = (Finset.range L_N).biUnion
          (fun i ↦ Ioc (2 ^ i * U) (min (2 ^ (i + 1) * U) (N₀ / U))) := by
        ext m; simp only [mem_Ioc, mem_biUnion, mem_range]
        constructor
        · rintro ⟨hm1, hm2⟩
          have hm_in : m ∈ Ioc U (2 ^ L_N * U) := mem_Ioc.mpr ⟨hm1, hm2.trans
            ((Nat.div_le_self N₀ U).trans (hpow_N.le.trans (Nat.le_mul_of_pos_right _ hU1)))⟩
          rw [← hbi, mem_biUnion] at hm_in
          rcases hm_in with ⟨i, hi, hmi⟩
          exact ⟨i, by simpa [L_N] using hi, (mem_Ioc.mp hmi).1, le_min (mem_Ioc.mp hmi).2 hm2⟩
        · rintro ⟨i, _, hm1, hm2⟩
          exact ⟨(Nat.le_mul_of_pos_left U (pow_pos Nat.two_pos i)).trans_lt hm1,
            hm2.trans (min_le_right _ _)⟩
      rw [hsub_u, Finset.sum_biUnion fun i₁ hi₁ i₂ hi₂ hne ↦ (hdisj hi₁ hi₂ hne).mono
        (Ioc_subset_Ioc_right (min_le_left _ _)) (Ioc_subset_Ioc_right (min_le_left _ _))]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := by
        have hlt := (mem_Ioc.mp hm).1
        have hpos := Nat.mul_pos (pow_pos Nat.two_pos i) hU1
        omega
      refine Finset.sum_congr (by
        ext r; simp only [mem_filter, mem_Ioc]
        refine ⟨fun ⟨⟨hr1, _⟩, hmr⟩ ↦ ⟨⟨hr1, (Nat.le_div_iff_mul_le (by positivity)).mpr
          ((mul_comm (2 ^ i * U) r ▸ Nat.mul_le_mul_right r (mem_Ioc.mp hm).1.le).trans
            (hmr.trans hyN₀))⟩, hmr⟩,
          fun ⟨⟨hr1, _⟩, hmr⟩ ↦ ⟨⟨hr1, (Nat.le_mul_of_pos_left r hm1).trans hmr⟩, hmr⟩⟩)
        fun _ _ ↦ rfl
    have htri : ‖Chebyshev.psiTwist χ y‖ ≤
        ‖Chebyshev.psiTwist χ y - ∑ m ∈ Ioc U ⌊y⌋₊,
          ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
            (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)‖ +
        ‖∑ i ∈ Finset.range L_N,
          ∑ m ∈ Ioc (2 ^ i * U) (min (2 ^ (i + 1) * U) (N₀ / U)),
            ∑ r ∈ (Ioc U (N₀ / (2 ^ i * U))).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
              (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)‖ := by
      rw [← hsplit_T2]; simpa [sub_add_cancel] using norm_add_le
        (Chebyshev.psiTwist χ y - ∑ m ∈ Ioc U ⌊y⌋₊,
          ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
            (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d))
        (∑ m ∈ Ioc U ⌊y⌋₊,
          ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
            (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d))
    refine htri.trans (add_le_add
      (norm_psiTwist_sub_vaughanTypeII_le hd2 hχ_prim hx20 hy2 hyx hd_x hU1) ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      le_csSup (bddAbove_vaughanTypeII_blk χ U (2 ^ i * U) (min (2 ^ (i + 1) * U) (N₀ / U))
        (N₀ / (2 ^ i * U)) x) ⟨y, ⟨hy2, hyx⟩, rfl⟩)
  have hsum_split :
      (∑ d ∈ S_big, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x)) ≤
      (∑ d ∈ S_big, 10 * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2) +
      ∑ i ∈ Finset.range L_N, ∑ d ∈ Finset.Ioc P₀ ⌊Q⌋₊, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive, vaughanBlkSup U N₀ d χ i x := by
    have hpt1 : ∀ d ∈ S_big, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x) ≤
        10 * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 +
        (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ∑ i ∈ Finset.range L_N, vaughanBlkSup U N₀ d χ i x := fun d hd ↦ by
      have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
      have hs := Finset.sum_le_sum fun χ hχ ↦ hTI_pt d hd χ hχ
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
      have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (d.totient : ℝ)⁻¹)
      rw [mul_add, ← mul_assoc] at hmul
      calc (d.totient : ℝ)⁻¹ * ∑ χ ∈ _, sSup _
          ≤ ((d.totient : ℝ)⁻¹ * (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive).card : ℝ)) *
              (10 * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2) +
            (d.totient : ℝ)⁻¹ * ∑ χ ∈ _, ∑ i ∈ Finset.range L_N,
              vaughanBlkSup U N₀ d χ i x := by simpa only [mul_assoc] using hmul
        _ ≤ 10 * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 +
            (d.totient : ℝ)⁻¹ * ∑ χ ∈ _, ∑ i ∈ Finset.range L_N,
              vaughanBlkSup U N₀ d χ i x :=
            add_le_add ((mul_le_mul_of_nonneg_right
              (inv_totient_mul_card_primitive_le_one hd1) (by positivity)).trans_eq (one_mul _))
              le_rfl
    refine (Finset.sum_le_sum hpt1).trans ?_
    rw [Finset.sum_add_distrib]; refine add_le_add le_rfl ?_
    calc ∑ d ∈ S_big, (d.totient : ℝ)⁻¹ * ∑ χ ∈ _, ∑ i ∈ Finset.range L_N, _
        = ∑ i ∈ Finset.range L_N, ∑ d ∈ S_big, (d.totient : ℝ)⁻¹ * ∑ χ ∈ _, _ := by
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (DirichletCharacter ℂ _)).filter _),
            Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.range L_N, ∑ d ∈ Finset.Ioc P₀ ⌊Q⌋₊, (d.totient : ℝ)⁻¹ * ∑ χ ∈ _, _ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun d _ _ ↦
            mul_nonneg (by positivity) (Finset.sum_nonneg fun χ _ ↦ (norm_nonneg _).trans
              (le_csSup (bddAbove_vaughanTypeII_blk χ U _ _ _ x) ⟨2, ⟨le_rfl, hx2⟩, rfl⟩))
  have hlog2_lb : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL_N_le : (L_N : ℝ) ≤ 2 * Real.log x := by
    have hpow : ((2 ^ Nat.log 2 N₀ : ℕ) : ℝ) ≤ x :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne' :
        ((2 ^ Nat.log 2 N₀ : ℕ) : ℝ) ≤ N₀).trans (Nat.floor_le hx_pos.le)
    push_cast at hpow
    have hlp := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlp; dsimp [L_N]; push_cast; nlinarith
  have hL_Q_le : (L_Q : ℝ) ≤ 2 * Real.log x := by
    have hpow : ((2 ^ Nat.log 2 ⌊Q⌋₊ : ℕ) : ℝ) ≤ x :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hQ_pos.ne' :
        ((2 ^ Nat.log 2 ⌊Q⌋₊ : ℕ) : ℝ) ≤ ⌊Q⌋₊).trans hQx
    push_cast at hpow
    have hlp := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlp; dsimp [L_Q]; push_cast; nlinarith
  have hTI_tot : (∑ d ∈ S_big, 10 * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2) ≤
      10 * x / (Real.log x) ^ (A + 2) := by
    have hcard_S : (S_big.card : ℝ) ≤ Q :=
      (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega))).trans
        hQ_fl_le
    have hpt_d : ∀ d ∈ S_big, 10 * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 ≤
        10 * (Real.log x) ^ (8 * A + 82) * Real.sqrt Q := fun d hd ↦ by
      have hdQ : (d : ℝ) ≤ Q :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2).trans hQ_fl_le
      have hU_sq : (U : ℝ) ^ 2 ≤ (Real.log x) ^ (8 * A + 80) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le_r 2).trans_eq (by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]; congr 1; push_cast; ring)
      calc 10 * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2
          ≤ 10 * (Real.log x) ^ (8 * A + 80) * Real.sqrt Q * (Real.log x) ^ 2 := by gcongr
        _ = 10 * (Real.log x) ^ (8 * A + 82) * Real.sqrt Q := by
            rw [mul_assoc (10 * _), mul_comm (Real.sqrt Q), ← mul_assoc,
              mul_assoc _ _ ((Real.log x) ^ 2), ← Real.rpow_natCast (Real.log x) 2,
              ← Real.rpow_add hlogx_pos, show (8 * A + 80) + (2 : ℕ) = 8 * A + 82 by
                push_cast; ring]
    have hQ34 : Q * Real.sqrt Q ≤ x ^ (3 / 4 : ℝ) := by
      have h1 : Real.sqrt Q ≤ x ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact (Real.rpow_le_rpow hQ_nn hQ_sqrt (by norm_num)).trans
          (by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num)
      calc Q * Real.sqrt Q ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) :=
            mul_le_mul (hQ_sqrt.trans_eq (Real.sqrt_eq_rpow x)) h1
              (Real.sqrt_nonneg Q) (by positivity)
        _ = x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    have hsum_bd : (∑ d ∈ S_big, 10 * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2) ≤
        10 * (Real.log x) ^ (8 * A + 82) * x ^ (3 / 4 : ℝ) :=
      (Finset.sum_le_sum hpt_d).trans (by
        rw [sum_const, nsmul_eq_mul]
        calc (S_big.card : ℝ) * (10 * (Real.log x) ^ (8 * A + 82) * Real.sqrt Q)
            ≤ 10 * (Real.log x) ^ (8 * A + 82) * (Q * Real.sqrt Q) := by
              linarith [mul_le_mul_of_nonneg_right hcard_S
                (by positivity : 0 ≤ 10 * (Real.log x) ^ (8 * A + 82) * Real.sqrt Q)]
          _ ≤ 10 * (Real.log x) ^ (8 * A + 82) * x ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hQ34 (by positivity))
    have hlog_pow : (Real.log x) ^ (8 * A + 82) * (Real.log x) ^ (A + 2) ≤ x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hlogx_pos]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans (hlog_ti x hx)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
    calc _ ≤ (10 * (Real.log x) ^ (8 * A + 82) * x ^ (3 / 4 : ℝ)) * (Real.log x) ^ (A + 2) :=
          mul_le_mul_of_nonneg_right hsum_bd (by positivity)
      _ = 10 * x ^ (3 / 4 : ℝ) * ((Real.log x) ^ (8 * A + 82) * (Real.log x) ^ (A + 2)) := by ring
      _ ≤ 10 * x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      _ = 10 * x := by rw [mul_assoc, ← Real.rpow_add hx_pos]; norm_num
  have hE_tot : 4 * Q * Real.sqrt x + 3 * x / Real.sqrt U + x / (P₀_r / 2) ≤
      9 * x / (Real.log x) ^ (A + 10) := by
    have h1 : 4 * Q * Real.sqrt x ≤ 4 * x / (Real.log x) ^ (A + 10) := by
      calc 4 * Q * Real.sqrt x ≤ 4 * (Real.sqrt x / (Real.log x) ^ (A + 10)) * Real.sqrt x := by
            gcongr
        _ = 4 * (Real.sqrt x * Real.sqrt x) / (Real.log x) ^ (A + 10) := by ring
        _ = 4 * x / (Real.log x) ^ (A + 10) := by rw [Real.mul_self_sqrt hx_pos.le]
    have hU_sqrt : (Real.log x) ^ (A + 10) ≤ Real.sqrt U := by
      have hpow_le : 2 * (Real.log x) ^ (2 * A + 20) ≤ (Real.log x) ^ (4 * A + 40) := by
        calc 2 * (Real.log x) ^ (2 * A + 20)
            ≤ (Real.log x) ^ (2 * A + 20) * (Real.log x) ^ (2 * A + 20) :=
              mul_le_mul_of_nonneg_right hP₀_r_ge2 (by positivity)
          _ = (Real.log x) ^ (4 * A + 40) := by rw [← Real.rpow_add hlogx_pos]; congr 1; ring
      have hU_sq : ((Real.log x) ^ (A + 10)) ^ 2 ≤ U := by
        rw [← Real.rpow_natCast ((Real.log x) ^ (A + 10)) 2, ← Real.rpow_mul hlogx_pos.le,
          show (A + 10) * (2 : ℕ) = 2 * A + 20 by ring]
        have hflU : (Real.log x) ^ (4 * A + 40) < (U : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith [hflU, hpow_le, hP₀_r_ge2]
      exact Real.le_sqrt_of_sq_le hU_sq
    have h2 : 3 * x / Real.sqrt U ≤ 3 * x / (Real.log x) ^ (A + 10) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogx_pos _) hU_sqrt
    have h3 : x / (P₀_r / 2) ≤ 2 * x / (Real.log x) ^ (A + 10) := by
      rw [div_div_eq_mul_div, mul_comm x 2]
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogx_pos _)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hadd : 4 * x / (Real.log x) ^ (A + 10) + 3 * x / (Real.log x) ^ (A + 10) +
        2 * x / (Real.log x) ^ (A + 10) = 9 * x / (Real.log x) ^ (A + 10) := by ring
    linarith
  have hT2_block : ∀ i ∈ Finset.range L_N,
      (∑ d ∈ Finset.Ioc P₀ ⌊Q⌋₊, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive, vaughanBlkSup U N₀ d χ i x) ≤
        (L_Q : ℝ) * (416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10)) +
          Q * (48 * (Real.log x) ^ 2 / x ^ 3)) := fun i _ ↦ by
    let M : ℕ := 2 ^ i * U
    let M' : ℕ := min (2 ^ (i + 1) * U) (N₀ / U)
    let R_max : ℕ := N₀ / M
    have hUM : U ≤ M := Nat.le_mul_of_pos_left U (pow_pos Nat.two_pos i)
    have hM' : M' ≤ 2 * M := (min_le_left _ _).trans_eq (by dsimp [M]; ring)
    have hM'_x : (M' : ℝ) ≤ x / U :=
      ((Nat.cast_le.mpr (min_le_right _ _)).trans Nat.cast_div_le).trans
        (div_le_div_of_nonneg_right (Nat.floor_le hx_pos.le) (Nat.cast_nonneg U))
    have hMR : M * R_max ≤ N₀ := Nat.mul_div_le N₀ M
    have hR_x : (R_max : ℝ) ≤ x / U :=
      ((Nat.cast_le.mpr (Nat.div_le_div_left hUM hU1)).trans Nat.cast_div_le).trans
        (div_le_div_of_nonneg_right (Nat.floor_le hx_pos.le) (Nat.cast_nonneg U))
    have hcov_Q : Finset.Ioc P₀ ⌊Q⌋₊ ⊆ (Finset.range L_Q).biUnion
        (fun r ↦ Finset.Ioc (2 ^ r * P₀) (min (2 ^ (r + 1) * P₀) ⌊Q⌋₊)) := fun d hd ↦ by
      have hpowQ : ⌊Q⌋₊ < 2 ^ L_Q := Nat.lt_pow_succ_log_self one_lt_two ⌊Q⌋₊
      have hd_in : d ∈ Finset.Ioc P₀ (2 ^ L_Q * P₀) := mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,
        (mem_Ioc.mp hd).2.trans (hpowQ.le.trans (Nat.le_mul_of_pos_right _ hP₀_1))⟩
      rw [← biUnion_Ioc_pow_two_mul P₀ (Nat.log 2 ⌊Q⌋₊), mem_biUnion] at hd_in
      rcases hd_in with ⟨r, hr, hdr⟩
      exact mem_biUnion.mpr ⟨r, hr, mem_Ioc.mpr
        ⟨(mem_Ioc.mp hdr).1, le_min (mem_Ioc.mp hdr).2 (mem_Ioc.mp hd).2⟩⟩
    have hdisj_Q : ((Finset.range L_Q : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun r ↦ Finset.Ioc (2 ^ r * P₀) (min (2 ^ (r + 1) * P₀) ⌊Q⌋₊)) :=
      fun r₁ hr₁ r₂ hr₂ hne ↦
        (pairwiseDisjoint_Ioc_pow_two_mul P₀ (Nat.log 2 ⌊Q⌋₊) hr₁ hr₂ hne).mono
          (Ioc_subset_Ioc_right (min_le_left _ _)) (Ioc_subset_Ioc_right (min_le_left _ _))
    have hshell : ∀ r ∈ Finset.range L_Q,
        (∑ d ∈ Finset.Ioc (2 ^ r * P₀) (min (2 ^ (r + 1) * P₀) ⌊Q⌋₊), (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, vaughanBlkSup U N₀ d χ i x) ≤
          416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10)) +
            Q * (48 * (Real.log x) ^ 2 / x ^ 3) := fun r _ ↦ by
      let D₁ : ℕ := 2 ^ r * P₀
      let D₂ : ℕ := min (2 ^ (r + 1) * P₀) ⌊Q⌋₊
      by_cases hD_le : D₁ ≤ D₂
      · have hD₁_1 : 1 ≤ D₁ := Nat.mul_pos (pow_pos Nat.two_pos r) hP₀_1
        have hD_P₀ : P₀_r / 2 ≤ D₁ := hP₀_ge_half.trans
          (by exact_mod_cast Nat.le_mul_of_pos_left P₀ (pow_pos Nat.two_pos r))
        have hD_2 : D₂ ≤ 2 * D₁ := (min_le_left _ _).trans_eq (by dsimp [D₁]; ring)
        have hD_Q : (D₂ : ℝ) ≤ Q := (Nat.cast_le.mpr (min_le_right _ _)).trans hQ_fl_le
        have hshell_raw := sum_dyadic_shell_vaughanTypeII_le hx20 (by linarith) hD₁_1 hD_le
          hD_P₀ hD_2 hD_Q hU1 hUM hM' hM'_x hMR hR_x
        have hD₂_Q : ((D₂ - D₁ : ℕ) : ℝ) ≤ Q :=
          (Nat.cast_le.mpr (Nat.sub_le D₂ D₁)).trans hD_Q
        have hm1 : 416 * (Real.log x) ^ 4 * (4 * Q * Real.sqrt x + 3 * x / Real.sqrt U +
            x / (P₀_r / 2)) ≤ 416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10)) :=
          mul_le_mul_of_nonneg_left hE_tot (by positivity)
        have hm2 : ((D₂ - D₁ : ℕ) : ℝ) * (48 * (Real.log x) ^ 2 / x ^ 3) ≤
            Q * (48 * (Real.log x) ^ 2 / x ^ 3) :=
          mul_le_mul_of_nonneg_right hD₂_Q (by positivity)
        dsimp [vaughanBlkSup, M, M', R_max]
        linarith
      · rw [Ioc_eq_empty (not_lt.mpr (not_le.mp hD_le).le), Finset.sum_empty]; positivity
    have hsum_r_tot := (Finset.sum_le_sum hshell).trans_eq (by
      rw [sum_const, card_range, nsmul_eq_mul])
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov_Q fun d _ _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun χ _ ↦ ?_)).trans
      (by rw [Finset.sum_biUnion hdisj_Q]; exact hsum_r_tot)
    dsimp [vaughanBlkSup, M, M', R_max]
    exact (norm_nonneg _).trans
      (le_csSup (bddAbove_vaughanTypeII_blk χ U M M' R_max x) ⟨2, ⟨le_rfl, hx2⟩, rfl⟩)
  have hT2_tot :
      (∑ i ∈ Finset.range L_N, ∑ d ∈ Finset.Ioc P₀ ⌊Q⌋₊, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive, vaughanBlkSup U N₀ d χ i x) ≤
      (14976 + 192) * x / (Real.log x) ^ (A + 2) := by
    have hsum1 : ∑ i ∈ Finset.range L_N, _ ≤
        (L_N : ℝ) * ((L_Q : ℝ) * (416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10)) +
          Q * (48 * (Real.log x) ^ 2 / x ^ 3))) :=
      (Finset.sum_le_sum hT2_block).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
    have hLQ_LN : (L_N : ℝ) * (L_Q : ℝ) ≤ 4 * (Real.log x) ^ 2 := by
      have h1 : 0 ≤ (L_N : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (L_Q : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hmain_p : 4 * (Real.log x) ^ 2 *
        (416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10))) ≤
        14976 * x / (Real.log x) ^ (A + 2) := by
      have hexp_eq : (Real.log x) ^ 2 * (Real.log x) ^ 4 * (Real.log x) ^ (A + 2) ≤
          (Real.log x) ^ (A + 10) := by
        rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_natCast (Real.log x) 4,
          ← Real.rpow_add hlogx_pos, ← Real.rpow_add hlogx_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc 4 * (Real.log x) ^ 2 * (416 * (Real.log x) ^ 4 * (9 * x)) * (Real.log x) ^ (A + 2)
          = 14976 * x * ((Real.log x) ^ 2 * (Real.log x) ^ 4 * (Real.log x) ^ (A + 2)) := by ring
        _ ≤ 14976 * x * (Real.log x) ^ (A + 10) :=
            mul_le_mul_of_nonneg_left hexp_eq (by positivity)
    have herr_p : 4 * (Real.log x) ^ 2 * (Q * (48 * (Real.log x) ^ 2 / x ^ 3)) ≤
        192 * x / (Real.log x) ^ (A + 2) := by
      have hQ_x : Q ≤ x := hQ_sqrt.trans (Real.sqrt_le_iff.mpr ⟨hx_pos.le, by nlinarith⟩)
      have hlog_bd : (Real.log x) ^ (A + 6) ≤ x ^ 3 := by
        have h1 : (Real.log x) ^ (A + 6) ≤ (Real.log x) ^ (9 * A + 85) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have h2 : x ^ (1 / 4 : ℝ) ≤ x ^ 3 := by
          rw [← Real.rpow_natCast x 3]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact h1.trans ((hlog_ti x hx).trans h2)
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
      calc 4 * (Real.log x) ^ 2 * (Q * (48 * (Real.log x) ^ 2 / x ^ 3)) * (Real.log x) ^ (A + 2)
          = 192 * Q * ((Real.log x) ^ 2 * (Real.log x) ^ 2 * (Real.log x) ^ (A + 2)) / x ^ 3 := by
            ring
        _ ≤ 192 * x * (Real.log x) ^ (A + 6) / x ^ 3 := by
            gcongr; rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add hlogx_pos,
              ← Real.rpow_add hlogx_pos]; exact le_of_eq (by congr 1; push_cast; ring)
        _ ≤ 192 * x * x ^ 3 / x ^ 3 := by gcongr
        _ = 192 * x := by field_simp
    calc ∑ i ∈ Finset.range L_N, _
        ≤ (L_N : ℝ) * (L_Q : ℝ) * (416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10)) +
            Q * (48 * (Real.log x) ^ 2 / x ^ 3)) := hsum1.trans_eq (by ring)
      _ ≤ 4 * (Real.log x) ^ 2 * (416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10)) +
            Q * (48 * (Real.log x) ^ 2 / x ^ 3)) :=
          mul_le_mul_of_nonneg_right hLQ_LN (by positivity)
      _ = 4 * (Real.log x) ^ 2 * (416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10))) +
            4 * (Real.log x) ^ 2 * (Q * (48 * (Real.log x) ^ 2 / x ^ 3)) := by ring
      _ ≤ 14976 * x / (Real.log x) ^ (A + 2) + 192 * x / (Real.log x) ^ (A + 2) :=
          add_le_add hmain_p herr_p
      _ = (14976 + 192) * x / (Real.log x) ^ (A + 2) := by ring
  refine hsum_split.trans ((add_le_add hTI_tot hT2_tot).trans ?_)
  have h_num : (10 : ℝ) + (14976 + 192) ≤ 20000 := by norm_num
  rw [← add_div, ← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_num hx_pos.le) (by positivity)

end Chebyshev
