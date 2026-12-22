module

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LFunctions.DirichletExplicitFormula
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Granville–Soundararajan Distribution of Legendre Symbols under GRH

This module proves under standard Lean axioms the conditional Granville–Soundararajan theorem
(Proposition 9.1) on the logarithmic distribution of primes with prescribed Legendre symbols
modulo all primes `r ≤ d` under `GeneralizedRiemannHypothesis`:
for all integers `x, d ≥ 1` with `d ≤ x ^ (1 / 2)` and any sign assignment
`ω : ℕ → ℤ` taking values in `{1, -1}` on primes `r ≤ d`,
$$\left|\sum_{\substack{p \le x \text{ prime} \\ (r/p) = \omega(r)\ \forall r \le d}} \log p
  - \frac{x}{2^{\pi(d)}}\right| \le C\,x^{1/2}\,(d + \log x)^2.$$

## Main declarations

* `Chebyshev.exists_abs_theta_sub_self_le_of_riemannHypothesis`: conditional bound
  `|Chebyshev.theta x - x| ≤ C * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2` for `x ≥ 2` under
  `RiemannHypothesis`.
* `DirichletCharacter.exists_norm_sum_log_prime_mul_le_of_riemannHypothesis`: conditional bound
  `‖∑_{p ≤ x} χ(p) log p‖ ≤ C * x ^ (1 / 2) * (Real.log q + Real.log x) ^ 2` for every
  nonprincipal character `χ : DirichletCharacter ℂ q` satisfying `χ.RiemannHypothesis`.
* `DirichletCharacter.legendreProdMod`, `DirichletCharacter.legendreProdChar`: the Dirichlet
  character modulo `8 * ∏ r ∈ S.erase 2, r` realizing `p ↦ ∏ r ∈ S, jacobiSym r p` on odd
  primes not dividing the modulus, together with `legendreProdChar_ne_one` for `S.Nonempty`.
* `DirichletCharacter.exists_sum_log_prime_legendreSym_eq_le`: the Granville–Soundararajan
  prime-counting estimate under `GeneralizedRiemannHypothesis`.
* `DirichletCharacter.filter_legendreSym_one_eq_primes` and
  `DirichletCharacter.filter_legendreSym_ten_two_eq`: proved under standard Lean axioms, `d = 1`
  reduction and concrete
  `x = 10, d = 2` evaluation witnesses.

## References

* Péter P. Varjú, Max Wenqiang Xu, *A random polynomial with multiplicative coefficients is
  almost surely irreducible*, arXiv:2511.04240 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Finset
open scoped Topology ArithmeticFunction

/-! ### Section 1: Elementary harmonic-sum and zeta zero-sum bounds under RH -/

private lemma sum_Icc_inv_le_one_add_log (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (max 1 N : ℕ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      rw [Nat.max_eq_right hk] at ih; rw [Nat.max_eq_right (by omega : 1 ≤ k + 1)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      rw [inv_div, Real.log_div hk1_pos.ne' hk_pos.ne'] at h1
      have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ (∑ a ∈ s, f a) + ∑ a ∈ t, f a := by
  linarith [Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f),
    Finset.sum_nonneg fun a (_ : a ∈ s ∩ t) ↦ hf a]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {g : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion g, f b ≤ ∑ a ∈ s, ∑ b ∈ g a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

private lemma mulChar_prod_apply {ι R R' : Type*} [CommMonoid R] [CommMonoidWithZero R']
    (s : Finset ι) (g : ι → MulChar R R') (a : R) (ha : IsUnit a) :
    (∏ i ∈ s, g i) a = ∏ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, MulChar.one_apply ha]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, MulChar.mul_apply, ih]

private lemma log_two_le_one : Real.log 2 ≤ 1 :=
  (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
    (Real.log_exp 1)

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_le_one]

private lemma two_le_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x := by
  have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  exact (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) (by nlinarith))

namespace Chebyshev

private lemma theta_floor_add_half_eq (u : ℝ) :
    Chebyshev.theta ((Nat.floor u : ℝ) + 1 / 2) = Chebyshev.theta u := by
  have hfl : Nat.floor ((Nat.floor u : ℝ) + 1 / 2) = Nat.floor u :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  simp only [Chebyshev.theta, hfl]

private lemma sum_zetaZerosInBox_one_le {C_ball x : ℝ} (hC_ball : 0 < C_ball)
    (hball : ∀ t : ℝ, ((∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + t * I) 4,
      RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤ C_ball * Real.log (|t| + 2))
    (hx_pos : 0 < x) (hlog1_sq : (1 : ℝ) ≤ (Real.log x) ^ 2)
    (hstrip_re : ∀ {S : ℝ} {ρ : ℂ},
      ρ ∈ RiemannZeta.zetaZerosInBox 0 S → ρ.re = 1 / 2) :
    ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 1,
        ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
      (2 * C_ball) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
  have hbox1_sub : RiemannZeta.zetaZerosInBox 0 1 ⊆
      RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (0 : ℝ) * I) 4 := fun ρ hρ ↦ by
    obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    have hρ1 : ρ ≠ 1 := fun h ↦ by
      have hre := hstrip_re hρ; rw [h, one_re] at hre; norm_num at hre
    refine RiemannZeta.mem_zetaZerosInClosedBall.mpr
      ⟨Metric.mem_closedBall.mpr ?_, (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζ⟩
    rw [dist_eq_norm]
    have hre : |(ρ - ((2 : ℂ) + (0 : ℝ) * I)).re| ≤ 2 := by
      have hre' := hstrip_re hρ
      simp only [ofReal_zero, zero_mul, add_zero, sub_re, re_ofNat]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have him' : |(ρ - ((2 : ℂ) + (0 : ℝ) * I)).im| ≤ 1 := by simpa using him
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hcnt1 : ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 1,
      (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ C_ball := by
    have hnat := Finset.sum_le_sum_of_subset (f := RiemannZeta.zetaZeroOrder) hbox1_sub
    have hb := hball 0; rw [abs_zero, zero_add] at hb
    have h1 : ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 1, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
        C_ball * Real.log 2 := by
      simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ).mpr hnat).trans hb
    linarith [mul_le_of_le_one_right hC_ball.le log_two_le_one]
  have hsum_le : ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 1,
        ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
      (2 * x ^ (1 / 2 : ℝ)) *
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 1, (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    have hhalf : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
      have := Complex.abs_re_le_norm ρ; rwa [hstrip_re hρ, abs_of_pos (by norm_num)] at this
    rw [norm_div, norm_mul, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hstrip_re hρ]
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hhalf).trans_eq (by ring)
  exact (hsum_le.trans (mul_le_mul_of_nonneg_left hcnt1 (by positivity))).trans
    ((by ring_nf; rfl : _ ≤ (2 * C_ball) * x ^ (1 / 2 : ℝ) * 1).trans
      (mul_le_mul_of_nonneg_left hlog1_sq (by positivity)))

private lemma exists_norm_zetaZeroSum_le_of_riemannHypothesis :
    ∃ C : ℝ, 0 < C ∧ ∀ (_ : _root_.RiemannHypothesis) (x T' : ℝ),
      16 ≤ x → 2 ≤ T' → T' + 3 ≤ x →
        ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
          C * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
  obtain ⟨C_strip, hC_strip, hstrip⟩ := RiemannZeta.exists_zetaZeroCount_unit_strip_le
  obtain ⟨C_ball, hC_ball, hball⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  refine ⟨2 * C_ball + 2 * C_strip, by positivity, fun hRH x T' hx16 hT' hT'x ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_ge2 : 2 ≤ Real.log x := two_le_log_of_sixteen_le hx16
  have hstrip_re : ∀ {S : ℝ} {ρ : ℂ},
      ρ ∈ RiemannZeta.zetaZerosInBox 0 S → ρ.re = 1 / 2 := fun {_ ρ} hρ ↦ by
    obtain ⟨hζ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
    exact (riemannHypothesis_iff_strip.mp hRH) ρ hgt0 hlt1 hζ
  set f : ℂ → ℝ := fun ρ ↦ ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
  have hf_nn : ∀ ρ, 0 ≤ f ρ := fun _ ↦ norm_nonneg _
  have hlow_f := sum_zetaZerosInBox_one_le hC_ball hball hx_pos (by nlinarith) hstrip_re
  set N : ℕ := ⌈T'⌉₊
  have hN_pos : 1 ≤ N := Nat.one_le_ceil_iff.mpr (by linarith)
  have hN2_le : (N : ℝ) + 2 ≤ x := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ T'); linarith
  have hcov : RiemannZeta.zetaZerosInBox 0 T' ⊆
      RiemannZeta.zetaZerosInBox 0 1 ∪ (Finset.Icc 1 N).biUnion fun k ↦
        RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) \ RiemannZeta.zetaZerosInBox 0 (k : ℝ) := by
    intro ρ hρ
    obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    rw [Finset.mem_union]
    by_cases him1 : |ρ.im| ≤ 1
    · exact Or.inl (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him1⟩)
    · right; push Not at him1; rw [Finset.mem_biUnion]
      set m : ℕ := ⌈|ρ.im|⌉₊
      have hm2 : 2 ≤ m := by
        by_contra hlt; push Not at hlt
        have : (m : ℝ) ≤ 1 := by exact_mod_cast (by omega : m ≤ 1)
        linarith [Nat.le_ceil |ρ.im|]
      refine ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by have := Nat.ceil_mono him; omega⟩,
        Finset.mem_sdiff.mpr ⟨RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi,
          (Nat.le_ceil |ρ.im|).trans_eq (by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring)⟩,
          fun hmem ↦ ?_⟩⟩
      have := Nat.ceil_le.mpr (RiemannZeta.mem_zetaZerosInBox.mp hmem).2.2.2; omega
  have hband_le : ∀ k ∈ Finset.Icc 1 N,
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) \
          RiemannZeta.zetaZerosInBox 0 (k : ℝ), f ρ ≤
        C_strip * x ^ (1 / 2 : ℝ) * Real.log x * (1 / (k : ℝ)) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    have hlogk : Real.log ((k : ℝ) + 2) ≤ Real.log x := by
      have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      exact Real.log_le_log (by positivity) (by linarith)
    set Bk := RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) \ RiemannZeta.zetaZerosInBox 0 (k : ℝ)
    have hsub_box : RiemannZeta.zetaZerosInBox 0 (k : ℝ) ⊆
        RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) := fun ρ hρ ↦ by
      obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
    have hcnt_k : ∑ ρ ∈ Bk, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
        C_strip * Real.log ((k : ℝ) + 2) := by
      have hadd : ∑ ρ ∈ Bk, RiemannZeta.zetaZeroOrder ρ +
            RiemannZeta.zetaZeroCount 0 (k : ℝ) =
          RiemannZeta.zetaZeroCount 0 ((k : ℝ) + 1) :=
        Finset.sum_sdiff (f := RiemannZeta.zetaZeroOrder) hsub_box
      have hdiff : ∑ ρ ∈ Bk, RiemannZeta.zetaZeroOrder ρ =
          RiemannZeta.zetaZeroCount 0 ((k : ℝ) + 1) - RiemannZeta.zetaZeroCount 0 (k : ℝ) := by
        omega
      have hcast : ∑ ρ ∈ Bk, (RiemannZeta.zetaZeroOrder ρ : ℝ) =
          ((RiemannZeta.zetaZeroCount 0 ((k : ℝ) + 1) -
            RiemannZeta.zetaZeroCount 0 (k : ℝ) : ℕ) : ℝ) := by rw [← hdiff]; push_cast; rfl
      rw [hcast]; exact hstrip (k : ℝ) hk_pos.le
    have hterm : ∑ ρ ∈ Bk, f ρ ≤
        (x ^ (1 / 2 : ℝ) / (k : ℝ)) * ∑ ρ ∈ Bk, (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      obtain ⟨h1, hnot⟩ := Finset.mem_sdiff.mp hρ
      obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp h1
      have hgt : (k : ℝ) < |ρ.im| := by
        by_contra hle; push Not at hle
        exact hnot (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
      dsimp only [f]
      rw [norm_div, norm_mul, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hstrip_re h1]
      exact (div_le_div_of_nonneg_left (by positivity) hk_pos
        (hgt.le.trans (Complex.abs_im_le_norm ρ))).trans_eq (by ring)
    exact (hterm.trans (mul_le_mul_of_nonneg_left hcnt_k (by positivity))).trans
      ((by gcongr : _ ≤ (x ^ (1 / 2 : ℝ) / (k : ℝ)) * (C_strip * Real.log x)).trans_eq
        (by ring))
  have hharm : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 2 * Real.log x := by
    have h1 := sum_Icc_inv_le_one_add_log N; rw [Nat.max_eq_right hN_pos] at h1
    have hlogN : Real.log (N : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast hN_pos) (by linarith)
    linarith
  have hhigh_f : ∑ k ∈ Finset.Icc 1 N, ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) \
        RiemannZeta.zetaZerosInBox 0 (k : ℝ), f ρ ≤
      (2 * C_strip) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 :=
    calc _ ≤ ∑ k ∈ Finset.Icc 1 N,
            C_strip * x ^ (1 / 2 : ℝ) * Real.log x * (1 / (k : ℝ)) := Finset.sum_le_sum hband_le
      _ = C_strip * x ^ (1 / 2 : ℝ) * Real.log x *
            ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_strip * x ^ (1 / 2 : ℝ) * Real.log x * (2 * Real.log x) := by gcongr
      _ = (2 * C_strip) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by ring
  have hsplit := (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ hf_nn _).trans <|
    (sum_union_le_of_nonneg hf_nn).trans <|
      add_le_add hlow_f ((sum_biUnion_le_of_nonneg hf_nn).trans hhigh_f)
  exact (norm_sum_le _ _).trans (hsplit.trans (by ring_nf; rfl))

/-- Under `RiemannHypothesis`, Chebyshev's first function satisfies
`|Chebyshev.theta x - x| ≤ C * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2` for all `x ≥ 2`. -/
theorem exists_abs_theta_sub_self_le_of_riemannHypothesis :
    ∃ C : ℝ, 0 < C ∧ ∀ (_ : _root_.RiemannHypothesis) (x : ℝ), 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
  obtain ⟨C_exp, hC_exp, hexp⟩ := RiemannZeta.exists_psi_truncated_explicit_formula
  obtain ⟨C_z, hC_z, hzsum⟩ := exists_norm_zetaZeroSum_le_of_riemannHypothesis
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_large : ℝ := 8 * (C_exp * 2 + C_z + 1 + 2)
  set C_small : ℝ := (Real.log 4 * 16 + 16) / (Real.log 2) ^ 2
  refine ⟨max C_large C_small, by positivity, fun hRH x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  rcases le_or_gt (16 : ℝ) x with hx16 | hx16
  · set m : ℕ := Nat.floor x
    set x₁ : ℝ := (m : ℝ) + 1 / 2
    have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hm_gt : x - 1 < (m : ℝ) := Nat.sub_one_lt_floor x
    have hm16 : 16 ≤ m := Nat.le_floor hx16
    have hx₁_ge16 : 16 ≤ x₁ := by
      have : (16 : ℝ) ≤ m := by exact_mod_cast hm16
      dsimp only [x₁]; linarith
    have hx₁_le : x₁ ≤ 2 * x := by dsimp only [x₁]; linarith
    have hx₁_pos : 0 < x₁ := by linarith
    have hlogx₁_ge2 : 2 ≤ Real.log x₁ := two_le_log_of_sixteen_le hx₁_ge16
    set T : ℝ := Real.sqrt x₁
    have hT_ge4 : 4 ≤ T := by
      rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num; exact hx₁_ge16)
    have hT1_le_m : T + 1 ≤ (m : ℝ) := by
      have hm_r : (16 : ℝ) ≤ m := by exact_mod_cast hm16
      have : x₁ < (m : ℝ) + 1 := by dsimp only [x₁]; linarith
      nlinarith [Real.sq_sqrt hx₁_pos.le]
    obtain ⟨T', hT'_lo, hT'_hi, hform⟩ := hexp T (by linarith)
    have hform_m := hform m (by omega) hT1_le_m; dsimp only at hform_m
    have hZ := hzsum hRH x₁ T' hx₁_ge16 (by linarith) (by nlinarith [Real.sq_sqrt hx₁_pos.le])
    have hx₁_half : (1 : ℝ) ≤ x₁ ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hper : x₁ * (Real.log x₁) ^ 2 / T + Real.log x₁ ≤
        2 * x₁ ^ (1 / 2 : ℝ) * (Real.log x₁) ^ 2 := by
      have hdiv : x₁ / T = x₁ ^ (1 / 2 : ℝ) := by
        dsimp only [T]
        rw [← Real.sqrt_eq_rpow, div_eq_iff (Real.sqrt_pos.mpr hx₁_pos).ne']
        exact (Real.mul_self_sqrt hx₁_pos.le).symm
      have h1 : x₁ * (Real.log x₁) ^ 2 / T = x₁ ^ (1 / 2 : ℝ) * (Real.log x₁) ^ 2 := by
        rw [mul_div_right_comm, hdiv]
      nlinarith
    have hpsi_x₁ : |Chebyshev.psi x₁ - x₁| ≤
        (C_exp * 2 + C_z) * x₁ ^ (1 / 2 : ℝ) * (Real.log x₁) ^ 2 := by
      have htri := norm_sub_le ((Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) +
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ)
        (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ)
      rw [add_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri
      change ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) +
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ ≤
        C_exp * (x₁ * (Real.log x₁) ^ 2 / T + Real.log x₁) at hform_m
      rw [Complex.ofReal_sub] at htri
      linarith [hform_m.trans (mul_le_mul_of_nonneg_left hper hC_exp.le)]
    have hdiff_x₁ : |Chebyshev.psi x₁ - Chebyshev.theta x₁| ≤
        2 * x₁ ^ (1 / 2 : ℝ) * (Real.log x₁) ^ 2 := by
      have : Real.log x₁ ≤ (Real.log x₁) ^ 2 := by nlinarith
      refine (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)).trans ?_
      rw [Real.sqrt_eq_rpow]; gcongr
    have hround : |x₁ - x| ≤ 1 * x₁ ^ (1 / 2 : ℝ) * (Real.log x₁) ^ 2 := by
      have : |x₁ - x| ≤ 1 := abs_le.mpr ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
      nlinarith
    have htheta_x₁ : |Chebyshev.theta x - x| ≤
        (C_exp * 2 + C_z + 1 + 2) * x₁ ^ (1 / 2 : ℝ) * (Real.log x₁) ^ 2 := by
      rw [show Chebyshev.theta x - x =
          (Chebyshev.psi x₁ - x₁) - (Chebyshev.psi x₁ - Chebyshev.theta x₁) + (x₁ - x) by
        rw [← theta_floor_add_half_eq x]; ring]
      linarith [abs_add_le
          ((Chebyshev.psi x₁ - x₁) - (Chebyshev.psi x₁ - Chebyshev.theta x₁)) (x₁ - x),
        abs_sub (Chebyshev.psi x₁ - x₁) (Chebyshev.psi x₁ - Chebyshev.theta x₁)]
    have hconv : x₁ ^ (1 / 2 : ℝ) * (Real.log x₁) ^ 2 ≤
        8 * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
      have hpow : x₁ ^ (1 / 2 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) :=
        (Real.rpow_le_rpow hx₁_pos.le hx₁_le (by norm_num)).trans <|
          (Real.mul_rpow (by norm_num) hx_pos.le).trans_le <| mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)) (by positivity)
      have hlog : Real.log x₁ ≤ 2 * Real.log x :=
        ((Real.log_le_log hx₁_pos hx₁_le).trans_eq (Real.log_mul (by norm_num) hx_pos.ne')).trans
          (by linarith)
      exact (mul_le_mul hpow (by nlinarith : (Real.log x₁) ^ 2 ≤ 4 * (Real.log x) ^ 2)
        (sq_nonneg _) (by positivity)).trans_eq (by ring)
    calc |Chebyshev.theta x - x|
        ≤ (C_exp * 2 + C_z + 1 + 2) * (x₁ ^ (1 / 2 : ℝ) * (Real.log x₁) ^ 2) := by linarith
      _ ≤ (C_exp * 2 + C_z + 1 + 2) * (8 * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2) := by gcongr
      _ = C_large * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by dsimp only [C_large]; ring
      _ ≤ max C_large C_small * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
        gcongr; exact le_max_left _ _
  · have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hth_ub : Chebyshev.theta x ≤ Real.log 4 * 16 :=
      (Chebyshev.theta_le_log4_mul_x hx_pos.le).trans (by nlinarith)
    have hC_sm_eq : Real.log 4 * 16 + 16 = C_small * 1 * (Real.log 2) ^ 2 := by
      dsimp only [C_small]; field_simp [hlog2.ne']
    have habs : |Chebyshev.theta x - x| ≤ C_small * 1 * (Real.log 2) ^ 2 :=
      (abs_le.mpr ⟨by linarith [Chebyshev.theta_nonneg x], by linarith⟩).trans_eq hC_sm_eq
    have hx_half : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlogsq : (Real.log 2) ^ 2 ≤ (Real.log x) ^ 2 := by gcongr
    have hC_sm_nn : 0 ≤ C_small := by positivity
    exact (habs.trans (by gcongr)).trans (by gcongr; exact le_max_right _ _)

end Chebyshev

/-! ### Section 2: Conditional character-weighted prime sum bound under RH -/

namespace DirichletCharacter

private lemma dirichletZeroFinset_subset_biUnion {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {x : ℝ} :
    dirichletZeroFinset χ (-x) x ⊆
      dirichletZeroFinset χ (-1) 1 ∪
      (Finset.Icc 1 ⌈x⌉₊).biUnion fun k ↦
        dirichletZeroFinset χ (k : ℝ) ((k : ℝ) + 1) ∪
        dirichletZeroFinset χ (-((k : ℝ) + 1)) (-(k : ℝ)) := by
  intro ρ hρ
  obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
  rw [Finset.mem_union]
  by_cases habs : |ρ.im| ≤ 1
  · exact Or.inl <| (mem_dirichletZeroFinset hne).mpr
      ⟨hL, h0, h1, (abs_le.mp habs).1, (abs_le.mp habs).2⟩
  · right; push Not at habs; rw [Finset.mem_biUnion]
    rcases lt_or_ge 0 ρ.im with hpos | hnonpos
    · have hgt1 : 1 < ρ.im := by rwa [abs_of_pos hpos] at habs
      exact ⟨⌊ρ.im⌋₊, Finset.mem_Icc.mpr
        ⟨(Nat.le_floor_iff hpos.le).mpr (by exact_mod_cast hgt1.le),
          (Nat.floor_le_ceil _).trans (Nat.ceil_mono hhi)⟩,
        Finset.mem_union.mpr (Or.inl ((mem_dirichletZeroFinset hne).mpr
          ⟨hL, h0, h1, Nat.floor_le hpos.le, (Nat.lt_floor_add_one _).le⟩))⟩
    · have h1im : (1 : ℝ) ≤ -ρ.im := by have := abs_of_nonpos hnonpos; linarith
      exact ⟨⌊-ρ.im⌋₊, Finset.mem_Icc.mpr
        ⟨(Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast h1im),
          (Nat.floor_le_ceil _).trans (Nat.ceil_mono (by linarith))⟩,
        Finset.mem_union.mpr (Or.inr ((mem_dirichletZeroFinset hne).mpr
          ⟨hL, h0, h1, by linarith [(Nat.lt_floor_add_one (-ρ.im)).le],
            by linarith [Nat.floor_le (by linarith : 0 ≤ -ρ.im)]⟩))⟩

private lemma one_le_log_of_three_le {q : ℕ} (hq3 : 3 ≤ q) : (1 : ℝ) ≤ Real.log (q : ℝ) := by
  have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  exact (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma sum_dirichletZeroFinset_low_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {C_cnt x : ℝ} (hC_cnt : 0 < C_cnt) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (hcnt : ∀ {q' : ℕ} [NeZero q'] (ψ : DirichletCharacter ℂ q'),
      ψ.IsPrimitive → ψ ≠ 1 → ∀ t : ℝ,
        (dirichletZeroCount ψ (t - 1) (t + 1) : ℝ) ≤ C_cnt * Real.log ((q' : ℝ) * (|t| + 4)))
    (hx2 : 2 ≤ x) (hZ_re : ∀ {T₁ T₂ : ℝ} {ρ : ℂ},
      ρ ∈ dirichletZeroFinset χ T₁ T₂ → ρ.re = 1 / 2) :
    (∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
        (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤ 6 * C_cnt * Real.log (q : ℝ)) ∧
    (∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
        ‖(dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      6 * C_cnt * x ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + Real.log x) ^ 2) := by
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have hlogq_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) := one_le_log_of_three_le hq3
  have hlow_inv : ∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
      (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤ 6 * C_cnt * Real.log (q : ℝ) := by
    have hlog4q : Real.log ((q : ℝ) * 4) ≤ 3 * Real.log (q : ℝ) := by
      have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have h4 : (q : ℝ) * 4 ≤ (q : ℝ) ^ (3 : ℕ) := by
        rw [show (q : ℝ) ^ (3 : ℕ) = (q : ℝ) * (q : ℝ) * (q : ℝ) by ring]; nlinarith
      exact (Real.log_le_log (by positivity) h4).trans_eq (by rw [Real.log_pow]; ring)
    calc ∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℝ) / (1 / 2) :=
          Finset.sum_le_sum fun ρ hρ ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
            (by have := Complex.abs_re_le_norm ρ; rwa [hZ_re hρ, abs_of_pos (by norm_num)] at this)
      _ = 2 * (dirichletZeroCount χ (-1) 1 : ℝ) := by
          rw [← Finset.sum_div, dirichletZeroCount_def]; push_cast; ring
      _ ≤ 2 * (C_cnt * Real.log ((q : ℝ) * 4)) := by
          have hc := hcnt χ hχ hne 0; simp only [zero_sub, zero_add, abs_zero] at hc; gcongr
      _ ≤ 2 * (C_cnt * (3 * Real.log (q : ℝ))) := by gcongr
      _ = 6 * C_cnt * Real.log (q : ℝ) := by ring
  refine ⟨hlow_inv, ?_⟩
  have h1 : ∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
        ‖(dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      x ^ (1 / 2 : ℝ) * ∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
        (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    rw [norm_mul, norm_div, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hZ_re hρ]
    exact le_of_eq (by ring)
  have hlog_sq : Real.log (q : ℝ) ≤ (Real.log (q : ℝ) + Real.log x) ^ 2 := by
    nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
  exact (h1.trans (mul_le_mul_of_nonneg_left hlow_inv (by positivity))).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_sq (by positivity))
      (by positivity)).trans_eq (by ring))

private lemma exists_norm_dirichletZeroSum_le_of_riemannHypothesis :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → χ.RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
        (∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
            (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤ C * Real.log (q : ℝ)) ∧
        (‖∑ ρ ∈ dirichletZeroFinset χ (-x) x,
            (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
          C * x ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + Real.log x) ^ 2) := by
  classical
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := exists_dirichletZeroCount_unit_band_le
  set C_low : ℝ := 6 * C_cnt
  set C_high : ℝ := 24 * C_cnt
  refine ⟨C_low + C_high, by positivity, fun {q} _ χ hχ hne hRH x hx2 ↦ ?_⟩
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hx_pos : 0 < x := by linarith
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h; linarith
  have hlogq_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) := one_le_log_of_three_le hq3
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hZ_re : ∀ {T₁ T₂ : ℝ} {ρ : ℂ},
      ρ ∈ dirichletZeroFinset χ T₁ T₂ → ρ.re = 1 / 2 := fun {_ _ ρ} hρ ↦ by
    obtain ⟨hL, h0, h1, _, _⟩ := (mem_dirichletZeroFinset hne).mp hρ; exact hRH ρ h0 h1 hL
  obtain ⟨hlow_inv, hlow_f⟩ := sum_dirichletZeroFinset_low_le hC_cnt hχ hne hcnt hx2 hZ_re
  refine ⟨hlow_inv.trans (by dsimp only [C_low, C_high]; nlinarith), ?_⟩
  set f : ℂ → ℝ := fun ρ ↦ ‖(dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖
  have hf_nn : ∀ ρ, 0 ≤ f ρ := fun _ ↦ norm_nonneg _
  set N : ℕ := ⌈x⌉₊
  have hN_pos : 1 ≤ N := Nat.one_le_ceil_iff.mpr (by linarith)
  have hN_le : (N : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x); linarith
  have hband : ∀ (k : ℕ), 1 ≤ k → k ≤ N → ∀ (a b : ℝ),
      (∀ y : ℝ, a ≤ y → y ≤ b → (k : ℝ) ≤ |y|) →
      (∃ u : ℝ, |u| = (k : ℝ) ∧ u - 1 ≤ a ∧ b ≤ u + 1) →
      ∑ ρ ∈ dirichletZeroFinset χ a b, f ρ ≤
        C_cnt * x ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + 3 * Real.log x) * (1 / (k : ℝ)) := by
    intro k hk1 hkN a b hab ⟨u, hu, hua, hub⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hlog_bd : Real.log ((q : ℝ) * ((k : ℝ) + 4)) ≤
        Real.log (q : ℝ) + 3 * Real.log x := by
      have hk4 : (k : ℝ) + 4 ≤ 4 * x := by
        have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        linarith
      calc Real.log ((q : ℝ) * ((k : ℝ) + 4))
          ≤ Real.log ((q : ℝ) * (4 * x)) := Real.log_le_log (by positivity) (by gcongr)
        _ = Real.log (q : ℝ) + (Real.log 4 + Real.log x) := by
            rw [Real.log_mul hq_pos.ne' (by positivity), Real.log_mul (by norm_num) hx_pos.ne']
        _ ≤ Real.log (q : ℝ) + 3 * Real.log x := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    have hcnt_ab : (dirichletZeroCount χ a b : ℝ) ≤
        C_cnt * (Real.log (q : ℝ) + 3 * Real.log x) :=
      ((Nat.cast_le.mpr (dirichletZeroCount_mono hne hua hub)).trans
        (hu ▸ hcnt χ hχ hne u)).trans (mul_le_mul_of_nonneg_left hlog_bd hC_cnt.le)
    have hterm : ∑ ρ ∈ dirichletZeroFinset χ a b, f ρ ≤
        (x ^ (1 / 2 : ℝ) / (k : ℝ)) * (dirichletZeroCount χ a b : ℝ) := by
      rw [dirichletZeroCount_def, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      obtain ⟨_, _, _, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
      dsimp only [f]
      rw [norm_mul, norm_div, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hZ_re hρ]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hk_pos
        ((hab ρ.im hlo hhi).trans (Complex.abs_im_le_norm ρ)))
        (Nat.cast_nonneg _)).trans_eq (by ring)
    exact (hterm.trans (mul_le_mul_of_nonneg_left hcnt_ab (by positivity))).trans_eq (by ring)
  have hharm : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 4 * Real.log x := by
    have h1 := sum_Icc_inv_le_one_add_log N; rw [Nat.max_eq_right hN_pos] at h1
    have hlogN : Real.log (N : ℝ) ≤ Real.log 2 + Real.log x :=
      (Real.log_le_log (by exact_mod_cast hN_pos) hN_le).trans_eq
        (Real.log_mul (by norm_num) hx_pos.ne')
    linarith
  have hhigh_f : ∑ k ∈ Finset.Icc 1 N,
      ((∑ ρ ∈ dirichletZeroFinset χ (k : ℝ) ((k : ℝ) + 1), f ρ) +
       (∑ ρ ∈ dirichletZeroFinset χ (-((k : ℝ) + 1)) (-(k : ℝ)), f ρ)) ≤
      C_high * x ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + Real.log x) ^ 2 := by
    have hlog_lin : Real.log (q : ℝ) + 3 * Real.log x ≤
        3 * (Real.log (q : ℝ) + Real.log x) := by linarith
    have hlog_nn : 0 ≤ Real.log (q : ℝ) + Real.log x := by linarith
    have hfac_nn : 0 ≤ 2 * C_cnt * x ^ (1 / 2 : ℝ) *
        (3 * (Real.log (q : ℝ) + Real.log x)) := by positivity
    calc _ ≤ ∑ k ∈ Finset.Icc 1 N,
            (2 * C_cnt * x ^ (1 / 2 : ℝ) *
              (Real.log (q : ℝ) + 3 * Real.log x)) * (1 / (k : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
            linarith [hband k hk1 hkN (k : ℝ) ((k : ℝ) + 1)
                (fun y h1 _ ↦ by rw [abs_of_pos (by linarith)]; exact h1)
                ⟨(k : ℝ), abs_of_pos hk_pos, by linarith, le_rfl⟩,
              hband k hk1 hkN (-((k : ℝ) + 1)) (-(k : ℝ))
                (fun y _ h2 ↦ by rw [abs_of_neg (by linarith)]; linarith)
                ⟨-(k : ℝ), by rw [abs_neg, abs_of_pos hk_pos], by linarith, by linarith⟩]
      _ = 2 * C_cnt * x ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + 3 * Real.log x) *
            ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * C_cnt * x ^ (1 / 2 : ℝ) * (3 * (Real.log (q : ℝ) + Real.log x)) *
            (4 * Real.log x) :=
          mul_le_mul (by gcongr) hharm (Finset.sum_nonneg fun _ _ ↦ by positivity) hfac_nn
      _ ≤ 2 * C_cnt * x ^ (1 / 2 : ℝ) * (3 * (Real.log (q : ℝ) + Real.log x)) *
            (4 * (Real.log (q : ℝ) + Real.log x)) :=
          mul_le_mul_of_nonneg_left (by linarith) hfac_nn
      _ = C_high * x ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + Real.log x) ^ 2 := by
          dsimp only [C_high]; ring
  have hsplit := (Finset.sum_le_sum_of_subset_of_nonneg
      (dirichletZeroFinset_subset_biUnion hne (x := x)) fun _ _ _ ↦ hf_nn _).trans <|
    (sum_union_le_of_nonneg hf_nn).trans <|
      add_le_add hlow_f ((sum_biUnion_le_of_nonneg hf_nn).trans <|
        Finset.sum_le_sum fun _ _ ↦ sum_union_le_of_nonneg hf_nn)
  exact (norm_sum_le _ _).trans (hsplit.trans (by dsimp only [C_low]; nlinarith))

/-- Under `χ.RiemannHypothesis` for a nonprincipal character `χ : DirichletCharacter ℂ q`,
the prime sum `∑_{p ≤ x} χ(p) log p` is bounded in norm by
`C * x ^ (1 / 2) * (Real.log q + Real.log x) ^ 2` for all `x ≥ 2`. -/
theorem exists_norm_sum_log_prime_mul_le_of_riemannHypothesis :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ.RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
        ‖∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) * χ p‖ ≤
          C * x ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + Real.log x) ^ 2 := by
  obtain ⟨C_exp, hC_exp, hexp⟩ := exists_psiTwist_truncated_explicit_formula
  obtain ⟨C_z, hC_z, hzsum⟩ := exists_norm_dirichletZeroSum_le_of_riemannHypothesis
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h; linarith
  set C_tot : ℝ := C_exp * (4 + C_z + 1) + C_z + 1 + 4
  refine ⟨C_tot, by positivity, fun q _ χ hne hRH x hx2 ↦ ?_⟩
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set q₀ : ℕ := χ.conductor
  set χ₀ : DirichletCharacter ℂ q₀ := χ.primitiveCharacter
  have hχ₀_ne : χ₀ ≠ 1 := fun h1 ↦ hne <| by
    rw [← χ.changeLevel_primitiveCharacter]
    change changeLevel χ.conductor_dvd_level χ₀ = 1; rw [h1, changeLevel_one]
  have hq₀_3 : 3 ≤ q₀ := three_le_level_of_ne_one_dirichlet_bounds hχ₀_ne
  have hq₀_le : q₀ ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hx_pos : 0 < x := by linarith
  have hx_half : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlogq₀_le : Real.log (q₀ : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < q₀)) (by exact_mod_cast hq₀_le)
  have hlogq₀_ge1 : (1 : ℝ) ≤ Real.log (q₀ : ℝ) := one_le_log_of_three_le hq₀_3
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := by linarith
  have hlogx_nn : 0 ≤ Real.log x := by linarith
  have hform := hexp q₀ χ₀ χ.primitiveCharacter_isPrimitive hχ₀_ne x x hx2 hx2 le_rfl
  obtain ⟨hz1, hz2⟩ := hzsum χ₀ χ.primitiveCharacter_isPrimitive hχ₀_ne
    ((riemannHypothesis_primitiveCharacter_iff χ).mpr hRH) x hx2
  have hsq₀ : (Real.log (q₀ : ℝ) + Real.log x) ^ 2 ≤
      (Real.log (q : ℝ) + Real.log x) ^ 2 := by gcongr
  have hrhs : Real.log x + Real.log (q₀ : ℝ) +
      ∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖ +
      x / x * (Real.log ((q₀ : ℝ) * x)) ^ 2 ≤
      (4 + C_z + 1) * x ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + Real.log x) ^ 2 := by
    have h1 : Real.log x + Real.log (q₀ : ℝ) ≤ 4 * (Real.log (q : ℝ) + Real.log x) ^ 2 := by
      nlinarith
    have h2 : C_z * Real.log (q₀ : ℝ) ≤ C_z * (Real.log (q : ℝ) + Real.log x) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hC_z.le
    have h3 : x / x * (Real.log ((q₀ : ℝ) * x)) ^ 2 ≤
        (Real.log (q : ℝ) + Real.log x) ^ 2 := by
      rw [div_self hx_pos.ne', one_mul,
        Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) hx_pos.ne']; exact hsq₀
    linarith [le_mul_of_one_le_right
      (by positivity : 0 ≤ (4 + C_z + 1) * (Real.log (q : ℝ) + Real.log x) ^ 2) hx_half]
  have hpsi₀ : ‖Chebyshev.psiTwist χ₀ x‖ ≤
      (C_exp * (4 + C_z + 1) + C_z) * x ^ (1 / 2 : ℝ) *
        (Real.log (q : ℝ) + Real.log x) ^ 2 := by
    have htri := norm_sub_le
      (Chebyshev.psiTwist χ₀ x + ∑ ρ ∈ dirichletZeroFinset χ₀ (-x) x,
        (dirichletZeroOrder χ₀ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ))
      (∑ ρ ∈ dirichletZeroFinset χ₀ (-x) x, (dirichletZeroOrder χ₀ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ))
    rw [add_sub_cancel_right] at htri
    linarith [hform.trans (mul_le_mul_of_nonneg_left hrhs hC_exp.le),
      hz2.trans (mul_le_mul_of_nonneg_left hsq₀ (by positivity))]
  have hdiff_prim : ‖Chebyshev.psiTwist χ x - Chebyshev.psiTwist χ₀ x‖ ≤
      1 * x ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + Real.log x) ^ 2 :=
    (Chebyshev.norm_psiTwist_sub_primitiveCharacter_le χ hx2).trans <|
      (by nlinarith [sq_nonneg (Real.log (q : ℝ) - Real.log x)] :
        _ ≤ (Real.log (q : ℝ) + Real.log x) ^ 2).trans
        (by rw [one_mul]; exact le_mul_of_one_le_left (sq_nonneg _) hx_half)
  set S_np := (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬Nat.Prime n)
  have hdiff_prime : ‖Chebyshev.psiTwist χ x -
      ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ p‖ ≤
      4 * x ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + Real.log x) ^ 2 := by
    rw [show Chebyshev.psiTwist χ x =
        (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ p) +
        (∑ n ∈ S_np, (Λ n : ℂ) * χ n) by
      rw [Chebyshev.psiTwist_def,
        ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime]
      exact congrArg (· + _) (Finset.sum_congr rfl fun p hp ↦ by
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]),
      add_sub_cancel_left]
    have hbd : ‖∑ n ∈ S_np, (Λ n : ℂ) * χ n‖ ≤ ∑ n ∈ S_np, Λ n :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
    rw [← Chebyshev.psi_sub_theta_eq_sum_not_prime] at hbd
    have hpsi_th := hbd.trans (Chebyshev.psi_sub_theta_le (by linarith))
    rw [Real.sqrt_eq_rpow] at hpsi_th
    have hlog_sq2 : Real.log x ≤ 2 * (Real.log (q : ℝ) + Real.log x) ^ 2 := by nlinarith
    exact hpsi_th.trans ((mul_le_mul_of_nonneg_left hlog_sq2 (by positivity)).trans_eq (by ring))
  have htri1 := norm_add_le
    (Chebyshev.psiTwist χ x - Chebyshev.psiTwist χ₀ x) (Chebyshev.psiTwist χ₀ x)
  have htri2 := norm_sub_le (Chebyshev.psiTwist χ x)
    (Chebyshev.psiTwist χ x -
      ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ p)
  rw [sub_add_cancel] at htri1; rw [sub_sub_cancel] at htri2
  dsimp only [C_tot]; linarith

end DirichletCharacter

/-! ### Section 3: Quadratic-reciprocity Dirichlet character `legendreProdChar` -/

namespace DirichletCharacter

/-- The modulus `8 * ∏ r ∈ S.erase 2, r` attached to a finite set `S : Finset ℕ`. -/
def legendreProdMod (S : Finset ℕ) : ℕ :=
  8 * ∏ r ∈ S.erase 2, r

/-- Definitional expansion of `DirichletCharacter.legendreProdMod`. -/
theorem legendreProdMod_def (S : Finset ℕ) :
    legendreProdMod S = 8 * ∏ r ∈ S.erase 2, r :=
  rfl

/-- `legendreProdMod S` is positive whenever `S` consists of primes. -/
theorem legendreProdMod_pos {S : Finset ℕ} (hS : ∀ r ∈ S, Nat.Prime r) :
    0 < legendreProdMod S := by
  rw [legendreProdMod_def]
  exact mul_pos (by norm_num)
    (Finset.prod_pos fun r hr ↦ (hS r (Finset.mem_of_mem_erase hr)).pos)

private noncomputable def primeQuadChar (r : ℕ) : DirichletCharacter ℤ r :=
  if hr : Nat.Prime r then
    let _ : Fact r.Prime := ⟨hr⟩
    quadraticChar (ZMod r)
  else 1

private lemma primeQuadChar_apply_of_prime {r : ℕ} (hr : Nat.Prime r) (a : ℤ) :
    primeQuadChar r (a : ZMod r) = jacobiSym a r := by
  let _ : Fact r.Prime := ⟨hr⟩
  have h1 : primeQuadChar r = quadraticChar (ZMod r) := by
    simp only [primeQuadChar, hr, ↓reduceDIte]
  rw [h1, ← @jacobiSym.legendreSym.to_jacobiSym r ⟨hr⟩ a, legendreSym]

private lemma eight_dvd_legendreProdMod (S : Finset ℕ) : 8 ∣ legendreProdMod S :=
  Nat.dvd_mul_right 8 (∏ t ∈ S.erase 2, t)

private lemma four_dvd_legendreProdMod (S : Finset ℕ) : 4 ∣ legendreProdMod S :=
  dvd_mul_of_dvd_left (by norm_num : 4 ∣ 8) (∏ t ∈ S.erase 2, t)

private lemma mem_dvd_legendreProdMod {S : Finset ℕ} {r : ℕ} (hr : r ∈ S) (hr2 : r ≠ 2) :
    r ∣ legendreProdMod S :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hr2, hr⟩)) 8

private noncomputable def legendreFactor (S : Finset ℕ) (r : ℕ) :
    DirichletCharacter ℤ (legendreProdMod S) :=
  if hr : r ∈ S then
    if hr2 : r = 2 then
      changeLevel (eight_dvd_legendreProdMod S) ZMod.χ₈
    else
      (changeLevel (four_dvd_legendreProdMod S) ZMod.χ₄) ^ (r / 2) *
      changeLevel (mem_dvd_legendreProdMod hr hr2) (primeQuadChar r)
  else 1

private lemma legendreFactor_of_eq_two {S : Finset ℕ} (h2 : 2 ∈ S) :
    legendreFactor S 2 = changeLevel (eight_dvd_legendreProdMod S) ZMod.χ₈ := by
  simp only [legendreFactor, h2, ↓reduceDIte]

private lemma legendreFactor_of_ne_two {S : Finset ℕ} {r : ℕ} (hr : r ∈ S) (hr2 : r ≠ 2) :
    legendreFactor S r =
      (changeLevel (four_dvd_legendreProdMod S) ZMod.χ₄) ^ (r / 2) *
        changeLevel (mem_dvd_legendreProdMod hr hr2) (primeQuadChar r) := by
  simp only [legendreFactor, hr, hr2, ↓reduceDIte]

/-- The complex Dirichlet character modulo `legendreProdMod S` representing
`p ↦ ∏ r ∈ S, jacobiSym (r : ℤ) p` on odd primes `p ∉ S`. -/
@[no_expose] noncomputable def legendreProdChar (S : Finset ℕ) :
    DirichletCharacter ℂ (legendreProdMod S) :=
  (∏ r ∈ S, legendreFactor S r).ringHomComp (Int.castRingHom ℂ)

private lemma coprime_legendreProdMod_of_prime {S : Finset ℕ} (hS : ∀ r ∈ S, Nat.Prime r)
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hpS : p ∉ S) :
    p.Coprime (legendreProdMod S) := by
  rw [legendreProdMod_def]
  refine Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right fun r hr ↦ ?_)
  · exact hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have hd' : p ∣ 2 ^ 3 := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num] at hd; exact hd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd'))
  · exact (Nat.coprime_primes hp (hS r (Finset.mem_of_mem_erase hr))).mpr
      fun h ↦ hpS (h ▸ Finset.mem_of_mem_erase hr)

/-- On every odd prime `p ∉ S` (when `S` consists of primes), `legendreProdChar S p` equals
`∏ r ∈ S, jacobiSym (r : ℤ) p`. -/
theorem legendreProdChar_apply_prime {S : Finset ℕ} (hS : ∀ r ∈ S, Nat.Prime r)
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hpS : p ∉ S) :
    legendreProdChar S p = ((∏ r ∈ S, jacobiSym (r : ℤ) p : ℤ) : ℂ) := by
  have hcop : IsCoprime (p : ℤ) (legendreProdMod S : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (coprime_legendreProdMod_of_prime hS hp hp2 hpS)
  have hp_unit : IsUnit ((p : ℕ) : ZMod (legendreProdMod S)) :=
    (ZMod.isUnit_iff_coprime p _).mpr (coprime_legendreProdMod_of_prime hS hp hp2 hpS)
  have hp_odd : _root_.Odd p := hp.odd_of_ne_two hp2
  rw [legendreProdChar, MulChar.ringHomComp_apply, mulChar_prod_apply _ _ _ hp_unit, eq_intCast,
    Int.cast_prod, Int.cast_prod]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hrp : Nat.Prime r := hS r hr
  by_cases hr2 : r = 2
  · subst hr2
    have h1 := changeLevel_eq_cast_of_dvd' ZMod.χ₈ (eight_dvd_legendreProdMod S) hcop
    rw [Int.cast_natCast, Int.cast_natCast] at h1
    rw [legendreFactor_of_eq_two hr, h1, ← jacobiSym.at_two hp_odd]
    simp
  · have h1 := changeLevel_eq_cast_of_dvd' ZMod.χ₄ (four_dvd_legendreProdMod S) hcop
    have h2 := changeLevel_eq_cast_of_dvd' (primeQuadChar r) (mem_dvd_legendreProdMod hr hr2) hcop
    rw [Int.cast_natCast, Int.cast_natCast] at h1 h2
    rw [legendreFactor_of_ne_two hr hr2, MulChar.mul_apply,
      ← hp_unit.unit_spec, MulChar.pow_apply_coe, hp_unit.unit_spec, h1, h2]
    have h3 := primeQuadChar_apply_of_prime hrp (p : ℤ)
    rw [Int.cast_natCast] at h3
    rw [h3]
    have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
    have hχ₄ : ZMod.χ₄ (p : ZMod 4) = (-1 : ℤ) ^ (p / 2) := by
      simpa using ZMod.χ₄_eq_neg_one_pow hp_mod2
    have hqr : (-1 : ℤ) ^ (r / 2 * (p / 2)) * jacobiSym (p : ℤ) r = jacobiSym (r : ℤ) p :=
      (jacobiSym.quadratic_reciprocity (hrp.odd_of_ne_two hr2) hp_odd).symm
    rw [hχ₄, ← pow_mul, mul_comm (p / 2) (r / 2)] at *
    exact congrArg (Int.cast : ℤ → ℂ) hqr

/-- Whenever `S` is a nonempty finite set of primes, `legendreProdChar S` is nonprincipal. -/
theorem legendreProdChar_ne_one {S : Finset ℕ} (hS : ∀ r ∈ S, Nat.Prime r)
    (hSne : S.Nonempty) : legendreProdChar S ≠ 1 := by
  let _ : NeZero (legendreProdMod S) := ⟨(legendreProdMod_pos hS).ne'⟩
  rw [legendreProdChar, MulChar.ringHomComp_ne_one_iff Int.cast_injective]
  by_cases her : S.erase 2 = ∅
  · have h2 : 2 ∈ S := by
      obtain ⟨r, hr⟩ := hSne; by_contra h2
      exact Finset.notMem_empty r (her ▸ Finset.mem_erase.mpr ⟨fun h ↦ h2 (h ▸ hr), hr⟩)
    have hS2 : S = {2} := by
      ext r; simp only [Finset.mem_singleton]
      exact ⟨fun hr ↦ by_contra fun hne2 ↦
        Finset.notMem_empty r (her ▸ Finset.mem_erase.mpr ⟨hne2, hr⟩), fun h ↦ h ▸ h2⟩
    intro heq
    have hmod8 : legendreProdMod S = 8 := by
      rw [legendreProdMod_def, her, Finset.prod_empty, mul_one]
    have h5cop : (5 : ℕ).Coprime (legendreProdMod S) := by rw [hmod8]; decide
    have hval := congrArg (fun χ : DirichletCharacter ℤ (legendreProdMod S) ↦ χ (5 : ℕ)) heq
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime 5 _).mpr h5cop)] at hval
    have hc5 := changeLevel_eq_cast_of_dvd' ZMod.χ₈ (eight_dvd_legendreProdMod S)
      (Nat.isCoprime_iff_coprime.mpr h5cop)
    rw [Int.cast_natCast, Int.cast_natCast] at hc5
    have h5prod : (∏ r ∈ S, legendreFactor S r) (5 : ℕ) = (-1 : ℤ) := by
      rw [hS2, Finset.prod_singleton]; rw [← hS2, legendreFactor_of_eq_two h2, hc5]; decide
    rw [h5prod] at hval; omega
  · obtain ⟨r₀, hr₀_mem⟩ := Finset.ne_empty_iff_nonempty.mp her
    have hr₀_ne2 : r₀ ≠ 2 := (Finset.mem_erase.mp hr₀_mem).1
    have hr₀_S : r₀ ∈ S := (Finset.mem_erase.mp hr₀_mem).2
    have hr₀_p : Nat.Prime r₀ := hS r₀ hr₀_S
    let _ : Fact r₀.Prime := ⟨hr₀_p⟩
    obtain ⟨u₀, hu₀⟩ := quadraticChar_exists_neg_one' (F := ZMod r₀)
      (by rw [ZMod.ringChar_zmod_n]; exact hr₀_ne2)
    set R := (S.erase 2).erase r₀
    set K : ℕ := 8 * ∏ r ∈ R, r
    have hmod_eq : legendreProdMod S = r₀ * K := by
      rw [legendreProdMod_def, ← Finset.mul_prod_erase (S.erase 2) (fun r ↦ r) hr₀_mem]
      dsimp only [K, R]; ring
    have hr₀_cop_K : r₀.Coprime K := by
      refine Nat.Coprime.mul_right (hr₀_p.coprime_iff_not_dvd.mpr fun hd ↦ ?_)
        (Nat.Coprime.prod_right fun r hr ↦ (Nat.coprime_primes hr₀_p
          (hS r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))).mpr
          (Finset.mem_erase.mp hr).1.symm)
      have hd' : r₀ ∣ 2 ^ 3 := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num] at hd; exact hd
      exact hr₀_ne2 ((Nat.prime_dvd_prime_iff_eq hr₀_p Nat.prime_two).mp
        (hr₀_p.dvd_of_dvd_pow hd'))
    obtain ⟨z, hz₁, hz₂⟩ := Nat.chineseRemainder hr₀_cop_K (u₀ : ZMod r₀).val 1
    have hz_r₀ : (z : ZMod r₀) = (u₀ : ZMod r₀) := by
      simpa [ZMod.natCast_zmod_val] using
        (ZMod.natCast_eq_natCast_iff z (u₀ : ZMod r₀).val r₀).mpr hz₁
    have hz_K : (z : ZMod K) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff z 1 K).mpr hz₂
    have hz_cop : z.Coprime (legendreProdMod S) := by
      rw [hmod_eq]
      exact ((ZMod.isUnit_iff_coprime z r₀).mp (hz_r₀ ▸ u₀.isUnit)).mul_right
        ((ZMod.isUnit_iff_coprime z K).mp (hz_K ▸ isUnit_one))
    have hz_unit : IsUnit (z : ZMod (legendreProdMod S)) :=
      (ZMod.isUnit_iff_coprime z _).mpr hz_cop
    have hz_icop : IsCoprime (z : ℤ) (legendreProdMod S : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hz_cop
    have hz_mod : ∀ {m : ℕ}, m ∣ K → (z : ZMod m) = 1 := fun {m} hm ↦ by
      have h := congrArg (ZMod.castHom hm (ZMod m)) hz_K; rwa [map_natCast, map_one] at h
    have hz_4 : (z : ZMod 4) = 1 := hz_mod (dvd_mul_of_dvd_left (by norm_num : 4 ∣ 8) _)
    intro heq
    have hval := congrArg (fun χ : DirichletCharacter ℤ (legendreProdMod S) ↦ χ (z : ℕ)) heq
    rw [MulChar.one_apply hz_unit, mulChar_prod_apply _ _ _ hz_unit,
      ← Finset.mul_prod_erase S (fun r ↦ legendreFactor S r z) hr₀_S] at hval
    have hc4 := changeLevel_eq_cast_of_dvd' ZMod.χ₄ (four_dvd_legendreProdMod S) hz_icop
    have hc8 := changeLevel_eq_cast_of_dvd' ZMod.χ₈ (eight_dvd_legendreProdMod S) hz_icop
    rw [Int.cast_natCast, Int.cast_natCast] at hc4 hc8
    have hr₀_eval : legendreFactor S r₀ z = -1 := by
      have hcr₀ := changeLevel_eq_cast_of_dvd' (primeQuadChar r₀)
        (mem_dvd_legendreProdMod hr₀_S hr₀_ne2) hz_icop
      rw [Int.cast_natCast, Int.cast_natCast] at hcr₀
      rw [legendreFactor_of_ne_two hr₀_S hr₀_ne2, MulChar.mul_apply,
        ← hz_unit.unit_spec, MulChar.pow_apply_coe, hz_unit.unit_spec, hc4, hcr₀,
        hz_4, map_one, one_pow, one_mul]
      have hpq : primeQuadChar r₀ (z : ZMod r₀) =
          quadraticChar (ZMod r₀) (u₀ : ZMod r₀) := by
        simp only [primeQuadChar, hr₀_p, ↓reduceDIte, hz_r₀]
      rw [hpq, hu₀]
    have hother_eval : ∀ r ∈ S.erase r₀, legendreFactor S r z = 1 := fun r hr ↦ by
      have hr_ne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
      have hr_S : r ∈ S := (Finset.mem_erase.mp hr).2
      by_cases hr2 : r = 2
      · subst hr2; rw [legendreFactor_of_eq_two hr_S, hc8, hz_mod (Nat.dvd_mul_right 8 _), map_one]
      · have hr_K : r ∣ K := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_erase.mpr ⟨hr2, hr_S⟩⟩)) 8
        have hcr := changeLevel_eq_cast_of_dvd' (primeQuadChar r)
          (mem_dvd_legendreProdMod hr_S hr2) hz_icop
        rw [Int.cast_natCast, Int.cast_natCast] at hcr
        rw [legendreFactor_of_ne_two hr_S hr2, MulChar.mul_apply,
          ← hz_unit.unit_spec, MulChar.pow_apply_coe, hz_unit.unit_spec, hc4, hcr,
          hz_4, hz_mod hr_K, map_one, map_one, one_pow, mul_one]
    rw [hr₀_eval, Finset.prod_eq_one hother_eval, mul_one] at hval; omega

/-! ### Section 4: Main Granville–Soundararajan theorem under GRH -/

private lemma prod_one_add_mul_div_two_eq_ite {P : Finset ℕ} {ω g : ℕ → ℤ}
    (hω : ∀ r ∈ P, ω r = 1 ∨ ω r = -1) (hg : ∀ r ∈ P, g r = 1 ∨ g r = -1) :
    (∏ r ∈ P, (1 + (ω r : ℝ) * (g r : ℝ))) / (2 : ℝ) ^ P.card =
      if ∀ r ∈ P, g r = ω r then 1 else 0 := by
  by_cases hall : ∀ r ∈ P, g r = ω r
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    have hprod : ∏ r ∈ P, (1 + (ω r : ℝ) * (g r : ℝ)) = ∏ _r ∈ P, (2 : ℝ) :=
      Finset.prod_congr rfl fun r hr ↦ by
        rw [hall r hr]; rcases hω r hr with h | h <;> rw [h] <;> norm_num
    rw [hprod, Finset.prod_const, div_self (by positivity)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
    push Not at hall; obtain ⟨r₀, hr₀, hne⟩ := hall
    have hzero : 1 + (ω r₀ : ℝ) * (g r₀ : ℝ) = 0 := by
      rcases hω r₀ hr₀ with h1 | h1 <;> rcases hg r₀ hr₀ with h2 | h2 <;>
        simp [h1, h2] at hne ⊢
    rw [Finset.prod_eq_zero hr₀ hzero, zero_div]

private lemma abs_sum_log_prime_legendreSym_sub_le_of_lt {x d : ℕ}
    (hx1 : 1 ≤ x) (hd1 : 1 ≤ d) (hx_lt : x < 16) (ω : ℕ → ℤ) :
    |((Finset.Icc 1 x).filter fun p : ℕ ↦
        Nat.Prime p ∧ ∀ r ∈ Nat.primesLE d, jacobiSym (r : ℤ) p = ω r).sum
        (fun p ↦ Real.log (p : ℝ)) -
      (x : ℝ) / (2 : ℝ) ^ (Nat.primeCounting d)| ≤
      48 * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx1
  set F := (Finset.Icc 1 x).filter fun p : ℕ ↦
    Nat.Prime p ∧ ∀ r ∈ Nat.primesLE d, jacobiSym (r : ℤ) p = ω r
  have hsub : F ⊆ Nat.primesLE x := fun p hp ↦ by
    rw [Nat.primesLE_eq_filter_Icc_one]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  have hsum_le : F.sum (fun p ↦ Real.log (p : ℝ)) ≤ 32 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)).trans <|
      (Chebyshev.theta_eq_sum_primesLE_log x).symm.trans_le <|
        (Chebyshev.theta_le_log4_mul_x hx_pos.le).trans <| by
          have : (x : ℝ) ≤ 16 := by exact_mod_cast hx_lt.le
          nlinarith [log_four_le_two, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hsum_nn : 0 ≤ F.sum (fun p ↦ Real.log (p : ℝ)) :=
    Finset.sum_nonneg fun p hp ↦
      Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
  have hdiv_le : (x : ℝ) / (2 : ℝ) ^ (Nat.primeCounting d) ≤ 16 :=
    (div_le_self hx_pos.le (by exact_mod_cast Nat.one_le_two_pow)).trans
      (by exact_mod_cast hx_lt.le)
  have hdiv_nn : 0 ≤ (x : ℝ) / (2 : ℝ) ^ Nat.primeCounting d := by positivity
  have habs : |F.sum (fun p ↦ Real.log (p : ℝ)) -
      (x : ℝ) / (2 : ℝ) ^ (Nat.primeCounting d)| ≤ 48 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hx_half : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hx1) (by norm_num)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx1)
  have : (1 : ℝ) ≤ ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by nlinarith
  nlinarith

private lemma sum_log_prime_legendreProd_le {C_ch : ℝ} (hC_ch : 0 < C_ch)
    (hch : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ.RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
        ‖∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) * χ p‖ ≤
          C_ch * x ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + Real.log x) ^ 2)
    (hGRH : GeneralizedRiemannHypothesis) {x d : ℕ} (hx16 : 16 ≤ x) (hd1 : 1 ≤ d)
    {I_small I_large S : Finset ℕ} (hdisj : Disjoint I_small I_large)
    (hunion : Nat.primesLE x = I_small ∪ I_large)
    (hI_small_bd : ∑ p ∈ I_small, Real.log (p : ℝ) ≤ 6 * (d : ℝ))
    (hlarge_gt : ∀ p ∈ I_large, Nat.Prime p ∧ p ≠ 2 ∧ p ∉ Nat.primesLE d)
    (hSP : S ⊆ Nat.primesLE d) (hSne : S.Nonempty) :
    |∑ p ∈ I_large, Real.log (p : ℝ) * ∏ r ∈ S, (jacobiSym (r : ℤ) p : ℝ)| ≤
      (25 * C_ch + 6) * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hx_half : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
  have hlogx_nn : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hS_prime : ∀ r ∈ S, Nat.Prime r := fun _ hr ↦ Nat.prime_of_mem_primesLE (hSP hr)
  set q_S : ℕ := legendreProdMod S
  set χ_S : DirichletCharacter ℂ q_S := legendreProdChar S
  let _ : NeZero q_S := ⟨(legendreProdMod_pos hS_prime).ne'⟩
  have hqS_log : Real.log (q_S : ℝ) ≤ 5 * (d : ℝ) := by
    have hprod_le : ∑ r ∈ S.erase 2, Real.log (r : ℝ) ≤ Chebyshev.theta (d : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      exact Finset.sum_le_sum_of_subset_of_nonneg ((Finset.erase_subset _ _).trans hSP)
        fun p hp _ ↦ Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    have hth_d : Chebyshev.theta (d : ℝ) ≤ 2 * (d : ℝ) :=
      (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg d)).trans
        (by nlinarith [log_four_le_two, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
    have hprod_pos : 0 < ∏ r ∈ S.erase 2, (r : ℝ) :=
      Finset.prod_pos fun r hr ↦ Nat.cast_pos.mpr (hS_prime r (Finset.mem_of_mem_erase hr)).pos
    have h8 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [log_two_le_one]
    dsimp only [q_S, legendreProdMod]; push_cast
    rw [Real.log_mul (by norm_num) hprod_pos.ne', Real.log_prod fun r hr ↦
      (Nat.cast_pos.mpr (hS_prime r (Finset.mem_of_mem_erase hr)).pos).ne']; linarith
  have hI_large_eq : ((∑ p ∈ I_large, Real.log (p : ℝ) *
        ∏ r ∈ S, (jacobiSym (r : ℤ) p : ℝ) : ℝ) : ℂ) =
      (∑ p ∈ (Finset.Ioc 0 ⌊(x : ℝ)⌋₊).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * χ_S p) -
      (∑ p ∈ I_small, (Real.log (p : ℝ) : ℂ) * χ_S p) := by
    rw [Nat.floor_natCast, ← Nat.primesLE_eq_filter_Ioc_zero, hunion,
      Finset.sum_union hdisj, add_sub_cancel_left]
    push_cast; refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpp, hp2, hpP⟩ := hlarge_gt p hp
    rw [legendreProdChar_apply_prime hS_prime hpp hp2 fun h ↦ hpP (hSP h)]; push_cast; rfl
  have hch_bd := hch q_S χ_S (legendreProdChar_ne_one hS_prime hSne)
    (hGRH.dirichlet χ_S) (x : ℝ) (by exact_mod_cast (by omega : 2 ≤ x))
  have hch_bd' : ‖∑ p ∈ (Finset.Ioc 0 ⌊(x : ℝ)⌋₊).filter Nat.Prime,
      (Real.log (p : ℝ) : ℂ) * χ_S p‖ ≤
      25 * C_ch * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by
    have h0 : 0 ≤ Real.log (q_S : ℝ) :=
      Real.log_nonneg (by exact_mod_cast legendreProdMod_pos hS_prime)
    have hsq : (Real.log (q_S : ℝ) + Real.log (x : ℝ)) ^ 2 ≤
        25 * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by nlinarith
    exact hch_bd.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))
  have hsmall_bd : ‖∑ p ∈ I_small, (Real.log (p : ℝ) : ℂ) * χ_S p‖ ≤
      6 * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by
    have h1 : ‖∑ p ∈ I_small, (Real.log (p : ℝ) : ℂ) * χ_S p‖ ≤
        ∑ p ∈ I_small, Real.log (p : ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
      have hp1 : 1 ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primesLE (hunion ▸ Finset.mem_union_left _ hp)).one_le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp1)]
      exact mul_le_of_le_one_right (Real.log_nonneg hp1) (χ_S.norm_le_one _)
    have : (d : ℝ) ≤ ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by nlinarith
    nlinarith
  set S_real : ℝ :=
    ∑ p ∈ I_large, Real.log (p : ℝ) * ∏ r ∈ S, (jacobiSym (r : ℤ) p : ℝ)
  rw [show |S_real| = ‖(S_real : ℂ)‖ by rw [Complex.norm_real, Real.norm_eq_abs], hI_large_eq]
  exact (norm_sub_le _ _).trans (by linarith)

private lemma sum_filter_jacobiSym_eq_powerset_sum {d : ℕ}
    {I_large : Finset ℕ} {ω : ℕ → ℤ}
    (hωP : ∀ r ∈ Nat.primesLE d, ω r = 1 ∨ ω r = -1)
    (hlarge_cop : ∀ p ∈ I_large, Nat.Prime p ∧ ∀ r ∈ Nat.primesLE d, r < p) :
    (I_large.filter fun p : ℕ ↦ ∀ r ∈ Nat.primesLE d, jacobiSym (r : ℤ) p = ω r).sum
        (fun p ↦ Real.log (p : ℝ)) =
      (∑ S ∈ (Nat.primesLE d).powerset, (∏ r ∈ S, (ω r : ℝ)) *
        ∑ p ∈ I_large, Real.log (p : ℝ) * ∏ r ∈ S, (jacobiSym (r : ℤ) p : ℝ)) /
        (2 : ℝ) ^ (Nat.primeCounting d) := by
  set P_d := Nat.primesLE d
  have hite : ∀ p ∈ I_large,
      (if ∀ r ∈ P_d, jacobiSym (r : ℤ) p = ω r then Real.log (p : ℝ) else 0) =
      (∑ S ∈ P_d.powerset, (∏ r ∈ S, (ω r : ℝ)) *
        (Real.log (p : ℝ) * ∏ r ∈ S, (jacobiSym (r : ℤ) p : ℝ))) /
        (2 : ℝ) ^ (Nat.primeCounting d) := fun p hp ↦ by
    obtain ⟨hpp, hlt⟩ := hlarge_cop p hp
    have hg : ∀ r ∈ P_d,
        jacobiSym (r : ℤ) p = 1 ∨ jacobiSym (r : ℤ) p = -1 := fun r hr ↦ by
      refine jacobiSym.eq_one_or_neg_one ?_; rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE hr) hpp).mpr (hlt r hr).ne
    have hprod := prod_one_add_mul_div_two_eq_ite hωP hg
    rw [Finset.prod_one_add] at hprod
    simp only [Finset.prod_mul_distrib] at hprod
    rw [show P_d.card = Nat.primeCounting d from Nat.primesLE_card_eq_primeCounting d] at hprod
    have hmul := congrArg (fun u ↦ Real.log (p : ℝ) * u) hprod
    simp only [mul_ite, mul_one, mul_zero, mul_div_assoc', Finset.mul_sum] at hmul
    exact hmul.symm.trans (congrArg (· / (2 : ℝ) ^ Nat.primeCounting d)
      (Finset.sum_congr rfl fun _ _ ↦ by ring))
  calc _ = ∑ p ∈ I_large,
            if ∀ r ∈ P_d, jacobiSym (r : ℤ) p = ω r
            then Real.log (p : ℝ) else 0 := Finset.sum_filter _ _
    _ = ∑ p ∈ I_large, (∑ S ∈ P_d.powerset, (∏ r ∈ S, (ω r : ℝ)) *
          (Real.log (p : ℝ) * ∏ r ∈ S, (jacobiSym (r : ℤ) p : ℝ))) /
          (2 : ℝ) ^ (Nat.primeCounting d) := Finset.sum_congr rfl hite
    _ = (∑ S ∈ P_d.powerset, ∑ p ∈ I_large, (∏ r ∈ S, (ω r : ℝ)) *
          (Real.log (p : ℝ) * ∏ r ∈ S, (jacobiSym (r : ℤ) p : ℝ))) /
          (2 : ℝ) ^ (Nat.primeCounting d) := by rw [← Finset.sum_div, Finset.sum_comm]
    _ = _ := by congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- **Granville–Soundararajan Proposition 9.1 under GRH**:
assuming `GeneralizedRiemannHypothesis`, for all integers `x, d ≥ 1` with `d ≤ x ^ (1 / 2)`
and every sign choice `ω : ℕ → ℤ` taking values in `{1, -1}` on primes `r ≤ d`,
`|∑_{p ≤ x, p prime, ∀ r ∈ primesLE d, (r/p) = ω r} log p - x / 2 ^ π(d)|` is bounded by
`C * x ^ (1 / 2) * (d + log x) ^ 2`. -/
theorem exists_sum_log_prime_legendreSym_eq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (_ : GeneralizedRiemannHypothesis) (x d : ℕ),
      1 ≤ x → 1 ≤ d → (d : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) →
      ∀ ω : ℕ → ℤ, (∀ r : ℕ, Nat.Prime r → r ≤ d → ω r = 1 ∨ ω r = -1) →
        |((Finset.Icc 1 x).filter fun p : ℕ ↦
            Nat.Prime p ∧ ∀ r ∈ Nat.primesLE d, jacobiSym (r : ℤ) p = ω r).sum
            (fun p ↦ Real.log (p : ℝ)) -
          (x : ℝ) / (2 : ℝ) ^ (Nat.primeCounting d)| ≤
        C * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by
  obtain ⟨C_th, hC_th, hth⟩ := Chebyshev.exists_abs_theta_sub_self_le_of_riemannHypothesis
  obtain ⟨C_ch, hC_ch, hch⟩ := exists_norm_sum_log_prime_mul_le_of_riemannHypothesis
  set C_main : ℝ := C_th + 25 * C_ch + 18
  refine ⟨max C_main 48, by positivity, fun hGRH x d hx1 hd1 _ ω hω ↦ ?_⟩
  rcases lt_or_ge x 16 with hx_lt | hx16
  · exact (abs_sum_log_prime_legendreSym_sub_le_of_lt hx1 hd1 hx_lt ω).trans
      (by gcongr; exact le_max_right _ _)
  · have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hx_half : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hx1) (by norm_num)
    have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx1)
    have hd_le_sq : (d : ℝ) ≤
        (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by
      have : (d : ℝ) ≤ ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by nlinarith
      nlinarith
    set P_d : Finset ℕ := Nat.primesLE d
    have hωP : ∀ r ∈ P_d, ω r = 1 ∨ ω r = -1 := fun r hr ↦
      hω r (Nat.prime_of_mem_primesLE hr) (Nat.le_of_mem_primesLE hr)
    set m : ℕ := max d 2
    set I_small : Finset ℕ := Nat.primesLE (min x m)
    set I_large : Finset ℕ := (Finset.Icc (m + 1) x).filter Nat.Prime
    have hdisj : Disjoint I_small I_large := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      have h1 := (Nat.le_of_mem_primesLE hp1).trans (min_le_right x m)
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1; omega
    have hunion : Nat.primesLE x = I_small ∪ I_large := by
      ext p; simp only [I_small, I_large, Finset.mem_union, Nat.mem_primesLE,
        Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨hpx, hp⟩ ↦ ?_, ?_⟩
      · rcases le_or_gt p m with hpm | hpm
        · exact Or.inl ⟨le_min hpx hpm, hp⟩
        · exact Or.inr ⟨⟨by omega, hpx⟩, hp⟩
      · rintro (⟨hpm, hp⟩ | ⟨⟨_, hpx⟩, hp⟩)
        · exact ⟨hpm.trans (min_le_left _ _), hp⟩
        · exact ⟨hpx, hp⟩
    have hI_small_bd : ∑ p ∈ I_small, Real.log (p : ℝ) ≤ 6 * (d : ℝ) := by
      have h1 : ∑ p ∈ I_small, Real.log (p : ℝ) ≤ Chebyshev.theta (m : ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (min_le_right _ _))
          fun p hp _ ↦ Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
      have hm_le : (m : ℝ) ≤ (d : ℝ) + 2 := by
        dsimp only [m]; exact_mod_cast max_le (Nat.le_add_right d 2) (by omega)
      have h2 := (h1.trans (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg m))).trans
        (mul_le_mul_of_nonneg_left hm_le (Real.log_nonneg (by norm_num)))
      have h3 : Real.log 4 * ((d : ℝ) + 2) ≤ 2 * ((d : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right log_four_le_two (by linarith)
      linarith
    have hlarge_gt : ∀ p ∈ I_large, Nat.Prime p ∧ p ≠ 2 ∧ p ∉ P_d := fun p hp ↦ by
      obtain ⟨hIcc, hpp⟩ := Finset.mem_filter.mp hp
      have hm1 : m + 1 ≤ p := (Finset.mem_Icc.mp hIcc).1
      exact ⟨hpp, by dsimp only [m] at hm1; omega, fun hmem ↦ by
        have := Nat.le_of_mem_primesLE hmem; dsimp only [m] at hm1; omega⟩
    set F_all := (Finset.Icc 1 x).filter fun p : ℕ ↦
      Nat.Prime p ∧ ∀ r ∈ P_d, jacobiSym (r : ℤ) p = ω r
    set F_small := I_small.filter fun p : ℕ ↦ ∀ r ∈ P_d, jacobiSym (r : ℤ) p = ω r
    set F_large := I_large.filter fun p : ℕ ↦ ∀ r ∈ P_d, jacobiSym (r : ℤ) p = ω r
    have hF_split : F_all.sum (fun p ↦ Real.log (p : ℝ)) =
        F_small.sum (fun p ↦ Real.log (p : ℝ)) +
          F_large.sum (fun p ↦ Real.log (p : ℝ)) := by
      have hF_eq : F_all = F_small ∪ F_large := by
        ext p; simp only [F_all, F_small, F_large, Finset.mem_union, Finset.mem_filter]
        rw [← and_assoc, ← Finset.mem_filter, ← Nat.primesLE_eq_filter_Icc_one, hunion,
          Finset.mem_union]; tauto
      rw [hF_eq, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
    have hF_small_abs : |F_small.sum (fun p ↦ Real.log (p : ℝ))| ≤
        6 * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun p hp ↦ Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_le))]
      exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)).trans
        hI_small_bd).trans (by linarith)
    have hF_large_eq := sum_filter_jacobiSym_eq_powerset_sum (I_large := I_large) hωP fun p hp ↦
      ⟨(Finset.mem_filter.mp hp).2, fun r hr ↦ by
        have h1 := Nat.le_of_mem_primesLE hr
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        dsimp only [m] at h2; omega⟩
    set g_pow : Finset ℕ → ℝ := fun S ↦ (∏ r ∈ S, (ω r : ℝ)) *
      ∑ p ∈ I_large, Real.log (p : ℝ) * ∏ r ∈ S, (jacobiSym (r : ℤ) p : ℝ)
    have hpow_split := Finset.add_sum_erase P_d.powerset g_pow
      (Finset.mem_powerset.mpr (Finset.empty_subset _))
    have hS0 : g_pow ∅ = Chebyshev.theta (x : ℝ) - ∑ p ∈ I_small, Real.log (p : ℝ) := by
      dsimp only [g_pow]; simp only [Finset.prod_empty, one_mul, mul_one]
      rw [Chebyshev.theta_eq_sum_primesLE_log, hunion, Finset.sum_union hdisj]; ring
    have h2pi_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (Nat.primeCounting d) := by
      exact_mod_cast Nat.one_le_two_pow
    have h2pi_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.primeCounting d) := by positivity
    have hsum_ne_bd : |(∑ S ∈ P_d.powerset.erase ∅, g_pow S) /
          (2 : ℝ) ^ (Nat.primeCounting d)| ≤
        (25 * C_ch + 6) * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by
      have hS_ne_bd : ∀ S ∈ P_d.powerset.erase ∅, |g_pow S| ≤
          (25 * C_ch + 6) * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by
        intro S hS_mem
        have hSne := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hS_mem).1
        have hSP := Finset.mem_powerset.mp (Finset.mem_erase.mp hS_mem).2
        have hω_abs : |∏ r ∈ S, (ω r : ℝ)| = 1 := by
          rw [Finset.abs_prod]; refine Finset.prod_eq_one fun r hr ↦ ?_
          rcases hωP r (hSP hr) with h | h <;> rw [h] <;> norm_num
        dsimp only [g_pow]; rw [abs_mul, hω_abs, one_mul]
        exact sum_log_prime_legendreProd_le hC_ch hch hGRH hx16 hd1 hdisj hunion hI_small_bd
          hlarge_gt hSP hSne
      rw [abs_div, abs_of_pos h2pi_pos]
      have hcard_le : ((P_d.powerset.erase ∅).card : ℝ) ≤
          (2 : ℝ) ^ (Nat.primeCounting d) := by
        have h1 := Finset.card_le_card (Finset.erase_subset (∅ : Finset ℕ) P_d.powerset)
        rw [Finset.card_powerset, Nat.primesLE_card_eq_primeCounting] at h1; exact_mod_cast h1
      have h2 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hS_ne_bd)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have h3 : ((P_d.powerset.erase ∅).card : ℝ) *
            ((25 * C_ch + 6) * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2) ≤
          (2 : ℝ) ^ (Nat.primeCounting d) *
            ((25 * C_ch + 6) * (x : ℝ) ^ (1 / 2 : ℝ) *
              ((d : ℝ) + Real.log (x : ℝ)) ^ 2) := by gcongr
      exact (div_le_div_of_nonneg_right (h2.trans h3) h2pi_pos.le).trans_eq
        (mul_div_cancel_left₀ _ h2pi_pos.ne')
    have hth_bd : |Chebyshev.theta (x : ℝ) - (x : ℝ)| / (2 : ℝ) ^ (Nat.primeCounting d) ≤
        C_th * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by
      have h1 := (div_le_self (abs_nonneg _) h2pi_ge1).trans
        (hth hGRH.riemannHypothesis (x : ℝ) (by exact_mod_cast (by omega : 2 ≤ x)))
      have : (Real.log (x : ℝ)) ^ 2 ≤ ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by gcongr; linarith
      exact h1.trans (by gcongr)
    have hsm_nn : 0 ≤ ∑ p ∈ I_small, Real.log (p : ℝ) :=
      Finset.sum_nonneg fun p hp ↦
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    have hsm_bd : (∑ p ∈ I_small, Real.log (p : ℝ)) / (2 : ℝ) ^ (Nat.primeCounting d) ≤
        6 * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 :=
      (div_le_self hsm_nn h2pi_ge1).trans (hI_small_bd.trans (by linarith))
    rw [show F_all.sum (fun p ↦ Real.log (p : ℝ)) -
          (x : ℝ) / (2 : ℝ) ^ (Nat.primeCounting d) =
        F_small.sum (fun p ↦ Real.log (p : ℝ)) +
          ((Chebyshev.theta (x : ℝ) - (x : ℝ)) - ∑ p ∈ I_small, Real.log (p : ℝ)) /
            (2 : ℝ) ^ (Nat.primeCounting d) +
          (∑ S ∈ P_d.powerset.erase ∅, g_pow S) / (2 : ℝ) ^ (Nat.primeCounting d) by
      rw [hF_split, hF_large_eq, ← hpow_split, hS0]; ring]
    have htri1 := abs_add_le
      (F_small.sum (fun p ↦ Real.log (p : ℝ)) +
        ((Chebyshev.theta (x : ℝ) - (x : ℝ)) - ∑ p ∈ I_small, Real.log (p : ℝ)) /
          (2 : ℝ) ^ (Nat.primeCounting d))
      ((∑ S ∈ P_d.powerset.erase ∅, g_pow S) / (2 : ℝ) ^ (Nat.primeCounting d))
    have htri2 := abs_add_le (F_small.sum (fun p ↦ Real.log (p : ℝ)))
      (((Chebyshev.theta (x : ℝ) - (x : ℝ)) - ∑ p ∈ I_small, Real.log (p : ℝ)) /
        (2 : ℝ) ^ (Nat.primeCounting d))
    have htri3 : |((Chebyshev.theta (x : ℝ) - (x : ℝ)) -
          ∑ p ∈ I_small, Real.log (p : ℝ)) / (2 : ℝ) ^ (Nat.primeCounting d)| ≤
        |Chebyshev.theta (x : ℝ) - (x : ℝ)| / (2 : ℝ) ^ (Nat.primeCounting d) +
        (∑ p ∈ I_small, Real.log (p : ℝ)) / (2 : ℝ) ^ (Nat.primeCounting d) := by
      rw [abs_div, abs_of_pos h2pi_pos, ← add_div]
      refine div_le_div_of_nonneg_right ?_ h2pi_pos.le
      simpa [abs_of_nonneg hsm_nn] using
        abs_sub (Chebyshev.theta (x : ℝ) - (x : ℝ)) (∑ p ∈ I_small, Real.log (p : ℝ))
    have hcomb : |F_small.sum (fun p ↦ Real.log (p : ℝ)) +
          ((Chebyshev.theta (x : ℝ) - (x : ℝ)) - ∑ p ∈ I_small, Real.log (p : ℝ)) /
            (2 : ℝ) ^ (Nat.primeCounting d) +
          (∑ S ∈ P_d.powerset.erase ∅, g_pow S) / (2 : ℝ) ^ (Nat.primeCounting d)| ≤
        C_main * (x : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) + Real.log (x : ℝ)) ^ 2 := by
      dsimp only [C_main]; linarith
    exact hcomb.trans (by gcongr; exact le_max_left _ _)

/-! ### Section 5: Base-case (under standard Lean axioms) (`d = 1`) and concrete evaluation
  witnesses
-/

/-- Base-case reduction at `d = 1`: `Nat.primesLE 1 = ∅`, so the Legendre-filtered prime set in
`[1, x]` coincides with all primes in `[1, x]`, `Nat.primeCounting 1 = 0`, and the main term
`x / 2 ^ π(1)` equals `x`, reducing the Granville–Soundararajan bound to the conditional
Chebyshev `ϑ(x)` estimate under `RiemannHypothesis`. -/
theorem filter_legendreSym_one_eq_primes (x : ℕ) (ω : ℕ → ℤ) :
    ((Finset.Icc 1 x).filter fun p : ℕ ↦
        Nat.Prime p ∧ ∀ r ∈ Nat.primesLE 1, jacobiSym (r : ℤ) p = ω r) =
      (Finset.Icc 1 x).filter Nat.Prime := by
  ext p
  simp only [Nat.primesLE_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]

/-- Concrete non-vacuity and exact evaluation witness at `x = 10, d = 2, ω ≡ 1`:
among primes `p ≤ 10`, only `p = 7` satisfies `(2 / p) = 1` (since `(2 / 2) = 0` and
`(2 / 3) = (2 / 5) = -1`), while `ω ≡ 1` satisfies `ω r ∈ {1, -1}` and
`Nat.primeCounting 2 = 1`. -/
theorem filter_legendreSym_ten_two_eq :
    ((Finset.Icc 1 10).filter fun p : ℕ ↦
        Nat.Prime p ∧ ∀ r ∈ Nat.primesLE 2, jacobiSym (r : ℤ) p = 1) = {7} ∧
      (∀ r : ℕ, Nat.Prime r → r ≤ 2 → (1 : ℤ) = 1 ∨ (1 : ℤ) = -1) ∧
      Nat.primeCounting 2 = 1 := by
  refine ⟨?_, fun _ _ _ ↦ Or.inl rfl, by decide⟩
  rw [show Nat.primesLE 2 = {2} by decide]
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, forall_eq, Nat.cast_ofNat]
  refine ⟨fun ⟨⟨hp1, hp10⟩, hpp, hj⟩ ↦ ?_, ?_⟩
  · interval_cases p <;> first
      | exact absurd hpp (by decide)
      | rfl
      | (rw [jacobiSym.at_two (by decide)] at hj; exact absurd hj (by decide))
      | (rw [jacobiSym.eq_zero_iff.mpr ⟨by omega, by norm_num⟩] at hj; omega)
  · rintro rfl
    exact ⟨⟨by omega, by omega⟩, by decide, by rw [jacobiSym.at_two (by decide)]; decide⟩

end DirichletCharacter
