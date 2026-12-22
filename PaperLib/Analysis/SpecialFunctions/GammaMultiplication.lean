module

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.Multiplication

/-!
# Cyclotomic Sine Product and Centered Symmetric Gamma Product Ratios

This module establishes the cyclotomic sine product identity and the centered symmetric Gamma
product ratio identity in terms of `PaperLib.Complex.sinc` and `Real.sinc`, using Gauss's
multiplication formula from `TauCeti.Analysis.SpecialFunctions.Gamma.Multiplication`:

1. **Cyclotomic sine product**: for every positive integer $q \ge 1$,
   $$\prod_{k=1}^{q-1} \sin\!\left(\frac{\pi k}{q}\right) = \frac{q}{2^{q-1}},$$
   proved by factoring $X^q - 1$ over the complex $q$-th roots of unity, cancelling $X - 1$
   against the geometric sum, evaluating at $X = 1$, and taking norms.
2. **Centered symmetric Gamma product ratio**: for every positive integer $q \ge 1$ and every
   $z \in \mathbb{C}$ (and $x \in \mathbb{R}$),
   $$\prod_{k=1}^{q} \frac{\Gamma(k / q)^2}{\Gamma((k - z) / q)\,\Gamma((k + z) / q)}
     = \mathrm{sinc}(\pi z),$$
   together with the pole-nonvanishing criterion away from $\mathbb{Z} \setminus \{0\}$ and
   concrete non-vacuity and sharpness witnesses at $q = 3$, $q = 0$, and $z = 1$.

## Main declarations

* `Real.prod_Ico_sin_pi_div`: cyclotomic sine product $\prod_{k=1}^{q-1} \sin(\pi k / q) =
  q / 2^{q-1}$ for $q \ge 1$.
* `Complex.prod_range_Gamma_add_div`: Gauss's multiplication formula for
  $\prod_{j=0}^{q-1} \Gamma(s + j / q)$ on $\mathbb{C}$ (delegates to `Complex.prod_Gamma_add_div`
  pending migration of external callers).
* `Complex.Gamma_sub_div_ne_zero_of_not_int`: nonvanishing of $\Gamma((k - z)/q)$ and
  $\Gamma((k + z)/q)$ for $1 \le k \le q$ and $z \notin \mathbb{Z} \setminus \{0\}$.
* `Complex.prod_Icc_Gamma_sub_mul_Gamma_add`,
  `Complex.prod_Icc_Gamma_sub_mul_Gamma_add_of_ne_zero`,
  `Real.prod_Icc_Gamma_sub_mul_Gamma_add`: centered symmetric Gamma product ratio equals
  $\mathrm{sinc}(\pi z)$ everywhere (and $\sin(\pi z)/(\pi z)$ for $z \ne 0$).
* `Real.prod_Ico_sin_pi_div_three`, `Real.prod_Ico_sin_pi_div_zero_ne`,
  `Complex.Gamma_sub_div_eq_zero_at_one`, `Complex.prod_Icc_Gamma_sub_mul_Gamma_add_at_one`,
  `Complex.prod_Icc_Gamma_sub_mul_Gamma_add_zero_ne_sinc`: non-vacuity and sharpness witnesses.

## References

* Carlos A. Pérez Aparicio, *New Generalizations of Morrie's Law and the Euler Product Formula*,
  arXiv:2403.09698 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

/-! ### Cyclotomic Sine Product -/

private lemma norm_one_sub_exp_two_mul_I {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) :
    ‖1 - Complex.exp (2 * (θ : ℂ) * Complex.I)‖ = 2 * sin θ := by
  have hexp : 1 - Complex.exp (2 * (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * (-2 * Complex.I * Complex.sin θ) := by
    rw [Complex.sin]
    have h1 : -2 * Complex.I *
        ((Complex.exp (-↑θ * Complex.I) - Complex.exp (↑θ * Complex.I)) *
          Complex.I / 2) =
        Complex.exp (-↑θ * Complex.I) - Complex.exp (↑θ * Complex.I) := by
      calc -2 * Complex.I *
            ((Complex.exp (-↑θ * Complex.I) - Complex.exp (↑θ * Complex.I)) *
              Complex.I / 2)
          = -(Complex.I * Complex.I) *
            (Complex.exp (-↑θ * Complex.I) - Complex.exp (↑θ * Complex.I)) := by ring
        _ = Complex.exp (-↑θ * Complex.I) - Complex.exp (↑θ * Complex.I) := by
            rw [Complex.I_mul_I]; ring
    rw [h1, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
    rw [Complex.exp_zero]
    ring
  rw [hexp, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    ← Complex.ofReal_sin, Complex.norm_real, norm_eq_abs,
    abs_of_pos (sin_pos_of_pos_of_lt_pi hθ0 hθπ)]
  norm_num

/-- Cyclotomic sine product formula: for every positive integer `q`,
`∏ k ∈ Finset.Ico 1 q, Real.sin (Real.pi * k / q) = q / 2 ^ (q - 1)`. -/
theorem prod_Ico_sin_pi_div {q : ℕ} (hq : 0 < q) :
    ∏ k ∈ Finset.Ico 1 q, sin (π * (k : ℝ) / q) = (q : ℝ) / 2 ^ (q - 1) := by
  let ζ : ℂ := Complex.exp (2 * π * Complex.I / q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  have hroots : Polynomial.nthRootsFinset q (1 : ℂ) =
      (Finset.range q).image (fun k : ℕ ↦ ζ ^ k) := by
    have : NeZero q := ⟨hq.ne'⟩
    ext η
    rw [Polynomial.mem_nthRootsFinset hq (1 : ℂ), Finset.mem_image]
    constructor
    · intro hη
      obtain ⟨k, hk, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη
      exact ⟨k, Finset.mem_range.mpr hk, rfl⟩
    · rintro ⟨k, _, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hinj : Set.InjOn (fun k : ℕ ↦ ζ ^ k) (Finset.range q) :=
    fun a ha b hb hab ↦ hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have hpoly : (Polynomial.X - (1 : Polynomial ℂ)) *
      (∏ k ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (ζ ^ k))) =
      (Polynomial.X - (1 : Polynomial ℂ)) * (∑ i ∈ Finset.range q, Polynomial.X ^ i) := by
    rw [mul_geom_sum, Polynomial.X_pow_sub_one_eq_prod hq hζ, hroots, Finset.prod_image hinj]
    have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.prod_insert (by simp), pow_zero, map_one]
  have hcancel : ∏ k ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      ∑ i ∈ Finset.range q, Polynomial.X ^ i :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ)) hpoly
  have heval_lhs : Polynomial.eval (1 : ℂ)
      (∏ k ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (ζ ^ k))) =
      ∏ k ∈ Finset.Ico 1 q, (1 - ζ ^ k) := by
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have heval_rhs : Polynomial.eval (1 : ℂ) (∑ i ∈ Finset.range q, Polynomial.X ^ i) =
      (q : ℂ) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  have heval : ∏ k ∈ Finset.Ico 1 q, (1 - ζ ^ k) = (q : ℂ) :=
    heval_lhs.symm.trans ((congrArg (Polynomial.eval (1 : ℂ)) hcancel).trans heval_rhs)
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) heval
  rw [Complex.norm_natCast, norm_prod] at hnorm
  have hterm : ∀ k ∈ Finset.Ico 1 q, ‖1 - ζ ^ k‖ = 2 * sin (π * (k : ℝ) / q) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    have hk_lt : (k : ℝ) < q := Nat.cast_lt.mpr hk.2
    have hθ0 : 0 < π * (k : ℝ) / q := div_pos (mul_pos pi_pos hk_pos) hq_pos
    have hθπ : π * (k : ℝ) / q < π := by
      rw [div_lt_iff₀ hq_pos]
      exact mul_lt_mul_of_pos_left hk_lt pi_pos
    have hpow : ζ ^ k = Complex.exp (2 * ((π * (k : ℝ) / q : ℝ) : ℂ) * Complex.I) := by
      simp only [ζ, ← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hpow]
    exact norm_one_sub_exp_two_mul_I hθ0 hθπ
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Ico] at hnorm
  have h2pow : (2 : ℝ) ^ (q - 1) ≠ 0 := by positivity
  rw [eq_div_iff h2pow, mul_comm]
  exact hnorm

end Real

namespace Complex

/-- **Gauss's multiplication formula** for the complex Gamma function: for every positive integer
`q` and every `s : ℂ`,
`∏ j ∈ Finset.range q, Complex.Gamma (s + j / q) =`
`(2 * Real.pi : ℂ) ^ ((q - 1) / 2) * q ^ (1 / 2 - q * s) * Complex.Gamma (q * s)`. -/
theorem prod_range_Gamma_add_div {q : ℕ} (hq : 0 < q) (s : ℂ) :
    ∏ j ∈ Finset.range q, Gamma (s + (j : ℂ) / q) =
      (2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2 - q * s) *
        Gamma (q * s) :=
  Complex.prod_Gamma_add_div hq s

/-! ### Centered Symmetric Gamma Product Ratio -/

/-- Away from nonzero integers `z ∈ ℤ \ {0}`, neither `Complex.Gamma ((k - z) / q)` nor
`Complex.Gamma ((k + z) / q)` vanishes for any `k ∈ Finset.Icc 1 q`. -/
theorem Gamma_sub_div_ne_zero_of_not_int {q k : ℕ} (hk : k ∈ Finset.Icc 1 q)
    {z : ℂ} (hz : ∀ n : ℤ, n ≠ 0 → z ≠ n) :
    Gamma (((k : ℂ) - z) / q) ≠ 0 ∧ Gamma (((k : ℂ) + z) / q) ≠ 0 := by
  rw [Finset.mem_Icc] at hk
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨Gamma_ne_zero fun m hm ↦ ?_, Gamma_ne_zero fun m hm ↦ ?_⟩
  · have h1 : (k : ℂ) - z = -(m : ℂ) * q := (div_eq_iff hq0).mp hm
    have hpos : 0 < k + m * q := Nat.add_pos_left hk.1 (m * q)
    have h2 : z = (((k + m * q : ℕ) : ℤ) : ℂ) := by
      push_cast
      linear_combination -h1
    exact hz (k + m * q : ℕ) (Int.natCast_ne_zero.mpr hpos.ne') h2
  · have h1 : (k : ℂ) + z = -(m : ℂ) * q := (div_eq_iff hq0).mp hm
    have hpos : 0 < k + m * q := Nat.add_pos_left hk.1 (m * q)
    have h2 : z = ((-(k + m * q : ℕ) : ℤ) : ℂ) := by
      push_cast
      linear_combination h1
    exact hz (-(k + m * q : ℕ) : ℤ) (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hpos.ne')) h2

private lemma prod_Icc_Gamma_add_div_eq {q : ℕ} (hq : 0 < q) (w : ℂ) :
    ∏ k ∈ Finset.Icc 1 q, Gamma (((k : ℂ) + w) / q) =
      (2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 + w)) *
        Gamma (1 + w) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hreidx : ∏ k ∈ Finset.Icc 1 q, Gamma (((k : ℂ) + w) / q) =
      ∏ j ∈ Finset.range q, Gamma ((1 + w) / q + (j : ℂ) / q) := by
    refine Finset.prod_bij' (fun k _ ↦ k - 1) (fun j _ ↦ j + 1)
      (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j _ ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    · simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
      omega
    · simp only [Finset.mem_Icc] at hk
      omega
    · simp
    · simp only [Finset.mem_Icc] at hk
      rw [Nat.cast_sub hk.1, Nat.cast_one]
      congr 1
      ring
  rw [hreidx, Complex.prod_Gamma_add_div hq ((1 + w) / q), mul_div_cancel₀ _ hq0]

/-- Centered symmetric Gamma product ratio on `ℂ`: for every positive integer `q` and every
`z : ℂ`,
`∏ k ∈ Finset.Icc 1 q, Complex.Gamma (k / q) ^ 2 /`
`(Complex.Gamma ((k - z) / q) * Complex.Gamma ((k + z) / q)) =`
`PaperLib.Complex.sinc (Real.pi * z)`. -/
theorem prod_Icc_Gamma_sub_mul_Gamma_add {q : ℕ} (hq : 0 < q) (z : ℂ) :
    ∏ k ∈ Finset.Icc 1 q,
      Gamma ((k : ℂ) / q) ^ 2 /
        (Gamma (((k : ℂ) - z) / q) * Gamma (((k : ℂ) + z) / q)) =
      PaperLib.Complex.sinc (Real.pi * z) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  by_cases hz0 : z = 0
  · subst hz0
    rw [mul_zero, PaperLib.Complex.sinc_zero]
    refine Finset.prod_eq_one fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hre : 0 < ((k : ℂ) / q).re := by
      have : (k : ℂ) / q = (((k : ℝ) / q : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ofReal_re]
      exact div_pos (Nat.cast_pos.mpr hk.1) (Nat.cast_pos.mpr hq)
    have hΓ : Gamma ((k : ℂ) / q) ≠ 0 := Gamma_ne_zero_of_re_pos hre
    simp [sq, div_self (mul_ne_zero hΓ hΓ)]
  · by_cases hint : ∃ n : ℤ, n ≠ 0 ∧ z = n
    · obtain ⟨n, hn_ne, rfl⟩ := hint
      have hpi0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [PaperLib.Complex.sinc_of_ne_zero (mul_ne_zero hpi0 (Int.cast_ne_zero.mpr hn_ne)),
        mul_comm (Real.pi : ℂ), sin_int_mul_pi, zero_div]
      rcases lt_or_gt_of_ne hn_ne with hn_neg | hn_pos
      · let m : ℕ := (-n).natAbs
        have hm_pos : 0 < m := Int.natAbs_pos.mpr (neg_ne_zero.mpr hn_ne)
        have hn_eq : (n : ℂ) = -(m : ℂ) := by
          have : (-n : ℤ) = (m : ℤ) := (Int.natAbs_of_nonneg (neg_nonneg.mpr hn_neg.le)).symm
          exact_mod_cast neg_eq_iff_eq_neg.mp this
        set a : ℕ := (m - 1) / q
        set k : ℕ := (m - 1) % q + 1
        have hk_mem : k ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨by omega, Nat.mod_lt _ hq⟩
        have hka : q * a + k = m := by
          have hdiv := Nat.div_add_mod (m - 1) q
          dsimp [a, k]
          omega
        have harg : ((k : ℂ) + (n : ℂ)) / q = -(a : ℂ) := by
          have hka' : (m : ℂ) = (q : ℂ) * (a : ℂ) + (k : ℂ) := by exact_mod_cast hka.symm
          calc ((k : ℂ) + (n : ℂ)) / q = ((k : ℂ) - (m : ℂ)) / q := by rw [hn_eq, sub_eq_add_neg]
            _ = ((k : ℂ) - ((q : ℂ) * (a : ℂ) + (k : ℂ))) / q := by rw [hka']
            _ = -(a : ℂ) := by field_simp; ring
        refine Finset.prod_eq_zero hk_mem ?_
        rw [harg, Gamma_neg_nat_eq_zero, mul_zero, div_zero]
      · let m : ℕ := n.natAbs
        have hm_pos : 0 < m := Int.natAbs_pos.mpr hn_ne
        have hn_eq : (n : ℂ) = (m : ℂ) := by
          have : (n : ℤ) = (m : ℤ) := (Int.natAbs_of_nonneg hn_pos.le).symm
          exact_mod_cast this
        set a : ℕ := (m - 1) / q
        set k : ℕ := (m - 1) % q + 1
        have hk_mem : k ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨by omega, Nat.mod_lt _ hq⟩
        have hka : q * a + k = m := by
          have hdiv := Nat.div_add_mod (m - 1) q
          dsimp [a, k]
          omega
        have harg : ((k : ℂ) - (n : ℂ)) / q = -(a : ℂ) := by
          have hka' : (m : ℂ) = (q : ℂ) * (a : ℂ) + (k : ℂ) := by exact_mod_cast hka.symm
          calc ((k : ℂ) - (n : ℂ)) / q = ((k : ℂ) - (m : ℂ)) / q := by rw [hn_eq]
            _ = ((k : ℂ) - ((q : ℂ) * (a : ℂ) + (k : ℂ))) / q := by rw [hka']
            _ = -(a : ℂ) := by field_simp; ring
        refine Finset.prod_eq_zero hk_mem ?_
        rw [harg, Gamma_neg_nat_eq_zero, zero_mul, div_zero]
    · push Not at hint
      have hz_nz : ∀ n : ℤ, n ≠ 0 → z ≠ n := hint
      have hpi0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      have hsin : sin (Real.pi * z) ≠ 0 := by
        rw [sin_ne_zero_iff]
        intro k hk
        apply hz_nz k
        · rintro rfl
          rw [Int.cast_zero, zero_mul, mul_eq_zero] at hk
          exact hz0 (hk.resolve_left hpi0)
        · exact mul_left_cancel₀ hpi0 (hk.trans (mul_comm (k : ℂ) (Real.pi : ℂ)))
      rw [PaperLib.Complex.sinc_of_ne_zero (mul_ne_zero hpi0 hz0),
        Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_mul_distrib]
      have hprod_div : ∏ k ∈ Finset.Icc 1 q, Gamma ((k : ℂ) / q) =
          (2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ (-(1 : ℂ) / 2) := by
        rw [(Finset.insert_right_Ico hq).symm, Finset.prod_insert (by simp), div_self hq0,
          Gamma_one, one_mul, Complex.prod_Gamma_div hq, neg_div]
      have hsub : ∏ k ∈ Finset.Icc 1 q, Gamma (((k : ℂ) - z) / q) =
          (2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 - z)) *
            Gamma (1 - z) := by
        have heq : ∏ k ∈ Finset.Icc 1 q, Gamma (((k : ℂ) - z) / q) =
            ∏ k ∈ Finset.Icc 1 q, Gamma (((k : ℂ) + (-z)) / q) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [sub_eq_add_neg]
        rw [heq, prod_Icc_Gamma_add_div_eq hq (-z), sub_eq_add_neg 1 z]
      have hadd : ∏ k ∈ Finset.Icc 1 q, Gamma (((k : ℂ) + z) / q) =
          (2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 + z)) *
            Gamma (1 + z) :=
        prod_Icc_Gamma_add_div_eq hq z
      rw [hprod_div, hsub, hadd]
      have hq_exp : (q : ℂ) ^ (-(1 : ℂ) / 2) * (q : ℂ) ^ (-(1 : ℂ) / 2) = (q : ℂ) ^ (-1 : ℂ) := by
        rw [← cpow_add _ _ hq0]
        norm_num
      have hq_exp2 : (q : ℂ) ^ ((1 : ℂ) / 2 - (1 - z)) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 + z)) =
          (q : ℂ) ^ (-1 : ℂ) := by
        rw [← cpow_add _ _ hq0]
        ring_nf
      have hrefl : Gamma (1 - z) * Gamma (1 + z) = Real.pi * z / sin (Real.pi * z) := by
        rw [add_comm 1 z, Gamma_add_one z hz0]
        calc Gamma (1 - z) * (z * Gamma z) = z * (Gamma z * Gamma (1 - z)) := by ring
          _ = z * (Real.pi / sin (Real.pi * z)) := by rw [Gamma_mul_Gamma_one_sub z]
          _ = Real.pi * z / sin (Real.pi * z) := by ring
      have h2pi_ne : (2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) ≠ 0 :=
        cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero hpi0))
      have hq_ne : (q : ℂ) ^ (-1 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hq0)
      calc
        ((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ (-(1 : ℂ) / 2)) ^ 2 /
            (((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 - z)) *
                Gamma (1 - z)) *
              ((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 + z)) *
                Gamma (1 + z)))
          = (((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2)) ^ 2 *
              ((q : ℂ) ^ (-(1 : ℂ) / 2) * (q : ℂ) ^ (-(1 : ℂ) / 2))) /
            (((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2)) ^ 2 *
              ((q : ℂ) ^ ((1 : ℂ) / 2 - (1 - z)) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 + z))) *
              (Gamma (1 - z) * Gamma (1 + z))) := by ring
        _ = (((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2)) ^ 2 * (q : ℂ) ^ (-1 : ℂ)) /
            ((((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2)) ^ 2 * (q : ℂ) ^ (-1 : ℂ)) *
              (Real.pi * z / sin (Real.pi * z))) := by rw [hq_exp, hq_exp2, hrefl]
        _ = sin (Real.pi * z) / (Real.pi * z) := by
            field_simp

/-- Centered symmetric Gamma product ratio on `ℂ \ {0}` in `sin (π * z) / (π * z)` form. -/
theorem prod_Icc_Gamma_sub_mul_Gamma_add_of_ne_zero {q : ℕ} (hq : 0 < q)
    {z : ℂ} (hz : z ≠ 0) :
    ∏ k ∈ Finset.Icc 1 q,
      Gamma ((k : ℂ) / q) ^ 2 /
        (Gamma (((k : ℂ) - z) / q) * Gamma (((k : ℂ) + z) / q)) =
      sin (Real.pi * z) / (Real.pi * z) := by
  rw [prod_Icc_Gamma_sub_mul_Gamma_add hq z,
    PaperLib.Complex.sinc_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hz)]

end Complex

namespace Real

/-- Centered symmetric Gamma product ratio on `ℝ`: for every positive integer `q` and every
`x : ℝ`,
`∏ k ∈ Finset.Icc 1 q, Real.Gamma (k / q) ^ 2 /`
`(Real.Gamma ((k - x) / q) * Real.Gamma ((k + x) / q)) = Real.sinc (Real.pi * x)`. -/
theorem prod_Icc_Gamma_sub_mul_Gamma_add {q : ℕ} (hq : 0 < q) (x : ℝ) :
    ∏ k ∈ Finset.Icc 1 q,
      Gamma ((k : ℝ) / q) ^ 2 /
        (Gamma (((k : ℝ) - x) / q) * Gamma (((k : ℝ) + x) / q)) =
      sinc (π * x) := by
  rw [← Complex.ofReal_inj]
  have h := Complex.prod_Icc_Gamma_sub_mul_Gamma_add hq (x : ℂ)
  rw [← Complex.ofReal_mul, PaperLib.Complex.sinc_ofReal] at h
  have hL : ((∏ k ∈ Finset.Icc 1 q,
      Gamma ((k : ℝ) / q) ^ 2 /
        (Gamma (((k : ℝ) - x) / q) * Gamma (((k : ℝ) + x) / q)) : ℝ) : ℂ) =
      ∏ k ∈ Finset.Icc 1 q,
        Complex.Gamma ((k : ℂ) / q) ^ 2 /
          (Complex.Gamma (((k : ℂ) - x) / q) * Complex.Gamma (((k : ℂ) + x) / q)) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    push_cast
    simp only [← Complex.Gamma_ofReal]
    push_cast
    rfl
  exact hL.trans h

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness for the cyclotomic sine product at $q = 3$:
$\sin(\pi/3)\,\sin(2\pi/3) = 3/4$. -/
theorem prod_Ico_sin_pi_div_three :
    ∏ k ∈ Finset.Ico (1 : ℕ) 3, sin (π * (k : ℝ) / 3) = 3 / 4 := by
  have h := prod_Ico_sin_pi_div (by norm_num : 0 < 3)
  norm_num at h ⊢
  exact h

/-- Sharpness witness showing the positivity hypothesis `0 < q` cannot be dropped in
`Real.prod_Ico_sin_pi_div`. -/
theorem prod_Ico_sin_pi_div_zero_ne :
    (∏ k ∈ Finset.Ico (1 : ℕ) 0, sin (π * (k : ℝ) / (0 : ℕ))) ≠ (0 : ℕ) / 2 ^ (0 - 1) := by
  rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
  norm_num

end Real

namespace Complex

/-- Pole-vanishing witness showing the integrality exclusion `z ∉ ℤ \ {0}` in
`Complex.Gamma_sub_div_ne_zero_of_not_int` is sharp: at `z = 1` and `k = 1`,
`Complex.Gamma ((1 - 1) / q) = 0`. -/
theorem Gamma_sub_div_eq_zero_at_one (q : ℕ) :
    Gamma (((1 : ℂ) - 1) / q) = 0 := by
  simp

/-- Pole-vanishing witness at `z = 1` for the centered symmetric Gamma product ratio: for every
`q ≥ 1`, both the product and `PaperLib.Complex.sinc Real.pi` vanish. -/
theorem prod_Icc_Gamma_sub_mul_Gamma_add_at_one {q : ℕ} (hq : 0 < q) :
    ∏ k ∈ Finset.Icc 1 q,
      Gamma ((k : ℂ) / q) ^ 2 /
        (Gamma (((k : ℂ) - 1) / q) * Gamma (((k : ℂ) + 1) / q)) = 0 := by
  rw [prod_Icc_Gamma_sub_mul_Gamma_add hq 1, mul_one,
    PaperLib.Complex.sinc_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero),
    ← ofReal_sin, Real.sin_pi, ofReal_zero, zero_div]

/-- Sharpness witness showing the positivity hypothesis `0 < q` cannot be dropped in
`Complex.prod_Icc_Gamma_sub_mul_Gamma_add`. -/
theorem prod_Icc_Gamma_sub_mul_Gamma_add_zero_ne_sinc :
    (∏ k ∈ Finset.Icc (1 : ℕ) 0,
      Gamma ((k : ℂ) / (0 : ℕ)) ^ 2 /
        (Gamma (((k : ℂ) - 1) / (0 : ℕ)) * Gamma (((k : ℂ) + 1) / (0 : ℕ)))) ≠
      PaperLib.Complex.sinc (Real.pi * 1) := by
  rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
  simp [PaperLib.Complex.sinc_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero), ← ofReal_sin]

end Complex
