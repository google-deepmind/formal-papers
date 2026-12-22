module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Balance
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Contiguous
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CubeArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.ProductZeroOne
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.UnitArgumentThreeTerm
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.WellPoisedSums
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Askey–Fields–Ismail Positivity of Wendland `₁F₂` Hypergeometric Series

This module establishes an elementary, unconditional proof under standard Lean axioms of the
global nonnegativity
`0 ≤ Real.hypergeometric1F2 (m + 2) ((3 * m + 6) / 2) ((3 * m + 7) / 2) (-(t ^ 2))`
for all `m : ℕ` and `t : ℝ`, governing the Fourier transform of odd-dimensional compactly
supported `C^2` Wendland radial basis functions. Following Askey (1973), Fields and Ismail (1975),
and Gasper (1975), we expand the `₁F₂` series into an unconditionally convergent series of squares
of regularized `₀F₁` Bessel functions with explicitly positive coefficients.

## Main definitions

* `PaperLib.Real.askeyWendlandCoeff`: explicit positive coefficient `c_{m,k}` in the
  Askey–Fields–Ismail squared-Bessel expansion.

## Main results

* `PaperLib.Real.sum_discrete_hahn_inversion`: discrete balanced Pochhammer inversion identity
  over any characteristic-zero field, proved via Chu–Vandermonde summation.
* `PaperLib.Real.askeyWendlandCoeff_pos`, `PaperLib.Real.askeyWendlandCoeff_le`: strict positivity
  and exponential factorial bound `0 < askeyWendlandCoeff m k ≤ 2 ^ k / k!`.
* `PaperLib.Real.hasSum_regularizedHGFun_zero_singleton_sq`: Legendre-duplicated Cauchy product
  expansion of `Γ(m + k + 5 / 2) ^ 2 * (Re(₀F̃₁(; m + k + 5 / 2; -t^2 / 4))) ^ 2`.
* `PaperLib.Real.hasSum_wendlandOneFTwo_besselSq`: unconditional convergence of the
  Askey–Fields–Ismail Bessel-square series to the Wendland `₁F₂` hypergeometric series.
* `PaperLib.Real.wendlandOneFTwo_eq_tsum_besselSq`: Askey–Fields–Ismail Bessel-square series
  representation of `Real.hypergeometric1F2 (m + 2) ((3 * m + 6) / 2) ((3 * m + 7) / 2) (-(t ^ 2))`.
* `PaperLib.Real.wendlandOneFTwo_nonneg`: global nonnegativity of the Wendland `₁F₂` series for
  all `m : ℕ` and `t : ℝ`.

## References

* R. Askey, *Radial characteristic functions*, Math. Res. Center Tech. Summary Report No. 1262,
  Univ. of Wisconsin, Madison, 1973.
* J. L. Fields and M. E. H. Ismail, "On the positivity of some `₁F₂`'s",
  *SIAM J. Math. Anal.* 6 (1975), 551–559.
* G. Gasper, "Positive integrals of Bessel functions",
  *SIAM J. Math. Anal.* 6 (1975), 868–881.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Encyclopedia Math. Appl. 71,
  Cambridge Univ. Press, 1999, Chapter 1 and Theorem 2.2.6.
-/

public section

noncomputable section

namespace PaperLib.Real

open _root_.Real _root_.Polynomial Hypergeometric Finset
open scoped Nat

/-! ### 1. Discrete Balanced Pochhammer Inversion -/

private lemma ascPochhammer_eval_ne_zero_of_forall {K : Type*} [Field K]
    {a : K} {k : ℕ} (ha : ∀ r < k, a + (r : K) ≠ 0) :
    (ascPochhammer K k).eval a ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨r, hr, hreq⟩
  exact ha r hr (by rw [hreq, add_neg_cancel])

private lemma chu_vandermonde_div {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (a c : K) (hc : (ascPochhammer K M).eval c ≠ 0) :
    ∑ r ∈ range (M + 1),
      ((ascPochhammer K r).eval (-(M : K)) * (ascPochhammer K r).eval a) /
        ((r ! : K) * (ascPochhammer K r).eval c) =
      (ascPochhammer K M).eval (c - a) / (ascPochhammer K M).eval c := by
  rw [eq_div_iff hc, sum_mul, ← TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer M a c]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrM : r ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hrf : (r ! : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hcr : (ascPochhammer K r).eval c ≠ 0 := TauCeti.ascPochhammer_eval_ne_zero_of_le hrM hc
  have hneg : (ascPochhammer K r).eval (-(M : K)) / (r ! : K) =
      (-1 : K) ^ r * (M.choose r : K) :=
    ascPochhammer_eval_neg_natCast_div_factorial M r
  have hsplit : (ascPochhammer K M).eval c =
      (ascPochhammer K r).eval c * (ascPochhammer K (M - r)).eval (c + r) := by
    conv_lhs => rw [← Nat.add_sub_of_le hrM, TauCeti.ascPochhammer_add_eval]
  rw [hsplit]
  calc ((ascPochhammer K r).eval (-(M : K)) * (ascPochhammer K r).eval a) /
          ((r ! : K) * (ascPochhammer K r).eval c) *
          ((ascPochhammer K r).eval c * (ascPochhammer K (M - r)).eval (c + r))
      = ((ascPochhammer K r).eval (-(M : K)) / (r ! : K)) *
          ((ascPochhammer K r).eval a * (ascPochhammer K (M - r)).eval (c + r)) *
          ((ascPochhammer K r).eval c / (ascPochhammer K r).eval c) := by ring
    _ = ((-1 : K) ^ r * (M.choose r : K)) *
          ((ascPochhammer K r).eval a * (ascPochhammer K (M - r)).eval (c + r)) * 1 := by
        rw [hneg, div_self hcr]
    _ = (-1 : K) ^ r * (M.choose r : K) * (ascPochhammer K r).eval a *
          (ascPochhammer K (M - r)).eval (c + r) := by ring

private lemma hahn_diag_cancel {K : Type*} [Field K] [CharZero K]
    (n : ℕ) {u : K} (hu : ∀ i ≤ 2 * n, u + (i : K) ≠ 0) :
    ((ascPochhammer K n).eval (-(n : K)) * (-1 : K) ^ n *
        (ascPochhammer K (2 * n)).eval u * (u + 2 * (n : K))) /
      ((n ! : K) * u * (ascPochhammer K n).eval (u + 1 + n) *
        (ascPochhammer K n).eval (u + 1)) = 1 := by
  have hu0 : u ≠ 0 := by simpa using hu 0 (Nat.zero_le _)
  have hun1 : (ascPochhammer K n).eval (u + 1 + n) ≠ 0 := by
    refine ascPochhammer_eval_ne_zero_of_forall fun r hr ↦ ?_
    have hadd : u + 1 + (n : K) + (r : K) = u + ((1 + n + r : ℕ) : K) := by push_cast; ring
    rw [hadd]
    exact hu (1 + n + r) (by omega)
  have hu1 : (ascPochhammer K n).eval (u + 1) ≠ 0 := by
    refine ascPochhammer_eval_ne_zero_of_forall fun r hr ↦ ?_
    have hadd : u + 1 + (r : K) = u + ((1 + r : ℕ) : K) := by push_cast; ring
    rw [hadd]
    exact hu (1 + r) (by omega)
  have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hneg : (ascPochhammer K n).eval (-(n : K)) = (-1 : K) ^ n * (n ! : K) := by
    simpa using TauCeti.ascPochhammer_eval_neg_natCast (R := K) n n
  have hsq : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  rcases n with _ | m
  · simp [hu0]
  · have h2n_left : (ascPochhammer K (2 * (m + 1))).eval u =
        u * (ascPochhammer K (2 * m + 1)).eval (u + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, TauCeti.ascPochhammer_succ_eval_left]
    have h2n_split : (ascPochhammer K (m + 1)).eval (u + 1) *
        (ascPochhammer K (m + 1)).eval (u + 1 + (m + 1 : ℕ)) =
        (ascPochhammer K (2 * m + 1)).eval (u + 1) * (u + 2 * ((m + 1 : ℕ) : K)) := by
      have h1 : (ascPochhammer K (m + 1)).eval (u + 1) *
          (ascPochhammer K (m + 1)).eval (u + 1 + (m + 1 : ℕ)) =
          (ascPochhammer K (2 * (m + 1))).eval (u + 1) := by
        rw [← TauCeti.ascPochhammer_add_eval (u + 1) (m + 1) (m + 1),
          show (m + 1) + (m + 1) = 2 * (m + 1) by omega]
      rw [h1, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, ascPochhammer_succ_eval]
      have harg : u + 1 + ((2 * m + 1 : ℕ) : K) = u + 2 * ((m + 1 : ℕ) : K) := by
        push_cast; ring
      rw [harg]
    rw [hneg]
    calc (((-1 : K) ^ (m + 1) * ((m + 1)! : K)) * (-1 : K) ^ (m + 1) *
            (ascPochhammer K (2 * (m + 1))).eval u * (u + 2 * ((m + 1 : ℕ) : K))) /
          (((m + 1)! : K) * u * (ascPochhammer K (m + 1)).eval (u + 1 + (m + 1 : ℕ)) *
            (ascPochhammer K (m + 1)).eval (u + 1))
        = (((-1 : K) ^ (m + 1) * (-1 : K) ^ (m + 1)) * ((m + 1)! : K) *
            (u * (ascPochhammer K (2 * m + 1)).eval (u + 1)) *
            (u + 2 * ((m + 1 : ℕ) : K))) /
          (((m + 1)! : K) * u *
            ((ascPochhammer K (m + 1)).eval (u + 1) *
              (ascPochhammer K (m + 1)).eval (u + 1 + (m + 1 : ℕ)))) := by
          rw [h2n_left]; ring
      _ = (1 * ((m + 1)! : K) * u *
            ((ascPochhammer K (2 * m + 1)).eval (u + 1) * (u + 2 * ((m + 1 : ℕ) : K)))) /
          (((m + 1)! : K) * u *
            ((ascPochhammer K (2 * m + 1)).eval (u + 1) * (u + 2 * ((m + 1 : ℕ) : K)))) := by
          rw [hsq, h2n_split]; ring
      _ = 1 := by
          have hden : (((m + 1)! : K) * u *
              ((ascPochhammer K (2 * m + 1)).eval (u + 1) * (u + 2 * ((m + 1 : ℕ) : K)))) ≠ 0 := by
            rw [← h2n_split]
            exact mul_ne_zero (mul_ne_zero hnf hu0) (mul_ne_zero hu1 hun1)
          rw [one_mul, div_self hden]

private lemma hahn_offdiag_sum_zero {K : Type*} [Field K] [CharZero K]
    (N : ℕ) (hN : 1 ≤ N) (w : K)
    (hwN : (ascPochhammer K N).eval (w + N + 1) ≠ 0) :
    ∑ r ∈ range (N + 1),
      (w + 2 * (r : K)) *
        (((ascPochhammer K r).eval (-(N : K)) * (ascPochhammer K r).eval w) /
          ((r ! : K) * (ascPochhammer K r).eval (w + N + 1))) = 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  have hsplit :
      ∑ r ∈ range (M + 1 + 1),
        (w + 2 * (r : K)) *
          (((ascPochhammer K r).eval (-((M + 1 : ℕ) : K)) * (ascPochhammer K r).eval w) /
            ((r ! : K) * (ascPochhammer K r).eval (w + ((M + 1 : ℕ) : K) + 1))) =
      w * ∑ r ∈ range (M + 1 + 1),
          ((ascPochhammer K r).eval (-((M + 1 : ℕ) : K)) * (ascPochhammer K r).eval w) /
            ((r ! : K) * (ascPochhammer K r).eval (w + ((M + 1 : ℕ) : K) + 1)) +
        ∑ r ∈ range (M + 1 + 1),
          2 * (r : K) *
            (((ascPochhammer K r).eval (-((M + 1 : ℕ) : K)) * (ascPochhammer K r).eval w) /
              ((r ! : K) * (ascPochhammer K r).eval (w + ((M + 1 : ℕ) : K) + 1))) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ by ring
  have h1 :
      w * ∑ r ∈ range (M + 1 + 1),
          ((ascPochhammer K r).eval (-((M + 1 : ℕ) : K)) * (ascPochhammer K r).eval w) /
            ((r ! : K) * (ascPochhammer K r).eval (w + ((M + 1 : ℕ) : K) + 1)) =
        w * ((ascPochhammer K (M + 1)).eval ((M + 1 : ℕ) + 1 : K) /
          (ascPochhammer K (M + 1)).eval (w + ((M + 1 : ℕ) : K) + 1)) := by
    rw [chu_vandermonde_div (M + 1) w (w + ((M + 1 : ℕ) : K) + 1) hwN]
    congr 2
    ring
  have hwN_step : (ascPochhammer K (M + 1)).eval (w + ((M + 1 : ℕ) : K) + 1) =
      (w + ((M + 1 : ℕ) : K) + 1) * (ascPochhammer K M).eval (w + ((M + 1 : ℕ) : K) + 2) := by
    rw [TauCeti.ascPochhammer_succ_eval_left]
    ring_nf
  have hwN0 : w + ((M + 1 : ℕ) : K) + 1 ≠ 0 :=
    left_ne_zero_of_mul (hwN_step ▸ hwN)
  have hwN2 : (ascPochhammer K M).eval (w + ((M + 1 : ℕ) : K) + 2) ≠ 0 :=
    right_ne_zero_of_mul (hwN_step ▸ hwN)
  have h2 :
      ∑ r ∈ range (M + 1 + 1),
        2 * (r : K) *
          (((ascPochhammer K r).eval (-((M + 1 : ℕ) : K)) * (ascPochhammer K r).eval w) /
            ((r ! : K) * (ascPochhammer K r).eval (w + ((M + 1 : ℕ) : K) + 1))) =
      (-2 * ((M + 1 : ℕ) : K) * w / (w + ((M + 1 : ℕ) : K) + 1)) *
        ((ascPochhammer K M).eval ((M + 1 : ℕ) + 1 : K) /
          (ascPochhammer K M).eval (w + ((M + 1 : ℕ) : K) + 2)) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hcongr :
        ∑ s ∈ range (M + 1),
          2 * ((s + 1 : ℕ) : K) *
            (((ascPochhammer K (s + 1)).eval (-((M + 1 : ℕ) : K)) *
                (ascPochhammer K (s + 1)).eval w) /
              (((s + 1)! : K) * (ascPochhammer K (s + 1)).eval (w + ((M + 1 : ℕ) : K) + 1))) =
        (-2 * ((M + 1 : ℕ) : K) * w / (w + ((M + 1 : ℕ) : K) + 1)) *
          ∑ s ∈ range (M + 1),
            ((ascPochhammer K s).eval (-(M : K)) * (ascPochhammer K s).eval (w + 1)) /
              ((s ! : K) * (ascPochhammer K s).eval (w + ((M + 1 : ℕ) : K) + 2)) := by
      rw [mul_sum]
      refine sum_congr rfl fun s hs ↦ ?_
      have hs1_ne : (s + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
      have hsf_ne : (s ! : K) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
      have hfac : ((s + 1)! : K) = (s + 1 : K) * (s ! : K) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hneg_s : (ascPochhammer K (s + 1)).eval (-((M + 1 : ℕ) : K)) =
          -((M + 1 : ℕ) : K) * (ascPochhammer K s).eval (-(M : K)) := by
        rw [TauCeti.ascPochhammer_succ_eval_left]
        congr 2
        push_cast
        ring
      have hw_s : (ascPochhammer K (s + 1)).eval w = w * (ascPochhammer K s).eval (w + 1) :=
        TauCeti.ascPochhammer_succ_eval_left s w
      have hden_s : (ascPochhammer K (s + 1)).eval (w + ((M + 1 : ℕ) : K) + 1) =
          (w + ((M + 1 : ℕ) : K) + 1) *
            (ascPochhammer K s).eval (w + ((M + 1 : ℕ) : K) + 2) := by
        rw [TauCeti.ascPochhammer_succ_eval_left]
        congr 2
        ring
      have hds : (ascPochhammer K s).eval (w + ((M + 1 : ℕ) : K) + 2) ≠ 0 :=
        TauCeti.ascPochhammer_eval_ne_zero_of_le (Nat.lt_succ_iff.mp (mem_range.mp hs)) hwN2
      rw [hfac, hneg_s, hw_s, hden_s]
      push_cast
      field_simp [hs1_ne, hsf_ne, hwN0, hds]
    rw [hcongr, chu_vandermonde_div M (w + 1) (w + ((M + 1 : ℕ) : K) + 2) hwN2]
    congr 2
    ring
  have htop : (ascPochhammer K (M + 1)).eval ((M + 1 : ℕ) + 1 : K) =
      (ascPochhammer K M).eval ((M + 1 : ℕ) + 1 : K) * (2 * ((M + 1 : ℕ) : K)) := by
    rw [ascPochhammer_succ_eval]
    congr 1
    push_cast
    ring
  rw [hsplit, h1, h2, htop, hwN_step]
  field_simp [hwN0, hwN2]
  ring

/-- **Discrete balanced Pochhammer inversion identity** (Askey 1973; Fields–Ismail 1975):
over any field `K` of characteristic zero, if `u + i ≠ 0` for all `0 ≤ i ≤ 2 * n`, then the
discrete Hahn / balanced Pochhammer transform of any sequence `A` is inverted by its dual kernel. -/
theorem sum_discrete_hahn_inversion {K : Type*} [Field K] [CharZero K] (n : ℕ) {u : K}
    (hu : ∀ i ≤ 2 * n, u + (i : K) ≠ 0) (A : ℕ → K) :
    ∑ k ∈ range (n + 1),
      ((ascPochhammer K k).eval (-(n : K)) / (ascPochhammer K k).eval (u + 1 + n)) *
      (((u + 2 * (k : K)) * (ascPochhammer K k).eval u) / ((k ! : K) * u)) *
      ∑ j ∈ range (k + 1),
        ((ascPochhammer K j).eval (-(k : K)) * (ascPochhammer K j).eval (u + k)) /
          ((j ! : K) * (ascPochhammer K j).eval (u + 1)) * A j = A n := by
  have hu0 : u ≠ 0 := by simpa using hu 0 (Nat.zero_le _)
  let c : ℕ → K := fun k ↦
    ((ascPochhammer K k).eval (-(n : K)) / (ascPochhammer K k).eval (u + 1 + n)) *
      (((u + 2 * (k : K)) * (ascPochhammer K k).eval u) / ((k ! : K) * u))
  let d : ℕ → ℕ → K := fun k j ↦
    ((ascPochhammer K j).eval (-(k : K)) * (ascPochhammer K j).eval (u + k)) /
      ((j ! : K) * (ascPochhammer K j).eval (u + 1))
  have hinter :
      ∑ k ∈ range (n + 1), c k * ∑ j ∈ range (k + 1), d k j * A j =
        ∑ j ∈ range (n + 1), (∑ r ∈ range (n - j + 1), c (j + r) * d (j + r) j) * A j := by
    calc ∑ k ∈ range (n + 1), c k * ∑ j ∈ range (k + 1), d k j * A j
        = ∑ k ∈ Ico 0 (n + 1), ∑ j ∈ Ico 0 (k + 1), c k * (d k j * A j) := by
          simp_rw [range_eq_Ico, mul_sum]
      _ = ∑ j ∈ Ico 0 (n + 1), ∑ k ∈ Ico j (n + 1), c k * (d k j * A j) := by
          rw [← sum_Ico_Ico_comm]
      _ = ∑ j ∈ range (n + 1), (∑ r ∈ range (n - j + 1), c (j + r) * d (j + r) j) * A j := by
          rw [← range_eq_Ico]
          refine sum_congr rfl fun j hj ↦ ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
          rw [sum_Ico_eq_sum_range, show n + 1 - j = n - j + 1 by omega, sum_mul]
          refine sum_congr rfl fun r _ ↦ by ring
  change ∑ k ∈ range (n + 1), c k * ∑ j ∈ range (k + 1), d k j * A j = A n
  rw [hinter]
  have hM : ∀ j ∈ range (n + 1),
      ∑ r ∈ range (n - j + 1), c (j + r) * d (j + r) j = if j = n then 1 else 0 := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    set N : ℕ := n - j
    set w : K := u + 2 * (j : K)
    have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hun1j : (ascPochhammer K j).eval (u + 1 + n) ≠ 0 := by
      refine ascPochhammer_eval_ne_zero_of_forall fun s hs ↦ ?_
      have hadd : u + 1 + (n : K) + (s : K) = u + ((1 + n + s : ℕ) : K) := by push_cast; ring
      rw [hadd]
      exact hu (1 + n + s) (by omega)
    have hu1j : (ascPochhammer K j).eval (u + 1) ≠ 0 := by
      refine ascPochhammer_eval_ne_zero_of_forall fun s hs ↦ ?_
      have hadd : u + 1 + (s : K) = u + ((1 + s : ℕ) : K) := by push_cast; ring
      rw [hadd]
      exact hu (1 + s) (by omega)
    have hterm : ∀ r ∈ range (N + 1),
        c (j + r) * d (j + r) j =
          (((ascPochhammer K j).eval (-(n : K)) * (-1 : K) ^ j *
              (ascPochhammer K (2 * j)).eval u) /
            ((j ! : K) * u * (ascPochhammer K j).eval (u + 1 + n) *
              (ascPochhammer K j).eval (u + 1))) *
            ((w + 2 * (r : K)) *
              (((ascPochhammer K r).eval (-(N : K)) * (ascPochhammer K r).eval w) /
                ((r ! : K) * (ascPochhammer K r).eval (w + N + 1)))) := by
      intro r hr
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hrf : (r ! : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hjrf : ((j + r)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (j + r).factorial_ne_zero
      have hneg_nr : (ascPochhammer K (j + r)).eval (-(n : K)) =
          (ascPochhammer K j).eval (-(n : K)) * (ascPochhammer K r).eval (-(N : K)) := by
        rw [TauCeti.ascPochhammer_add_eval]
        congr 2
        rw [Nat.cast_sub hjn]
        ring
      have hu_prod : (ascPochhammer K (j + r)).eval u *
          (ascPochhammer K j).eval (u + ((j + r : ℕ) : K)) =
          (ascPochhammer K (2 * j)).eval u * (ascPochhammer K r).eval w := by
        calc (ascPochhammer K (j + r)).eval u * (ascPochhammer K j).eval (u + ((j + r : ℕ) : K))
            = (ascPochhammer K (j + r + j)).eval u :=
              (TauCeti.ascPochhammer_add_eval u (j + r) j).symm
          _ = (ascPochhammer K (2 * j + r)).eval u := by rw [show j + r + j = 2 * j + r by omega]
          _ = (ascPochhammer K (2 * j)).eval u * (ascPochhammer K r).eval w := by
              rw [TauCeti.ascPochhammer_add_eval u (2 * j) r]
              congr 2
              dsimp only [w]
              push_cast
              ring
      have hden_split : (ascPochhammer K (j + r)).eval (u + 1 + n) =
          (ascPochhammer K j).eval (u + 1 + n) * (ascPochhammer K r).eval (w + N + 1) := by
        rw [TauCeti.ascPochhammer_add_eval]
        congr 2
        have hNcast : (N : K) = (n : K) - (j : K) := Nat.cast_sub hjn
        dsimp only [w]
        rw [hNcast]
        ring
      have hneg_jr : (ascPochhammer K j).eval (-((j + r : ℕ) : K)) =
          (-1 : K) ^ j * (j ! : K) * ((j + r).choose j : K) :=
        TauCeti.ascPochhammer_eval_neg_natCast (j + r) j
      have hchoose : ((j + r).choose j : K) * (j ! : K) * (r ! : K) = ((j + r)! : K) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (show j ≤ j + r by omega)
        rw [Nat.add_sub_cancel_left] at hnat
        exact_mod_cast hnat
      have hwNr : (ascPochhammer K r).eval (w + N + 1) ≠ 0 := by
        refine ascPochhammer_eval_ne_zero_of_forall fun s hs ↦ ?_
        have hNcast : (N : K) = (n : K) - (j : K) := Nat.cast_sub hjn
        have hadd : w + (N : K) + 1 + (s : K) = u + ((n + j + 1 + s : ℕ) : K) := by
          dsimp only [w]; rw [hNcast]; push_cast; ring
        rw [hadd]
        exact hu (n + j + 1 + s) (by omega)
      dsimp only [c, d]
      rw [hneg_nr, hden_split, hneg_jr]
      have hcomb : (ascPochhammer K (j + r)).eval u * (ascPochhammer K j).eval (u + (j + r : ℕ)) =
          (ascPochhammer K (2 * j)).eval u * (ascPochhammer K r).eval w := by
        simpa [Nat.cast_add] using hu_prod
      have hadd2 : u + 2 * ((j + r : ℕ) : K) = w + 2 * (r : K) := by
        dsimp only [w]; push_cast; ring
      rw [hadd2]
      calc (((ascPochhammer K j).eval (-(n : K)) * (ascPochhammer K r).eval (-(N : K))) /
              ((ascPochhammer K j).eval (u + 1 + n) * (ascPochhammer K r).eval (w + N + 1))) *
            (((w + 2 * (r : K)) * (ascPochhammer K (j + r)).eval u) / (((j + r)! : K) * u)) *
            (((-1 : K) ^ j * (j ! : K) * ((j + r).choose j : K) *
                (ascPochhammer K j).eval (u + ((j + r : ℕ) : K))) /
              ((j ! : K) * (ascPochhammer K j).eval (u + 1)))
          = ((ascPochhammer K j).eval (-(n : K)) * (-1 : K) ^ j *
              ((ascPochhammer K (j + r)).eval u * (ascPochhammer K j).eval (u + (j + r : ℕ))) *
              (w + 2 * (r : K)) * (ascPochhammer K r).eval (-(N : K)) *
              ((j + r).choose j : K) * (j ! : K)) /
            ((j ! : K) * u * (ascPochhammer K j).eval (u + 1 + n) *
              (ascPochhammer K j).eval (u + 1) * ((j + r)! : K) *
              (ascPochhammer K r).eval (w + N + 1)) := by
            push_cast; ring
        _ = ((ascPochhammer K j).eval (-(n : K)) * (-1 : K) ^ j *
              ((ascPochhammer K (2 * j)).eval u * (ascPochhammer K r).eval w) *
              (w + 2 * (r : K)) * (ascPochhammer K r).eval (-(N : K)) *
              ((j + r).choose j : K) * (j ! : K)) /
            ((j ! : K) * u * (ascPochhammer K j).eval (u + 1 + n) *
              (ascPochhammer K j).eval (u + 1) *
              (((j + r).choose j : K) * (j ! : K) * (r ! : K)) *
              (ascPochhammer K r).eval (w + N + 1)) := by
            rw [hcomb, hchoose]
        _ = _ := by
            have hch_ne : ((j + r).choose j : K) ≠ 0 := by
              exact_mod_cast (Nat.choose_pos (show j ≤ j + r by omega)).ne'
            field_simp [hjf, hu0, hun1j, hu1j, hrf, hwNr, hch_ne]
    rw [sum_congr rfl hterm, ← mul_sum]
    split_ifs with hjn_eq
    · dsimp only [N, w]
      rw [hjn_eq]
      simp only [Nat.sub_self, zero_add, range_one, sum_singleton, Nat.cast_zero, mul_zero,
        add_zero, ascPochhammer_zero, eval_one, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one]
      rw [div_mul_eq_mul_div]
      exact hahn_diag_cancel n hu
    · have hN : 1 ≤ N := by omega
      have hwN : (ascPochhammer K N).eval (w + N + 1) ≠ 0 := by
        refine ascPochhammer_eval_ne_zero_of_forall fun s hs ↦ ?_
        have hNcast : (N : K) = (n : K) - (j : K) := Nat.cast_sub hjn
        have hadd : w + (N : K) + 1 + (s : K) = u + ((n + j + 1 + s : ℕ) : K) := by
          dsimp only [w]; rw [hNcast]; push_cast; ring
        rw [hadd]
        exact hu (n + j + 1 + s) (by omega)
      rw [hahn_offdiag_sum_zero N hN w hwN, mul_zero]
  have hsum : ∑ j ∈ range (n + 1), (∑ r ∈ range (n - j + 1), c (j + r) * d (j + r) j) * A j =
      ∑ j ∈ range (n + 1), (if j = n then 1 else 0) * A j :=
    sum_congr rfl fun j hj ↦ by rw [hM j hj]
  rw [hsum]
  simp

/-! ### 2. Askey–Gasper–Wendland Coefficients and Bounds -/

/-- Explicit positive expansion coefficient `c_{m,k}` in the Askey–Fields–Ismail squared-Bessel
series representation of `₁F₂(m + 2; (3m + 6)/2, (3m + 7)/2; -t²)`. -/
def askeyWendlandCoeff (m k : ℕ) : ℝ :=
  ((2 * (m : ℝ) + 2 * (k : ℝ) + 3) / (2 * (m : ℝ) + 3)) *
    (((ascPochhammer ℝ k).eval (2 * (m : ℝ) + 3) * (ascPochhammer ℝ k).eval ((m : ℝ) + 2)) /
      ((k ! : ℝ) * (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2))) *
    (((ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) * (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2)) /
      ((ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) *
        (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2) *
        (ascPochhammer ℝ (2 * k)).eval (2 * (m : ℝ) + 4)))

/-- Defining formula for `PaperLib.Real.askeyWendlandCoeff`. -/
theorem askeyWendlandCoeff_def (m k : ℕ) :
    askeyWendlandCoeff m k =
      ((2 * (m : ℝ) + 2 * (k : ℝ) + 3) / (2 * (m : ℝ) + 3)) *
        (((ascPochhammer ℝ k).eval (2 * (m : ℝ) + 3) *
            (ascPochhammer ℝ k).eval ((m : ℝ) + 2)) /
          ((k ! : ℝ) * (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2))) *
        (((ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) *
            (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2)) /
          ((ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) *
            (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2) *
            (ascPochhammer ℝ (2 * k)).eval (2 * (m : ℝ) + 4))) := by
  rfl

private lemma ascPochhammer_eval_nonneg_of_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    positivity

private lemma ascPochhammer_eval_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    (ascPochhammer ℝ k).eval a ≤ (ascPochhammer ℝ k).eval b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have ha_nn : 0 ≤ (ascPochhammer ℝ k).eval a := ascPochhammer_eval_nonneg_of_nonneg ha k
    exact mul_le_mul ih (by linarith) (by positivity) (ha_nn.trans ih)

private lemma one_le_ascPochhammer_eval {a : ℝ} (ha : 1 ≤ a) (k : ℕ) :
    1 ≤ (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    have h1 : 1 ≤ a + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (ascPochhammer ℝ k).eval a * (a + (k : ℝ)) := mul_le_mul ih h1 zero_le_one (by positivity)

private lemma one_add_nat_le_two_pow (k : ℕ) : 1 + (k : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

/-- Every expansion coefficient `askeyWendlandCoeff m k` is strictly positive. -/
theorem askeyWendlandCoeff_pos (m k : ℕ) : 0 < askeyWendlandCoeff m k := by
  rw [askeyWendlandCoeff_def]
  have h1 : 0 < (ascPochhammer ℝ k).eval (2 * (m : ℝ) + 3) :=
    ascPochhammer_pos k _ (by positivity)
  have h2 : 0 < (ascPochhammer ℝ k).eval ((m : ℝ) + 2) :=
    ascPochhammer_pos k _ (by positivity)
  have h3 : 0 < (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2) :=
    ascPochhammer_pos k _ (by positivity)
  have h4 : 0 < (ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) :=
    ascPochhammer_pos k _ (by positivity)
  have h5 : 0 < (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2) :=
    ascPochhammer_pos k _ (by positivity)
  have h6 : 0 < (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) :=
    ascPochhammer_pos k _ (by positivity)
  have h7 : 0 < (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2) :=
    ascPochhammer_pos k _ (by positivity)
  have h8 : 0 < (ascPochhammer ℝ (2 * k)).eval (2 * (m : ℝ) + 4) :=
    ascPochhammer_pos (2 * k) _ (by positivity)
  positivity

/-- Exponential factorial upper bound `askeyWendlandCoeff m k ≤ 2 ^ k / k!`. -/
theorem askeyWendlandCoeff_le (m k : ℕ) : askeyWendlandCoeff m k ≤ (2 : ℝ) ^ k / (k ! : ℝ) := by
  rw [askeyWendlandCoeff_def]
  have hfac : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have h2m3 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hp1 : (ascPochhammer ℝ k).eval ((m : ℝ) + 2) ≤
      (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2) :=
    ascPochhammer_eval_mono (by linarith) (by linarith) k
  have hp2 : (ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) ≤
      (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) :=
    ascPochhammer_eval_mono (by linarith) (by linarith) k
  have hp3 : (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2) ≤
      (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2) :=
    ascPochhammer_eval_mono (by linarith) (by linarith) k
  have hp4_le : (ascPochhammer ℝ k).eval (2 * (m : ℝ) + 3) ≤
      (ascPochhammer ℝ k).eval (2 * (m : ℝ) + 4) :=
    ascPochhammer_eval_mono (by linarith) (by linarith) k
  have hp4_tail : 1 ≤ (ascPochhammer ℝ k).eval (2 * (m : ℝ) + 4 + (k : ℝ)) :=
    one_le_ascPochhammer_eval (by linarith [Nat.cast_nonneg (α := ℝ) k]) k
  have hp4 : (ascPochhammer ℝ k).eval (2 * (m : ℝ) + 3) ≤
      (ascPochhammer ℝ (2 * k)).eval (2 * (m : ℝ) + 4) := by
    rw [show 2 * k = k + k by omega, TauCeti.ascPochhammer_add_eval]
    calc (ascPochhammer ℝ k).eval (2 * (m : ℝ) + 3)
        ≤ (ascPochhammer ℝ k).eval (2 * (m : ℝ) + 4) * 1 := by linarith
      _ ≤ (ascPochhammer ℝ k).eval (2 * (m : ℝ) + 4) *
            (ascPochhammer ℝ k).eval (2 * (m : ℝ) + 4 + (k : ℝ)) := by
          have := ascPochhammer_pos k (2 * (m : ℝ) + 4) (by positivity)
          gcongr
  have hlin : (2 * (m : ℝ) + 2 * (k : ℝ) + 3) / (2 * (m : ℝ) + 3) ≤ (2 : ℝ) ^ k := by
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiv : (2 * (m : ℝ) + 2 * (k : ℝ) + 3) / (2 * (m : ℝ) + 3) ≤ 1 + (k : ℝ) := by
      rw [div_le_iff₀ h2m3]
      nlinarith
    exact hdiv.trans (one_add_nat_le_two_pow k)
  have hpos_m52 : 0 < (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2) :=
    ascPochhammer_pos k _ (by positivity)
  have hpos_3m6 : 0 < (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) :=
    ascPochhammer_pos k _ (by positivity)
  have hpos_3m7 : 0 < (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2) :=
    ascPochhammer_pos k _ (by positivity)
  have hpos_2m4 : 0 < (ascPochhammer ℝ (2 * k)).eval (2 * (m : ℝ) + 4) :=
    ascPochhammer_pos (2 * k) _ (by positivity)
  have hpos_2m3 : 0 ≤ (ascPochhammer ℝ k).eval (2 * (m : ℝ) + 3) :=
    (ascPochhammer_pos k _ (by positivity)).le
  have hpos_m2 : 0 ≤ (ascPochhammer ℝ k).eval ((m : ℝ) + 2) :=
    (ascPochhammer_pos k _ (by positivity)).le
  have hpos_m21 : 0 ≤ (ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) :=
    (ascPochhammer_pos k _ (by positivity)).le
  have hpos_m12 : 0 ≤ (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2) :=
    (ascPochhammer_pos k _ (by positivity)).le
  have hprod_le :
      (2 * (m : ℝ) + 2 * (k : ℝ) + 3) / (2 * (m : ℝ) + 3) *
        ((ascPochhammer ℝ k).eval ((m : ℝ) + 2) / (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2)) *
        ((ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) /
          (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2)) *
        ((ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2) /
          (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2)) *
        ((ascPochhammer ℝ k).eval (2 * (m : ℝ) + 3) /
          (ascPochhammer ℝ (2 * k)).eval (2 * (m : ℝ) + 4)) *
        (k ! : ℝ)⁻¹ ≤ (2 : ℝ) ^ k / (k ! : ℝ) := by
    have h1 : (ascPochhammer ℝ k).eval ((m : ℝ) + 2) /
        (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2) ≤ 1 := (div_le_one hpos_m52).mpr hp1
    have h2 : (ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) /
        (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) ≤ 1 := (div_le_one hpos_3m6).mpr hp2
    have h3 : (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2) /
        (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2) ≤ 1 := (div_le_one hpos_3m7).mpr hp3
    have h4 : (ascPochhammer ℝ k).eval (2 * (m : ℝ) + 3) /
        (ascPochhammer ℝ (2 * k)).eval (2 * (m : ℝ) + 4) ≤ 1 := (div_le_one hpos_2m4).mpr hp4
    calc _ ≤ (2 : ℝ) ^ k * 1 * 1 * 1 * 1 * (k ! : ℝ)⁻¹ := by
          gcongr
      _ = (2 : ℝ) ^ k / (k ! : ℝ) := by ring
  calc ((2 * (m : ℝ) + 2 * (k : ℝ) + 3) / (2 * (m : ℝ) + 3)) *
        (((ascPochhammer ℝ k).eval (2 * (m : ℝ) + 3) * (ascPochhammer ℝ k).eval ((m : ℝ) + 2)) /
          ((k ! : ℝ) * (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2))) *
        (((ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) *
            (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2)) /
          ((ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) *
            (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2) *
            (ascPochhammer ℝ (2 * k)).eval (2 * (m : ℝ) + 4)))
      = (2 * (m : ℝ) + 2 * (k : ℝ) + 3) / (2 * (m : ℝ) + 3) *
          ((ascPochhammer ℝ k).eval ((m : ℝ) + 2) / (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2)) *
          ((ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) /
            (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2)) *
          ((ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2) /
            (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2)) *
          ((ascPochhammer ℝ k).eval (2 * (m : ℝ) + 3) /
            (ascPochhammer ℝ (2 * k)).eval (2 * (m : ℝ) + 4)) *
          (k ! : ℝ)⁻¹ := by ring
    _ ≤ (2 : ℝ) ^ k / (k ! : ℝ) := hprod_le

/-! ### 3. Bessel-Square Series Identity and `₁F₂` Nonnegativity -/

/-- Legendre-duplicated Cauchy-product series representation for the square of the regularized
`₀F₁` Bessel function:
`∑' j, ((m + k + 2)_j / (j! * (m + k + 5/2)_j * (2m + 2k + 4)_j)) * (-t²)ʲ =`
`Γ(m + k + 5/2)² * (Re(₀F̃₁(; m + k + 5/2; -t²/4)))²`. -/
theorem hasSum_regularizedHGFun_zero_singleton_sq (m k : ℕ) (t : ℝ) :
    HasSum
      (fun j : ℕ ↦
        ((ascPochhammer ℝ j).eval ((m : ℝ) + k + 2) /
          ((j ! : ℝ) * (ascPochhammer ℝ j).eval ((m : ℝ) + k + 5 / 2) *
            (ascPochhammer ℝ j).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4))) * (-(t ^ 2)) ^ j)
      (_root_.Real.Gamma ((m : ℝ) + k + 5 / 2) ^ 2 *
        (Complex.regularizedHGFun 0 {(((m : ℝ) + k + 5 / 2 : ℝ) : ℂ)}
          ((-(t ^ 2) / 4 : ℝ) : ℂ)).re ^ 2) := by
  set s : ℝ := (m : ℝ) + k + 2
  set α : ℝ := (m : ℝ) + k + 5 / 2
  have hα_eq : α = s + 1 / 2 := by dsimp only [α, s]; ring
  have h2s_eq : 2 * s = 2 * (m : ℝ) + 2 * (k : ℝ) + 4 := by dsimp only [s]; ring
  have hmul :=
    (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re_mul α α (-(t ^ 2) / 4)).mul_left
      (_root_.Real.Gamma α ^ 2)
  have hrhs : _root_.Real.Gamma α ^ 2 *
      ((Complex.regularizedHGFun 0 {(α : ℂ)} ((-(t ^ 2) / 4 : ℝ) : ℂ)).re *
        (Complex.regularizedHGFun 0 {(α : ℂ)} ((-(t ^ 2) / 4 : ℝ) : ℂ)).re) =
      _root_.Real.Gamma α ^ 2 *
        (Complex.regularizedHGFun 0 {(α : ℂ)} ((-(t ^ 2) / 4 : ℝ) : ℂ)).re ^ 2 := by
    rw [← sq]
  rw [hrhs] at hmul
  refine hmul.congr_fun fun j ↦ ?_
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hαj_pos : 0 < α + (j : ℝ) := by positivity
  have hΓα : _root_.Real.Gamma α ≠ 0 := (_root_.Real.Gamma_pos_of_pos hα_pos).ne'
  have hΓαj : _root_.Real.Gamma (α + j) ≠ 0 := (_root_.Real.Gamma_pos_of_pos hαj_pos).ne'
  have hpα : (ascPochhammer ℝ j).eval α ≠ 0 := (ascPochhammer_pos j α hα_pos).ne'
  have hp2s : (ascPochhammer ℝ j).eval (2 * s) ≠ 0 :=
    (ascPochhammer_pos j (2 * s) (by dsimp only [s]; positivity)).ne'
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hΓ_rel : _root_.Real.Gamma (α + j) = (ascPochhammer ℝ j).eval α * _root_.Real.Gamma α := by
    have hinv := _root_.Real.inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add α j
    field_simp [hΓα, hΓαj] at hinv ⊢
    linarith
  have hdup : (ascPochhammer ℝ j).eval (2 * s) * (ascPochhammer ℝ j).eval (2 * s + j) =
      (4 : ℝ) ^ j * (ascPochhammer ℝ j).eval s * (ascPochhammer ℝ j).eval α := by
    rw [← TauCeti.ascPochhammer_add_eval (2 * s) j j, ← Nat.two_mul,
      TauCeti.ascPochhammer_eval_two_mul, ← hα_eq]
  have harg : α + α + (j : ℝ) - 1 = 2 * s + (j : ℝ) := by dsimp only [α, s]; ring
  have hpow : (-(t ^ 2) / 4) ^ j = (-(t ^ 2)) ^ j / (4 : ℝ) ^ j := div_pow (-(t ^ 2)) 4 j
  rw [harg, hΓ_rel, hpow, ← h2s_eq]
  have h4j : (4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  set p2sj := (ascPochhammer ℝ j).eval (2 * s + j)
  set p2s := (ascPochhammer ℝ j).eval (2 * s)
  set pα := (ascPochhammer ℝ j).eval α
  set ps := (ascPochhammer ℝ j).eval s
  symm
  calc _root_.Real.Gamma α ^ 2 *
        (p2sj / ((j ! : ℝ) * (pα * _root_.Real.Gamma α) * (pα * _root_.Real.Gamma α)) *
          ((-(t ^ 2)) ^ j / (4 : ℝ) ^ j))
      = (p2s * p2sj) *
          ((-(t ^ 2)) ^ j / ((j ! : ℝ) * pα ^ 2 * p2s * (4 : ℝ) ^ j)) *
          (_root_.Real.Gamma α ^ 2 / _root_.Real.Gamma α ^ 2) := by
        field_simp [hjf, hpα, hp2s, h4j, hΓα]
    _ = ((4 : ℝ) ^ j * ps * pα) *
          ((-(t ^ 2)) ^ j / ((j ! : ℝ) * pα ^ 2 * p2s * (4 : ℝ) ^ j)) * 1 := by
        rw [hdup, div_self (pow_ne_zero 2 hΓα)]
    _ = (ps / ((j ! : ℝ) * pα * p2s)) * (-(t ^ 2)) ^ j := by
        field_simp [hjf, hpα, hp2s, h4j]

private def askeyDoubleTerm (m : ℕ) (t : ℝ) (p : ℕ × ℕ) : ℝ :=
  (-1 : ℝ) ^ p.1 * askeyWendlandCoeff m p.1 *
    ((ascPochhammer ℝ p.2).eval ((m : ℝ) + p.1 + 2) /
      ((p.2 ! : ℝ) * (ascPochhammer ℝ p.2).eval ((m : ℝ) + p.1 + 5 / 2) *
        (ascPochhammer ℝ p.2).eval (2 * (m : ℝ) + 2 * (p.1 : ℝ) + 4))) *
    (-(t ^ 2)) ^ (p.1 + p.2)

private lemma summable_askeyDoubleTerm (m : ℕ) (t : ℝ) : Summable (askeyDoubleTerm m t) := by
  have h1 : Summable fun k : ℕ ↦ (2 * t ^ 2) ^ k / (k ! : ℝ) :=
    _root_.Real.summable_pow_div_factorial (2 * t ^ 2)
  have h2 : Summable fun j : ℕ ↦ (t ^ 2) ^ j / (j ! : ℝ) :=
    _root_.Real.summable_pow_div_factorial (t ^ 2)
  have hprod : Summable fun p : ℕ × ℕ ↦
      ((2 * t ^ 2) ^ p.1 / (p.1 ! : ℝ)) * ((t ^ 2) ^ p.2 / (p.2 ! : ℝ)) :=
    h1.mul_of_nonneg h2 (fun k ↦ by positivity) (fun j ↦ by positivity)
  refine hprod.of_norm_bounded fun ⟨k, j⟩ ↦ ?_
  rw [askeyDoubleTerm, norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos (askeyWendlandCoeff_pos m k), abs_pow, abs_neg,
    abs_of_nonneg (sq_nonneg t)]
  have hm2 : (ascPochhammer ℝ j).eval ((m : ℝ) + k + 2) ≤
      (ascPochhammer ℝ j).eval ((m : ℝ) + k + 5 / 2) :=
    ascPochhammer_eval_mono (by positivity) (by linarith) j
  have hm52_pos : 0 < (ascPochhammer ℝ j).eval ((m : ℝ) + k + 5 / 2) :=
    ascPochhammer_pos j _ (by positivity)
  have h2m4_ge : 1 ≤ (ascPochhammer ℝ j).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact one_le_ascPochhammer_eval (by linarith) j
  have hm2_nn : 0 ≤ (ascPochhammer ℝ j).eval ((m : ℝ) + k + 2) :=
    (ascPochhammer_pos j _ (by positivity)).le
  have hfrac_le :
      |(ascPochhammer ℝ j).eval ((m : ℝ) + k + 2) /
        ((j ! : ℝ) * (ascPochhammer ℝ j).eval ((m : ℝ) + k + 5 / 2) *
          (ascPochhammer ℝ j).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4))| ≤ (j ! : ℝ)⁻¹ := by
    rw [abs_of_nonneg (by positivity)]
    have h1_le : (ascPochhammer ℝ j).eval ((m : ℝ) + k + 2) /
        (ascPochhammer ℝ j).eval ((m : ℝ) + k + 5 / 2) ≤ 1 :=
      (div_le_one hm52_pos).mpr hm2
    have h2_le : ((ascPochhammer ℝ j).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ h2m4_ge
    calc (ascPochhammer ℝ j).eval ((m : ℝ) + k + 2) /
          ((j ! : ℝ) * (ascPochhammer ℝ j).eval ((m : ℝ) + k + 5 / 2) *
            (ascPochhammer ℝ j).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4))
        = ((ascPochhammer ℝ j).eval ((m : ℝ) + k + 2) /
              (ascPochhammer ℝ j).eval ((m : ℝ) + k + 5 / 2)) *
            ((ascPochhammer ℝ j).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4))⁻¹ * (j ! : ℝ)⁻¹ := by ring
      _ ≤ 1 * 1 * (j ! : ℝ)⁻¹ := by gcongr
      _ = (j ! : ℝ)⁻¹ := by ring
  have hc_le := askeyWendlandCoeff_le m k
  have hc_nn := (askeyWendlandCoeff_pos m k).le
  calc askeyWendlandCoeff m k *
        |(ascPochhammer ℝ j).eval ((m : ℝ) + k + 2) /
          ((j ! : ℝ) * (ascPochhammer ℝ j).eval ((m : ℝ) + k + 5 / 2) *
            (ascPochhammer ℝ j).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4))| *
        (t ^ 2) ^ (k + j)
      ≤ ((2 : ℝ) ^ k / (k ! : ℝ)) * (j ! : ℝ)⁻¹ * (t ^ 2) ^ (k + j) := by
        gcongr
    _ = ((2 * t ^ 2) ^ k / (k ! : ℝ)) * ((t ^ 2) ^ j / (j ! : ℝ)) := by
        rw [pow_add, mul_pow]
        ring

private lemma wendland_diag_sum_eq (m n : ℕ) (t : ℝ) :
    ∑ k ∈ range (n + 1), askeyDoubleTerm m t (k, n - k) =
      ((ascPochhammer ℝ n).eval ((m : ℝ) + 2) /
        ((ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 6) / 2) *
          (ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 7) / 2) * (n ! : ℝ))) *
        (-(t ^ 2)) ^ n := by
  let u : ℝ := 2 * (m : ℝ) + 3
  have hu : ∀ i ≤ 2 * n, u + (i : ℝ) ≠ 0 := fun i _ ↦ by
    dsimp only [u]; positivity
  let A : ℕ → ℝ := fun j ↦
    ((ascPochhammer ℝ j).eval ((m : ℝ) + 5 / 2) * (ascPochhammer ℝ j).eval (2 * (m : ℝ) + 4)) /
      ((ascPochhammer ℝ j).eval ((3 * (m : ℝ) + 6) / 2) *
        (ascPochhammer ℝ j).eval ((3 * (m : ℝ) + 7) / 2))
  have hinner : ∀ k ≤ n,
      ∑ j ∈ range (k + 1),
        ((ascPochhammer ℝ j).eval (-(k : ℝ)) * (ascPochhammer ℝ j).eval (u + k)) /
          ((j ! : ℝ) * (ascPochhammer ℝ j).eval (u + 1)) * A j =
        ((ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) *
            (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2)) /
          ((ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) *
            (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2)) := by
    intro k _
    have hE_pos : 0 < (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) :=
      ascPochhammer_pos k _ (by positivity)
    have h3m7_pos : 0 < (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2) :=
      ascPochhammer_pos k _ (by positivity)
    have hEAB_eq : (3 * (m : ℝ) + 6) / 2 - (2 * (m : ℝ) + 3 + (k : ℝ)) - ((m : ℝ) + 5 / 2) =
        -((3 * (m : ℝ) + 7) / 2) - (k : ℝ) + 1 := by ring
    have hEAB_refl : (ascPochhammer ℝ k).eval
        ((3 * (m : ℝ) + 6) / 2 - (2 * (m : ℝ) + 3 + (k : ℝ)) - ((m : ℝ) + 5 / 2)) =
        (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2) := by
      rw [hEAB_eq, TauCeti.ascPochhammer_eval_neg_sub_add_one]
    have hEAB_ne : (ascPochhammer ℝ k).eval
        ((3 * (m : ℝ) + 6) / 2 - (2 * (m : ℝ) + 3 + (k : ℝ)) - ((m : ℝ) + 5 / 2)) ≠ 0 := by
      rw [hEAB_refl]
      exact mul_ne_zero (pow_ne_zero k (by norm_num)) h3m7_pos.ne'
    have hps := terminatingGeneralized_pfaffSaalschutz k (2 * (m : ℝ) + 3 + (k : ℝ))
      ((m : ℝ) + 5 / 2) ((3 * (m : ℝ) + 6) / 2) hE_pos.ne' hEAB_ne
    have hLHS :
        ∑ j ∈ range (k + 1),
          ((ascPochhammer ℝ j).eval (-(k : ℝ)) * (ascPochhammer ℝ j).eval (u + k)) /
            ((j ! : ℝ) * (ascPochhammer ℝ j).eval (u + 1)) * A j =
          terminatingGeneralized k ![-(k : ℝ), 2 * (m : ℝ) + 3 + k, (m : ℝ) + 5 / 2]
            ![(3 * (m : ℝ) + 6) / 2,
              1 + (2 * (m : ℝ) + 3 + k) + ((m : ℝ) + 5 / 2) - (3 * (m : ℝ) + 6) / 2 - k] 1 := by
      rw [terminatingGeneralized_def]
      refine sum_congr rfl fun j _ ↦ ?_
      have hu1_eq : u + 1 = 2 * (m : ℝ) + 4 := by dsimp only [u]; ring
      have hu1_pos : 0 < (ascPochhammer ℝ j).eval (2 * (m : ℝ) + 4) :=
        ascPochhammer_pos j _ (by positivity)
      have harg2 : 1 + (2 * (m : ℝ) + 3 + (k : ℝ)) + ((m : ℝ) + 5 / 2) -
          (3 * (m : ℝ) + 6) / 2 - (k : ℝ) = (3 * (m : ℝ) + 7) / 2 := by ring
      rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
      rw [hu1_eq]
      dsimp only [A]
      have h2m3k : u + (k : ℝ) = 2 * (m : ℝ) + 3 + (k : ℝ) := rfl
      rw [h2m3k]
      have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have h36 : (ascPochhammer ℝ j).eval ((3 * (m : ℝ) + 6) / 2) ≠ 0 :=
        (ascPochhammer_pos j _ (by positivity)).ne'
      have h37 : (ascPochhammer ℝ j).eval ((3 * (m : ℝ) + 7) / 2) ≠ 0 :=
        (ascPochhammer_pos j _ (by positivity)).ne'
      rw [harg2]
      set p52 := (ascPochhammer ℝ j).eval ((m : ℝ) + 5 / 2)
      set p36 := (ascPochhammer ℝ j).eval ((3 * (m : ℝ) + 6) / 2)
      set p37 := (ascPochhammer ℝ j).eval ((3 * (m : ℝ) + 7) / 2)
      set p24 := (ascPochhammer ℝ j).eval (2 * (m : ℝ) + 4)
      field_simp [hjf, hu1_pos.ne', h36, h37]
    rw [hLHS, hps, hEAB_refl]
    have hEA_eq : (3 * (m : ℝ) + 6) / 2 - (2 * (m : ℝ) + 3 + (k : ℝ)) =
        -((m : ℝ) / 2 + 1) - (k : ℝ) + 1 := by ring
    have hEA_refl : (ascPochhammer ℝ k).eval
        ((3 * (m : ℝ) + 6) / 2 - (2 * (m : ℝ) + 3 + (k : ℝ))) =
        (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) := by
      rw [hEA_eq, TauCeti.ascPochhammer_eval_neg_sub_add_one]
    have hEB_eq : (3 * (m : ℝ) + 6) / 2 - ((m : ℝ) + 5 / 2) = ((m : ℝ) + 1) / 2 := by ring
    rw [hEA_refl, hEB_eq]
    have hsign : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    set pm21 := (ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1)
    set pm12 := (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2)
    set p36 := (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2)
    set p37 := (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2)
    field_simp [hsign, hE_pos.ne', h3m7_pos.ne']
  have hinv := sum_discrete_hahn_inversion n hu A
  have hinv_rw :
      ∑ k ∈ range (n + 1),
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) / (ascPochhammer ℝ k).eval (u + 1 + n)) *
        (((u + 2 * (k : ℝ)) * (ascPochhammer ℝ k).eval u) / ((k ! : ℝ) * u)) *
        (((ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) *
            (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2)) /
          ((ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) *
            (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2))) = A n := by
    rw [← hinv]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [hinner k (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  have hm2_n_pos : 0 < (ascPochhammer ℝ n).eval ((m : ℝ) + 2) :=
    ascPochhammer_pos n _ (by positivity)
  have hm52_n_pos : 0 < (ascPochhammer ℝ n).eval ((m : ℝ) + 5 / 2) :=
    ascPochhammer_pos n _ (by positivity)
  have h2m4_n_pos : 0 < (ascPochhammer ℝ n).eval (2 * (m : ℝ) + 4) :=
    ascPochhammer_pos n _ (by positivity)
  have hnf_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hscale := congrArg
    (· * ((ascPochhammer ℝ n).eval ((m : ℝ) + 2) /
        ((n ! : ℝ) * (ascPochhammer ℝ n).eval ((m : ℝ) + 5 / 2) *
          (ascPochhammer ℝ n).eval (2 * (m : ℝ) + 4)) *
        (-(t ^ 2)) ^ n)) hinv_rw
  rw [sum_mul] at hscale
  have hRHS :
      A n * ((ascPochhammer ℝ n).eval ((m : ℝ) + 2) /
        ((n ! : ℝ) * (ascPochhammer ℝ n).eval ((m : ℝ) + 5 / 2) *
          (ascPochhammer ℝ n).eval (2 * (m : ℝ) + 4)) * (-(t ^ 2)) ^ n) =
      ((ascPochhammer ℝ n).eval ((m : ℝ) + 2) /
        ((ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 6) / 2) *
          (ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 7) / 2) * (n ! : ℝ))) *
        (-(t ^ 2)) ^ n := by
    dsimp only [A]
    have h36_n : (ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 6) / 2) ≠ 0 :=
      (ascPochhammer_pos n _ (by positivity)).ne'
    have h37_n : (ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 7) / 2) ≠ 0 :=
      (ascPochhammer_pos n _ (by positivity)).ne'
    set a1 := (ascPochhammer ℝ n).eval ((m : ℝ) + 5 / 2)
    set a2 := (ascPochhammer ℝ n).eval (2 * (m : ℝ) + 4)
    set b1 := (ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 6) / 2)
    set b2 := (ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 7) / 2)
    set c1 := (ascPochhammer ℝ n).eval ((m : ℝ) + 2)
    field_simp [hm52_n_pos.ne', h2m4_n_pos.ne', hnf_pos.ne', h36_n, h37_n]
  rw [hRHS] at hscale
  rw [← hscale]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hneg_nk : (ascPochhammer ℝ k).eval (-(n : ℝ)) =
      (-1 : ℝ) ^ k * (n ! : ℝ) / ((n - k)! : ℝ) := by
    have h1 := TauCeti.ascPochhammer_eval_neg_natCast (R := ℝ) n k
    have hnat : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hnkf : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    rw [h1, eq_div_iff hnkf]
    linear_combination (-1 : ℝ) ^ k * hnat
  have hm2_split : (ascPochhammer ℝ n).eval ((m : ℝ) + 2) =
      (ascPochhammer ℝ k).eval ((m : ℝ) + 2) *
        (ascPochhammer ℝ (n - k)).eval ((m : ℝ) + k + 2) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn, TauCeti.ascPochhammer_add_eval]
    ring_nf
  have hm52_split : (ascPochhammer ℝ n).eval ((m : ℝ) + 5 / 2) =
      (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2) *
        (ascPochhammer ℝ (n - k)).eval ((m : ℝ) + k + 5 / 2) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn, TauCeti.ascPochhammer_add_eval]
    congr 2
    ring
  have h2m4_split : (ascPochhammer ℝ n).eval (2 * (m : ℝ) + 4) *
      (ascPochhammer ℝ k).eval (u + 1 + n) =
      (ascPochhammer ℝ (2 * k)).eval (2 * (m : ℝ) + 4) *
        (ascPochhammer ℝ (n - k)).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4) := by
    have hu1n : u + 1 + (n : ℝ) = 2 * (m : ℝ) + 4 + (n : ℝ) := by dsimp only [u]; ring
    rw [hu1n, ← TauCeti.ascPochhammer_add_eval (2 * (m : ℝ) + 4) n k,
      show n + k = 2 * k + (n - k) by omega, TauCeti.ascPochhammer_add_eval]
    congr 2
    push_cast
    ring
  have hpow_nk : (-(t ^ 2)) ^ n = (-(t ^ 2)) ^ (k + (n - k)) := by
    rw [Nat.add_sub_of_le hkn]
  rw [askeyDoubleTerm, askeyWendlandCoeff_def, hpow_nk]
  dsimp only []
  have hkf_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf_ne : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hu_ne : u ≠ 0 := by dsimp only [u]; positivity
  have hm52_k_ne : (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2) ≠ 0 :=
    (ascPochhammer_pos k _ (by positivity)).ne'
  have h36_k_ne : (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) ≠ 0 :=
    (ascPochhammer_pos k _ (by positivity)).ne'
  have h37_k_ne : (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2) ≠ 0 :=
    (ascPochhammer_pos k _ (by positivity)).ne'
  have h2m4_2k_ne : (ascPochhammer ℝ (2 * k)).eval (2 * (m : ℝ) + 4) ≠ 0 :=
    (ascPochhammer_pos (2 * k) _ (by positivity)).ne'
  have hm52_nk_ne : (ascPochhammer ℝ (n - k)).eval ((m : ℝ) + k + 5 / 2) ≠ 0 :=
    (ascPochhammer_pos (n - k) _ (by positivity)).ne'
  have h2m4_nk_ne : (ascPochhammer ℝ (n - k)).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4) ≠ 0 :=
    (ascPochhammer_pos (n - k) _ (by positivity)).ne'
  have hu_eq : u = 2 * (m : ℝ) + 3 := rfl
  have hu2k_eq : u + 2 * (k : ℝ) = 2 * (m : ℝ) + 2 * (k : ℝ) + 3 := by dsimp only [u]; ring
  rw [hneg_nk, hm2_split, hm52_split]
  symm
  calc ((((-1 : ℝ) ^ k * (n ! : ℝ) / ((n - k)! : ℝ)) /
            (ascPochhammer ℝ k).eval (u + 1 + n)) *
          (((u + 2 * (k : ℝ)) * (ascPochhammer ℝ k).eval u) / ((k ! : ℝ) * u)) *
          (((ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) *
              (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2)) /
            ((ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) *
              (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2)))) *
        (((ascPochhammer ℝ k).eval ((m : ℝ) + 2) *
            (ascPochhammer ℝ (n - k)).eval ((m : ℝ) + k + 2)) /
          ((n ! : ℝ) *
            ((ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2) *
              (ascPochhammer ℝ (n - k)).eval ((m : ℝ) + k + 5 / 2)) *
            (ascPochhammer ℝ n).eval (2 * (m : ℝ) + 4)) *
          (-(t ^ 2)) ^ (k + (n - k)))
      = (-1 : ℝ) ^ k * ((u + 2 * (k : ℝ)) / u) *
          (((ascPochhammer ℝ k).eval u * (ascPochhammer ℝ k).eval ((m : ℝ) + 2)) /
            ((k ! : ℝ) * (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2))) *
          (((ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) *
              (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2)) /
            ((ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) *
              (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2) *
              ((ascPochhammer ℝ n).eval (2 * (m : ℝ) + 4) *
                (ascPochhammer ℝ k).eval (u + 1 + n)))) *
          ((ascPochhammer ℝ (n - k)).eval ((m : ℝ) + k + 2) /
            (((n - k)! : ℝ) * (ascPochhammer ℝ (n - k)).eval ((m : ℝ) + k + 5 / 2))) *
          (-(t ^ 2)) ^ (k + (n - k)) * ((n ! : ℝ) / (n ! : ℝ)) := by ring
    _ = (-1 : ℝ) ^ k * ((2 * (m : ℝ) + 2 * (k : ℝ) + 3) / (2 * (m : ℝ) + 3)) *
          (((ascPochhammer ℝ k).eval (2 * (m : ℝ) + 3) *
              (ascPochhammer ℝ k).eval ((m : ℝ) + 2)) /
            ((k ! : ℝ) * (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2))) *
          (((ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1) *
              (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2)) /
            ((ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2) *
              (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2) *
              ((ascPochhammer ℝ (2 * k)).eval (2 * (m : ℝ) + 4) *
                (ascPochhammer ℝ (n - k)).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4)))) *
          ((ascPochhammer ℝ (n - k)).eval ((m : ℝ) + k + 2) /
            (((n - k)! : ℝ) * (ascPochhammer ℝ (n - k)).eval ((m : ℝ) + k + 5 / 2))) *
          (-(t ^ 2)) ^ (k + (n - k)) * 1 := by
        rw [h2m4_split, hu2k_eq, ← hu_eq, div_self hnf_pos.ne']
    _ = _ := by
        set x1 := (ascPochhammer ℝ k).eval ((m : ℝ) + 5 / 2)
        set x2 := (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 6) / 2)
        set x3 := (ascPochhammer ℝ k).eval ((3 * (m : ℝ) + 7) / 2)
        set x4 := (ascPochhammer ℝ (2 * k)).eval (2 * (m : ℝ) + 4)
        set x5 := (ascPochhammer ℝ (n - k)).eval ((m : ℝ) + k + 5 / 2)
        set x6 := (ascPochhammer ℝ (n - k)).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4)
        set y1 := (ascPochhammer ℝ k).eval (2 * (m : ℝ) + 3)
        set y2 := (ascPochhammer ℝ k).eval ((m : ℝ) + 2)
        set y3 := (ascPochhammer ℝ k).eval ((m : ℝ) / 2 + 1)
        set y4 := (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2)
        set y5 := (ascPochhammer ℝ (n - k)).eval ((m : ℝ) + k + 2)
        field_simp [hkf_ne, hnkf_ne, hu_ne, hm52_k_ne, h36_k_ne, h37_k_ne, h2m4_2k_ne,
          hm52_nk_ne, h2m4_nk_ne]

/-- **Askey–Fields–Ismail Bessel-square `HasSum` expansion** of the Wendland `₁F₂` hypergeometric
series: for every `m : ℕ` and `t : ℝ`, the series
`∑' k, askeyWendlandCoeff m k * Γ(m + k + 5/2)² * t^(2k) * (Re(₀F̃₁(; m + k + 5/2; -t²/4)))²`
converges unconditionally to `₁F₂(m + 2; (3m + 6)/2, (3m + 7)/2; -t²)`. -/
theorem hasSum_wendlandOneFTwo_besselSq (m : ℕ) (t : ℝ) :
    HasSum
      (fun k : ℕ ↦
        askeyWendlandCoeff m k * _root_.Real.Gamma ((m : ℝ) + k + 5 / 2) ^ 2 *
          t ^ (2 * k) *
          (Complex.regularizedHGFun 0 {(((m : ℝ) + k + 5 / 2 : ℝ) : ℂ)}
            ((-(t ^ 2) / 4 : ℝ) : ℂ)).re ^ 2)
      (_root_.Real.hypergeometric1F2 ((m : ℝ) + 2) ((3 * (m : ℝ) + 6) / 2)
        ((3 * (m : ℝ) + 7) / 2) (-(t ^ 2))) := by
  have hsum : Summable (askeyDoubleTerm m t) := summable_askeyDoubleTerm m t
  have hrow : ∀ k : ℕ,
      HasSum (fun j : ℕ ↦ askeyDoubleTerm m t (k, j))
        (askeyWendlandCoeff m k * _root_.Real.Gamma ((m : ℝ) + k + 5 / 2) ^ 2 *
          t ^ (2 * k) *
          (Complex.regularizedHGFun 0 {(((m : ℝ) + k + 5 / 2 : ℝ) : ℂ)}
            ((-(t ^ 2) / 4 : ℝ) : ℂ)).re ^ 2) := by
    intro k
    have hj := (hasSum_regularizedHGFun_zero_singleton_sq m k t).mul_left
      (askeyWendlandCoeff m k * t ^ (2 * k))
    have hcongr :
        (fun j : ℕ ↦ askeyDoubleTerm m t (k, j)) =
          fun j : ℕ ↦ askeyWendlandCoeff m k * t ^ (2 * k) *
            (((ascPochhammer ℝ j).eval ((m : ℝ) + k + 2) /
              ((j ! : ℝ) * (ascPochhammer ℝ j).eval ((m : ℝ) + k + 5 / 2) *
                (ascPochhammer ℝ j).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4))) *
              (-(t ^ 2)) ^ j) := by
      ext j
      dsimp only [askeyDoubleTerm]
      have hkt : (-1 : ℝ) ^ k * (-(t ^ 2)) ^ k = t ^ (2 * k) := by
        rw [← mul_pow, neg_mul_neg, one_mul, pow_mul]
      calc (-1 : ℝ) ^ k * askeyWendlandCoeff m k *
            ((ascPochhammer ℝ j).eval ((m : ℝ) + k + 2) /
              ((j ! : ℝ) * (ascPochhammer ℝ j).eval ((m : ℝ) + k + 5 / 2) *
                (ascPochhammer ℝ j).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4))) *
            (-(t ^ 2)) ^ (k + j)
          = ((-1 : ℝ) ^ k * (-(t ^ 2)) ^ k) *
              (askeyWendlandCoeff m k *
                (((ascPochhammer ℝ j).eval ((m : ℝ) + k + 2) /
                  ((j ! : ℝ) * (ascPochhammer ℝ j).eval ((m : ℝ) + k + 5 / 2) *
                    (ascPochhammer ℝ j).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4))) *
                  (-(t ^ 2)) ^ j)) := by rw [pow_add]; ring
        _ = t ^ (2 * k) *
              (askeyWendlandCoeff m k *
                (((ascPochhammer ℝ j).eval ((m : ℝ) + k + 2) /
                  ((j ! : ℝ) * (ascPochhammer ℝ j).eval ((m : ℝ) + k + 5 / 2) *
                    (ascPochhammer ℝ j).eval (2 * (m : ℝ) + 2 * (k : ℝ) + 4))) *
                  (-(t ^ 2)) ^ j)) := by rw [hkt]
        _ = _ := by ring
    have hrhs :
        askeyWendlandCoeff m k * t ^ (2 * k) *
            (_root_.Real.Gamma ((m : ℝ) + k + 5 / 2) ^ 2 *
              (Complex.regularizedHGFun 0 {(((m : ℝ) + k + 5 / 2 : ℝ) : ℂ)}
                ((-(t ^ 2) / 4 : ℝ) : ℂ)).re ^ 2) =
          askeyWendlandCoeff m k * _root_.Real.Gamma ((m : ℝ) + k + 5 / 2) ^ 2 *
            t ^ (2 * k) *
            (Complex.regularizedHGFun 0 {(((m : ℝ) + k + 5 / 2 : ℝ) : ℂ)}
              ((-(t ^ 2) / 4 : ℝ) : ℂ)).re ^ 2 := by
      ring
    rw [hcongr, ← hrhs]
    exact hj
  have hdiag : ∑' p : ℕ × ℕ, askeyDoubleTerm m t p =
      _root_.Real.hypergeometric1F2 ((m : ℝ) + 2) ((3 * (m : ℝ) + 6) / 2)
        ((3 * (m : ℝ) + 7) / 2) (-(t ^ 2)) := by
    have hb1 : ∀ n : ℕ, (3 * (m : ℝ) + 6) / 2 + n ≠ 0 := fun n ↦ by positivity
    have hb2 : ∀ n : ℕ, (3 * (m : ℝ) + 7) / 2 + n ≠ 0 := fun n ↦ by positivity
    have h1f2 := _root_.Real.hasSum_hypergeometric1F2 ((m : ℝ) + 2) hb1 hb2 (-(t ^ 2))
    rw [← h1f2.tsum_eq]
    have hfib := (hsum.hasSum.tsum_fiberwise fun p : ℕ × ℕ ↦ p.1 + p.2).tsum_eq
    rw [← hfib]
    refine tsum_congr fun n ↦ ?_
    let e : ↥((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}) ≃ ↥(Finset.antidiagonal n : Set (ℕ × ℕ)) :=
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p, by simpa [Finset.mem_antidiagonal] using hp⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨p, by simpa [Finset.mem_antidiagonal] using hp⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have heq :
        ∑' b : ↥((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}), askeyDoubleTerm m t (b : ℕ × ℕ) =
          ∑' b : ↥(Finset.antidiagonal n : Set (ℕ × ℕ)), askeyDoubleTerm m t (b : ℕ × ℕ) :=
      e.tsum_eq (fun b ↦ askeyDoubleTerm m t (b : ℕ × ℕ))
    rw [heq, Finset.tsum_subtype' (Finset.antidiagonal n) (askeyDoubleTerm m t),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j ↦ askeyDoubleTerm m t (k, j)) n]
    simpa [Nat.succ_eq_add_one] using wendland_diag_sum_eq m n t
  exact (hdiag ▸ hsum.hasSum).prod_fiberwise hrow

/-- **Askey–Fields–Ismail Bessel-square expansion** of the Wendland `₁F₂` hypergeometric series:
for every `m : ℕ` and `t : ℝ`,
`₁F₂(m + 2; (3m + 6)/2, (3m + 7)/2; -t²) =`
`∑' k, askeyWendlandCoeff m k * Γ(m + k + 5/2)² * t^(2k) * (Re(₀F̃₁(; m + k + 5/2; -t²/4)))²`. -/
theorem wendlandOneFTwo_eq_tsum_besselSq (m : ℕ) (t : ℝ) :
    _root_.Real.hypergeometric1F2 ((m : ℝ) + 2) ((3 * (m : ℝ) + 6) / 2)
      ((3 * (m : ℝ) + 7) / 2) (-(t ^ 2)) =
      ∑' k : ℕ, askeyWendlandCoeff m k * _root_.Real.Gamma ((m : ℝ) + k + 5 / 2) ^ 2 *
        t ^ (2 * k) *
        (Complex.regularizedHGFun 0 {(((m : ℝ) + k + 5 / 2 : ℝ) : ℂ)}
          ((-(t ^ 2) / 4 : ℝ) : ℂ)).re ^ 2 :=
  (hasSum_wendlandOneFTwo_besselSq m t).tsum_eq.symm

/-- **Global nonnegativity of the Wendland `₁F₂` hypergeometric series**: for every `m : ℕ` and
every `t : ℝ`,
`0 ≤ Real.hypergeometric1F2 (m + 2) ((3 * m + 6) / 2) ((3 * m + 7) / 2) (-(t ^ 2))`. -/
theorem wendlandOneFTwo_nonneg (m : ℕ) (t : ℝ) :
    0 ≤ _root_.Real.hypergeometric1F2 ((m : ℝ) + 2) ((3 * (m : ℝ) + 6) / 2)
      ((3 * (m : ℝ) + 7) / 2) (-(t ^ 2)) := by
  rw [wendlandOneFTwo_eq_tsum_besselSq m t]
  refine tsum_nonneg fun k ↦ ?_
  have hc := (askeyWendlandCoeff_pos m k).le
  have hΓ := sq_nonneg (_root_.Real.Gamma ((m : ℝ) + k + 5 / 2))
  have ht : 0 ≤ t ^ (2 * k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg t) k
  have hre := sq_nonneg
    (Complex.regularizedHGFun 0 {(((m : ℝ) + k + 5 / 2 : ℝ) : ℂ)}
      ((-(t ^ 2) / 4 : ℝ) : ℂ)).re
  positivity

end PaperLib.Real

end
