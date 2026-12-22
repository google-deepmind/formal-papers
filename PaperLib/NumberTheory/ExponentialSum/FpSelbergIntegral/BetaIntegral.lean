module

public import PaperLib.NumberTheory.ExponentialSum.FpSelbergIntegral.Basic

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Univariate $\mathbb{F}_p$-Beta Integrals

This module defines the univariate $\mathbb{F}_p$-Beta integral `PaperLib.Polynomial.fpBetaIntegral`
and
establishes its binomial evaluation, degree-vanishing criterion, closed factorial formula modulo a
prime `p`, reflection symmetry under $x \mapsto 1 - x$, and `[2]_p`-cycle shift reductions.

## Main declarations

* `PaperLib.Polynomial.fpBetaIntegral`, `PaperLib.Polynomial.fpBetaIntegral_def`:
  $\int_{[1]_p} x^a (1 - x)^b\,dx$ in `ZMod p`.
* `PaperLib.Polynomial.coeff_one_sub_X_pow`: explicit expansion of $((1 - X)^b).\mathrm{coeff}\;k$.
* `PaperLib.Polynomial.fpBetaIntegral_eq_neg_one_pow_mul_choose`:
  `fpBetaIntegral p a b = (-1) ^ (p - 1 - a) * b.choose (p - 1 - a)` when `a ≤ p - 1` and `1 ≤ p`.
* `PaperLib.Polynomial.fpBetaIntegral_eq_zero_of_add_lt`,
  `PaperLib.Polynomial.fpBetaIntegral_eq_zero_of_prime_le`,
  `PaperLib.Polynomial.fpBetaIntegral_eq_zero_of_prime_le_right`: vanishing criteria.
* `PaperLib.Polynomial.fpBetaIntegral_eq`: closed factorial evaluation
  `fpBetaIntegral p a b = -(a ! * b !) / (a + b + 1 - p)!` in `ZMod p` for prime `p` and
  `a < p`, `b < p`, `p - 1 ≤ a + b`.
* `PaperLib.Polynomial.fpIntegral_one_comp_one_sub_X`, `PaperLib.Polynomial.fpBetaIntegral_symm`:
  invariance under
  $x \mapsto 1 - x$ below degree $2p - 1$.
* `PaperLib.Polynomial.fpIntegral_X_pow_one_sub_pow_eq_zero_of_add_lt`,
  `PaperLib.Polynomial.fpIntegral_two_X_pow_prime_add_one_sub_pow`,
  `PaperLib.Polynomial.fpIntegral_two_X_pow_one_sub_pow_of_le`,
  `PaperLib.Polynomial.fpIntegral_two_X_pow_add_prime_sub_one_one_sub_pow`,
  `PaperLib.Polynomial.fpIntegral_two_X_pow_one_sub_pow_eq_zero_of_add_lt`,
  `PaperLib.Polynomial.fpIntegral_two_X_pow_one_sub_pow_eq`: `[2]_p`-cycle reductions and vanishing.

## References

* Alexander Varchenko, *Notes on $2D$ $\mathbb F_p$-Selberg integrals*, arXiv:2409.08442 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial
open scoped _root_.Polynomial

open scoped Nat

section BetaIntegral

/-- The univariate $\mathbb{F}_p$-Beta integral
$\int_{[1]_p} x^a (1 - x)^b\,dx = [x^{p-1}](x^a (1 - x)^b) \in \mathrm{ZMod}\;p$. -/
@[expose] noncomputable def fpBetaIntegral (p a b : ℕ) : ZMod p :=
  fpIntegral p 1 (_root_.Polynomial.X ^ a * (1 - _root_.Polynomial.X) ^ b)

/-- Definitional unfolding of `PaperLib.Polynomial.fpBetaIntegral`. -/
theorem fpBetaIntegral_def (p a b : ℕ) :
    fpBetaIntegral p a b =
      fpIntegral p 1 (_root_.Polynomial.X ^ a * (1 - _root_.Polynomial.X) ^ b) :=
  rfl

/-- Explicit `k`-th coefficient of `(1 - X) ^ b` over any commutative ring `R`. -/
theorem coeff_one_sub_X_pow {R : Type*} [CommRing R] (b k : ℕ) :
    ((1 - _root_.Polynomial.X : R[X]) ^ b).coeff k = (-1 : R) ^ k * ((b.choose k : ℕ) : R) := by
  have hpow : (1 - _root_.Polynomial.X : R[X]) ^ b =
      ∑ m ∈ Finset.range (b + 1),
        _root_.Polynomial.C ((-1 : R) ^ m * ((b.choose m : ℕ) : R)) * _root_.Polynomial.X ^ m := by
    rw [sub_eq_add_neg, add_comm 1 (-_root_.Polynomial.X), add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← _root_.Polynomial.C_eq_natCast]
    have hneg : (-1 : R[X]) ^ m = _root_.Polynomial.C ((-1 : R) ^ m) := by simp
    rw [hneg, mul_right_comm, ← map_mul]
  rw [hpow, _root_.Polynomial.finsetSum_coeff]
  simp_rw [_root_.Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ b
  · have hmem : k ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hm
      exact ite_eq_right hm.symm
    · intro h
      exact False.elim (h hmem)
  · have hnot : k ∉ Finset.range (b + 1) := by
      rw [Finset.mem_range]
      omega
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    exact ite_eq_right (fun heq ↦ by subst heq; exact hnot hm)

/-- Degree bound `(X ^ a * (1 - X) ^ b).natDegree ≤ a + b` over any commutative ring. -/
theorem natDegree_X_pow_mul_one_sub_X_pow_le {R : Type*} [CommRing R] (a b : ℕ) :
    (_root_.Polynomial.X ^ a * (1 - _root_.Polynomial.X : R[X]) ^ b).natDegree ≤ a + b := by
  refine le_trans _root_.Polynomial.natDegree_mul_le ?_
  refine add_le_add (_root_.Polynomial.natDegree_X_pow_le a) ?_
  refine le_trans _root_.Polynomial.natDegree_pow_le ?_
  have h1x : (1 - _root_.Polynomial.X : R[X]).natDegree ≤ 1 := by
    refine le_trans (_root_.Polynomial.natDegree_sub_le _ _) ?_
    simp [_root_.Polynomial.natDegree_X_le]
  exact le_trans (Nat.mul_le_mul_left b h1x) (by omega)

/-- Binomial evaluation of the $\mathbb{F}_p$-Beta integral for `a ≤ p - 1` and `1 ≤ p`. -/
theorem fpBetaIntegral_eq_neg_one_pow_mul_choose (p a b : ℕ)
    (ha : a ≤ p - 1) (hp : 1 ≤ p) :
    fpBetaIntegral p a b =
      (-1 : ZMod p) ^ (p - 1 - a) * ((b.choose (p - 1 - a) : ℕ) : ZMod p) := by
  rw [fpBetaIntegral_def, fpIntegral_X_pow_mul p 1 a _ (by omega)]
  have hsub : 1 * p - 1 - a = p - 1 - a := by omega
  rw [hsub, coeff_one_sub_X_pow]

/-- Vanishing of `fpIntegral p l (X ^ a * (1 - X) ^ b)` when `a + b < l * p - 1`. -/
theorem fpIntegral_X_pow_one_sub_pow_eq_zero_of_add_lt {R : Type*} [CommRing R]
    (p l a b : ℕ) (hab : a + b < l * p - 1) :
    fpIntegral p l (_root_.Polynomial.X ^ a * (1 - _root_.Polynomial.X : R[X]) ^ b) = 0 :=
  fpIntegral_eq_zero_of_natDegree_lt p l
    (lt_of_le_of_lt (natDegree_X_pow_mul_one_sub_X_pow_le a b) hab)

/-- Vanishing of the $\mathbb{F}_p$-Beta integral when `a + b < p - 1`. -/
theorem fpBetaIntegral_eq_zero_of_add_lt (p a b : ℕ) (hab : a + b < p - 1) :
    fpBetaIntegral p a b = 0 := by
  rw [fpBetaIntegral_def]
  exact fpIntegral_X_pow_one_sub_pow_eq_zero_of_add_lt p 1 a b (by simpa using hab)

/-- Vanishing of `fpIntegral p 1 (X ^ a * P)` when `1 ≤ p` and `p ≤ a`. -/
theorem fpIntegral_one_X_pow_mul_eq_zero_of_prime_le {R : Type*} [Semiring R]
    (p a : ℕ) (hp : 1 ≤ p) (ha : p ≤ a) (P : R[X]) :
    fpIntegral p 1 (_root_.Polynomial.X ^ a * P) = 0 := by
  rw [fpIntegral_def, _root_.Polynomial.coeff_X_pow_mul']
  exact ite_eq_right (by omega)

/-- Vanishing of `fpBetaIntegral p a b` when `1 ≤ p` and `p ≤ a`. -/
theorem fpBetaIntegral_eq_zero_of_prime_le (p a b : ℕ) (hp : 1 ≤ p) (ha : p ≤ a) :
    fpBetaIntegral p a b = 0 := by
  rw [fpBetaIntegral_def]
  exact fpIntegral_one_X_pow_mul_eq_zero_of_prime_le p a hp ha _

/-- Closed-form prime evaluation of the $\mathbb{F}_p$-Beta integral:
for `p` prime, `a < p`, `b < p`, and `p - 1 ≤ a + b`,
`fpBetaIntegral p a b = -(a ! * b !) / (a + b + 1 - p)!` in `ZMod p`. -/
theorem fpBetaIntegral_eq (p a b : ℕ) [hp : Fact p.Prime]
    (ha : a < p) (hb : b < p) (hab : p - 1 ≤ a + b) :
    fpBetaIntegral p a b =
      -(((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p)) /
        (((a + b + 1 - p)! : ℕ) : ZMod p) := by
  rw [fpBetaIntegral_eq_neg_one_pow_mul_choose p a b (by omega) hp.out.pos]
  have hsub : a + b - (p - 1) = a + b + 1 - p := by omega
  simpa only [hsub] using PaperLib.ZMod.neg_one_pow_mul_choose_beta ha hb hab

/-- For prime `p`, `(-1 : ZMod p) ^ (p - 1) = 1`. -/
private theorem zmod_neg_one_pow_prime_sub_one (p : ℕ) [hp : Fact p.Prime] :
    (-1 : ZMod p) ^ (p - 1) = 1 := by
  rcases hp.out.eq_two_or_odd' with rfl | hodd
  · rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, neg_eq_iff_add_eq_zero, one_add_one_eq_two]
    exact ZMod.natCast_self 2
  · exact (Nat.Odd.sub_odd hodd odd_one).neg_one_pow

/-- Evaluating `[1]_p`-integrals on `(1 - X) ^ d` for `d < 2 * p - 1` over `ZMod p`. -/
theorem fpIntegral_one_one_sub_X_pow (p d : ℕ) [hp : Fact p.Prime] (hd : d < 2 * p - 1) :
    fpIntegral p 1 ((1 - _root_.Polynomial.X : (ZMod p)[X]) ^ d) = if d = p - 1 then 1 else 0 := by
  have hp1 : 1 ≤ p := hp.out.pos
  rw [fpIntegral_def, one_mul, coeff_one_sub_X_pow, zmod_neg_one_pow_prime_sub_one p, one_mul]
  rcases lt_trichotomy d (p - 1) with hlt | rfl | hgt
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, ite_eq_right (ne_of_lt hlt)]
  · rw [Nat.choose_self, Nat.cast_one, ite_eq_left rfl]
  · have hpd : p ≤ d := by omega
    have hmod := PaperLib.ZMod.choose_prime_mul_add_modEq p 1 (d - p) (p - 1) (by omega) (by omega)
    have hd_eq : 1 * p + (d - p) = d := by omega
    have hzero : (d - p).choose (p - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hd_eq, hzero] at hmod
    have hcast : ((d.choose (p - 1) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      (Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod))
    rw [hcast, ite_eq_right (by omega)]

/-- Invariance of `[1]_p`-integrals under $x \mapsto 1 - x$ on polynomials of degree `< 2 * p - 1`.
-/
theorem fpIntegral_one_comp_one_sub_X (p : ℕ) [hp : Fact p.Prime]
    {P : (ZMod p)[X]} (hdeg : P.natDegree < 2 * p - 1) :
    fpIntegral p 1 (P.comp (1 - _root_.Polynomial.X)) = fpIntegral p 1 P := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [_root_.Polynomial.sum_comp, fpIntegral_sum, fpIntegral_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_lt : d < 2 * p - 1 :=
    lt_of_le_of_lt (_root_.Polynomial.le_natDegree_of_mem_supp d hd) hdeg
  rw [_root_.Polynomial.mul_comp, _root_.Polynomial.C_comp, _root_.Polynomial.X_pow_comp,
    fpIntegral_C_mul,
    fpIntegral_C_mul, fpIntegral_one_one_sub_X_pow p d hd_lt, fpIntegral_def, one_mul,
    _root_.Polynomial.coeff_X_pow]
  simp only [eq_comm]

/-- Reflection symmetry of the $\mathbb{F}_p$-Beta integral when `a + b < 2 * p - 1`. -/
theorem fpBetaIntegral_symm (p a b : ℕ) [hp : Fact p.Prime] (hab : a + b < 2 * p - 1) :
    fpBetaIntegral p a b = fpBetaIntegral p b a := by
  rw [fpBetaIntegral_def, fpBetaIntegral_def]
  have hcomp : (_root_.Polynomial.X ^ a * (1 - _root_.Polynomial.X : (ZMod p)[X]) ^ b).comp (1 -
    _root_.Polynomial.X) =
      _root_.Polynomial.X ^ b * (1 - _root_.Polynomial.X) ^ a := by
    rw [_root_.Polynomial.mul_comp, _root_.Polynomial.X_pow_comp, _root_.Polynomial.pow_comp,
      _root_.Polynomial.sub_comp,
      _root_.Polynomial.one_comp, _root_.Polynomial.X_comp, sub_sub_cancel, mul_comm]
  rw [← hcomp]
  exact (fpIntegral_one_comp_one_sub_X p
    (lt_of_le_of_lt (natDegree_X_pow_mul_one_sub_X_pow_le a b) hab)).symm

/-- Vanishing of `fpBetaIntegral p a b` when `p ≤ b` and `a + b < 2 * p - 1`. -/
theorem fpBetaIntegral_eq_zero_of_prime_le_right (p a b : ℕ) [hp : Fact p.Prime]
    (hb : p ≤ b) (hab : a + b < 2 * p - 1) :
    fpBetaIntegral p a b = 0 := by
  rw [fpBetaIntegral_symm p a b hab]
  exact fpBetaIntegral_eq_zero_of_prime_le p b a hp.out.pos hb

/-- Shifting by `X ^ p` reduces a `[2]_p`-integral of `X ^ (p + k) * (1 - X) ^ b` to
`fpBetaIntegral p k b`. -/
theorem fpIntegral_two_X_pow_prime_add_one_sub_pow (p k b : ℕ) (hp : 1 ≤ p) :
    fpIntegral p 2 (_root_.Polynomial.X ^ (p + k) * (1 - _root_.Polynomial.X) ^ b) =
      fpBetaIntegral p k b := by
  rw [pow_add, mul_assoc, fpIntegral_two_X_pow_prime_mul p hp, fpBetaIntegral_def]

/-- For `1 ≤ p` and `p ≤ a`, a `[2]_p`-integral `∫_{[2]_p} x^a (1 - x)^b dx` equals
`fpBetaIntegral p (a - p) b`. -/
theorem fpIntegral_two_X_pow_one_sub_pow_of_le (p a b : ℕ) (hp : 1 ≤ p) (ha : p ≤ a) :
    fpIntegral p 2 (_root_.Polynomial.X ^ a * (1 - _root_.Polynomial.X) ^ b) =
      fpBetaIntegral p (a - p) b := by
  have ha_eq : a = p + (a - p) := by omega
  conv_lhs => rw [ha_eq]
  exact fpIntegral_two_X_pow_prime_add_one_sub_pow p (a - p) b hp

/-- Shifting `X ^ (a + p - 1) * (1 - X) ^ b` over `[2]_p` back to `fpBetaIntegral p (a - 1) b`
when `1 ≤ p` and `1 ≤ a`. -/
theorem fpIntegral_two_X_pow_add_prime_sub_one_one_sub_pow (p a b : ℕ) (hp : 1 ≤ p) (ha : 1 ≤ a) :
    fpIntegral p 2 (_root_.Polynomial.X ^ (a + p - 1) * (1 - _root_.Polynomial.X) ^ b) =
      fpBetaIntegral p (a - 1) b := by
  have ha_eq : a + p - 1 = p + (a - 1) := by omega
  rw [ha_eq]
  exact fpIntegral_two_X_pow_prime_add_one_sub_pow p (a - 1) b hp

/-- Vanishing of the `[2]_p`-Beta integral when `a + b < 2 * p - 1`. -/
theorem fpIntegral_two_X_pow_one_sub_pow_eq_zero_of_add_lt {R : Type*} [CommRing R]
    (p a b : ℕ) (hab : a + b < 2 * p - 1) :
    fpIntegral p 2 (_root_.Polynomial.X ^ a * (1 - _root_.Polynomial.X : R[X]) ^ b) = 0 :=
  fpIntegral_X_pow_one_sub_pow_eq_zero_of_add_lt p 2 a b hab

/-- Closed-form prime evaluation of the `[2]_p`-Beta integral when `p ≤ a < 2 * p`, `b < p`, and
`2 * p - 1 ≤ a + b`. -/
theorem fpIntegral_two_X_pow_one_sub_pow_eq (p a b : ℕ) [hp : Fact p.Prime]
    (ha_lo : p ≤ a) (ha_hi : a < 2 * p) (hb : b < p) (hab : 2 * p - 1 ≤ a + b) :
    fpIntegral p 2 (_root_.Polynomial.X ^ a * (1 - _root_.Polynomial.X) ^ b) =
      -((((a - p)! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p)) /
        (((a + b + 1 - 2 * p)! : ℕ) : ZMod p) := by
  rw [fpIntegral_two_X_pow_one_sub_pow_of_le p a b hp.out.pos ha_lo,
    fpBetaIntegral_eq p (a - p) b (by omega) hb (by omega)]
  have hsub : a - p + b + 1 - p = a + b + 1 - 2 * p := by omega
  rw [hsub]

end BetaIntegral

section Examples

open scoped Nat

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    fpBetaIntegral 5 2 3 = 3 := by
  intro _
  rw [fpBetaIntegral_eq 5 2 3 (by decide) (by decide) (by decide)]
  norm_num [Nat.factorial]; decide

example : fpBetaIntegral 5 1 2 = 0 :=
  fpBetaIntegral_eq_zero_of_add_lt 5 1 2 (by decide)

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    fpIntegral 5 2 ((_root_.Polynomial.X : (ZMod 5)[X]) ^ 6 * (1 - _root_.Polynomial.X) ^ 3) =
      4 := by
  intro _
  rw [fpIntegral_two_X_pow_one_sub_pow_eq 5 6 3 (by decide) (by decide) (by decide) (by decide)]
  norm_num [Nat.factorial]; decide

end Examples

end PaperLib.Polynomial
