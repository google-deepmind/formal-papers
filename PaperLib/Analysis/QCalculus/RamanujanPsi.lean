module

public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.RamanujanPsi11
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Bilateral $q$-Series and Algebraic Integer-Indexed $q$-Pochhammer API

This module develops the purely algebraic integer-indexed $q$-Pochhammer symbol
`QCalculus.qPochhammerZ` over arbitrary fields, Gasper--Rahman bilateral basic hypergeometric
series ${}_r\psi_s$, norm-summability of ${}_1\psi_1$ over complete normed fields, and the
`QCalculus.psi11` summation formula (`QCalculus.psi11_ramanujan`) bridged to
`PaperLib.Analysis.QCalculus.RamanujanPsi11`. All declarations are proved unconditionally
under standard Lean axioms.

## Main declarations

* Integer-indexed $q$-Pochhammer symbols: `QCalculus.qPochhammerZ`, `QCalculus.qPochhammerZ_def`,
  `QCalculus.qPochhammerZ_zero`, `QCalculus.qPochhammerZ_natCast`,
  `QCalculus.qPochhammerZ_neg_natCast`, `QCalculus.qPochhammerZ_one`,
  `QCalculus.qPochhammerZ_neg_one`, `QCalculus.qPochhammerZ_zero_left`.
* Algebraic inversion, ratio, shift, and termination identities:
  `QCalculus.qPochhammerZ_neg_natCast_eq_div`,
  `QCalculus.qPochhammerZ_neg_natCast_div_eq_prod`,
  `QCalculus.qPochhammerZ_neg_natCast_div`,
  `QCalculus.qPochhammerZ_sub_natCast`, `QCalculus.qPochhammerZ_div_mul_self`,
  `QCalculus.qPochhammerZ_pow_succ_neg_natCast_eq_zero`,
  `QCalculus.inv_qPochhammerZ_pow_succ_neg_natCast_eq_zero`.
* Bilateral basic hypergeometric series: `QCalculus.bilateralBasicHypergeomTerm`,
  `QCalculus.bilateralBasicHypergeomTerm_def`, `QCalculus.bilateralBasicHypergeomTerm_zero`,
  `QCalculus.bilateralBasicHypergeomTerm_eq_of_eq`, `QCalculus.bilateralBasicHypergeom`,
  `QCalculus.bilateralBasicHypergeom_def`, `QCalculus.psi11`, `QCalculus.psi11_def`,
  `QCalculus.psi11_eq_tsum`.
* Summability and Ramanujan's ${}_1\psi_1$ summation on `QCalculus.psi11`:
  `QCalculus.summable_norm_psi11_term`, `QCalculus.summable_psi11_term`,
  `QCalculus.psi11_ramanujan`.
* Non-vacuity and sharpness witnesses:
  `QCalculus.psi11_ramanujan_witness`, `QCalculus.not_summable_psi11_at_q_zero`,
  `QCalculus.not_summable_psi11_at_inner_boundary`.

## References

* Shruthi C. Bhat, B. R. Srivatsa Kumar, *On a new modular equation of degree five and
  Eisenstein series identities of associated levels*, arXiv:2604.22267 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Topology

namespace QCalculus

/-! ### Integer-indexed $q$-Pochhammer symbols and algebraic identities -/

section QPochhammerZ

variable {K : Type*} [Field K]

/-- The integer-indexed $q$-Pochhammer symbol $(a; q)_n$ over a field `K`, defined as $(a; q)_m$
for $n = m \ge 0$ and $\bigl((a q^{-m}; q)_m\bigr)^{-1}$ for $n = -m < 0$. -/
def qPochhammerZ (a q : K) : ℤ → K
  | Int.ofNat m => TauCeti.qPochhammer a q m
  | Int.negSucc m => (TauCeti.qPochhammer (a * q ^ (-(m + 1 : ℤ))) q (m + 1))⁻¹

/-- Explicit structural definition of `qPochhammerZ`. -/
theorem qPochhammerZ_def (a q : K) (n : ℤ) :
    qPochhammerZ a q n =
      match n with
      | Int.ofNat m => TauCeti.qPochhammer a q m
      | Int.negSucc m => (TauCeti.qPochhammer (a * q ^ (-(m + 1 : ℤ))) q (m + 1))⁻¹ := by
  rfl

/-- Compatibility of `qPochhammerZ` with `TauCeti.qPochhammer` on natural-number casts. -/
@[simp, grind =]
theorem qPochhammerZ_natCast (a q : K) (m : ℕ) :
    qPochhammerZ a q (m : ℤ) = TauCeti.qPochhammer a q m := by
  rfl

/-- Evaluation $(a; q)_0 = 1$. -/
@[simp, grind =]
theorem qPochhammerZ_zero (a q : K) : qPochhammerZ a q 0 = 1 := by
  simpa using qPochhammerZ_natCast a q 0

/-- Evaluation $(a; q)_1 = 1 - a$. -/
@[simp, grind =]
theorem qPochhammerZ_one (a q : K) : qPochhammerZ a q 1 = 1 - a := by
  simpa using qPochhammerZ_natCast a q 1

/-- Evaluation of `qPochhammerZ` at negated natural numbers:
$(a; q)_{-m} = \bigl((a q^{-m}; q)_m\bigr)^{-1}$ for every $m \in \mathbb{N}$. -/
theorem qPochhammerZ_neg_natCast (a q : K) (m : ℕ) :
    qPochhammerZ a q (-(m : ℤ)) = (TauCeti.qPochhammer (a * q ^ (-(m : ℤ))) q m)⁻¹ := by
  cases m with
  | zero => simp
  | succ k =>
    have heq : -(((k + 1 : ℕ) : ℤ)) = Int.negSucc k := rfl
    rw [heq, qPochhammerZ_def]
    dsimp only
    congr 3

/-- Evaluation $(a; q)_{-1} = (1 - a q^{-1})^{-1}$. -/
@[simp, grind =]
theorem qPochhammerZ_neg_one (a q : K) : qPochhammerZ a q (-1) = (1 - a * q⁻¹)⁻¹ := by
  simpa using qPochhammerZ_neg_natCast a q 1

/-- Vanishing-parameter evaluation $(0; q)_n = 1$ for all $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem qPochhammerZ_zero_left (q : K) (n : ℤ) : qPochhammerZ 0 q n = 1 := by
  cases n with
  | ofNat m => simp [qPochhammerZ_def]
  | negSucc m => simp [qPochhammerZ_def]

private lemma qPochhammer_mul_inv_pow_eq_prod_sub {q : K} (hq : q ≠ 0) (b : K) (m : ℕ) :
    TauCeti.qPochhammer (b * (q ^ m)⁻¹) q m =
      (-1 : K) ^ m * (q ^ m * q ^ m.choose 2)⁻¹ *
        ∏ j ∈ Finset.range m, (b - q ^ (j + 1)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ', Finset.prod_range_succ]
    have hshift : b * (q ^ (n + 1))⁻¹ * q = b * (q ^ n)⁻¹ := by
      rw [pow_succ, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hq, mul_one]
    have hfirst : 1 - b * (q ^ (n + 1))⁻¹ = (-1 : K) * (q ^ (n + 1))⁻¹ * (b - q ^ (n + 1)) := by
      have hqn : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hq
      field_simp [hqn]
      ring
    have hcho : (n + 1).choose 2 = n + n.choose 2 := by
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ n 1
    rw [hshift, ih, hfirst, hcho, pow_succ (-1 : K), pow_succ q n, pow_add q n (n.choose 2)]
    simp only [mul_inv]
    ring

/-- Negative-index inversion formula
$(a; q)_{-m} = \frac{(-q / a)^m q^{\binom{m}{2}}}{(q / a; q)_m}$ for $q \ne 0$ and $a \ne 0$. -/
theorem qPochhammerZ_neg_natCast_eq_div {a q : K} (hq : q ≠ 0) (ha : a ≠ 0) (m : ℕ) :
    qPochhammerZ a q (-(m : ℤ)) =
      (-q / a) ^ m * q ^ m.choose 2 / TauCeti.qPochhammer (q / a) q m := by
  rw [qPochhammerZ_neg_natCast, zpow_neg, zpow_natCast,
    QCalculus.qPochhammer_mul_inv_pow_eq hq ha m]
  have hcho : (m + 1).choose 2 = m + m.choose 2 := by
    simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ m 1
  have hneg : ((-1 : K) ^ m)⁻¹ = (-1 : K) ^ m := by
    rw [← inv_pow, inv_neg, inv_one]
  rw [hcho, pow_add, mul_inv, mul_inv, mul_inv, inv_inv, hneg, div_eq_mul_inv]
  have hpow : (-q / a) ^ m = (-1 : K) ^ m * (a ^ m)⁻¹ * q ^ m := by
    rw [neg_div, ← neg_one_mul, mul_pow, div_pow, div_eq_mul_inv]
    ring
  rw [hpow]
  ring

/-- Ratio of negative-index $q$-Pochhammer symbols in factored product form, valid for every
$b \in K$ (including $b = 0$ and $b = q^{k + 1}$):
$\frac{(a; q)_{-m}}{(b; q)_{-m}} = \frac{\prod_{j = 0}^{m - 1} (b - q^{j + 1})}{(q / a; q)_m a^m}$
when $q \ne 0$ and $a \ne 0$. -/
theorem qPochhammerZ_neg_natCast_div_eq_prod {a q : K} (hq : q ≠ 0) (ha : a ≠ 0)
    (b : K) (m : ℕ) :
    qPochhammerZ a q (-(m : ℤ)) / qPochhammerZ b q (-(m : ℤ)) =
      (∏ j ∈ Finset.range m, (b - q ^ (j + 1))) /
        (TauCeti.qPochhammer (q / a) q m * a ^ m) := by
  rw [div_eq_mul_inv, qPochhammerZ_neg_natCast_eq_div hq ha m, qPochhammerZ_neg_natCast b q m,
    inv_inv, zpow_neg, zpow_natCast, qPochhammer_mul_inv_pow_eq_prod_sub hq b m]
  have hqm : q ^ m ≠ 0 := pow_ne_zero m hq
  have hqc : q ^ (m.choose 2) ≠ 0 := pow_ne_zero (m.choose 2) hq
  have hneg : (-q / a) ^ m * (-1 : K) ^ m = q ^ m * (a ^ m)⁻¹ := by
    rw [neg_div, ← neg_one_mul, mul_pow, div_pow,
      show (-1 : K) ^ m * (q ^ m / a ^ m) * (-1 : K) ^ m =
        ((-1 : K) * (-1 : K)) ^ m * (q ^ m * (a ^ m)⁻¹) by
          rw [mul_pow, div_eq_mul_inv]; ring]
    simp
  calc
    (-q / a) ^ m * q ^ m.choose 2 / TauCeti.qPochhammer (q / a) q m *
        ((-1 : K) ^ m * (q ^ m * q ^ m.choose 2)⁻¹ *
          ∏ j ∈ Finset.range m, (b - q ^ (j + 1)))
      = ((-q / a) ^ m * (-1 : K) ^ m) *
          ((q ^ m)⁻¹ * (q ^ m.choose 2 * (q ^ m.choose 2)⁻¹)) *
          (∏ j ∈ Finset.range m, (b - q ^ (j + 1))) *
          (TauCeti.qPochhammer (q / a) q m)⁻¹ := by
        rw [div_eq_mul_inv, mul_inv]; ring
    _ = (∏ j ∈ Finset.range m, (b - q ^ (j + 1))) /
          (TauCeti.qPochhammer (q / a) q m * a ^ m) := by
        rw [hneg, mul_inv_cancel₀ hqc, mul_one,
          show q ^ m * (a ^ m)⁻¹ * (q ^ m)⁻¹ = (q ^ m * (q ^ m)⁻¹) * (a ^ m)⁻¹ by ring,
          mul_inv_cancel₀ hqm, one_mul]
        simp only [div_eq_mul_inv, mul_inv]
        ring

/-- Ratio of negative-index $q$-Pochhammer symbols when $q \ne 0$, $a \ne 0$, and $b \ne 0$:
$\frac{(a; q)_{-m}}{(b; q)_{-m}} = \frac{(q / b; q)_m}{(q / a; q)_m} (b / a)^m$. -/
theorem qPochhammerZ_neg_natCast_div {a b q : K} (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (m : ℕ) :
    qPochhammerZ a q (-(m : ℤ)) / qPochhammerZ b q (-(m : ℤ)) =
      (TauCeti.qPochhammer (q / b) q m / TauCeti.qPochhammer (q / a) q m) * (b / a) ^ m := by
  rw [qPochhammerZ_neg_natCast_div_eq_prod hq ha b m]
  have hprod : (∏ j ∈ Finset.range m, (b - q ^ (j + 1))) =
      b ^ m * TauCeti.qPochhammer (q / b) q m := by
    have hbm : b ^ m = ∏ _ ∈ Finset.range m, b := by simp
    rw [TauCeti.qPochhammer_def, hbm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
    field_simp [hb]
  rw [hprod, div_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Shift law $(a; q)_{j - k} = (a; q)_{-k} (a q^{-k}; q)_j$ for $j, k \in \mathbb{N}$ when
$q \ne 0$ and $(a q^{-k}; q)_k \ne 0$. -/
theorem qPochhammerZ_sub_natCast {a q : K} (hq : q ≠ 0) {j k : ℕ}
    (hk : TauCeti.qPochhammer (a * q ^ (-(k : ℤ))) q k ≠ 0) :
    qPochhammerZ a q ((j : ℤ) - (k : ℤ)) =
      qPochhammerZ a q (-(k : ℤ)) * TauCeti.qPochhammer (a * q ^ (-(k : ℤ))) q j := by
  rw [qPochhammerZ_neg_natCast]
  by_cases hkj : k ≤ j
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    have hsub : ((k + d : ℕ) : ℤ) - (k : ℤ) = (d : ℤ) := by omega
    have hshift : a * q ^ (-(k : ℤ)) * q ^ k = a := by
      rw [mul_assoc, ← zpow_natCast q k, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, mul_one]
    rw [hsub, qPochhammerZ_natCast, TauCeti.qPochhammer_add, hshift,
      inv_mul_cancel_left₀ hk]
  · push Not at hkj
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkj.le
    have hsub : (j : ℤ) - (k : ℤ) = -(m : ℤ) := by omega
    have hshift : a * q ^ (-(k : ℤ)) * q ^ j = a * q ^ (-(m : ℤ)) := by
      rw [mul_assoc, ← zpow_natCast q j, ← zpow_add₀ hq]
      congr 2
      omega
    have hfac : TauCeti.qPochhammer (a * q ^ (-(k : ℤ))) q k =
        TauCeti.qPochhammer (a * q ^ (-(k : ℤ))) q j *
          TauCeti.qPochhammer (a * q ^ (-(m : ℤ))) q m := by
      rw [← hshift, ← TauCeti.qPochhammer_add, ← hm]
    have hj_ne : TauCeti.qPochhammer (a * q ^ (-(k : ℤ))) q j ≠ 0 :=
      left_ne_zero_of_mul (hfac ▸ hk)
    rw [hsub, qPochhammerZ_neg_natCast, hfac, mul_inv]
    field_simp [hj_ne]

/-- One-step parameter ratio $\frac{(a; q)_n}{(a q; q)_n} = \frac{1 - a}{1 - a q^n}$ for all
$n \in \mathbb{Z}$ when $q \ne 0$ and $a q^k \ne 1$ for every $k \in \mathbb{Z}$. -/
theorem qPochhammerZ_div_mul_self {a q : K} (hq : q ≠ 0) (ha : ∀ k : ℤ, a * q ^ k ≠ 1)
    (n : ℤ) :
    qPochhammerZ a q n / qPochhammerZ (a * q) q n = (1 - a) / (1 - a * q ^ n) := by
  cases n with
  | ofNat m =>
    have heq : (Int.ofNat m : ℤ) = (m : ℤ) := rfl
    rw [heq, qPochhammerZ_natCast, qPochhammerZ_natCast, zpow_natCast]
    have hrel : TauCeti.qPochhammer a q m * (1 - a * q ^ m) =
        (1 - a) * TauCeti.qPochhammer (a * q) q m := by
      rw [← TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ']
    have hden1 : TauCeti.qPochhammer (a * q) q m ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _
      rw [mul_assoc, ← pow_succ', ← zpow_natCast]
      exact ha (j + 1 : ℕ)
    have hden2 : 1 - a * q ^ m ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using ha m))
    rw [div_eq_div_iff hden1 hden2, hrel]
  | negSucc m =>
    have heq : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    set M : ℕ := m + 1
    rw [heq, qPochhammerZ_neg_natCast, qPochhammerZ_neg_natCast]
    set u : K := a * q ^ (-(M : ℤ))
    have huq : a * q * q ^ (-(M : ℤ)) = u * q := by simp only [u]; ring
    have huM : u * q ^ M = a := by
      simp only [u]
      rw [mul_assoc, ← zpow_natCast q M, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, mul_one]
    have hrel : TauCeti.qPochhammer u q M * (1 - a) =
        (1 - u) * TauCeti.qPochhammer (u * q) q M := by
      rw [← huM, ← TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ']
    have hu_ne : TauCeti.qPochhammer u q M ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _
      simp only [u]
      rw [mul_assoc, ← zpow_natCast q j, ← zpow_add₀ hq]
      exact ha (-(M : ℤ) + (j : ℤ))
    have huq_ne : TauCeti.qPochhammer (u * q) q M ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _
      have hexp : u * q * q ^ j = a * q ^ (-(M : ℤ) + 1 + (j : ℤ)) := by
        simp only [u]
        rw [zpow_add₀ hq, zpow_add₀ hq, zpow_one, zpow_natCast]
        ring
      rw [hexp]
      exact ha (-(M : ℤ) + 1 + (j : ℤ))
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm (ha (-(M : ℤ))))
    rw [huq, inv_div_inv, div_eq_div_iff hu_ne h1u]
    linear_combination -hrel

/-- Degenerate vanishing $(q^{k + 1}; q)_{-m} = 0$ for $m \ge k + 1$ when $q \ne 0$ (via field
inversion $0^{-1} = 0$). -/
theorem qPochhammerZ_pow_succ_neg_natCast_eq_zero {q : K} (hq : q ≠ 0) {k m : ℕ}
    (hkm : k + 1 ≤ m) :
    qPochhammerZ (q ^ (k + 1)) q (-(m : ℤ)) = 0 := by
  rw [qPochhammerZ_neg_natCast, inv_eq_zero, TauCeti.qPochhammer_def]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (show m - (k + 1) < m by omega)) ?_
  rw [← zpow_natCast q (k + 1), ← zpow_natCast q (m - (k + 1)), ← zpow_add₀ hq,
    ← zpow_add₀ hq]
  have hexp : ((k + 1 : ℕ) : ℤ) + -(m : ℤ) + ((m - (k + 1) : ℕ) : ℤ) = 0 := by omega
  rw [hexp, zpow_zero, sub_self]

/-- Termination of reciprocal negative-index $q$-Pochhammer symbols at $b = q^{k + 1}$:
$\bigl((q^{k + 1}; q)_{-m}\bigr)^{-1} = 0$ for $m \ge k + 1$ and $q \ne 0$. -/
theorem inv_qPochhammerZ_pow_succ_neg_natCast_eq_zero {q : K} (hq : q ≠ 0) {k m : ℕ}
    (hkm : k + 1 ≤ m) :
    (qPochhammerZ (q ^ (k + 1)) q (-(m : ℤ)))⁻¹ = 0 := by
  rw [qPochhammerZ_pow_succ_neg_natCast_eq_zero hq hkm, inv_zero]

end QPochhammerZ

/-! ### Bilateral basic hypergeometric series -/

section BilateralHypergeom

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The $n$-th term ($n \in \mathbb{Z}$) of the Gasper--Rahman bilateral basic hypergeometric
series ${}_r\psi_s(a_1, \dots, a_r; b_1, \dots, b_s; q, z)$:
$\frac{(a_1, \dots, a_r; q)_n}{(b_1, \dots, b_s; q)_n}
\bigl((-1)^n q^{n(n - 1)/2}\bigr)^{s - r} z^n$. -/
noncomputable def bilateralBasicHypergeomTerm {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q z : 𝕜) (n : ℤ) : 𝕜 :=
  (∏ i, qPochhammerZ (a i) q n) / (∏ j, qPochhammerZ (b j) q n) *
    ((-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2)) ^ ((s : ℤ) - (r : ℤ)) * z ^ n

/-- Explicit formula for `bilateralBasicHypergeomTerm`. -/
theorem bilateralBasicHypergeomTerm_def {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q z : 𝕜) (n : ℤ) :
    bilateralBasicHypergeomTerm a b q z n =
      (∏ i, qPochhammerZ (a i) q n) / (∏ j, qPochhammerZ (b j) q n) *
        ((-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2)) ^ ((s : ℤ) - (r : ℤ)) * z ^ n := by
  rfl

/-- Evaluation of the $0$-th bilateral hypergeometric term to $1$. -/
@[simp, grind =]
theorem bilateralBasicHypergeomTerm_zero {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q z : 𝕜) :
    bilateralBasicHypergeomTerm a b q z 0 = 1 := by
  simp [bilateralBasicHypergeomTerm_def]

/-- When the numerator and denominator parameter tuples have equal length ($r = s$), the
quadratic base factor equals $1$. -/
@[simp, grind =]
theorem bilateralBasicHypergeomTerm_eq_of_eq {r : ℕ} (a b : Fin r → 𝕜) (q z : 𝕜) (n : ℤ) :
    bilateralBasicHypergeomTerm a b q z n =
      (∏ i, qPochhammerZ (a i) q n) / (∏ j, qPochhammerZ (b j) q n) * z ^ n := by
  simp [bilateralBasicHypergeomTerm_def]

/-- Gasper--Rahman bilateral basic hypergeometric series
${}_r\psi_s(a_1, \dots, a_r; b_1, \dots, b_s; q, z) = \sum_{n \in \mathbb{Z}} \cdots$ over `𝕜`. -/
noncomputable def bilateralBasicHypergeom {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q z : 𝕜) : 𝕜 :=
  ∑' n : ℤ, bilateralBasicHypergeomTerm a b q z n

/-- Explicit `tsum` expansion of `bilateralBasicHypergeom`. -/
theorem bilateralBasicHypergeom_def {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q z : 𝕜) :
    bilateralBasicHypergeom a b q z = ∑' n : ℤ, bilateralBasicHypergeomTerm a b q z n := by
  rfl

/-- Bilateral basic hypergeometric specialization ${}_1\psi_1(a; b; q, z)$. -/
noncomputable def psi11 (a b q z : 𝕜) : 𝕜 :=
  bilateralBasicHypergeom ![a] ![b] q z

/-- Explicit definition of `psi11` via `bilateralBasicHypergeom`. -/
theorem psi11_def (a b q z : 𝕜) : psi11 a b q z = bilateralBasicHypergeom ![a] ![b] q z := by
  rfl

/-- Explicit bilateral `tsum` expansion of ${}_1\psi_1(a; b; q, z)$. -/
@[simp, grind =]
theorem psi11_eq_tsum (a b q z : 𝕜) :
    psi11 a b q z = ∑' n : ℤ, qPochhammerZ a q n / qPochhammerZ b q n * z ^ n := by
  rw [psi11_def, bilateralBasicHypergeom_def]
  refine tsum_congr fun n ↦ ?_
  simp

end BilateralHypergeom

/-! ### Norm-summability of ${}_1\psi_1$ over complete normed fields -/

section SummabilityPsi11

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma exists_geometric_bound_prod_sub_pow {q : 𝕜} (hq : ‖q‖ < 1) {r R : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) :
    ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ w : 𝕜, ‖w‖ ≤ r → ∀ m : ℕ,
      ‖∏ j ∈ Finset.range m, (w - q ^ (j + 1))‖ / R ^ m ≤ C * ρ ^ m := by
  have hR0 : 0 < R := lt_of_le_of_lt hr0 hrR
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < (R - r) / 2) hq
  set ρ : ℝ := (R + r) / (2 * R)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt : ρ < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  set A : ℝ := max 1 ((r + 1) / (R * ρ))
  have hA1 : 1 ≤ A := le_max_left _ _
  refine ⟨A ^ J, by positivity, ρ, ⟨hρ_pos, hρ_lt⟩, fun w hw m ↦ ?_⟩
  let c : ℕ → ℝ := fun j ↦ if j < J then A else 1
  have hterm : ∀ j : ℕ, ‖w - q ^ (j + 1)‖ ≤ c j * ρ * R := by
    intro j
    have hqj_le_one : ‖q ^ (j + 1)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg q) hq.le
    dsimp only [c]
    split_ifs with hj
    · have hRρ : R * ρ = (R + r) / 2 := by
        simp only [ρ]
        field_simp [hR0.ne']
      have hRρ_pos : 0 < R * ρ := by linarith
      have hr1 : r + 1 ≤ A * (R * ρ) := by
        calc
          r + 1 = ((r + 1) / (R * ρ)) * (R * ρ) := by field_simp [hRρ_pos.ne']
          _ ≤ A * (R * ρ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hRρ_pos.le
      calc
        ‖w - q ^ (j + 1)‖ ≤ ‖w‖ + ‖q ^ (j + 1)‖ := norm_sub_le _ _
        _ ≤ r + 1 := add_le_add hw hqj_le_one
        _ ≤ A * (R * ρ) := hr1
        _ = A * ρ * R := by ring
    · rw [one_mul]
      have hJle : J ≤ j + 1 := by omega
      have hqj_le : ‖q ^ (j + 1)‖ ≤ (R - r) / 2 := by
        rw [norm_pow]
        exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le hJle).trans hJ.le
      calc
        ‖w - q ^ (j + 1)‖ ≤ ‖w‖ + ‖q ^ (j + 1)‖ := norm_sub_le _ _
        _ ≤ r + (R - r) / 2 := add_le_add hw hqj_le
        _ = ρ * R := by
          simp only [ρ]
          field_simp [hR0.ne']
          ring
  have hprod_norm : ‖∏ j ∈ Finset.range m, (w - q ^ (j + 1))‖ ≤
      (∏ j ∈ Finset.range m, c j) * ρ ^ m * R ^ m := by
    calc
      ‖∏ j ∈ Finset.range m, (w - q ^ (j + 1))‖
        = ∏ j ∈ Finset.range m, ‖w - q ^ (j + 1)‖ := norm_prod _ _
      _ ≤ ∏ j ∈ Finset.range m, (c j * ρ * R) := by
        gcongr with j
        exact hterm j
      _ = (∏ j ∈ Finset.range m, c j) * ρ ^ m * R ^ m := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.prod_const, Finset.card_range]
  have hprod_c : ∏ j ∈ Finset.range m, c j ≤ A ^ J := by
    simp only [c, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    refine pow_le_pow_right₀ hA1 ?_
    calc
      ({j ∈ Finset.range m | j < J}).card ≤ (Finset.range J).card := by
        refine Finset.card_le_card fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        exact Finset.mem_range.mpr hj.2
      _ = J := Finset.card_range J
  rw [div_le_iff₀ (pow_pos hR0 m)]
  calc
    ‖∏ j ∈ Finset.range m, (w - q ^ (j + 1))‖ ≤
        (∏ j ∈ Finset.range m, c j) * ρ ^ m * R ^ m := hprod_norm
    _ ≤ A ^ J * ρ ^ m * R ^ m := by gcongr

/-- Absolute summability of Ramanujan's ${}_1\psi_1$ series on the annulus
$\lVert b / a \rVert < \lVert z \rVert < 1$ over any complete normed field `𝕜`. -/
theorem summable_norm_psi11_term {a b q z : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hbz : ‖b / a‖ < ‖z‖) (hz : ‖z‖ < 1) (hb_inf : TauCeti.qPochhammerInf b q ≠ 0)
    (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    Summable fun n : ℤ ↦ ‖qPochhammerZ a q n / qPochhammerZ b q n * z ^ n‖ := by
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · set Ca : ℝ := Real.exp (‖a‖ / (1 - ‖q‖))
    set Cb : ℝ := (1 + ‖b‖) * Real.exp (‖b‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf b q‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (Ca * Cb))
    rw [qPochhammerZ_natCast, qPochhammerZ_natCast, zpow_natCast, div_eq_mul_inv,
      norm_mul, norm_mul, norm_pow]
    have h1 := QCalculus.norm_qPochhammer_le_exp a hq m
    have h2 := QCalculus.norm_inv_qPochhammer_le hq hb_inf m
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_nonneg _)) (pow_nonneg (norm_nonneg z) m)
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hbz_norm : ‖b‖ < ‖a * z‖ := by
      have hba : ‖b‖ / ‖a‖ < ‖z‖ := by simpa [norm_div] using hbz
      rw [norm_mul, mul_comm]
      exact (div_lt_iff₀ ha_pos).mp hba
    obtain ⟨C, hC0, ρ, hρ, hbound⟩ :=
      exists_geometric_bound_prod_sub_pow hq (norm_nonneg b) hbz_norm
    set Cqa : ℝ :=
      (1 + ‖q / a‖) * Real.exp (‖q / a‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf (q / a) q‖
    have hCqa0 : 0 ≤ Cqa := by positivity
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (((summable_geometric_of_lt_one hρ.1.le hρ.2).comp_injective
        (add_left_injective 1)).mul_left (Cqa * C))
    have hcast : -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hcast, qPochhammerZ_neg_natCast_div_eq_prod hq0 ha0 b (m + 1), zpow_neg, zpow_natCast]
    have hrew :
        (∏ j ∈ Finset.range (m + 1), (b - q ^ (j + 1))) /
            (TauCeti.qPochhammer (q / a) q (m + 1) * a ^ (m + 1)) * (z ^ (m + 1))⁻¹ =
          (TauCeti.qPochhammer (q / a) q (m + 1))⁻¹ *
            ((∏ j ∈ Finset.range (m + 1), (b - q ^ (j + 1))) / (a * z) ^ (m + 1)) := by
      simp only [div_eq_mul_inv, mul_pow, mul_inv]
      ring
    rw [hrew, norm_mul, norm_div, norm_pow]
    have hqa_le := QCalculus.norm_inv_qPochhammer_le hq hqa_inf (m + 1)
    have hprod_le := hbound b le_rfl (m + 1)
    dsimp only [Function.comp_apply]
    calc
      ‖(TauCeti.qPochhammer (q / a) q (m + 1))⁻¹‖ *
          (‖∏ j ∈ Finset.range (m + 1), (b - q ^ (j + 1))‖ / ‖a * z‖ ^ (m + 1))
        ≤ Cqa * (C * ρ ^ (m + 1)) :=
        mul_le_mul hqa_le hprod_le (by positivity) hCqa0
      _ = Cqa * C * ρ ^ (m + 1) := by ring

/-- Summability of Ramanujan's ${}_1\psi_1$ series on the annulus
$\lVert b / a \rVert < \lVert z \rVert < 1$ over any complete normed field `𝕜`. -/
theorem summable_psi11_term {a b q z : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hbz : ‖b / a‖ < ‖z‖) (hz : ‖z‖ < 1) (hb_inf : TauCeti.qPochhammerInf b q ≠ 0)
    (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    Summable fun n : ℤ ↦ qPochhammerZ a q n / qPochhammerZ b q n * z ^ n :=
  (summable_norm_psi11_term hq0 hq ha0 hbz hz hb_inf hqa_inf).of_norm

end SummabilityPsi11

/-! ### Bridge to Ramanujan's ${}_1\psi_1$ summation (`RamanujanPsi11`) -/

section RamanujanPsi11Bridge

private lemma qPochhammerZ_div_eq_psi11Ratio {a b q : ℂ} (hq0 : q ≠ 0) (ha0 : a ≠ 0) (n : ℤ) :
    qPochhammerZ a q n / qPochhammerZ b q n = psi11Ratio a b q n := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, qPochhammerZ_natCast, qPochhammerZ_natCast, psi11Ratio_ofNat]
  | negSucc m =>
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [psi11Ratio_negSucc, hneg, qPochhammerZ_neg_natCast_div_eq_prod hq0 ha0 b (m + 1)]
    have hqa : TauCeti.qPochhammer (q / a) q (m + 1) * a ^ (m + 1) =
        ∏ j ∈ Finset.range (m + 1), (a - q ^ (j + 1)) := by
      rw [TauCeti.qPochhammer_def,
        show a ^ (m + 1) = ∏ _j ∈ Finset.range (m + 1), a by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      field_simp [ha0]
    have hsign_num : (∏ j ∈ Finset.range (m + 1), (b - q ^ (j + 1))) =
        (-1 : ℂ) ^ (m + 1) * ∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - b) := by
      rw [show (-1 : ℂ) ^ (m + 1) = ∏ _j ∈ Finset.range (m + 1), (-1 : ℂ) by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    have hsign_den : (∏ j ∈ Finset.range (m + 1), (a - q ^ (j + 1))) =
        (-1 : ℂ) ^ (m + 1) * ∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - a) := by
      rw [show (-1 : ℂ) ^ (m + 1) = ∏ _j ∈ Finset.range (m + 1), (-1 : ℂ) by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hqa, hsign_num, hsign_den,
      mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]

/-- **Ramanujan's ${}_1\psi_1$ summation formula** stated directly on `QCalculus.psi11`:
for $a, b, q, z \in \mathbb{C}$ with $0 < \lVert q \rVert < 1$, $a \ne 0$,
$\lVert b / a \rVert < \lVert z \rVert < 1$, $(b; q)_\infty \ne 0$, and $(q / a; q)_\infty \ne 0$,
\[
  {}_1\psi_1(a; b; q, z)
  = \frac{(a z; q)_\infty (b / a; q)_\infty (q / (a z); q)_\infty (q; q)_\infty}
         {(z; q)_\infty (b; q)_\infty (q / a; q)_\infty (b / (a z); q)_\infty}.
\] -/
theorem psi11_ramanujan {a b q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hbz : ‖b / a‖ < ‖z‖) (hz : ‖z‖ < 1) (hb_inf : TauCeti.qPochhammerInf b q ≠ 0)
    (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    psi11 a b q z =
      TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (b / a) q *
        TauCeti.qPochhammerInf (q / (a * z)) q * TauCeti.qPochhammerInf q q /
        (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf b q *
          TauCeti.qPochhammerInf (q / a) q * TauCeti.qPochhammerInf (b / (a * z)) q) := by
  have hbz' : ‖b‖ < ‖a * z‖ := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr ha0)] at hbz
    simpa [norm_mul, mul_comm] using hbz
  rw [psi11_eq_tsum,
    tsum_congr fun n ↦ by rw [qPochhammerZ_div_eq_psi11Ratio hq0 ha0 n],
    tsum_ramanujan_psi11 hq0 hq ha0 hbz' hz hb_inf hqa_inf]
  ring

end RamanujanPsi11Bridge

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete evaluation and nonvanishing witness for Ramanujan's ${}_1\psi_1$ summation at
$a = -1$, $b = -1 / 4$, $q = 1 / 4$, and $z = 1 / 2$. -/
theorem psi11_ramanujan_witness :
    psi11 (-1 : ℂ) (-1 / 4) (1 / 4) (1 / 2) =
      TauCeti.qPochhammerInf (-1 / 2 : ℂ) (1 / 4) ^ 2 *
        TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4) ^ 2 /
        (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 4) ^ 2 *
          TauCeti.qPochhammerInf (-1 / 4 : ℂ) (1 / 4) ^ 2) ∧
      psi11 (-1 : ℂ) (-1 / 4) (1 / 4) (1 / 2) ≠ 0 := by
  have hq0 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have ha0 : (-1 : ℂ) ≠ 0 := by norm_num
  have hbz : ‖(-1 / 4 : ℂ) / (-1)‖ < ‖(1 / 2 : ℂ)‖ := by norm_num
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hnhalf : TauCeti.qPochhammerInf (-1 / 2 : ℂ) (1 / 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hphalf : TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hnquarter : TauCeti.qPochhammerInf (-1 / 4 : ℂ) (1 / 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hpquarter : TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hqa_inf : TauCeti.qPochhammerInf ((1 / 4 : ℂ) / (-1)) (1 / 4) ≠ 0 := by
    rw [show (1 / 4 : ℂ) / (-1) = -1 / 4 by ring]
    exact hnquarter
  have heval := psi11_ramanujan hq0 hq ha0 hbz hz hnquarter hqa_inf
  have hsimp :
      TauCeti.qPochhammerInf ((-1 : ℂ) * (1 / 2)) (1 / 4) *
          TauCeti.qPochhammerInf ((-1 / 4 : ℂ) / (-1)) (1 / 4) *
          TauCeti.qPochhammerInf ((1 / 4 : ℂ) / ((-1) * (1 / 2))) (1 / 4) *
          TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4) /
          (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 4) *
            TauCeti.qPochhammerInf (-1 / 4 : ℂ) (1 / 4) *
            TauCeti.qPochhammerInf ((1 / 4 : ℂ) / (-1)) (1 / 4) *
            TauCeti.qPochhammerInf ((-1 / 4 : ℂ) / ((-1) * (1 / 2))) (1 / 4)) =
        TauCeti.qPochhammerInf (-1 / 2 : ℂ) (1 / 4) ^ 2 *
          TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4) ^ 2 /
          (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 4) ^ 2 *
            TauCeti.qPochhammerInf (-1 / 4 : ℂ) (1 / 4) ^ 2) := by
    rw [show (-1 : ℂ) * (1 / 2) = -1 / 2 by ring,
      show (-1 / 4 : ℂ) / (-1) = 1 / 4 by ring,
      show (1 / 4 : ℂ) / (-1 / 2) = -1 / 2 by ring,
      show (1 / 4 : ℂ) / (-1) = -1 / 4 by ring,
      show (-1 / 4 : ℂ) / (-1 / 2) = 1 / 2 by ring]
    ring
  rw [hsimp] at heval
  refine ⟨heval, ?_⟩
  rw [heval]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hnhalf) (pow_ne_zero 2 hpquarter))
    (mul_ne_zero (pow_ne_zero 2 hphalf) (pow_ne_zero 2 hnquarter))

/-- Sharpness of $q \ne 0$: at $q = 0$, $a = 1$, $b = 0$, and $z = 1 / 2$, the bilateral
${}_1\psi_1$ series fails to be summable because the negative-index terms grow as $2^m$. -/
theorem not_summable_psi11_at_q_zero :
    ¬ Summable fun n : ℤ ↦ qPochhammerZ (1 : ℂ) 0 n / qPochhammerZ 0 0 n * (1 / 2 : ℂ) ^ n := by
  intro hf
  have hneg : Summable fun m : ℕ ↦
      qPochhammerZ (1 : ℂ) 0 (Int.negSucc m) / qPochhammerZ 0 0 (Int.negSucc m) *
        (1 / 2 : ℂ) ^ (Int.negSucc m) :=
    hf.comp_injective fun _ _ h ↦ Int.negSucc.inj h
  have hlim : Filter.Tendsto (fun m : ℕ ↦
      ‖qPochhammerZ (1 : ℂ) 0 (Int.negSucc m) / qPochhammerZ 0 0 (Int.negSucc m) *
        (1 / 2 : ℂ) ^ (Int.negSucc m)‖) Filter.atTop (nhds 0) :=
    hneg.norm.tendsto_atTop_zero
  have hge : ∀ m : ℕ, (1 : ℝ) ≤
      ‖qPochhammerZ (1 : ℂ) 0 (Int.negSucc m) / qPochhammerZ 0 0 (Int.negSucc m) *
        (1 / 2 : ℂ) ^ (Int.negSucc m)‖ := by
    intro m
    have hz0 : (0 : ℂ) ^ (-((m : ℤ) + 1)) = 0 := zero_zpow _ (by omega)
    have hnum : qPochhammerZ (1 : ℂ) 0 (Int.negSucc m) = 1 := by
      rw [qPochhammerZ_def]
      dsimp only
      rw [hz0]
      simp
    have hpow : (1 / 2 : ℂ) ^ (Int.negSucc m) = (2 : ℂ) ^ (m + 1) := by
      have heq : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
      rw [heq, zpow_neg, zpow_natCast, ← inv_pow]
      norm_num
    rw [hnum, qPochhammerZ_zero_left, hpow, div_one, one_mul, norm_pow]
    simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m + 1)
  have h10 : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall hge)
  linarith

/-- Sharpness of the inner annulus bound $\lVert b / a \rVert < \lVert z \rVert$: at $q = 1 / 4$,
$a = -1$, $b = -1 / 2$, and $z = 1 / 2$ (where $\lVert b / a \rVert = \lVert z \rVert = 1 / 2$ and
all other hypotheses of `tsum_ramanujan_psi11` hold), the bilateral ${}_1\psi_1$ series is not
summable. -/
theorem not_summable_psi11_at_inner_boundary :
    ¬ Summable fun n : ℤ ↦
      qPochhammerZ (-1 : ℂ) (1 / 4) n / qPochhammerZ (-1 / 2) (1 / 4) n *
        (1 / 2 : ℂ) ^ n := by
  intro hf
  have hq0 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have ha0 : (-1 : ℂ) ≠ 0 := by norm_num
  have hb0 : (-1 / 2 : ℂ) ≠ 0 := by norm_num
  have hneg : Summable fun m : ℕ ↦
      qPochhammerZ (-1 : ℂ) (1 / 4) (-((m + 1 : ℕ) : ℤ)) /
        qPochhammerZ (-1 / 2) (1 / 4) (-((m + 1 : ℕ) : ℤ)) *
        (1 / 2 : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) :=
    hf.comp_injective fun m₁ m₂ h ↦ by omega
  have hzero := hneg.tendsto_atTop_zero
  have hterm : ∀ m : ℕ,
      qPochhammerZ (-1 : ℂ) (1 / 4) (-((m + 1 : ℕ) : ℤ)) /
          qPochhammerZ (-1 / 2) (1 / 4) (-((m + 1 : ℕ) : ℤ)) *
          (1 / 2 : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) =
        TauCeti.qPochhammer (-1 / 2 : ℂ) (1 / 4) (m + 1) /
          TauCeti.qPochhammer (-1 / 4 : ℂ) (1 / 4) (m + 1) := by
    intro m
    rw [qPochhammerZ_neg_natCast_div hq0 ha0 hb0 (m + 1), zpow_neg, zpow_natCast]
    rw [show (1 / 4 : ℂ) / (-1 / 2) = -1 / 2 by ring,
      show (1 / 4 : ℂ) / (-1) = -1 / 4 by ring,
      show (-1 / 2 : ℂ) / (-1) = 1 / 2 by ring, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero (m + 1) (by norm_num : (1 / 2 : ℂ) ≠ 0)), mul_one]
  simp only [hterm] at hzero
  have hden_ne : TauCeti.qPochhammerInf (-1 / 4 : ℂ) (1 / 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hnum_ne : TauCeti.qPochhammerInf (-1 / 2 : ℂ) (1 / 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hlim : Filter.Tendsto (fun m : ℕ ↦
      TauCeti.qPochhammer (-1 / 2 : ℂ) (1 / 4) (m + 1) /
        TauCeti.qPochhammer (-1 / 4 : ℂ) (1 / 4) (m + 1)) Filter.atTop
      (nhds (TauCeti.qPochhammerInf (-1 / 2 : ℂ) (1 / 4) /
        TauCeti.qPochhammerInf (-1 / 4 : ℂ) (1 / 4))) :=
    ((TauCeti.tendsto_qPochhammer hq (-1 / 2 : ℂ)).comp
      (Filter.tendsto_add_atTop_nat 1)).div
      ((TauCeti.tendsto_qPochhammer hq (-1 / 4 : ℂ)).comp
        (Filter.tendsto_add_atTop_nat 1)) hden_ne
  exact div_ne_zero hnum_ne hden_ne (tendsto_nhds_unique hlim hzero)

end Witnesses

end QCalculus
