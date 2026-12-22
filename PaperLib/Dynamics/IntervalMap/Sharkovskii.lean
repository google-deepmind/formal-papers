module

public import PaperLib.Dynamics.IntervalMap.IntervalCover
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sharkovskii's Ordering and Period-Three Forcing

This module develops the dyadic decomposition $n = 2^k m$ ($m$ odd) of natural numbers,
Sharkovskii's complete linear ordering $\prec_{\mathrm{Sh}}$ on positive integers
(`Dynamics.SharkovskiiLt`, `Dynamics.SharkovskiiLe`, and the canonical positive-integer order
carrier `Dynamics.SharkovskiiPos`), the period-three interval covering dichotomy for three-point
periodic orbits of continuous real maps, itinerary forcing of all positive minimal periods from the
period-three covering pattern, and the Li--Yorke period-three theorem (`period three implies all
periods`) on $\mathbb{R}$.

## Main declarations

- `Dynamics.dyadicValuation`, `Dynamics.oddPart`,
  `Dynamics.two_pow_dyadicValuation_mul_oddPart`: the $2$-adic valuation $v_2(n)$ and odd part
  $\mathrm{odd}(n) = n / 2^{v_2(n)}$ of a natural number $n$, satisfying
  $2^{v_2(n)} \mathrm{odd}(n) = n$.
- `Dynamics.SharkovskiiLt`, `Dynamics.SharkovskiiLe`: the strict and weak Sharkovskii relations
  $n_1 \prec_{\mathrm{Sh}} n_2$ and $n_1 \preceq_{\mathrm{Sh}} n_2$ on positive integers.
- `Dynamics.SharkovskiiPos`, `Dynamics.SharkovskiiPos.toPNat`, `Dynamics.SharkovskiiPos.ofPNat`:
  canonical positive-integer carrier equipped with `LinearOrder`, `OrderBot` ($\bot = 3$),
  `OrderTop` ($\top = 1$), and `BoundedOrder`.
- `Dynamics.sharkovskiiLe_of_three`, `Dynamics.sharkovskiiLe_one`,
  `Dynamics.sharkovskiiLt_two_pow_mul_of_odd_lt`,
  `Dynamics.sharkovskiiLt_two_pow_mul_of_lt_of_odd`,
  `Dynamics.sharkovskiiLt_two_pow_of_odd`, `Dynamics.sharkovskiiLt_two_pow_of_gt`:
  extremal elements ($3$ minimum, $1$ maximum) and the four Sharkovskii tier-inequality families.
- `Dynamics.coversInterval_dichotomy_of_ordered_three_orbit`,
  `Dynamics.coversInterval_dichotomy_of_minimalPeriod_three`: period-three covering graph dichotomy
  on adjacent intervals $[a, b]$ and $[b, c]$.
- `Dynamics.exists_minimalPeriod_of_periodThreePattern`,
  `Dynamics.exists_minimalPeriod_of_periodThreePattern_disjoint`,
  `Dynamics.exists_minimalPeriod_of_adjacent_periodThreePattern_left`,
  `Dynamics.exists_minimalPeriod_of_adjacent_periodThreePattern_right`: forcing periodic points of
  every minimal period $n \ge 1$ from a period-three covering pattern.
- `Dynamics.exists_mem_Icc_minimalPeriod_of_minimalPeriod_three`,
  `Dynamics.exists_minimalPeriod_of_minimalPeriod_three`: the **Li--Yorke period-three theorem**
  locating points of every minimal period $n \ge 1$ inside the compact convex hull of a period-$3$
  orbit.

## References

* Fabrizio Masullo, Fabio Zanolin, Josep Bonet Avalos, *Folding Domain Functions (FDF): a Random
  Variable Transformation technique for the non-invertible case, with applications to RDEs*,
  arXiv:2308.03455 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Function

section DyadicDecomposition

/-- The $2$-adic valuation $v_2(n)$ of a natural number $n$, defined as the exponent of $2$ in the
prime factorization of $n$ (with $v_2(0) = 0$). -/
def dyadicValuation (n : ℕ) : ℕ := n.factorization 2

/-- Definitional characterization of `Dynamics.dyadicValuation` via `Nat.factorization`. -/
theorem dyadicValuation_def (n : ℕ) : dyadicValuation n = n.factorization 2 := rfl

/-- The $2$-adic valuation of $0$ is $0$ by convention. -/
@[simp, grind =]
theorem dyadicValuation_zero : dyadicValuation 0 = 0 := by simp [dyadicValuation]

/-- The $2$-adic valuation of $1$ is $0$. -/
@[simp, grind =]
theorem dyadicValuation_one : dyadicValuation 1 = 0 := by simp [dyadicValuation]

/-- For every $k \in \mathbb{N}$, the $2$-adic valuation of $2^k$ is $k$. -/
@[simp, grind =]
theorem dyadicValuation_two_pow (k : ℕ) : dyadicValuation (2 ^ k) = k :=
  Nat.factorization_pow_self Nat.prime_two

/-- For any odd natural number $m$ and exponent $k \in \mathbb{N}$, $v_2(2^k m) = k$. -/
theorem dyadicValuation_two_pow_mul_of_odd (k : ℕ) {m : ℕ} (hm : Odd m) :
    dyadicValuation (2 ^ k * m) = k := by
  have hm0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm).elim
  have hnot : ¬ 2 ∣ m := fun hdvd ↦ Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr hdvd)
  rw [dyadicValuation, Nat.factorization_mul (pow_ne_zero k (by decide)) hm0, add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]

/-- The odd part $\mathrm{odd}(n) = n / 2^{v_2(n)}$ of a natural number $n$ (with
$\mathrm{odd}(0) = 0$). -/
def oddPart (n : ℕ) : ℕ := ordCompl[2] n

/-- Definitional characterization of `Dynamics.oddPart` as `ordCompl[2] n`. -/
theorem oddPart_def (n : ℕ) : oddPart n = ordCompl[2] n := rfl

/-- The odd part of $0$ is $0$ by convention. -/
@[simp, grind =]
theorem oddPart_zero : oddPart 0 = 0 := by simp [oddPart]

/-- The odd part of $1$ is $1$. -/
@[simp, grind =]
theorem oddPart_one : oddPart 1 = 1 := by simp [oddPart]

/-- **Dyadic decomposition identity**: every natural number $n$ factors as
$2^{v_2(n)} \cdot \mathrm{odd}(n) = n$. -/
theorem two_pow_dyadicValuation_mul_oddPart (n : ℕ) :
    2 ^ dyadicValuation n * oddPart n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

/-- For every nonzero natural number $n$, $\mathrm{odd}(n) > 0$. -/
theorem oddPart_pos {n : ℕ} (hn : n ≠ 0) : 0 < oddPart n :=
  Nat.ordCompl_pos 2 hn

/-- For every nonzero natural number $n$, $2 \nmid \mathrm{odd}(n)$. -/
theorem not_two_dvd_oddPart {n : ℕ} (hn : n ≠ 0) : ¬ 2 ∣ oddPart n :=
  Nat.not_dvd_ordCompl Nat.prime_two hn

/-- For every nonzero natural number $n$, $\mathrm{odd}(n)$ is odd. -/
theorem odd_oddPart {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) :=
  Nat.not_even_iff_odd.mp (mt Even.two_dvd (not_two_dvd_oddPart hn))

/-- For every $k \in \mathbb{N}$, the odd part of $2^k$ is $1$. -/
@[simp, grind =]
theorem oddPart_two_pow (k : ℕ) : oddPart (2 ^ k) = 1 :=
  Nat.ordCompl_self_pow Nat.prime_two

/-- For any odd natural number $m$ and exponent $k \in \mathbb{N}$, $\mathrm{odd}(2^k m) = m$. -/
theorem oddPart_two_pow_mul_of_odd (k : ℕ) {m : ℕ} (hm : Odd m) :
    oddPart (2 ^ k * m) = m := by
  have hnot : ¬ 2 ∣ m := fun hdvd ↦ Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr hdvd)
  exact Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two hnot

/-- A natural number $n$ has odd part equal to $1$ if and only if $n = 2^{v_2(n)}$ (i.e. $n$ is a
power of $2$; note that $n = 0$ has $\mathrm{odd}(0) = 0 \ne 1$). -/
theorem oddPart_eq_one_iff {n : ℕ} :
    oddPart n = 1 ↔ n = 2 ^ dyadicValuation n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ oddPart_two_pow _⟩
  have hmul := two_pow_dyadicValuation_mul_oddPart n
  rw [h, mul_one] at hmul
  exact hmul.symm

/-- Two natural numbers with the same $2$-adic valuation and the same odd part are equal. -/
theorem eq_of_dyadicValuation_eq_of_oddPart_eq {n₁ n₂ : ℕ}
    (h₁ : dyadicValuation n₁ = dyadicValuation n₂) (h₂ : oddPart n₁ = oddPart n₂) :
    n₁ = n₂ := by
  rw [← two_pow_dyadicValuation_mul_oddPart n₁, ← two_pow_dyadicValuation_mul_oddPart n₂, h₁, h₂]

/-- The dyadic decomposition map $n \mapsto (v_2(n), \mathrm{odd}(n))$ is injective on positive
integers $\{n \in \mathbb{N} \mid 0 < n\}$. -/
theorem dyadicValuation_oddPart_injOn :
    InjOn (fun n : ℕ ↦ (dyadicValuation n, oddPart n)) {n : ℕ | 0 < n} := fun _ _ _ _ hpair ↦
  eq_of_dyadicValuation_eq_of_oddPart_eq (Prod.mk.inj hpair).1 (Prod.mk.inj hpair).2

end DyadicDecomposition

section SharkovskiiOrder

/-- **Strict Sharkovskii relation** $n_1 \prec_{\mathrm{Sh}} n_2$ on positive integers: writing
$n_i = 2^{k_i} m_i$ with $k_i = v_2(n_i)$ and $m_i = \mathrm{odd}(n_i)$ odd, $n_1$ strictly
precedes $n_2$ in Sharkovskii's ordering if $n_1, n_2 > 0$ and one of the three mutually exclusive
conditions holds:
1. $m_1 > 1$, $m_2 > 1$, and either $k_1 < k_2$, or $k_1 = k_2$ and $m_1 < m_2$;
2. $m_1 > 1$ and $m_2 = 1$;
3. $m_1 = 1$, $m_2 = 1$, and $k_2 < k_1$. -/
def SharkovskiiLt (n₁ n₂ : ℕ) : Prop :=
  0 < n₁ ∧ 0 < n₂ ∧
    ((1 < oddPart n₁ ∧ 1 < oddPart n₂ ∧
        (dyadicValuation n₁ < dyadicValuation n₂ ∨
          (dyadicValuation n₁ = dyadicValuation n₂ ∧ oddPart n₁ < oddPart n₂))) ∨
      (1 < oddPart n₁ ∧ oddPart n₂ = 1) ∨
      (oddPart n₁ = 1 ∧ oddPart n₂ = 1 ∧ dyadicValuation n₂ < dyadicValuation n₁))

/-- Definitional equality for `Dynamics.SharkovskiiLt`. -/
theorem sharkovskiiLt_def (n₁ n₂ : ℕ) :
    SharkovskiiLt n₁ n₂ =
      (0 < n₁ ∧ 0 < n₂ ∧
        ((1 < oddPart n₁ ∧ 1 < oddPart n₂ ∧
            (dyadicValuation n₁ < dyadicValuation n₂ ∨
              (dyadicValuation n₁ = dyadicValuation n₂ ∧ oddPart n₁ < oddPart n₂))) ∨
          (1 < oddPart n₁ ∧ oddPart n₂ = 1) ∨
          (oddPart n₁ = 1 ∧ oddPart n₂ = 1 ∧ dyadicValuation n₂ < dyadicValuation n₁))) := rfl

/-- Logical characterization of `Dynamics.SharkovskiiLt`. -/
@[simp, grind =]
theorem sharkovskiiLt_iff {n₁ n₂ : ℕ} :
    SharkovskiiLt n₁ n₂ ↔
      0 < n₁ ∧ 0 < n₂ ∧
        ((1 < oddPart n₁ ∧ 1 < oddPart n₂ ∧
            (dyadicValuation n₁ < dyadicValuation n₂ ∨
              (dyadicValuation n₁ = dyadicValuation n₂ ∧ oddPart n₁ < oddPart n₂))) ∨
          (1 < oddPart n₁ ∧ oddPart n₂ = 1) ∨
          (oddPart n₁ = 1 ∧ oddPart n₂ = 1 ∧ dyadicValuation n₂ < dyadicValuation n₁)) := Iff.rfl

/-- **Weak Sharkovskii relation** $n_1 \preceq_{\mathrm{Sh}} n_2$ on positive integers:
$n_1, n_2 > 0$ and either $n_1 = n_2$ or $n_1 \prec_{\mathrm{Sh}} n_2$. -/
def SharkovskiiLe (n₁ n₂ : ℕ) : Prop :=
  0 < n₁ ∧ 0 < n₂ ∧ (n₁ = n₂ ∨ SharkovskiiLt n₁ n₂)

/-- Definitional equality for `Dynamics.SharkovskiiLe`. -/
theorem sharkovskiiLe_def (n₁ n₂ : ℕ) :
    SharkovskiiLe n₁ n₂ = (0 < n₁ ∧ 0 < n₂ ∧ (n₁ = n₂ ∨ SharkovskiiLt n₁ n₂)) := rfl

/-- Logical characterization of `Dynamics.SharkovskiiLe`. -/
@[simp, grind =]
theorem sharkovskiiLe_iff {n₁ n₂ : ℕ} :
    SharkovskiiLe n₁ n₂ ↔ 0 < n₁ ∧ 0 < n₂ ∧ (n₁ = n₂ ∨ SharkovskiiLt n₁ n₂) := Iff.rfl

/-- Canonical positive-integer carrier equipped with Sharkovskii's linear ordering
$\preceq_{\mathrm{Sh}}$. -/
@[ext]
structure SharkovskiiPos where
  /-- Underlying positive integer in $\mathbb{N}_+$. -/
  val : ℕ+

namespace SharkovskiiPos

/-- Equivalence from `Dynamics.SharkovskiiPos` to $\mathbb{N}_+$. -/
def toPNat : SharkovskiiPos ≃ ℕ+ where
  toFun a := a.val
  invFun n := ⟨n⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional equality for `Dynamics.SharkovskiiPos.toPNat`. -/
theorem toPNat_def : toPNat = ⟨fun a ↦ a.val, fun n ↦ ⟨n⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `Dynamics.SharkovskiiPos.toPNat` returns the underlying positive integer. -/
@[simp, grind =]
theorem toPNat_apply (a : SharkovskiiPos) : toPNat a = a.val := rfl

/-- Evaluation of the inverse of `Dynamics.SharkovskiiPos.toPNat` wraps a positive integer. -/
@[simp, grind =]
theorem toPNat_symm_apply (n : ℕ+) : toPNat.symm n = ⟨n⟩ := rfl

/-- Equivalence from $\mathbb{N}_+$ to `Dynamics.SharkovskiiPos`. -/
def ofPNat : ℕ+ ≃ SharkovskiiPos := toPNat.symm

/-- Definitional equality for `Dynamics.SharkovskiiPos.ofPNat`. -/
theorem ofPNat_def : ofPNat = toPNat.symm := rfl

/-- The underlying positive integer of `Dynamics.SharkovskiiPos.ofPNat n` is $n$. -/
@[simp, grind =]
theorem ofPNat_apply (n : ℕ+) : (ofPNat n).val = n := rfl

/-- Evaluation of the inverse of `Dynamics.SharkovskiiPos.ofPNat` returns the underlying positive
integer. -/
@[simp, grind =]
theorem ofPNat_symm_apply (a : SharkovskiiPos) : ofPNat.symm a = a.val := rfl

/-- Round-trip identity `toPNat (ofPNat n) = n`. -/
@[simp, grind =]
theorem toPNat_ofPNat (n : ℕ+) : toPNat (ofPNat n) = n := rfl

/-- Round-trip identity `ofPNat a.val = a`. -/
@[simp, grind =]
theorem ofPNat_val (a : SharkovskiiPos) : ofPNat a.val = a := rfl

/-- Round-trip identity `ofPNat (toPNat a) = a`. -/
theorem ofPNat_toPNat (a : SharkovskiiPos) : ofPNat (toPNat a) = a := rfl

/-- `Dynamics.SharkovskiiPos` is nontrivial (e.g. $3 \ne 1$). -/
instance instNontrivial : Nontrivial SharkovskiiPos := toPNat.nontrivial

/-- Canonical order-embedding code of a positive integer into
$(\mathbb{N} \times_{\mathrm{lex}} \mathbb{N}) \oplus_{\mathrm{lex}} \mathbb{N}^{\mathrm{op}}$,
mapping numbers with odd part $> 1$ to the left summand $(v_2(n), \mathrm{odd}(n))$ and powers of
two to the right summand $v_2(n) \in \mathbb{N}^{\mathrm{op}}$. -/
def toLexSum (a : SharkovskiiPos) : (ℕ ×ₗ ℕ) ⊕ₗ ℕᵒᵈ :=
  if 1 < oddPart a.val then
    Sum.inlₗ (toLex (dyadicValuation a.val, oddPart a.val))
  else
    Sum.inrₗ (OrderDual.toDual (dyadicValuation a.val))

/-- Definitional equality for `Dynamics.SharkovskiiPos.toLexSum`. -/
theorem toLexSum_def (a : SharkovskiiPos) :
    toLexSum a =
      if 1 < oddPart a.val then
        Sum.inlₗ (toLex (dyadicValuation a.val, oddPart a.val))
      else
        Sum.inrₗ (OrderDual.toDual (dyadicValuation a.val)) := rfl

/-- The lexicographic sum encoding `Dynamics.SharkovskiiPos.toLexSum` is injective. -/
theorem toLexSum_injective : Injective toLexSum := by
  intro a b hab
  ext1
  apply PNat.eq
  dsimp only [toLexSum] at hab
  split_ifs at hab with ha hb hb
  · have hpair : (dyadicValuation a.val, oddPart a.val) =
        (dyadicValuation b.val, oddPart b.val) := by simpa using hab
    exact eq_of_dyadicValuation_eq_of_oddPart_eq (Prod.mk.inj hpair).1 (Prod.mk.inj hpair).2
  · exact absurd (ofLex_inj.mp hab) Sum.inl_ne_inr
  · exact absurd (ofLex_inj.mp hab) Sum.inr_ne_inl
  · have hval : dyadicValuation a.val = dyadicValuation b.val := by simpa using hab
    have ha1 : oddPart a.val = 1 := by have := oddPart_pos a.val.ne_zero; omega
    have hb1 : oddPart b.val = 1 := by have := oddPart_pos b.val.ne_zero; omega
    exact eq_of_dyadicValuation_eq_of_oddPart_eq hval (ha1.trans hb1.symm)

/-- **Linear order structure on `Dynamics.SharkovskiiPos`** induced via order-embedding into the
lexicographic sum $(\mathbb{N} \times_{\mathrm{lex}} \mathbb{N}) \oplus_{\mathrm{lex}}
\mathbb{N}^{\mathrm{op}}$. -/
instance instLinearOrder : LinearOrder SharkovskiiPos :=
  LinearOrder.lift' toLexSum toLexSum_injective

/-- Strict inequality on `Dynamics.SharkovskiiPos` agrees with `Dynamics.SharkovskiiLt` on
underlying positive integers. -/
theorem lt_iff_sharkovskiiLt {a b : SharkovskiiPos} :
    a < b ↔ SharkovskiiLt (toPNat a) (toPNat b) := by
  change toLexSum a < toLexSum b ↔ _
  simp only [toLexSum, sharkovskiiLt_iff, toPNat_apply, PNat.pos, true_and]
  split_ifs with ha hb hb
  · simp only [Sum.Lex.inl_lt_inl_iff, Prod.Lex.toLex_lt_toLex, ha, hb, true_and]
    simp [ha.ne', hb.ne']
  · simp only [Sum.Lex.inl_lt_inr, true_iff]
    have hb1 : oddPart b.val = 1 := by have := oddPart_pos b.val.ne_zero; omega
    exact Or.inr (Or.inl ⟨ha, hb1⟩)
  · simp only [Sum.Lex.not_inr_lt_inl, false_iff]
    have ha1 : oddPart a.val = 1 := by have := oddPart_pos a.val.ne_zero; omega
    omega
  · simp only [Sum.Lex.inr_lt_inr_iff, OrderDual.toDual_lt_toDual]
    have ha1 : oddPart a.val = 1 := by have := oddPart_pos a.val.ne_zero; omega
    have hb1 : oddPart b.val = 1 := by have := oddPart_pos b.val.ne_zero; omega
    simp [ha1, hb1]

/-- Weak inequality on `Dynamics.SharkovskiiPos` agrees with `Dynamics.SharkovskiiLe` on
underlying positive integers. -/
theorem le_iff_sharkovskiiLe {a b : SharkovskiiPos} :
    a ≤ b ↔ SharkovskiiLe (toPNat a) (toPNat b) := by
  rw [le_iff_eq_or_lt, lt_iff_sharkovskiiLt]
  simp only [sharkovskiiLe_iff, toPNat_apply, PNat.pos, true_and]
  exact or_congr_left ⟨fun h ↦ by rw [h], fun h ↦ SharkovskiiPos.ext (PNat.eq h)⟩

/-- Strict order comparison under `Dynamics.SharkovskiiPos.ofPNat` agrees with
`Dynamics.SharkovskiiLt`. -/
@[simp, grind =]
theorem ofPNat_lt_ofPNat {n₁ n₂ : ℕ+} :
    ofPNat n₁ < ofPNat n₂ ↔ SharkovskiiLt n₁ n₂ := by
  rw [lt_iff_sharkovskiiLt, toPNat_ofPNat, toPNat_ofPNat]

/-- Weak order comparison under `Dynamics.SharkovskiiPos.ofPNat` agrees with
`Dynamics.SharkovskiiLe`. -/
@[simp, grind =]
theorem ofPNat_le_ofPNat {n₁ n₂ : ℕ+} :
    ofPNat n₁ ≤ ofPNat n₂ ↔ SharkovskiiLe n₁ n₂ := by
  rw [le_iff_sharkovskiiLe, toPNat_ofPNat, toPNat_ofPNat]

end SharkovskiiPos

/-- Irreflexivity of the strict Sharkovskii relation $\prec_{\mathrm{Sh}}$. -/
theorem sharkovskiiLt_irrefl (n : ℕ) : ¬ SharkovskiiLt n n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact fun h ↦ lt_irrefl _ (SharkovskiiPos.ofPNat_lt_ofPNat (n₁ := ⟨n, hn⟩).mpr h)

/-- Asymmetry of the strict Sharkovskii relation $\prec_{\mathrm{Sh}}$. -/
theorem sharkovskiiLt_asymm {n₁ n₂ : ℕ} (h : SharkovskiiLt n₁ n₂) : ¬ SharkovskiiLt n₂ n₁ :=
  fun h' ↦ lt_asymm
    (SharkovskiiPos.ofPNat_lt_ofPNat (n₁ := ⟨n₁, h.1⟩) (n₂ := ⟨n₂, h.2.1⟩).mpr h)
    (SharkovskiiPos.ofPNat_lt_ofPNat (n₁ := ⟨n₂, h.2.1⟩) (n₂ := ⟨n₁, h.1⟩).mpr h')

/-- Transitivity of the strict Sharkovskii relation $\prec_{\mathrm{Sh}}$. -/
theorem sharkovskiiLt_trans {n₁ n₂ n₃ : ℕ}
    (h₁₂ : SharkovskiiLt n₁ n₂) (h₂₃ : SharkovskiiLt n₂ n₃) :
    SharkovskiiLt n₁ n₃ :=
  SharkovskiiPos.ofPNat_lt_ofPNat (n₁ := ⟨n₁, h₁₂.1⟩) (n₂ := ⟨n₃, h₂₃.2.1⟩).mp <|
    (SharkovskiiPos.ofPNat_lt_ofPNat (n₁ := ⟨n₁, h₁₂.1⟩) (n₂ := ⟨n₂, h₁₂.2.1⟩).mpr h₁₂).trans
      (SharkovskiiPos.ofPNat_lt_ofPNat (n₁ := ⟨n₂, h₁₂.2.1⟩) (n₂ := ⟨n₃, h₂₃.2.1⟩).mpr h₂₃)

/-- Trichotomy of $\prec_{\mathrm{Sh}}$ on positive integers. -/
theorem sharkovskiiLt_trichotomous {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    SharkovskiiLt n₁ n₂ ∨ n₁ = n₂ ∨ SharkovskiiLt n₂ n₁ := by
  rcases lt_trichotomy (SharkovskiiPos.ofPNat ⟨n₁, h₁⟩) (SharkovskiiPos.ofPNat ⟨n₂, h₂⟩) with
    hlt | heq | hgt
  · exact Or.inl (SharkovskiiPos.ofPNat_lt_ofPNat.mp hlt)
  · exact Or.inr (Or.inl (congrArg (fun a : SharkovskiiPos ↦ (a.val : ℕ)) heq))
  · exact Or.inr (Or.inr (SharkovskiiPos.ofPNat_lt_ofPNat.mp hgt))

/-- Reflexivity of $\preceq_{\mathrm{Sh}}$ on positive integers. -/
theorem sharkovskiiLe_refl {n : ℕ} (hn : 0 < n) : SharkovskiiLe n n :=
  ⟨hn, hn, Or.inl rfl⟩

/-- Antisymmetry of $\preceq_{\mathrm{Sh}}$. -/
theorem sharkovskiiLe_antisymm {n₁ n₂ : ℕ}
    (h₁₂ : SharkovskiiLe n₁ n₂) (h₂₁ : SharkovskiiLe n₂ n₁) : n₁ = n₂ :=
  congrArg (fun a : SharkovskiiPos ↦ (a.val : ℕ)) <| le_antisymm
    (SharkovskiiPos.ofPNat_le_ofPNat (n₁ := ⟨n₁, h₁₂.1⟩) (n₂ := ⟨n₂, h₁₂.2.1⟩).mpr h₁₂)
    (SharkovskiiPos.ofPNat_le_ofPNat (n₁ := ⟨n₂, h₁₂.2.1⟩) (n₂ := ⟨n₁, h₁₂.1⟩).mpr h₂₁)

/-- Transitivity of $\preceq_{\mathrm{Sh}}$. -/
theorem sharkovskiiLe_trans {n₁ n₂ n₃ : ℕ}
    (h₁₂ : SharkovskiiLe n₁ n₂) (h₂₃ : SharkovskiiLe n₂ n₃) :
    SharkovskiiLe n₁ n₃ :=
  SharkovskiiPos.ofPNat_le_ofPNat (n₁ := ⟨n₁, h₁₂.1⟩) (n₂ := ⟨n₃, h₂₃.2.1⟩).mp <|
    (SharkovskiiPos.ofPNat_le_ofPNat (n₁ := ⟨n₁, h₁₂.1⟩) (n₂ := ⟨n₂, h₁₂.2.1⟩).mpr h₁₂).trans
      (SharkovskiiPos.ofPNat_le_ofPNat (n₁ := ⟨n₂, h₁₂.2.1⟩) (n₂ := ⟨n₃, h₂₃.2.1⟩).mpr h₂₃)

/-- Totality of $\preceq_{\mathrm{Sh}}$ on positive integers. -/
theorem sharkovskiiLe_total {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    SharkovskiiLe n₁ n₂ ∨ SharkovskiiLe n₂ n₁ := by
  rcases le_total (SharkovskiiPos.ofPNat ⟨n₁, h₁⟩) (SharkovskiiPos.ofPNat ⟨n₂, h₂⟩) with hle | hge
  · exact Or.inl (SharkovskiiPos.ofPNat_le_ofPNat.mp hle)
  · exact Or.inr (SharkovskiiPos.ofPNat_le_ofPNat.mp hge)

private lemma dyadicValuation_three : dyadicValuation 3 = 0 := by
  simpa using dyadicValuation_two_pow_mul_of_odd 0 (m := 3) (by decide)

private lemma oddPart_three : oddPart 3 = 3 := by
  simpa using oddPart_two_pow_mul_of_odd 0 (m := 3) (by decide)

/-- **Minimum element of Sharkovskii's ordering**: $3 \preceq_{\mathrm{Sh}} n$ for every positive
integer $n \ge 1$. -/
theorem sharkovskiiLe_of_three {n : ℕ} (hn : 1 ≤ n) : SharkovskiiLe 3 n := by
  rcases eq_or_ne n 3 with rfl | hne3
  · exact sharkovskiiLe_refl (by decide)
  · refine ⟨by decide, hn, Or.inr ⟨by decide, hn, ?_⟩⟩
    rw [dyadicValuation_three, oddPart_three]
    by_cases hob : 1 < oddPart n
    · left
      refine ⟨by decide, hob, ?_⟩
      rcases Nat.eq_zero_or_pos (dyadicValuation n) with h0 | hpos
      · right
        have hodd : Odd (oddPart n) := odd_oddPart (by omega)
        have hmul := two_pow_dyadicValuation_mul_oddPart n
        rw [h0, pow_zero, one_mul] at hmul
        rcases hodd with ⟨t, ht⟩
        exact ⟨h0.symm, by omega⟩
      · exact Or.inl hpos
    · have hb1 : oddPart n = 1 := by have := oddPart_pos (n := n) (by omega); omega
      exact Or.inr (Or.inl ⟨by decide, hb1⟩)

/-- **Uniqueness of the Sharkovskii minimum**: if $m \ge 1$ satisfies $m \preceq_{\mathrm{Sh}} n$
for every positive integer $n \ge 1$, then $m = 3$. -/
theorem eq_three_of_forall_sharkovskiiLe {m : ℕ}
    (hmin : ∀ n : ℕ, 1 ≤ n → SharkovskiiLe m n) : m = 3 := by
  have hm3 : SharkovskiiLe m 3 := hmin 3 (by decide)
  exact sharkovskiiLe_antisymm hm3 (sharkovskiiLe_of_three hm3.1)

/-- For any $n \in \mathbb{N}$, $n \preceq_{\mathrm{Sh}} 3$ if and only if $n = 3$. -/
theorem sharkovskiiLe_three_iff {n : ℕ} : SharkovskiiLe n 3 ↔ n = 3 := by
  refine ⟨fun h ↦ sharkovskiiLe_antisymm h (sharkovskiiLe_of_three h.1), ?_⟩
  rintro rfl
  exact sharkovskiiLe_refl (by decide)

/-- **Maximum element of Sharkovskii's ordering**: $n \preceq_{\mathrm{Sh}} 1$ for every positive
integer $n \ge 1$. -/
theorem sharkovskiiLe_one {n : ℕ} (hn : 1 ≤ n) : SharkovskiiLe n 1 := by
  rcases eq_or_ne n 1 with rfl | hne1
  · exact sharkovskiiLe_refl (by decide)
  · refine ⟨hn, by decide, Or.inr ⟨hn, by decide, ?_⟩⟩
    rw [dyadicValuation_one, oddPart_one]
    by_cases hoa : 1 < oddPart n
    · exact Or.inr (Or.inl ⟨hoa, rfl⟩)
    · right; right
      have hoa1 : oddPart n = 1 := by have := oddPart_pos (n := n) (by omega); omega
      have hmul := two_pow_dyadicValuation_mul_oddPart n
      rw [hoa1, mul_one] at hmul
      rcases Nat.eq_zero_or_pos (dyadicValuation n) with h0 | hpos
      · rw [h0, pow_zero] at hmul; exact absurd hmul.symm hne1
      · exact ⟨hoa1, rfl, hpos⟩

/-- **Uniqueness of the Sharkovskii maximum**: if $m \ge 1$ satisfies $n \preceq_{\mathrm{Sh}} m$
for every positive integer $n \ge 1$, then $m = 1$. -/
theorem eq_one_of_forall_sharkovskiiGe {m : ℕ}
    (hmax : ∀ n : ℕ, 1 ≤ n → SharkovskiiLe n m) : m = 1 := by
  have h1m : SharkovskiiLe 1 m := hmax 1 le_rfl
  exact sharkovskiiLe_antisymm (sharkovskiiLe_one h1m.2.1) h1m

/-- For any $n \in \mathbb{N}$, $1 \preceq_{\mathrm{Sh}} n$ if and only if $n = 1$. -/
theorem one_sharkovskiiLe_iff {n : ℕ} : SharkovskiiLe 1 n ↔ n = 1 := by
  refine ⟨fun h ↦ sharkovskiiLe_antisymm (sharkovskiiLe_one h.2.1) h, ?_⟩
  rintro rfl
  exact sharkovskiiLe_refl (by decide)

namespace SharkovskiiPos

/-- `OrderBot` structure on `Dynamics.SharkovskiiPos` with minimum element $3$. -/
instance instOrderBot : OrderBot SharkovskiiPos where
  bot := ofPNat 3
  bot_le a := (le_iff_sharkovskiiLe.mpr (sharkovskiiLe_of_three a.val.pos))

/-- Definitional characterization of $\bot$ in `Dynamics.SharkovskiiPos`. -/
theorem bot_def : (⊥ : SharkovskiiPos) = ofPNat 3 := rfl

/-- The underlying positive integer of $\bot$ in `Dynamics.SharkovskiiPos` is $3$. -/
@[simp, grind =]
theorem val_bot : (⊥ : SharkovskiiPos).val = 3 := rfl

/-- Value of `toPNat ⊥` in $\mathbb{N}_+$. -/
theorem toPNat_bot : toPNat (⊥ : SharkovskiiPos) = 3 := rfl

/-- `OrderTop` structure on `Dynamics.SharkovskiiPos` with maximum element $1$. -/
instance instOrderTop : OrderTop SharkovskiiPos where
  top := ofPNat 1
  le_top a := (le_iff_sharkovskiiLe.mpr (sharkovskiiLe_one a.val.pos))

/-- Definitional characterization of $\top$ in `Dynamics.SharkovskiiPos`. -/
theorem top_def : (⊤ : SharkovskiiPos) = ofPNat 1 := rfl

/-- The underlying positive integer of $\top$ in `Dynamics.SharkovskiiPos` is $1$. -/
@[simp, grind =]
theorem val_top : (⊤ : SharkovskiiPos).val = 1 := rfl

/-- Value of `toPNat ⊤` in $\mathbb{N}_+$. -/
theorem toPNat_top : toPNat (⊤ : SharkovskiiPos) = 1 := rfl

/-- `BoundedOrder` structure on `Dynamics.SharkovskiiPos` ($\bot = 3$, $\top = 1$). -/
instance instBoundedOrder : BoundedOrder SharkovskiiPos where

end SharkovskiiPos

/-- **Sharkovskii odd-tier monotonicity**: for odd integers $3 \le m_1 < m_2$ and any
$k \in \mathbb{N}$, $2^k m_1 \prec_{\mathrm{Sh}} 2^k m_2$. -/
theorem sharkovskiiLt_two_pow_mul_of_odd_lt {m₁ m₂ : ℕ} (k : ℕ)
    (hm₁ : Odd m₁) (hm₂ : Odd m₂) (h3 : 3 ≤ m₁) (hlt : m₁ < m₂) :
    SharkovskiiLt (2 ^ k * m₁) (2 ^ k * m₂) := by
  have hp2 : 0 < 2 ^ k := Nat.pow_pos (by decide)
  rw [sharkovskiiLt_iff, dyadicValuation_two_pow_mul_of_odd k hm₁,
    dyadicValuation_two_pow_mul_of_odd k hm₂, oddPart_two_pow_mul_of_odd k hm₁,
    oddPart_two_pow_mul_of_odd k hm₂]
  exact ⟨Nat.mul_pos hp2 (by omega), Nat.mul_pos hp2 (by omega),
    Or.inl ⟨by omega, by omega, Or.inr ⟨rfl, hlt⟩⟩⟩

/-- **Sharkovskii dyadic-tier scaling**: for any odd integer $m \ge 3$ and exponents $k_1 < k_2$,
$2^{k_1} m \prec_{\mathrm{Sh}} 2^{k_2} m$. -/
theorem sharkovskiiLt_two_pow_mul_of_lt_of_odd {k₁ k₂ m : ℕ}
    (hm : Odd m) (h3 : 3 ≤ m) (hk : k₁ < k₂) :
    SharkovskiiLt (2 ^ k₁ * m) (2 ^ k₂ * m) := by
  rw [sharkovskiiLt_iff, dyadicValuation_two_pow_mul_of_odd k₁ hm,
    dyadicValuation_two_pow_mul_of_odd k₂ hm, oddPart_two_pow_mul_of_odd k₁ hm,
    oddPart_two_pow_mul_of_odd k₂ hm]
  exact ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (by omega),
    Nat.mul_pos (Nat.pow_pos (by decide)) (by omega), Or.inl ⟨by omega, by omega, Or.inl hk⟩⟩

/-- **Odd-factor precedence over powers of two**: for any odd integer $m \ge 3$ and exponents
$k, \ell \in \mathbb{N}$, $2^k m \prec_{\mathrm{Sh}} 2^\ell$. -/
theorem sharkovskiiLt_two_pow_of_odd {m : ℕ} (k ℓ : ℕ) (hm : Odd m) (h3 : 3 ≤ m) :
    SharkovskiiLt (2 ^ k * m) (2 ^ ℓ) := by
  rw [sharkovskiiLt_iff, oddPart_two_pow_mul_of_odd k hm, oddPart_two_pow ℓ]
  exact ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (by omega), Nat.pow_pos (by decide),
    Or.inr (Or.inl ⟨by omega, rfl⟩)⟩

/-- **Power-of-two tail ordering**: for exponents $k_2 < k_1$,
$2^{k_1} \prec_{\mathrm{Sh}} 2^{k_2}$. -/
theorem sharkovskiiLt_two_pow_of_gt {k₁ k₂ : ℕ} (hk : k₂ < k₁) :
    SharkovskiiLt (2 ^ k₁) (2 ^ k₂) := by
  rw [sharkovskiiLt_iff, oddPart_two_pow k₁, oddPart_two_pow k₂,
    dyadicValuation_two_pow k₁, dyadicValuation_two_pow k₂]
  exact ⟨Nat.pow_pos (by decide), Nat.pow_pos (by decide), Or.inr (Or.inr ⟨rfl, rfl, hk⟩)⟩

/-- Non-vacuity witness for `Dynamics.SharkovskiiLt`: $3 \prec_{\mathrm{Sh}} 5$ and
$\neg (5 \prec_{\mathrm{Sh}} 3)$. -/
theorem sharkovskiiLt_three_five_and_not_five_three :
    SharkovskiiLt 3 5 ∧ ¬ SharkovskiiLt 5 3 := by
  have h35 : SharkovskiiLt 3 5 := by
    simpa using sharkovskiiLt_two_pow_mul_of_odd_lt 0 (m₁ := 3) (m₂ := 5)
      (by decide) (by decide) le_rfl (by decide)
  exact ⟨h35, sharkovskiiLt_asymm h35⟩

end SharkovskiiOrder

section PeriodThreeForcing

private lemma isPeriodicPt_three_of_mem_orbit_triple {f : ℝ → ℝ} {x₀ u : ℝ}
    (hper : (f^[3]) x₀ = x₀) (hu : u ∈ ({x₀, f x₀, (f^[2]) x₀} : Set ℝ)) :
    IsPeriodicPt f 3 u := by
  have hx₀ : IsPeriodicPt f 3 x₀ := hper
  rcases hu with rfl | rfl | rfl
  · exact hx₀
  · exact hx₀.apply
  · exact hx₀.apply_iterate 2

/-- **Covering graph dichotomy of an ordered three-point periodic orbit**: if $x_0 \in \mathbb{R}$
generates a pairwise distinct period-$3$ orbit $\{x_0, f(x_0), f^2(x_0)\} = \{a, b, c\}$ with
$a < b < c$ under a continuous map $f : \mathbb{R} \to \mathbb{R}$, then on the adjacent compact
intervals $I_0 = [a, b]$ and $I_1 = [b, c]$ either:
- $f(a) = b$, $f(b) = c$, $f(c) = a$, $I_0 \xrightarrow{f} I_1$, and
  $I_1 \xrightarrow{f} I_0 \cup I_1$ (hence $I_1 \xrightarrow{f} I_0$ and
  $I_1 \xrightarrow{f} I_1$); or
- $f(a) = c$, $f(b) = a$, $f(c) = b$, $I_1 \xrightarrow{f} I_0$, and
  $I_0 \xrightarrow{f} I_0 \cup I_1$ (hence $I_0 \xrightarrow{f} I_0$ and
  $I_0 \xrightarrow{f} I_1$). -/
theorem coversInterval_dichotomy_of_ordered_three_orbit
    {f : ℝ → ℝ} (hf : Continuous f) {x₀ a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (hper : (f^[3]) x₀ = x₀)
    (hne01 : x₀ ≠ f x₀) (hne02 : x₀ ≠ (f^[2]) x₀) (hne12 : f x₀ ≠ (f^[2]) x₀)
    (hset : ({x₀, f x₀, (f^[2]) x₀} : Set ℝ) = {a, b, c}) :
    (f a = b ∧ f b = c ∧ f c = a ∧
      CoversInterval f (Icc a b) (Icc b c) ∧
      CoversInterval f (Icc b c) (Icc a b ∪ Icc b c) ∧
      CoversInterval f (Icc b c) (Icc a b) ∧
      CoversInterval f (Icc b c) (Icc b c)) ∨
    (f a = c ∧ f b = a ∧ f c = b ∧
      CoversInterval f (Icc b c) (Icc a b) ∧
      CoversInterval f (Icc a b) (Icc a b ∪ Icc b c) ∧
      CoversInterval f (Icc a b) (Icc a b) ∧
      CoversInterval f (Icc a b) (Icc b c)) := by
  have hac : a < c := hab.trans hbc
  have hmaps : ∀ u ∈ ({a, b, c} : Set ℝ), f u ∈ ({a, b, c} : Set ℝ) := by
    intro u hu
    rw [← hset] at hu ⊢
    rcases hu with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (by simpa [iterate_succ_apply'] using hper)
  have hnofix : ∀ u ∈ ({a, b, c} : Set ℝ), f u ≠ u := by
    intro u hu hfu
    rw [← hset] at hu
    rcases hu with rfl | rfl | rfl
    · exact hne01 hfu.symm
    · exact hne12 hfu.symm
    · exact hne02 (hper.symm.trans (by simpa [iterate_succ_apply'] using hfu))
  have ha_per : IsPeriodicPt f 3 a :=
    isPeriodicPt_three_of_mem_orbit_triple hper (hset.symm ▸ Or.inl rfl)
  have hb_per : IsPeriodicPt f 3 b :=
    isPeriodicPt_three_of_mem_orbit_triple hper (hset.symm ▸ Or.inr (Or.inl rfl))
  have hc_per : IsPeriodicPt f 3 c :=
    isPeriodicPt_three_of_mem_orbit_triple hper (hset.symm ▸ Or.inr (Or.inr rfl))
  have hfb_mem : f b ∈ ({a, b, c} : Set ℝ) := hmaps b (Or.inr (Or.inl rfl))
  have hfb_ne : f b ≠ b := hnofix b (Or.inr (Or.inl rfl))
  have hunion : Icc a b ∪ Icc b c = Icc a c := Icc_union_Icc_eq_Icc hab.le hbc.le
  rcases hfb_mem with hfb_a | hfb_b | hfb_c
  · right
    have hfc_ne_a : f c ≠ a := fun hfc_a ↦
      hbc.ne' (hc_per.eq_of_apply_eq_same hb_per (by decide) (hfc_a.trans hfb_a.symm))
    have hfc_b : f c = b := by
      rcases hmaps c (Or.inr (Or.inr rfl)) with h | h | h
      · exact absurd h hfc_ne_a
      · exact h
      · exact absurd h (hnofix c (Or.inr (Or.inr rfl)))
    have hfa_ne_b : f a ≠ b := fun hfa_b ↦
      hac.ne (ha_per.eq_of_apply_eq_same hc_per (by decide) (hfa_b.trans hfc_b.symm))
    have hfa_c : f a = c := by
      rcases hmaps a (Or.inl rfl) with h | h | h
      · exact absurd h (hnofix a (Or.inl rfl))
      · exact absurd h hfa_ne_b
      · exact h
    have hcov10 : CoversInterval f (Icc b c) (Icc a b) :=
      coversInterval_Icc_of_le_of_le hbc.le hf.continuousOn hfb_a.le hfc_b.ge
    have hcov0_u : CoversInterval f (Icc a b) (Icc a b ∪ Icc b c) := by
      rw [hunion]
      exact coversInterval_Icc_of_ge_of_le hab.le hf.continuousOn hfb_a.le hfa_c.ge
    exact ⟨hfa_c, hfb_a, hfc_b, hcov10, hcov0_u,
      hcov0_u.mono Subset.rfl subset_union_left, hcov0_u.mono Subset.rfl subset_union_right⟩
  · exact absurd hfb_b hfb_ne
  · left
    have hfc_ne_b : f c ≠ b := by
      intro hfc_b
      have hb_per2 : IsPeriodicPt f 2 b := by change f (f b) = b; rw [hfb_c, hfc_b]
      have hb_fix : IsFixedPt f b := by simpa [IsPeriodicPt] using hb_per.sub hb_per2
      exact hfb_ne hb_fix
    have hfc_a : f c = a := by
      rcases hmaps c (Or.inr (Or.inr rfl)) with h | h | h
      · exact h
      · exact absurd h hfc_ne_b
      · exact absurd h (hnofix c (Or.inr (Or.inr rfl)))
    have hfa_ne_c : f a ≠ c := fun hfa_c ↦
      hab.ne (ha_per.eq_of_apply_eq_same hb_per (by decide) (hfa_c.trans hfb_c.symm))
    have hfa_b : f a = b := by
      rcases hmaps a (Or.inl rfl) with h | h | h
      · exact absurd h (hnofix a (Or.inl rfl))
      · exact h
      · exact absurd h hfa_ne_c
    have hcov01 : CoversInterval f (Icc a b) (Icc b c) :=
      coversInterval_Icc_of_le_of_le hab.le hf.continuousOn hfa_b.le hfb_c.ge
    have hcov1_u : CoversInterval f (Icc b c) (Icc a b ∪ Icc b c) := by
      rw [hunion]
      exact coversInterval_Icc_of_ge_of_le hbc.le hf.continuousOn hfc_a.le hfb_c.ge
    exact ⟨hfa_b, hfb_c, hfc_a, hcov01, hcov1_u,
      hcov1_u.mono Subset.rfl subset_union_left, hcov1_u.mono Subset.rfl subset_union_right⟩

private lemma min_mid_max_of_lt_lt {u v w : ℝ} (huv : u < v) (hvw : v < w)
    {x₀ x₁ x₂ : ℝ} (hset : ({x₀, x₁, x₂} : Set ℝ) = {u, v, w}) :
    min x₀ (min x₁ x₂) = u ∧ max x₀ (max x₁ x₂) = w := by
  have hu_mem : u ∈ ({x₀, x₁, x₂} : Set ℝ) := hset.symm ▸ Or.inl rfl
  have hw_mem : w ∈ ({x₀, x₁, x₂} : Set ℝ) := hset.symm ▸ Or.inr (Or.inr rfl)
  have hle : ∀ t ∈ ({x₀, x₁, x₂} : Set ℝ), u ≤ t ∧ t ≤ w := by
    intro t ht; rw [hset] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨le_rfl, (huv.trans hvw).le⟩
    · exact ⟨huv.le, hvw.le⟩
    · exact ⟨(huv.trans hvw).le, le_rfl⟩
  have h0 := hle x₀ (Or.inl rfl)
  have h1 := hle x₁ (Or.inr (Or.inl rfl))
  have h2 := hle x₂ (Or.inr (Or.inr rfl))
  refine ⟨le_antisymm ?_ (le_min h0.1 (le_min h1.1 h2.1)),
    le_antisymm (max_le h0.2 (max_le h1.2 h2.2)) ?_⟩
  · rcases hu_mem with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · rcases hw_mem with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

private lemma exists_ordered_triple_of_minimalPeriod_three {f : ℝ → ℝ} {x₀ : ℝ}
    (hx₀ : minimalPeriod f x₀ = 3) :
    ∃ b : ℝ,
      let a := min x₀ (min (f x₀) ((f^[2]) x₀))
      let c := max x₀ (max (f x₀) ((f^[2]) x₀))
      a < b ∧ b < c ∧
      (f^[3]) x₀ = x₀ ∧ x₀ ≠ f x₀ ∧ x₀ ≠ (f^[2]) x₀ ∧ f x₀ ≠ (f^[2]) x₀ ∧
      ({x₀, f x₀, (f^[2]) x₀} : Set ℝ) = {a, b, c} := by
  have hper3 : (f^[3]) x₀ = x₀ := by
    have h := iterate_minimalPeriod (f := f) (x := x₀); rwa [hx₀] at h
  have hne : ∀ m n : ℕ, m < 3 → n < 3 → m ≠ n → (f^[m]) x₀ ≠ (f^[n]) x₀ := by
    intro m n hm hn hmn heq
    exact hmn ((iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega) (by omega)).mp heq)
  have hne01 : x₀ ≠ f x₀ := hne 0 1 (by decide) (by decide) (by decide)
  have hne02 : x₀ ≠ (f^[2]) x₀ := hne 0 2 (by decide) (by decide) (by decide)
  have hne12 : f x₀ ≠ (f^[2]) x₀ := hne 1 2 (by decide) (by decide) (by decide)
  have hsort : ∃ u v w : ℝ, u < v ∧ v < w ∧
      ({x₀, f x₀, (f^[2]) x₀} : Set ℝ) = {u, v, w} := by
    rcases lt_or_gt_of_ne hne01 with h01 | h10
    · rcases lt_or_gt_of_ne hne12 with h12 | h21
      · exact ⟨x₀, f x₀, (f^[2]) x₀, h01, h12, rfl⟩
      · rcases lt_or_gt_of_ne hne02 with h02 | h20
        · exact ⟨x₀, (f^[2]) x₀, f x₀, h02, h21, by ext; simp; tauto⟩
        · exact ⟨(f^[2]) x₀, x₀, f x₀, h20, h01, by ext; simp; tauto⟩
    · rcases lt_or_gt_of_ne hne02 with h02 | h20
      · exact ⟨f x₀, x₀, (f^[2]) x₀, h10, h02, by ext; simp; tauto⟩
      · rcases lt_or_gt_of_ne hne12 with h12 | h21
        · exact ⟨f x₀, (f^[2]) x₀, x₀, h12, h20, by ext; simp; tauto⟩
        · exact ⟨(f^[2]) x₀, f x₀, x₀, h21, h10, by ext; simp; tauto⟩
  obtain ⟨u, v, w, huv, hvw, hset⟩ := hsort
  obtain ⟨hmin, hmax⟩ := min_mid_max_of_lt_lt huv hvw hset
  refine ⟨v, ?_⟩
  dsimp only
  rw [hmin, hmax]
  exact ⟨huv, hvw, hper3, hne01, hne02, hne12, hset⟩

/-- **Covering graph dichotomy for a point of minimal period $3$**: if $f : \mathbb{R} \to
\mathbb{R}$ is continuous and $x_0 \in \mathbb{R}$ has minimal period $3$ under $f$, then the
orbit $\{x_0, f(x_0), f^2(x_0)\}$ arranges in strictly increasing order $a < b < c$ with
$a = \min\{x_0, f(x_0), f^2(x_0)\}$ and $c = \max\{x_0, f(x_0), f^2(x_0)\}$ so that the adjacent
compact intervals $I_0 = [a, b]$ and $I_1 = [b, c]$ satisfy one of the two symmetric period-three
covering graphs. -/
theorem coversInterval_dichotomy_of_minimalPeriod_three
    {f : ℝ → ℝ} (hf : Continuous f) {x₀ : ℝ} (hx₀ : minimalPeriod f x₀ = 3) :
    ∃ a b c : ℝ,
      a = min x₀ (min (f x₀) ((f^[2]) x₀)) ∧
      c = max x₀ (max (f x₀) ((f^[2]) x₀)) ∧
      a < b ∧ b < c ∧
      ({x₀, f x₀, (f^[2]) x₀} : Set ℝ) = {a, b, c} ∧
      ((f a = b ∧ f b = c ∧ f c = a ∧
          CoversInterval f (Icc a b) (Icc b c) ∧
          CoversInterval f (Icc b c) (Icc a b ∪ Icc b c) ∧
          CoversInterval f (Icc b c) (Icc a b) ∧
          CoversInterval f (Icc b c) (Icc b c)) ∨
        (f a = c ∧ f b = a ∧ f c = b ∧
          CoversInterval f (Icc b c) (Icc a b) ∧
          CoversInterval f (Icc a b) (Icc a b ∪ Icc b c) ∧
          CoversInterval f (Icc a b) (Icc a b) ∧
          CoversInterval f (Icc a b) (Icc b c))) := by
  obtain ⟨b, hab, hbc, hper3, hne01, hne02, hne12, hset⟩ :=
    exists_ordered_triple_of_minimalPeriod_three hx₀
  exact ⟨_, b, _, rfl, rfl, hab, hbc, hset,
    coversInterval_dichotomy_of_ordered_three_orbit hf hab hbc hper3 hne01 hne02 hne12 hset⟩

/-- **Period-three covering pattern forces all minimal periods**: let $I_0 = [a_0, b_0]$ and
$I_1 = [a_1, b_1]$ be non-empty compact intervals in $\mathbb{R}$ ($a_0 \le b_0$, $a_1 \le b_1$)
and let $f : \mathbb{R} \to \mathbb{R}$ be continuous. If $I_0 \xrightarrow{f} I_1$,
$I_1 \xrightarrow{f} I_0$, $I_1 \xrightarrow{f} I_1$, and no point $x \in I_0 \cap I_1$ satisfies
either ($f(x) \in I_1$ and $f^2(x) \in I_1$) or ($f^2(x) = x$ and $f(x) \in I_1$), then for every
integer $n \ge 1$ there exists $z \in I_0 \cup I_1$ of minimal period $n$ under $f$. -/
theorem exists_minimalPeriod_of_periodThreePattern
    {f : ℝ → ℝ} (hf : Continuous f) {a₀ b₀ a₁ b₁ : ℝ}
    (ha₀b₀ : a₀ ≤ b₀) (ha₁b₁ : a₁ ≤ b₁)
    (hcov01 : CoversInterval f (Icc a₀ b₀) (Icc a₁ b₁))
    (hcov10 : CoversInterval f (Icc a₁ b₁) (Icc a₀ b₀))
    (hcov11 : CoversInterval f (Icc a₁ b₁) (Icc a₁ b₁))
    (hbdy : ∀ x ∈ Icc a₀ b₀ ∩ Icc a₁ b₁,
      ¬(f x ∈ Icc a₁ b₁ ∧ (f^[2]) x ∈ Icc a₁ b₁) ∧
      ¬((f^[2]) x = x ∧ f x ∈ Icc a₁ b₁))
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ z ∈ Icc a₀ b₀ ∪ Icc a₁ b₁, minimalPeriod f z = n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨z, hz, hfix⟩ :=
      exists_mem_Icc_isFixedPt_of_isSelfCovering ha₁b₁ hf.continuousOn
        (isSelfCovering_iff.mpr hcov11)
    exact ⟨z, Or.inr hz, minimalPeriod_eq_one_iff_isFixedPt.mpr hfix⟩
  · let a : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = n then a₀ else a₁
    let b : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = n then b₀ else b₁
    have hI : ∀ k, Icc (a k) (b k) = if k = 0 ∨ k = n then Icc a₀ b₀ else Icc a₁ b₁ := by
      intro k; dsimp only [a, b]; split_ifs <;> rfl
    have hab : ∀ k ≤ n, a k ≤ b k := by
      intro k _; dsimp only [a, b]; split_ifs; exacts [ha₀b₀, ha₁b₁]
    have hchain : IsCoveringChain f (fun k ↦ Icc (a k) (b k)) n := by
      rw [isCoveringChain_iff]
      intro k hk
      rw [hI k, hI (k + 1)]
      rcases eq_or_ne k 0 with rfl | hk0
      · have h0n : ¬(0 + 1 = 0 ∨ 0 + 1 = n) := by omega
        simpa only [true_or, ↓reduceIte, h0n] using hcov01
      · have hkn : ¬(k = 0 ∨ k = n) := by omega
        rcases eq_or_ne (k + 1) n with hk1 | hk1
        · simpa only [hkn, ↓reduceIte, hk1, or_true] using hcov10
        · have hk1' : ¬(k + 1 = 0 ∨ k + 1 = n) := by omega
          simpa only [hkn, hk1', ↓reduceIte] using hcov11
    have hloop : Icc (a 0) (b 0) ⊆ Icc (a n) (b n) := by rw [hI 0, hI n]; simp
    obtain ⟨z, hz0, hper, hitin⟩ :=
      exists_isPeriodicPt_and_itinerary_of_isCoveringChain hf hab hchain hloop
    rw [hI 0] at hz0
    simp only [true_or, ↓reduceIte] at hz0
    rw [followsItineraryUpTo_iff] at hitin
    have hz_iter : ∀ k, 1 ≤ k → k < n → (f^[k]) z ∈ Icc a₁ b₁ := by
      intro k hk1 hkn
      have hmem := hitin k hkn.le
      have hcond : ¬(k = 0 ∨ k = n) := by omega
      rw [hI k] at hmem
      simpa only [hcond, ↓reduceIte] using hmem
    have hz_not_I1 : z ∉ Icc a₁ b₁ := by
      intro hz1
      have hbd := hbdy z ⟨hz0, hz1⟩
      have hf1 : f z ∈ Icc a₁ b₁ := by simpa using hz_iter 1 le_rfl hn2
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with hn_eq2 | hn3
      · have hp : (f^[n]) z = z := hper
        rw [← hn_eq2] at hp
        exact hbd.2 ⟨hp, hf1⟩
      · exact hbd.1 ⟨hf1, hz_iter 2 (by omega) hn3⟩
    have hmin_pos : 0 < minimalPeriod f z := hper.minimalPeriod_pos (by omega)
    have hmin_le : minimalPeriod f z ≤ n := hper.minimalPeriod_le (by omega)
    have hmin_eq : minimalPeriod f z = n := by
      by_contra hne
      have hmem1 := hz_iter (minimalPeriod f z) hmin_pos (lt_of_le_of_ne hmin_le hne)
      rw [iterate_minimalPeriod] at hmem1
      exact hz_not_I1 hmem1
    exact ⟨z, Or.inl hz0, hmin_eq⟩

/-- **Disjoint period-three covering pattern forces all minimal periods**: when $I_0 = [a_0, b_0]$
and $I_1 = [a_1, b_1]$ are disjoint non-empty compact intervals satisfying $I_0 \xrightarrow{f}
I_1$, $I_1 \xrightarrow{f} I_0$, and $I_1 \xrightarrow{f} I_1$ under continuous
$f : \mathbb{R} \to \mathbb{R}$, $f$ has a periodic point of minimal period $n$ in $I_0 \cup I_1$
for every $n \ge 1$. -/
theorem exists_minimalPeriod_of_periodThreePattern_disjoint
    {f : ℝ → ℝ} (hf : Continuous f) {a₀ b₀ a₁ b₁ : ℝ}
    (ha₀b₀ : a₀ ≤ b₀) (ha₁b₁ : a₁ ≤ b₁)
    (hdisj : Disjoint (Icc a₀ b₀) (Icc a₁ b₁))
    (hcov01 : CoversInterval f (Icc a₀ b₀) (Icc a₁ b₁))
    (hcov10 : CoversInterval f (Icc a₁ b₁) (Icc a₀ b₀))
    (hcov11 : CoversInterval f (Icc a₁ b₁) (Icc a₁ b₁))
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ z ∈ Icc a₀ b₀ ∪ Icc a₁ b₁, minimalPeriod f z = n :=
  exists_minimalPeriod_of_periodThreePattern hf ha₀b₀ ha₁b₁ hcov01 hcov10 hcov11
    (fun _ hx ↦ (disjoint_left.mp hdisj hx.1 hx.2).elim) hn

/-- **Adjacent period-three covering pattern (right-branch self-covering)**: if $a < b < c$,
$f : \mathbb{R} \to \mathbb{R}$ is continuous, $[a, b] \xrightarrow{f} [b, c]$,
$[b, c] \xrightarrow{f} [a, b]$, $[b, c] \xrightarrow{f} [b, c]$, $f(b) = c$, and $f(c) = a$, then
for every $n \ge 1$ there exists $z \in [a, c]$ with minimal period $n$ under $f$. -/
theorem exists_minimalPeriod_of_adjacent_periodThreePattern_left
    {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (hcov01 : CoversInterval f (Icc a b) (Icc b c))
    (hcov10 : CoversInterval f (Icc b c) (Icc a b))
    (hcov11 : CoversInterval f (Icc b c) (Icc b c))
    (hfb : f b = c) (hfc : f c = a)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ z ∈ Icc a c, minimalPeriod f z = n := by
  have hbdy : ∀ x ∈ Icc a b ∩ Icc b c,
      ¬(f x ∈ Icc b c ∧ (f^[2]) x ∈ Icc b c) ∧ ¬((f^[2]) x = x ∧ f x ∈ Icc b c) := by
    rintro x ⟨⟨_, hxb⟩, ⟨hbx, _⟩⟩
    obtain rfl : x = b := le_antisymm hxb hbx
    have hf2 : (f^[2]) x = a := by change f (f x) = a; rw [hfb, hfc]
    exact ⟨fun ⟨_, hm⟩ ↦ by rw [hf2] at hm; linarith [hm.1],
      fun ⟨heq, _⟩ ↦ hab.ne (hf2 ▸ heq)⟩
  obtain ⟨z, hz, hmin⟩ :=
    exists_minimalPeriod_of_periodThreePattern hf hab.le hbc.le hcov01 hcov10 hcov11 hbdy hn
  exact ⟨z, Icc_union_Icc_eq_Icc hab.le hbc.le ▸ hz, hmin⟩

/-- **Adjacent period-three covering pattern (left-branch self-covering)**: if $a < b < c$,
$f : \mathbb{R} \to \mathbb{R}$ is continuous, $[b, c] \xrightarrow{f} [a, b]$,
$[a, b] \xrightarrow{f} [b, c]$, $[a, b] \xrightarrow{f} [a, b]$, $f(b) = a$, and $f(a) = c$, then
for every $n \ge 1$ there exists $z \in [a, c]$ with minimal period $n$ under $f$. -/
theorem exists_minimalPeriod_of_adjacent_periodThreePattern_right
    {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (hcov10 : CoversInterval f (Icc b c) (Icc a b))
    (hcov01 : CoversInterval f (Icc a b) (Icc b c))
    (hcov00 : CoversInterval f (Icc a b) (Icc a b))
    (hfb : f b = a) (hfa : f a = c)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ z ∈ Icc a c, minimalPeriod f z = n := by
  have hbdy : ∀ x ∈ Icc b c ∩ Icc a b,
      ¬(f x ∈ Icc a b ∧ (f^[2]) x ∈ Icc a b) ∧ ¬((f^[2]) x = x ∧ f x ∈ Icc a b) := by
    rintro x ⟨⟨hbx, _⟩, ⟨_, hxb⟩⟩
    obtain rfl : x = b := le_antisymm hxb hbx
    have hf2 : (f^[2]) x = c := by change f (f x) = c; rw [hfb, hfa]
    exact ⟨fun ⟨_, hm⟩ ↦ by rw [hf2] at hm; linarith [hm.2],
      fun ⟨heq, _⟩ ↦ hbc.ne' (hf2 ▸ heq)⟩
  obtain ⟨z, hz, hmin⟩ :=
    exists_minimalPeriod_of_periodThreePattern hf hbc.le hab.le hcov10 hcov01 hcov00 hbdy hn
  rw [union_comm, Icc_union_Icc_eq_Icc hab.le hbc.le] at hz
  exact ⟨z, hz, hmin⟩

/-- **Li--Yorke Period-Three Theorem (convex-hull localization)**: if $f : \mathbb{R} \to
\mathbb{R}$ is continuous and $x_0 \in \mathbb{R}$ has minimal period $3$ under $f$, then for every
integer $n \ge 1$ there exists a periodic point $z$ of $f$ of minimal period $n$ lying in the
compact convex hull
$[\min\{x_0, f(x_0), f^2(x_0)\}, \max\{x_0, f(x_0), f^2(x_0)\}]$. -/
theorem exists_mem_Icc_minimalPeriod_of_minimalPeriod_three
    {f : ℝ → ℝ} (hf : Continuous f) {x₀ : ℝ} (hx₀ : minimalPeriod f x₀ = 3)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ z ∈ Icc (min x₀ (min (f x₀) ((f^[2]) x₀))) (max x₀ (max (f x₀) ((f^[2]) x₀))),
      minimalPeriod f z = n := by
  obtain ⟨a, b, c, rfl, rfl, hab, hbc, _, hdich⟩ :=
    coversInterval_dichotomy_of_minimalPeriod_three hf hx₀
  rcases hdich with ⟨_, hfb, hfc, hcov01, _, hcov10, hcov11⟩ |
    ⟨hfa, hfb, _, hcov10, _, hcov00, hcov01⟩
  · exact exists_minimalPeriod_of_adjacent_periodThreePattern_left hf hab hbc
      hcov01 hcov10 hcov11 hfb hfc hn
  · exact exists_minimalPeriod_of_adjacent_periodThreePattern_right hf hab hbc
      hcov10 hcov01 hcov00 hfb hfa hn

/-- **Li--Yorke Period-Three Theorem**: if $f : \mathbb{R} \to \mathbb{R}$ is continuous and
possesses a point of minimal period $3$, then for every integer $n \ge 1$, $f$ possesses a periodic
point of minimal period $n$. -/
theorem exists_minimalPeriod_of_minimalPeriod_three
    {f : ℝ → ℝ} (hf : Continuous f) (h3 : ∃ x₀ : ℝ, minimalPeriod f x₀ = 3)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : ℝ, minimalPeriod f z = n := by
  obtain ⟨x₀, hx₀⟩ := h3
  obtain ⟨z, _, hz⟩ := exists_mem_Icc_minimalPeriod_of_minimalPeriod_three hf hx₀ hn
  exact ⟨z, hz⟩

/-- Non-vacuity witness for period-three forcing on $\mathbb{R}$: the continuous tent map
$x \mapsto 2 \min(x, 1 - x)$ admits a point of minimal period $3$ (namely $2/7$), whereas the
continuous identity map on $\mathbb{R}$ admits no point of minimal period $3$. -/
theorem exists_continuous_minimalPeriod_three_and_not :
    (∃ f : ℝ → ℝ, Continuous f ∧ ∃ x₀ : ℝ, minimalPeriod f x₀ = 3) ∧
      (∃ g : ℝ → ℝ, Continuous g ∧ ¬ ∃ x₀ : ℝ, minimalPeriod g x₀ = 3) := by
  let f : ℝ → ℝ := fun x ↦ 2 * min x (1 - x)
  refine ⟨⟨f, by fun_prop, 2 / 7, ?_⟩, ⟨id, continuous_id, ?_⟩⟩
  · have hf1 : f (2 / 7) = 4 / 7 := by dsimp only [f]; rw [min_eq_left (by norm_num)]; norm_num
    have hf2 : f (4 / 7) = 6 / 7 := by dsimp only [f]; rw [min_eq_right (by norm_num)]; norm_num
    have hf3 : f (6 / 7) = 2 / 7 := by dsimp only [f]; rw [min_eq_right (by norm_num)]; norm_num
    have hper3 : IsPeriodicPt f 3 (2 / 7) := by
      change f (f (f (2 / 7))) = 2 / 7; rw [hf1, hf2, hf3]
    have hnot1 : ¬ IsFixedPt f (2 / 7) := by rw [IsFixedPt, hf1]; norm_num
    have hdvd : minimalPeriod f (2 / 7) ∣ 3 := hper3.minimalPeriod_dvd
    have hpos : 0 < minimalPeriod f (2 / 7) := hper3.minimalPeriod_pos (by decide)
    have hle : minimalPeriod f (2 / 7) ≤ 3 := hper3.minimalPeriod_le (by decide)
    have hne1 : minimalPeriod f (2 / 7) ≠ 1 := by rwa [Ne, minimalPeriod_eq_one_iff_isFixedPt]
    have hne2 : minimalPeriod f (2 / 7) ≠ 2 := fun h2 ↦ by rw [h2] at hdvd; omega
    omega
  · rintro ⟨x₀, hx₀⟩
    rw [minimalPeriod_id] at hx₀
    omega

end PeriodThreeForcing

end Dynamics
