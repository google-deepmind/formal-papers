module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Basic
import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Bounded Partial Quotients, Badly Approximable Numbers, and Markov--Lagrange Constants

This module connects the partial denominators $a_{k+1}(\xi)$ of the regular continued fraction of
$\xi \in \mathbb{R}$ (`Real.partialQuotient`, `Real.HasBoundedPartialQuotients`) to bad
approximability (`TauCeti.BadlyApproximable`) and the Markov--Lagrange approximation constant
$c(\xi) = \liminf_{m \to \infty} (m + 1)\,\|(m + 1)\xi\|_{\mathbb{Z}}$
(`TauCeti.markovConstant`), establishes invariance under reciprocal and nonsingular rational
Möbius transformations, and proves Hurwitz's universal $1 / \sqrt{5}$ bound together with the
exact evaluation $c(\varphi) = 1 / \sqrt{5}$ at the golden ratio $\varphi = (1 + \sqrt{5}) / 2$:

- Partial quotients `Real.partialQuotient`, bounded partial quotients
  `Real.HasBoundedPartialQuotients`, and the Markov--Lagrange constant `TauCeti.markovConstant`,
  accompanied by explicit filter boundedness (`≥ 0`) and coboundedness (`≤ 1`, via Dirichlet's
  theorem) along `Filter.atTop` (`TauCeti.isBoundedUnder_ge_markovSeq`,
  `TauCeti.isCoboundedUnder_ge_markovSeq`).
- Two-sided partial-quotient convergent estimates for irrational $\xi$
  (`Irrational.one_le_partialQuotient`, `Irrational.partialQuotient_mul_den_convergent_le`,
  `Irrational.den_convergent_succ_le_partialQuotient_add_one_mul`,
  `Irrational.one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent`,
  `Irrational.abs_sub_convergent_le_one_div_partialQuotient_mul_sq`).
- Three-way equivalence between `TauCeti.BadlyApproximable`, `Real.HasBoundedPartialQuotients`,
  and `0 < TauCeti.markovConstant ξ`
  (`TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients`,
  `TauCeti.badlyApproximable_iff_markovConstant_pos`,
  `TauCeti.hasBoundedPartialQuotients_iff_markovConstant_pos`,
  `TauCeti.badlyApproximable_tfae`) together with quantitative partial-quotient and
  Markov-constant bounds (`Real.partialQuotient_le_floor_one_div`,
  `TauCeti.one_div_add_two_le_markovConstant_of_partialQuotient_le`).
- Reciprocal and $\mathrm{PGL}_2(\mathbb{Q})$ Möbius invariance of `TauCeti.BadlyApproximable`
  and `Real.HasBoundedPartialQuotients` (`TauCeti.BadlyApproximable.inv`,
  `TauCeti.badlyApproximable_inv_iff`, `TauCeti.badlyApproximable_mul_add_div_mul_add_iff`,
  `Real.hasBoundedPartialQuotients_inv_iff`,
  `Real.hasBoundedPartialQuotients_mul_add_div_mul_add_iff`).
- Hurwitz's universal bound $0 \le c(\xi) \le 1 / \sqrt{5}$ (`TauCeti.markovConstant_nonneg`,
  `TauCeti.markovConstant_le_one_div_sqrt_five`), vanishing on rationals and on numbers with
  irrationality exponent $> 2$ (`TauCeti.markovConstant_ratCast`,
  `TauCeti.markovConstant_eq_zero_of_two_lt_irrationalityExponent`,
  `Liouville.markovConstant_eq_zero`), the quantitative lower bound
  $q\,\|q\varphi\|_{\mathbb{Z}} \ge 1 / (\sqrt{5} + 1 / (2 q))$ for all $q \ge 1$
  (`Real.one_div_sqrt_five_add_one_div_two_mul_le_mul_distInt_goldenRatio`), exact evaluation
  $c(\varphi) = 1 / \sqrt{5}$ (`TauCeti.markovConstant_goldenRatio`), optimality of $\sqrt{5}$
  in Hurwitz's theorem (`Real.finite_rat_abs_sub_goldenRatio_lt_of_sqrt_five_lt`), and
  `[Nontrivial]` witnesses for `Real.HasBoundedPartialQuotients`.

## Main declarations

- `Real.partialQuotient`, `Real.HasBoundedPartialQuotients`, `TauCeti.markovConstant`: partial
  quotients, bounded partial quotients, and the Markov--Lagrange constant.
- `Irrational.one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent`,
  `Irrational.abs_sub_convergent_le_one_div_partialQuotient_mul_sq`: two-sided convergent bounds
  in terms of partial quotients.
- `TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients`,
  `TauCeti.badlyApproximable_iff_markovConstant_pos`,
  `TauCeti.hasBoundedPartialQuotients_iff_markovConstant_pos`: three-way characterization of badly
  approximable numbers.
- `TauCeti.BadlyApproximable.inv`, `TauCeti.badlyApproximable_inv_iff`,
  `TauCeti.badlyApproximable_mul_add_div_mul_add_iff`: reciprocal and $\mathrm{PGL}_2(\mathbb{Q})$
  invariance of bad approximability.
- `TauCeti.markovConstant_le_one_div_sqrt_five`, `TauCeti.markovConstant_goldenRatio`,
  `Real.finite_rat_abs_sub_goldenRatio_lt_of_sqrt_five_lt`: Hurwitz's sharp $1 / \sqrt{5}$ theorem
  and optimality at the golden ratio.

## References

* Boris Springborn, *The worst approximable rational numbers*, arXiv:2209.15542 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter GenContFract
open GenContFract (of)
open scoped ENNReal

namespace Real

/-! ### Partial quotients and bounded partial quotients -/

/-- The `(k + 1)`-st partial quotient $a_{k+1}(\xi) \in \mathbb{N}$ of the regular continued
fraction expansion of $\xi \in \mathbb{R}$, equal to the positive integer `k`-th partial
denominator when `(GenContFract.of ξ)` has not terminated at step `k` and `0` when it has
terminated at step `k`. -/
noncomputable def partialQuotient (ξ : ℝ) (k : ℕ) : ℕ :=
  match (of ξ).partDens.get? k with
  | none => 0
  | some b => ⌊b⌋₊

/-- Definitional equality for `Real.partialQuotient`. -/
theorem partialQuotient_def (ξ : ℝ) (k : ℕ) :
    ξ.partialQuotient k =
      match (of ξ).partDens.get? k with
      | none => 0
      | some b => ⌊b⌋₊ := by
  rfl

/-- Once `(GenContFract.of ξ)` has terminated at step `k`, `ξ.partialQuotient k = 0`. -/
@[simp, grind =]
theorem partialQuotient_of_terminatedAt {ξ : ℝ} {k : ℕ} (ht : (of ξ).TerminatedAt k) :
    ξ.partialQuotient k = 0 := by
  rw [partialQuotient_def, terminatedAt_iff_partDen_none.mp ht]

private lemma exists_partDen_eq_partialQuotient {ξ : ℝ} {k : ℕ}
    (ht : ¬(of ξ).TerminatedAt k) :
    1 ≤ ξ.partialQuotient k ∧
      (of ξ).partDens.get? k = some ((ξ.partialQuotient k : ℕ) : ℝ) := by
  have hne : (of ξ).partDens.get? k ≠ none := mt terminatedAt_iff_partDen_none.mpr ht
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
  have hb1 : (1 : ℝ) ≤ b := of_one_le_get?_partDen hb
  obtain ⟨z, rfl⟩ := exists_int_eq_of_partDen hb
  have hz1 : 1 ≤ z := by exact_mod_cast hb1
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
  have hn1 : 1 ≤ n := by omega
  have hpq : ξ.partialQuotient k = n := by
    rw [partialQuotient_def, hb]
    exact_mod_cast Nat.floor_natCast n
  exact ⟨hpq ▸ hn1, by rw [hpq]; exact_mod_cast hb⟩

/-- Before termination at step `k`, the partial quotient `ξ.partialQuotient k` is at least `1`. -/
theorem one_le_partialQuotient_of_not_terminatedAt {ξ : ℝ} {k : ℕ}
    (ht : ¬(of ξ).TerminatedAt k) : 1 ≤ ξ.partialQuotient k :=
  (exists_partDen_eq_partialQuotient ht).1

/-- Before termination at step `k`, `(ξ.partialQuotient k : ℝ)` equals the `k`-th partial
denominator `((GenContFract.of ξ).partDens.get? k).getD 0`. -/
theorem cast_partialQuotient_of_not_terminatedAt {ξ : ℝ} {k : ℕ}
    (ht : ¬(of ξ).TerminatedAt k) :
    ((ξ.partialQuotient k : ℕ) : ℝ) = ((of ξ).partDens.get? k).getD 0 := by
  rw [(exists_partDen_eq_partialQuotient ht).2, Option.getD_some]

/-- `ξ.partialQuotient k = 0` if and only if `(GenContFract.of ξ)` has terminated at step `k`. -/
theorem partialQuotient_eq_zero_iff {ξ : ℝ} {k : ℕ} :
    ξ.partialQuotient k = 0 ↔ (of ξ).TerminatedAt k := by
  refine ⟨fun h0 ↦ ?_, partialQuotient_of_terminatedAt⟩
  by_contra ht
  have h1 := one_le_partialQuotient_of_not_terminatedAt ht
  omega

/-- For every integer `m : ℤ` and every `k : ℕ`, `(m : ℝ).partialQuotient k = 0`. -/
@[simp, grind =]
theorem partialQuotient_intCast (m : ℤ) (k : ℕ) : (m : ℝ).partialQuotient k = 0 := by
  apply partialQuotient_of_terminatedAt
  rw [terminatedAt_iff_s_none, of_s_of_int, Stream'.Seq.get?_nil]

/-- Adding an integer `m : ℤ` preserves all partial quotients `a_{k+1}` (`k : ℕ`). -/
@[simp, grind =]
theorem partialQuotient_add_intCast (ξ : ℝ) (m : ℤ) (k : ℕ) :
    (ξ + m).partialQuotient k = ξ.partialQuotient k := by
  have hstream : ∀ j : ℕ, IntFractPair.stream (ξ + m) (j + 1) = IntFractPair.stream ξ (j + 1) := by
    intro j
    rcases eq_or_ne (Int.fract ξ) 0 with hfr0 | hfr_ne
    · obtain ⟨a, rfl⟩ : ∃ a : ℤ, ξ = a := ⟨⌊ξ⌋, sub_eq_zero.mp hfr0⟩
      rw [show ((a : ℝ) + m) = ((a + m : ℤ) : ℝ) by push_cast; rfl,
        IntFractPair.stream_succ_of_int, IntFractPair.stream_succ_of_int]
    · have hfr_add : Int.fract (ξ + m) = Int.fract ξ := Int.fract_add_intCast ξ m
      rw [IntFractPair.stream_succ (hfr_add.symm ▸ hfr_ne), IntFractPair.stream_succ hfr_ne,
        hfr_add]
  have hs : (of (ξ + m)).s.get? k = (of ξ).s.get? k := by
    cases h1 : IntFractPair.stream ξ (k + 1) with
    | none =>
      have ht1 : (of ξ).TerminatedAt k :=
        of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr h1
      have ht2 : (of (ξ + m)).TerminatedAt k :=
        of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr ((hstream k).trans h1)
      rw [terminatedAt_iff_s_none.mp ht2, terminatedAt_iff_s_none.mp ht1]
    | some ifp =>
      rw [get?_of_eq_some_of_succ_get?_intFractPair_stream ((hstream k).trans h1),
        get?_of_eq_some_of_succ_get?_intFractPair_stream h1]
  have hp : (of (ξ + m)).partDens.get? k = (of ξ).partDens.get? k := by
    cases hsk : (of ξ).s.get? k with
    | none =>
      rw [partDen_none_iff_s_none.mpr (hs.trans hsk), partDen_none_iff_s_none.mpr hsk]
    | some gp =>
      rw [partDen_eq_s_b (hs.trans hsk), partDen_eq_s_b hsk]
  rw [partialQuotient_def, partialQuotient_def, hp]

/-- A real number `ξ` *has bounded partial quotients* if `ξ` is irrational and there exists
`M ∈ ℕ` such that `ξ.partialQuotient k ≤ M` for all `k ∈ ℕ`. -/
def HasBoundedPartialQuotients (ξ : ℝ) : Prop :=
  Irrational ξ ∧ ∃ M : ℕ, ∀ k : ℕ, ξ.partialQuotient k ≤ M

/-- Definitional equality for `Real.HasBoundedPartialQuotients`. -/
theorem hasBoundedPartialQuotients_def (ξ : ℝ) :
    ξ.HasBoundedPartialQuotients = (Irrational ξ ∧ ∃ M : ℕ, ∀ k : ℕ, ξ.partialQuotient k ≤ M) := by
  rfl

/-- Unfolding characterization of `Real.HasBoundedPartialQuotients`. -/
@[grind =]
theorem hasBoundedPartialQuotients_iff {ξ : ℝ} :
    ξ.HasBoundedPartialQuotients ↔ Irrational ξ ∧ ∃ M : ℕ, ∀ k : ℕ, ξ.partialQuotient k ≤ M := by
  rfl

/-- Every real number with bounded partial quotients is irrational. -/
theorem HasBoundedPartialQuotients.irrational {ξ : ℝ} (h : ξ.HasBoundedPartialQuotients) :
    Irrational ξ :=
  h.1

/-- No rational number has bounded partial quotients. -/
theorem _root_.Rat.not_hasBoundedPartialQuotients (r : ℚ) :
    ¬(r : ℝ).HasBoundedPartialQuotients :=
  fun h ↦ r.not_irrational h.irrational

/-- Adding an integer preserves `Real.HasBoundedPartialQuotients`. -/
theorem hasBoundedPartialQuotients_add_intCast_iff {ξ : ℝ} {m : ℤ} :
    (ξ + m).HasBoundedPartialQuotients ↔ ξ.HasBoundedPartialQuotients := by
  simp [hasBoundedPartialQuotients_iff]

/-! ### Partial-quotient convergent bounds -/

/-- For irrational `ξ`, every partial quotient `ξ.partialQuotient k` is at least `1`. -/
theorem _root_.Irrational.one_le_partialQuotient {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    1 ≤ ξ.partialQuotient k :=
  one_le_partialQuotient_of_not_terminatedAt (hξ.not_of_terminatedAt k)

/-- Lower bound `a_{k+1}(ξ) * q_k(ξ) ≤ q_{k+1}(ξ)` before termination at step `k`. -/
theorem partialQuotient_mul_den_convergent_le_of_not_terminatedAt {ξ : ℝ} {k : ℕ}
    (ht : ¬(of ξ).TerminatedAt k) :
    ξ.partialQuotient k * (ξ.convergent k).den ≤ (ξ.convergent (k + 1)).den := by
  have hb := (exists_partDen_eq_partialQuotient ht).2
  have hle := le_of_succ_get?_den hb
  rw [← den_convergent, ← den_convergent] at hle
  exact_mod_cast hle

/-- Upper bound `q_{k+1}(ξ) ≤ (a_{k+1}(ξ) + 1) * q_k(ξ)` before termination at step `k`. -/
theorem den_convergent_succ_le_partialQuotient_add_one_mul_of_not_terminatedAt {ξ : ℝ} {k : ℕ}
    (ht : ¬(of ξ).TerminatedAt k) :
    (ξ.convergent (k + 1)).den ≤ (ξ.partialQuotient k + 1) * (ξ.convergent k).den := by
  have hb := (exists_partDen_eq_partialQuotient ht).2
  have hle := of_den_le_partDen_add_one_mul_den hb
  rw [← den_convergent, ← den_convergent] at hle
  exact_mod_cast hle

/-- **Partial-quotient denominator lower bound** for irrational `ξ`:
`a_{k+1}(ξ) * q_k(ξ) ≤ q_{k+1}(ξ)`. -/
theorem _root_.Irrational.partialQuotient_mul_den_convergent_le {ξ : ℝ} (hξ : Irrational ξ)
    (k : ℕ) :
    ξ.partialQuotient k * (ξ.convergent k).den ≤ (ξ.convergent (k + 1)).den :=
  partialQuotient_mul_den_convergent_le_of_not_terminatedAt (hξ.not_of_terminatedAt k)

/-- **Partial-quotient denominator upper bound** for irrational `ξ`:
`q_{k+1}(ξ) ≤ (a_{k+1}(ξ) + 1) * q_k(ξ)`. -/
theorem _root_.Irrational.den_convergent_succ_le_partialQuotient_add_one_mul {ξ : ℝ}
    (hξ : Irrational ξ) (k : ℕ) :
    (ξ.convergent (k + 1)).den ≤ (ξ.partialQuotient k + 1) * (ξ.convergent k).den :=
  den_convergent_succ_le_partialQuotient_add_one_mul_of_not_terminatedAt (hξ.not_of_terminatedAt k)

/-- Convergent error upper bound `|ξ - p_k / q_k| ≤ 1 / (a_{k+1} * q_k ^ 2)` before termination
at step `k`. -/
theorem abs_sub_convergent_le_one_div_partialQuotient_mul_sq_of_not_terminatedAt {ξ : ℝ} {k : ℕ}
    (ht : ¬(of ξ).TerminatedAt k) :
    |ξ - ξ.convergent k| ≤
      1 / ((ξ.partialQuotient k : ℝ) * ((ξ.convergent k).den : ℝ) ^ 2) := by
  have ha1 : (1 : ℝ) ≤ ξ.partialQuotient k :=
    by exact_mod_cast one_le_partialQuotient_of_not_terminatedAt ht
  have hq_pos : (0 : ℝ) < (ξ.convergent k).den := by exact_mod_cast (ξ.convergent k).pos
  have hden_le : (ξ.partialQuotient k : ℝ) * (ξ.convergent k).den ≤ (ξ.convergent (k + 1)).den :=
    by exact_mod_cast partialQuotient_mul_den_convergent_le_of_not_terminatedAt ht
  refine (abs_sub_convergent_le ξ k).trans ?_
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (ξ.partialQuotient k : ℝ) * ((ξ.convergent k).den : ℝ) ^ 2
      = ((ξ.convergent k).den : ℝ) * ((ξ.partialQuotient k : ℝ) * (ξ.convergent k).den) := by ring
    _ ≤ ((ξ.convergent k).den : ℝ) * (ξ.convergent (k + 1)).den :=
      mul_le_mul_of_nonneg_left hden_le hq_pos.le

/-- **Partial-quotient convergent error lower bound** for irrational `ξ`:
`1 / ((a_{k+1}(ξ) + 2) * q_k(ξ) ^ 2) < |ξ - p_k(ξ) / q_k(ξ)|`. -/
theorem _root_.Irrational.one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent {ξ : ℝ}
    (hξ : Irrational ξ) (k : ℕ) :
    1 / ((ξ.partialQuotient k + 2 : ℝ) * ((ξ.convergent k).den : ℝ) ^ 2) <
      |ξ - ξ.convergent k| := by
  have hq_pos : (0 : ℝ) < (ξ.convergent k).den := by exact_mod_cast (ξ.convergent k).pos
  have hq1_pos : (0 : ℝ) < (ξ.convergent (k + 1)).den :=
    by exact_mod_cast (ξ.convergent (k + 1)).pos
  have hden_le : ((ξ.convergent (k + 1)).den : ℝ) ≤
      (ξ.partialQuotient k + 1 : ℝ) * (ξ.convergent k).den :=
    by exact_mod_cast hξ.den_convergent_succ_le_partialQuotient_add_one_mul k
  refine lt_of_le_of_lt ?_ (one_div_lt_abs_sub_convergent hξ k)
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc ((ξ.convergent k).den : ℝ) * ((ξ.convergent k).den + (ξ.convergent (k + 1)).den)
      ≤ ((ξ.convergent k).den : ℝ) *
          ((ξ.convergent k).den + (ξ.partialQuotient k + 1 : ℝ) * (ξ.convergent k).den) :=
        mul_le_mul_of_nonneg_left (by linarith) hq_pos.le
    _ = (ξ.partialQuotient k + 2 : ℝ) * ((ξ.convergent k).den : ℝ) ^ 2 := by ring

/-- **Partial-quotient convergent error upper bound** for irrational `ξ`:
`|ξ - p_k(ξ) / q_k(ξ)| ≤ 1 / (a_{k+1}(ξ) * q_k(ξ) ^ 2)`. -/
theorem _root_.Irrational.abs_sub_convergent_le_one_div_partialQuotient_mul_sq {ξ : ℝ}
    (hξ : Irrational ξ) (k : ℕ) :
    |ξ - ξ.convergent k| ≤
      1 / ((ξ.partialQuotient k : ℝ) * ((ξ.convergent k).den : ℝ) ^ 2) :=
  abs_sub_convergent_le_one_div_partialQuotient_mul_sq_of_not_terminatedAt
    (hξ.not_of_terminatedAt k)

/-- **Quantitative upper bound on partial quotients**: if `c ≤ q * Real.distInt (q * ξ)` for every
`q > 0` with `c > 0`, then `ξ.partialQuotient k ≤ ⌊1 / c⌋₊` for all `k ∈ ℕ`. -/
theorem partialQuotient_le_floor_one_div {ξ c : ℝ} (hc : 0 < c)
    (h : ∀ q : ℕ, 0 < q → c ≤ q * distInt (q * ξ)) (k : ℕ) :
    ξ.partialQuotient k ≤ ⌊1 / c⌋₊ := by
  by_cases ht : (of ξ).TerminatedAt k
  · simp [ht]
  · have ha_pos : (0 : ℝ) < ξ.partialQuotient k :=
      by exact_mod_cast one_le_partialQuotient_of_not_terminatedAt ht
    set qk := (ξ.convergent k).den
    set pk := (ξ.convergent k).num
    have hqk_pos : 0 < qk := (ξ.convergent k).pos
    have hqkR : (0 : ℝ) < qk := by exact_mod_cast hqk_pos
    have herr := abs_sub_convergent_le_one_div_partialQuotient_mul_sq_of_not_terminatedAt ht
    have hle : c ≤ 1 / (ξ.partialQuotient k : ℝ) := by
      calc c ≤ qk * distInt (qk * ξ) := h qk hqk_pos
        _ ≤ qk * |(qk : ℝ) * ξ - pk| :=
          mul_le_mul_of_nonneg_left (distInt_le_abs_sub_int (qk * ξ) pk) hqkR.le
        _ = (qk : ℝ) ^ 2 * |ξ - (pk : ℝ) / qk| :=
          TauCeti.mul_abs_mul_sub_eq_sq_mul_abs_sub_div hqkR ξ pk
        _ = (qk : ℝ) ^ 2 * |ξ - ξ.convergent k| := by rw [Rat.cast_def]
        _ ≤ (qk : ℝ) ^ 2 * (1 / ((ξ.partialQuotient k : ℝ) * (qk : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left herr (by positivity)
        _ = 1 / (ξ.partialQuotient k : ℝ) := by field_simp
    have ha_le : (ξ.partialQuotient k : ℝ) ≤ 1 / c := by
      have hmul : c * (ξ.partialQuotient k : ℝ) ≤ 1 := (le_div_iff₀ ha_pos).mp hle
      exact (le_div_iff₀ hc).mpr (by linarith)
    exact Nat.le_floor ha_le

end Real

namespace TauCeti

/-! ### The Markov--Lagrange approximation constant and filter guards -/

/-- The **Markov--Lagrange approximation constant**
$c(\xi) = \liminf_{m \to \infty} (m + 1)\,\|(m + 1)\xi\|_{\mathbb{Z}} \in \mathbb{R}$ of a real
number $\xi \in \mathbb{R}$. -/
noncomputable def markovConstant (ξ : ℝ) : ℝ :=
  liminf (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * Real.distInt ((m + 1 : ℕ) * ξ)) atTop

/-- Definitional equality for `TauCeti.markovConstant`. -/
theorem markovConstant_def (ξ : ℝ) :
    markovConstant ξ =
      liminf (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * Real.distInt ((m + 1 : ℕ) * ξ)) atTop := by
  rfl

/-- Explicit lower boundedness guard for the Markov--Lagrange sequence: every term
`(m + 1) * Real.distInt ((m + 1) * ξ)` is nonnegative, so `Filter.liminf` never hits `sSup ∅`. -/
theorem isBoundedUnder_ge_markovSeq (ξ : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * Real.distInt ((m + 1 : ℕ) * ξ)) :=
  isBoundedUnder_of ⟨0, fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.distInt_nonneg _)⟩

/-- Infinitely many indices `m : ℕ` satisfy `(m + 1) * Real.distInt ((m + 1) * ξ) ≤ 1`
(Dirichlet's theorem in nearest-integer form). -/
theorem frequently_markovSeq_le_one (ξ : ℝ) :
    ∃ᶠ m : ℕ in atTop, ((m + 1 : ℕ) : ℝ) * Real.distInt ((m + 1 : ℕ) * ξ) ≤ 1 := by
  rw [frequently_atTop]
  intro N
  obtain ⟨q, ⟨hq_pos, hq_le⟩, hq_gt⟩ :=
    (ξ.infinite_setOf_mul_abs_mul_sub_round_le_one).exists_gt N
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq_pos.ne'
  exact ⟨m, by omega, by rwa [Real.distInt_def]⟩

/-- Explicit coboundedness guard for the Markov--Lagrange sequence: infinitely many terms are at
most `1`, so `Filter.liminf` never degenerates on unbounded-above lower-bound sets. -/
theorem isCoboundedUnder_ge_markovSeq (ξ : ℝ) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * Real.distInt ((m + 1 : ℕ) * ξ)) :=
  IsCoboundedUnder.of_frequently_le (frequently_markovSeq_le_one ξ)

/-- The Markov--Lagrange constant is nonnegative for every real number `ξ`. -/
theorem markovConstant_nonneg (ξ : ℝ) : 0 ≤ markovConstant ξ := by
  rw [markovConstant_def]
  exact le_liminf_of_le (isCoboundedUnder_ge_markovSeq ξ)
    (Eventually.of_forall fun m ↦ mul_nonneg (Nat.cast_nonneg _) (Real.distInt_nonneg _))

/-- Dirichlet's theorem bounds `markovConstant ξ ≤ 1` for every real number `ξ`. -/
theorem markovConstant_le_one (ξ : ℝ) : markovConstant ξ ≤ 1 := by
  rw [markovConstant_def]
  exact liminf_le_of_frequently_le (frequently_markovSeq_le_one ξ) (isBoundedUnder_ge_markovSeq ξ)

/-- Integer-shift invariance of `TauCeti.markovConstant`. -/
@[simp]
theorem markovConstant_add_intCast (ξ : ℝ) (k : ℤ) :
    markovConstant (ξ + k) = markovConstant ξ := by
  rw [markovConstant_def, markovConstant_def]
  congr 1 with m
  rw [show ((m + 1 : ℕ) : ℝ) * (ξ + k) =
      ((m + 1 : ℕ) : ℝ) * ξ + (((m + 1 : ℕ) * k : ℤ) : ℝ) by push_cast; ring,
    Real.distInt_add_intCast]

/-- Negation invariance of `TauCeti.markovConstant`. -/
@[simp]
theorem markovConstant_neg (ξ : ℝ) : markovConstant (-ξ) = markovConstant ξ := by
  rw [markovConstant_def, markovConstant_def]
  congr 1 with m
  rw [mul_neg, Real.distInt_neg]

/-- Every rational number `r : ℚ` has Markov--Lagrange constant `0`. -/
@[simp, grind =]
theorem markovConstant_ratCast (r : ℚ) : markovConstant r = 0 := by
  refine le_antisymm ?_ (markovConstant_nonneg r)
  rw [markovConstant_def]
  refine liminf_le_of_frequently_le ?_ (isBoundedUnder_ge_markovSeq r)
  rw [frequently_atTop]
  intro N
  set q := (N + 1) * r.den
  have hq_pos : 0 < q := Nat.mul_pos N.succ_pos r.den_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hq_pos.ne'
  refine ⟨m, ?_, ?_⟩
  · have hge : N + 1 ≤ q := Nat.le_mul_of_pos_right _ r.den_pos
    omega
  · rw [← hm, Real.distInt_def, r.abs_den_mul_sub_round_eq_zero, mul_zero]

/-! ### Quantitative Markov-constant lower bound and three-way characterization -/

/-- **Quantitative lower bound on the Markov--Lagrange constant**: if `ξ` is irrational and
`ξ.partialQuotient k ≤ M` for all `k ∈ ℕ`, then `1 / (M + 2 : ℝ) ≤ markovConstant ξ`. -/
theorem one_div_add_two_le_markovConstant_of_partialQuotient_le {ξ : ℝ} (hξ : Irrational ξ)
    {M : ℕ} (hM : ∀ k : ℕ, ξ.partialQuotient k ≤ M) :
    1 / (M + 2 : ℝ) ≤ markovConstant ξ := by
  classical
  rw [markovConstant_def]
  refine le_liminf_of_le (isCoboundedUnder_ge_markovSeq ξ) ?_
  rw [eventually_atTop]
  refine ⟨0, fun m _ ↦ ?_⟩
  set q := m + 1
  have hq1 : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le m)
  obtain ⟨m', hm'⟩ := ((Real.tendsto_den_convergent hξ).eventually_gt_atTop q).exists
  have hex : ∃ j : ℕ, q < (ξ.convergent j).den := ⟨m', hm'⟩
  let j := Nat.find hex
  have hj_spec : q < (ξ.convergent j).den := Nat.find_spec hex
  have hj_ne0 : j ≠ 0 := fun hj0 ↦ by
    have hd0 : (ξ.convergent 0).den = 1 := by simp [Real.convergent_zero]
    rw [hj0, hd0] at hj_spec
    omega
  obtain ⟨k, hjk⟩ := Nat.exists_eq_add_one_of_ne_zero hj_ne0
  rw [hjk] at hj_spec
  have hqk_le_q : (ξ.convergent k).den ≤ q := not_lt.mp (Nat.find_min hex (by omega : k < j))
  have hqk_pos : (0 : ℝ) < (ξ.convergent k).den := by exact_mod_cast (ξ.convergent k).pos
  have hdist_ge : |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| ≤
      Real.distInt (q * ξ) :=
    Real.abs_den_convergent_mul_sub_num_le_distInt (hξ.not_of_terminatedAt k) hq1 hj_spec
  have hconv_gt := hξ.one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent k
  have ha_le : (ξ.partialQuotient k : ℝ) ≤ M := by exact_mod_cast hM k
  calc 1 / ((M : ℝ) + 2)
      ≤ 1 / ((ξ.partialQuotient k : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = ((ξ.convergent k).den : ℝ) ^ 2 *
          (1 / ((ξ.partialQuotient k + 2 : ℝ) * ((ξ.convergent k).den : ℝ) ^ 2)) := by field_simp
    _ ≤ ((ξ.convergent k).den : ℝ) ^ 2 * |ξ - ξ.convergent k| :=
        mul_le_mul_of_nonneg_left hconv_gt.le (by positivity)
    _ = ((ξ.convergent k).den : ℝ) *
          |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| := by
        rw [Rat.cast_def, ← mul_abs_mul_sub_eq_sq_mul_abs_sub_div hqk_pos]
    _ ≤ (q : ℝ) * Real.distInt (q * ξ) :=
        mul_le_mul (by exact_mod_cast hqk_le_q) hdist_ge (abs_nonneg _) (Nat.cast_nonneg q)

/-- Every badly approximable real number has bounded partial quotients. -/
theorem BadlyApproximable.hasBoundedPartialQuotients {ξ : ℝ} (h : BadlyApproximable ξ) :
    ξ.HasBoundedPartialQuotients := by
  obtain ⟨c, hc, hq⟩ := badlyApproximable_iff.mp h
  refine ⟨h.irrational, ⌊1 / c⌋₊, Real.partialQuotient_le_floor_one_div hc fun q hq_pos ↦ ?_⟩
  rw [Real.distInt_def]
  exact hq q hq_pos

/-- Every real number with bounded partial quotients has strictly positive Markov--Lagrange
constant. -/
theorem _root_.Real.HasBoundedPartialQuotients.markovConstant_pos {ξ : ℝ}
    (h : ξ.HasBoundedPartialQuotients) : 0 < markovConstant ξ := by
  obtain ⟨hξ, M, hM⟩ := h
  exact (by positivity : (0 : ℝ) < 1 / (M + 2 : ℝ)).trans_le
    (one_div_add_two_le_markovConstant_of_partialQuotient_le hξ hM)

/-- Every real number with strictly positive Markov--Lagrange constant is badly approximable. -/
theorem badlyApproximable_of_markovConstant_pos {ξ : ℝ} (h : 0 < markovConstant ξ) :
    BadlyApproximable ξ := by
  classical
  have hξ : Irrational ξ := by
    rintro ⟨r, rfl⟩
    rw [markovConstant_ratCast] at h
    exact lt_irrefl 0 h
  have hev : ∀ᶠ m : ℕ in atTop,
      markovConstant ξ / 2 < ((m + 1 : ℕ) : ℝ) * Real.distInt ((m + 1 : ℕ) * ξ) :=
    eventually_lt_of_lt_liminf (half_lt_self h) (isBoundedUnder_ge_markovSeq ξ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let S : Finset ℝ := insert (markovConstant ξ / 2)
    ((Finset.Icc 1 N).image fun q : ℕ ↦ (q : ℝ) * Real.distInt (q * ξ))
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  have hS_pos : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · positivity
    · obtain ⟨q, hq_mem, rfl⟩ := Finset.mem_image.mp hx_img
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq_mem).1
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
      have hdist_pos : 0 < Real.distInt (q * ξ) := by
        refine (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦ ?_
        obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0
        exact (hξ.natCast_mul (by omega : q ≠ 0)).ne_int m hm
      exact mul_pos hq_pos hdist_pos
  refine badlyApproximable_iff.mpr
    ⟨S.min' hS_ne, (Finset.lt_min'_iff S hS_ne).mpr hS_pos, fun q hq_pos ↦ ?_⟩
  rw [← Real.distInt_def]
  rcases le_or_gt q N with hqN | hqN
  · exact Finset.min'_le S _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hq_pos, hqN⟩)))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq_pos.ne'
    have hmN : N ≤ m := by omega
    exact (Finset.min'_le S _ (Finset.mem_insert_self _ _)).trans (hN m hmN).le

/-- **Characterization of badly approximable numbers by bounded partial quotients.** -/
theorem badlyApproximable_iff_hasBoundedPartialQuotients {ξ : ℝ} :
    BadlyApproximable ξ ↔ ξ.HasBoundedPartialQuotients :=
  ⟨BadlyApproximable.hasBoundedPartialQuotients,
    fun h ↦ badlyApproximable_of_markovConstant_pos h.markovConstant_pos⟩

/-- **Characterization of badly approximable numbers by positivity of the Markov--Lagrange
constant.** -/
theorem badlyApproximable_iff_markovConstant_pos {ξ : ℝ} :
    BadlyApproximable ξ ↔ 0 < markovConstant ξ :=
  ⟨fun h ↦ h.hasBoundedPartialQuotients.markovConstant_pos, badlyApproximable_of_markovConstant_pos⟩

/-- **Equivalence between bounded partial quotients and positivity of the Markov--Lagrange
constant.** -/
theorem hasBoundedPartialQuotients_iff_markovConstant_pos {ξ : ℝ} :
    ξ.HasBoundedPartialQuotients ↔ 0 < markovConstant ξ :=
  badlyApproximable_iff_hasBoundedPartialQuotients.symm.trans
    badlyApproximable_iff_markovConstant_pos

/-- **Three-way characterization (`List.TFAE`) of badly approximable numbers.** -/
theorem badlyApproximable_tfae (ξ : ℝ) :
    List.TFAE [BadlyApproximable ξ, ξ.HasBoundedPartialQuotients, 0 < markovConstant ξ] := by
  tfae_have 1 → 2 := BadlyApproximable.hasBoundedPartialQuotients
  tfae_have 2 → 3 := Real.HasBoundedPartialQuotients.markovConstant_pos
  tfae_have 3 → 1 := badlyApproximable_of_markovConstant_pos
  tfae_finish

/-! ### Reciprocal and rational Möbius invariance -/

/-- **Reciprocal invariance of bad approximability**: if `ξ` is badly approximable, so is `ξ⁻¹`. -/
theorem BadlyApproximable.inv {ξ : ℝ} (h : BadlyApproximable ξ) : BadlyApproximable ξ⁻¹ := by
  have hξ0 : ξ ≠ 0 := h.irrational.ne_zero
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ0
  obtain ⟨c, hc, hrat⟩ := badlyApproximable_iff_forall_ratCast.mp h
  set c' : ℝ := min (1 / (2 * |ξ|)) (2 * c / 9)
  have hc' : 0 < c' := lt_min (by positivity) (by positivity)
  refine badlyApproximable_iff_forall_ratCast.mpr ⟨c', hc', fun s ↦ ?_⟩
  have hs_den1 : (1 : ℝ) ≤ s.den := by exact_mod_cast s.pos
  have hs_sq1 : (1 : ℝ) ≤ (s.den : ℝ) ^ 2 := by nlinarith
  rcases le_or_gt (1 / (2 * |ξ|)) |ξ⁻¹ - s| with hfar | hclose
  · calc c' / (s.den : ℝ) ^ 2 ≤ c' := div_le_self hc'.le hs_sq1
      _ ≤ 1 / (2 * |ξ|) := min_le_left _ _
      _ ≤ |ξ⁻¹ - s| := hfar
  · have hinv_abs : |ξ⁻¹| = 1 / |ξ| := by rw [abs_inv, one_div]
    have hs_lo : 1 / (2 * |ξ|) < |(s : ℝ)| := by
      have htri : |ξ⁻¹| - |ξ⁻¹ - s| ≤ |(s : ℝ)| := by
        have := abs_sub_abs_le_abs_sub ξ⁻¹ (s : ℝ)
        linarith
      rw [hinv_abs] at htri
      have hhalf : 1 / |ξ| - 1 / (2 * |ξ|) = 1 / (2 * |ξ|) := by field_simp; ring
      linarith
    have hs_hi : |(s : ℝ)| < 3 / (2 * |ξ|) := by
      have htri : |(s : ℝ)| ≤ |ξ⁻¹| + |ξ⁻¹ - s| := by
        calc |(s : ℝ)| = |ξ⁻¹ - (ξ⁻¹ - s)| := by ring_nf
          _ ≤ |ξ⁻¹| + |ξ⁻¹ - s| := abs_sub _ _
      rw [hinv_abs] at htri
      have hthree : 1 / |ξ| + 1 / (2 * |ξ|) = 3 / (2 * |ξ|) := by field_simp; ring
      linarith
    have hs_pos : 0 < |(s : ℝ)| := (by positivity : (0 : ℝ) < 1 / (2 * |ξ|)).trans hs_lo
    have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs_pos
    have hsR0 : (s : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hs0
    have hden_inv : ((s⁻¹).den : ℝ) = |(s : ℝ)| * s.den := by
      rw [Rat.den_inv_of_ne_zero hs0]
      have hnum : (s.num : ℝ) = (s : ℝ) * s.den := by exact_mod_cast (Rat.mul_den_eq_num s).symm
      have hnat : ((s.num.natAbs : ℕ) : ℝ) = |(s.num : ℝ)| := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      rw [hnat, hnum, abs_mul, Nat.abs_cast]
    have hden_inv_le : ((s⁻¹).den : ℝ) ≤ 3 / (2 * |ξ|) * s.den := by
      rw [hden_inv]
      exact mul_le_mul_of_nonneg_right hs_hi.le (Nat.cast_nonneg _)
    have hden_inv_pos : (0 : ℝ) < (s⁻¹).den := by exact_mod_cast (s⁻¹).pos
    have hstep1 : c / (9 / (4 * |ξ| ^ 2) * (s.den : ℝ) ^ 2) ≤ |ξ - (s⁻¹ : ℚ)| := by
      refine le_trans ?_ (hrat s⁻¹)
      refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
      calc ((s⁻¹).den : ℝ) ^ 2 ≤ (3 / (2 * |ξ|) * s.den) ^ 2 :=
            pow_le_pow_left₀ hden_inv_pos.le hden_inv_le 2
        _ = 9 / (4 * |ξ| ^ 2) * (s.den : ℝ) ^ 2 := by ring
    have hid : |ξ⁻¹ - s| = |(s : ℝ)| / |ξ| * |ξ - (s⁻¹ : ℚ)| := by
      rw [Rat.cast_inv, show ξ⁻¹ - (s : ℝ) = -((s : ℝ) / ξ * (ξ - (s : ℝ)⁻¹)) by field_simp; ring,
        abs_neg, abs_mul, abs_div]
    rw [hid]
    calc c' / (s.den : ℝ) ^ 2
        ≤ (2 * c / 9) / (s.den : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (1 / (2 * |ξ|) / |ξ|) * (c / (9 / (4 * |ξ| ^ 2) * (s.den : ℝ) ^ 2)) := by
          field_simp; ring
      _ ≤ (|(s : ℝ)| / |ξ|) * |ξ - (s⁻¹ : ℚ)| := by
          refine mul_le_mul (div_le_div_of_nonneg_right hs_lo.le hξ_pos.le) hstep1
            (by positivity) (by positivity)

/-- `ξ⁻¹` is badly approximable if and only if `ξ` is badly approximable. -/
@[simp]
theorem badlyApproximable_inv_iff {ξ : ℝ} : BadlyApproximable ξ⁻¹ ↔ BadlyApproximable ξ :=
  ⟨fun h ↦ inv_inv ξ ▸ h.inv, BadlyApproximable.inv⟩

/-- **Rational Möbius (`PGL_2(ℚ)`) invariance of bad approximability**: for all `a, b, c, d : ℚ`
with `a * d - b * c ≠ 0`, `(a * ξ + b) / (c * ξ + d)` is badly approximable if and only if `ξ`
is badly approximable. -/
theorem badlyApproximable_mul_add_div_mul_add_iff {ξ : ℝ} {a b c d : ℚ}
    (h : a * d - b * c ≠ 0) :
    BadlyApproximable ((a * ξ + b) / (c * ξ + d)) ↔ BadlyApproximable ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hd : d ≠ 0 := fun hd0 ↦ h (by simp [hd0])
    have ha : a ≠ 0 := fun ha0 ↦ h (by simp [ha0])
    have hmap : ((a : ℝ) * ξ + b) / (((0 : ℚ) : ℝ) * ξ + d) =
        ((a / d : ℚ) : ℝ) * ξ + ((b / d : ℚ) : ℝ) := by
      simp only [Rat.cast_zero, zero_mul, zero_add, Rat.cast_div]
      field_simp
    rw [hmap, badlyApproximable_add_ratCast_iff,
      badlyApproximable_ratCast_mul_iff (div_ne_zero ha hd)]
  · by_cases hx : (c : ℝ) * ξ + d = 0
    · have hxq : ξ = ((-d / c : ℚ) : ℝ) := by
        have hcR : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
        push_cast
        field_simp
        linarith
      rw [hx, div_zero, show (0 : ℝ) = ((0 : ℚ) : ℝ) by simp]
      exact iff_of_false (Rat.not_badlyApproximable 0) (hxq ▸ Rat.not_badlyApproximable (-d / c))
    · have hmap : ((a : ℝ) * ξ + b) / (c * ξ + d) =
          (((b * c - a * d) / c : ℚ) : ℝ) * ((c : ℝ) * ξ + d)⁻¹ + ((a / c : ℚ) : ℝ) := by
        have hcR : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
        have hnum : (a : ℝ) * ξ + b = a / c * (c * ξ + d) + (b * c - a * d) / c := by
          field_simp; ring
        rw [hnum, add_div, mul_div_cancel_right₀ _ hx, div_eq_mul_inv _ ((c : ℝ) * ξ + d)]
        push_cast; ring
      have hk : (b * c - a * d) / c ≠ 0 :=
        div_ne_zero (fun h0 ↦ h (by grind)) hc
      rw [hmap, badlyApproximable_add_ratCast_iff, badlyApproximable_ratCast_mul_iff hk,
        badlyApproximable_inv_iff, badlyApproximable_add_ratCast_iff,
        badlyApproximable_ratCast_mul_iff hc]

end TauCeti

namespace Real

/-- `ξ⁻¹` has bounded partial quotients if and only if `ξ` has bounded partial quotients. -/
theorem hasBoundedPartialQuotients_inv_iff {ξ : ℝ} :
    ξ⁻¹.HasBoundedPartialQuotients ↔ ξ.HasBoundedPartialQuotients := by
  rw [← TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients,
    ← TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients,
    TauCeti.badlyApproximable_inv_iff]

/-- Rational Möbius (`PGL_2(ℚ)`) invariance of `Real.HasBoundedPartialQuotients`: for all
`a, b, c, d : ℚ` with `a * d - b * c ≠ 0`, `((a * ξ + b) / (c * ξ + d)).HasBoundedPartialQuotients`
holds if and only if `ξ.HasBoundedPartialQuotients` holds. -/
theorem hasBoundedPartialQuotients_mul_add_div_mul_add_iff {ξ : ℝ} {a b c d : ℚ}
    (h : a * d - b * c ≠ 0) :
    ((a * ξ + b) / (c * ξ + d)).HasBoundedPartialQuotients ↔ ξ.HasBoundedPartialQuotients := by
  rw [← TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients,
    ← TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients,
    TauCeti.badlyApproximable_mul_add_div_mul_add_iff h]

end Real

namespace TauCeti

/-! ### Hurwitz's universal `1 / √5` bound and vanishing criteria -/

/-- **Hurwitz's universal upper bound on the Markov--Lagrange constant**: for every `ξ ∈ ℝ`,
`markovConstant ξ ≤ 1 / √5`. -/
theorem markovConstant_le_one_div_sqrt_five (ξ : ℝ) : markovConstant ξ ≤ 1 / √5 := by
  by_cases hξ : Irrational ξ
  · rw [markovConstant_def]
    refine liminf_le_of_frequently_le ?_ (isBoundedUnder_ge_markovSeq ξ)
    rw [frequently_atTop]
    intro N
    have hinf := Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational hξ
    have hfin : {t : ℚ | t.den ≤ N ∧ (t : ℝ) ∈ Metric.ball ξ 1}.Finite :=
      (Metric.isBounded_ball (x := ξ) (r := 1)).finite_setOf_rat_den_le N
    obtain ⟨t, ht_hurw, ht_not⟩ := (hinf.sdiff hfin).nonempty
    have ht_ball : (t : ℝ) ∈ Metric.ball ξ 1 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
      have hden1 : (1 : ℝ) ≤ (t.den : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ t.den := by exact_mod_cast t.pos
        nlinarith
      have hsqrt5 : (1 : ℝ) < √5 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      exact ht_hurw.trans (div_lt_one (by positivity) |>.mpr (by nlinarith))
    have ht_den : N < t.den := not_le.mp fun hle ↦ ht_not ⟨hle, ht_ball⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero t.pos.ne'
    refine ⟨m, by omega, ?_⟩
    rw [← hm]
    have hden_pos : (0 : ℝ) < t.den := by exact_mod_cast t.pos
    calc (t.den : ℝ) * Real.distInt (t.den * ξ)
        ≤ (t.den : ℝ) * |(t.den : ℝ) * ξ - t.num| :=
          mul_le_mul_of_nonneg_left (Real.distInt_le_abs_sub_int _ t.num) hden_pos.le
      _ = (t.den : ℝ) ^ 2 * |ξ - (t.num : ℝ) / t.den| :=
          mul_abs_mul_sub_eq_sq_mul_abs_sub_div hden_pos ξ t.num
      _ = (t.den : ℝ) ^ 2 * |ξ - t| := by rw [Rat.cast_def]
      _ ≤ (t.den : ℝ) ^ 2 * (1 / (√5 * (t.den : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left ht_hurw.le (by positivity)
      _ = 1 / √5 := by field_simp
  · obtain ⟨r, rfl⟩ := not_not.mp hξ
    rw [markovConstant_ratCast]
    positivity

/-- Every real number `ξ` with `2 < irrationalityExponent ξ` has `markovConstant ξ = 0`. -/
theorem markovConstant_eq_zero_of_two_lt_irrationalityExponent {ξ : ℝ}
    (h : 2 < irrationalityExponent ξ) : markovConstant ξ = 0 := by
  refine le_antisymm ?_ (markovConstant_nonneg ξ)
  by_contra hpos
  have hbad := badlyApproximable_of_markovConstant_pos (not_le.mp hpos)
  rw [hbad.irrationalityExponent_eq] at h
  exact lt_irrefl _ h

/-- Every Liouville number has Markov--Lagrange constant `0`. -/
theorem _root_.Liouville.markovConstant_eq_zero {ξ : ℝ} (h : Liouville ξ) :
    markovConstant ξ = 0 := by
  apply markovConstant_eq_zero_of_two_lt_irrationalityExponent
  rw [(irrationalityExponent_eq_top_iff ξ).mpr h]
  exact ENNReal.ofNat_lt_top

end TauCeti

namespace Real

/-! ### Exact Markov--Lagrange constant of the golden ratio and optimality of `√5` -/

private lemma int_quad_golden_ne_zero (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 ≠ 0 := by
  intro h0
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0R : (p : ℝ) ^ 2 - p * q - (q : ℝ) ^ 2 = 0 := by exact_mod_cast h0
  set r : ℚ := (p : ℚ) / q
  have hr_sq : (r : ℝ) ^ 2 - r - 1 = 0 := by
    simp only [r, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    field_simp
    linarith
  have hfac : ((r : ℝ) - goldenRatio) * ((r : ℝ) - goldenConj) = 0 := by
    have hsum := goldenRatio_add_goldenConj
    have hprod := goldenRatio_mul_goldenConj
    calc ((r : ℝ) - goldenRatio) * ((r : ℝ) - goldenConj)
        = (r : ℝ) ^ 2 - (goldenRatio + goldenConj) * r + goldenRatio * goldenConj := by ring
      _ = (r : ℝ) ^ 2 - r - 1 := by rw [hsum, hprod]; ring
      _ = 0 := hr_sq
  rcases mul_eq_zero.mp hfac with hr1 | hr2
  · exact goldenRatio_irrational.ne_rat r (sub_eq_zero.mp hr1).symm
  · exact goldenConj_irrational.ne_rat r (sub_eq_zero.mp hr2).symm

/-- **Quantitative Diophantine lower bound at the golden ratio**: for every `q ≥ 1`,
`1 / (√5 + 1 / (2 * q)) ≤ q * Real.distInt (q * Real.goldenRatio)`. -/
theorem one_div_sqrt_five_add_one_div_two_mul_le_mul_distInt_goldenRatio {q : ℕ} (hq : 1 ≤ q) :
    1 / (√5 + 1 / (2 * (q : ℝ))) ≤ q * distInt (q * goldenRatio) := by
  set p : ℤ := round ((q : ℝ) * goldenRatio)
  set δ : ℝ := (q : ℝ) * goldenRatio - p
  have hδ_abs : |δ| = distInt (q * goldenRatio) := (distInt_def _).symm
  have hδ_le : |δ| ≤ 1 / 2 := hδ_abs ▸ distInt_le_half _
  set N : ℤ := p ^ 2 - p * q - (q : ℤ) ^ 2
  have hN1 : (1 : ℝ) ≤ |(N : ℝ)| :=
    by exact_mod_cast Int.one_le_abs (int_quad_golden_ne_zero p hq)
  have hN_fac : (N : ℝ) = -δ * ((q : ℝ) * √5 - δ) := by
    have hsum := goldenRatio_add_goldenConj
    have hprod := goldenRatio_mul_goldenConj
    have hdiff := goldenRatio_sub_goldenConj
    have hp_eq : (p : ℝ) = (q : ℝ) * goldenRatio - δ := by simp [δ]
    calc (N : ℝ) = (p : ℝ) ^ 2 - p * q - (q : ℝ) ^ 2 := by simp [N]
      _ = (p - q * goldenRatio) * (p - q * goldenConj) := by
          calc (p : ℝ) ^ 2 - p * q - (q : ℝ) ^ 2
              = (p : ℝ) ^ 2 - (goldenRatio + goldenConj) * p * q +
                  goldenRatio * goldenConj * (q : ℝ) ^ 2 := by rw [hsum, hprod]; ring
            _ = (p - q * goldenRatio) * (p - q * goldenConj) := by ring
      _ = (-δ) * ((q : ℝ) * (goldenRatio - goldenConj) - δ) := by rw [hp_eq]; ring
      _ = -δ * ((q : ℝ) * √5 - δ) := by rw [hdiff]
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hsqrt5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have h1_le : 1 ≤ distInt (q * goldenRatio) * ((q : ℝ) * √5 + 1 / 2) := by
    calc (1 : ℝ) ≤ |(N : ℝ)| := hN1
      _ = |-δ * ((q : ℝ) * √5 - δ)| := by rw [hN_fac]
      _ = |δ| * |(q : ℝ) * √5 - δ| := by rw [abs_mul, abs_neg]
      _ ≤ |δ| * (|(q : ℝ) * √5| + |δ|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg δ)
      _ = |δ| * ((q : ℝ) * √5 + |δ|) := by rw [abs_of_pos (mul_pos hq_pos hsqrt5_pos)]
      _ ≤ distInt (q * goldenRatio) * ((q : ℝ) * √5 + 1 / 2) := by
          rw [hδ_abs]
          exact mul_le_mul_of_nonneg_left (by linarith) (distInt_nonneg _)
  have hden_pos : 0 < √5 + 1 / (2 * (q : ℝ)) := by positivity
  rw [div_le_iff₀ hden_pos]
  calc (1 : ℝ) ≤ distInt (q * goldenRatio) * ((q : ℝ) * √5 + 1 / 2) := h1_le
    _ = (q : ℝ) * distInt (q * goldenRatio) * (√5 + 1 / (2 * (q : ℝ))) := by field_simp

end Real

namespace TauCeti

/-- **Exact Markov--Lagrange constant of the golden ratio**:
`markovConstant Real.goldenRatio = 1 / √5`. -/
@[simp, grind =]
theorem markovConstant_goldenRatio : markovConstant Real.goldenRatio = 1 / √5 := by
  refine le_antisymm (markovConstant_le_one_div_sqrt_five Real.goldenRatio) ?_
  have hsqrt5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have htend : Tendsto
      (fun m : ℕ ↦ 1 / (√5 + 1 / (2 * ((m + 1 : ℕ) : ℝ)))) atTop (nhds (1 / √5)) := by
    have hdiv : Tendsto (fun m : ℕ ↦ 1 / (2 * ((m + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
      have hlin : Tendsto (fun m : ℕ ↦ 2 * ((m + 1 : ℕ) : ℝ)) atTop atTop := by
        simpa [Function.comp_def] using
          (tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat 1)).const_mul_atTop
            (by norm_num : (0 : ℝ) < 2)
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hlin
    have hden : Tendsto (fun m : ℕ ↦ √5 + 1 / (2 * ((m + 1 : ℕ) : ℝ))) atTop (nhds √5) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdiv
    exact tendsto_const_nhds.div hden hsqrt5_pos.ne'
  rw [← htend.liminf_eq, markovConstant_def]
  refine liminf_le_liminf
    (Eventually.of_forall fun m ↦
      Real.one_div_sqrt_five_add_one_div_two_mul_le_mul_distInt_goldenRatio
        (Nat.succ_le_succ (Nat.zero_le m)))
    (isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩)
    (isCoboundedUnder_ge_markovSeq Real.goldenRatio)

end TauCeti

namespace Real

/-- **Optimality of Hurwitz's constant `√5` at the golden ratio**: for every real constant
`C > √5`, only finitely many rationals `r : ℚ` satisfy `|φ - r| < 1 / (C * r.den ^ 2)`. -/
theorem finite_rat_abs_sub_goldenRatio_lt_of_sqrt_five_lt {C : ℝ} (hC : √5 < C) :
    {r : ℚ | |goldenRatio - r| < 1 / (C * (r.den : ℝ) ^ 2)}.Finite := by
  have hsqrt5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hC_pos : 0 < C := hsqrt5_pos.trans hC
  have hdiff_pos : 0 < C - √5 := sub_pos.mpr hC
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (2 * (C - √5)))
  have hfin : {r : ℚ | r.den ≤ N₀ ∧ (r : ℝ) ∈ Metric.ball goldenRatio 1}.Finite :=
    (Metric.isBounded_ball (x := goldenRatio) (r := 1)).finite_setOf_rat_den_le N₀
  refine hfin.subset fun r hr ↦ ?_
  rw [Set.mem_ofPred_eq] at hr
  have hden_pos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hden1 : (1 : ℝ) ≤ (r.den : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    nlinarith
  have hC_gt1 : 1 < C := by
    have : (1 : ℝ) < √5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hr_ball : (r : ℝ) ∈ Metric.ball goldenRatio 1 := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    exact hr.trans ((div_lt_one (by positivity)).mpr (by nlinarith))
  refine ⟨?_, hr_ball⟩
  by_contra hgt
  have hgtR : (N₀ : ℝ) < r.den := by exact_mod_cast not_le.mp hgt
  have h2q : 1 / (2 * (r.den : ℝ)) < C - √5 := by
    have h1 := hN₀.trans hgtR
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hlo := one_div_sqrt_five_add_one_div_two_mul_le_mul_distInt_goldenRatio r.pos
  have hhi : (r.den : ℝ) * distInt (r.den * goldenRatio) < 1 / C := by
    calc (r.den : ℝ) * distInt (r.den * goldenRatio)
        ≤ (r.den : ℝ) * |(r.den : ℝ) * goldenRatio - r.num| :=
          mul_le_mul_of_nonneg_left (distInt_le_abs_sub_int _ r.num) hden_pos.le
      _ = (r.den : ℝ) ^ 2 * |goldenRatio - (r.num : ℝ) / r.den| :=
          TauCeti.mul_abs_mul_sub_eq_sq_mul_abs_sub_div hden_pos goldenRatio r.num
      _ = (r.den : ℝ) ^ 2 * |goldenRatio - r| := by rw [Rat.cast_def]
      _ < (r.den : ℝ) ^ 2 * (1 / (C * (r.den : ℝ) ^ 2)) :=
          mul_lt_mul_of_pos_left hr (by positivity)
      _ = 1 / C := by field_simp
  have hlt_inv : 1 / C < 1 / (√5 + 1 / (2 * (r.den : ℝ))) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-! ### Explicit non-vacuity witnesses for `Real.HasBoundedPartialQuotients` -/

/-- The golden ratio `φ = (1 + √5) / 2` has bounded partial quotients. -/
theorem hasBoundedPartialQuotients_goldenRatio : goldenRatio.HasBoundedPartialQuotients := by
  rw [TauCeti.hasBoundedPartialQuotients_iff_markovConstant_pos,
    TauCeti.markovConstant_goldenRatio]
  have : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  positivity

/-- `√2` has bounded partial quotients. -/
theorem hasBoundedPartialQuotients_sqrt_two : (√2).HasBoundedPartialQuotients :=
  TauCeti.badlyApproximable_sqrt_two.hasBoundedPartialQuotients

/-- Liouville's constant `liouvilleNumber 10` is an irrational real number that does *not* have
bounded partial quotients. -/
theorem not_hasBoundedPartialQuotients_liouvilleNumber :
    ¬(liouvilleNumber 10).HasBoundedPartialQuotients := by
  rw [← TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients]
  exact fun h ↦ h.not_liouville (liouville_liouvilleNumber (by norm_num))

/-- Nontrivial positive witness for `Real.HasBoundedPartialQuotients`. -/
theorem exists_hasBoundedPartialQuotients : ∃ ξ : ℝ, ξ.HasBoundedPartialQuotients :=
  ⟨goldenRatio, hasBoundedPartialQuotients_goldenRatio⟩

/-- Nontrivial irrational negative witness for `Real.HasBoundedPartialQuotients`. -/
theorem exists_not_hasBoundedPartialQuotients :
    ∃ ξ : ℝ, Irrational ξ ∧ ¬ξ.HasBoundedPartialQuotients :=
  ⟨liouvilleNumber 10, (liouville_liouvilleNumber (by norm_num)).irrational,
    not_hasBoundedPartialQuotients_liouvilleNumber⟩

end Real
