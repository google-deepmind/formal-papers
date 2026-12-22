/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.RationalityDescent

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import PaperLib.RingTheory.PowerSeries.DFinite

/-!
# Nishioka's Transcendence Theorem for Degree-1 Linear Mahler Equations

This module proves Nishioka's theorem for degree-1 linear Mahler functional equations over formal
Laurent series and formal power series in characteristic zero, building on the rationality descent
and expansion invariants in `PaperLib.RingTheory.PowerSeries.RationalityDescent`, unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Nishioka's theorem over formal Laurent and power series**:
   * `LaurentSeries.mem_range_ratFunc_of_isAlgebraic_expand_eq`: over any field `K` of
     characteristic zero, if `2 ≤ d`, `a ≠ 0`, and `f : K⸨X⸩` is algebraic over `RatFunc K` and
     satisfies `f(X ^ d) = a(X) f(X) + b(X)`, then `f` belongs to `RatFunc K`.
   * `PowerSeries.isRational_of_isAlgebraic_expand_eq`: any power series `f : K⟦X⟧` algebraic over
     `K[X]` satisfying the same degree-1 Mahler equation is rational.
   * `PowerSeries.transcendental_of_not_isRational_expand_eq`,
     `PowerSeries.transcendental_coe_of_not_isRational_expand_eq`,
     `PowerSeries.transcendental_map_of_not_isRational_expand_eq`, and
     `PowerSeries.transcendental_coe_map_of_not_isRational_expand_eq`: contrapositive transcendence
     criteria over `K[X]` and `RatFunc K`, including scalar extensions along `ι : E →+* K`.

2. **Explicit positive and negative Mahler witnesses**:
   * Positive witness: `PowerSeries.isRational_geomSeries_of_expand`, recovering rationality of the
     algebraic geometric series `(1 - X : ℚ⟦X⟧)⁻¹` from its Mahler equation
     `G(X ^ 2) = (1 + X)⁻¹ G(X)`.
   * Negative witnesses: `PowerSeries.transcendental_lacunaryTwoSeries_rat` (transcendence over
     `ℚ[X]`), `LaurentSeries.transcendental_lacunaryTwoSeries_rat` (transcendence over
     `RatFunc ℚ`), and `PowerSeries.transcendental_mahlerSeries` (transcendence over `ℂ[X]`).

## Main results

* `LaurentSeries.mem_range_ratFunc_of_isAlgebraic_expand_eq`
* `PowerSeries.isRational_of_isAlgebraic_expand_eq`
* `PowerSeries.transcendental_of_not_isRational_expand_eq`,
  `PowerSeries.transcendental_coe_of_not_isRational_expand_eq`,
  `PowerSeries.transcendental_map_of_not_isRational_expand_eq`,
  `PowerSeries.transcendental_coe_map_of_not_isRational_expand_eq`
* `PowerSeries.isRational_geomSeries_of_expand`,
  `PowerSeries.transcendental_lacunaryTwoSeries_rat`,
  `LaurentSeries.transcendental_lacunaryTwoSeries_rat`,
  `PowerSeries.transcendental_mahlerSeries`

## References

* K. Nishioka, *Mahler Functions and Transcendence*, Lecture Notes in Math. **1631**,
  Springer-Verlag, Berlin, 1996, doi:10.1007/bfb0093672.
* K. Mahler, *Lectures on Transcendental Numbers*, Lecture Notes in Math. **546**,
  Springer-Verlag, Berlin, 1976, doi:10.1007/bfb0081107.
* Bartosz Sobolewski, Maciej Ulas, *Solutions of certain meta-Fibonacci recurrences*,
  arXiv:2204.04011 (2022) (source licensed under CC BY 4.0).

## Tags

Mahler equation, transcendence, formal power series, formal Laurent series, Nishioka theorem
-/

public section

open scoped Polynomial PowerSeries LaurentSeries RatFunc

/-! ### Part 1: Nishioka's theorem for degree-1 linear Mahler equations -/

namespace LaurentSeries

section Nishioka

open HahnSeries
open scoped WithZero

private theorem algebraMap_ratFunc_C {L : Type*} [Field L] (c : L) :
    algebraMap (RatFunc L) L⸨X⸩ (RatFunc.C c) = ((PowerSeries.C c : L⟦X⟧) : L⸨X⸩) := by
  rw [← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply L[X] (RatFunc L) L⸨X⸩]
  change (((Polynomial.C c : L[X]) : L⟦X⟧) : L⸨X⸩) = ((PowerSeries.C c : L⟦X⟧) : L⸨X⸩)
  rw [Polynomial.coe_C]

private noncomputable def ordAt {L : Type*} [Field L] (r : RatFunc L) (β : L) : ℤ :=
  (r.num.rootMultiplicity β : ℤ) - (r.denom.rootMultiplicity β : ℤ)

private theorem ordAt_div {L : Type*} [Field L] {p q : L[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (β : L) :
    ordAt (algebraMap L[X] (RatFunc L) p / algebraMap L[X] (RatFunc L) q) β =
      (p.rootMultiplicity β : ℤ) - (q.rootMultiplicity β : ℤ) := by
  classical
  let r : RatFunc L := algebraMap L[X] (RatFunc L) p / algebraMap L[X] (RatFunc L) q
  have hr : r ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)
  have hnum_ne : r.num ≠ 0 := RatFunc.num_ne_zero hr
  have hden_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hcross : r.num * q = p * r.denom := RatFunc.algebraMap_injective L <| by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero hden_ne)
      (RatFunc.algebraMap_ne_zero hq)).mp (RatFunc.num_div_denom r)
  have hmult := congrArg (fun f : L[X] ↦ f.rootMultiplicity β) hcross
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hnum_ne hq),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hp hden_ne)] at hmult
  change (r.num.rootMultiplicity β : ℤ) - (r.denom.rootMultiplicity β : ℤ) = _
  omega

private theorem ordAt_mul {L : Type*} [Field L] {r₁ r₂ : RatFunc L} (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0)
    (β : L) : ordAt (r₁ * r₂) β = ordAt r₁ β + ordAt r₂ β := by
  classical
  have hmul : r₁ * r₂ =
      algebraMap L[X] (RatFunc L) (r₁.num * r₂.num) /
        algebraMap L[X] (RatFunc L) (r₁.denom * r₂.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom r₁, ← RatFunc.num_div_denom r₂]
    rw [map_mul, map_mul, div_mul_div_comm]
  have hn := mul_ne_zero (RatFunc.num_ne_zero h₁) (RatFunc.num_ne_zero h₂)
  have hd := mul_ne_zero (RatFunc.denom_ne_zero r₁) (RatFunc.denom_ne_zero r₂)
  rw [hmul, ordAt_div hn hd β, Polynomial.rootMultiplicity_mul hn,
    Polynomial.rootMultiplicity_mul hd]
  dsimp only [ordAt]
  omega

private theorem ordAt_pow {L : Type*} [Field L] {r : RatFunc L} (hr : r ≠ 0) (n : ℕ) (β : L) :
    ordAt (r ^ n) β = (n : ℤ) * ordAt r β := by
  induction n with
  | zero => simp [ordAt]
  | succ n ih => rw [pow_succ, ordAt_mul (pow_ne_zero n hr) hr, ih]; push_cast; ring

private theorem rootMultiplicity_expand_of_pow_eq {L : Type*} [Field L] [CharZero L] (d : ℕ+)
    {p : L[X]} (hp : p ≠ 0) {β γ : L} (hγ0 : γ ≠ 0) (hγ : γ ^ (d : ℕ) = β) :
    (Polynomial.expand L (d : ℕ) p).rootMultiplicity γ = p.rootMultiplicity β := by
  classical
  obtain ⟨q, hp_eq, hq_ndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp β
  have hq_eval : q.eval β ≠ 0 := fun h0 ↦ hq_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  let F : L[X] := Polynomial.X ^ (d : ℕ) - Polynomial.C β
  have hexp : Polynomial.expand L (d : ℕ) p =
      F ^ p.rootMultiplicity β * Polynomial.expand L (d : ℕ) q := by
    conv_lhs => rw [hp_eq]
    rw [map_mul, map_pow, map_sub, Polynomial.expand_X, Polynomial.expand_C]
  have hF_ne : F ≠ 0 := Polynomial.X_pow_sub_C_ne_zero d.pos β
  have hF_deriv : F.derivative.eval γ ≠ 0 := by
    simp only [F, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr d.ne_zero) (pow_ne_zero _ hγ0)
  have hF_mult : F.rootMultiplicity γ = 1 := by
    have hle := Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity F γ
    rw [Polynomial.rootMultiplicity_eq_zero hF_deriv] at hle
    have hpos : 0 < F.rootMultiplicity γ :=
      (Polynomial.rootMultiplicity_pos hF_ne).mpr (by simp [F, hγ])
    omega
  have hpow_mult : ∀ k : ℕ, (F ^ k).rootMultiplicity γ = k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hF_ne) hF_ne),
        ih, hF_mult]
  have hq_exp_eval : (Polynomial.expand L (d : ℕ) q).eval γ ≠ 0 := by
    rw [Polynomial.expand_eval, hγ]; exact hq_eval
  have hexp_ne : Polynomial.expand L (d : ℕ) p ≠ 0 := (Polynomial.expand_ne_zero d.pos).mpr hp
  rw [hexp] at hexp_ne ⊢
  rw [Polynomial.rootMultiplicity_mul hexp_ne, Polynomial.rootMultiplicity_eq_zero hq_exp_eval,
    add_zero, hpow_mult]

private theorem ordAt_expand {L : Type*} [Field L] [CharZero L] (d : ℕ+) {r : RatFunc L}
    (hr : r ≠ 0) {β γ : L} (hγ0 : γ ≠ 0) (hγ : γ ^ (d : ℕ) = β) :
    ordAt (RatFunc.expand L d r) γ = ordAt r β := by
  have hnum_ne : r.num ≠ 0 := RatFunc.num_ne_zero hr
  have hden_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hexp_frac : RatFunc.expand L d r =
      algebraMap L[X] (RatFunc L) (Polynomial.expand L (d : ℕ) r.num) /
        algebraMap L[X] (RatFunc L) (Polynomial.expand L (d : ℕ) r.denom) := by
    rw [RatFunc.expand_def, Polynomial.expand_eq_comp_X_pow, Polynomial.expand_eq_comp_X_pow]
  rw [hexp_frac, ordAt_div ((Polynomial.expand_ne_zero d.pos).mpr hnum_ne)
    ((Polynomial.expand_ne_zero d.pos).mpr hden_ne) γ,
    rootMultiplicity_expand_of_pow_eq d hnum_ne hγ0 hγ,
    rootMultiplicity_expand_of_pow_eq d hden_ne hγ0 hγ]
  rfl

private theorem exists_unit_orderOf_eq_prime {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    (p : ℕ) (hp : p.Prime) : ∃ ζ : Lˣ, orderOf ζ = p := by
  classical
  let F : L[X] := Polynomial.X ^ p - Polynomial.C 1
  have hF_ne : F ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hp.pos 1
  have hF_card : F.roots.card = p := by
    rw [← (IsAlgClosed.splits F).natDegree_eq_card_roots]
    exact Polynomial.natDegree_X_pow_sub_C (1 : L)
  have hF_nodup : F.roots.Nodup :=
    Polynomial.nodup_roots
      (Polynomial.separable_X_pow_sub_C (1 : L) (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero)
  have h1_mem : (1 : L) ∈ F.roots := by
    rw [Polynomial.mem_roots hF_ne, Polynomial.IsRoot.def]; simp [F]
  have herase_ne : (F.roots.erase 1).card ≠ 0 := by
    rw [Multiset.card_erase_of_mem h1_mem, hF_card]
    exact Nat.sub_ne_zero_of_lt hp.one_lt
  obtain ⟨r, hr_mem⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero herase_ne)
  have hr_ne1 : r ≠ 1 := fun h1 ↦ (Multiset.Nodup.notMem_erase hF_nodup) (h1 ▸ hr_mem)
  have hr_pow : r ^ p = 1 := by
    simpa [F, sub_eq_zero] using Polynomial.isRoot_of_mem_roots (Multiset.mem_of_mem_erase hr_mem)
  have hr0 : r ≠ 0 := fun h0 ↦ by simp [h0, hp.ne_zero] at hr_pow
  let ζ : Lˣ := Units.mk0 r hr0
  have hζp : ζ ^ p = 1 := Units.ext (by simpa [ζ] using hr_pow)
  have hζ1 : ζ ≠ 1 := fun h1 ↦ hr_ne1 (congrArg Units.val h1)
  exact ⟨ζ, (hp.eq_one_or_self_of_dvd (orderOf ζ) (orderOf_dvd_of_pow_eq_one hζp)).resolve_left
    (fun h1 ↦ hζ1 (orderOf_eq_one_iff.mp h1))⟩

private theorem coeff_comp_C_mul_X {R : Type*} [CommRing R] (p : R[X]) (a : R) (j : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff j = p.coeff j * a ^ j := by
  classical
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.finsetSum_coeff, mul_pow, ← Polynomial.C_pow]
  simp_rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · rw [Finset.mem_range] at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_lt.mp hj), zero_mul]

private theorem all_dvd_ordAt_of_expand_eq {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    {d : ℕ+} (hd : 2 ≤ (d : ℕ)) {m : ℕ} {a d₀ : RatFunc L} (ha : a ≠ 0) (hd₀ : d₀ ≠ 0)
    (heq : RatFunc.expand L d d₀ = a ^ m * d₀) :
    ∀ β : Lˣ, (m : ℤ) ∣ ordAt d₀ β := by
  classical
  have hroot : ∀ u : Lˣ, ∃ γ : Lˣ, γ ^ (d : ℕ) = u := fun u ↦ by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (u : L) d.pos
    exact ⟨Units.mk0 x fun h0 ↦ u.ne_zero (by rw [← hx, h0, zero_pow d.ne_zero]),
      Units.ext (by simpa using hx)⟩
  have hstep : ∀ β γ : Lˣ, γ ^ (d : ℕ) = β →
      ((m : ℤ) ∣ ordAt d₀ β ↔ (m : ℤ) ∣ ordAt d₀ γ) := fun β γ hγ ↦ by
    have h1 : ordAt (RatFunc.expand L d d₀) (γ : L) = ordAt d₀ (β : L) :=
      ordAt_expand d hd₀ γ.ne_zero (congrArg Units.val hγ)
    have h2 : ordAt (a ^ m * d₀) (γ : L) = (m : ℤ) * ordAt a (γ : L) + ordAt d₀ (γ : L) := by
      rw [ordAt_mul (pow_ne_zero m ha) hd₀, ordAt_pow ha m]
    rw [heq] at h1
    rw [h1.symm.trans h2]
    exact dvd_add_right (dvd_mul_right _ _)
  let S : Set Lˣ := {β : Lˣ | ¬ (m : ℤ) ∣ ordAt d₀ β}
  have hS_fin : S.Finite := by
    let T : Finset L := d₀.num.roots.toFinset ∪ d₀.denom.roots.toFinset
    refine Set.Finite.subset (T.finite_toSet.preimage Units.val_injective.injOn) fun β hβ ↦ ?_
    have hnz : ordAt d₀ (β : L) ≠ 0 := fun h0 ↦ hβ (by simp [h0])
    have hmem : (β : L) ∈ d₀.num.roots ∨ (β : L) ∈ d₀.denom.roots := by
      by_contra hnone
      push Not at hnone
      have h1 : d₀.num.rootMultiplicity (β : L) = 0 := Polynomial.rootMultiplicity_eq_zero
        fun hr ↦ hnone.1 ((Polynomial.mem_roots (RatFunc.num_ne_zero hd₀)).mpr hr)
      have h2 : d₀.denom.rootMultiplicity (β : L) = 0 := Polynomial.rootMultiplicity_eq_zero
        fun hr ↦ hnone.2 ((Polynomial.mem_roots (RatFunc.denom_ne_zero d₀)).mpr hr)
      exact hnz (by simp [ordAt, h1, h2])
    simpa [T, Finset.mem_union, Multiset.mem_toFinset] using hmem
  by_contra hnot
  push Not at hnot
  have hS_ne : S.Nonempty := hnot
  have hS_tor : ∀ β ∈ S, 0 < orderOf β := by
    intro β hβ
    let step : Lˣ → Lˣ := fun u ↦ (hroot u).choose
    let seq : ℕ → Lˣ := fun n ↦ step^[n] β
    have hseq_pow (n : ℕ) : (seq (n + 1)) ^ (d : ℕ) = seq n := by
      dsimp only [seq]
      rw [Function.iterate_succ_apply']
      exact (hroot (step^[n] β)).choose_spec
    have hseq_mem : ∀ n : ℕ, ¬ (m : ℤ) ∣ ordAt d₀ (seq n) := by
      intro n
      induction n with
      | zero => exact hβ
      | succ n ih => rwa [← hstep (seq n) (seq (n + 1)) (hseq_pow n)]
    have hnotinj : ¬ Function.Injective seq := fun hinj ↦
      Set.infinite_range_of_injective hinj
        (hS_fin.subset (Set.range_subset_iff.mpr fun n ↦ hseq_mem n))
    obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hnotinj
    wlog hij : i < j generalizing i j
    · exact this j i hij_eq.symm hij_ne.symm (lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm)
    have hiter : ∀ k n : ℕ, (seq (n + k)) ^ ((d : ℕ) ^ k) = seq n := fun k ↦ by
      induction k with
      | zero => intro n; simp
      | succ k ih => intro n; rw [pow_succ', pow_mul, ← Nat.add_assoc, hseq_pow (n + k), ih n]
    have hpow_j : (seq j) ^ ((d : ℕ) ^ (j - i)) = seq j := by
      calc (seq j) ^ ((d : ℕ) ^ (j - i))
          = (seq (i + (j - i))) ^ ((d : ℕ) ^ (j - i)) := by rw [Nat.add_sub_of_le hij.le]
        _ = seq i := hiter (j - i) i
        _ = seq j := hij_eq
    have hexp_ge : 2 ≤ (d : ℕ) ^ (j - i) :=
      le_trans hd (by simpa using Nat.pow_le_pow_right d.pos (Nat.sub_pos_of_lt hij))
    have hord_pos_j : (seq j) ^ ((d : ℕ) ^ (j - i) - 1) = 1 :=
      mul_right_cancel (b := seq j) (by rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul,
        hpow_j])
    have hseq_j0 : (seq j) ^ ((d : ℕ) ^ j) = β := by
      simpa [seq] using hiter j 0
    have hord_pos_b : β ^ ((d : ℕ) ^ (j - i) - 1) = 1 := by
      rw [← hseq_j0, ← pow_mul, mul_comm ((d : ℕ) ^ j), pow_mul, hord_pos_j, one_pow]
    exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, by omega, hord_pos_b⟩)
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : (d : ℕ) ≠ 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  let Sfin := hS_fin.toFinset
  obtain ⟨β₁, hβ₁_mem, hβ₁_max⟩ := Finset.exists_max_image Sfin
    (fun β : Lˣ ↦ multiplicity p (orderOf β)) (by simpa [Sfin] using hS_ne)
  have hβ₁_S : β₁ ∈ S := (hS_fin.mem_toFinset).mp hβ₁_mem
  obtain ⟨γ₀, hγ₀⟩ := hroot β₁
  have hγ₀_S : γ₀ ∈ S := by change ¬ (m : ℤ) ∣ ordAt d₀ γ₀; rwa [← hstep β₁ γ₀ hγ₀]
  have hγ₀_pos : 0 < orderOf γ₀ := hS_tor γ₀ hγ₀_S
  have hβ₁_pos : 0 < orderOf β₁ := hS_tor β₁ hβ₁_S
  by_cases hpdvd : p ∣ orderOf γ₀
  · let g := Nat.gcd (orderOf γ₀) d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hγ₀_pos
    have hprod : orderOf γ₀ = g * orderOf β₁ := by
      rw [← hγ₀, orderOf_pow' γ₀ d.ne_zero, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have hmult : multiplicity p (orderOf γ₀) = multiplicity p g + multiplicity p (orderOf β₁) := by
      rw [hprod, Nat.multiplicity_mul hg_pos.ne' hβ₁_pos.ne']
    have hpg_pos : 1 ≤ multiplicity p g :=
      one_le_multiplicity_of_dvd hg_pos.ne' (Nat.dvd_gcd hpdvd hp_dvd)
    have hle := hβ₁_max γ₀ ((hS_fin.mem_toFinset).mpr hγ₀_S)
    omega
  · obtain ⟨ζ, hζ⟩ := exists_unit_orderOf_eq_prime (L := L) p hp_prime
    let γ₁ : Lˣ := ζ * γ₀
    have hγ₁_pow : γ₁ ^ (d : ℕ) = β₁ := by
      obtain ⟨k, hk⟩ := hp_dvd
      have hζd : ζ ^ (d : ℕ) = 1 := by
        rw [hk, pow_mul, ← hζ, pow_orderOf_eq_one, one_pow]
      rw [mul_pow, hζd, one_mul, hγ₀]
    have hγ₁_S : γ₁ ∈ S := by change ¬ (m : ℤ) ∣ ordAt d₀ γ₁; rwa [← hstep β₁ γ₁ hγ₁_pow]
    have hcop : Nat.Coprime (orderOf ζ) (orderOf γ₀) :=
      hζ ▸ hp_prime.coprime_iff_not_dvd.mpr hpdvd
    have hord_γ₁ : orderOf γ₁ = p * orderOf γ₀ := by
      rw [← hζ]; exact (Commute.all ζ γ₀).orderOf_mul_eq_mul_orderOf_of_coprime hcop
    have hβ₁_dvd : orderOf β₁ ∣ orderOf γ₀ := orderOf_dvd_of_pow_eq_one
      (by rw [← hγ₀, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])
    have hmult_β₁ : multiplicity p (orderOf β₁) = 0 :=
      multiplicity_eq_zero_of_not_dvd fun h ↦ hpdvd (h.trans hβ₁_dvd)
    have hmult_γ₁ : 1 ≤ multiplicity p (orderOf γ₁) :=
      one_le_multiplicity_of_dvd (hord_γ₁ ▸ (mul_pos hp_prime.pos hγ₀_pos).ne')
        (hord_γ₁ ▸ dvd_mul_right p _)
    have hle := hβ₁_max γ₁ ((hS_fin.mem_toFinset).mpr hγ₁_S)
    omega

private theorem exists_factor_pow_of_all_dvd_ordAt {L : Type*} [Field L] [IsAlgClosed L]
    {d₀ : RatFunc L} (hd₀ : d₀ ≠ 0) {m : ℕ}
    (hdvd : ∀ β : Lˣ, (m : ℤ) ∣ ordAt d₀ β) :
    ∃ (c : L) (k : ℤ) (s : RatFunc L), c ≠ 0 ∧ s ≠ 0 ∧
      d₀ = RatFunc.C c * RatFunc.X ^ k * s ^ m := by
  classical
  have factorPoly (p : L[X]) :
      p = Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.rootMultiplicity 0) *
        ∏ α ∈ p.roots.toFinset.erase 0,
          (Polynomial.X - Polynomial.C α) ^ (p.rootMultiplicity α) := by
    have hsplit : p = Polynomial.C p.leadingCoeff *
        (p.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod :=
      (IsAlgClosed.splits p).eq_prod_roots
    have hprod_split : (∏ α ∈ p.roots.toFinset,
        (Polynomial.X - Polynomial.C α) ^ p.roots.count α) =
        Polynomial.X ^ (p.rootMultiplicity 0) * ∏ α ∈ p.roots.toFinset.erase 0,
          (Polynomial.X - Polynomial.C α) ^ (p.rootMultiplicity α) := by
      by_cases h0 : (0 : L) ∈ p.roots.toFinset
      · rw [← Finset.mul_prod_erase p.roots.toFinset _ h0, Polynomial.count_roots, Polynomial.C_0,
          sub_zero]
        congr 1
        exact Finset.prod_congr rfl fun α _ ↦ by rw [Polynomial.count_roots]
      · have hm0 : p.rootMultiplicity 0 = 0 := by
          rw [← Polynomial.count_roots]; exact Multiset.count_eq_zero.mpr (by simpa using h0)
        rw [hm0, pow_zero, one_mul, Finset.erase_eq_of_notMem h0]
        exact Finset.prod_congr rfl fun α _ ↦ by rw [Polynomial.count_roots]
    nth_rw 1 [hsplit]
    rw [Finset.prod_multiset_map_count, hprod_split, mul_assoc]
  have hnum_ne : d₀.num ≠ 0 := RatFunc.num_ne_zero hd₀
  have hden_ne : d₀.denom ≠ 0 := RatFunc.denom_ne_zero d₀
  let T0 : Finset L := (d₀.num.roots.toFinset ∪ d₀.denom.roots.toFinset).erase 0
  let T : Finset Lˣ := T0.preimage Units.val Units.val_injective.injOn
  have hT_prod (p : L[X]) (hsub : p.roots.toFinset.erase 0 ⊆ T0) :
      (∏ α ∈ p.roots.toFinset.erase 0, (Polynomial.X - Polynomial.C α) ^ (p.rootMultiplicity α)) =
        ∏ β ∈ T, (Polynomial.X - Polynomial.C (β : L)) ^ (p.rootMultiplicity (β : L)) := by
    rw [Finset.prod_subset hsub]
    · symm
      refine Finset.prod_bij (fun β _ ↦ (β : L)) (fun _ hβ ↦ Finset.mem_preimage.mp hβ)
        (fun _ _ _ _ h ↦ Units.ext h) (fun α hα ↦ ?_) (fun _ _ ↦ rfl)
      exact ⟨Units.mk0 α (Finset.mem_erase.mp hα).1, Finset.mem_preimage.mpr hα, rfl⟩
    · intro α hαT hαP
      have hα_nmem : α ∉ p.roots := fun hmem ↦
        hαP (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hαT).1, Multiset.mem_toFinset.mpr hmem⟩)
      have hmult0 : p.rootMultiplicity α = 0 := by
        rw [← Polynomial.count_roots]; exact Multiset.count_eq_zero.mpr hα_nmem
      simp [hmult0]
  have hnum_fac := factorPoly d₀.num
  have hden_fac := factorPoly d₀.denom
  rw [hT_prod d₀.num fun α hα ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hα).1,
    Finset.mem_union_left _ (Finset.mem_erase.mp hα).2⟩] at hnum_fac
  rw [hT_prod d₀.denom fun α hα ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hα).1,
    Finset.mem_union_right _ (Finset.mem_erase.mp hα).2⟩] at hden_fac
  let c : L := d₀.num.leadingCoeff / d₀.denom.leadingCoeff
  have hc : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hnum_ne)
    (Polynomial.leadingCoeff_ne_zero.mpr hden_ne)
  let k : ℤ := (d₀.num.rootMultiplicity 0 : ℤ) - (d₀.denom.rootMultiplicity 0 : ℤ)
  let s : RatFunc L := ∏ β ∈ T, (RatFunc.X - RatFunc.C (β : L)) ^ (ordAt d₀ (β : L) / (m : ℤ))
  have hXsub_ne (β : L) : (RatFunc.X - RatFunc.C β : RatFunc L) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
  have hs_ne : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun β _ ↦ zpow_ne_zero _ (hXsub_ne β)
  refine ⟨c, k, s, hc, hs_ne, ?_⟩
  have hmap_fac (p : L[X]) (hfac : p = Polynomial.C p.leadingCoeff *
      Polynomial.X ^ p.rootMultiplicity 0 *
      ∏ β ∈ T, (Polynomial.X - Polynomial.C (β : L)) ^ p.rootMultiplicity (β : L)) :
      algebraMap L[X] (RatFunc L) p = RatFunc.C p.leadingCoeff *
        RatFunc.X ^ (p.rootMultiplicity 0 : ℤ) *
        ∏ β ∈ T, (RatFunc.X - RatFunc.C (β : L)) ^ (p.rootMultiplicity (β : L) : ℤ) := by
    conv_lhs => rw [hfac]
    simp only [map_mul, map_pow, map_prod, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      zpow_natCast]
  have hs_pow : s ^ m = ∏ β ∈ T, (RatFunc.X - RatFunc.C (β : L)) ^ ordAt d₀ (β : L) := by
    dsimp only [s]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun β _ ↦ ?_
    rw [← zpow_natCast, ← zpow_mul, Int.ediv_mul_cancel (hdvd β)]
  rw [← RatFunc.num_div_denom d₀, hmap_fac d₀.num hnum_fac, hmap_fac d₀.denom hden_fac, hs_pow,
    show RatFunc.C c = RatFunc.C d₀.num.leadingCoeff / RatFunc.C d₀.denom.leadingCoeff by
      simp [c, map_div₀],
    show (RatFunc.X : RatFunc L) ^ k = RatFunc.X ^ (d₀.num.rootMultiplicity 0 : ℤ) /
      RatFunc.X ^ (d₀.denom.rootMultiplicity 0 : ℤ) by rw [zpow_sub₀ RatFunc.X_ne_zero],
    show (∏ β ∈ T, (RatFunc.X - RatFunc.C (β : L)) ^ ordAt d₀ (β : L)) =
      (∏ β ∈ T, (RatFunc.X - RatFunc.C (β : L)) ^ (d₀.num.rootMultiplicity (β : L) : ℤ)) /
        (∏ β ∈ T, (RatFunc.X - RatFunc.C (β : L)) ^ (d₀.denom.rootMultiplicity (β : L) : ℤ)) by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun β _ ↦ zpow_sub₀ (hXsub_ne β) _ _]
  ring

private theorem mul_order_eq_order_of_monic_rel {L : Type*} [Field L] {m : ℕ} (hm : 1 ≤ m)
    {g : L⸨X⸩} (hg : g ≠ 0) {Q : (RatFunc L)[X]} (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = m)
    (hQ_eval : Polynomial.aeval g Q = 0) {d₀ : RatFunc L} (hd₀_eq : Q.coeff 0 = d₀)
    (hd₀ : d₀ ≠ 0)
    (hconst : ∀ j ≤ m, ∃ h : L, Q.coeff j ^ m / d₀ ^ (m - j) = RatFunc.C h) :
    (m : ℤ) * g.order = (algebraMap (RatFunc L) L⸨X⸩ d₀).order := by
  let u : ℤᵐ⁰ := Valued.v g
  let w : ℤᵐ⁰ := Valued.v (algebraMap (RatFunc L) L⸨X⸩ d₀)
  have hu_pos : 0 < u := Valued.v.pos_iff.mpr hg
  have hd₀_L : algebraMap (RatFunc L) L⸨X⸩ d₀ ≠ 0 :=
    (map_ne_zero_iff (algebraMap (RatFunc L) L⸨X⸩) (RingHom.injective _)).mpr hd₀
  have hw_pos : 0 < w := Valued.v.pos_iff.mpr hd₀_L
  have hval_le : ∀ j ≤ m, (Valued.v (algebraMap (RatFunc L) L⸨X⸩ (Q.coeff j))) ^ m ≤
      w ^ (m - j) := fun j hj ↦ by
    obtain ⟨h, hh⟩ := hconst j hj
    have hmap := congrArg (algebraMap (RatFunc L) L⸨X⸩)
      ((div_eq_iff (pow_ne_zero _ hd₀)).mp hh)
    rw [map_pow, map_mul, map_pow] at hmap
    have hvC : Valued.v (algebraMap (RatFunc L) L⸨X⸩ (RatFunc.C h)) ≤ 1 := by
      rw [algebraMap_ratFunc_C]
      exact (val_le_one_iff_eq_coe L _).mpr ⟨PowerSeries.C h, rfl⟩
    calc (Valued.v (algebraMap (RatFunc L) L⸨X⸩ (Q.coeff j))) ^ m
        = Valued.v ((algebraMap (RatFunc L) L⸨X⸩ (Q.coeff j)) ^ m) := (map_pow _ _ _).symm
      _ = Valued.v (algebraMap (RatFunc L) L⸨X⸩ (RatFunc.C h)) * w ^ (m - j) := by
          rw [hmap, map_mul, map_pow]
      _ ≤ 1 * w ^ (m - j) := mul_le_mul_of_nonneg_right hvC zero_le
      _ = w ^ (m - j) := one_mul _
  have hnot_lt1 : ¬ w < u ^ m := fun hlt ↦ by
    have hsum : g ^ m =
        - ∑ j ∈ Finset.range m, algebraMap (RatFunc L) L⸨X⸩ (Q.coeff j) * g ^ j := by
      have hev := hQ_eval
      rw [Polynomial.aeval_eq_sum_range, hQ_deg, Finset.sum_range_succ, Algebra.smul_def,
        show Q.coeff m = 1 by rw [← hQ_deg]; exact hQ_mon.leadingCoeff, map_one, one_mul] at hev
      simp_rw [Algebra.smul_def] at hev
      exact eq_neg_of_add_eq_zero_right hev
    have hv_rhs : Valued.v (- ∑ j ∈ Finset.range m,
        algebraMap (RatFunc L) L⸨X⸩ (Q.coeff j) * g ^ j) < u ^ m := by
      rw [Valuation.map_neg]
      refine Valuation.map_sum_lt' Valued.v (pow_pos hu_pos m) fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hpow_lt : (Valued.v (algebraMap (RatFunc L) L⸨X⸩ (Q.coeff j))) ^ m <
          (u ^ (m - j)) ^ m :=
        (hval_le j hjm.le).trans_lt (by
          calc w ^ (m - j) < (u ^ m) ^ (m - j) := pow_lt_pow_left₀ hlt zero_le (by omega)
            _ = (u ^ (m - j)) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm])
      have hj_lt : Valued.v (algebraMap (RatFunc L) L⸨X⸩ (Q.coeff j)) < u ^ (m - j) :=
        by_contra fun hge ↦ hpow_lt.not_ge (pow_le_pow_left₀ zero_le (not_lt.mp hge) m)
      rw [map_mul, map_pow]
      calc Valued.v (algebraMap (RatFunc L) L⸨X⸩ (Q.coeff j)) * u ^ j
          < u ^ (m - j) * u ^ j := mul_lt_mul_of_pos_right hj_lt (pow_pos hu_pos j)
        _ = u ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm.le]
    exact hv_rhs.ne (by rw [← map_pow _ g m, ← hsum])
  have hnot_lt2 : ¬ u ^ m < w := fun hlt ↦ by
    have hsum : - algebraMap (RatFunc L) L⸨X⸩ d₀ =
        g ^ m + ∑ k ∈ Finset.range (m - 1),
          algebraMap (RatFunc L) L⸨X⸩ (Q.coeff (k + 1)) * g ^ (k + 1) := by
      have hev := hQ_eval
      rw [Polynomial.aeval_eq_sum_range, hQ_deg, Finset.sum_range_succ,
        show m = (m - 1) + 1 by omega, Finset.sum_range_succ', hd₀_eq, Algebra.smul_def, pow_zero,
        mul_one, Algebra.smul_def, show Q.coeff ((m - 1) + 1) = 1 by
          rw [show (m - 1) + 1 = m by omega, ← hQ_deg]; exact hQ_mon.leadingCoeff,
        map_one, one_mul] at hev
      simp_rw [Algebra.smul_def] at hev
      rw [show (m - 1) + 1 = m by omega] at hev
      exact (eq_neg_iff_add_eq_zero.mpr (by linear_combination hev)).symm
    have hv_sum : Valued.v (∑ k ∈ Finset.range (m - 1),
        algebraMap (RatFunc L) L⸨X⸩ (Q.coeff (k + 1)) * g ^ (k + 1)) < w := by
      refine Valuation.map_sum_lt' Valued.v hw_pos fun k hk ↦ ?_
      have hkm : k + 1 < m := by
        have := Finset.mem_range.mp hk
        omega
      let j := k + 1
      have hpow_lt : (Valued.v (algebraMap (RatFunc L) L⸨X⸩ (Q.coeff j) * g ^ j)) ^ m < w ^ m := by
        rw [map_mul, map_pow, mul_pow, ← pow_mul, mul_comm j m, pow_mul]
        calc (Valued.v (algebraMap (RatFunc L) L⸨X⸩ (Q.coeff j))) ^ m * (u ^ m) ^ j
            ≤ w ^ (m - j) * (u ^ m) ^ j := mul_le_mul_of_nonneg_right (hval_le j hkm.le)
              zero_le
          _ < w ^ (m - j) * w ^ j := mul_lt_mul_of_pos_left
              (pow_lt_pow_left₀ hlt zero_le (by omega)) (pow_pos hw_pos _)
          _ = w ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm.le]
      exact by_contra fun hge ↦ hpow_lt.not_ge (pow_le_pow_left₀ zero_le (not_lt.mp hge) m)
    have hv_rhs : Valued.v (- algebraMap (RatFunc L) L⸨X⸩ d₀) < w := by
      rw [hsum]
      exact (Valuation.map_add_le_max' Valued.v _ _).trans_lt
        (max_lt (by simpa [map_pow, u] using hlt) hv_sum)
    rw [Valuation.map_neg] at hv_rhs
    exact hv_rhs.ne rfl
  have hvw : u ^ m = w := le_antisymm (not_lt.mp hnot_lt1) (not_lt.mp hnot_lt2)
  rw [show u = WithZero.exp (-g.order) from TauCeti.LaurentSeries.valuation_eq_exp_neg_order hg,
    show w = WithZero.exp (-(algebraMap (RatFunc L) L⸨X⸩ d₀).order) from
      TauCeti.LaurentSeries.valuation_eq_exp_neg_order hd₀_L,
    ← WithZero.exp_nsmul, smul_neg, WithZero.exp_inj, nsmul_eq_mul] at hvw
  omega

private theorem coeff_sum_C_mul_X_add_C_pred {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m)
    (c : ℕ → F) {a : F} (ha : a ≠ 0) (b : F) :
    (∑ j ∈ Finset.range (m + 1),
        Polynomial.C (c j) * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ j).coeff
        (m - 1) =
      c (m - 1) * a ^ (m - 1) + c m * ((m : F) * a ^ (m - 1) * b) := by
  have hlin : Polynomial.C a * Polynomial.X + Polynomial.C b =
      Polynomial.C a * (Polynomial.X + Polynomial.C (b / a)) := by
    rw [mul_add, ← Polynomial.C_mul, mul_div_cancel₀ _ ha]
  have hterm (j : ℕ) :
      (Polynomial.C (c j) * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ j).coeff (m - 1) =
        c j * a ^ j * ((b / a) ^ (j - (m - 1)) * (j.choose (m - 1) : F)) := by
    rw [hlin, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [hterm]
  rw [show m + 1 = (m - 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    show (m - 1) + 1 = m by omega]
  have hlow : ∑ j ∈ Finset.range (m - 1),
      c j * a ^ j * ((b / a) ^ (j - (m - 1)) * (j.choose (m - 1) : F)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero, mul_zero, mul_zero]
  have hmid : c (m - 1) * a ^ (m - 1) *
      ((b / a) ^ (m - 1 - (m - 1)) * ((m - 1).choose (m - 1) : F)) =
      c (m - 1) * a ^ (m - 1) := by
    simp
  have htop : c m * a ^ m * ((b / a) ^ (m - (m - 1)) * (m.choose (m - 1) : F)) =
      c m * ((m : F) * a ^ (m - 1) * b) := by
    rw [show m - (m - 1) = 1 by omega, pow_one, Nat.choose_symm hm, Nat.choose_one_right,
      show m = (m - 1) + 1 by omega, pow_succ, show m - 1 + 1 = m by omega]
    have hdiv : a ^ (m - 1) * a * (b / a) = a ^ (m - 1) * b := by
      rw [mul_assoc, mul_div_cancel₀ _ ha]
    linear_combination c m * (m : F) * hdiv
  rw [hlow, hmid, htop, zero_add]

private theorem monic_comp_X_sub_C_minpoly {L : Type*} [Field L] [CharZero L] {f : L⸨X⸩}
    (hP_int : IsIntegral (RatFunc L) f) {P : (RatFunc L)[X]} (hP_def : P = minpoly (RatFunc L) f)
    {m : ℕ} (hm_eq : P.natDegree = m) (hm2 : 1 < m)
    {c_shift : RatFunc L} (hc_shift : c_shift = P.coeff (m - 1) / (m : RatFunc L))
    {g : L⸨X⸩} (hg_def : g = f + algebraMap (RatFunc L) L⸨X⸩ c_shift)
    {Q : (RatFunc L)[X]} (hQ_def : Q = P.comp (Polynomial.X - Polynomial.C c_shift)) :
    Q.Monic ∧ Q.natDegree = m ∧ Polynomial.aeval g Q = 0 ∧
      Q = minpoly (RatFunc L) g ∧ Irreducible Q ∧ Q.coeff (m - 1) = 0 := by
  classical
  have hP_mon : P.Monic := hP_def ▸ minpoly.monic hP_int
  have hP_eval : Polynomial.aeval f P = 0 := hP_def ▸ minpoly.aeval (RatFunc L) f
  have hlin_mon : (Polynomial.X - Polynomial.C c_shift).Monic := Polynomial.monic_X_sub_C c_shift
  have hlin_deg : (Polynomial.X - Polynomial.C c_shift).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C c_shift
  have hQ_mon : Q.Monic := hQ_def ▸ hP_mon.comp hlin_mon (by omega)
  have hQ_deg : Q.natDegree = m := by
    rw [hQ_def, Polynomial.natDegree_comp, hlin_deg, mul_one, hm_eq]
  have hQ_eval : Polynomial.aeval g Q = 0 := by
    rw [hQ_def, Polynomial.aeval_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    simp [hg_def, hP_eval]
  have hQ_min : Q = minpoly (RatFunc L) g := by
    have hg_int : IsIntegral (RatFunc L) g := ⟨Q, hQ_mon, hQ_eval⟩
    have hdvd1 : minpoly (RatFunc L) g ∣ Q := minpoly.dvd _ _ hQ_eval
    have hdvd2 : P ∣ (minpoly (RatFunc L) g).comp (Polynomial.X + Polynomial.C c_shift) := by
      rw [hP_def]
      refine minpoly.dvd _ _ ?_
      rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C, ← hg_def]
      exact minpoly.aeval (RatFunc L) g
    have hcomp_ne : (minpoly (RatFunc L) g).comp (Polynomial.X + Polynomial.C c_shift) ≠ 0 :=
      ((minpoly.monic hg_int).comp (Polynomial.monic_X_add_C c_shift) (by simp)).ne_zero
    have hdeg_le : m ≤ (minpoly (RatFunc L) g).natDegree := by
      have h1 := Polynomial.natDegree_le_of_dvd hdvd2 hcomp_ne
      rwa [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hm_eq] at h1
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hg_int) hQ_mon
      hdvd1 (by omega)
  have hQ_irr : Irreducible Q := hQ_min ▸ minpoly.irreducible ⟨Q, hQ_mon, hQ_eval⟩
  have hQ_pred : Q.coeff (m - 1) = 0 := by
    have hQ_sum : Q = ∑ j ∈ Finset.range (m + 1), Polynomial.C (P.coeff j) *
        (Polynomial.C 1 * Polynomial.X + Polynomial.C (-c_shift)) ^ j := by
      rw [hQ_def]
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P, hm_eq]
      simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.C_1, one_mul, sub_eq_add_neg, Polynomial.C_neg]
    have hm_ne : (m : RatFunc L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hQ_sum, coeff_sum_C_mul_X_add_C_pred (by omega) P.coeff one_ne_zero (-c_shift),
      show P.coeff m = 1 from hm_eq ▸ hP_mon.leadingCoeff, one_pow, mul_one, mul_one, one_mul,
      mul_neg, hc_shift, mul_div_cancel₀ _ hm_ne, add_neg_cancel]
  exact ⟨hQ_mon, hQ_deg, hQ_eval, hQ_min, hQ_irr, hQ_pred⟩

private theorem mahler_minpoly_coeff_expand_eq {L : Type*} [Field L] [CharZero L] {d : ℕ+}
    {a b' : RatFunc L} (ha : a ≠ 0) {g : L⸨X⸩} {Q : (RatFunc L)[X]} {m : ℕ} (hm2 : 1 < m)
    (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = m) (hQ_eval : Polynomial.aeval g Q = 0)
    (hQ_min : Q = minpoly (RatFunc L) g) (hQ_pred : Q.coeff (m - 1) = 0)
    (hg_eq : LaurentSeries.expand L d g =
      algebraMap (RatFunc L) L⸨X⸩ a * g + algebraMap (RatFunc L) L⸨X⸩ b') :
    b' = 0 ∧ ∀ j ≤ m, RatFunc.expand L d (Q.coeff j) = a ^ (m - j) * Q.coeff j := by
  classical
  let σ : RatFunc L →+* RatFunc L := (RatFunc.expand L d).toRingHom
  let R₀ : (RatFunc L)[X] := (Q.map σ).comp (Polynomial.C a * Polynomial.X + Polynomial.C b')
  let R : (RatFunc L)[X] := Polynomial.C (a ^ m)⁻¹ * R₀
  have hQmap_deg : (Q.map σ).natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective (RatFunc.expand_injective d), hQ_deg]
  have hR₀_eval : Polynomial.aeval g R₀ = 0 := by
    dsimp only [R₀]
    simp only [Polynomial.aeval_comp, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [← hg_eq, Polynomial.aeval_eq_sum_range, hQmap_deg]
    have hsum_exp : ∑ j ∈ Finset.range (m + 1),
        (Q.map σ).coeff j • LaurentSeries.expand L d g ^ j =
        LaurentSeries.expand L d (Polynomial.aeval g Q) := by
      rw [Polynomial.aeval_eq_sum_range, hQ_deg, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, Polynomial.coeff_map,
        TauCeti.LaurentSeries.expand_algebraMap_ratFunc]
      rfl
    rw [hsum_exp, hQ_eval, map_zero]
  have hlin_a_deg : (Polynomial.C a * Polynomial.X + Polynomial.C b').natDegree = 1 := by
    have hCX : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by simp)
    exact le_antisymm ((Polynomial.natDegree_add_le _ _).trans (max_le hCX (by simp)))
      (Polynomial.le_natDegree_of_ne_zero (by simpa using ha))
  have hlin_a_lead : (Polynomial.C a * Polynomial.X + Polynomial.C b').leadingCoeff = a := by
    rw [Polynomial.leadingCoeff, hlin_a_deg]; simp
  have ham_ne : a ^ m ≠ 0 := pow_ne_zero m ha
  have hR_mon : R.Monic := by
    dsimp only [R, R₀, Polynomial.Monic]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp (by omega), (hQ_mon.map σ).leadingCoeff, one_mul,
      hlin_a_lead, hQmap_deg, inv_mul_cancel₀ ham_ne]
  have hR_deg : R.natDegree = m := by
    dsimp only [R, R₀]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero ham_ne), Polynomial.natDegree_comp, hQmap_deg,
      hlin_a_deg, mul_one]
  have hR_eval : Polynomial.aeval g R = 0 := by
    dsimp only [R]; rw [map_mul, hR₀_eval, mul_zero]
  have hR_eq_Q : R = Q := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hQ_mon hR_mon
    (hQ_min ▸ minpoly.dvd _ _ hR_eval) (by omega)
  have hb' : b' = 0 := by
    have hR_sum : R₀ = ∑ j ∈ Finset.range (m + 1),
        Polynomial.C (σ (Q.coeff j)) * (Polynomial.C a * Polynomial.X + Polynomial.C b') ^ j := by
      dsimp only [R₀]
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (Q.map σ), hQmap_deg]
      simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.coeff_map]
    have hcoeff_m1 : R.coeff (m - 1) = (a ^ m)⁻¹ * ((m : RatFunc L) * a ^ (m - 1) * b') := by
      dsimp only [R]
      rw [Polynomial.coeff_C_mul, hR_sum,
        coeff_sum_C_mul_X_add_C_pred (by omega) (fun j ↦ σ (Q.coeff j)) ha b',
        hQ_pred, map_zero, zero_mul, zero_add,
        show Q.coeff m = 1 from hQ_deg ▸ hQ_mon.leadingCoeff, map_one, one_mul]
    rw [hR_eq_Q, hQ_pred] at hcoeff_m1
    have hmul0 : (m : RatFunc L) * a ^ (m - 1) * b' = 0 :=
      (mul_eq_zero.mp hcoeff_m1.symm).resolve_left (inv_ne_zero ham_ne)
    exact (mul_eq_zero.mp hmul0).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ ha))
  refine ⟨hb', fun j hj ↦ ?_⟩
  have hQj := congrArg (fun p : (RatFunc L)[X] ↦ p.coeff j) hR_eq_Q.symm
  have hR_simp :
      R = Polynomial.C (a ^ m)⁻¹ * ((Q.map σ).comp (Polynomial.C a * Polynomial.X)) := by
    simp only [R, R₀, hb', Polynomial.C_0, add_zero]
  rw [hR_simp, Polynomial.coeff_C_mul, coeff_comp_C_mul_X, Polynomial.coeff_map] at hQj
  have hmul_j : Q.coeff j * a ^ m = σ (Q.coeff j) * a ^ j := by
    calc Q.coeff j * a ^ m = ((a ^ m)⁻¹ * (σ (Q.coeff j) * a ^ j)) * a ^ m := by rw [← hQj]
      _ = σ (Q.coeff j) * a ^ j := by
          rw [mul_comm (a ^ m)⁻¹, mul_assoc, inv_mul_cancel₀ ham_ne, mul_one]
  rw [show a ^ m = a ^ (m - j) * a ^ j from by rw [← pow_add, Nat.sub_add_cancel hj]] at hmul_j
  exact (mul_right_cancel₀ (pow_ne_zero j ha) (by linear_combination hmul_j)).symm

private theorem mem_range_ratFunc_of_isAlgebraic_expand_eq_of_isAlgClosed {L : Type*} [Field L]
    [IsAlgClosed L] [CharZero L] {d : ℕ+} (hd : 2 ≤ (d : ℕ)) {a b : RatFunc L} (ha : a ≠ 0)
    {f : L⸨X⸩} (heq : LaurentSeries.expand L d f =
      algebraMap (RatFunc L) L⸨X⸩ a * f + algebraMap (RatFunc L) L⸨X⸩ b)
    (halg : IsAlgebraic (RatFunc L) f) :
    f ∈ Set.range (algebraMap (RatFunc L) L⸨X⸩) := by
  classical
  -- Step 1: Consider the minimal polynomial `P` of `f`; degree `1` gives `f ∈ RatFunc L`.
  let P : (RatFunc L)[X] := minpoly (RatFunc L) f
  have hP_int : IsIntegral (RatFunc L) f := isAlgebraic_iff_isIntegral.mp halg
  have hP_mon : P.Monic := minpoly.monic hP_int
  have hP_eval : Polynomial.aeval f P = 0 := minpoly.aeval (RatFunc L) f
  let m : ℕ := P.natDegree
  have hm_pos : 1 ≤ m := Polynomial.natDegree_pos_iff_degree_pos.mpr (minpoly.degree_pos hP_int)
  rcases eq_or_lt_of_le hm_pos with hm1 | hm2
  · have hdeg1 : P.degree = 1 := by
      rw [Polynomial.degree_eq_natDegree hP_mon.ne_zero, show P.natDegree = 1 from hm1.symm]; rfl
    have hP_lin : P = Polynomial.X + Polynomial.C (P.coeff 0) := by
      simpa [hP_mon.leadingCoeff] using Polynomial.eq_X_add_C_of_degree_eq_one hdeg1
    rw [hP_lin, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hP_eval
    exact ⟨-P.coeff 0, by rw [map_neg, hP_eval]⟩
  · -- Step 2: Depress the `Y ^ (m - 1)` term of `P` via `g = f + c_shift` to kill `b'`.
    exfalso
    let c_shift : RatFunc L := P.coeff (m - 1) / (m : RatFunc L)
    let g : L⸨X⸩ := f + algebraMap (RatFunc L) L⸨X⸩ c_shift
    let Q : (RatFunc L)[X] := P.comp (Polynomial.X - Polynomial.C c_shift)
    obtain ⟨hQ_mon, hQ_deg, hQ_eval, hQ_min, hQ_irr, hQ_pred⟩ :=
      monic_comp_X_sub_C_minpoly hP_int (rfl : P = _) (rfl : P.natDegree = m) hm2
        (rfl : c_shift = _) (rfl : g = _) (rfl : Q = _)
    let b' : RatFunc L := b - a * c_shift + RatFunc.expand L d c_shift
    have hg_eq : LaurentSeries.expand L d g =
        algebraMap (RatFunc L) L⸨X⸩ a * g + algebraMap (RatFunc L) L⸨X⸩ b' := by
      dsimp only [g, b']
      rw [map_add, heq, TauCeti.LaurentSeries.expand_algebraMap_ratFunc]
      simp only [map_add, map_sub, map_mul]
      ring
    obtain ⟨_, hσ_coeff⟩ := mahler_minpoly_coeff_expand_eq ha hm2 hQ_mon hQ_deg hQ_eval hQ_min
      hQ_pred hg_eq
    -- Step 3: Extract `d₀ = Q.coeff 0 ≠ 0`, `Q_j ^ m / d₀ ^ (m - j) ∈ L`, and `v ^ m = d₀`.
    let d₀ : RatFunc L := Q.coeff 0
    have hd₀ : d₀ ≠ 0 := fun hd0 ↦ by
      obtain ⟨T, hQT⟩ := Polynomial.X_dvd_iff.mpr hd0
      have hT_unit : IsUnit T :=
        (hQ_irr.isUnit_or_isUnit hQT).resolve_left Polynomial.not_isUnit_X
      have hT_deg : T.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hT_unit
      have hQ1 : Q.natDegree = 1 := by
        rw [hQT, Polynomial.natDegree_mul Polynomial.X_ne_zero hT_unit.ne_zero,
          Polynomial.natDegree_X, hT_deg, add_zero]
      omega
    have hg_ne : g ≠ 0 := fun hg0 ↦ hd₀ <| by
      have h0 := hQ_eval
      rw [hg0, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at h0
      exact (RingHom.injective (algebraMap (RatFunc L) L⸨X⸩)) (h0.trans (map_zero _).symm)
    have hconst : ∀ j ≤ m, ∃ h : L, Q.coeff j ^ m / d₀ ^ (m - j) = RatFunc.C h := fun j hj ↦ by
      refine RatFunc.exists_eq_C_of_expand_eq hd ?_
      rw [map_div₀, map_pow, map_pow, hσ_coeff j hj,
        show RatFunc.expand L d d₀ = a ^ m * d₀ from by simpa using hσ_coeff 0 (Nat.zero_le m),
        mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (m - j) m]
      have had : a ^ (m * (m - j)) ≠ 0 := pow_ne_zero _ ha
      have hd_pow : d₀ ^ (m - j) ≠ 0 := pow_ne_zero _ hd₀
      field_simp
    have hdvd := all_dvd_ordAt_of_expand_eq hd ha hd₀ (by simpa using hσ_coeff 0 (Nat.zero_le m))
    obtain ⟨c, k, s, hc, hs, hd₀_fac⟩ := exists_factor_pow_of_all_dvd_ordAt hd₀ hdvd
    have hord_eq := mul_order_eq_order_of_monic_rel (by omega : 1 ≤ m) hg_ne hQ_mon hQ_deg
      hQ_eval rfl hd₀ hconst
    have hm_dvd_k : (m : ℤ) ∣ k := by
      have hval_C : Valued.v (algebraMap (RatFunc L) L⸨X⸩ (RatFunc.C c)) = 1 := by
        rw [algebraMap_ratFunc_C]
        exact TauCeti.LaurentSeries.valuation_coe_of_isUnit
          (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hc]))
      have hval_X : Valued.v (algebraMap (RatFunc L) L⸨X⸩ (RatFunc.X : RatFunc L)) =
          WithZero.exp (-1) := by
        rw [RatFunc.coe_X,
          TauCeti.LaurentSeries.valuation_eq_exp_neg_order (HahnSeries.single_ne_zero one_ne_zero),
          HahnSeries.order_single one_ne_zero]
      have hs_L : algebraMap (RatFunc L) L⸨X⸩ s ≠ 0 :=
        (map_ne_zero_iff (algebraMap (RatFunc L) L⸨X⸩) (RingHom.injective _)).mpr hs
      have hd₀_L : algebraMap (RatFunc L) L⸨X⸩ d₀ ≠ 0 :=
        (map_ne_zero_iff (algebraMap (RatFunc L) L⸨X⸩) (RingHom.injective _)).mpr hd₀
      have hval_eq : WithZero.exp (-(algebraMap (RatFunc L) L⸨X⸩ d₀).order) =
          WithZero.exp (-k + -((m : ℤ) * (algebraMap (RatFunc L) L⸨X⸩ s).order)) := by
        calc WithZero.exp (-(algebraMap (RatFunc L) L⸨X⸩ d₀).order)
            = Valued.v (algebraMap (RatFunc L) L⸨X⸩ d₀) :=
                (TauCeti.LaurentSeries.valuation_eq_exp_neg_order hd₀_L).symm
          _ = Valued.v (algebraMap (RatFunc L) L⸨X⸩ (RatFunc.C c)) *
                Valued.v (algebraMap (RatFunc L) L⸨X⸩ (RatFunc.X : RatFunc L)) ^ k *
                Valued.v (algebraMap (RatFunc L) L⸨X⸩ s) ^ m := by
                conv_lhs => rw [hd₀_fac]
                simp only [map_mul, map_zpow₀, map_pow]
          _ = 1 * (WithZero.exp (-1)) ^ k *
                (WithZero.exp (-(algebraMap (RatFunc L) L⸨X⸩ s).order)) ^ m := by
                rw [hval_C, hval_X, TauCeti.LaurentSeries.valuation_eq_exp_neg_order hs_L]
          _ = WithZero.exp (-k + -((m : ℤ) * (algebraMap (RatFunc L) L⸨X⸩ s).order)) := by
                rw [one_mul, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add]
                simp
      rw [WithZero.exp_inj] at hval_eq
      exact ⟨g.order - (algebraMap (RatFunc L) L⸨X⸩ s).order, by linarith⟩
    obtain ⟨k₀, hk₀⟩ := hm_dvd_k
    obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < m)
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hc (by rw [← hc₀, h0, zero_pow (by omega)])
    let v : RatFunc L := RatFunc.C c₀ * RatFunc.X ^ k₀ * s
    have hv_ne : v ≠ 0 := mul_ne_zero
      (mul_ne_zero ((map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr hc₀_ne)
        (zpow_ne_zero _ RatFunc.X_ne_zero)) hs
    have hv_pow : v ^ m = d₀ := by
      dsimp only [v]
      rw [mul_pow, mul_pow, ← map_pow, hc₀, ← zpow_natCast, ← zpow_mul, mul_comm k₀, ← hk₀,
        ← hd₀_fac]
    have hcoeff_C : ∀ j ≤ m, ∃ c_j : L, Q.coeff j / v ^ (m - j) = RatFunc.C c_j := fun j hj ↦ by
      obtain ⟨h_j, hh_j⟩ := hconst j hj
      let r : RatFunc L := Q.coeff j / v ^ (m - j)
      have hr_pow : r ^ m = RatFunc.C h_j := by
        dsimp only [r]
        rw [div_pow, ← pow_mul, mul_comm (m - j) m, pow_mul, hv_pow, hh_j]
      let Fm : L[X] := Polynomial.X ^ m - Polynomial.C h_j
      have hFm_eq : Fm = (Fm.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod :=
        (IsAlgClosed.splits Fm).eq_prod_roots_of_monic (Polynomial.monic_X_pow_sub_C _ (by omega))
      have hFm_map : (Fm.map (RatFunc.C : L →+* RatFunc L)).eval r = 0 := by
        simp [Fm, hr_pow]
      rw [hFm_eq, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod] at hFm_map
      simp only [Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hFm_map
      obtain ⟨α, _, hα_eq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hFm_map)
      exact ⟨α, sub_eq_zero.mp hα_eq⟩
    have hcoeff_C' : ∀ j : ℕ, ∃ c_j : L, j ≤ m → Q.coeff j / v ^ (m - j) = RatFunc.C c_j :=
      fun j ↦ if hj : j ≤ m then let ⟨c, hc⟩ := hcoeff_C j hj; ⟨c, fun _ ↦ hc⟩
        else ⟨0, fun h ↦ absurd h hj⟩
    choose c_seq hc_seq using hcoeff_C'
    -- Step 4: Show `w = g / v` is algebraic over `L`, hence `w ∈ L` and `g ∈ RatFunc L`, absurd.
    let V : L⸨X⸩ := algebraMap (RatFunc L) L⸨X⸩ v
    have hV_ne : V ≠ 0 :=
      (map_ne_zero_iff (algebraMap (RatFunc L) L⸨X⸩) (RingHom.injective _)).mpr hv_ne
    let w : L⸨X⸩ := g / V
    let M : L[X] := Polynomial.X ^ m +
      ∑ j ∈ Finset.range m, Polynomial.C (c_seq j) * Polynomial.X ^ j
    have hM_ne : M ≠ 0 := fun h0 ↦ one_ne_zero (α := L) <| by
      have hm_c := congrArg (fun p : L[X] ↦ p.coeff m) h0
      simp only [M, Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hm_c
      rw [Finset.sum_eq_zero fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_range.mp hj).ne, add_zero] at hm_c
      exact hm_c
    have hM_eval : Polynomial.aeval w M = 0 := by
      have hconst_L (a : L) :
          algebraMap L L⸨X⸩ a = algebraMap (RatFunc L) L⸨X⸩ (RatFunc.C a) := by
        rw [algebraMap_ratFunc_C, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq]
      have hmul_eq : V ^ m * Polynomial.aeval w M = Polynomial.aeval g Q := by
        simp only [M, map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
          mul_add, Finset.mul_sum]
        rw [show V ^ m * w ^ m = g ^ m by
          dsimp only [w]; rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hV_ne)]]
        have hsum_terms : (∑ j ∈ Finset.range m, V ^ m * (algebraMap L L⸨X⸩ (c_seq j) * w ^ j)) =
            ∑ j ∈ Finset.range m, algebraMap (RatFunc L) L⸨X⸩ (Q.coeff j) * g ^ j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j < m := Finset.mem_range.mp hj
          have hcj : RatFunc.C (c_seq j) * v ^ (m - j) = Q.coeff j :=
            ((div_eq_iff (pow_ne_zero _ hv_ne)).mp (hc_seq j hjm.le)).symm
          rw [hconst_L]
          dsimp only [w]
          rw [div_pow, mul_left_comm (V ^ m),
            show V ^ m * (g ^ j / V ^ j) = V ^ (m - j) * g ^ j by
              rw [show V ^ m = V ^ (m - j) * V ^ j by rw [← pow_add, Nat.sub_add_cancel hjm.le],
                mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j hV_ne)],
            ← mul_assoc, ← map_pow, ← map_mul, hcj]
        rw [hsum_terms, Polynomial.aeval_eq_sum_range, hQ_deg, Finset.sum_range_succ,
          Algebra.smul_def, show Q.coeff m = 1 by
            rw [show m = Q.natDegree from hQ_deg.symm]; exact hQ_mon.leadingCoeff,
          map_one, one_mul]
        simp_rw [Algebra.smul_def]
        ring
      rw [hQ_eval] at hmul_eq
      exact (mul_eq_zero.mp hmul_eq).resolve_left (pow_ne_zero m hV_ne)
    obtain ⟨c_w, hcw⟩ := exists_eq_algebraMap_of_isAlgebraic ⟨M, hM_ne, hM_eval⟩
    have hg_rat : g = algebraMap (RatFunc L) L⸨X⸩ (RatFunc.C c_w * v) := by
      have hcw' : w = algebraMap (RatFunc L) L⸨X⸩ (RatFunc.C c_w) := by
        rw [hcw, algebraMap_ratFunc_C, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq]
      calc g = w * V := (div_mul_cancel₀ g hV_ne).symm
        _ = algebraMap (RatFunc L) L⸨X⸩ (RatFunc.C c_w * v) := by rw [hcw', map_mul]
    have hdvd_lin : Q ∣ Polynomial.X - Polynomial.C (RatFunc.C c_w * v) := by
      rw [hQ_min]
      refine minpoly.dvd _ _ ?_
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hg_rat, sub_self]
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_lin
      (Polynomial.X_sub_C_ne_zero (RatFunc.C c_w * v))
    rw [Polynomial.natDegree_X_sub_C, hQ_deg] at hdeg_le
    omega

/-- **Nishioka's theorem for degree-1 linear Mahler equations.** Over any field `K` of
characteristic zero, if `2 ≤ d`, `a ≠ 0`, and a Laurent series `f : K⸨X⸩` algebraic over
`RatFunc K` satisfies `LaurentSeries.expand K d f = algebraMap (RatFunc K) K⸨X⸩ a * f +
algebraMap (RatFunc K) K⸨X⸩ b`, then `f` lies in `RatFunc K`. -/
theorem mem_range_ratFunc_of_isAlgebraic_expand_eq {K : Type*} [Field K] [CharZero K] {d : ℕ+}
    (hd : 2 ≤ (d : ℕ)) {a b : RatFunc K} (ha : a ≠ 0) {f : K⸨X⸩}
    (heq : LaurentSeries.expand K d f =
      algebraMap (RatFunc K) K⸨X⸩ a * f + algebraMap (RatFunc K) K⸨X⸩ b)
    (halg : IsAlgebraic (RatFunc K) f) :
    f ∈ Set.range (algebraMap (RatFunc K) K⸨X⸩) := by
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let rfMap : RatFunc K →+* RatFunc L := RatFunc.mapRingHom (Polynomial.mapRingHom ι)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective ι ι.injective))
  have hmap_rat (r : RatFunc K) :
      mapRingHom ι (algebraMap (RatFunc K) K⸨X⸩ r) = algebraMap (RatFunc L) L⸨X⸩ (rfMap r) := by
    induction r using RatFunc.induction_on with
    | f p q _ =>
      have hmap_poly (s : K[X]) :
          mapRingHom ι (algebraMap K[X] K⸨X⸩ s) = algebraMap L[X] L⸨X⸩ (s.map ι) := by
        change mapRingHom ι ((s : K⟦X⟧) : K⸨X⸩) = (((s.map ι : L[X]) : L⟦X⟧) : L⸨X⸩)
        rw [mapRingHom_apply, HahnSeries.map_ofPowerSeries]; simp
      have hrf_poly (s : K[X]) :
          rfMap (algebraMap K[X] (RatFunc K) s) = algebraMap L[X] (RatFunc L) (s.map ι) := by
        have h1 : algebraMap K[X] (RatFunc K) s =
            algebraMap K[X] (RatFunc K) s / algebraMap K[X] (RatFunc K) 1 := by simp
        rw [h1]
        change RatFunc.mapRingHom (Polynomial.mapRingHom ι) _ _ = _
        rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div_ne_zero _ _ s 1 one_ne_zero,
          map_one, map_one, div_one]
        rfl
      rw [map_div₀, map_div₀, map_div₀,
        ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
        ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
        map_div₀, hmap_poly p, hmap_poly q, hrf_poly p, hrf_poly q,
        ← IsScalarTower.algebraMap_apply L[X] (RatFunc L) L⸨X⸩,
        ← IsScalarTower.algebraMap_apply L[X] (RatFunc L) L⸨X⸩]
  have hmap_exp (g : K⸨X⸩) :
      mapRingHom ι (LaurentSeries.expand K d g) = LaurentSeries.expand L d (mapRingHom ι g) := by
    ext k
    rw [HahnSeries.coeff_mapRingHom]
    by_cases hk : (d : ℤ) ∣ k
    · obtain ⟨j, rfl⟩ := hk; simp [HahnSeries.coeff_mapRingHom]
    · rw [coeff_expand_of_not_dvd d g hk, coeff_expand_of_not_dvd d _ hk, map_zero]
  have heq_L : LaurentSeries.expand L d (mapRingHom ι f) =
      algebraMap (RatFunc L) L⸨X⸩ (rfMap a) * mapRingHom ι f +
        algebraMap (RatFunc L) L⸨X⸩ (rfMap b) := by
    rw [← hmap_exp, heq, map_add, map_mul, hmap_rat a, hmap_rat b]
  have halg_L : IsAlgebraic (RatFunc L) (mapRingHom ι f) := by
    obtain ⟨P, hP_ne, hP_eval⟩ := halg
    refine ⟨P.map rfMap, (Polynomial.map_ne_zero_iff rfMap.injective).mpr hP_ne, ?_⟩
    rw [Polynomial.aeval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective rfMap.injective]
    have hsum : ∑ j ∈ Finset.range (P.natDegree + 1),
        (P.map rfMap).coeff j • mapRingHom ι f ^ j =
        mapRingHom ι (Polynomial.aeval f P) := by
      rw [Polynomial.aeval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, Polynomial.coeff_map, hmap_rat]
    rw [hsum, hP_eval, map_zero]
  have hf_L := mem_range_ratFunc_of_isAlgebraic_expand_eq_of_isAlgClosed hd
    ((map_ne_zero_iff rfMap rfMap.injective).mpr ha) heq_L halg_L
  exact (mem_range_ratFunc_map_iff ι f).mp hf_L

end Nishioka

end LaurentSeries

namespace PowerSeries

section Convenience

/-- **Nishioka's rationality theorem for algebraic power series.** Over a field `K` of
characteristic zero, if `2 ≤ d`, `a ≠ 0`, `f : K⟦X⟧` is algebraic over `K[X]`, and
`(PowerSeries.expand (d : ℕ) d.ne_zero f : K⸨X⸩) = algebraMap (RatFunc K) K⸨X⸩ a * f +
algebraMap (RatFunc K) K⸨X⸩ b`, then `f` is rational. -/
theorem isRational_of_isAlgebraic_expand_eq {K : Type*} [Field K] [CharZero K] {d : ℕ+}
    (hd : 2 ≤ (d : ℕ)) {a b : RatFunc K} (ha : a ≠ 0) {f : K⟦X⟧}
    (heq : (PowerSeries.expand (d : ℕ) d.ne_zero f : K⸨X⸩) =
      algebraMap (RatFunc K) K⸨X⸩ a * (f : K⸨X⸩) + algebraMap (RatFunc K) K⸨X⸩ b)
    (halg : IsAlgebraic K[X] f) : f.IsRational :=
  isRational_iff_mem_range_ratFunc.mpr
    (LaurentSeries.mem_range_ratFunc_of_isAlgebraic_expand_eq hd ha
      ((LaurentSeries.expand_coe d f).trans heq) (isAlgebraic_coe_iff.mpr halg))

/-- **Nishioka's transcendence criterion for power series.** If `f : K⟦X⟧` (`CharZero K`) is
not rational and satisfies a degree-1 Mahler equation with `2 ≤ d` and `a ≠ 0`, then `f` is
transcendental over `K[X]`. -/
theorem transcendental_of_not_isRational_expand_eq {K : Type*} [Field K] [CharZero K] {d : ℕ+}
    (hd : 2 ≤ (d : ℕ)) {a b : RatFunc K} (ha : a ≠ 0) {f : K⟦X⟧}
    (heq : (PowerSeries.expand (d : ℕ) d.ne_zero f : K⸨X⸩) =
      algebraMap (RatFunc K) K⸨X⸩ a * (f : K⸨X⸩) + algebraMap (RatFunc K) K⸨X⸩ b)
    (hnot : ¬ f.IsRational) : Transcendental K[X] f :=
  fun halg ↦ hnot (isRational_of_isAlgebraic_expand_eq hd ha heq halg)

/-- **Nishioka's transcendence criterion for coerced Laurent series.** Under the same hypotheses,
`(f : K⸨X⸩)` is transcendental over `RatFunc K`. -/
theorem transcendental_coe_of_not_isRational_expand_eq {K : Type*} [Field K] [CharZero K]
    {d : ℕ+} (hd : 2 ≤ (d : ℕ)) {a b : RatFunc K} (ha : a ≠ 0) {f : K⟦X⟧}
    (heq : (PowerSeries.expand (d : ℕ) d.ne_zero f : K⸨X⸩) =
      algebraMap (RatFunc K) K⸨X⸩ a * (f : K⸨X⸩) + algebraMap (RatFunc K) K⸨X⸩ b)
    (hnot : ¬ f.IsRational) : Transcendental (RatFunc K) (f : K⸨X⸩) :=
  fun halg ↦ hnot (isRational_iff_mem_range_ratFunc.mpr
    (LaurentSeries.mem_range_ratFunc_of_isAlgebraic_expand_eq hd ha
      ((LaurentSeries.expand_coe d f).trans heq) halg))

/-- **Nishioka's transcendence criterion under field extension.** If `f : E⟦X⟧` is not rational
over `E` and `f.map ι : K⟦X⟧` (`CharZero K`) satisfies a degree-1 Mahler equation over `K`, then
`f.map ι` is transcendental over `K[X]`. -/
theorem transcendental_map_of_not_isRational_expand_eq {E K : Type*} [Field E] [Field K]
    [CharZero K] (ι : E →+* K) {d : ℕ+} (hd : 2 ≤ (d : ℕ)) {a b : RatFunc K} (ha : a ≠ 0)
    {f : E⟦X⟧}
    (heq : (PowerSeries.expand (d : ℕ) d.ne_zero (f.map ι) : K⸨X⸩) =
      algebraMap (RatFunc K) K⸨X⸩ a * ((f.map ι : K⟦X⟧) : K⸨X⸩) + algebraMap (RatFunc K) K⸨X⸩ b)
    (hnot : ¬ f.IsRational) : Transcendental K[X] (f.map ι) :=
  transcendental_of_not_isRational_expand_eq hd ha heq
    (mt (isRational_map_iff ι f).mp hnot)

/-- **Nishioka's transcendence criterion for coerced extended power series.** Under the same
hypotheses, `((f.map ι : K⟦X⟧) : K⸨X⸩)` is transcendental over `RatFunc K`. -/
theorem transcendental_coe_map_of_not_isRational_expand_eq {E K : Type*} [Field E] [Field K]
    [CharZero K] (ι : E →+* K) {d : ℕ+} (hd : 2 ≤ (d : ℕ)) {a b : RatFunc K} (ha : a ≠ 0)
    {f : E⟦X⟧}
    (heq : (PowerSeries.expand (d : ℕ) d.ne_zero (f.map ι) : K⸨X⸩) =
      algebraMap (RatFunc K) K⸨X⸩ a * ((f.map ι : K⟦X⟧) : K⸨X⸩) + algebraMap (RatFunc K) K⸨X⸩ b)
    (hnot : ¬ f.IsRational) : Transcendental (RatFunc K) ((f.map ι : K⟦X⟧) : K⸨X⸩) :=
  transcendental_coe_of_not_isRational_expand_eq hd ha heq
    (mt (isRational_map_iff ι f).mp hnot)

end Convenience

/-! ### Part 2: Positive and negative Mahler witnesses -/

section Witnesses

/-- Positive witness: the algebraic geometric series `G = (1 - X : ℚ⟦X⟧)⁻¹` satisfies the
degree-1 Mahler equation `G(X ^ 2) = (1 + X)⁻¹ G(X)`, from which
`PowerSeries.isRational_of_isAlgebraic_expand_eq` recovers its rationality. -/
theorem isRational_geomSeries_of_expand : ((1 - X : ℚ⟦X⟧)⁻¹).IsRational := by
  let G : ℚ⟦X⟧ := (1 - X : ℚ⟦X⟧)⁻¹
  have hu : constantCoeff (1 - X : ℚ⟦X⟧) = Units.mk0 (1 : ℚ) one_ne_zero := by simp
  have hmul : (1 - X : ℚ⟦X⟧) * G = 1 := by
    have h := PowerSeries.mul_invOfUnit (1 - X : ℚ⟦X⟧) (Units.mk0 (1 : ℚ) one_ne_zero) hu
    rw [PowerSeries.invOfUnit_eq' _ _ hu] at h
    exact h
  have hexp_mul : (1 + X : ℚ⟦X⟧) * PowerSeries.expand 2 (by decide : (2 : ℕ) ≠ 0) G = G := by
    have h1 : (1 - X ^ 2 : ℚ⟦X⟧) * PowerSeries.expand 2 (by decide : (2 : ℕ) ≠ 0) G = 1 := by
      have h := congrArg (PowerSeries.expand 2 (by decide : (2 : ℕ) ≠ 0)) hmul
      rwa [map_mul, map_sub, map_one, PowerSeries.expand_X] at h
    have h1X_ne : (1 - X : ℚ⟦X⟧) ≠ 0 := fun h0 ↦ by
      have hc := congrArg constantCoeff h0
      simp at hc
    apply mul_left_cancel₀ h1X_ne
    calc (1 - X : ℚ⟦X⟧) * ((1 + X) * PowerSeries.expand 2 (by decide : (2 : ℕ) ≠ 0) G)
        = (1 - X ^ 2 : ℚ⟦X⟧) * PowerSeries.expand 2 (by decide : (2 : ℕ) ≠ 0) G := by ring
      _ = 1 := h1
      _ = (1 - X : ℚ⟦X⟧) * G := hmul.symm
  have h1X_rf : (1 + RatFunc.X : RatFunc ℚ) ≠ 0 := by
    rw [← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← RatFunc.algebraMap_X, ← map_add]
    exact RatFunc.algebraMap_ne_zero fun h0 ↦ by
      have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h0
      simp at hc
  have h1X_coe : algebraMap (RatFunc ℚ) ℚ⸨X⸩ (1 + RatFunc.X) = ((1 + X : ℚ⟦X⟧) : ℚ⸨X⸩) := by
    rw [map_add, map_one, ← RatFunc.algebraMap_X,
      ← IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) ℚ⸨X⸩]
    change 1 + (((Polynomial.X : ℚ[X]) : ℚ⟦X⟧) : ℚ⸨X⸩) = _
    rw [Polynomial.coe_X, PowerSeries.coe_add, PowerSeries.coe_one]
  have heq : (PowerSeries.expand 2 (by decide : (2 : ℕ) ≠ 0) G : ℚ⸨X⸩) =
      algebraMap (RatFunc ℚ) ℚ⸨X⸩ (1 + RatFunc.X)⁻¹ * (G : ℚ⸨X⸩) +
        algebraMap (RatFunc ℚ) ℚ⸨X⸩ 0 := by
    have h1X_L : algebraMap (RatFunc ℚ) ℚ⸨X⸩ (1 + RatFunc.X) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (RatFunc ℚ) ℚ⸨X⸩) (RingHom.injective _)).mpr h1X_rf
    rw [map_zero, add_zero, map_inv₀]
    apply mul_left_cancel₀ h1X_L
    rw [← mul_assoc, mul_inv_cancel₀ h1X_L, one_mul, h1X_coe, ← PowerSeries.coe_mul, hexp_mul]
  have halg : IsAlgebraic ℚ[X] G := by
    refine ⟨Polynomial.C (1 - Polynomial.X) * Polynomial.X - Polynomial.C 1, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun P : (ℚ[X])[X] ↦ (P.coeff 1).coeff 0) h0
      simp [Polynomial.coeff_one] at hc
    · simp only [map_sub, map_mul, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
      rw [show algebraMap ℚ[X] ℚ⟦X⟧ Polynomial.X = X from Polynomial.coe_X, hmul, sub_self]
  let d₂ : ℕ+ := ⟨2, by decide⟩
  exact isRational_of_isAlgebraic_expand_eq (d := d₂) (by decide : 2 ≤ (d₂ : ℕ))
    (inv_ne_zero h1X_rf) heq halg

private theorem expand_map_lacunaryTwoSeries_eq (K : Type*) [Field K] :
    (PowerSeries.expand 2 (by decide : (2 : ℕ) ≠ 0)
        (lacunaryTwoSeries.map (Int.castRingHom K)) : K⸨X⸩) =
      algebraMap (RatFunc K) K⸨X⸩ 1 *
          ((lacunaryTwoSeries.map (Int.castRingHom K) : K⟦X⟧) : K⸨X⸩) +
        algebraMap (RatFunc K) K⸨X⸩ (-RatFunc.X) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom K)) expand_lacunaryTwoSeries
  rw [PowerSeries.map_expand, map_sub, PowerSeries.map_X] at h
  rw [h, PowerSeries.coe_sub, map_one, one_mul, map_neg, ← sub_eq_add_neg,
    ← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩]
  change _ - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) = _ - (((Polynomial.X : K[X]) : K⟦X⟧) : K⸨X⸩)
  rw [Polynomial.coe_X]

/-- Negative witness: `lacunaryTwoSeries` mapped to `ℚ⟦X⟧` is transcendental over `ℚ[X]`. -/
theorem transcendental_lacunaryTwoSeries_rat :
    Transcendental ℚ[X] (lacunaryTwoSeries.map (Int.castRingHom ℚ)) :=
  transcendental_of_not_isRational_expand_eq (d := ⟨2, by decide⟩) (by decide)
    (one_ne_zero : (1 : RatFunc ℚ) ≠ 0) (expand_map_lacunaryTwoSeries_eq ℚ)
    not_isRational_map_lacunaryTwoSeries_rat

end Witnesses

end PowerSeries

namespace LaurentSeries

/-- Negative witness in `ℚ⸨X⸩`: `lacunaryTwoSeries` mapped to `ℚ` is transcendental over
`RatFunc ℚ`. -/
theorem transcendental_lacunaryTwoSeries_rat :
    Transcendental (RatFunc ℚ)
      ((PowerSeries.lacunaryTwoSeries.map (Int.castRingHom ℚ) : ℚ⟦X⟧) : ℚ⸨X⸩) :=
  PowerSeries.transcendental_coe_of_not_isRational_expand_eq (d := ⟨2, by decide⟩) (by decide)
    (one_ne_zero : (1 : RatFunc ℚ) ≠ 0) (PowerSeries.expand_map_lacunaryTwoSeries_eq ℚ)
    PowerSeries.not_isRational_map_lacunaryTwoSeries_rat

end LaurentSeries

namespace PowerSeries

/-- Negative witness over `ℂ`: `PowerSeries.mahlerSeries` is transcendental over `ℂ[X]`. -/
theorem transcendental_mahlerSeries : Transcendental ℂ[X] mahlerSeries := by
  have hcoe : mahlerSeries = lacunaryTwoSeries.map (Int.castRingHom ℂ) := by
    ext n
    rw [coeff_map, mahlerSeries_def, lacunaryTwoSeries_def, coeff_mk, coeff_mk]
    split_ifs <;> simp
  exact transcendental_of_not_isRational_expand_eq (d := ⟨2, by decide⟩) (by decide)
    (one_ne_zero : (1 : RatFunc ℂ) ≠ 0) (hcoe ▸ expand_map_lacunaryTwoSeries_eq ℂ)
    not_isRational_mahlerSeries

end PowerSeries
