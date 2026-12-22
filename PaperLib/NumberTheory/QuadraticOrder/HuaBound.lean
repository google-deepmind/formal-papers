module

public import PaperLib.NumberTheory.QuadraticOrder.RealClassNumber
public import Mathlib.NumberTheory.Pell

import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.NumberField.Global.Orders.NarrowPic.RayClass

/-!
# Hua's Bound for Real Quadratic L-Functions and Fundamental Pell Units

This module formalizes Hua's (1942) double-character-sum estimate for primitive even Dirichlet
characters, its extension via Möbius inversion to arbitrary positive nonsquare quadratic
discriminants `Δ ≡ 0, 1 (mod 4)`, the resulting upper bound `‖L(1, χ_Δ)‖ < log Δ / 2 + 1` via
double Abel summation, and the consequences for the fundamental positive-norm Pell unit `ε_Δ`
and the classical Pell equation `x² - d y² = 1`.

## Main declarations

* `DirichletCharacter.doubleCharSum`, `DirichletCharacter.doubleCharSum_def`,
  `DirichletCharacter.doubleCharSum_zero`, `DirichletCharacter.doubleCharSum_eq_sum_sum`,
  `DirichletCharacter.doubleCharSum_succ`,
  `DirichletCharacter.norm_doubleCharSum_le_mul_succ_div_two`:
  the second-order character partial sum `T(χ, n) = ∑_{m=1}^n ∑_{k=1}^m χ(k)` and its basic
  identities and trivial bound.
* `DirichletCharacter.doubleCharSum_sub_one_eq_zero`,
  `DirichletCharacter.doubleCharSum_add_level`,
  `DirichletCharacter.norm_doubleCharSum_le_of_isPrimitive_even`,
  `DirichletCharacter.norm_doubleCharSum_le_level_mul_sqrt_div_eight`:
  periodicity and Fejér–Parseval upper bounds `|T(χ, n)| ≤ (n + 1) √D / 2` and
  `|T(χ, n)| ≤ D √D / 8` for primitive even Dirichlet characters modulo `D ≥ 2`.
* `QuadraticOrder.norm_doubleCharSum_kroneckerChar_le`,
  `QuadraticOrder.exists_norm_doubleCharSum_kroneckerChar_le`:
  Möbius-inversion lifting of Hua's double-sum bound to every positive nonsquare quadratic
  discriminant `Δ = f² D`.
* `QuadraticOrder.hasSum_LFunction_kroneckerChar_one_doubleCharSum`,
  `QuadraticOrder.norm_LFunction_kroneckerChar_one_lt`,
  `QuadraticOrder.re_LFunction_kroneckerChar_one_lt`:
  double Abel summation for `L(1, χ_Δ)` and Hua's inequality `‖L(1, χ_Δ)‖ < log Δ / 2 + 1`.
* `QuadraticOrder.log_fundamentalPellUnit_lt_hua`:
  `log ε_Δ < √Δ (log Δ / 2 + 1)` for every positive nonsquare discriminant `Δ ≡ 0, 1 (mod 4)`.
* `Pell.IsFundamental.fundamentalPellUnit_four_mul_eq`,
  `Pell.IsFundamental.log_unit_lt_hua`, `Pell.IsFundamental.x_lt_hua`:
  identification `ε_{4d} = x + y √d` and Hua's exponential upper bound
  `x < (4 e² d)^{√d}` for the fundamental solution of Pell's equation `x² - d y² = 1`.
* `QuadraticOrder.log_fundamentalPellUnit_five_lt_hua`,
  `QuadraticOrder.log_fundamentalPellUnit_twenty_lt_hua`,
  `Pell.IsFundamental.isFundamental_mk_three_two`,
  `Pell.IsFundamental.pell_two_x_lt_hua`:
  concrete benchmark instantiations at fundamental `Δ = 5`, non-fundamental `Δ = 20`, and
  classical Pell `d = 2`.

## References

* Bogdan Dumitru, Mihai Prunescu, *Straight-line programs for the solutions of Pell's equation*,
  arXiv:2609.28649 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped MatrixGroups Real ArithmeticFunction.Moebius

namespace DirichletCharacter

/-! ### Double character sums -/

/-- The second-order (Cesàro-weighted) partial sum of a complex Dirichlet character `χ` up to `n`:
`T(χ, n) = ∑_{k=1}^n (n + 1 - k) χ(k) = ∑_{m=1}^n ∑_{k=1}^m χ(k)`. -/
noncomputable def doubleCharSum {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, ((n + 1 - k : ℕ) : ℂ) * χ k

/-- Definitional unfolding of `DirichletCharacter.doubleCharSum`. -/
theorem doubleCharSum_def {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    doubleCharSum χ n = ∑ k ∈ Finset.Icc 1 n, ((n + 1 - k : ℕ) : ℂ) * χ k := rfl

/-- At `n = 0`, `doubleCharSum χ 0 = 0`. -/
@[simp]
theorem doubleCharSum_zero {N : ℕ} (χ : DirichletCharacter ℂ N) :
    doubleCharSum χ 0 = 0 := by
  simp [doubleCharSum_def]

private lemma sum_Icc_cesaro_step (g : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), ((n + 1 + 1 - k : ℕ) : ℂ) * g k =
      (∑ k ∈ Finset.Icc 1 n, ((n + 1 - k : ℕ) : ℂ) * g k) + ∑ k ∈ Finset.Icc 1 (n + 1), g k := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  have hcombine :
      (∑ k ∈ Finset.Icc 1 n, ((n + 1 - k : ℕ) : ℂ) * g k) + ∑ k ∈ Finset.Icc 1 n, g k =
        ∑ k ∈ Finset.Icc 1 n, ((n + 1 + 1 - k : ℕ) : ℂ) * g k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    rw [show n + 1 + 1 - k = (n + 1 - k) + 1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  rw [show n + 1 + 1 - (n + 1) = 1 by omega, Nat.cast_one, one_mul, ← add_assoc, hcombine]

/-- Iterated partial-sum representation:
`doubleCharSum χ n = ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 m, χ k`. -/
theorem doubleCharSum_eq_sum_sum {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    doubleCharSum χ n = ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 m, χ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, doubleCharSum_def, doubleCharSum_def,
      sum_Icc_cesaro_step (fun k ↦ χ k) n]

/-- Step recurrence for `doubleCharSum`:
`doubleCharSum χ (n + 1) = doubleCharSum χ n + ∑ k ∈ Finset.Icc 1 (n + 1), χ k`. -/
theorem doubleCharSum_succ {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    doubleCharSum χ (n + 1) = doubleCharSum χ n + ∑ k ∈ Finset.Icc 1 (n + 1), χ k := by
  rw [doubleCharSum_eq_sum_sum, doubleCharSum_eq_sum_sum, Finset.sum_Icc_succ_top (by omega)]

/-- Trivial upper bound on `doubleCharSum`: `‖doubleCharSum χ n‖ ≤ n (n + 1) / 2`. -/
theorem norm_doubleCharSum_le_mul_succ_div_two {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖doubleCharSum χ n‖ ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [doubleCharSum_eq_sum_sum]
  calc
    ‖∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 m, χ k‖
      ≤ ∑ m ∈ Finset.Icc 1 n, ‖∑ k ∈ Finset.Icc 1 m, χ k‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 n, (m : ℝ) := Finset.sum_le_sum fun m _ ↦ by
        calc
          ‖∑ k ∈ Finset.Icc 1 m, χ k‖ ≤ ∑ k ∈ Finset.Icc 1 m, ‖χ k‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.Icc 1 m, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ χ.norm_le_one k
          _ = (m : ℝ) := by simp
    _ = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
        induction n with
        | zero => simp
        | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

/-! ### Periodicity and Fejér–Parseval bounds for primitive even characters -/

private lemma ne_one_of_isPrimitive_of_two_le {D : ℕ} (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  have : NeZero D := ⟨by omega⟩
  intro h1
  have hc := (DirichletCharacter.isPrimitive_def χ).mp hχ
  rw [h1, DirichletCharacter.conductor_one] at hc
  omega

private lemma sum_Icc_eq_sum_range_succ {D : ℕ} (hD : 2 ≤ D)
    (χ : DirichletCharacter ℂ D) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, χ k = ∑ k ∈ Finset.range (m + 1), χ k := by
  have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp), Nat.cast_zero, χ.map_zero' (by omega), zero_add]

private lemma sum_Icc_add_level {D : ℕ} (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hχ : χ ≠ 1) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + D), χ k = ∑ k ∈ Finset.Icc 1 m, χ k := by
  have : NeZero D := ⟨by omega⟩
  rw [sum_Icc_eq_sum_range_succ hD, sum_Icc_eq_sum_range_succ hD,
    χ.sum_range_eq_sum_range_mod hχ (m + D + 1), χ.sum_range_eq_sum_range_mod hχ (m + 1),
    show (m + D + 1) % D = (m + 1) % D by rw [show m + D + 1 = (m + 1) + D by omega,
      Nat.add_mod_right]]

private lemma sum_Icc_reflect_of_even {D : ℕ} (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hχ : χ ≠ 1) (heven : χ.Even) {k : ℕ} (hk : k ≤ D - 1) :
    ∑ j ∈ Finset.Icc 1 (D - 1 - k), χ j = -∑ j ∈ Finset.Icc 1 k, χ j := by
  have : NeZero D := ⟨by omega⟩
  have hzero : ∑ j ∈ Finset.Icc 1 (D - 1), χ j = 0 := by
    rw [sum_Icc_eq_sum_range_succ hD, Nat.sub_add_cancel (by omega)]
    exact χ.sum_range_eq_zero_of_ne_one hχ
  have hsplit :
      (∑ j ∈ Finset.Icc 1 k, χ j) + ∑ j ∈ Finset.Icc (k + 1) (D - 1), χ j = 0 := by
    rw [← Finset.sum_union, ← hzero]
    · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    · rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hbij :
      ∑ j ∈ Finset.Icc (k + 1) (D - 1), χ j = ∑ i ∈ Finset.Icc 1 (D - 1 - k), χ i := by
    refine Finset.sum_nbij (fun j ↦ D - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
      (fun i hi ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_Icc] at hj ⊢; omega
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂; dsimp only at heq; omega
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hi
      exact ⟨D - i, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
    · simp only [Finset.mem_Icc] at hj
      have hneg : ((D - j : ℕ) : ZMod D) = -(j : ZMod D) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
      rw [hneg, heven.eval_neg]
  rw [hbij] at hsplit
  exact eq_neg_of_add_eq_zero_right hsplit

/-- For a primitive even Dirichlet character `χ` modulo `D ≥ 2`, the double sum over a complete
reduced period vanishes: `doubleCharSum χ (D - 1) = 0`. -/
theorem doubleCharSum_sub_one_eq_zero {D : ℕ} (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hχ : χ.IsPrimitive) (heven : χ.Even) :
    doubleCharSum χ (D - 1) = 0 := by
  have hne := ne_one_of_isPrimitive_of_two_le hD hχ
  let S : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.Icc 1 m, χ k
  have hfull : doubleCharSum χ (D - 1) = ∑ m ∈ Finset.range D, S m := by
    have hset : Finset.range D = insert 0 (Finset.Icc 1 (D - 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [doubleCharSum_eq_sum_sum, hset, Finset.sum_insert (by simp)]
    simp [S]
  have hrefl : ∑ m ∈ Finset.range D, S m = -(∑ m ∈ Finset.range D, S m) := by
    calc
      ∑ m ∈ Finset.range D, S m
        = ∑ m ∈ Finset.range D, S (D - 1 - m) := (Finset.sum_range_reflect S D).symm
      _ = ∑ m ∈ Finset.range D, -S m := Finset.sum_congr rfl fun m hm ↦
            sum_Icc_reflect_of_even hD hne heven (by simp only [Finset.mem_range] at hm; omega)
      _ = -(∑ m ∈ Finset.range D, S m) := by rw [Finset.sum_neg_distrib]
  rw [hfull]
  have h2 : (2 : ℂ) * (∑ m ∈ Finset.range D, S m) = 0 := by linear_combination hrefl
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- For a primitive even Dirichlet character `χ` modulo `D ≥ 2`, `doubleCharSum χ` is `D`-periodic:
`doubleCharSum χ (n + D) = doubleCharSum χ n`. -/
theorem doubleCharSum_add_level {D : ℕ} (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hχ : χ.IsPrimitive) (heven : χ.Even) (n : ℕ) :
    doubleCharSum χ (n + D) = doubleCharSum χ n := by
  have hne := ne_one_of_isPrimitive_of_two_le hD hχ
  induction n with
  | zero =>
    have hsucc := doubleCharSum_succ χ (D - 1)
    rw [Nat.sub_add_cancel (by omega), doubleCharSum_sub_one_eq_zero hD hχ heven, zero_add] at hsucc
    have h0 := sum_Icc_add_level hD hne 0
    simp only [zero_add, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty] at h0
    rw [zero_add, doubleCharSum_zero, hsucc, h0]
  | succ n ih =>
    rw [show n + 1 + D = (n + D) + 1 by omega, doubleCharSum_succ, doubleCharSum_succ, ih,
      show n + D + 1 = (n + 1) + D by omega, sum_Icc_add_level hD hne]

private lemma star_stdAddChar {D : ℕ} [NeZero D] (x : ZMod D) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hchar : 0 < ringChar (ZMod D) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos D
  rw [AddChar.starComp_apply hchar, AddChar.inv_apply]

private lemma norm_sq_sum_range_stdAddChar {D : ℕ} [NeZero D] (n : ℕ) (a : ZMod D) :
    ((‖∑ j ∈ Finset.range (n + 1), ZMod.stdAddChar ((j : ZMod D) * a)‖ ^ 2 : ℝ) : ℂ) =
      ((n + 1 : ℕ) : ℂ) + ∑ m ∈ Finset.Icc 1 n, ((n + 1 - m : ℕ) : ℂ) *
        (ZMod.stdAddChar ((m : ZMod D) * a) + ZMod.stdAddChar (-(m : ZMod D) * a)) := by
  let e : AddChar (ZMod D) ℂ := ZMod.stdAddChar
  induction n with
  | zero => simp
  | succ n ih =>
    let F : ℂ := ∑ j ∈ Finset.range (n + 1), e ((j : ZMod D) * a)
    let w : ℂ := e (((n + 1 : ℕ) : ZMod D) * a)
    have hsum : ∑ j ∈ Finset.range (n + 1 + 1), e ((j : ZMod D) * a) = F + w :=
      Finset.sum_range_succ _ (n + 1)
    have hww : w * starRingEnd ℂ w = 1 := by
      rw [star_stdAddChar, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hpos_cross :
        w * starRingEnd ℂ F = ∑ m ∈ Finset.Icc 1 (n + 1), e ((m : ZMod D) * a) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_nbij (fun j ↦ n + 1 - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
        (fun m hm ↦ ?_) (fun j hj ↦ ?_)
      · simp only [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; dsimp only at heq; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨n + 1 - m, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
      · simp only [Finset.mem_range] at hj
        rw [star_stdAddChar, ← AddChar.map_add_eq_mul]
        congr 1; rw [Nat.cast_sub (by omega)]; ring
    have hneg_cross :
        F * starRingEnd ℂ w = ∑ m ∈ Finset.Icc 1 (n + 1), e (-(m : ZMod D) * a) := by
      have hconj := congrArg (starRingEnd ℂ) hpos_cross
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, map_sum] at hconj
      rw [mul_comm, hconj]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [star_stdAddChar, neg_mul]
    have hexpand :
        ((‖F + w‖ ^ 2 : ℝ) : ℂ) =
          ((‖F‖ ^ 2 : ℝ) : ℂ) + 1 +
            ∑ m ∈ Finset.Icc 1 (n + 1), (e ((m : ZMod D) * a) + e (-(m : ZMod D) * a)) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_add, Finset.sum_add_distrib,
        ← hpos_cross, ← hneg_cross]
      have hFn : F * starRingEnd ℂ F = ((‖F‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      linear_combination hFn + hww
    rw [hsum, hexpand, ih,
      sum_Icc_cesaro_step (fun m ↦ e ((m : ZMod D) * a) + e (-(m : ZMod D) * a)) n]
    have hcast : ((n + 1 + 1 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [hcast]
    ring

private lemma fejer_identity_doubleCharSum {D : ℕ} [NeZero D] (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hχ : χ.IsPrimitive) (heven : χ.Even) (n : ℕ) :
    2 * gaussSum χ⁻¹ (ZMod.stdAddChar (N := D)) * doubleCharSum χ n =
      ∑ a ∈ Finset.univ.erase (0 : ZMod D),
        χ⁻¹ a * ((‖∑ j ∈ Finset.range (n + 1),
          ZMod.stdAddChar ((j : ZMod D) * a)‖ ^ 2 : ℝ) : ℂ) := by
  let e : AddChar (ZMod D) ℂ := ZMod.stdAddChar
  have hχ_inv_ne : χ⁻¹ ≠ 1 := ne_one_of_isPrimitive_of_two_le hD hχ.inv
  have herase :
      ∑ a ∈ Finset.univ.erase (0 : ZMod D),
          χ⁻¹ a * ((‖∑ j ∈ Finset.range (n + 1), e ((j : ZMod D) * a)‖ ^ 2 : ℝ) : ℂ) =
        ∑ a : ZMod D,
          χ⁻¹ a * ((‖∑ j ∈ Finset.range (n + 1), e ((j : ZMod D) * a)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod D)),
      χ⁻¹.map_zero' (by omega), zero_mul, zero_add]
  have hgs (b : ZMod D) : ∑ a : ZMod D, χ⁻¹ a * e (b * a) = χ b * gaussSum χ⁻¹ e := by
    have h := gaussSum_mulShift_of_isPrimitive e hχ.inv b
    rw [inv_inv] at h
    exact h
  rw [herase]
  have hstep :
      ∑ a : ZMod D, χ⁻¹ a * ((‖∑ j ∈ Finset.range (n + 1), e ((j : ZMod D) * a)‖ ^ 2 : ℝ) : ℂ) =
        (∑ a : ZMod D, χ⁻¹ a * ((n + 1 : ℕ) : ℂ)) +
          ∑ a : ZMod D, ∑ m ∈ Finset.Icc 1 n, χ⁻¹ a * (((n + 1 - m : ℕ) : ℂ) *
            (e ((m : ZMod D) * a) + e (-(m : ZMod D) * a))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [norm_sq_sum_range_stdAddChar n a, mul_add, Finset.mul_sum]
  rw [hstep]
  have hconst : ∑ a : ZMod D, χ⁻¹ a * ((n + 1 : ℕ) : ℂ) = 0 := by
    rw [← Finset.sum_mul, MulChar.sum_eq_zero_of_ne_one hχ_inv_ne, zero_mul]
  rw [hconst, zero_add, Finset.sum_comm, doubleCharSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner :
      ∑ a : ZMod D, χ⁻¹ a * (((n + 1 - m : ℕ) : ℂ) *
          (e ((m : ZMod D) * a) + e (-(m : ZMod D) * a))) =
        ((n + 1 - m : ℕ) : ℂ) *
          ((∑ a : ZMod D, χ⁻¹ a * e ((m : ZMod D) * a)) +
            ∑ a : ZMod D, χ⁻¹ a * e (-(m : ZMod D) * a)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hinner, hgs (m : ZMod D), hgs (-(m : ZMod D)), heven.eval_neg]
  ring

private lemma parseval_sum_erase_zero_stdAddChar {D A : ℕ} [NeZero D] (hAD : A ≤ D) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod D),
        ‖∑ j ∈ Finset.range A, ZMod.stdAddChar ((j : ZMod D) * a)‖ ^ 2 =
      (A : ℝ) * ((D : ℝ) - (A : ℝ)) := by
  let e : AddChar (ZMod D) ℂ := ZMod.stdAddChar
  have he : e.IsPrimitive := ZMod.isPrimitive_stdAddChar D
  have hfull_c :
      ∑ a : ZMod D, ((‖∑ j ∈ Finset.range A, e ((j : ZMod D) * a)‖ ^ 2 : ℝ) : ℂ) =
        (A : ℂ) * (D : ℂ) := by
    have hpt (a : ZMod D) :
        ((‖∑ j ∈ Finset.range A, e ((j : ZMod D) * a)‖ ^ 2 : ℝ) : ℂ) =
          ∑ j ∈ Finset.range A, ∑ k ∈ Finset.range A, e (a * ((j : ZMod D) - (k : ZMod D))) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_stdAddChar, ← AddChar.map_add_eq_mul]; congr 1; ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    calc
      ∑ j ∈ Finset.range A, ∑ a : ZMod D, ∑ k ∈ Finset.range A,
            e (a * ((j : ZMod D) - (k : ZMod D)))
        = ∑ j ∈ Finset.range A, ∑ k ∈ Finset.range A,
            ∑ a : ZMod D, e (a * ((j : ZMod D) - (k : ZMod D))) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j ∈ Finset.range A, ∑ k ∈ Finset.range A, (if j = k then (D : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
            rw [AddChar.sum_mulShift ((j : ZMod D) - (k : ZMod D)) he, ZMod.card]
            have hjlt : j < D := lt_of_lt_of_le (Finset.mem_range.mp hj) hAD
            have hklt : k < D := lt_of_lt_of_le (Finset.mem_range.mp hk) hAD
            have hiff : ((j : ZMod D) - (k : ZMod D) = 0) ↔ j = k := by
              rw [sub_eq_zero]
              refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
              have hv := congrArg ZMod.val h
              rwa [ZMod.val_natCast_of_lt hjlt, ZMod.val_natCast_of_lt hklt] at hv
            simp [hiff]
      _ = ∑ _j ∈ Finset.range A, (D : ℂ) := Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      _ = (A : ℂ) * (D : ℂ) := by simp
  have hfull :
      ∑ a : ZMod D, ‖∑ j ∈ Finset.range A, e ((j : ZMod D) * a)‖ ^ 2 = (A : ℝ) * (D : ℝ) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using hfull_c
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun a : ZMod D ↦ ‖∑ j ∈ Finset.range A, e ((j : ZMod D) * a)‖ ^ 2)
    (Finset.mem_univ (0 : ZMod D))
  have hzero : ‖∑ j ∈ Finset.range A, e ((j : ZMod D) * (0 : ZMod D))‖ ^ 2 = (A : ℝ) ^ 2 := by
    simp [e]
  rw [hzero, hfull] at hsplit
  linarith

private lemma two_mul_sqrt_mul_norm_doubleCharSum_le {D : ℕ} (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hχ : χ.IsPrimitive) (heven : χ.Even)
    {m : ℕ} (hm : m < D) :
    2 * Real.sqrt D * ‖doubleCharSum χ m‖ ≤
      ((m + 1 : ℕ) : ℝ) * ((D : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
  have : NeZero D := ⟨by omega⟩
  let e : AddChar (ZMod D) ℂ := ZMod.stdAddChar
  have hgs_norm : ‖gaussSum χ⁻¹ e‖ = Real.sqrt D :=
    hχ.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar D)
  calc
    2 * Real.sqrt D * ‖doubleCharSum χ m‖
      = ‖2 * gaussSum χ⁻¹ e * doubleCharSum χ m‖ := by
          rw [norm_mul, norm_mul, hgs_norm]; norm_num
    _ = ‖∑ a ∈ Finset.univ.erase (0 : ZMod D),
          χ⁻¹ a * ((‖∑ j ∈ Finset.range (m + 1), e ((j : ZMod D) * a)‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [fejer_identity_doubleCharSum hD hχ heven m]
    _ ≤ ∑ a ∈ Finset.univ.erase (0 : ZMod D),
          ‖∑ j ∈ Finset.range (m + 1), e ((j : ZMod D) * a)‖ ^ 2 :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
            exact mul_le_of_le_one_left (sq_nonneg _) (χ⁻¹.norm_le_one a)
    _ = ((m + 1 : ℕ) : ℝ) * ((D : ℝ) - ((m + 1 : ℕ) : ℝ)) :=
          parseval_sum_erase_zero_stdAddChar (by omega)

/-- **Hua's linear-growth double-sum bound for primitive even characters.** For any primitive even
Dirichlet character `χ` modulo `D ≥ 2` and every `n : ℕ`,
`‖doubleCharSum χ n‖ ≤ (n + 1) √D / 2`. -/
theorem norm_doubleCharSum_le_of_isPrimitive_even {D : ℕ} (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hχ : χ.IsPrimitive) (heven : χ.Even) (n : ℕ) :
    ‖doubleCharSum χ n‖ ≤ ((n + 1 : ℕ) : ℝ) * Real.sqrt D / 2 := by
  have hper : Function.Periodic (doubleCharSum χ) D := doubleCharSum_add_level hD hχ heven
  let m : ℕ := n % D
  have hm_lt : m < D := Nat.mod_lt n (by omega)
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hD_sq : Real.sqrt D * Real.sqrt D = (D : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg D)
  have hstep : ((m + 1 : ℕ) : ℝ) * ((D : ℝ) - ((m + 1 : ℕ) : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) * (D : ℝ) := by
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.mod_le n D) 1
    have hD_ge : ((m + 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hm_lt
    nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
  rw [← hper.map_mod_nat n]
  refine le_of_mul_le_mul_left ?_ (show 0 < 2 * Real.sqrt D by positivity)
  calc
    2 * Real.sqrt D * ‖doubleCharSum χ m‖
      ≤ ((n + 1 : ℕ) : ℝ) * (D : ℝ) :=
        (two_mul_sqrt_mul_norm_doubleCharSum_le hD hχ heven hm_lt).trans hstep
    _ = 2 * Real.sqrt D * (((n + 1 : ℕ) : ℝ) * Real.sqrt D / 2) := by
        nth_rw 1 [← hD_sq]; ring

/-- **Hua's uniform double-sum bound for primitive even characters.** For any primitive even
Dirichlet character `χ` modulo `D ≥ 2` and every `n : ℕ`,
`‖doubleCharSum χ n‖ ≤ D √D / 8`. -/
theorem norm_doubleCharSum_le_level_mul_sqrt_div_eight {D : ℕ} (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hχ : χ.IsPrimitive) (heven : χ.Even) (n : ℕ) :
    ‖doubleCharSum χ n‖ ≤ (D : ℝ) * Real.sqrt D / 8 := by
  have hper : Function.Periodic (doubleCharSum χ) D := doubleCharSum_add_level hD hχ heven
  let m : ℕ := n % D
  have hm_lt : m < D := Nat.mod_lt n (by omega)
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hD_sq : Real.sqrt D * Real.sqrt D = (D : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg D)
  have hamgm : ((m + 1 : ℕ) : ℝ) * ((D : ℝ) - ((m + 1 : ℕ) : ℝ)) ≤ (D : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((D : ℝ) - 2 * ((m + 1 : ℕ) : ℝ))]
  rw [← hper.map_mod_nat n]
  refine le_of_mul_le_mul_left ?_ (show 0 < 2 * Real.sqrt D by positivity)
  calc
    2 * Real.sqrt D * ‖doubleCharSum χ m‖
      ≤ (D : ℝ) ^ 2 / 4 :=
        (two_mul_sqrt_mul_norm_doubleCharSum_le hD hχ heven hm_lt).trans hamgm
    _ = 2 * Real.sqrt D * ((D : ℝ) * Real.sqrt D / 8) := by
        have h1 : (D : ℝ) ^ 2 = (D : ℝ) * (Real.sqrt D * Real.sqrt D) := by rw [hD_sq, sq]
        rw [h1]; ring

end DirichletCharacter

/-! ### Möbius lifting to general positive nonsquare quadratic discriminants -/

namespace QuadraticOrder

open DirichletCharacter TauCeti.QuadraticOrder

private lemma sum_divisors_ite_dvd_moebius {f : ℕ} (hf : 0 < f) (m : ℕ) :
    ∑ k ∈ f.divisors, (if k ∣ m then (μ k : ℂ) else 0) =
      if Nat.Coprime m f then 1 else 0 := by
  have hgcd_pos : 0 < Nat.gcd m f := Nat.gcd_pos_of_pos_right m hf
  have hfilter : f.divisors.filter (fun k ↦ k ∣ m) = (Nat.gcd m f).divisors := by
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨hkf, _⟩, hkm⟩ ↦ ⟨⟨hkm, hkf⟩, hgcd_pos.ne'⟩,
      fun ⟨⟨hkm, hkf⟩, _⟩ ↦ ⟨⟨hkf, hf.ne'⟩, hkm⟩⟩
  rw [← Finset.sum_filter, hfilter]
  have hz : ∑ k ∈ (Nat.gcd m f).divisors, (μ k : ℤ) = if Nat.gcd m f = 1 then 1 else 0 := by
    have hmul := congrArg (fun g : ArithmeticFunction ℤ ↦ g (Nat.gcd m f))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmul
    exact hmul
  have hc : ∑ k ∈ (Nat.gcd m f).divisors, (μ k : ℂ) = if Nat.gcd m f = 1 then 1 else 0 := by
    rw [← Int.cast_sum, hz]; split_ifs <;> simp
  exact hc

private lemma sum_divisors_abs_moebius_le {f : ℕ} (hf : 0 < f) :
    ∑ k ∈ f.divisors, |(μ k : ℝ)| ≤ (f : ℝ) := by
  set P : ℕ := ∏ p ∈ f.primeFactors, p
  have hP : Squarefree P := f.squarefree_prod_primeFactors
  have hPf : P ∣ f := f.prod_primeFactors_dvd
  have hsub : P.divisors ⊆ f.divisors := Nat.divisors_subset_of_dvd hf.ne' hPf
  have hsum_eq : ∑ k ∈ f.divisors, |(μ k : ℝ)| = (P.divisors.card : ℝ) := by
    rw [← Finset.sum_subset hsub]
    · calc
        ∑ k ∈ P.divisors, |(μ k : ℝ)| = ∑ _k ∈ P.divisors, (1 : ℝ) :=
          Finset.sum_congr rfl fun k hk ↦ by
            exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
              (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hk))
        _ = (P.divisors.card : ℝ) := by simp
    · intro k hk hkP
      have hnsq : ¬ Squarefree k := fun hsq ↦ hkP <| Nat.mem_divisors.mpr <| by
        refine ⟨?_, hP.ne_zero⟩
        rw [← Nat.prod_primeFactors_of_squarefree hsq]
        exact Finset.prod_dvd_prod_of_subset _ _ _
          (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hk) hf.ne')
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  have hcard_le : P.divisors.card ≤ P := by
    have hzeta := ArithmeticFunction.isMultiplicative_zeta.prodPrimeFactors_one_add_of_squarefree hP
    have hcard : P.divisors.card = ∏ _p ∈ P.primeFactors, 2 := by
      have h1 : ∑ d ∈ P.divisors, (ArithmeticFunction.zeta : ArithmeticFunction ℕ) d =
          P.divisors.card := by
        calc
          ∑ d ∈ P.divisors, (ArithmeticFunction.zeta : ArithmeticFunction ℕ) d
            = ∑ _d ∈ P.divisors, 1 := Finset.sum_congr rfl fun d hd ↦
                ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne'
          _ = P.divisors.card := by simp
      rw [← h1, ← hzeta]
      exact Finset.prod_congr rfl fun p hp ↦ by
        rw [ArithmeticFunction.zeta_apply_ne (Nat.prime_of_mem_primeFactors hp).ne_zero]
    rw [hcard]
    nth_rw 2 [← Nat.prod_primeFactors_of_squarefree hP]
    exact Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
  rw [hsum_eq]
  exact_mod_cast hcard_le.trans (Nat.le_of_dvd hf hPf)

private lemma sum_Icc_div_mul_eq_doubleCharSum {N : ℕ} (χ : DirichletCharacter ℂ N)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    let q := (n + 1) / k
    let r := (n + 1) % k
    ∑ j ∈ Finset.Icc 1 (n / k), ((n + 1 - k * j : ℕ) : ℂ) * χ j =
      ((k - r : ℕ) : ℂ) * doubleCharSum χ (q - 1) + (r : ℂ) * doubleCharSum χ q := by
  intro q r
  have hdiv : k * q + r = n + 1 := Nat.div_add_mod (n + 1) k
  have hr_lt : r < k := Nat.mod_lt (n + 1) hk
  rcases eq_or_ne r 0 with hr0 | hr0
  · have hq_pos : 1 ≤ q := by
      rcases eq_or_ne q 0 with hq0 | hq0
      · rw [hq0, hr0, mul_zero, add_zero] at hdiv; omega
      · exact Nat.one_le_iff_ne_zero.mpr hq0
    have hnk : n / k = q - 1 := by
      have hk_step : k * (q - 1) + k = k * q := by rw [← mul_add_one, Nat.sub_add_cancel hq_pos]
      have hn : n = k * (q - 1) + (k - 1) := by omega
      rw [hn, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
    rw [hnk, hr0, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero, doubleCharSum_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoeff : n + 1 - k * j = k * (q - 1 + 1 - j) := by
      rw [← hdiv, hr0, add_zero, Nat.sub_add_cancel hq_pos, ← Nat.mul_sub]
    rw [hcoeff, Nat.cast_mul, mul_assoc]
  · have hnk : n / k = q := by
      have hn : n = k * q + (r - 1) := by omega
      rw [hn, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
    rw [hnk]
    rcases eq_or_ne q 0 with hq0 | hq0
    · simp [hq0]
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      rw [doubleCharSum_def, doubleCharSum_def, Finset.mul_sum, Finset.mul_sum]
      conv_lhs => rw [← Nat.sub_add_cancel hq1, Finset.sum_Icc_succ_top (by omega)]
      conv_rhs => arg 2; rw [← Nat.sub_add_cancel hq1, Finset.sum_Icc_succ_top (by omega)]
      rw [Nat.sub_add_cancel hq1, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Icc] at hj
        have hnat : (k - r) * (q - j) + r * (q + 1 - j) = n + 1 - k * j := by
          have hjq : j ≤ q := by omega
          zify [hr_lt.le, hjq, show j ≤ q + 1 by omega, show k * j ≤ n + 1 by nlinarith]
          have hdiv_z : (k : ℤ) * (q : ℤ) + (r : ℤ) = (n : ℤ) + 1 := by exact_mod_cast hdiv
          linarith
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add,
          hnat]
      · rw [show n + 1 - k * q = r by omega, show q + 1 - q = 1 by omega, Nat.cast_one, one_mul]

private lemma five_le_of_pos_discr_not_isSquare {Δ : ℤ} (hpos : 0 < Δ)
    (hΔ : Δ % 4 = 0 ∨ Δ % 4 = 1) (hns : ¬ IsSquare Δ) : 5 ≤ Δ := by
  by_contra hlt
  have h1 : Δ ≠ 1 := fun h ↦ hns (h ▸ ⟨1, by decide⟩)
  have h4 : Δ ≠ 4 := fun h ↦ hns (h ▸ ⟨2, by decide⟩)
  rcases hΔ with h | h <;> omega

private lemma kroneckerChar_eq_ite_coprime {Δ D : ℤ} {f : ℕ}
    (hpos : 0 < Δ) (hΔ : Δ % 4 = 0 ∨ Δ % 4 = 1)
    (hD : D.IsFundamentalDiscr) (hf : 0 < f) (hdecomp : Δ = (f : ℤ) ^ 2 * D) (m : ℕ) :
    TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne' m =
      if Nat.Coprime m f then
        TauCeti.kroneckerChar ℂ D (hD.emod_four_eq_zero_or_one.imp id id) hD.ne_zero m
      else 0 := by
  have : NeZero Δ.natAbs := ⟨Int.natAbs_ne_zero.mpr hpos.ne'⟩
  have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD.ne_zero⟩
  have hD_mod : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4] := hD.emod_four_eq_zero_or_one
  have hnat : Δ.natAbs = f ^ 2 * D.natAbs := by
    rw [hdecomp, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hdiv : D.natAbs ∣ Δ.natAbs := ⟨f ^ 2, by rw [hnat, mul_comm]⟩
  have hchange :
      DirichletCharacter.changeLevel hdiv (TauCeti.kroneckerChar ℂ D hD_mod hD.ne_zero) =
        TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne' := by
    subst hdecomp
    exact TauCeti.changeLevel_kroneckerChar_sq_mul (R := ℂ) hD_mod hD.ne_zero
      (Nat.cast_ne_zero.mpr hf.ne')
  rw [← hchange]
  split_ifs with hcop_f
  · by_cases hcop_D : Nat.Coprime m D.natAbs
    · have hcop_Δ : Nat.Coprime m Δ.natAbs := by
        rw [hnat]; exact (hcop_f.pow_right 2).mul_right hcop_D
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd'
        (TauCeti.kroneckerChar ℂ D hD_mod hD.ne_zero) hdiv (Nat.isCoprime_iff_coprime.mpr hcop_Δ)
    · have hnu_D : ¬ IsUnit (m : ZMod D.natAbs) := by rwa [ZMod.isUnit_iff_coprime]
      have hnu_Δ : ¬ IsUnit (m : ZMod Δ.natAbs) := by
        rw [ZMod.isUnit_iff_coprime]; exact fun h ↦ hcop_D (h.of_dvd_right hdiv)
      rw [MulChar.map_nonunit _ hnu_Δ, MulChar.map_nonunit _ hnu_D]
  · have hnu_Δ : ¬ IsUnit (m : ZMod Δ.natAbs) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun h ↦ hcop_f (h.of_dvd_right ⟨f * D.natAbs, by rw [hnat]; ring⟩)
    exact MulChar.map_nonunit _ hnu_Δ

private lemma norm_doubleCharSum_kroneckerChar_le_of_inner {Δ D : ℤ} {f : ℕ}
    (hpos : 0 < Δ) (hΔ : Δ % 4 = 0 ∨ Δ % 4 = 1)
    (hD : D.IsFundamentalDiscr) (hf : 0 < f) (hdecomp : Δ = (f : ℤ) ^ 2 * D)
    {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hinner : ∀ k ∈ f.divisors,
      ‖∑ j ∈ Finset.Icc 1 (n / k), ((n + 1 - k * j : ℕ) : ℂ) *
        TauCeti.kroneckerChar ℂ D (hD.emod_four_eq_zero_or_one.imp id id) hD.ne_zero j‖ ≤ B) :
    ‖doubleCharSum (TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne') n‖ ≤ (f : ℝ) * B := by
  let χD := TauCeti.kroneckerChar ℂ D (hD.emod_four_eq_zero_or_one.imp id id) hD.ne_zero
  have hsum :
      doubleCharSum (TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne') n =
        ∑ k ∈ f.divisors, (μ k : ℂ) * χD k *
          ∑ j ∈ Finset.Icc 1 (n / k), ((n + 1 - k * j : ℕ) : ℂ) * χD j := by
    rw [doubleCharSum_def]
    have hrewrite :
        ∑ m ∈ Finset.Icc 1 n, ((n + 1 - m : ℕ) : ℂ) * TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne' m =
          ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ f.divisors,
            if k ∣ m then (μ k : ℂ) * (((n + 1 - m : ℕ) : ℂ) * χD m) else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [kroneckerChar_eq_ite_coprime hpos hΔ hD hf hdecomp m]
      have hmul :
          (∑ k ∈ f.divisors, if k ∣ m then (μ k : ℂ) else 0) * (((n + 1 - m : ℕ) : ℂ) * χD m) =
            ((n + 1 - m : ℕ) : ℂ) * if Nat.Coprime m f then χD m else 0 := by
        rw [sum_divisors_ite_dvd_moebius hf m]; split_ifs <;> ring
      rw [← hmul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine (Finset.sum_nbij (fun j ↦ k * j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦
      Nat.eq_of_mul_eq_mul_left hk_pos h) (fun m hm ↦ ?_) (fun j _ ↦ ?_)).symm
    · simp only [Finset.mem_Icc] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by nlinarith, (Nat.le_div_iff_mul_le hk_pos).mp hj.2 |> fun h ↦ by linarith⟩,
        dvd_mul_right k j⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hmn⟩, ⟨j, rfl⟩⟩ := hm
      have hj1 : 1 ≤ j := by
        by_contra hj0; have : j = 0 := by omega
        simp [this] at hm1
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
        ⟨hj1, (Nat.le_div_iff_mul_le hk_pos).mpr (by linarith)⟩), rfl⟩
    · rw [Nat.cast_mul, map_mul]; ring
  rw [hsum]
  calc
    ‖∑ k ∈ f.divisors, (μ k : ℂ) * χD k *
        ∑ j ∈ Finset.Icc 1 (n / k), ((n + 1 - k * j : ℕ) : ℂ) * χD j‖
      ≤ ∑ k ∈ f.divisors, |(μ k : ℝ)| * B := (norm_sum_le _ _).trans <|
          Finset.sum_le_sum fun k hk ↦ by
            rw [norm_mul, norm_mul, Complex.norm_intCast]
            have h1 : ‖χD k‖ ≤ 1 := χD.norm_le_one k
            have h2 := hinner k hk
            calc
              |(μ k : ℝ)| * ‖χD k‖ *
                  ‖∑ j ∈ Finset.Icc 1 (n / k), ((n + 1 - k * j : ℕ) : ℂ) * χD j‖
                ≤ |(μ k : ℝ)| * 1 * B := by gcongr
              _ = |(μ k : ℝ)| * B := by ring
    _ = (∑ k ∈ f.divisors, |(μ k : ℝ)|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (f : ℝ) * B := by gcongr; exact sum_divisors_abs_moebius_le hf

private lemma fundamental_part_props {Δ : ℤ} (hpos : 0 < Δ)
    (hΔ : Δ % 4 = 0 ∨ Δ % 4 = 1) (hns : ¬ IsSquare Δ) :
    let D := Δ.fundamentalDiscrPart
    let f := Δ.conductorPart
    ∃ (hD : D.IsFundamentalDiscr),
      0 < f ∧ Δ = (f : ℤ) ^ 2 * D ∧ 0 < D ∧ 2 ≤ D.natAbs ∧
        (TauCeti.kroneckerChar ℂ D (hD.emod_four_eq_zero_or_one.imp id id) hD.ne_zero).IsPrimitive ∧
        (TauCeti.kroneckerChar ℂ D (hD.emod_four_eq_zero_or_one.imp id id) hD.ne_zero).Even := by
  intro D f
  have hD : D.IsFundamentalDiscr := Int.isFundamentalDiscr_fundamentalDiscrPart hpos.ne'
  have hf : 0 < f := Int.conductorPart_pos hΔ hpos.ne'
  have hdecomp : Δ = (f : ℤ) ^ 2 * D := Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hΔ hpos.ne'
  have hDpos : 0 < D := by
    have hf2 : (0 : ℤ) < (f : ℤ) ^ 2 := pow_pos (by exact_mod_cast hf) 2
    nlinarith
  have hDns : ¬ IsSquare D := fun ⟨k, hk⟩ ↦ hns ⟨(f : ℤ) * k, by rw [hdecomp, hk]; ring⟩
  have hD5 : 5 ≤ D := five_le_of_pos_discr_not_isSquare hDpos hD.emod_four_eq_zero_or_one hDns
  have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD.ne_zero⟩
  have hD_mod : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4] := hD.emod_four_eq_zero_or_one.imp id id
  have hchar_eq :
      TauCeti.kroneckerChar ℂ D hD_mod hD.ne_zero =
        (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD).ringHomComp
          (Int.castRingHom ℂ) := by
    refine MulChar.ext' fun x ↦ ?_
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    rw [MulChar.ringHomComp_apply, Int.coe_castRingHom, TauCeti.kroneckerChar_intCast,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast]
  refine ⟨hD, hf, hdecomp, hDpos, by omega, ?_, ?_⟩
  · rw [hchar_eq]
    exact (DirichletCharacter.isPrimitive_ringHomComp_iff _ (Int.castRingHom ℂ)
      Int.cast_injective).mpr (TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantChar hD)
  · rw [DirichletCharacter.Even, TauCeti.kroneckerChar_neg_one, Int.sign_eq_one_of_pos hDpos,
      Int.cast_one]

/-- **Hua's double-sum bound for arbitrary positive nonsquare quadratic discriminants.**
For every positive nonsquare discriminant `Δ ≡ 0, 1 (mod 4)` and every `n : ℕ`,
`‖doubleCharSum (kroneckerChar ℂ Δ) n‖ ≤ (n + 1) √Δ / 2`. -/
theorem norm_doubleCharSum_kroneckerChar_le {Δ : ℤ} (hpos : 0 < Δ)
    (hΔ : Δ % 4 = 0 ∨ Δ % 4 = 1) (hns : ¬ IsSquare Δ) (n : ℕ) :
    ‖doubleCharSum (TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne') n‖ ≤
      ((n + 1 : ℕ) : ℝ) * Real.sqrt (Δ : ℝ) / 2 := by
  obtain ⟨hD, hf, hdecomp, hDpos, hD2, hprim, heven⟩ := fundamental_part_props hpos hΔ hns
  let D := Δ.fundamentalDiscrPart
  let f := Δ.conductorPart
  let χD := TauCeti.kroneckerChar ℂ D (hD.emod_four_eq_zero_or_one.imp id id) hD.ne_zero
  have hsqrt_D : (D.natAbs : ℝ) = (D : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hDpos.le]
  have hsqrt_eq : (f : ℝ) * Real.sqrt (D.natAbs : ℝ) = Real.sqrt (Δ : ℝ) := by
    rw [hsqrt_D, show (Δ : ℝ) = (f : ℝ) ^ 2 * (D : ℝ) by exact_mod_cast hdecomp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg f)]
  have hbound := norm_doubleCharSum_kroneckerChar_le_of_inner hpos hΔ hD hf hdecomp
    (B := ((n + 1 : ℕ) : ℝ) * Real.sqrt (D.natAbs : ℝ) / 2) (by positivity) fun k hk ↦ by
      have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
      rw [sum_Icc_div_mul_eq_doubleCharSum χD hk_pos n]
      set q := (n + 1) / k
      set r := (n + 1) % k
      have hdiv : k * q + r = n + 1 := Nat.div_add_mod (n + 1) k
      have hr_lt : r < k := Nat.mod_lt (n + 1) hk_pos
      rcases eq_or_ne q 0 with hq0 | hq0
      · simp only [hq0, Nat.zero_sub, doubleCharSum_zero, mul_zero, add_zero, norm_zero]
        positivity
      · have h1 := norm_doubleCharSum_le_of_isPrimitive_even hD2 hprim heven (q - 1)
        have h2 := norm_doubleCharSum_le_of_isPrimitive_even hD2 hprim heven q
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hq0)] at h1
        have hlin :
            ((k - r : ℕ) : ℝ) * (q : ℝ) + (r : ℝ) * ((q + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
          have hnat : (k - r) * q + r * (q + 1) = n + 1 := by
            zify [hr_lt.le]
            have hdiv_z : (k : ℤ) * (q : ℤ) + (r : ℤ) = (n : ℤ) + 1 := by exact_mod_cast hdiv
            linarith
          exact_mod_cast hnat
        calc
          ‖((k - r : ℕ) : ℂ) * doubleCharSum χD (q - 1) + (r : ℂ) * doubleCharSum χD q‖
            ≤ ((k - r : ℕ) : ℝ) * ‖doubleCharSum χD (q - 1)‖ +
                (r : ℝ) * ‖doubleCharSum χD q‖ :=
                (norm_add_le _ _).trans_eq (by simp only [norm_mul, Complex.norm_natCast])
          _ ≤ ((k - r : ℕ) : ℝ) * ((q : ℝ) * Real.sqrt (D.natAbs : ℝ) / 2) +
                (r : ℝ) * (((q + 1 : ℕ) : ℝ) * Real.sqrt (D.natAbs : ℝ) / 2) := by gcongr
          _ = (((k - r : ℕ) : ℝ) * (q : ℝ) + (r : ℝ) * ((q + 1 : ℕ) : ℝ)) *
                Real.sqrt (D.natAbs : ℝ) / 2 := by ring
          _ = ((n + 1 : ℕ) : ℝ) * Real.sqrt (D.natAbs : ℝ) / 2 := by rw [hlin]
  calc
    ‖doubleCharSum (TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne') n‖
      ≤ (f : ℝ) * (((n + 1 : ℕ) : ℝ) * Real.sqrt (D.natAbs : ℝ) / 2) := hbound
    _ = ((n + 1 : ℕ) : ℝ) * Real.sqrt (Δ : ℝ) / 2 := by rw [← hsqrt_eq]; ring

/-- Uniform boundedness of `doubleCharSum` for the Kronecker character of any positive nonsquare
quadratic discriminant `Δ ≡ 0, 1 (mod 4)`. -/
theorem exists_norm_doubleCharSum_kroneckerChar_le {Δ : ℤ} (hpos : 0 < Δ)
    (hΔ : Δ % 4 = 0 ∨ Δ % 4 = 1) (hns : ¬ IsSquare Δ) :
    ∃ C : ℝ, ∀ n : ℕ, ‖doubleCharSum (TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne') n‖ ≤ C := by
  obtain ⟨hD, hf, hdecomp, _, hD2, hprim, heven⟩ := fundamental_part_props hpos hΔ hns
  let D := Δ.fundamentalDiscrPart
  let f := Δ.conductorPart
  let χD := TauCeti.kroneckerChar ℂ D (hD.emod_four_eq_zero_or_one.imp id id) hD.ne_zero
  set C₀ : ℝ := (D.natAbs : ℝ) * Real.sqrt (D.natAbs : ℝ) / 8
  refine ⟨(f : ℝ) * ((f : ℝ) * C₀), fun n ↦
    norm_doubleCharSum_kroneckerChar_le_of_inner hpos hΔ hD hf hdecomp (by positivity)
      fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
  have hk_le : (k : ℝ) ≤ (f : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hf (Nat.dvd_of_mem_divisors hk)
  rw [sum_Icc_div_mul_eq_doubleCharSum χD hk_pos n]
  set q := (n + 1) / k
  set r := (n + 1) % k
  have hr_lt : r < k := Nat.mod_lt (n + 1) hk_pos
  have h1 := norm_doubleCharSum_le_level_mul_sqrt_div_eight hD2 hprim heven (q - 1)
  have h2 := norm_doubleCharSum_le_level_mul_sqrt_div_eight hD2 hprim heven q
  have hkr : ((k - r : ℕ) : ℝ) + (r : ℝ) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr_lt.le
  calc
    ‖((k - r : ℕ) : ℂ) * doubleCharSum χD (q - 1) + (r : ℂ) * doubleCharSum χD q‖
      ≤ ((k - r : ℕ) : ℝ) * ‖doubleCharSum χD (q - 1)‖ + (r : ℝ) * ‖doubleCharSum χD q‖ :=
          (norm_add_le _ _).trans_eq (by simp only [norm_mul, Complex.norm_natCast])
    _ ≤ ((k - r : ℕ) : ℝ) * C₀ + (r : ℝ) * C₀ := by gcongr
    _ = (k : ℝ) * C₀ := by rw [← add_mul, hkr]
    _ ≤ (f : ℝ) * C₀ := by gcongr

/-! ### Double Abel summation and Hua's bound on `L(1, χ_Δ)` -/

private lemma kroneckerChar_ne_one_of_decomp {Δ D : ℤ} {f : ℕ} [NeZero Δ.natAbs]
    (hpos : 0 < Δ) (hΔ : Δ % 4 = 0 ∨ Δ % 4 = 1) (hD : D.IsFundamentalDiscr) (hf : 0 < f)
    (hdecomp : Δ = (f : ℤ) ^ 2 * D) (hD2 : 2 ≤ D.natAbs)
    (hprim : (TauCeti.kroneckerChar ℂ D
      (hD.emod_four_eq_zero_or_one.imp id id) hD.ne_zero).IsPrimitive) :
    TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne' ≠ 1 := by
  have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD.ne_zero⟩
  subst hdecomp
  intro h1
  have hcond := TauCeti.conductor_kroneckerChar_sq_mul (R := ℂ)
    (hD.emod_four_eq_zero_or_one.imp id id) hD.ne_zero (Nat.cast_ne_zero.mpr hf.ne')
  rw [h1, DirichletCharacter.conductor_one,
    (DirichletCharacter.isPrimitive_def _).mp hprim] at hcond
  omega

private lemma hasSum_LFunction_one_first_abel {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    HasSum (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 (n + 1), χ k) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)))
      (χ.LFunction 1) := by
  have hL : χ.LFunction 1 =
      ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(2 : ℂ)) := by
    simpa [one_add_one_eq_two] using χ.LFunction_eq_mul_integral hχ (s := 1) (by simp)
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, χ k) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) :=
    Asymptotics.isBigO_iff.mpr ⟨N, Filter.Eventually.of_forall fun n ↦ by
      simpa using χ.norm_sum_Icc_le_level hχ n⟩
  have hint_Ioi :
      MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(2 : ℂ))) (Set.Ioi 1) := by
    simpa [one_add_one_eq_two] using
      TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO (fun k ↦ χ k) hO (s := 1) (by simp)
  have hint_Ici :
      MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(2 : ℂ))) (Set.Ici 1) :=
    hint_Ioi.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
  let s : ℕ → Set ℝ := fun n ↦ Set.Ico ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)
  have hunion : (⋃ n : ℕ, s n) = Set.Ici (1 : ℝ) := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici, s]
    refine ⟨fun ⟨n, h1, _⟩ ↦ ?_, fun ht ↦ ?_⟩
    · have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
    · have hfl : 1 ≤ ⌊t⌋₊ := Nat.floor_pos.mpr ht
      refine ⟨⌊t⌋₊ - 1, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hfl]; exact Nat.floor_le (by linarith)
      · rw [show ⌊t⌋₊ - 1 + 2 = ⌊t⌋₊ + 1 by omega, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one t
  have hdisj : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
    simp only [Set.mem_Ico, s] at hti htj
    have hle : ((i + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show i + 2 ≤ j + 1 by omega)
    linarith
  have hhas := MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) hdisj
    (hunion.symm ▸ hint_Ici)
  rw [hunion, MeasureTheory.integral_Ici_eq_integral_Ioi, ← hL] at hhas
  refine hhas.congr_fun fun n ↦ ?_
  have heqOn :
      Set.EqOn (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(2 : ℂ)))
        (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 (n + 1), χ k) * (t : ℂ) ^ (-(2 : ℂ))) (s n) := by
    intro t ht
    simp only [Set.mem_Ico, s] at ht
    have ht_nn : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht.1
    have ht_lt : t < ((n + 1 : ℕ) : ℝ) + 1 := by
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      linarith [ht.2]
    have hfl : ⌊t⌋₊ = n + 1 := (Nat.floor_eq_iff ht_nn).mpr ⟨ht.1, ht_lt⟩
    dsimp only
    rw [hfl]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico heqOn,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by exact_mod_cast (show n + 1 ≤ n + 2 by omega))]
  have h0not : (0 : ℝ) ∉ Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast (show n + 1 ≤ n + 2 by omega)), Set.mem_Icc]
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    intro h; linarith
  rw [integral_cpow (Or.inr ⟨by norm_num, h0not⟩),
    show (-(2 : ℂ)) + 1 = (-1 : ℂ) by norm_num, Complex.cpow_neg_one, Complex.cpow_neg_one]
  have hne1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hne2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  push_cast
  field_simp [hne1, hne2]
  ring

private lemma tendsto_inv_add_nat_zero (c : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ 1 / ((n + c : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  have h := tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat c))
  simpa only [Function.comp_def, one_div] using h

/-- **Hua's double Abel summation identity for `L(1, χ_Δ)`.** For every positive nonsquare
quadratic discriminant `Δ ≡ 0, 1 (mod 4)`,
`L(1, χ_Δ) = ∑' n : ℕ, 2 * doubleCharSum χ_Δ (n + 1) / ((n + 1)(n + 2)(n + 3))`. -/
theorem hasSum_LFunction_kroneckerChar_one_doubleCharSum {Δ : ℤ} [NeZero Δ.natAbs]
    (hpos : 0 < Δ) (hΔ : Δ % 4 = 0 ∨ Δ % 4 = 1) (hns : ¬ IsSquare Δ) :
    HasSum (fun n : ℕ ↦
        2 * doubleCharSum (TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne') (n + 1) /
          (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * ((n + 3 : ℕ) : ℂ)))
      (DirichletCharacter.LFunction (TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne') 1) := by
  let χ := TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne'
  obtain ⟨hD, hf, hdecomp, _, hD2, hprim, _⟩ := fundamental_part_props hpos hΔ hns
  have hχ_ne : χ ≠ 1 := kroneckerChar_ne_one_of_decomp hpos hΔ hD hf hdecomp hD2 hprim
  obtain ⟨C, hC⟩ := exists_norm_doubleCharSum_kroneckerChar_le hpos hΔ hns
  have hC_nn : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hfirst := hasSum_LFunction_one_first_abel hχ_ne
  let a : ℕ → ℂ := fun n ↦ 1 / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ))
  have ha_diff (n : ℕ) :
      a n - a (n + 1) = 2 / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * ((n + 3 : ℕ) : ℂ)) := by
    have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    have h3 : ((n : ℂ) + 3) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 2)
    have h12 : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
    have h22 : ((n + 2 : ℕ) : ℂ) = (n : ℂ) + 2 := by push_cast; ring
    have h32 : ((n + 3 : ℕ) : ℂ) = (n : ℂ) + 3 := by push_cast; ring
    simp only [a, show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
      h12, h22, h32]
    field_simp [h1, h2, h3]
    ring
  have hpart (N : ℕ) :
      ∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) * a n =
        (∑ n ∈ Finset.range N, doubleCharSum χ (n + 1) * (a n - a (n + 1))) +
          doubleCharSum χ N * a N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
        show ∑ k ∈ Finset.Icc 1 (N + 1), χ k = doubleCharSum χ (N + 1) - doubleCharSum χ N by
          rw [doubleCharSum_succ]; ring]
      ring
  have hbdry : Filter.Tendsto (fun N : ℕ ↦ doubleCharSum χ N * a N) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hC_tend : Filter.Tendsto (fun N : ℕ ↦ C / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [mul_one_div, mul_zero] using
        (tendsto_const_nhds (x := C)).mul (tendsto_inv_add_nat_zero 1)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hC_tend
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hN2 : (1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 2 by omega)
    rw [norm_mul, show a N = 1 / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ)) from rfl,
      norm_div, norm_one, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    calc
      ‖doubleCharSum χ N‖ * (1 / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)))
        ≤ C * (1 / (((N + 1 : ℕ) : ℝ) * 1)) := by gcongr; exact hC N
      _ = C / ((N + 1 : ℕ) : ℝ) := by ring
  have htend_second :
      Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          2 * doubleCharSum χ (n + 1) /
            (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * ((n + 3 : ℕ) : ℂ)))
        Filter.atTop (nhds (χ.LFunction 1)) := by
    have hfirst_tend :
        Filter.Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) * a n)
          Filter.atTop (nhds (χ.LFunction 1)) := by
      simpa only [a, mul_one_div] using hfirst.tendsto_sum_nat
    have hsub := hfirst_tend.sub hbdry
    rw [sub_zero] at hsub
    refine hsub.congr fun N ↦ ?_
    rw [hpart N, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [ha_diff n]; ring
  have htel_summable :
      Summable (fun n : ℕ ↦ (2 * C) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) := by
    have htel : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart_tel (N : ℕ) :
            ∑ n ∈ Finset.range N, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) =
              1 - 1 / ((N + 1 : ℕ) : ℝ) := by
          have h := Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) N
          simpa only [show ∀ n : ℕ, n + 1 + 1 = n + 2 by omega, zero_add, Nat.cast_one,
            div_one] using h
        simp_rw [hpart_tel]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_add_nat_zero 1)
      · intro n
        have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show n + 1 ≤ n + 2 by omega)
        linarith [one_div_le_one_div_of_le h1 h2]
    exact (htel.mul_left (2 * C)).summable
  have hnorm_summable :
      Summable (fun n : ℕ ↦
        ‖2 * doubleCharSum χ (n + 1) /
          (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * ((n + 3 : ℕ) : ℂ))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htel_summable
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
    have h3 : (1 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 3 by omega)
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_natCast, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
      show (2 * C) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) =
        2 * C / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) by push_cast; field_simp; ring]
    calc
      2 * ‖doubleCharSum χ (n + 1)‖ /
          (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ))
        ≤ 2 * C / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * 1) := by gcongr; exact hC (n + 1)
      _ = 2 * C / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by ring
  exact (hasSum_iff_tendsto_nat_of_summable_norm hnorm_summable).mpr htend_second

private lemma one_div_le_log_sub_log_pred {k : ℕ} (hk : 2 ≤ k) :
    1 / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
  rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hval : ((k : ℝ) - 1) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by field_simp [hk_pos.ne']; ring
  rw [hcast] at hlog ⊢
  linarith

private lemma hasSum_inv_sub_add_two {A : ℕ} (hA : 1 ≤ A) :
    HasSum (fun k : ℕ ↦ 1 / ((k + A : ℕ) : ℝ) - 1 / ((k + A + 2 : ℕ) : ℝ))
      (1 / (A : ℝ) + 1 / ((A + 1 : ℕ) : ℝ)) := by
  let H : ℕ → ℝ := fun k ↦ 1 / ((k + A : ℕ) : ℝ) + 1 / ((k + A + 1 : ℕ) : ℝ)
  have hnonneg (k : ℕ) : 0 ≤ 1 / ((k + A : ℕ) : ℝ) - 1 / ((k + A + 2 : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < ((k + A : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : ((k + A : ℕ) : ℝ) ≤ ((k + A + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show k + A ≤ k + A + 2 by omega)
    linarith [one_div_le_one_div_of_le h1 h2]
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart (N : ℕ) :
      ∑ k ∈ Finset.range N, (1 / ((k + A : ℕ) : ℝ) - 1 / ((k + A + 2 : ℕ) : ℝ)) = H 0 - H N := by
    have hstep (k : ℕ) :
        1 / ((k + A : ℕ) : ℝ) - 1 / ((k + A + 2 : ℕ) : ℝ) = H k - H (k + 1) := by
      simp only [H, show k + 1 + A = k + A + 1 by omega]; ring
    simp_rw [hstep]
    exact Finset.sum_range_sub' H N
  simp_rw [hpart]
  have hH_zero : Filter.Tendsto H Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k + A + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [add_assoc] using tendsto_inv_add_nat_zero (A + 1)
    simpa only [H, add_zero] using (tendsto_inv_add_nat_zero A).add h2
  have hH0 : H 0 = 1 / (A : ℝ) + 1 / ((A + 1 : ℕ) : ℝ) := by simp [H]
  rw [← hH0]
  simpa using (tendsto_const_nhds (x := H 0)).sub hH_zero

/-- **Hua's upper bound on `L(1, χ_Δ)`.** For every positive nonsquare quadratic discriminant
`Δ ≡ 0, 1 (mod 4)`,
`‖DirichletCharacter.LFunction (TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne') 1‖ < log Δ / 2 + 1`. -/
theorem norm_LFunction_kroneckerChar_one_lt {Δ : ℤ} [NeZero Δ.natAbs]
    (hpos : 0 < Δ) (hΔ : Δ % 4 = 0 ∨ Δ % 4 = 1) (hns : ¬ IsSquare Δ) :
    ‖DirichletCharacter.LFunction (TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne') 1‖ <
      Real.log (Δ : ℝ) / 2 + 1 := by
  let χ := TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne'
  let g : ℕ → ℂ := fun n ↦
    2 * doubleCharSum χ (n + 1) /
      (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * ((n + 3 : ℕ) : ℂ))
  have hhas : HasSum g (χ.LFunction 1) :=
    hasSum_LFunction_kroneckerChar_one_doubleCharSum hpos hΔ hns
  have hΔ5 : 5 ≤ Δ := five_le_of_pos_discr_not_isSquare hpos hΔ hns
  have hΔ_pos_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hpos
  have hsqrt_pos : 0 < Real.sqrt (Δ : ℝ) := Real.sqrt_pos.mpr hΔ_pos_r
  have htwo_lt_sqrt : (2 : ℝ) < Real.sqrt (Δ : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (show (4 : ℤ) < Δ by omega))
  let A : ℕ := Nat.ceil (Real.sqrt (Δ : ℝ))
  have hsqrt_le_A : Real.sqrt (Δ : ℝ) ≤ (A : ℝ) := Nat.le_ceil _
  have hA_lt : (A : ℝ) < Real.sqrt (Δ : ℝ) + 1 := Nat.ceil_lt_add_one hsqrt_pos.le
  have hA3 : 3 ≤ A := by
    have h2lt : (2 : ℝ) < (A : ℝ) := lt_of_lt_of_le htwo_lt_sqrt hsqrt_le_A
    exact Nat.succ_le_of_lt (by exact_mod_cast h2lt)
  have htail_hasSum :=
    (hasSum_inv_sub_add_two (by omega : 1 ≤ A)).mul_left (Real.sqrt (Δ : ℝ) / 2)
  have htail_le (k : ℕ) :
      ‖g (k + (A - 1))‖ ≤
        (Real.sqrt (Δ : ℝ) / 2) * (1 / ((k + A : ℕ) : ℝ) - 1 / ((k + A + 2 : ℕ) : ℝ)) := by
    let m : ℕ := k + A
    have hhua := norm_doubleCharSum_kroneckerChar_le hpos hΔ hns m
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [g, show k + (A - 1) + 1 = m by omega, show k + (A - 1) + 2 = m + 1 by omega,
      show k + (A - 1) + 3 = m + 2 by omega, norm_div, norm_mul, Complex.norm_natCast,
      show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    calc
      2 * ‖doubleCharSum χ m‖ / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
        ≤ 2 * (((m + 1 : ℕ) : ℝ) * Real.sqrt (Δ : ℝ) / 2) /
            ((m : ℝ) * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by gcongr
      _ = (Real.sqrt (Δ : ℝ) / 2) * (1 / (m : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
  have htail_summable : Summable (fun k : ℕ ↦ ‖g (k + (A - 1))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_le htail_hasSum.summable
  have hnorm_summable : Summable (fun n : ℕ ↦ ‖g n‖) :=
    (summable_nat_add_iff (A - 1)).mp htail_summable
  have hhead_lt : ∑ n ∈ Finset.range (A - 1), ‖g n‖ < Real.log (Δ : ℝ) / 2 := by
    have hstep (n : ℕ) : ‖g n‖ ≤ Real.log ((n + 3 : ℕ) : ℝ) - Real.log ((n + 2 : ℕ) : ℝ) := by
      have htriv := norm_doubleCharSum_le_mul_succ_div_two χ (n + 1)
      have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
      have h3 : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (n + 2))
      have hdiv_le : ‖g n‖ ≤ 1 / ((n + 3 : ℕ) : ℝ) := by
        simp only [g, norm_div, norm_mul, Complex.norm_natCast,
          show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
        calc
          2 * ‖doubleCharSum χ (n + 1)‖ /
              (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ))
            ≤ 2 * ((((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) / 2) /
                (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ)) := by gcongr
          _ = 1 / ((n + 3 : ℕ) : ℝ) := by push_cast; field_simp; ring
      exact hdiv_le.trans (by
        simpa [show n + 3 - 1 = n + 2 by omega] using
          one_div_le_log_sub_log_pred (k := n + 3) (by omega))
    have htel :
        ∑ n ∈ Finset.range (A - 1),
            (Real.log ((n + 3 : ℕ) : ℝ) - Real.log ((n + 2 : ℕ) : ℝ)) =
          Real.log (((A + 1 : ℕ) : ℝ) / 2) := by
      have h1 := Finset.sum_range_sub (fun n : ℕ ↦ Real.log ((n + 2 : ℕ) : ℝ)) (A - 1)
      simp only [show ∀ n : ℕ, n + 1 + 2 = n + 3 by omega, zero_add,
        show A - 1 + 2 = A + 1 by omega] at h1
      rw [h1, Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (by norm_num)]
      norm_num
    calc
      ∑ n ∈ Finset.range (A - 1), ‖g n‖
        ≤ Real.log (((A + 1 : ℕ) : ℝ) / 2) :=
          (Finset.sum_le_sum fun n _ ↦ hstep n).trans_eq htel
      _ < Real.log (Real.sqrt (Δ : ℝ)) :=
          Real.log_lt_log (by positivity) (by push_cast; linarith)
      _ = Real.log (Δ : ℝ) / 2 := Real.log_sqrt hΔ_pos_r.le
  have htail_lt : ∑' k : ℕ, ‖g (k + (A - 1))‖ < 1 := by
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_lt : 1 / ((A + 1 : ℕ) : ℝ) < 1 / (A : ℝ) :=
      one_div_lt_one_div_of_lt hA_pos (by exact_mod_cast (by omega : A < A + 1))
    calc
      ∑' k : ℕ, ‖g (k + (A - 1))‖
        ≤ (Real.sqrt (Δ : ℝ) / 2) * (1 / (A : ℝ) + 1 / ((A + 1 : ℕ) : ℝ)) :=
          (htail_summable.tsum_le_tsum htail_le htail_hasSum.summable).trans_eq htail_hasSum.tsum_eq
      _ < (Real.sqrt (Δ : ℝ) / 2) * (1 / (A : ℝ) + 1 / (A : ℝ)) := by gcongr
      _ = Real.sqrt (Δ : ℝ) / (A : ℝ) := by ring
      _ ≤ 1 := (div_le_one hA_pos).mpr hsqrt_le_A
  calc
    ‖χ.LFunction 1‖ = ‖∑' n : ℕ, g n‖ := by rw [hhas.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖g n‖ := norm_tsum_le_tsum_norm hnorm_summable
    _ = (∑ n ∈ Finset.range (A - 1), ‖g n‖) + ∑' k : ℕ, ‖g (k + (A - 1))‖ :=
        (hnorm_summable.sum_add_tsum_nat_add (A - 1)).symm
    _ < Real.log (Δ : ℝ) / 2 + 1 := add_lt_add hhead_lt htail_lt

/-- Real-part form of Hua's upper bound on `L(1, χ_Δ)`. -/
theorem re_LFunction_kroneckerChar_one_lt {Δ : ℤ} [NeZero Δ.natAbs]
    (hpos : 0 < Δ) (hΔ : Δ % 4 = 0 ∨ Δ % 4 = 1) (hns : ¬ IsSquare Δ) :
    (DirichletCharacter.LFunction (TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne') 1).re <
      Real.log (Δ : ℝ) / 2 + 1 :=
  (Complex.re_le_norm _).trans_lt (norm_LFunction_kroneckerChar_one_lt hpos hΔ hns)

/-! ### Hua's upper bound on the fundamental Pell unit -/

/-- **Hua's upper bound on the fundamental positive-norm Pell unit.** For every positive nonsquare
quadratic discriminant `Δ ≡ 0, 1 (mod 4)`,
`Real.log (fundamentalPellUnit Δ) < √Δ (log Δ / 2 + 1)`. -/
theorem log_fundamentalPellUnit_lt_hua {Δ : ℤ} (hpos : 0 < Δ)
    (hΔ : Δ % 4 = 0 ∨ Δ % 4 = 1) (hns : ¬ IsSquare Δ) :
    Real.log (fundamentalPellUnit Δ) < Real.sqrt (Δ : ℝ) * (Real.log (Δ : ℝ) / 2 + 1) := by
  have : NeZero Δ.natAbs := ⟨Int.natAbs_ne_zero.mpr hpos.ne'⟩
  have : Fact (¬ IsSquare Δ) := ⟨hns⟩
  have hcard_pos :
      1 ≤ Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ)
        (TauCeti.BinaryQuadraticForm.primitiveForms Δ)) := by
    rw [Nat.card_congr (TauCeti.BinaryQuadraticForm.properClassEquivNarrowPic Δ hΔ hpos)]
    exact Nat.card_pos
  have hcard_ge : (1 : ℝ) ≤
      (Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ)
        (TauCeti.BinaryQuadraticForm.primitiveForms Δ)) : ℝ) := by exact_mod_cast hcard_pos
  have hlog_pos : 0 < Real.log (fundamentalPellUnit Δ) := log_fundamentalPellUnit_pos hpos hns
  have hsqrt_pos : 0 < Real.sqrt (Δ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
  have hnorm_eq :
      (Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ)
          (TauCeti.BinaryQuadraticForm.primitiveForms Δ)) : ℝ) *
        Real.log (fundamentalPellUnit Δ) =
      Real.sqrt (Δ : ℝ) *
        ‖DirichletCharacter.LFunction (TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne') 1‖ := by
    have hnorm := congrArg norm
      (narrowClassNumber_mul_log_fundamentalPellUnit_eq_kroneckerChar hpos hΔ hns)
    simp only [norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg hsqrt_pos.le] at hnorm
    exact hnorm
  calc
    Real.log (fundamentalPellUnit Δ)
      = 1 * Real.log (fundamentalPellUnit Δ) := (one_mul _).symm
    _ ≤ (Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ)
            (TauCeti.BinaryQuadraticForm.primitiveForms Δ)) : ℝ) *
          Real.log (fundamentalPellUnit Δ) := by gcongr
    _ = Real.sqrt (Δ : ℝ) *
          ‖DirichletCharacter.LFunction (TauCeti.kroneckerChar ℂ Δ hΔ hpos.ne') 1‖ := hnorm_eq
    _ < Real.sqrt (Δ : ℝ) * (Real.log (Δ : ℝ) / 2 + 1) := by
        gcongr; exact norm_LFunction_kroneckerChar_one_lt hpos hΔ hns

/-! ### Concrete benchmarks for quadratic discriminants -/

/-- Concrete benchmark of Hua's bound at fundamental discriminant `Δ = 5`:
`log ((3 + √5) / 2) < √5 (log 5 / 2 + 1)`. -/
theorem log_fundamentalPellUnit_five_lt_hua :
    Real.log ((3 + Real.sqrt 5) / 2) < Real.sqrt 5 * (Real.log 5 / 2 + 1) := by
  have hns : ¬ IsSquare (5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by decide)).not_isSquare
  simpa only [fundamentalPellUnit_five, Int.cast_ofNat] using
    log_fundamentalPellUnit_lt_hua (Δ := 5) (by decide) (Or.inr rfl) hns

/-- Concrete benchmark of Hua's bound at non-fundamental discriminant `Δ = 20 = 2² · 5`:
`log (9 + 4 √5) < √20 (log 20 / 2 + 1)`. -/
theorem log_fundamentalPellUnit_twenty_lt_hua :
    Real.log (9 + 4 * Real.sqrt 5) < Real.sqrt 20 * (Real.log 20 / 2 + 1) := by
  have hns : ¬ IsSquare (20 : ℤ) := fun ⟨k, hk⟩ ↦
    (by decide : ∀ a : ZMod 3, a * a ≠ 20) (k : ZMod 3)
      (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) hk.symm)
  simpa only [fundamentalPellUnit_twenty, Int.cast_ofNat] using
    log_fundamentalPellUnit_lt_hua (Δ := 20) (by decide) (Or.inl rfl) hns

end QuadraticOrder

/-! ### Specialization to classical Pell's equation `x² - d y² = 1` -/

namespace Pell.IsFundamental

private lemma not_isSquare_four_mul {d : ℤ} (hns : ¬ IsSquare d) : ¬ IsSquare (4 * d) := by
  rintro ⟨k, hk⟩
  have h2k : (2 : ℤ) ∣ k :=
    Int.prime_two.dvd_or_dvd ⟨2 * d, by linarith⟩ |>.elim id id
  obtain ⟨m, rfl⟩ := h2k
  exact hns ⟨m, by linarith⟩

private lemma sqrt_four_mul_int (d : ℤ) :
    Real.sqrt ((4 * d : ℤ) : ℝ) = 2 * Real.sqrt (d : ℝ) := by
  push_cast
  rw [Real.sqrt_mul (by norm_num), show Real.sqrt (4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- For the fundamental solution `a` to Pell's equation `x² - d y² = 1`, the fundamental
positive-norm Pell unit of discriminant `4 * d` equals `a.x + a.y * √d`. -/
theorem fundamentalPellUnit_four_mul_eq {d : ℤ} {a : Pell.Solution₁ d}
    (ha : Pell.IsFundamental a) :
    TauCeti.QuadraticOrder.fundamentalPellUnit (4 * d) =
      (a.x : ℝ) + (a.y : ℝ) * Real.sqrt (d : ℝ) := by
  have hd_pos : 0 < d := ha.d_pos
  have h4d_pos : 0 < 4 * d := by omega
  have h4d_ns : ¬ IsSquare (4 * d) := not_isSquare_four_mul ha.d_nonsquare
  have hle :
      (a.x : ℝ) + (a.y : ℝ) * Real.sqrt (d : ℝ) ≤
        TauCeti.QuadraticOrder.fundamentalPellUnit (4 * d) := by
    let t₀ := TauCeti.QuadraticOrder.fundamentalPellT (4 * d)
    let u₀ := TauCeti.QuadraticOrder.fundamentalPellU (4 * d)
    have hsol0 := TauCeti.QuadraticOrder.fundamentalPellT_sq_sub_mul_sq h4d_pos h4d_ns
    have ht2 : 2 < t₀ := TauCeti.QuadraticOrder.two_lt_fundamentalPellT h4d_pos h4d_ns
    have hu0 : 0 < u₀ := TauCeti.QuadraticOrder.fundamentalPellU_pos h4d_pos h4d_ns
    have h2t : (2 : ℤ) ∣ (t₀ : ℤ) :=
      Int.prime_two.dvd_or_dvd ⟨2 + 2 * d * (u₀ : ℤ) ^ 2, by linear_combination hsol0⟩
        |>.elim id id
    obtain ⟨x₀, hx₀⟩ := h2t
    have hsol_b : x₀ ^ 2 - d * (u₀ : ℤ) ^ 2 = 1 := by
      have h4 : 4 * (x₀ ^ 2 - d * (u₀ : ℤ) ^ 2) = 4 := by
        linear_combination hsol0 - (t₀ + 2 * x₀) * hx₀
      omega
    let b : Pell.Solution₁ d := Pell.Solution₁.mk x₀ (u₀ : ℤ) hsol_b
    have hbx : 1 < b.x := by simp only [b, Pell.Solution₁.x_mk]; omega
    have hby : 0 < b.y := by simp only [b, Pell.Solution₁.y_mk]; exact_mod_cast hu0
    have hax_le : (a.x : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast ha.x_le_x hbx
    have hay_le : (a.y : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast ha.y_le_y hbx hby
    have ht₀_r : (t₀ : ℝ) = 2 * (x₀ : ℝ) := by exact_mod_cast hx₀
    rw [TauCeti.QuadraticOrder.fundamentalPellUnit_def]
    change (a.x : ℝ) + (a.y : ℝ) * Real.sqrt (d : ℝ) ≤
      ((t₀ : ℝ) + (u₀ : ℝ) * Real.sqrt ((4 * d : ℤ) : ℝ)) / 2
    rw [ht₀_r, sqrt_four_mul_int]
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hge :
      TauCeti.QuadraticOrder.fundamentalPellUnit (4 * d) ≤
        (a.x : ℝ) + (a.y : ℝ) * Real.sqrt (d : ℝ) := by
    have hsol4 : (2 * a.x) ^ 2 - (4 * d) * a.y ^ 2 = 4 := by linear_combination 4 * a.prop
    obtain ⟨k, ⟨hk1, hk_eq⟩, _⟩ :=
      TauCeti.QuadraticOrder.posPellFour_eq_pow_fundamentalPellUnit h4d_pos h4d_ns
        (by linarith [ha.x_pos]) ha.2.1 hsol4
    have hε1 : 1 < TauCeti.QuadraticOrder.fundamentalPellUnit (4 * d) :=
      TauCeti.QuadraticOrder.one_lt_fundamentalPellUnit h4d_pos h4d_ns
    have hpow_eq : (a.x : ℝ) + (a.y : ℝ) * Real.sqrt (d : ℝ) =
        TauCeti.QuadraticOrder.fundamentalPellUnit (4 * d) ^ k := by
      rw [← hk_eq, sqrt_four_mul_int]; push_cast; ring
    rw [hpow_eq]
    simpa only [pow_one] using pow_le_pow_right₀ hε1.le hk1
  exact le_antisymm hge hle

/-- **Hua's logarithmic upper bound for Pell's equation.** If `a` is the fundamental solution of
`x² - d y² = 1`, then `log (a.x + a.y √d) < √d (log (4 d) + 2)`. -/
theorem log_unit_lt_hua {d : ℤ} {a : Pell.Solution₁ d} (ha : Pell.IsFundamental a) :
    Real.log ((a.x : ℝ) + (a.y : ℝ) * Real.sqrt (d : ℝ)) <
      Real.sqrt (d : ℝ) * (Real.log (4 * (d : ℝ)) + 2) := by
  have hd_pos : 0 < d := ha.d_pos
  have hbound := QuadraticOrder.log_fundamentalPellUnit_lt_hua (by omega : 0 < 4 * d)
    (Or.inl (Int.mul_emod_right 4 d)) (not_isSquare_four_mul ha.d_nonsquare)
  rw [ha.fundamentalPellUnit_four_mul_eq, sqrt_four_mul_int] at hbound
  push_cast at hbound
  linarith

/-- **Hua's exponential upper bound on the `x`-coordinate of the fundamental Pell solution.**
If `a` is the fundamental solution of `x² - d y² = 1`, then `a.x < (4 * e² * d) ^ √d`. -/
theorem x_lt_hua {d : ℤ} {a : Pell.Solution₁ d} (ha : Pell.IsFundamental a) :
    (a.x : ℝ) < (4 * Real.exp 2 * (d : ℝ)) ^ Real.sqrt (d : ℝ) := by
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast ha.d_pos
  have hx_pos : (0 : ℝ) < (a.x : ℝ) := by exact_mod_cast ha.x_pos
  have hy_pos : (0 : ℝ) < (a.y : ℝ) := by exact_mod_cast ha.2.1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos_r
  have hx_lt_unit : (a.x : ℝ) < (a.x : ℝ) + (a.y : ℝ) * Real.sqrt (d : ℝ) := by nlinarith
  have hbase_pos : 0 < 4 * Real.exp 2 * (d : ℝ) := by positivity
  have hlog_rhs :
      Real.log ((4 * Real.exp 2 * (d : ℝ)) ^ Real.sqrt (d : ℝ)) =
        Real.sqrt (d : ℝ) * (Real.log (4 * (d : ℝ)) + 2) := by
    rw [Real.log_rpow hbase_pos,
      show 4 * Real.exp 2 * (d : ℝ) = (4 * (d : ℝ)) * Real.exp 2 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 2).ne', Real.log_exp]
  have hlog_lt :
      Real.log (a.x : ℝ) < Real.log ((4 * Real.exp 2 * (d : ℝ)) ^ Real.sqrt (d : ℝ)) := by
    rw [hlog_rhs]
    exact (Real.log_lt_log hx_pos hx_lt_unit).trans ha.log_unit_lt_hua
  rw [← Real.exp_log hx_pos, ← Real.exp_log (Real.rpow_pos_of_pos hbase_pos _)]
  exact Real.exp_lt_exp.mpr hlog_lt

/-! ### Concrete Pell benchmark at `d = 2` -/

/-- `(3, 2)` is the fundamental solution to `x² - 2 y² = 1`. -/
theorem isFundamental_mk_three_two :
    Pell.IsFundamental (Pell.Solution₁.mk 3 2 (by decide : (3 : ℤ) ^ 2 - 2 * 2 ^ 2 = 1)) := by
  refine ⟨by decide, by decide, fun {b} hbx ↦ ?_⟩
  simp only [Pell.Solution₁.x_mk]
  by_contra hlt
  have hbx2 : b.x = 2 := by omega
  have hprop := b.prop
  rw [hbx2] at hprop
  omega

/-- Concrete benchmark of Hua's Pell bound at `d = 2`, `(3, 2)`:
`3 < (4 e² · 2)^{√2}`. -/
theorem pell_two_x_lt_hua :
    (3 : ℝ) < (4 * Real.exp 2 * (2 : ℝ)) ^ Real.sqrt (2 : ℝ) := by
  simpa using isFundamental_mk_three_two.x_lt_hua

end Pell.IsFundamental
