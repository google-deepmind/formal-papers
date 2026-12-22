/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Gabber–Galil Spectral Gap and Iterated Permutation Operators

This module formalizes the 8-permutation Margulis–Gabber–Galil family on `(ZMod m)^2` for every
modulus $m \ge 1$, proves the explicit discrete Fourier spectral bound
$\|M|_{\mathbf{1}^\perp}\| \le \frac{199}{25} < 8$, and extends it to $t$-fold iterated
permutation families of degree $8^t$ with operator norm at most $(199/200)^t \cdot 8^t$ on
mean-zero vectors.

## Main declarations

* `SimpleGraph.ggPerm`, `SimpleGraph.ggInv`: the 8 Margulis–Gabber–Galil permutations on
  `ZMod m × ZMod m` paired under inversion.
* `SimpleGraph.ggOp`: the symmetric 8-regular linear operator on `ZMod m × ZMod m → ℂ`.
* `SimpleGraph.ggOp_inner_abs_le`, `SimpleGraph.ggOp_norm_sq_le`: mean-zero quadratic-form and
  $L^2$-contraction bounds `‖ggOp m f‖₂^2 ≤ (199 / 25)^2 * ‖f‖₂^2`.
* `SimpleGraph.ggPowPerm`, `SimpleGraph.ggPowInv`, `SimpleGraph.ggPowOp`: $t$-fold iterated
  permutation family on `Fin t → Fin 8` (of cardinality `8 ^ t`) closed under inversion, with
  `SimpleGraph.ggPowOp_norm_sq_le`.
* `SimpleGraph.ggOp_witness_mod_five`: concrete non-vacuity and spectral-gap witness on
  `ZMod 5 × ZMod 5`.

## References

* Ruoxu Cen, Jason Li, Danupon Nanongkai, Debmalya Panigrahi, Thatchaphol Saranurak, *Minimum
  Cuts in Directed Graphs via $\sqrt{n}$ Max-Flows*, arXiv:2104.07898 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset Complex
open scoped Matrix

namespace SimpleGraph

/-! ### 1. The 8 Margulis–Gabber–Galil Permutations -/

section Permutations

variable (m : ℕ)

/-- The 8 Margulis–Gabber–Galil permutations on `ZMod m × ZMod m`, paired under inversion by
`SimpleGraph.ggInv`. -/
def ggPerm : Fin 8 → Equiv.Perm (ZMod m × ZMod m)
  | ⟨0, _⟩ =>
      { toFun := fun p ↦ (p.1 + 2 * p.2, p.2)
        invFun := fun p ↦ (p.1 - 2 * p.2, p.2)
        left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
        right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp }
  | ⟨1, _⟩ =>
      { toFun := fun p ↦ (p.1 - 2 * p.2, p.2)
        invFun := fun p ↦ (p.1 + 2 * p.2, p.2)
        left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
        right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp }
  | ⟨2, _⟩ =>
      { toFun := fun p ↦ (p.1 + 2 * p.2 + 1, p.2)
        invFun := fun p ↦ (p.1 - 2 * p.2 - 1, p.2)
        left_inv := fun ⟨x, y⟩ ↦ by ext <;> [ring; rfl]
        right_inv := fun ⟨x, y⟩ ↦ by ext <;> [ring; rfl] }
  | ⟨3, _⟩ =>
      { toFun := fun p ↦ (p.1 - 2 * p.2 - 1, p.2)
        invFun := fun p ↦ (p.1 + 2 * p.2 + 1, p.2)
        left_inv := fun ⟨x, y⟩ ↦ by ext <;> [ring; rfl]
        right_inv := fun ⟨x, y⟩ ↦ by ext <;> [ring; rfl] }
  | ⟨4, _⟩ =>
      { toFun := fun p ↦ (p.1, p.2 + 2 * p.1)
        invFun := fun p ↦ (p.1, p.2 - 2 * p.1)
        left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
        right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp }
  | ⟨5, _⟩ =>
      { toFun := fun p ↦ (p.1, p.2 - 2 * p.1)
        invFun := fun p ↦ (p.1, p.2 + 2 * p.1)
        left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
        right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp }
  | ⟨6, _⟩ =>
      { toFun := fun p ↦ (p.1, p.2 + 2 * p.1 + 1)
        invFun := fun p ↦ (p.1, p.2 - 2 * p.1 - 1)
        left_inv := fun ⟨x, y⟩ ↦ by ext <;> [rfl; ring]
        right_inv := fun ⟨x, y⟩ ↦ by ext <;> [rfl; ring] }
  | ⟨7, _⟩ =>
      { toFun := fun p ↦ (p.1, p.2 - 2 * p.1 - 1)
        invFun := fun p ↦ (p.1, p.2 + 2 * p.1 + 1)
        left_inv := fun ⟨x, y⟩ ↦ by ext <;> [rfl; ring]
        right_inv := fun ⟨x, y⟩ ↦ by ext <;> [rfl; ring] }

/-- The pairing involution on `Fin 8` matching each `ggPerm` generator with its inverse. -/
def ggInv : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 3, 2, 5, 4, 7, 6]
  invFun := ![1, 0, 3, 2, 5, 4, 7, 6]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `ggInv` is an involution on `Fin 8`. -/
@[simp, grind =]
theorem ggInv_ggInv (i : Fin 8) : ggInv (ggInv i) = i := by
  fin_cases i <;> rfl

/-- `ggInv` is fixed-point-free on `Fin 8`. -/
theorem ggInv_ne_self (i : Fin 8) : ggInv i ≠ i := by
  fin_cases i <;> decide

/-- `ggPerm m (ggInv i)` is the inverse of `ggPerm m i`. -/
@[simp, grind =]
theorem ggPerm_ggInv (i : Fin 8) : ggPerm m (ggInv i) = (ggPerm m i)⁻¹ := by
  fin_cases i <;> rfl

/-- The Gabber–Galil 8-regular operator on `ZMod m × ZMod m → ℂ`. -/
def ggOp (f : ZMod m × ZMod m → ℂ) (p : ZMod m × ZMod m) : ℂ :=
  ∑ i : Fin 8, f (ggPerm m i p)

/-- Definitional unfolding of `SimpleGraph.ggOp`. -/
lemma ggOp_def (f : ZMod m × ZMod m → ℂ) (p : ZMod m × ZMod m) :
    ggOp m f p = ∑ i : Fin 8, f (ggPerm m i p) := rfl

/-- `ggOp` preserves mean-zero functions when `[NeZero m]`. -/
theorem sum_ggOp_eq_zero [NeZero m] {f : ZMod m × ZMod m → ℂ}
    (hf : ∑ p : ZMod m × ZMod m, f p = 0) :
    ∑ p : ZMod m × ZMod m, ggOp m f p = 0 := by
  simp only [ggOp_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Equiv.sum_comp (ggPerm m i), hf]

end Permutations

/-! ### 2. 2D Discrete Fourier Transform on `ZMod m × ZMod m` -/

section DiscreteFourier

private noncomputable def ggZeta (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / m)

private lemma ggZeta_ne_zero (m : ℕ) : ggZeta m ≠ 0 :=
  Complex.exp_ne_zero _

private lemma ggZeta_pow_int_mod {m : ℕ} [NeZero m] (a : ℤ) :
    (ggZeta m) ^ a = (ggZeta m) ^ (a % (m : ℤ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hm_pow : (ggZeta m) ^ (m : ℤ) = 1 := by
    rw [zpow_natCast, ggZeta, ← exp_natCast_mul]
    have hmul : (m : ℂ) * (2 * Real.pi * Complex.I / m) = 2 * Real.pi * Complex.I := by
      field_simp [hm0]
    rw [hmul, Complex.exp_two_pi_mul_I]
  conv_lhs => rw [← Int.mul_ediv_add_emod a m]
  rw [zpow_add₀ (ggZeta_ne_zero m), zpow_mul, hm_pow, one_zpow, one_mul]

private lemma ggZeta_pow_zmod_mul_add {m : ℕ} [NeZero m] (u v x y : ZMod m) :
    (ggZeta m) ^ ((u.val * x.val + v.val * y.val : ℕ) : ℤ) =
      (ggZeta m) ^ (((u * x + v * y).val : ℤ)) := by
  rw [ggZeta_pow_int_mod]
  conv_rhs => rw [ggZeta_pow_int_mod]
  congr 1
  norm_cast
  have hmod : (u.val * x.val + v.val * y.val) % m = (u * x + v * y).val := by
    rw [ZMod.val_add, ZMod.val_mul, ZMod.val_mul, Nat.add_mod_mod, Nat.mod_add_mod]
  rw [hmod, Nat.mod_eq_of_lt (ZMod.val_lt _)]

private noncomputable def ggDFT (m : ℕ) [NeZero m] (f : ZMod m × ZMod m → ℂ)
    (u v : ZMod m) : ℂ :=
  ∑ p : ZMod m × ZMod m, f p * (ggZeta m) ^ ((u.val * p.1.val + v.val * p.2.val : ℕ) : ℤ)

private lemma ggDFT_zero_zero (m : ℕ) [NeZero m] (f : ZMod m × ZMod m → ℂ) :
    ggDFT m f 0 0 = ∑ p : ZMod m × ZMod m, f p := by
  simp [ggDFT]

private lemma ggDFT_ggOp_add_eq {m : ℕ} [NeZero m] (f : ZMod m × ZMod m → ℂ) (u v : ZMod m) :
    ggDFT m (ggOp m f) u v =
      ∑ i : Fin 8, ggDFT m (fun p ↦ f (ggPerm m i p)) u v := by
  simp only [ggOp_def, ggDFT, Finset.sum_mul]
  exact Finset.sum_comm

private lemma sum_ggZeta_zmod {m : ℕ} [NeZero m] (a : ZMod m) :
    ∑ u : ZMod m, (ggZeta m) ^ ((u.val * a.val : ℕ) : ℤ) = if a = 0 then (m : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [Finset.sum_const, Finset.card_univ, ZMod.card]
  · let e : Fin m ≃ ZMod m :=
      { toFun := fun k ↦ (k : ZMod m)
        invFun := fun u ↦ ⟨u.val, ZMod.val_lt u⟩
        left_inv := fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt)
        right_inv := fun u ↦ ZMod.natCast_zmod_val u }
    rw [← Equiv.sum_comp e]
    have hterm : ∀ k : Fin m,
        (ggZeta m) ^ (((e k).val * a.val : ℕ) : ℤ) =
          ((ggZeta m) ^ (a.val : ℤ)) ^ (k : ℕ) := fun k ↦ by
      have hk : (e k).val = k.val := ZMod.val_natCast_of_lt k.isLt
      rw [hk, Nat.cast_mul, mul_comm, zpow_mul, zpow_natCast]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((ggZeta m) ^ (a.val : ℤ)) ^ k) m]
    have hr1 : (ggZeta m) ^ (a.val : ℤ) ≠ 1 := by
      intro h1
      rw [zpow_natCast, ggZeta, ← exp_natCast_mul, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
      have hlhs : (a.val : ℂ) * (2 * Real.pi * Complex.I / m) =
          (((a.val : ℝ) * (2 * Real.pi / m) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hrhs : (k : ℂ) * (2 * Real.pi * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hlhs, hrhs] at hk
      have hre : (a.val : ℝ) * (2 * Real.pi / m) = (k : ℝ) * (2 * Real.pi) := by
        simpa using congrArg Complex.im hk
      have ha_eq : (a.val : ℝ) = (k : ℝ) * m := by
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        field_simp [hm_pos.ne', hpi.ne'] at hre ⊢
        linarith
      have haint : (a.val : ℤ) = k * (m : ℤ) := by exact_mod_cast ha_eq
      have hlt : a.val < m := ZMod.val_lt a
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt0 | hgt0
        · have : k * (m : ℤ) ≤ -1 * (m : ℤ) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg m)
          omega
        · have : 1 * (m : ℤ) ≤ k * (m : ℤ) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg m)
          omega
      subst hk0
      simp only [zero_mul, Int.natCast_eq_zero] at haint
      exact ha ((ZMod.val_eq_zero a).mp haint)
    rw [geom_sum_eq hr1]
    have hm_pow : ((ggZeta m) ^ (a.val : ℤ)) ^ m = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zpow_natCast, ggZeta,
        ← exp_natCast_mul]
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      have hmul : (m : ℂ) * (2 * Real.pi * Complex.I / m) = 2 * Real.pi * Complex.I := by
        field_simp [hm0]
      rw [hmul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hm_pow, sub_self, zero_div]

private lemma ggZeta_star_pow {m : ℕ} (k : ℤ) :
    star ((ggZeta m) ^ k) = (ggZeta m) ^ (-k) := by
  have hunit : star (ggZeta m) = (ggZeta m)⁻¹ := by
    rw [ggZeta, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I / m) =
        -(2 * Real.pi * Complex.I / m) := by
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
      ring
    rw [hconj]
  rw [Complex.star_def, map_zpow₀, ← Complex.star_def, hunit, inv_zpow, zpow_neg]

private lemma ggZeta_conj_pow {m : ℕ} (k : ℤ) :
    starRingEnd ℂ ((ggZeta m) ^ k) = (ggZeta m) ^ (-k) :=
  ggZeta_star_pow k

private lemma plancherel_ggDFT {m : ℕ} [NeZero m] (f g : ZMod m × ZMod m → ℂ) :
    ∑ u : ZMod m, ∑ v : ZMod m, star (ggDFT m f u v) * ggDFT m g u v =
      (m : ℂ) ^ 2 * ∑ p : ZMod m × ZMod m, star (f p) * g p := by
  simp only [ggDFT, Complex.star_def, map_sum, map_mul, ggZeta_conj_pow]
  simp_rw [← Complex.star_def]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext u
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext p
    arg 2; ext u
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext p
    rw [Finset.sum_comm]
    arg 2; ext q
    rw [Finset.sum_comm]
  have hinner : ∀ p q : ZMod m × ZMod m,
      ∑ v : ZMod m, ∑ u : ZMod m,
        star (f p) * (ggZeta m) ^ (-((u.val * p.1.val + v.val * p.2.val : ℕ) : ℤ)) *
          (g q * (ggZeta m) ^ ((u.val * q.1.val + v.val * q.2.val : ℕ) : ℤ)) =
        if p = q then (m : ℂ) ^ 2 * (star (f p) * g p) else 0 := by
    intro p q
    have hfactor : ∀ u v : ZMod m,
        star (f p) * (ggZeta m) ^ (-((u.val * p.1.val + v.val * p.2.val : ℕ) : ℤ)) *
          (g q * (ggZeta m) ^ ((u.val * q.1.val + v.val * q.2.val : ℕ) : ℤ)) =
          (star (f p) * g q) *
            ((ggZeta m) ^ ((u.val * (q.1 - p.1).val : ℕ) : ℤ) *
              (ggZeta m) ^ ((v.val * (q.2 - p.2).val : ℕ) : ℤ)) := by
      intro u v
      have h1 : (ggZeta m) ^ (-((u.val * p.1.val + v.val * p.2.val : ℕ) : ℤ)) *
          (ggZeta m) ^ ((u.val * q.1.val + v.val * q.2.val : ℕ) : ℤ) =
          (ggZeta m) ^ ((u.val * (q.1 - p.1).val : ℕ) : ℤ) *
            (ggZeta m) ^ ((v.val * (q.2 - p.2).val : ℕ) : ℤ) := by
        rw [← zpow_add₀ (ggZeta_ne_zero m), ← zpow_add₀ (ggZeta_ne_zero m)]
        rw [ggZeta_pow_int_mod]
        conv_rhs => rw [ggZeta_pow_int_mod]
        congr 1
        have hq1 : ((q.1 - p.1).val : ℤ) ≡ (q.1.val : ℤ) - (p.1.val : ℤ) [ZMOD m] := by
          rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp only [ZMod.natCast_zmod_val]
        have hq2 : ((q.2 - p.2).val : ℤ) ≡ (q.2.val : ℤ) - (p.2.val : ℤ) [ZMOD m] := by
          rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp only [ZMod.natCast_zmod_val]
        rw [Int.ModEq] at hq1 hq2
        have hmod1 : (-((u.val * p.1.val + v.val * p.2.val : ℕ) : ℤ) +
            ((u.val * q.1.val + v.val * q.2.val : ℕ) : ℤ)) % (m : ℤ) =
            ((u.val : ℤ) * ((q.1.val : ℤ) - (p.1.val : ℤ)) +
              (v.val : ℤ) * ((q.2.val : ℤ) - (p.2.val : ℤ))) % (m : ℤ) := by
          congr 1; push_cast; ring
        have hmod2 : (((u.val * (q.1 - p.1).val : ℕ) : ℤ) +
            ((v.val * (q.2 - p.2).val : ℕ) : ℤ)) % (m : ℤ) =
            ((u.val : ℤ) * ((q.1.val : ℤ) - (p.1.val : ℤ)) +
              (v.val : ℤ) * ((q.2.val : ℤ) - (p.2.val : ℤ))) % (m : ℤ) := by
          push_cast
          calc ((u.val : ℤ) * ((q.1 - p.1).val : ℤ) + (v.val : ℤ) * ((q.2 - p.2).val : ℤ)) % m
              = ((u.val : ℤ) * (((q.1 - p.1).val : ℤ) % m) +
                  (v.val : ℤ) * (((q.2 - p.2).val : ℤ) % m)) % m := by
                    simp [Int.add_emod, Int.mul_emod]
            _ = ((u.val : ℤ) * (((q.1.val : ℤ) - (p.1.val : ℤ)) % m) +
                  (v.val : ℤ) * (((q.2.val : ℤ) - (p.2.val : ℤ)) % m)) % m := by rw [hq1, hq2]
            _ = ((u.val : ℤ) * ((q.1.val : ℤ) - (p.1.val : ℤ)) +
                  (v.val : ℤ) * ((q.2.val : ℤ) - (p.2.val : ℤ))) % m := by
                    simp [Int.add_emod, Int.mul_emod]
        rw [hmod1, hmod2]
      calc star (f p) * (ggZeta m) ^ (-((u.val * p.1.val + v.val * p.2.val : ℕ) : ℤ)) *
            (g q * (ggZeta m) ^ ((u.val * q.1.val + v.val * q.2.val : ℕ) : ℤ))
          = (star (f p) * g q) *
              ((ggZeta m) ^ (-((u.val * p.1.val + v.val * p.2.val : ℕ) : ℤ)) *
                (ggZeta m) ^ ((u.val * q.1.val + v.val * q.2.val : ℕ) : ℤ)) := by ring
        _ = (star (f p) * g q) *
              ((ggZeta m) ^ ((u.val * (q.1 - p.1).val : ℕ) : ℤ) *
                (ggZeta m) ^ ((v.val * (q.2 - p.2).val : ℕ) : ℤ)) := by rw [h1]
    simp_rw [hfactor, ← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum, sum_ggZeta_zmod, sum_ggZeta_zmod]
    by_cases hpq : p = q
    · subst hpq; simp only [sub_self, ↓reduceIte]; ring
    · have hne : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
        by_contra h
        push Not at h
        exact hpq (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
      rcases hne with h1 | h2
      · simp [hpq, h1]
      · simp [hpq, h2]
  simp_rw [hinner]
  simp

private lemma plancherel_ggDFT_norm_sq {m : ℕ} [NeZero m] (f : ZMod m × ZMod m → ℂ) :
    ∑ u : ZMod m, ∑ v : ZMod m, ‖ggDFT m f u v‖ ^ 2 =
      (m : ℝ) ^ 2 * ∑ p : ZMod m × ZMod m, ‖f p‖ ^ 2 := by
  have h := congrArg Complex.re (plancherel_ggDFT f f)
  have hnorm : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hm_sq : ((m : ℂ) ^ 2).re = (m : ℝ) ^ 2 ∧ ((m : ℂ) ^ 2).im = 0 := by simp [sq]
  simp only [Complex.re_sum, Complex.mul_re, hm_sq.1, hm_sq.2, zero_mul, sub_zero, hnorm] at h
  exact h

private lemma ggDFT_comp_perm {m : ℕ} [NeZero m] (f : ZMod m × ZMod m → ℂ) (i : Fin 8)
    (u v : ZMod m) :
    ggDFT m (fun p ↦ f (ggPerm m i p)) u v =
      match i with
      | ⟨0, _⟩ => ggDFT m f u (v - 2 * u)
      | ⟨1, _⟩ => ggDFT m f u (v + 2 * u)
      | ⟨2, _⟩ => (ggZeta m) ^ (-(u.val : ℤ)) * ggDFT m f u (v - 2 * u)
      | ⟨3, _⟩ => (ggZeta m) ^ (u.val : ℤ) * ggDFT m f u (v + 2 * u)
      | ⟨4, _⟩ => ggDFT m f (u - 2 * v) v
      | ⟨5, _⟩ => ggDFT m f (u + 2 * v) v
      | ⟨6, _⟩ => (ggZeta m) ^ (-(v.val : ℤ)) * ggDFT m f (u - 2 * v) v
      | ⟨7, _⟩ => (ggZeta m) ^ (v.val : ℤ) * ggDFT m f (u + 2 * v) v := by
  have aux : ∀ (i₀ : Fin 8) (c : ℂ) (u' v' : ZMod m),
      (∀ x y : ZMod m,
        c * (ggZeta m) ^ ((u'.val * (ggPerm m i₀ (x, y)).1.val +
          v'.val * (ggPerm m i₀ (x, y)).2.val : ℕ) : ℤ) =
          (ggZeta m) ^ ((u.val * x.val + v.val * y.val : ℕ) : ℤ)) →
      ggDFT m (fun p ↦ f (ggPerm m i₀ p)) u v = c * ggDFT m f u' v' := by
    intro i₀ c u' v' hphase
    rw [ggDFT, ← Equiv.sum_comp (ggPerm m i₀).symm, ggDFT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp := hphase ((ggPerm m i₀).symm p).1 ((ggPerm m i₀).symm p).2
    have hinv : ggPerm m i₀ ((ggPerm m i₀).symm p) = p := (ggPerm m i₀).apply_symm_apply p
    rw [hinv] at hp ⊢
    calc f p * (ggZeta m) ^ ((u.val * ((ggPerm m i₀).symm p).1.val +
            v.val * ((ggPerm m i₀).symm p).2.val : ℕ) : ℤ)
        = f p * (c * (ggZeta m) ^ ((u'.val * p.1.val + v'.val * p.2.val : ℕ) : ℤ)) := by rw [hp]
      _ = c * (f p * (ggZeta m) ^ ((u'.val * p.1.val + v'.val * p.2.val : ℕ) : ℤ)) := by ring
  fin_cases i
  · simpa using aux ⟨0, by decide⟩ 1 u (v - 2 * u) fun x y ↦ by
      rw [one_mul, ggZeta_pow_zmod_mul_add, ggZeta_pow_zmod_mul_add]
      exact congrArg (fun t : ZMod m ↦ (ggZeta m) ^ (t.val : ℤ))
        (by simp only [ggPerm, Equiv.coe_fn_mk]; ring)
  · simpa using aux ⟨1, by decide⟩ 1 u (v + 2 * u) fun x y ↦ by
      rw [one_mul, ggZeta_pow_zmod_mul_add, ggZeta_pow_zmod_mul_add]
      exact congrArg (fun t : ZMod m ↦ (ggZeta m) ^ (t.val : ℤ))
        (by simp only [ggPerm, Equiv.coe_fn_mk]; ring)
  · refine aux ⟨2, by decide⟩ ((ggZeta m) ^ (-(u.val : ℤ))) u (v - 2 * u) fun x y ↦ ?_
    rw [ggZeta_pow_zmod_mul_add, ggZeta_pow_zmod_mul_add,
      ← zpow_add₀ (ggZeta_ne_zero m), ggZeta_pow_int_mod]
    conv_rhs => rw [ggZeta_pow_int_mod]
    congr 1
    change _ ≡ _ [ZMOD m]
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast
    simp only [ggPerm, Equiv.coe_fn_mk, ZMod.natCast_zmod_val]; ring
  · refine aux ⟨3, by decide⟩ ((ggZeta m) ^ (u.val : ℤ)) u (v + 2 * u) fun x y ↦ ?_
    rw [ggZeta_pow_zmod_mul_add, ggZeta_pow_zmod_mul_add,
      ← zpow_add₀ (ggZeta_ne_zero m), ggZeta_pow_int_mod]
    conv_rhs => rw [ggZeta_pow_int_mod]
    congr 1
    change _ ≡ _ [ZMOD m]
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast
    simp only [ggPerm, Equiv.coe_fn_mk, ZMod.natCast_zmod_val]; ring
  · simpa using aux ⟨4, by decide⟩ 1 (u - 2 * v) v fun x y ↦ by
      rw [one_mul, ggZeta_pow_zmod_mul_add, ggZeta_pow_zmod_mul_add]
      exact congrArg (fun t : ZMod m ↦ (ggZeta m) ^ (t.val : ℤ))
        (by simp only [ggPerm, Equiv.coe_fn_mk]; ring)
  · simpa using aux ⟨5, by decide⟩ 1 (u + 2 * v) v fun x y ↦ by
      rw [one_mul, ggZeta_pow_zmod_mul_add, ggZeta_pow_zmod_mul_add]
      exact congrArg (fun t : ZMod m ↦ (ggZeta m) ^ (t.val : ℤ))
        (by simp only [ggPerm, Equiv.coe_fn_mk]; ring)
  · refine aux ⟨6, by decide⟩ ((ggZeta m) ^ (-(v.val : ℤ))) (u - 2 * v) v fun x y ↦ ?_
    rw [ggZeta_pow_zmod_mul_add, ggZeta_pow_zmod_mul_add,
      ← zpow_add₀ (ggZeta_ne_zero m), ggZeta_pow_int_mod]
    conv_rhs => rw [ggZeta_pow_int_mod]
    congr 1
    change _ ≡ _ [ZMOD m]
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast
    simp only [ggPerm, Equiv.coe_fn_mk, ZMod.natCast_zmod_val]; ring
  · refine aux ⟨7, by decide⟩ ((ggZeta m) ^ (v.val : ℤ)) (u + 2 * v) v fun x y ↦ ?_
    rw [ggZeta_pow_zmod_mul_add, ggZeta_pow_zmod_mul_add,
      ← zpow_add₀ (ggZeta_ne_zero m), ggZeta_pow_int_mod]
    conv_rhs => rw [ggZeta_pow_int_mod]
    congr 1
    change _ ≡ _ [ZMOD m]
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast
    simp only [ggPerm, Equiv.coe_fn_mk, ZMod.natCast_zmod_val]; ring

end DiscreteFourier

/-! ### 3. Gabber–Galil Spectral Bound via Balanced-Residue Potential -/

section SpectralBound

private def balRes (m : ℕ) (u : ZMod m) : ℤ :=
  if 2 * u.val ≤ m then (u.val : ℤ) else (u.val : ℤ) - m

private lemma balRes_abs_le {m : ℕ} [NeZero m] (u : ZMod m) :
    2 * |balRes m u| ≤ (m : ℤ) := by
  have hlt : (u.val : ℤ) < m := Int.ofNat_lt.mpr (ZMod.val_lt u)
  have h0 : (0 : ℤ) ≤ u.val := Int.natCast_nonneg _
  dsimp [balRes]
  split_ifs with h
  · rw [abs_of_nonneg h0]; omega
  · rw [abs_of_neg (by omega)]; omega

private lemma balRes_eq_zero_iff {m : ℕ} [NeZero m] (u : ZMod m) :
    balRes m u = 0 ↔ u = 0 := by
  have hlt : (u.val : ℤ) < m := Int.ofNat_lt.mpr (ZMod.val_lt u)
  dsimp [balRes]
  split_ifs with h
  · rw [← ZMod.val_eq_zero]; omega
  · constructor <;> intro hu
    · omega
    · subst hu; simp at h

private lemma balRes_mod_eq {m : ℕ} [NeZero m] (u : ZMod m) :
    ((balRes m u : ℤ) : ZMod m) = u := by
  dsimp [balRes]
  split_ifs <;> simp

private lemma balRes_abs_intCast_eq {m : ℕ} [NeZero m] {z : ℤ} (hz : |z| ≤ (m : ℤ)) :
    |balRes m (z : ZMod m)| = if 2 * |z| ≤ (m : ℤ) then |z| else (m : ℤ) - |z| := by
  have hm_pos : (0 : ℤ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  by_cases hzm : |z| = (m : ℤ)
  · have hz_mod : (z : ZMod m) = 0 := by
      rcases eq_or_eq_neg_of_abs_eq hzm with rfl | rfl <;> simp
    rw [hz_mod]
    have h0 : balRes m 0 = 0 := by simp [balRes]
    rw [h0, abs_zero, hzm]
    split_ifs <;> omega
  · have hz_lt : |z| < (m : ℤ) := lt_of_le_of_ne hz hzm
    by_cases hz0 : 0 ≤ z
    · have htoNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
      have hz_lt' : z < m := lt_of_le_of_lt (le_abs_self z) hz_lt
      have hlt_nat : z.toNat < m := by omega
      have hnat : (z : ZMod m) = (z.toNat : ZMod m) := by
        rw [← Int.cast_natCast, htoNat]
      have hval : ((z : ZMod m).val : ℤ) = z := by
        rw [hnat, ZMod.val_natCast_of_lt hlt_nat, htoNat]
      dsimp [balRes]
      by_cases h1 : 2 * (z : ZMod m).val ≤ m <;> by_cases h2 : 2 * |z| ≤ (m : ℤ) <;>
        simp only [h1, h2, ↓reduceIte]
      · rw [hval]
      · zify at h1; rw [hval] at h1; rw [abs_of_nonneg hz0] at h2; omega
      · zify at h1; rw [hval] at h1; rw [abs_of_nonneg hz0] at h2; omega
      · rw [hval, abs_of_nonneg hz0, abs_of_neg (by rw [abs_of_nonneg hz0] at h2; omega)]; ring
    · have hz_neg_lt : -z < m := lt_of_le_of_lt (neg_le_abs z) hz_lt
      have h1 : ((m + z).toNat : ℤ) = (m : ℤ) + z := Int.toNat_of_nonneg (by omega)
      have hlt_nat : (m + z).toNat < m := by omega
      have hnat : (z : ZMod m) = ((m + z).toNat : ZMod m) := by
        rw [← Int.cast_natCast, h1, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_add]
      have hval : ((z : ZMod m).val : ℤ) = m + z := by
        rw [hnat, ZMod.val_natCast_of_lt hlt_nat, h1]
      dsimp [balRes]
      by_cases h1' : 2 * (z : ZMod m).val ≤ m <;> by_cases h2' : 2 * |z| ≤ (m : ℤ) <;>
        simp only [h1', h2', ↓reduceIte]
      · zify at h1'; rw [hval] at h1'; rw [abs_of_neg (by omega)] at h2'
        rw [hval, abs_of_nonneg (by omega), abs_of_neg (by omega)]; omega
      · rw [hval, abs_of_nonneg (by omega), abs_of_neg (by omega)]; ring
      · rw [hval, show (m : ℤ) + z - m = z by ring]
      · zify at h1'; rw [hval] at h1'; rw [abs_of_neg (by omega)] at h2'; omega

private lemma norm_one_add_ggZeta_pow {m : ℕ} [NeZero m] (u : ZMod m) :
    ‖1 + (ggZeta m) ^ (u.val : ℤ)‖ = 2 * |Real.cos (Real.pi * (balRes m u : ℝ) / m)| := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let θ : ℝ := 2 * Real.pi * (u.val : ℝ) / m
  have hpow : (ggZeta m) ^ (u.val : ℤ) = Complex.exp (θ * Complex.I) := by
    rw [zpow_natCast, ggZeta, ← exp_natCast_mul]
    congr 1; simp only [θ]; push_cast; ring
  have hnorm : ‖1 + Complex.exp (θ * Complex.I)‖ = 2 * |Real.cos (θ / 2)| := by
    have hfac : 1 + Complex.exp (θ * Complex.I) =
        Complex.exp ((θ / 2 : ℝ) * Complex.I) *
          (Complex.exp ((-(θ / 2) : ℝ) * Complex.I) + Complex.exp ((θ / 2 : ℝ) * Complex.I)) := by
      rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
      have h0 : ((θ / 2 : ℝ) : ℂ) * Complex.I + ((-(θ / 2) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      have h1 : ((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I =
          θ * Complex.I := by
        push_cast; ring
      rw [h0, h1, Complex.exp_zero]
    have hcos : Complex.exp ((-(θ / 2) : ℝ) * Complex.I) + Complex.exp ((θ / 2 : ℝ) * Complex.I) =
        ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hcos, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  rw [hpow, hnorm]
  dsimp [balRes]
  split_ifs with h
  · have harg : θ / 2 = Real.pi * ((u.val : ℤ) : ℝ) / m := by
      simp only [θ]; push_cast; ring
    rw [harg]
  · have hsub : θ / 2 = Real.pi * (((u.val : ℤ) - m : ℤ) : ℝ) / m + Real.pi := by
      simp only [θ]; push_cast; field_simp [hm_pos.ne']; ring
    rw [hsub, Real.cos_add_pi, abs_neg]

private lemma norm_one_add_ggZeta_neg_pow {m : ℕ} [NeZero m] (u : ZMod m) :
    ‖1 + (ggZeta m) ^ (-(u.val : ℤ))‖ = 2 * |Real.cos (Real.pi * (balRes m u : ℝ) / m)| := by
  have h : 1 + (ggZeta m) ^ (-(u.val : ℤ)) = star (1 + (ggZeta m) ^ (u.val : ℤ)) := by
    rw [star_add, star_one, ggZeta_star_pow]
  rw [h, norm_star, norm_one_add_ggZeta_pow]

private noncomputable def ggPot (m : ℕ) (p : ZMod m × ZMod m) : ℤ :=
  |balRes m p.1| + |balRes m p.2|

private noncomputable def ggWt (m : ℕ) (p q : ZMod m × ZMod m) : ℝ :=
  if ggPot m q < ggPot m p then 7 / 5
  else if ggPot m p < ggPot m q then 5 / 7
  else 1

private lemma ggWt_pos (m : ℕ) (p q : ZMod m × ZMod m) : 0 < ggWt m p q := by
  dsimp [ggWt]; split_ifs <;> norm_num

private lemma ggWt_mul_symm (m : ℕ) (p q : ZMod m × ZMod m) :
    ggWt m p q * ggWt m q p = 1 := by
  dsimp [ggWt]; split_ifs with h1 h2 h3 <;> try omega
  all_goals norm_num

private lemma two_mul_le_ggWt_sq (m : ℕ) (p q : ZMod m × ZMod m) (a b : ℝ) :
    2 * a * b ≤ ggWt m p q * a ^ 2 + ggWt m q p * b ^ 2 := by
  have hc : 0 < ggWt m p q := ggWt_pos m p q
  have hinv : ggWt m q p = (ggWt m p q)⁻¹ := by
    have hmul := ggWt_mul_symm m p q
    field_simp [hc.ne'] at hmul ⊢; linarith
  rw [hinv]
  have hsq : 0 ≤ (Real.sqrt (ggWt m p q) * a - Real.sqrt (ggWt m p q)⁻¹ * b) ^ 2 := sq_nonneg _
  have hsqrt : Real.sqrt (ggWt m p q) * Real.sqrt (ggWt m p q)⁻¹ = 1 := by
    rw [← Real.sqrt_mul hc.le, mul_inv_cancel₀ hc.ne', Real.sqrt_one]
  have hexp :
      (Real.sqrt (ggWt m p q) * a - Real.sqrt (ggWt m p q)⁻¹ * b) ^ 2 =
        ggWt m p q * a ^ 2 + (ggWt m p q)⁻¹ * b ^ 2 - 2 * a * b := by
    calc (Real.sqrt (ggWt m p q) * a - Real.sqrt (ggWt m p q)⁻¹ * b) ^ 2
        = (Real.sqrt (ggWt m p q)) ^ 2 * a ^ 2 + (Real.sqrt (ggWt m p q)⁻¹) ^ 2 * b ^ 2 -
            2 * (Real.sqrt (ggWt m p q) * Real.sqrt (ggWt m p q)⁻¹) * a * b := by ring
      _ = ggWt m p q * a ^ 2 + (ggWt m p q)⁻¹ * b ^ 2 - 2 * a * b := by
            rw [Real.sq_sqrt hc.le, Real.sq_sqrt (inv_pos.mpr hc).le, hsqrt]; ring
  linarith

private lemma ggWt_le_seven_fifths (m : ℕ) (p q : ZMod m × ZMod m) : ggWt m p q ≤ 7 / 5 := by
  dsimp [ggWt]; split_ifs <;> norm_num

private lemma ggWt_le_one_of_le (m : ℕ) {p q : ZMod m × ZMod m} (h : ggPot m p ≤ ggPot m q) :
    ggWt m p q ≤ 1 := by
  dsimp [ggWt]; split_ifs <;> first | omega | norm_num

private lemma ggWt_eq_five_sevenths_of_lt (m : ℕ) {p q : ZMod m × ZMod m}
    (h : ggPot m p < ggPot m q) :
    ggWt m p q = 5 / 7 := by
  dsimp [ggWt]; split_ifs <;> first | omega | rfl

private lemma ggPot_pair_sum_le {m : ℕ} [NeZero m] (u v : ZMod m) (hne : (u, v) ≠ (0, 0)) :
    2 * |Real.cos (Real.pi * (balRes m u : ℝ) / m)| *
        (ggWt m (u, v) (u, v - 2 * u) + ggWt m (u, v) (u, v + 2 * u)) +
      2 * |Real.cos (Real.pi * (balRes m v : ℝ) / m)| *
        (ggWt m (u, v) (u - 2 * v, v) + ggWt m (u, v) (u + 2 * v, v)) ≤ 199 / 25 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hpot_swap : ∀ u₁ v₁ u₂ v₂ : ZMod m,
      ggWt m (v₁, u₁) (v₂, u₂) = ggWt m (u₁, v₁) (u₂, v₂) := fun u₁ v₁ u₂ v₂ ↦ by
    have hp1 : ggPot m (v₁, u₁) = ggPot m (u₁, v₁) := by dsimp [ggPot]; ring
    have hq1 : ggPot m (v₂, u₂) = ggPot m (u₂, v₂) := by dsimp [ggPot]; ring
    dsimp [ggWt]; rw [hp1, hq1]
  have hsymm : ∀ (u₀ v₀ : ZMod m), (u₀, v₀) ≠ (0, 0) →
      |balRes m u₀| ≤ |balRes m v₀| →
      2 * |Real.cos (Real.pi * (balRes m u₀ : ℝ) / m)| *
          (ggWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) + ggWt m (u₀, v₀) (u₀, v₀ + 2 * u₀)) +
        2 * |Real.cos (Real.pi * (balRes m v₀ : ℝ) / m)| *
          (ggWt m (u₀, v₀) (u₀ - 2 * v₀, v₀) + ggWt m (u₀, v₀) (u₀ + 2 * v₀, v₀)) ≤ 199 / 25 := by
    intro u₀ v₀ hne₀ hle_ab
    set a : ℤ := |balRes m u₀|
    set b : ℤ := |balRes m v₀|
    have ha0 : 0 ≤ a := abs_nonneg _
    have hb_pos : 0 < b := by
      have hv0 : v₀ ≠ 0 := by
        intro hv; subst hv
        have hb0 : b = 0 := by simp [b, balRes]
        have ha_eq : a = 0 := le_antisymm (hle_ab.trans_eq hb0) ha0
        exact hne₀ (Prod.ext ((balRes_eq_zero_iff u₀).mp (abs_eq_zero.mp ha_eq)) rfl)
      exact abs_pos.mpr (mt (balRes_eq_zero_iff v₀).mp hv0)
    have ha_half : 2 * a ≤ m := balRes_abs_le u₀
    have hb_half : 2 * b ≤ m := balRes_abs_le v₀
    have hcos_le1 : ∀ w : ZMod m, |Real.cos (Real.pi * (balRes m w : ℝ) / m)| ≤ 1 :=
      fun _ ↦ Real.abs_cos_le_one _
    have hcos_quarter : ∀ w : ZMod m, (m : ℤ) ≤ 4 * |balRes m w| →
        |Real.cos (Real.pi * (balRes m w : ℝ) / m)| ≤ 1 / Real.sqrt 2 := by
      intro w hw
      have hw_half : 2 * |balRes m w| ≤ m := balRes_abs_le w
      have harg_lo : Real.pi / 4 ≤ Real.pi * (|balRes m w| : ℝ) / m := by
        have hwR : (m : ℝ) ≤ 4 * (|balRes m w| : ℝ) := by exact_mod_cast hw
        rw [le_div_iff₀ hm_pos]; nlinarith [Real.pi_pos]
      have harg_hi : Real.pi * (|balRes m w| : ℝ) / m ≤ Real.pi / 2 := by
        have hwR : 2 * (|balRes m w| : ℝ) ≤ (m : ℝ) := by exact_mod_cast hw_half
        rw [div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]
      have hcos_nonneg : 0 ≤ Real.cos (Real.pi * (|balRes m w| : ℝ) / m) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg_hi⟩
      have hcos_le : Real.cos (Real.pi * (|balRes m w| : ℝ) / m) ≤ Real.cos (Real.pi / 4) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) harg_lo
      have habs_eq : |Real.cos (Real.pi * (balRes m w : ℝ) / m)| =
          Real.cos (Real.pi * (|balRes m w| : ℝ) / m) := by
        rw [← Real.cos_abs (Real.pi * (balRes m w : ℝ) / m)]
        have habs : |Real.pi * (balRes m w : ℝ) / m| = Real.pi * (|balRes m w| : ℝ) / m := by
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos]
        rw [habs, abs_of_nonneg hcos_nonneg]
      have hrt : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
        rw [Real.cos_pi_div_four]
        have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        field_simp [hs]; rw [Real.sq_sqrt (by norm_num)]
      rw [habs_eq, ← hrt]; exact hcos_le
    have hsqrt2_le : Real.sqrt 2 ≤ 142 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hinv_sqrt2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hs]; rw [Real.sq_sqrt (by norm_num)]
    have h1 := ggWt_le_seven_fifths m (u₀, v₀) (u₀, v₀ - 2 * u₀)
    have h2 := ggWt_le_seven_fifths m (u₀, v₀) (u₀, v₀ + 2 * u₀)
    have h3 := ggWt_le_seven_fifths m (u₀, v₀) (u₀ - 2 * v₀, v₀)
    have h4 := ggWt_le_seven_fifths m (u₀, v₀) (u₀ + 2 * v₀, v₀)
    have hca0 : 0 ≤ |Real.cos (Real.pi * (balRes m u₀ : ℝ) / m)| := abs_nonneg _
    have hcb0 : 0 ≤ |Real.cos (Real.pi * (balRes m v₀ : ℝ) / m)| := abs_nonneg _
    have hs_abs_2v : ∀ s : ℤ, s = 1 ∨ s = -1 → |s * (2 * balRes m v₀)| = 2 * b := fun s hs ↦ by
      have h1s : |s| = 1 := by rcases hs with rfl | rfl <;> decide
      rw [abs_mul, h1s, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    have hs_abs_2u : ∀ s : ℤ, s = 1 ∨ s = -1 → |s * (2 * balRes m u₀)| = 2 * a := fun s hs ↦ by
      have h1s : |s| = 1 := by rcases hs with rfl | rfl <;> decide
      rw [abs_mul, h1s, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    by_cases ha_ge : (m : ℤ) ≤ 4 * a
    · have hb_ge : (m : ℤ) ≤ 4 * b := le_trans ha_ge (by omega)
      have hca := (hcos_quarter u₀ ha_ge).trans_eq hinv_sqrt2
      have hcb := (hcos_quarter v₀ hb_ge).trans_eq hinv_sqrt2
      have ha_term : 2 * |Real.cos (Real.pi * (balRes m u₀ : ℝ) / m)| *
          (ggWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) + ggWt m (u₀, v₀) (u₀, v₀ + 2 * u₀)) ≤
          2 * (Real.sqrt 2 / 2) * (7 / 5 + 7 / 5) := by nlinarith
      have hb_term : 2 * |Real.cos (Real.pi * (balRes m v₀ : ℝ) / m)| *
          (ggWt m (u₀, v₀) (u₀ - 2 * v₀, v₀) + ggWt m (u₀, v₀) (u₀ + 2 * v₀, v₀)) ≤
          2 * (Real.sqrt 2 / 2) * (7 / 5 + 7 / 5) := by nlinarith
      linarith
    · push Not at ha_ge
      by_cases ha0' : a = 0
      · have hu0 : u₀ = 0 := (balRes_eq_zero_iff u₀).mp (abs_eq_zero.mp ha0')
        subst hu0
        have hwt_v : ggWt m (0, v₀) (0, v₀ - 2 * 0) + ggWt m (0, v₀) (0, v₀ + 2 * 0) = 2 := by
          simp [ggWt]; norm_num
        have hv_term : 2 * |Real.cos (Real.pi * (balRes m 0 : ℝ) / m)| *
            (ggWt m (0, v₀) (0, v₀ - 2 * 0) + ggWt m (0, v₀) (0, v₀ + 2 * 0)) = 4 := by
          have h0 : balRes m 0 = 0 := by simp [balRes]
          rw [hwt_v, h0]; simp [Real.cos_zero]; norm_num
        by_cases hb_le : 4 * b ≤ m
        · have hb_ge : ∀ s : ℤ, s = 1 ∨ s = -1 →
              |balRes m (0 + (s : ZMod m) * (2 * v₀))| = 2 * b := fun s hs ↦ by
            have hcast : 0 + (s : ZMod m) * (2 * v₀) =
                ((s * (2 * balRes m v₀) : ℤ) : ZMod m) := by
              push_cast; rw [balRes_mod_eq]; ring
            have habs_s := hs_abs_2v s hs
            rw [hcast, balRes_abs_intCast_eq (by omega), habs_s]; split_ifs <;> omega
          have h1s : ggPot m (0, v₀) < ggPot m (0 - 2 * v₀, v₀) := by
            have h := hb_ge (-1) (Or.inr rfl)
            rw [show (0 : ZMod m) + ((-1 : ℤ) : ZMod m) * (2 * v₀) = 0 - 2 * v₀ by
              push_cast; ring] at h
            have h0 : |balRes m 0| = 0 := by simp [balRes]
            dsimp [ggPot]; omega
          have h2s : ggPot m (0, v₀) < ggPot m (0 + 2 * v₀, v₀) := by
            have h := hb_ge 1 (Or.inl rfl)
            rw [show (0 : ZMod m) + ((1 : ℤ) : ZMod m) * (2 * v₀) = 0 + 2 * v₀ by
              push_cast; ring] at h
            have h0 : |balRes m 0| = 0 := by simp [balRes]
            dsimp [ggPot]; omega
          rw [hv_term, ggWt_eq_five_sevenths_of_lt m h1s, ggWt_eq_five_sevenths_of_lt m h2s]
          have hcb := hcos_le1 v₀; nlinarith
        · push Not at hb_le
          have h0 : |balRes m 0| = 0 := by simp [balRes]
          have hu1 : ggWt m (0, v₀) (0 - 2 * v₀, v₀) ≤ 1 := ggWt_le_one_of_le m (by
            dsimp [ggPot]; rw [h0]; linarith [abs_nonneg (balRes m (0 - 2 * v₀))])
          have hu2 : ggWt m (0, v₀) (0 + 2 * v₀, v₀) ≤ 1 := ggWt_le_one_of_le m (by
            dsimp [ggPot]; rw [h0]; linarith [abs_nonneg (balRes m (0 + 2 * v₀))])
          have hcb := (hcos_quarter v₀ hb_le.le).trans_eq hinv_sqrt2
          rw [hv_term]; nlinarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha0')
        by_cases hb_le : 4 * b ≤ m
        · have hv_sum : ggWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) +
              ggWt m (u₀, v₀) (u₀, v₀ + 2 * u₀) ≤ 7 / 5 + 1 := by
            have hnot_both_v : ¬ (ggPot m (u₀, v₀ - 2 * u₀) < ggPot m (u₀, v₀) ∧
                ggPot m (u₀, v₀ + 2 * u₀) < ggPot m (u₀, v₀)) := by
              rintro ⟨hv1, hv2⟩
              dsimp [ggPot] at hv1 hv2
              have hv_le : ∀ s : ℤ, s = 1 ∨ s = -1 →
                  |balRes m (v₀ + (s : ZMod m) * (2 * u₀))| < b →
                  |balRes m v₀ + s * (2 * balRes m u₀)| < b := fun s hs hlt ↦ by
                have hcast : v₀ + (s : ZMod m) * (2 * u₀) =
                    ((balRes m v₀ + s * (2 * balRes m u₀) : ℤ) : ZMod m) := by
                  push_cast; rw [balRes_mod_eq, balRes_mod_eq]
                set z : ℤ := balRes m v₀ + s * (2 * balRes m u₀)
                have h2u := hs_abs_2u s hs
                have hz_hi : |z| ≤ b + 2 * a :=
                  (abs_add_le (balRes m v₀) (s * (2 * balRes m u₀))).trans (by dsimp [b]; omega)
                rw [hcast, balRes_abs_intCast_eq (by omega)] at hlt
                split_ifs at hlt <;> omega
              have hlt1 := hv_le (-1) (Or.inr rfl) (by
                rw [show v₀ + ((-1 : ℤ) : ZMod m) * (2 * u₀) = v₀ - 2 * u₀ by push_cast; ring]
                omega)
              have hlt2 := hv_le 1 (Or.inl rfl) (by
                rw [show v₀ + ((1 : ℤ) : ZMod m) * (2 * u₀) = v₀ + 2 * u₀ by push_cast; ring]
                omega)
              have htri : 2 * b ≤ |balRes m v₀ + (-1) * (2 * balRes m u₀)| +
                  |balRes m v₀ + 1 * (2 * balRes m u₀)| := by
                have hsum : 2 * balRes m v₀ = (balRes m v₀ + (-1) * (2 * balRes m u₀)) +
                    (balRes m v₀ + 1 * (2 * balRes m u₀)) := by ring
                have h2b : |2 * balRes m v₀| = 2 * b := by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
                rw [← h2b, hsum]; exact abs_add_le _ _
              omega
            by_cases hdv1 : ggPot m (u₀, v₀ - 2 * u₀) < ggPot m (u₀, v₀)
            · have hdv2 : ggPot m (u₀, v₀) ≤ ggPot m (u₀, v₀ + 2 * u₀) := by
                by_contra hcon; exact hnot_both_v ⟨hdv1, by omega⟩
              linarith [ggWt_le_one_of_le m hdv2]
            · have hle : ggPot m (u₀, v₀) ≤ ggPot m (u₀, v₀ - 2 * u₀) := by omega
              linarith [ggWt_le_one_of_le m hle]
          by_cases hab_eq : a = b
          · have hb_lt_4 : 4 * b < m := by omega
            have hstep_pair : ∀ x y : ZMod m, |balRes m x| = b → |balRes m y| = b →
                ggWt m (x, y) (x - 2 * y, y) + ggWt m (x, y) (x + 2 * y, y) ≤ 1 + 5 / 7 := by
              intro x y hx hy
              have hchoose : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
                  |balRes m x + s * (2 * balRes m y)| = 3 * b ∧
                  |balRes m x + (-s) * (2 * balRes m y)| = b := by
                rcases eq_or_eq_neg_of_abs_eq hx with hx_p | hx_n <;>
                  rcases eq_or_eq_neg_of_abs_eq hy with hy_p | hy_n
                · refine ⟨1, Or.inl rfl, ?_, ?_⟩
                  · rw [one_mul, hx_p, hy_p, show b + 2 * b = 3 * b by ring, abs_of_pos (by omega)]
                  · rw [neg_one_mul, hx_p, hy_p, show b + -(2 * b) = -b by ring,
                      abs_neg, abs_of_pos hb_pos]
                · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
                  · rw [neg_one_mul, hx_p, hy_n, show b + -(2 * -b) = 3 * b by ring,
                      abs_of_pos (by omega)]
                  · rw [neg_neg, one_mul, hx_p, hy_n, show b + 2 * -b = -b by ring,
                      abs_neg, abs_of_pos hb_pos]
                · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
                  · rw [neg_one_mul, hx_n, hy_p, show -b + -(2 * b) = -(3 * b) by ring,
                      abs_neg, abs_of_pos (by omega)]
                  · rw [neg_neg, one_mul, hx_n, hy_p, show -b + 2 * b = b by ring,
                      abs_of_pos hb_pos]
                · refine ⟨1, Or.inl rfl, ?_, ?_⟩
                  · rw [one_mul, hx_n, hy_n, show -b + 2 * -b = -(3 * b) by ring,
                      abs_neg, abs_of_pos (by omega)]
                  · rw [neg_one_mul, hx_n, hy_n, show -b + -(2 * -b) = b by ring,
                      abs_of_pos hb_pos]
              rcases hchoose with ⟨s, hs, h3b, h1b⟩
              have hcast_s : ∀ s' : ℤ, x + (s' : ZMod m) * (2 * y) =
                  ((balRes m x + s' * (2 * balRes m y) : ℤ) : ZMod m) := fun s' ↦ by
                push_cast; rw [balRes_mod_eq, balRes_mod_eq]
              have hgt_s : ggPot m (x, y) < ggPot m (x + (s : ZMod m) * (2 * y), y) := by
                dsimp [ggPot]; rw [hcast_s s, balRes_abs_intCast_eq (by omega), h3b]
                split_ifs <;> omega
              have hge_neg : ggPot m (x, y) ≤
                  ggPot m (x + ((-s : ℤ) : ZMod m) * (2 * y), y) := by
                dsimp [ggPot]; rw [hcast_s (-s), balRes_abs_intCast_eq (by omega), h1b]
                split_ifs; omega
              rcases hs with rfl | rfl
              · rw [show x + ((1 : ℤ) : ZMod m) * (2 * y) = x + 2 * y by push_cast; ring] at hgt_s
                rw [show x + ((-1 : ℤ) : ZMod m) * (2 * y) = x - 2 * y by push_cast; ring]
                  at hge_neg
                rw [ggWt_eq_five_sevenths_of_lt m hgt_s]; linarith [ggWt_le_one_of_le m hge_neg]
              · rw [show x + ((-1 : ℤ) : ZMod m) * (2 * y) = x - 2 * y by push_cast; ring]
                  at hgt_s
                rw [show x + ((-(-1 : ℤ) : ℤ) : ZMod m) * (2 * y) = x + 2 * y by push_cast; ring]
                  at hge_neg
                rw [ggWt_eq_five_sevenths_of_lt m hgt_s]; linarith [ggWt_le_one_of_le m hge_neg]
            have hu_sum := hstep_pair u₀ v₀ (by dsimp [a, b] at hab_eq ⊢; exact hab_eq) rfl
            have hv_sum' : ggWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) +
                ggWt m (u₀, v₀) (u₀, v₀ + 2 * u₀) ≤ 1 + 5 / 7 := by
              rw [← hpot_swap u₀ v₀ u₀ (v₀ - 2 * u₀), ← hpot_swap u₀ v₀ u₀ (v₀ + 2 * u₀)]
              exact hstep_pair v₀ u₀ rfl (by dsimp [a, b] at hab_eq ⊢; exact hab_eq)
            have hca := hcos_le1 u₀; have hcb := hcos_le1 v₀; nlinarith
          · have ha_lt_b : a < b := lt_of_le_of_ne hle_ab hab_eq
            have hinc_u : ∀ s : ℤ, s = 1 ∨ s = -1 →
                ggPot m (u₀, v₀) < ggPot m (u₀ + (s : ZMod m) * (2 * v₀), v₀) := fun s hs ↦ by
              have hcast : u₀ + (s : ZMod m) * (2 * v₀) =
                  ((balRes m u₀ + s * (2 * balRes m v₀) : ℤ) : ZMod m) := by
                push_cast; rw [balRes_mod_eq, balRes_mod_eq]
              set z : ℤ := balRes m u₀ + s * (2 * balRes m v₀)
              have h2v := hs_abs_2v s hs
              have hz_lo : 2 * b - a ≤ |z| := by
                have htri := abs_sub_abs_le_abs_sub (s * (2 * balRes m v₀)) (-balRes m u₀)
                simp only [sub_neg_eq_add, abs_neg] at htri
                have hcomm : s * (2 * balRes m v₀) + balRes m u₀ = z := by dsimp [z]; ring
                rw [hcomm] at htri; dsimp [a]; omega
              have hz_hi : |z| ≤ a + 2 * b :=
                (abs_add_le (balRes m u₀) (s * (2 * balRes m v₀))).trans (by dsimp [a]; omega)
              have habs_z : a < |balRes m (z : ZMod m)| := by
                rw [balRes_abs_intCast_eq (by omega)]; split_ifs <;> omega
              dsimp [ggPot]; rw [hcast]; omega
            have h1s : ggPot m (u₀, v₀) < ggPot m (u₀ - 2 * v₀, v₀) := by
              have h := hinc_u (-1) (Or.inr rfl)
              rwa [show u₀ + ((-1 : ℤ) : ZMod m) * (2 * v₀) = u₀ - 2 * v₀ by push_cast; ring] at h
            have h2s : ggPot m (u₀, v₀) < ggPot m (u₀ + 2 * v₀, v₀) := by
              have h := hinc_u 1 (Or.inl rfl)
              rwa [show u₀ + ((1 : ℤ) : ZMod m) * (2 * v₀) = u₀ + 2 * v₀ by push_cast; ring] at h
            rw [ggWt_eq_five_sevenths_of_lt m h1s, ggWt_eq_five_sevenths_of_lt m h2s]
            have hca := hcos_le1 u₀; have hcb := hcos_le1 v₀; nlinarith
        · push Not at hb_le
          by_cases hsum_ge : (m : ℤ) ≤ 2 * (a + b)
          · have harg_a : 0 ≤ Real.pi * (a : ℝ) / m := by positivity
            have harg_a_le : Real.pi * (a : ℝ) / m ≤ Real.pi / 4 := by
              have haR : 4 * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ha_ge.le
              rw [div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]
            have harg_b : Real.pi / 2 - Real.pi * (a : ℝ) / m ≤ Real.pi * (b : ℝ) / m := by
              have hsumR : (m : ℝ) ≤ 2 * ((a : ℝ) + (b : ℝ)) := by exact_mod_cast hsum_ge
              rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ two_pos hm_pos]
              nlinarith [Real.pi_pos]
            have harg_b_le : Real.pi * (b : ℝ) / m ≤ Real.pi / 2 := by
              have hbR : 2 * (b : ℝ) ≤ (m : ℝ) := by exact_mod_cast hb_half
              rw [div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]
            have hcos_a : |Real.cos (Real.pi * (balRes m u₀ : ℝ) / m)| =
                Real.cos (Real.pi * (a : ℝ) / m) := by
              rw [← Real.cos_abs (Real.pi * (balRes m u₀ : ℝ) / m)]
              have habs : |Real.pi * (balRes m u₀ : ℝ) / m| = Real.pi * (a : ℝ) / m := by
                rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos]
                simp [a]
              rw [habs, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)]
            have hcos_b : |Real.cos (Real.pi * (balRes m v₀ : ℝ) / m)| ≤
                Real.sin (Real.pi * (a : ℝ) / m) := by
              have habs : |Real.pi * (balRes m v₀ : ℝ) / m| = Real.pi * (b : ℝ) / m := by
                rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos]
                simp [b]
              rw [← Real.cos_abs (Real.pi * (balRes m v₀ : ℝ) / m), habs,
                abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
                  ⟨by linarith [Real.pi_pos], harg_b_le⟩), ← Real.cos_pi_div_two_sub]
              exact Real.cos_le_cos_of_nonneg_of_le_pi
                (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) harg_b
            have hcs_sum : Real.cos (Real.pi * (a : ℝ) / m) + Real.sin (Real.pi * (a : ℝ) / m) ≤
                Real.sqrt 2 := by
              have hsq : (Real.cos (Real.pi * (a : ℝ) / m) + Real.sin (Real.pi * (a : ℝ) / m)) ^ 2 ≤
                  2 := by
                have hid :
                    (Real.cos (Real.pi * (a : ℝ) / m) + Real.sin (Real.pi * (a : ℝ) / m)) ^ 2 +
                      (Real.cos (Real.pi * (a : ℝ) / m) -
                        Real.sin (Real.pi * (a : ℝ) / m)) ^ 2 = 2 := by
                  linear_combination 2 * Real.cos_sq_add_sin_sq (Real.pi * (a : ℝ) / m)
                nlinarith [sq_nonneg (Real.cos (Real.pi * (a : ℝ) / m) -
                  Real.sin (Real.pi * (a : ℝ) / m))]
              exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Real.sqrt_nonneg 2)
                (by rw [Real.sq_sqrt (by norm_num)]; exact hsq)
            have ha_term : 2 * |Real.cos (Real.pi * (balRes m u₀ : ℝ) / m)| *
                (ggWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) + ggWt m (u₀, v₀) (u₀, v₀ + 2 * u₀)) ≤
                2 * Real.cos (Real.pi * (a : ℝ) / m) * (14 / 5) := by
              rw [hcos_a]
              have hca_nn : 0 ≤ Real.cos (Real.pi * (a : ℝ) / m) :=
                Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              nlinarith
            have hb_term : 2 * |Real.cos (Real.pi * (balRes m v₀ : ℝ) / m)| *
                (ggWt m (u₀, v₀) (u₀ - 2 * v₀, v₀) + ggWt m (u₀, v₀) (u₀ + 2 * v₀, v₀)) ≤
                2 * Real.sin (Real.pi * (a : ℝ) / m) * (14 / 5) := by nlinarith
            linarith
          · push Not at hsum_ge
            have ha_lt_b : a < b := by omega
            have hv_sum : ggWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) +
                ggWt m (u₀, v₀) (u₀, v₀ + 2 * u₀) ≤ 7 / 5 + 5 / 7 := by
              have hex_inc : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
                  b < |balRes m (v₀ + (s : ZMod m) * (2 * u₀))| := by
                have hchoose : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
                    |balRes m v₀ + s * (2 * balRes m u₀)| = b + 2 * a := by
                  rcases eq_or_eq_neg_of_abs_eq (rfl : |balRes m v₀| = b) with hv_pos | hv_neg <;>
                    rcases eq_or_eq_neg_of_abs_eq (rfl : |balRes m u₀| = a) with hu_pos | hu_neg
                  · refine ⟨1, Or.inl rfl, ?_⟩
                    rw [one_mul, hv_pos, hu_pos, abs_of_pos (by omega)]
                  · refine ⟨-1, Or.inr rfl, ?_⟩
                    rw [neg_one_mul, hv_pos, hu_neg, show b + -(2 * -a) = b + 2 * a by ring,
                      abs_of_pos (by omega)]
                  · refine ⟨-1, Or.inr rfl, ?_⟩
                    rw [neg_one_mul, hv_neg, hu_pos, show -b + -(2 * a) = -(b + 2 * a) by ring,
                      abs_neg, abs_of_pos (by omega)]
                  · refine ⟨1, Or.inl rfl, ?_⟩
                    rw [one_mul, hv_neg, hu_neg, show -b + 2 * -a = -(b + 2 * a) by ring,
                      abs_neg, abs_of_pos (by omega)]
                rcases hchoose with ⟨s, hs, hsum_abs⟩
                refine ⟨s, hs, ?_⟩
                have hcast : v₀ + (s : ZMod m) * (2 * u₀) =
                    ((balRes m v₀ + s * (2 * balRes m u₀) : ℤ) : ZMod m) := by
                  push_cast; rw [balRes_mod_eq, balRes_mod_eq]
                rw [hcast, balRes_abs_intCast_eq (by omega), hsum_abs]
                split_ifs <;> omega
              rcases hex_inc with ⟨s, hs, hs_lt⟩
              have hcast_lt : ggPot m (u₀, v₀) < ggPot m (u₀, v₀ + (s : ZMod m) * (2 * u₀)) := by
                dsimp [ggPot]; omega
              rcases hs with rfl | rfl
              · rw [show v₀ + ((1 : ℤ) : ZMod m) * (2 * u₀) = v₀ + 2 * u₀ by push_cast; ring]
                  at hcast_lt
                rw [ggWt_eq_five_sevenths_of_lt m hcast_lt]; linarith
              · rw [show v₀ + ((-1 : ℤ) : ZMod m) * (2 * u₀) = v₀ - 2 * u₀ by push_cast; ring]
                  at hcast_lt
                rw [ggWt_eq_five_sevenths_of_lt m hcast_lt]; linarith
            have hu_sum : ggWt m (u₀, v₀) (u₀ - 2 * v₀, v₀) +
                ggWt m (u₀, v₀) (u₀ + 2 * v₀, v₀) ≤ 7 / 5 + 1 := by
              have hnot_both_u : ¬ (ggPot m (u₀ - 2 * v₀, v₀) < ggPot m (u₀, v₀) ∧
                  ggPot m (u₀ + 2 * v₀, v₀) < ggPot m (u₀, v₀)) := by
                rintro ⟨hu1, hu2⟩
                dsimp [ggPot] at hu1 hu2
                let sgnM : ℤ := if 0 ≤ balRes m v₀ then (m : ℤ) else -(m : ℤ)
                let v' : ℤ := 2 * balRes m v₀ - sgnM
                have hv'_abs : |v'| = m - 2 * b := by
                  have hb_half' : 2 * |balRes m v₀| ≤ m := hb_half
                  dsimp [v', sgnM, b]
                  by_cases h0 : 0 ≤ balRes m v₀
                  · simp only [h0, ↓reduceIte, abs_of_nonneg h0]
                    rw [abs_of_nonpos (by rw [abs_of_nonneg h0] at hb_half'; linarith)]
                    ring
                  · have hneg : balRes m v₀ ≤ 0 := le_of_not_ge h0
                    simp only [h0, ↓reduceIte, abs_of_nonpos hneg]
                    rw [abs_of_nonneg (by rw [abs_of_nonpos hneg] at hb_half'; linarith)]
                    ring
                have hle_a : ∀ s : ℤ, s = 1 ∨ s = -1 →
                    |balRes m (u₀ + (s : ZMod m) * (2 * v₀))| < a →
                    |balRes m u₀ + s * v'| < a := fun s hs hlt ↦ by
                  set w : ℤ := balRes m u₀ + s * v'
                  have hcast : u₀ + (s : ZMod m) * (2 * v₀) = (w : ZMod m) := by
                    dsimp [w, v', sgnM]; push_cast; rw [balRes_mod_eq, balRes_mod_eq]
                    split_ifs <;> simp
                  have h1s : |s| = 1 := by rcases hs with rfl | rfl <;> decide
                  have hw_abs : |w| ≤ a + (m - 2 * b) := by
                    have hadd := abs_add_le (balRes m u₀) (s * v')
                    rw [abs_mul, h1s, one_mul, hv'_abs] at hadd
                    exact hadd.trans (by dsimp [a]; omega)
                  have hm_bound : |w| ≤ (m : ℤ) := by
                    have ha2b : a ≤ 2 * b := by omega
                    linarith
                  rw [hcast, balRes_abs_intCast_eq hm_bound] at hlt
                  by_cases h2w : 2 * |w| ≤ (m : ℤ)
                  · simp only [h2w, ↓reduceIte] at hlt; exact hlt
                  · simp only [h2w, ↓reduceIte] at hlt; linarith [hw_abs, ha_lt_b]
                have hw1 := hle_a (-1) (Or.inr rfl) (by
                  rw [show u₀ + ((-1 : ℤ) : ZMod m) * (2 * v₀) = u₀ - 2 * v₀ by push_cast; ring]
                  dsimp [a] at *; omega)
                have hw2 := hle_a 1 (Or.inl rfl) (by
                  rw [show u₀ + ((1 : ℤ) : ZMod m) * (2 * v₀) = u₀ + 2 * v₀ by push_cast; ring]
                  dsimp [a] at *; omega)
                have hdiff : 2 * |v'| ≤ |balRes m u₀ + (-1) * v'| + |balRes m u₀ + 1 * v'| := by
                  have hsub : 2 * v' = (balRes m u₀ + 1 * v') - (balRes m u₀ + (-1) * v') := by
                    ring
                  have h2v : |2 * v'| = 2 * |v'| := by
                    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
                  rw [← h2v, hsub]
                  have htr := abs_sub (balRes m u₀ + 1 * v') (balRes m u₀ + (-1) * v')
                  linarith
                have hcontra : 2 * (m - 2 * b) < 2 * a := by linarith [hw1, hw2, hdiff, hv'_abs]
                omega
              by_cases hdu1 : ggPot m (u₀ - 2 * v₀, v₀) < ggPot m (u₀, v₀)
              · have hdu2 : ggPot m (u₀, v₀) ≤ ggPot m (u₀ + 2 * v₀, v₀) := by
                  by_contra hcon; exact hnot_both_u ⟨hdu1, by omega⟩
                linarith [ggWt_le_one_of_le m hdu2]
              · have hle : ggPot m (u₀, v₀) ≤ ggPot m (u₀ - 2 * v₀, v₀) := by omega
                linarith [ggWt_le_one_of_le m hle]
            have hca := hcos_le1 u₀
            have hcb := (hcos_quarter v₀ hb_le.le).trans_eq hinv_sqrt2
            have ha_term : 2 * |Real.cos (Real.pi * (balRes m u₀ : ℝ) / m)| *
                (ggWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) + ggWt m (u₀, v₀) (u₀, v₀ + 2 * u₀)) ≤
                2 * 1 * (7 / 5 + 5 / 7) := by nlinarith
            have hb_term : 2 * |Real.cos (Real.pi * (balRes m v₀ : ℝ) / m)| *
                (ggWt m (u₀, v₀) (u₀ - 2 * v₀, v₀) + ggWt m (u₀, v₀) (u₀ + 2 * v₀, v₀)) ≤
                2 * (Real.sqrt 2 / 2) * (7 / 5 + 1) := by nlinarith
            linarith
  rcases le_total |balRes m u| |balRes m v| with hle | hle
  · exact hsymm u v hne hle
  · have hne' : (v, u) ≠ (0, 0) :=
      fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have hs := hsymm v u hne' hle
    rw [hpot_swap u v (u - 2 * v) v, hpot_swap u v (u + 2 * v) v,
      hpot_swap u v u (v - 2 * u), hpot_swap u v u (v + 2 * u)] at hs
    linarith

private lemma sum_pair_ggWt_norm_le {m : ℕ} [NeZero m]
    (g : ZMod m × ZMod m → ℂ) (c : ZMod m × ZMod m → ℂ) (b : ZMod m × ZMod m → ℝ)
    (σ : Equiv.Perm (ZMod m × ZMod m))
    (hc : ∀ p, ‖c p‖ = 2 * b p) (hb0 : ∀ p, 0 ≤ b p) (hb_inv : ∀ p, b (σ p) = b p) :
    ‖∑ p : ZMod m × ZMod m, c p * star (g p) * g (σ p)‖ ≤
      ∑ p : ZMod m × ZMod m, b p * (ggWt m p (σ p) + ggWt m p (σ.symm p)) * ‖g p‖ ^ 2 := by
  have h1 : ‖∑ p : ZMod m × ZMod m, c p * star (g p) * g (σ p)‖ ≤
      ∑ p : ZMod m × ZMod m,
        b p * (ggWt m p (σ p) * ‖g p‖ ^ 2 + ggWt m (σ p) p * ‖g (σ p)‖ ^ 2) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [norm_mul, norm_mul, hc p, norm_star]
    have hsq := two_mul_le_ggWt_sq m p (σ p) ‖g p‖ ‖g (σ p)‖
    nlinarith [hb0 p]
  refine h1.trans_eq ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hsecond :
      ∑ p : ZMod m × ZMod m, b p * (ggWt m (σ p) p * ‖g (σ p)‖ ^ 2) =
        ∑ p : ZMod m × ZMod m, b p * ggWt m p (σ.symm p) * ‖g p‖ ^ 2 := by
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hinv : σ (σ.symm p) = p := σ.apply_symm_apply p
    have hb_eq : b (σ.symm p) = b p := by rw [← hb_inv (σ.symm p), hinv]
    rw [hinv, hb_eq]; ring
  rw [hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Mean-zero quadratic-form spectral bound for the Gabber–Galil 8-regular operator:
`‖∑ p, star (f p) * ggOp m f p‖ ≤ (199 / 25) * ∑ p, ‖f p‖ ^ 2`. -/
theorem ggOp_inner_abs_le {m : ℕ} [NeZero m] {f : ZMod m × ZMod m → ℂ}
    (hf : ∑ p : ZMod m × ZMod m, f p = 0) :
    ‖∑ p : ZMod m × ZMod m, star (f p) * ggOp m f p‖ ≤
      (199 / 25 : ℝ) * ∑ p : ZMod m × ZMod m, ‖f p‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_sq_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hpl := plancherel_ggDFT f (ggOp m f)
  have hpl_norm := plancherel_ggDFT_norm_sq f
  let g : ZMod m × ZMod m → ℂ := fun p ↦ ggDFT m f p.1 p.2
  have hg0 : g (0, 0) = 0 := by simp [g, ggDFT_zero_zero, hf]
  let σ₁ : Equiv.Perm (ZMod m × ZMod m) :=
    { toFun := fun p ↦ (p.1, p.2 - 2 * p.1)
      invFun := fun p ↦ (p.1, p.2 + 2 * p.1)
      left_inv := fun ⟨u, v⟩ ↦ by ext <;> simp
      right_inv := fun ⟨u, v⟩ ↦ by ext <;> simp }
  let σ₂ : Equiv.Perm (ZMod m × ZMod m) :=
    { toFun := fun p ↦ (p.1 - 2 * p.2, p.2)
      invFun := fun p ↦ (p.1 + 2 * p.2, p.2)
      left_inv := fun ⟨u, v⟩ ↦ by ext <;> simp
      right_inv := fun ⟨u, v⟩ ↦ by ext <;> simp }
  have hexpand : ∑ u : ZMod m, ∑ v : ZMod m,
      star (ggDFT m f u v) * ggDFT m (ggOp m f) u v =
      (∑ p : ZMod m × ZMod m, (1 + (ggZeta m) ^ (-(p.1.val : ℤ))) * star (g p) * g (σ₁ p)) +
      (∑ p : ZMod m × ZMod m, (1 + (ggZeta m) ^ (p.1.val : ℤ)) * star (g p) * g (σ₁.symm p)) +
      (∑ p : ZMod m × ZMod m, (1 + (ggZeta m) ^ (-(p.2.val : ℤ))) * star (g p) * g (σ₂ p)) +
      (∑ p : ZMod m × ZMod m, (1 + (ggZeta m) ^ (p.2.val : ℤ)) * star (g p) * g (σ₂.symm p)) := by
    simp_rw [ggDFT_ggOp_add_eq, Fin.sum_univ_eight, ggDFT_comp_perm, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp [g, σ₁, σ₂]; ring
  have h1 := sum_pair_ggWt_norm_le g (fun p ↦ 1 + (ggZeta m) ^ (-(p.1.val : ℤ)))
    (fun p ↦ |Real.cos (Real.pi * (balRes m p.1 : ℝ) / m)|) σ₁
    (fun p ↦ norm_one_add_ggZeta_neg_pow p.1) (fun _ ↦ abs_nonneg _) (fun _ ↦ rfl)
  have h2 := sum_pair_ggWt_norm_le g (fun p ↦ 1 + (ggZeta m) ^ (p.1.val : ℤ))
    (fun p ↦ |Real.cos (Real.pi * (balRes m p.1 : ℝ) / m)|) σ₁.symm
    (fun p ↦ norm_one_add_ggZeta_pow p.1) (fun _ ↦ abs_nonneg _) (fun _ ↦ rfl)
  have h3 := sum_pair_ggWt_norm_le g (fun p ↦ 1 + (ggZeta m) ^ (-(p.2.val : ℤ)))
    (fun p ↦ |Real.cos (Real.pi * (balRes m p.2 : ℝ) / m)|) σ₂
    (fun p ↦ norm_one_add_ggZeta_neg_pow p.2) (fun _ ↦ abs_nonneg _) (fun _ ↦ rfl)
  have h4 := sum_pair_ggWt_norm_le g (fun p ↦ 1 + (ggZeta m) ^ (p.2.val : ℤ))
    (fun p ↦ |Real.cos (Real.pi * (balRes m p.2 : ℝ) / m)|) σ₂.symm
    (fun p ↦ norm_one_add_ggZeta_pow p.2) (fun _ ↦ abs_nonneg _) (fun _ ↦ rfl)
  have hnorm_total : ‖∑ u : ZMod m, ∑ v : ZMod m,
      star (ggDFT m f u v) * ggDFT m (ggOp m f) u v‖ ≤
      (199 / 25 : ℝ) * ∑ p : ZMod m × ZMod m, ‖g p‖ ^ 2 := by
    rw [hexpand]
    have htri := ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add h1 h2)) h3)) h4))
    refine htri.trans ?_
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hp0 : p = (0, 0)
    · subst hp0; simp [hg0]
    · rcases p with ⟨u, v⟩
      have hbound := ggPot_pair_sum_le u v hp0
      have hgsq : 0 ≤ ‖g (u, v)‖ ^ 2 := sq_nonneg _
      dsimp [σ₁, σ₂]; nlinarith
  have hpl_norm' : ∑ p : ZMod m × ZMod m, ‖g p‖ ^ 2 =
      (m : ℝ) ^ 2 * ∑ p : ZMod m × ZMod m, ‖f p‖ ^ 2 := by
    simpa [g, Fintype.sum_prod_type] using hpl_norm
  have hleft : ‖(m : ℂ) ^ 2 * ∑ p : ZMod m × ZMod m, star (f p) * ggOp m f p‖ =
      (m : ℝ) ^ 2 * ‖∑ p : ZMod m × ZMod m, star (f p) * ggOp m f p‖ := by
    rw [norm_mul, norm_pow, Complex.norm_natCast]
  rw [hpl, hleft, hpl_norm', mul_left_comm] at hnorm_total
  exact le_of_mul_le_mul_left hnorm_total hm_sq_pos

end SpectralBound

/-! ### 4. $L^2$ Contraction and Iterated Permutation Powers -/

section ContractionAndPowers

private noncomputable def ggMatrix (m : ℕ) :
    Matrix (ZMod m × ZMod m) (ZMod m × ZMod m) ℝ :=
  Matrix.of fun p q ↦ (#(Finset.univ.filter fun i : Fin 8 ↦ ggPerm m i p = q) : ℝ)

private lemma ggMatrix_isSymm (m : ℕ) : (ggMatrix m).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, ggMatrix, Matrix.of_apply]
  congr 1
  refine Finset.card_bij (fun i _ ↦ ggInv i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ggPerm_ggInv, Equiv.Perm.inv_def, ← hi.2]
    exact (ggPerm m i).symm_apply_apply q
  · intro i₁ _ i₂ _ h
    simpa only [ggInv_ggInv] using congrArg ggInv h
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨ggInv j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ggInv_ggInv j⟩
    rw [ggPerm_ggInv, Equiv.Perm.inv_def, ← hj.2]
    exact (ggPerm m j).symm_apply_apply p

private lemma ggMatrix_isHermitian (m : ℕ) : (ggMatrix m).IsHermitian :=
  ggMatrix_isSymm m

private lemma ggMatrix_mulVec_apply (m : ℕ) [NeZero m] (g : ZMod m × ZMod m → ℝ)
    (p : ZMod m × ZMod m) :
    (ggMatrix m *ᵥ g) p = ∑ i : Fin 8, g (ggPerm m i p) := by
  rw [Matrix.mulVec, dotProduct]
  have hswap : ∑ q : ZMod m × ZMod m, ggMatrix m p q * g q =
      ∑ q : ZMod m × ZMod m, ∑ i ∈ Finset.univ.filter (fun i : Fin 8 ↦ ggPerm m i p = q),
        g (ggPerm m i p) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp [ggMatrix]
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  exact Finset.sum_fiberwise (Finset.univ : Finset (Fin 8))
    (fun i ↦ ggPerm m i p) (fun i ↦ g (ggPerm m i p))

private lemma ggMatrix_mulVec_const (m : ℕ) [NeZero m] :
    ggMatrix m *ᵥ (Function.const (ZMod m × ZMod m) (1 : ℝ)) =
      (8 : ℝ) • Function.const (ZMod m × ZMod m) 1 := by
  ext p
  simp [ggMatrix_mulVec_apply]

private lemma ggOp_real_comp {m : ℕ} [NeZero m] (g : ZMod m × ZMod m → ℝ)
    (p : ZMod m × ZMod m) :
    ggOp m (fun q ↦ (g q : ℂ)) p = ((ggMatrix m *ᵥ g) p : ℂ) := by
  simp [ggOp_def, ggMatrix_mulVec_apply]

private theorem ggOp_real_norm_sq_le {m : ℕ} [NeZero m] {g : ZMod m × ZMod m → ℝ}
    (hg : ∑ p : ZMod m × ZMod m, g p = 0) :
    ∑ p : ZMod m × ZMod m, ((ggMatrix m *ᵥ g) p) ^ 2 ≤
      ((199 / 25 : ℝ) ^ 2) * ∑ p : ZMod m × ZMod m, g p ^ 2 := by
  classical
  let n : ℕ := Fintype.card (ZMod m × ZMod m)
  let e : Fin n ≃ ZMod m × ZMod m := (Fintype.equivFin (ZMod m × ZMod m)).symm
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (ZMod m × ZMod m)) :=
    (ggMatrix_isHermitian m).eigenvectorBasis.reindex e.symm
  let lam : Fin n → ℝ := fun k ↦ (ggMatrix_isHermitian m).eigenvalues (e k)
  let T := (ggMatrix m).toEuclideanLin
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (ggMatrix_isHermitian m)
  have hb_eig : ∀ k : Fin n, T (b k) = lam k • b k := fun k ↦ by
    apply WithLp.ofLp_injective 2
    simpa [T, Matrix.toLpLin_apply, b, lam, OrthonormalBasis.reindex_apply] using
      (ggMatrix_isHermitian m).mulVec_eigenvectorBasis (e k)
  let ones : ZMod m × ZMod m → ℝ := Function.const _ 1
  let onesE : EuclideanSpace ℝ (ZMod m × ZMod m) := WithLp.toLp 2 ones
  have hT_ones : T onesE = (8 : ℝ) • onesE := by
    apply WithLp.ofLp_injective 2
    simpa [T, Matrix.toLpLin_apply, onesE, ones] using ggMatrix_mulVec_const m
  have hquad_bound : ∀ v : ZMod m × ZMod m → ℝ, (∑ p, v p = 0) →
      |v ⬝ᵥ (ggMatrix m *ᵥ v)| ≤ (199 / 25 : ℝ) * (v ⬝ᵥ v) := by
    intro v hv
    have hvC : ∑ p : ZMod m × ZMod m, (v p : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, hv, Complex.ofReal_zero]
    have hinner := ggOp_inner_abs_le hvC
    have hlhs : ∑ p : ZMod m × ZMod m, star (v p : ℂ) * ggOp m (fun q ↦ (v q : ℂ)) p =
        ((v ⬝ᵥ (ggMatrix m *ᵥ v) : ℝ) : ℂ) := by
      simp_rw [ggOp_real_comp, Complex.star_def, Complex.conj_ofReal, dotProduct]; push_cast; rfl
    have hrhs : ∑ p : ZMod m × ZMod m, ‖(v p : ℂ)‖ ^ 2 = v ⬝ᵥ v := by simp [dotProduct, sq]
    rw [hlhs, Complex.norm_real, Real.norm_eq_abs, hrhs] at hinner
    exact hinner
  have hlam_bound : ∀ k : Fin n, lam k ≠ 8 → |lam k| ≤ 199 / 25 := by
    intro k hk8
    let v : ZMod m × ZMod m → ℝ := (b k).ofLp
    have hv_eig : ggMatrix m *ᵥ v = lam k • v := by
      simpa [T, Matrix.toLpLin_apply, v] using congrArg WithLp.ofLp (hb_eig k)
    have hsum_v : ∑ p, v p = 0 := by
      have hdot : lam k * (v ⬝ᵥ ones) = 8 * (v ⬝ᵥ ones) := by
        calc lam k * (v ⬝ᵥ ones) = (lam k • v) ⬝ᵥ ones := by rw [smul_dotProduct, smul_eq_mul]
          _ = (ggMatrix m *ᵥ v) ⬝ᵥ ones := by rw [hv_eig]
          _ = v ⬝ᵥ (ggMatrix m *ᵥ ones) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (ggMatrix_isSymm m).eq]
          _ = v ⬝ᵥ ((8 : ℝ) • ones) := by rw [ggMatrix_mulVec_const]
          _ = 8 * (v ⬝ᵥ ones) := by rw [dotProduct_smul, smul_eq_mul]
      have hmul : (lam k - 8) * (v ⬝ᵥ ones) = 0 := by linarith
      have hv1 : v ⬝ᵥ ones = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hk8)
      simpa [dotProduct, ones] using hv1
    have hqb := hquad_bound v hsum_v
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hn : ‖b k‖ ^ 2 = 1 := by simp [b.orthonormal.norm_eq_one k]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simpa [dotProduct, sq, v] using hn
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, mul_one] at hqb
    exact hqb
  have h8_unique : ∀ k₁ k₂ : Fin n, lam k₁ = 8 → lam k₂ = 8 → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂
    by_contra hne
    let v₁ : ZMod m × ZMod m → ℝ := (b k₁).ofLp
    let v₂ : ZMod m × ZMod m → ℝ := (b k₂).ofLp
    let w : ZMod m × ZMod m → ℝ := (v₂ ⬝ᵥ ones) • v₁ - (v₁ ⬝ᵥ ones) • v₂
    have hw_sum : ∑ p, w p = 0 := by
      have : w ⬝ᵥ ones = 0 := by simp [w, sub_dotProduct, smul_dotProduct]; ring
      simpa [dotProduct, ones] using this
    have hv1_eig : ggMatrix m *ᵥ v₁ = (8 : ℝ) • v₁ := by
      simpa [T, Matrix.toLpLin_apply, hk₁, v₁] using congrArg WithLp.ofLp (hb_eig k₁)
    have hv2_eig : ggMatrix m *ᵥ v₂ = (8 : ℝ) • v₂ := by
      simpa [T, Matrix.toLpLin_apply, hk₂, v₂] using congrArg WithLp.ofLp (hb_eig k₂)
    have hw_eig : ggMatrix m *ᵥ w = (8 : ℝ) • w := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hv1_eig, hv2_eig, smul_sub,
        smul_comm (8 : ℝ)]
    have hw_qb := hquad_bound w hw_sum
    have hw_ne : w ⬝ᵥ w ≠ 0 := by
      have hdot11 : v₁ ⬝ᵥ v₁ = 1 := by
        have h := congrArg (· ^ 2) (b.orthonormal.norm_eq_one k₁)
        rw [EuclideanSpace.norm_sq_eq] at h; simpa [dotProduct, sq, v₁] using h
      have hdot22 : v₂ ⬝ᵥ v₂ = 1 := by
        have h := congrArg (· ^ 2) (b.orthonormal.norm_eq_one k₂)
        rw [EuclideanSpace.norm_sq_eq] at h; simpa [dotProduct, sq, v₂] using h
      have hdot12 : v₁ ⬝ᵥ v₂ = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, v₁, v₂,
          mul_comm] using b.orthonormal.inner_eq_zero hne
      have hdot21 : v₂ ⬝ᵥ v₁ = 0 := by rw [dotProduct_comm, hdot12]
      have hww : w ⬝ᵥ w = (v₂ ⬝ᵥ ones) ^ 2 + (v₁ ⬝ᵥ ones) ^ 2 := by
        simp only [w, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, hdot11, hdot22, hdot12, hdot21]
        ring
      have hnz : v₁ ⬝ᵥ ones ≠ 0 ∨ v₂ ⬝ᵥ ones ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have hv1_qb := hquad_bound v₁ (by simpa [dotProduct, ones] using hboth.1)
        rw [hv1_eig, dotProduct_smul, smul_eq_mul, hdot11, mul_one] at hv1_qb
        norm_num at hv1_qb
      rw [hww]
      rcases hnz with h1 | h2
      · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))
      · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h2) (sq_nonneg _))
    have hw_pos : 0 < w ⬝ᵥ w :=
      lt_of_le_of_ne (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _) hw_ne.symm
    rw [hw_eig, dotProduct_smul, smul_eq_mul, abs_of_pos (mul_pos (by norm_num) hw_pos)] at hw_qb
    nlinarith
  let gE : EuclideanSpace ℝ (ZMod m × ZMod m) := WithLp.toLp 2 g
  let MgE : EuclideanSpace ℝ (ZMod m × ZMod m) := T gE
  have hnorm_eq : ∀ u : ZMod m × ZMod m → ℝ, ‖WithLp.toLp 2 u‖ ^ 2 = ∑ p, u p ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq]
  have hnorm_g : ∑ p, g p ^ 2 = ∑ k : Fin n, (inner ℝ (b k) gE) ^ 2 := by
    rw [← hnorm_eq g, ← b.sum_sq_norm_inner_right gE]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [sq_abs]
  have hnorm_Mg : ∑ p, ((ggMatrix m *ᵥ g) p) ^ 2 =
      ∑ k : Fin n, lam k ^ 2 * (inner ℝ (b k) gE) ^ 2 := by
    have hcoe : MgE.ofLp = ggMatrix m *ᵥ g := rfl
    rw [← hcoe, ← hnorm_eq, ← b.sum_sq_norm_inner_right MgE]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinn : inner ℝ (b k) MgE = lam k * inner ℝ (b k) gE := by
      change inner ℝ (b k) (T gE) = lam k * inner ℝ (b k) gE
      rw [← hT_symm (b k) gE, hb_eig k, inner_smul_left]; simp
    rw [hinn, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [hnorm_Mg, hnorm_g, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk8 : lam k = 8
  · have hones_orth : ∀ j : Fin n, j ≠ k → inner ℝ (b j) onesE = 0 := fun j hj ↦ by
      have hj8 : lam j ≠ 8 := fun h ↦ hj (h8_unique j k h hk8)
      have hdot : lam j * inner ℝ (b j) onesE = 8 * inner ℝ (b j) onesE := by
        calc lam j * inner ℝ (b j) onesE
            = inner ℝ (lam j • b j) onesE := by rw [inner_smul_left]; simp
          _ = inner ℝ (T (b j)) onesE := by rw [hb_eig j]
          _ = inner ℝ (b j) (T onesE) := hT_symm (b j) onesE
          _ = inner ℝ (b j) ((8 : ℝ) • onesE) := by rw [hT_ones]
          _ = 8 * inner ℝ (b j) onesE := by rw [inner_smul_right]
      exact (mul_eq_zero.mp (by linarith : (lam j - 8) * inner ℝ (b j) onesE = 0)).resolve_left
        (sub_ne_zero.mpr hj8)
    have hones_repr : onesE = inner ℝ (b k) onesE • b k := by
      conv_lhs => rw [← b.sum_repr' onesE]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by rw [hones_orth j hj, zero_smul])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
    have hones_inn_ne : inner ℝ (b k) onesE ≠ 0 := by
      intro h0
      have hzero : onesE = 0 := by rw [hones_repr, h0, zero_smul]
      have := congrArg (fun x : EuclideanSpace ℝ (ZMod m × ZMod m) ↦ x.ofLp (0, 0)) hzero
      simp [onesE, ones] at this
    have hbg0 : inner ℝ (b k) gE = 0 := by
      have h0 : inner ℝ onesE gE = 0 := by
        simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, onesE,
          ones, Function.const_apply, mul_one, gE] using hg
      have h1 : inner ℝ onesE gE = inner ℝ (b k) onesE * inner ℝ (b k) gE := by
        conv_lhs => rw [hones_repr, inner_smul_left]; simp
      rw [h1] at h0
      exact (mul_eq_zero.mp h0).resolve_left hones_inn_ne
    simp [hbg0]
  · have hsq : lam k ^ 2 ≤ (199 / 25 : ℝ) ^ 2 := by
      rw [← sq_abs (lam k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hlam_bound k hk8) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Mean-zero $L^2$ contraction for `ggOp` on complex vectors. -/
theorem ggOp_norm_sq_le {m : ℕ} [NeZero m] {f : ZMod m × ZMod m → ℂ}
    (hf : ∑ p : ZMod m × ZMod m, f p = 0) :
    ∑ p : ZMod m × ZMod m, ‖ggOp m f p‖ ^ 2 ≤
      ((199 / 25 : ℝ) ^ 2) * ∑ p : ZMod m × ZMod m, ‖f p‖ ^ 2 := by
  let reF : ZMod m × ZMod m → ℝ := fun p ↦ (f p).re
  let imF : ZMod m × ZMod m → ℝ := fun p ↦ (f p).im
  have hre : ∑ p, reF p = 0 := by
    have := congrArg Complex.re hf; simpa [reF] using this
  have him : ∑ p, imF p = 0 := by
    have := congrArg Complex.im hf; simpa [imF] using this
  have hsplit : ∀ p : ZMod m × ZMod m,
      ggOp m f p = ((ggMatrix m *ᵥ reF) p : ℂ) + ((ggMatrix m *ᵥ imF) p : ℂ) * Complex.I := by
    intro p
    simp only [ggOp_def, ggMatrix_mulVec_apply, Complex.ofReal_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [reF, imF, Complex.re_add_im]
  have hnorm_sq : ∀ p : ZMod m × ZMod m,
      ‖ggOp m f p‖ ^ 2 = ((ggMatrix m *ᵥ reF) p) ^ 2 + ((ggMatrix m *ᵥ imF) p) ^ 2 := fun p ↦ by
    rw [hsplit p, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hre_bound := ggOp_real_norm_sq_le hre
  have him_bound := ggOp_real_norm_sq_le him
  have hnorm_f : ∀ p : ZMod m × ZMod m, ‖f p‖ ^ 2 = reF p ^ 2 + imF p ^ 2 := fun p ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  simp_rw [hnorm_sq, hnorm_f, Finset.sum_add_distrib, mul_add]
  linarith

/-- $t$-fold iterated Gabber–Galil permutation family indexed by words `Fin t → Fin 8`. -/
def ggPowPerm (m t : ℕ) (w : Fin t → Fin 8) : Equiv.Perm (ZMod m × ZMod m) :=
  (List.ofFn fun k : Fin t ↦ ggPerm m (w k)).prod

/-- Word-reversal involution on `Fin t → Fin 8` matching each `ggPowPerm` word with its
inverse. -/
def ggPowInv (t : ℕ) : Equiv.Perm (Fin t → Fin 8) where
  toFun w k := ggInv (w k.rev)
  invFun w k := ggInv (w k.rev)
  left_inv w := by ext k; simp
  right_inv w := by ext k; simp

/-- Coordinate evaluation of `SimpleGraph.ggPowInv`. -/
@[simp, grind =]
theorem ggPowInv_apply (t : ℕ) (w : Fin t → Fin 8) (k : Fin t) :
    ggPowInv t w k = ggInv (w k.rev) := rfl

/-- `ggPowInv t` is an involution on `Fin t → Fin 8`. -/
@[simp, grind =]
theorem ggPowInv_ggPowInv (t : ℕ) (w : Fin t → Fin 8) :
    ggPowInv t (ggPowInv t w) = w := by
  ext k; simp [ggPowInv]

private lemma list_prod_reverse_map_inv {G : Type*} [Group G] (L : List G) :
    (L.map (·⁻¹)).reverse.prod = L.prod⁻¹ := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- `ggPowPerm m t (ggPowInv t w)` is the inverse of `ggPowPerm m t w`. -/
@[simp, grind =]
theorem ggPowPerm_ggPowInv (m t : ℕ) (w : Fin t → Fin 8) :
    ggPowPerm m t (ggPowInv t w) = (ggPowPerm m t w)⁻¹ := by
  dsimp [ggPowPerm, ggPowInv]
  have hrev : (List.ofFn fun k : Fin t ↦ ggPerm m (ggInv (w k.rev))) =
      ((List.ofFn fun k : Fin t ↦ ggPerm m (w k)).map (·⁻¹)).reverse := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    have hi : i < t := by simpa using hi₁
    have hk : t - 1 - i < t := by omega
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_map, List.length_ofFn,
      List.getElem_map, ggPerm_ggInv]
    exact congrArg (fun k ↦ (ggPerm m (w k))⁻¹) (Fin.ext (by simp [Fin.rev]; omega))
  rw [hrev, list_prod_reverse_map_inv]

/-- The $t$-fold iterated Gabber–Galil operator of degree `8 ^ t` on `ZMod m × ZMod m → ℂ`. -/
def ggPowOp (m t : ℕ) (f : ZMod m × ZMod m → ℂ) (p : ZMod m × ZMod m) : ℂ :=
  ∑ w : Fin t → Fin 8, f (ggPowPerm m t w p)

/-- Definitional unfolding of `SimpleGraph.ggPowOp`. -/
lemma ggPowOp_def (m t : ℕ) (f : ZMod m × ZMod m → ℂ) (p : ZMod m × ZMod m) :
    ggPowOp m t f p = ∑ w : Fin t → Fin 8, f (ggPowPerm m t w p) := rfl

private lemma ggPowOp_zero (m : ℕ) (f : ZMod m × ZMod m → ℂ) :
    ggPowOp m 0 f = f := by
  ext p; simp [ggPowOp, ggPowPerm]

private lemma ggPowOp_succ (m t : ℕ) (f : ZMod m × ZMod m → ℂ) :
    ggPowOp m (t + 1) f = ggPowOp m t (ggOp m f) := by
  ext p
  let e : (Fin 8 × (Fin t → Fin 8)) ≃ (Fin (t + 1) → Fin 8) :=
    { toFun := fun iu ↦ Fin.cons iu.1 iu.2
      invFun := fun w ↦ (w 0, Fin.tail w)
      left_inv := fun ⟨i, u⟩ ↦ Prod.ext rfl (by ext k; simp [Fin.tail])
      right_inv := fun w ↦ Fin.cons_self_tail w }
  rw [ggPowOp_def, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ggOp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hperm : ggPowPerm m (t + 1) (e (i, u)) = ggPerm m i * ggPowPerm m t u := by
    simp [ggPowPerm, e, List.ofFn_succ]
  rw [hperm, Equiv.Perm.mul_apply]

/-- Mean-zero $L^2$ contraction for the $t$-fold iterated Gabber–Galil operator:
`‖ggPowOp m t f‖₂^2 ≤ ((199 / 25)^2)^t * ‖f‖₂^2 = ((199 / 200)^t * 8^t)^2 * ‖f‖₂^2`. -/
theorem ggPowOp_norm_sq_le {m t : ℕ} [NeZero m] {f : ZMod m × ZMod m → ℂ}
    (hf : ∑ p : ZMod m × ZMod m, f p = 0) :
    ∑ p : ZMod m × ZMod m, ‖ggPowOp m t f p‖ ^ 2 ≤
      (((199 / 25 : ℝ) ^ 2) ^ t) * ∑ p : ZMod m × ZMod m, ‖f p‖ ^ 2 := by
  induction t generalizing f with
  | zero => simp [ggPowOp_zero]
  | succ t ih =>
      rw [ggPowOp_succ]
      have hih := ih (sum_ggOp_eq_zero m hf)
      have hstep := ggOp_norm_sq_le hf
      have hc : (0 : ℝ) ≤ ((199 / 25 : ℝ) ^ 2) ^ t := by positivity
      calc ∑ p, ‖ggPowOp m t (ggOp m f) p‖ ^ 2
          ≤ ((199 / 25 : ℝ) ^ 2) ^ t * ∑ p, ‖ggOp m f p‖ ^ 2 := hih
        _ ≤ ((199 / 25 : ℝ) ^ 2) ^ t * (((199 / 25 : ℝ) ^ 2) * ∑ p, ‖f p‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hstep hc
        _ = ((199 / 25 : ℝ) ^ 2) ^ (t + 1) * ∑ p, ‖f p‖ ^ 2 := by ring

/-- Concrete non-vacuity and spectral-contraction witness on `ZMod 5 × ZMod 5`. -/
theorem ggOp_witness_mod_five :
    ∃ f : ZMod 5 × ZMod 5 → ℂ,
      (∑ p : ZMod 5 × ZMod 5, f p = 0) ∧
      (0 < ∑ p : ZMod 5 × ZMod 5, ‖f p‖ ^ 2) ∧
      (∑ p : ZMod 5 × ZMod 5, ‖ggOp 5 f p‖ ^ 2 ≤
        ((199 / 25 : ℝ) ^ 2) * ∑ p : ZMod 5 × ZMod 5, ‖f p‖ ^ 2) := by
  let f : ZMod 5 × ZMod 5 → ℂ := fun p ↦
    if p.1 = 1 then 1 else if p.1 = 2 then -1 else 0
  have hrow : ∀ u : ZMod 5, ∑ v : ZMod 5, f (u, v) =
      if u = 1 then 5 else if u = 2 then -5 else 0 := fun u ↦ by
    change (∑ _v : Fin 5, if u = 1 then (1 : ℂ) else if u = 2 then -1 else 0) = _
    rw [Fin.sum_univ_five]
    split_ifs <;> norm_num
  have hsum : ∑ p : ZMod 5 × ZMod 5, f p = 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hrow]
    have hsum5 : ∀ g : ZMod 5 → ℂ, (∑ u : ZMod 5, g u) = g 0 + g 1 + g 2 + g 3 + g 4 :=
      fun g ↦ Fin.sum_univ_five g
    rw [hsum5]
    simp only [show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
      show (2 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 1 by decide,
      show (3 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 1 by decide,
      show (4 : ZMod 5) ≠ 2 by decide, ↓reduceIte]
    norm_num
  have hpos : 0 < ∑ p : ZMod 5 × ZMod 5, ‖f p‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    have h1 : 0 < ‖f (1, 0)‖ ^ 2 := by simp [f]
    refine lt_of_lt_of_le h1 ?_
    refine le_trans (Finset.single_le_sum (fun v _ ↦ sq_nonneg ‖f (1, v)‖) (Finset.mem_univ 0)) ?_
    exact Finset.single_le_sum
      (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ sq_nonneg ‖f (u, v)‖) (Finset.mem_univ 1)
  exact ⟨f, hsum, hpos, ggOp_norm_sq_le hsum⟩

end ContractionAndPowers

end SimpleGraph
