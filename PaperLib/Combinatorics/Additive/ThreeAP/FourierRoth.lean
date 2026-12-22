module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Roth's Theorem on Three-Term Arithmetic Progressions via Fourier Density Increment

This module formalizes Roth's 1953 Fourier-analytic density increment proof for three-term
arithmetic progressions (`ThreeAPFree`) on `ℕ`:

1. **Interval Roth number (`PaperLib.Nat.maxThreeAPFreeIcc`)**: maximum cardinality of a
   `3`-AP-free subset of `{1, ..., N}` (`Finset.Icc 1 N`), equal to `rothNumberNat N` by
   translation.
2. **Single-step Fourier density increment (`PaperLib.Nat.exists_arithProg_density_increment`)**:
   if `A ⊆ Finset.range N` is `ThreeAPFree` with density `α = A.card / N > 0`, `4 ≤ α ^ 2 * N`,
   and `1 ≤ ⌊(α ^ 2 / 100) * Real.sqrt (2 * N + 1)⌋₊`, splitting `A` by parity in
   `ZMod (2 * N + 1)` yields a nonzero Fourier mode `‖f̂(r)‖ ≥ α ^ 2 * N / 4`, and Dirichlet
   approximation yields a progression `{x₀ + t * q | t < L} ⊆ Finset.range N` with
   `0 < q ≤ ⌊Real.sqrt (2 * N + 1)⌋₊` and density in `A` at least `α + α ^ 2 / 32`.
3. **Quantitative Roth's theorem (`PaperLib.Nat.exists_const_rothNumberNat_le_div_log_log`)**:
   iterating with `1 / α_k - 1 / α_{k+1} ≥ 1 / 33` yields `C > 0` with
   `(rothNumberNat N : ℝ) ≤ C * N / Real.log (Real.log N)` for all `N ≥ 16`, plus the
   `Finset.Icc 1 N` corollary
   `PaperLib.Nat.exists_const_card_le_div_log_log_of_threeAPFree_Icc` and concrete witnesses on
   `{1, 2, 4, 5} ⊆ Finset.Icc 1 16` and `{1, 2, 3}`.

## Main definitions

* `PaperLib.Nat.maxThreeAPFreeIcc`: maximum cardinality of a `3`-AP-free subset of `{1, ..., N}`.

## Main results

* `PaperLib.Nat.maxThreeAPFreeIcc_def`, `PaperLib.Nat.maxThreeAPFreeIcc_zero`,
  `PaperLib.Nat.maxThreeAPFreeIcc_le`, `PaperLib.Nat.maxThreeAPFreeIcc_spec`,
  `PaperLib.Nat.maxThreeAPFreeIcc_eq_rothNumberNat`,
  `PaperLib.Nat.card_le_maxThreeAPFreeIcc_of_threeAPFree`: basic API and equivalence with
  `rothNumberNat N`.
* `PaperLib.Nat.exists_arithProg_density_increment`: single-step Fourier density increment on a
  genuine arithmetic progression inside `Finset.range N`.
* `PaperLib.Nat.exists_const_rothNumberNat_le_div_log_log`: quantitative `O(N / log (log N))`
  Roth bound.
* `PaperLib.Nat.exists_const_card_le_div_log_log_of_threeAPFree_Icc`: `Finset.Icc 1 N`
  cardinality bound.
* `PaperLib.Nat.tendsto_rothNumberNat_div_atTop`,
  `PaperLib.Nat.tendsto_maxThreeAPFreeIcc_div_atTop`,
  `PaperLib.Nat.not_forall_linear_lower_bound_rothNumberNat`,
  `PaperLib.Nat.not_exists_threeAPFree_Icc_gt_rothNumberNat`: Roth's `o(N)` asymptotic limit and
  sharpness corollaries.
* `PaperLib.Nat.threeAPFree_witness_Icc_16`, `PaperLib.Nat.not_threeAPFree_one_two_three`:
  concrete positive and negative `ThreeAPFree` witnesses.

## References

* K. F. Roth (1953), *On certain sets of integers*, J. London Math. Soc. **28**, 104–109,
  DOI `10.1112/jlms/s1-28.1.104`.
* T. Tao and V. H. Vu (2006), *Additive Combinatorics*, Cambridge University Press,
  DOI `10.1017/cbo9780511755149`.
* Ernie Croot, Vsevolod F. Lev, Péter Pál Pach, *Past and future of the cap set problem*,
  arXiv:2408.02328 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.Nat

section MaxThreeAPFreeIcc

/-- The maximum cardinality of a `3`-AP-free subset of `{1, ..., N}` (`Finset.Icc 1 N`). -/
def maxThreeAPFreeIcc (N : ℕ) : ℕ :=
  addRothNumber (Finset.Icc 1 N)

/-- Definitional unfolding of `PaperLib.Nat.maxThreeAPFreeIcc`. -/
theorem maxThreeAPFreeIcc_def (N : ℕ) :
    maxThreeAPFreeIcc N = addRothNumber (Finset.Icc 1 N) := by
  rw [maxThreeAPFreeIcc]

/-- On `{1, ..., 0}` (the empty interval), `maxThreeAPFreeIcc 0 = 0`. -/
@[simp, grind =]
theorem maxThreeAPFreeIcc_zero : maxThreeAPFreeIcc 0 = 0 := by
  simp [maxThreeAPFreeIcc]

/-- Every `3`-AP-free subset of `Finset.Icc 1 N` has cardinality at most `N`. -/
theorem maxThreeAPFreeIcc_le (N : ℕ) : maxThreeAPFreeIcc N ≤ N := by
  rw [maxThreeAPFreeIcc_def]
  exact (addRothNumber_le _).trans (by simp)

/-- Witness subset `t ⊆ Finset.Icc 1 N` attaining `maxThreeAPFreeIcc N` while remaining
`ThreeAPFree`. -/
theorem maxThreeAPFreeIcc_spec (N : ℕ) :
    ∃ t ⊆ Finset.Icc 1 N, t.card = maxThreeAPFreeIcc N ∧ ThreeAPFree (t : Set ℕ) :=
  addRothNumber_spec (Finset.Icc 1 N)

/-- `PaperLib.Nat.maxThreeAPFreeIcc N` equals `rothNumberNat N` by translation of `{0, ..., N - 1}`
to `{1, ..., N}`. -/
theorem maxThreeAPFreeIcc_eq_rothNumberNat (N : ℕ) :
    maxThreeAPFreeIcc N = rothNumberNat N := by
  rw [maxThreeAPFreeIcc_def, ← Finset.Ico_succ_right_eq_Icc, addRothNumber_Ico]
  simp

/-- Any `ThreeAPFree` subset `A ⊆ Finset.Icc 1 N` satisfies `A.card ≤ maxThreeAPFreeIcc N`. -/
theorem card_le_maxThreeAPFreeIcc_of_threeAPFree {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hfree : ThreeAPFree (A : Set ℕ)) :
    A.card ≤ maxThreeAPFreeIcc N :=
  hfree.le_addRothNumber hA

end MaxThreeAPFreeIcc

section FourierStepHelpers

private noncomputable def zmodInd {M : ℕ} (S : Finset ℕ) (z : ZMod M) : ℝ :=
  if z.val ∈ S then 1 else 0

private noncomputable def zmodFourier {M : ℕ} [NeZero M] (u : ZMod M → ℝ) (r : ZMod M) : ℂ :=
  ∑ x : ZMod M, (u x : ℂ) * ZMod.stdAddChar (r * x)

private theorem sum_stdAddChar_mul_eq_ite {M : ℕ} [NeZero M] (v : ZMod M) :
    ∑ r : ZMod M, (ZMod.stdAddChar (r * v) : ℂ) = if v = 0 then (M : ℂ) else 0 := by
  have h := AddChar.sum_mulShift v (ZMod.isPrimitive_stdAddChar M)
  simp only [ZMod.card] at h
  simpa [mul_comm] using h

private theorem sum_sq_norm_zmodFourier {M : ℕ} [NeZero M] (u : ZMod M → ℝ) :
    ∑ r : ZMod M, ‖zmodFourier u r‖ ^ 2 = (M : ℝ) * ∑ x : ZMod M, u x ^ 2 := by
  apply Complex.ofReal_injective; push_cast
  have hterm : ∀ r : ZMod M, ((‖zmodFourier u r‖ : ℂ) ^ 2) =
      ∑ x : ZMod M, ∑ y : ZMod M, (u x : ℂ) * (u y : ℂ) * ZMod.stdAddChar (r * (x - y)) :=
    fun r ↦ by
      rw [← Complex.mul_conj']
      simp only [zmodFourier, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hconj : (starRingEnd ℂ) (ZMod.stdAddChar (r * y)) = ZMod.stdAddChar (-(r * y)) := by
        simpa using ((ZMod.stdAddChar (N := M)).map_neg_eq_conj (r * y)).symm
      rw [hconj, show r * (x - y) = r * x + (-(r * y)) by ring, AddChar.map_add_eq_mul]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hinner : ∀ x : ZMod M, ∑ r : ZMod M, ∑ y : ZMod M,
      (u x : ℂ) * (u y : ℂ) * ZMod.stdAddChar (r * (x - y)) = (M : ℂ) * (u x : ℂ) ^ 2 :=
    fun x ↦ by
      rw [Finset.sum_comm]
      have hsum_y : ∀ y : ZMod M, ∑ r : ZMod M,
          (u x : ℂ) * (u y : ℂ) * ZMod.stdAddChar (r * (x - y)) =
          if x = y then (M : ℂ) * (u x : ℂ) ^ 2 else 0 := fun y ↦ by
        rw [← Finset.mul_sum, sum_stdAddChar_mul_eq_ite]
        by_cases hxy : x = y
        · simp [hxy, sub_self]; ring
        · simp [hxy, sub_eq_zero]
      simp only [hsum_y, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner, ← Finset.mul_sum]

private theorem sum_zmodFourier_triple {M : ℕ} [NeZero M] (g h k : ZMod M → ℝ) :
    ∑ r : ZMod M, zmodFourier g r * zmodFourier h r * zmodFourier k (-2 * r) =
      (M : ℂ) * ∑ x : ZMod M, ∑ y : ZMod M, ∑ z : ZMod M,
        if x + y = 2 * z then (g x * h y * k z : ℂ) else 0 := by
  have hexp : ∀ r : ZMod M, zmodFourier g r * zmodFourier h r * zmodFourier k (-2 * r) =
      ∑ x : ZMod M, ∑ y : ZMod M, ∑ z : ZMod M,
        (g x * h y * k z : ℂ) * ZMod.stdAddChar (r * (x + y - 2 * z)) := fun r ↦ by
    rw [zmodFourier, zmodFourier, zmodFourier, mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [show r * (x + y - 2 * z) = r * x + r * y + (-2 * r) * z by ring,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  have h1 : ∑ x : ZMod M, ∑ r : ZMod M, ∑ y : ZMod M, ∑ z : ZMod M,
        (g x * h y * k z : ℂ) * ZMod.stdAddChar (r * (x + y - 2 * z)) =
      ∑ x : ZMod M, ∑ y : ZMod M, ∑ z : ZMod M,
        (g x * h y * k z : ℂ) * ∑ r : ZMod M, ZMod.stdAddChar (r * (x + y - 2 * z)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [sum_stdAddChar_mul_eq_ite]; split_ifs with hsub heq <;> simp_all [sub_eq_zero, mul_comm]

private theorem sum_zmodInd_mul {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range N)
    (w : ZMod (2 * N + 1) → ℂ) :
    ∑ z : ZMod (2 * N + 1), (zmodInd S z : ℂ) * w z =
      ∑ n ∈ S, w (n : ZMod (2 * N + 1)) := by
  have hlt : ∀ n ∈ S, n < 2 * N + 1 := fun n hn ↦ by have := Finset.mem_range.mp (hS hn); omega
  calc ∑ z : ZMod (2 * N + 1), (zmodInd S z : ℂ) * w z
      = ∑ z : ZMod (2 * N + 1), if z.val ∈ S then w z else 0 :=
        Finset.sum_congr rfl fun z _ ↦ by dsimp [zmodInd]; split_ifs <;> simp
    _ = ∑ z ∈ Finset.univ.filter (fun z : ZMod (2 * N + 1) ↦ z.val ∈ S), w z :=
        (Finset.sum_filter _ _).symm
    _ = ∑ n ∈ S, w (n : ZMod (2 * N + 1)) := by
        refine Finset.sum_bij (fun z _ ↦ z.val) (fun z hz ↦ (Finset.mem_filter.mp hz).2)
          (fun _ _ _ _ hab ↦ ZMod.val_injective _ hab) ?_ (fun z _ ↦ by rw [ZMod.natCast_zmod_val])
        intro n hn; refine ⟨(n : ZMod (2 * N + 1)), ?_, ZMod.val_natCast_of_lt (hlt n hn)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt (hlt n hn)]
        exact hn

private theorem sum_zmodInd_mul_real {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range N)
    (w : ZMod (2 * N + 1) → ℝ) :
    ∑ z : ZMod (2 * N + 1), zmodInd S z * w z = ∑ n ∈ S, w (n : ZMod (2 * N + 1)) := by
  apply Complex.ofReal_injective; push_cast; exact sum_zmodInd_mul hS (fun z ↦ (w z : ℂ))

private theorem zmodFourier_shift_avg {M : ℕ} [NeZero M] (u : ZMod M → ℝ) (r : ZMod M)
    (q L : ℕ) :
    ∑ x : ZMod M, (∑ t ∈ Finset.range L, (u (x + ((t * q : ℕ) : ZMod M)) : ℂ)) *
        ZMod.stdAddChar (r * x) =
      zmodFourier u r *
        ∑ t ∈ Finset.range L, ZMod.stdAddChar (-(r * ((t * q : ℕ) : ZMod M))) := by
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  set a : ZMod M := ((t * q : ℕ) : ZMod M)
  have hterm : ∀ x : ZMod M, (u (x + a) : ℂ) * ZMod.stdAddChar (r * x) =
      ((u (x + a) : ℂ) * ZMod.stdAddChar (r * (x + a))) * ZMod.stdAddChar (-(r * a)) := fun x ↦ by
    rw [mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
  simp_rw [hterm, ← Finset.sum_mul]
  rw [Fintype.sum_equiv (Equiv.addRight a)
    (fun x ↦ (u (x + a) : ℂ) * ZMod.stdAddChar (r * (x + a)))
    (fun y ↦ (u y : ℂ) * ZMod.stdAddChar (r * y)) (fun _ ↦ rfl), zmodFourier, mul_comm]

private theorem norm_stdAddChar_sub_one_le {M : ℕ} [NeZero M] (a m : ℤ) :
    ‖(ZMod.stdAddChar (a : ZMod M) : ℂ) - 1‖ ≤ 2 * Real.pi * |(a : ℝ) / (M : ℝ) - (m : ℝ)| := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [show (a : ZMod M) = ((a - m * (M : ℤ) : ℤ) : ZMod M) by simp, ZMod.stdAddChar_coe]
  set θ : ℝ := 2 * Real.pi * ((a : ℝ) / (M : ℝ) - (m : ℝ))
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((a - m * (M : ℤ) : ℤ) : ℂ) / (M : ℂ) =
      Complex.I * (θ : ℂ) from by push_cast [θ]; field_simp [hMC]]
  have hbound := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  rw [Real.norm_eq_abs] at hbound
  refine hbound.trans_eq ?_
  rw [show θ = 2 * Real.pi * ((a : ℝ) / (M : ℝ) - (m : ℝ)) from rfl, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]

private theorem two_mul_ne_zero_zmod {N : ℕ} {r : ZMod (2 * N + 1)} (hr : -2 * r = 0) :
    r = 0 := by
  have h2 : (2 : ZMod (2 * N + 1)) * ((N + 1 : ℕ) : ZMod (2 * N + 1)) = 1 := by
    simpa [Nat.cast_mul] using (by
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self,
        zero_add, Nat.cast_one] : ((2 * (N + 1) : ℕ) : ZMod (2 * N + 1)) = 1)
  calc r = (2 * ((N + 1 : ℕ) : ZMod (2 * N + 1))) * r := by rw [h2, one_mul]
    _ = -((N + 1 : ℕ) : ZMod (2 * N + 1)) * (-2 * r) := by ring
    _ = 0 := by rw [hr, mul_zero]

private theorem add_eq_two_mul_zmod_iff {N x y z : ℕ} (hx : x < N) (hy : y < N) (hz : z < N) :
    ((x : ZMod (2 * N + 1)) + (y : ZMod (2 * N + 1)) = 2 * (z : ZMod (2 * N + 1))) ↔
      x + y = 2 * z := by
  rw [← Nat.cast_add, show (2 : ZMod (2 * N + 1)) * (z : ZMod (2 * N + 1)) =
    ((2 * z : ℕ) : ZMod (2 * N + 1)) by push_cast; rfl]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this

private theorem triple_count_B_swap {N : ℕ} {B S : Finset ℕ}
    (hBN : B ⊆ Finset.range N) (hSN : S ⊆ Finset.range N) :
    ∑ x : ZMod (2 * N + 1), ∑ y : ZMod (2 * N + 1), ∑ z : ZMod (2 * N + 1),
        (if x + y = 2 * z then (zmodInd B x * zmodInd B y * zmodInd S z : ℂ) else 0) =
      ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ S,
        if (x : ZMod (2 * N + 1)) + (y : ZMod (2 * N + 1)) = 2 * (z : ZMod (2 * N + 1))
        then (1 : ℂ) else 0 := by
  have h1 : ∀ x : ZMod (2 * N + 1), ∑ y : ZMod (2 * N + 1), ∑ z : ZMod (2 * N + 1),
        (if x + y = 2 * z then (zmodInd B x * zmodInd B y * zmodInd S z : ℂ) else 0) =
      (zmodInd B x : ℂ) * ∑ y : ZMod (2 * N + 1), (zmodInd B y : ℂ) *
        ∑ z : ZMod (2 * N + 1), (zmodInd S z : ℂ) * (if x + y = 2 * z then (1 : ℂ) else 0) :=
    fun x ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_; split_ifs <;> simp [mul_assoc]
  simp_rw [h1]; rw [sum_zmodInd_mul hBN]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sum_zmodInd_mul hBN]; refine Finset.sum_congr rfl fun y _ ↦ sum_zmodInd_mul hSN _

private theorem triple_count_B_A {N : ℕ} {A B : Finset ℕ}
    (hAN : A ⊆ Finset.range N) (hBA : B ⊆ A) (hfree : ThreeAPFree (A : Set ℕ)) :
    ∑ x : ZMod (2 * N + 1), ∑ y : ZMod (2 * N + 1), ∑ z : ZMod (2 * N + 1),
        (if x + y = 2 * z then (zmodInd B x * zmodInd B y * zmodInd A z : ℂ) else 0) =
      (B.card : ℂ) := by
  have hBN : B ⊆ Finset.range N := hBA.trans hAN
  rw [triple_count_B_swap hBN hAN]
  have hinner : ∀ x ∈ B, ∀ y ∈ B,
      (∑ z ∈ A, if (x : ZMod (2 * N + 1)) + (y : ZMod (2 * N + 1)) = 2 * (z : ZMod (2 * N + 1))
          then (1 : ℂ) else 0) = if y = x then (1 : ℂ) else 0 := fun x hx y hy ↦ by
    have hxN := Finset.mem_range.mp (hBN hx); have hyN := Finset.mem_range.mp (hBN hy)
    have hterm : ∀ z ∈ A,
        (if (x : ZMod (2 * N + 1)) + (y : ZMod (2 * N + 1)) = 2 * (z : ZMod (2 * N + 1))
            then (1 : ℂ) else 0) = if z = x ∧ y = x then (1 : ℂ) else 0 := fun z hz ↦ by
      have hzN := Finset.mem_range.mp (hAN hz)
      by_cases h1 : (x : ZMod (2 * N + 1)) + (y : ZMod (2 * N + 1)) = 2 * (z : ZMod (2 * N + 1))
      · have h2 := (add_eq_two_mul_zmod_iff hxN hyN hzN).mp h1
        have hxz := hfree (hBA hx) hz (hBA hy) (by omega)
        have hyz := hfree.eq_right (hBA hx) hz (hBA hy) (by omega)
        simp [hxz, hyz, two_mul]
      · have h2 : ¬ (z = x ∧ y = x) := by
          rintro ⟨rfl, rfl⟩; exact h1 ((add_eq_two_mul_zmod_iff hxN hyN hzN).mpr (by omega))
        simp [h1, h2]
    rw [Finset.sum_congr rfl hterm]
    by_cases hyx : y = x <;> [subst hyx; skip] <;> simp [Finset.sum_ite_eq', hBA hx, *]
  calc ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ A,
        (if (x : ZMod (2 * N + 1)) + (y : ZMod (2 * N + 1)) = 2 * (z : ZMod (2 * N + 1))
          then (1 : ℂ) else 0)
      = ∑ x ∈ B, ∑ y ∈ B, if y = x then (1 : ℂ) else 0 :=
        Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hinner x hx y hy
    _ = (B.card : ℂ) := by simp [Finset.sum_ite_eq']

private theorem triple_count_B_range {N : ℕ} {B : Finset ℕ}
    (hBN : B ⊆ Finset.range N) (hpar : ∀ x ∈ B, ∀ y ∈ B, x % 2 = y % 2) :
    ∑ x : ZMod (2 * N + 1), ∑ y : ZMod (2 * N + 1), ∑ z : ZMod (2 * N + 1),
        (if x + y = 2 * z then
          (zmodInd B x * zmodInd B y * zmodInd (Finset.range N) z : ℂ) else 0) =
      (B.card : ℂ) ^ 2 := by
  rw [triple_count_B_swap hBN Subset.rfl]
  have hinner : ∀ x ∈ B, ∀ y ∈ B,
      (∑ z ∈ Finset.range N,
          if (x : ZMod (2 * N + 1)) + (y : ZMod (2 * N + 1)) = 2 * (z : ZMod (2 * N + 1))
          then (1 : ℂ) else 0) = 1 := fun x hx y hy ↦ by
    have hxN := Finset.mem_range.mp (hBN hx); have hyN := Finset.mem_range.mp (hBN hy)
    have hmod := hpar x hx y hy; set z₀ : ℕ := (x + y) / 2
    have hz₀_mem : z₀ ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hterm : ∀ z ∈ Finset.range N,
        (if (x : ZMod (2 * N + 1)) + (y : ZMod (2 * N + 1)) = 2 * (z : ZMod (2 * N + 1))
            then (1 : ℂ) else 0) = if z = z₀ then (1 : ℂ) else 0 := fun z hz ↦ by
      have hzN := Finset.mem_range.mp hz
      by_cases h1 : (x : ZMod (2 * N + 1)) + (y : ZMod (2 * N + 1)) = 2 * (z : ZMod (2 * N + 1))
      · have h2 := (add_eq_two_mul_zmod_iff hxN hyN hzN).mp h1
        have hzz₀ : z = z₀ := by omega
        simp [h1, hzz₀]
      · have h2 : z ≠ z₀ := fun h ↦ h1 ((add_eq_two_mul_zmod_iff hxN hyN hzN).mpr (by omega))
        simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hz₀_mem]
  exact (Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
    hinner x hx y hy).trans (by simp [sq])

private theorem parity_split_subset (A : Finset ℕ) :
    ∃ B ⊆ A, A.card ≤ 2 * B.card ∧ ∀ x ∈ B, ∀ y ∈ B, x % 2 = y % 2 := by
  let A₀ := A.filter fun x ↦ x % 2 = 0; let A₁ := A.filter fun x ↦ x % 2 = 1
  have hsplit : A = A₀ ∪ A₁ := by
    ext x; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]
    have h2 : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x; tauto
  have hdisj : Disjoint A₀ A₁ := Finset.disjoint_left.mpr fun x h0 h1 ↦ by
    simp only [A₀, A₁, Finset.mem_filter] at h0 h1; omega
  have hcard_eq : A.card = A₀.card + A₁.card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  by_cases h : A₁.card ≤ A₀.card <;>
    [refine ⟨A₀, Finset.filter_subset _ _, by omega, fun x hx y hy ↦ ?_⟩;
     refine ⟨A₁, Finset.filter_subset _ _, by omega, fun x hx y hy ↦ ?_⟩] <;>
    · simp only [A₀, A₁, Finset.mem_filter] at hx hy; omega

private theorem exists_nonzero_freq_large_fourier {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Finset.range N) (hfree : ThreeAPFree (A : Set ℕ))
    (hpos : 0 < (A.card : ℝ) / (N : ℝ)) (hN4 : 4 ≤ ((A.card : ℝ) / (N : ℝ)) ^ 2 * (N : ℝ)) :
    let α : ℝ := (A.card : ℝ) / (N : ℝ)
    let f : ZMod (2 * N + 1) → ℝ := fun z ↦ zmodInd A z - α * zmodInd (Finset.range N) z
    (∑ z : ZMod (2 * N + 1), f z = 0) ∧
    ∃ r : ZMod (2 * N + 1), r ≠ 0 ∧ α ^ 2 * (N : ℝ) / 4 ≤ ‖zmodFourier f r‖ := by
  have hNpos : 0 < N := _root_.Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
  let α : ℝ := (A.card : ℝ) / (N : ℝ)
  let M : ℕ := 2 * N + 1
  let f : ZMod M → ℝ := fun z ↦ zmodInd A z - α * zmodInd (Finset.range N) z
  have hf_sum : ∑ z : ZMod M, f z = 0 := by
    have h1 : ∑ z : ZMod M, zmodInd A z = (A.card : ℝ) := by
      simpa using sum_zmodInd_mul_real hAN (fun _ ↦ (1 : ℝ))
    have h2 : ∑ z : ZMod M, zmodInd (Finset.range N) z = (N : ℝ) := by
      simpa using sum_zmodInd_mul_real (Subset.refl (Finset.range N)) (fun _ ↦ (1 : ℝ))
    simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
    dsimp only [α]; field_simp [(_root_.Nat.cast_ne_zero (R := ℝ)).mpr hNpos.ne']; ring
  refine ⟨hf_sum, ?_⟩
  obtain ⟨B, hBA, hBcard2, hpar⟩ := parity_split_subset A
  have hApos : 0 < A.card := _root_.Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
  have hBpos : 0 < B.card := by omega
  have hBN : B ⊆ Finset.range N := hBA.trans hAN
  have hf0 : zmodFourier f 0 = 0 := by
    simp only [zmodFourier, zero_mul, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum,
      hf_sum, Complex.ofReal_zero]
  have htriple :
      ∑ r ∈ (Finset.univ : Finset (ZMod M)).erase 0,
          zmodFourier (zmodInd B) r * zmodFourier (zmodInd B) r * zmodFourier f (-2 * r) =
        (M : ℂ) * ((B.card : ℂ) - (α : ℂ) * (B.card : ℂ) ^ 2) := by
    have hsplit_f : ∀ r : ZMod M, zmodFourier f r = zmodFourier (zmodInd A) r -
        (α : ℂ) * zmodFourier (zmodInd (Finset.range N)) r := fun r ↦ by
      simp only [zmodFourier, f, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    have hfull : ∑ r : ZMod M, zmodFourier (zmodInd B) r * zmodFourier (zmodInd B) r *
          zmodFourier f (-2 * r) = (M : ℂ) * ((B.card : ℂ) - (α : ℂ) * (B.card : ℂ) ^ 2) := by
      simp_rw [hsplit_f, mul_sub, Finset.sum_sub_distrib]
      have hpull : ∑ r : ZMod M, zmodFourier (zmodInd B) r * zmodFourier (zmodInd B) r *
            ((α : ℂ) * zmodFourier (zmodInd (Finset.range N)) (-2 * r)) =
          (α : ℂ) * ∑ r : ZMod M, zmodFourier (zmodInd B) r * zmodFourier (zmodInd B) r *
            zmodFourier (zmodInd (Finset.range N)) (-2 * r) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, sum_zmodFourier_triple, sum_zmodFourier_triple, triple_count_B_A hAN hBA hfree,
        triple_count_B_range hBN hpar]; ring
    have h0 : zmodFourier (zmodInd (M := M) B) 0 * zmodFourier (zmodInd (M := M) B) 0 *
        zmodFourier f (-2 * 0) = 0 := by
      have h20 : (-2 * 0 : ZMod M) = 0 := by ring
      rw [h20, hf0, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod M)), h0, zero_add] at hfull
    exact hfull
  have hαB : 2 ≤ α * (B.card : ℝ) := by
    have h1 : (A.card : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hBcard2
    have h2 : α * (N : ℝ) = (A.card : ℝ) := by
      dsimp only [α]; field_simp [(_root_.Nat.cast_ne_zero (R := ℝ)).mpr hNpos.ne']
    nlinarith [show (0 : ℝ) < α from hpos]
  have hnorm_lhs : (M : ℝ) * (α * (B.card : ℝ) ^ 2 - (B.card : ℝ)) =
      ‖(M : ℂ) * ((B.card : ℂ) - (α : ℂ) * (B.card : ℂ) ^ 2)‖ := by
    rw [show (M : ℂ) * ((B.card : ℂ) - (α : ℂ) * (B.card : ℂ) ^ 2) =
        -(((M : ℝ) * (α * (B.card : ℝ) ^ 2 - (B.card : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have hB_posR : (0 : ℝ) < B.card := by exact_mod_cast hBpos
    rw [show α * (B.card : ℝ) ^ 2 - (B.card : ℝ) = (B.card : ℝ) * (α * (B.card : ℝ) - 1) by ring]
    exact mul_nonneg (by exact_mod_cast Nat.zero_le M) (mul_nonneg hB_posR.le (by linarith))
  have herase_ne : ((Finset.univ : Finset (ZMod M)).erase 0).Nonempty :=
    ⟨1, Finset.mem_erase.mpr ⟨fun h1 ↦ by
      have hv1 : (1 : ZMod M).val = 1 := ZMod.val_natCast_of_lt (by omega : 1 < M)
      have hv0 : (0 : ZMod M).val = 0 := ZMod.val_zero
      have := congrArg ZMod.val h1; omega, Finset.mem_univ _⟩⟩
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := Finset.exists_mem_eq_sup' herase_ne
    fun r : ZMod M ↦ ‖zmodFourier f r‖
  have hle_max : ∀ r ∈ (Finset.univ : Finset (ZMod M)).erase 0,
      ‖zmodFourier f (-2 * r)‖ ≤ ‖zmodFourier f r₀‖ := fun r hr ↦ by
    rw [← hr₀_max]
    exact Finset.le_sup' (fun s : ZMod M ↦ ‖zmodFourier f s‖) (Finset.mem_erase.mpr
      ⟨fun h0 ↦ (Finset.mem_erase.mp hr).1 (two_mul_ne_zero_zmod h0), Finset.mem_univ _⟩)
  have hparseval : ∑ r ∈ (Finset.univ : Finset (ZMod M)).erase 0,
      ‖zmodFourier (zmodInd B) r‖ ^ 2 ≤ (M : ℝ) * (B.card : ℝ) := by
    have hB_sum : ∑ x : ZMod M, zmodInd B x ^ 2 = (B.card : ℝ) := by
      simp_rw [show ∀ x : ZMod M, zmodInd B x ^ 2 = zmodInd B x * 1 from fun x ↦ by
        simp only [zmodInd]; split_ifs <;> norm_num]
      simpa using sum_zmodInd_mul_real hBN (fun _ ↦ (1 : ℝ))
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
      (by rw [sum_sq_norm_zmodFourier, hB_sum])
  have hmain : (M : ℝ) * (α * (B.card : ℝ) ^ 2 - (B.card : ℝ)) ≤
      ‖zmodFourier f r₀‖ * ((M : ℝ) * (B.card : ℝ)) := by
    calc (M : ℝ) * (α * (B.card : ℝ) ^ 2 - (B.card : ℝ))
        = ‖∑ r ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            zmodFourier (zmodInd B) r * zmodFourier (zmodInd B) r * zmodFourier f (-2 * r)‖ := by
          rw [htriple, hnorm_lhs]
      _ ≤ ∑ r ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            ‖zmodFourier f r₀‖ * ‖zmodFourier (zmodInd B) r‖ ^ 2 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ by
            rw [norm_mul, norm_mul, ← sq, mul_comm (‖zmodFourier (zmodInd B) r‖ ^ 2)]
            exact mul_le_mul_of_nonneg_right (hle_max r hr) (sq_nonneg _))
      _ = ‖zmodFourier f r₀‖ * ∑ r ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            ‖zmodFourier (zmodInd B) r‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖zmodFourier f r₀‖ * ((M : ℝ) * (B.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hparseval (norm_nonneg _)
  have hαB_sub : α * (B.card : ℝ) - 1 ≤ ‖zmodFourier f r₀‖ :=
    le_of_mul_le_mul_left (by linarith) (by positivity : 0 < (M : ℝ) * (B.card : ℝ))
  have hα2 : α ^ 2 * (N : ℝ) / 2 ≤ α * (B.card : ℝ) := by
    have hB2R : (A.card : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hBcard2
    have hB_half : (A.card : ℝ) / 2 ≤ (B.card : ℝ) := by linarith
    calc α ^ 2 * (N : ℝ) / 2 = α * ((α * (N : ℝ)) / 2) := by ring
      _ = α * ((A.card : ℝ) / 2) := by
          congr 2; dsimp only [α]; field_simp [(_root_.Nat.cast_ne_zero (R := ℝ)).mpr hNpos.ne']
      _ ≤ α * (B.card : ℝ) := mul_le_mul_of_nonneg_left hB_half hpos.le
  exact ⟨r₀, (Finset.mem_erase.mp hr₀_mem).1, by linarith [hN4, hα2, hαB_sub]⟩

private theorem sqrt_two_mul_add_one_ge_hundred {N : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hL : 1 ≤ ⌊(α ^ 2 / 100) * Real.sqrt (2 * (N : ℝ) + 1)⌋₊) :
    (100 : ℝ) ≤ Real.sqrt (2 * (N : ℝ) + 1) := by
  have hL_real : (1 : ℝ) ≤ (α ^ 2 / 100) * Real.sqrt (2 * (N : ℝ) + 1) :=
    (by exact_mod_cast hL : (1 : ℝ) ≤
      (⌊(α ^ 2 / 100) * Real.sqrt (2 * (N : ℝ) + 1)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hα2 : α ^ 2 ≤ 1 := by nlinarith
  have h100 : (1 : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ) + 1) :=
    hL_real.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  linarith

private theorem exists_good_step_dirichlet {N : ℕ} (r : ZMod (2 * N + 1)) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 1 ≤ ⌊(α ^ 2 / 100) * Real.sqrt (2 * (N : ℝ) + 1)⌋₊) :
    let M : ℕ := 2 * N + 1
    let L : ℕ := ⌊(α ^ 2 / 100) * Real.sqrt (M : ℝ)⌋₊
    ∃ q : ℕ, 0 < q ∧ q ≤ ⌊Real.sqrt (M : ℝ)⌋₊ ∧
      (L : ℝ) * (92 / 100 : ℝ) ≤
        ‖∑ t ∈ Finset.range L, ZMod.stdAddChar (-(r * ((t * q : ℕ) : ZMod M)))‖ := by
  let M : ℕ := 2 * N + 1; let K : ℕ := ⌊Real.sqrt (M : ℝ)⌋₊
  let L : ℕ := ⌊(α ^ 2 / 100) * Real.sqrt (M : ℝ)⌋₊
  have hsqrtM_ge : (100 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    simpa [M] using sqrt_two_mul_add_one_ge_hundred hα0.le hα1 hL
  have hK_pos : 0 < K := by rw [Nat.floor_pos]; linarith
  obtain ⟨j, k, hk_pos, hk_le, happrox⟩ :=
    Real.exists_int_int_abs_mul_sub_le ((r.val : ℝ) / (M : ℝ)) hK_pos
  have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := by linarith
  let q : ℕ := k.toNat
  have happrox_q : |(q : ℝ) * ((r.val : ℝ) / (M : ℝ)) - (j : ℝ)| < 1 / Real.sqrt (M : ℝ) := by
    rw [show (k : ℝ) = (q : ℝ) by exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm] at happrox
    exact happrox.trans_lt (one_div_lt_one_div_of_lt hsqrtM_pos (Nat.lt_floor_add_one _))
  have hterm : ∀ t ∈ Finset.range L,
      ‖(ZMod.stdAddChar (-(r * ((t * q : ℕ) : ZMod M))) : ℂ) - 1‖ ≤ (8 / 100 : ℝ) := fun t ht ↦ by
    have hconj : ‖(ZMod.stdAddChar (-(r * ((t * q : ℕ) : ZMod M))) : ℂ) - 1‖ =
        ‖(ZMod.stdAddChar (r * ((t * q : ℕ) : ZMod M)) : ℂ) - 1‖ := by
      rw [show (ZMod.stdAddChar (-(r * ((t * q : ℕ) : ZMod M))) : ℂ) - 1 =
          starRingEnd ℂ ((ZMod.stdAddChar (r * ((t * q : ℕ) : ZMod M)) : ℂ) - 1) from by
        rw [map_sub, map_one]; congr 1
        simpa using (ZMod.stdAddChar (N := M)).map_neg_eq_conj (r * ((t * q : ℕ) : ZMod M)),
        RCLike.norm_conj]
    rw [hconj, show r * ((t * q : ℕ) : ZMod M) = (((t * q * r.val : ℕ) : ℤ) : ZMod M) by
      push_cast; rw [ZMod.natCast_zmod_val]; ring]
    have hdist : |(((t * q * r.val : ℕ) : ℤ) : ℝ) / (M : ℝ) - (((t : ℤ) * j : ℤ) : ℝ)| =
        (t : ℝ) * |(q : ℝ) * ((r.val : ℝ) / (M : ℝ)) - (j : ℝ)| := by
      push_cast; rw [show (t : ℝ) * (q : ℝ) * (r.val : ℝ) / (M : ℝ) - (t : ℝ) * (j : ℝ) =
        (t : ℝ) * ((q : ℝ) * ((r.val : ℝ) / (M : ℝ)) - (j : ℝ)) by ring,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg t)]
    have hL_le : (L : ℝ) ≤ (α ^ 2 / 100) * Real.sqrt (M : ℝ) := Nat.floor_le (by positivity)
    have ht_le : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_range.mp ht).le
    have hpi : 2 * Real.pi / 100 * α ^ 2 ≤ (8 / 100 : ℝ) := by
      have hpi4 := Real.pi_lt_four; have hα2 : α ^ 2 ≤ 1 := by nlinarith
      nlinarith
    calc ‖(ZMod.stdAddChar (((t * q * r.val : ℕ) : ℤ) : ZMod M) : ℂ) - 1‖
        ≤ 2 * Real.pi * ((t : ℝ) * |(q : ℝ) * ((r.val : ℝ) / (M : ℝ)) - (j : ℝ)|) := by
          rw [← hdist]; exact norm_stdAddChar_sub_one_le _ _
      _ ≤ 2 * Real.pi * ((L : ℝ) * (1 / Real.sqrt (M : ℝ))) := mul_le_mul_of_nonneg_left
          (mul_le_mul ht_le happrox_q.le (abs_nonneg _) (Nat.cast_nonneg L)) (by positivity)
      _ ≤ 2 * Real.pi * (((α ^ 2 / 100) * Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hL_le (by positivity)) (by positivity)
      _ = (2 * Real.pi / 100) * α ^ 2 := by field_simp [hsqrtM_pos.ne']
      _ ≤ 8 / 100 := hpi
  have hdiff : ‖(∑ t ∈ Finset.range L, (ZMod.stdAddChar (-(r * ((t * q : ℕ) : ZMod M))) : ℂ)) -
        (L : ℂ)‖ ≤ (L : ℝ) * (8 / 100 : ℝ) := by
    rw [show (∑ t ∈ Finset.range L, (ZMod.stdAddChar (-(r * ((t * q : ℕ) : ZMod M))) : ℂ)) -
        (L : ℂ) = ∑ t ∈ Finset.range L, ((ZMod.stdAddChar (-(r * ((t * q : ℕ) : ZMod M))) : ℂ) -
          1) from by rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t ht ↦ hterm t ht).trans_eq (by simp))
  have hq_le' : q ≤ ⌊Real.sqrt (M : ℝ)⌋₊ := by dsimp only [K] at *; omega
  refine ⟨q, by omega, hq_le', ?_⟩
  have h1 := norm_sub_norm_le (L : ℂ)
    (∑ t ∈ Finset.range L, (ZMod.stdAddChar (-(r * ((t * q : ℕ) : ZMod M))) : ℂ))
  rw [Complex.norm_natCast, norm_sub_rev] at h1; linarith

private theorem card_filter_arithProg (A : Finset ℕ) (x₀ : ℕ) {q : ℕ} (hq : 0 < q) (L : ℕ) :
    ((Finset.range L).filter fun t ↦ x₀ + t * q ∈ A).card =
      (A.filter fun y ↦ ∃ t < L, y = x₀ + t * q).card := by
  refine Finset.card_bij (fun t _ ↦ x₀ + t * q) ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_filter] at ht
    exact Finset.mem_filter.mpr ⟨ht.2, t, Finset.mem_range.mp ht.1, rfl⟩
  · intro _ _ _ _ heq; have : q ≠ 0 := hq.ne'; nlinarith
  · intro y hy; rw [Finset.mem_filter] at hy; obtain ⟨hyA, t, ht_lt, rfl⟩ := hy
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, hyA⟩, rfl⟩

private theorem boundary_max_sum_le {N q L : ℕ} {A : Finset ℕ} {α : ℝ}
    (hAN : A ⊆ Finset.range N) (hα0 : 0 < α)
    (hLq : (L : ℝ) * (q : ℝ) ≤ (α ^ 2 / 100) * ((2 * N + 1 : ℕ) : ℝ)) :
    let M : ℕ := 2 * N + 1
    let f : ZMod M → ℝ := fun z ↦ zmodInd A z - α * zmodInd (Finset.range N) z
    let g : ZMod M → ℝ := fun x ↦ ∑ t ∈ Finset.range L, f (x + ((t * q : ℕ) : ZMod M))
    let interior : Finset (ZMod M) := Finset.univ.filter fun x ↦ x.val + (L - 1) * q < N
    (∑ x : ZMod M, max (g x) 0) - ∑ x ∈ interior, max (g x) 0 ≤
      (2 / 100 : ℝ) * α ^ 2 * (M : ℝ) * (L : ℝ) := by
  let M : ℕ := 2 * N + 1; let f : ZMod M → ℝ := fun z ↦ zmodInd A z - α * zmodInd (Finset.range N) z
  let g : ZMod M → ℝ := fun x ↦ ∑ t ∈ Finset.range L, f (x + ((t * q : ℕ) : ZMod M))
  let interior : Finset (ZMod M) := Finset.univ.filter fun x ↦ x.val + (L - 1) * q < N
  let exterior : Finset (ZMod M) := Finset.univ.filter fun x ↦ N ≤ x.val ∧ x.val + (L - 1) * q < M
  let boundary : Finset (ZMod M) := Finset.univ.filter fun x ↦
      ¬ (x.val + (L - 1) * q < N) ∧ ¬ (N ≤ x.val ∧ x.val + (L - 1) * q < M)
  have hext_zero : ∀ x ∈ exterior, g x = 0 := fun x hx ↦ by
    obtain ⟨_, hxN, hxM⟩ := Finset.mem_filter.mp hx
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hsum_lt : x.val + t * q < M := by
      have ht_le : t ≤ L - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp ht); nlinarith
    have hval : (x + ((t * q : ℕ) : ZMod M)).val = x.val + t * q := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_add, ZMod.val_natCast_of_lt hsum_lt]
    have hnot_range : (x + ((t * q : ℕ) : ZMod M)).val ∉ Finset.range N := by
      rw [Finset.mem_range]; omega
    have hnot_A : (x + ((t * q : ℕ) : ZMod M)).val ∉ A := fun hm ↦ hnot_range (hAN hm)
    simp only [f, zmodInd, hnot_A, hnot_range, ↓reduceIte, mul_zero, sub_self]
  have hbd_card : boundary.card ≤ 2 * (L * q) := by
    let T : Finset ℕ := Finset.Ico (N - (L - 1) * q) N ∪ Finset.Ico (M - (L - 1) * q) M
    have hsub : boundary.image ZMod.val ⊆ T := fun v hv ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨_, hni, hne⟩ := Finset.mem_filter.mp hx; have hxM := x.val_lt
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
      by_cases hxN : x.val < N <;> [left; right] <;> omega
    have hu := Finset.card_union_le (Finset.Ico (N - (L - 1) * q) N)
      (Finset.Ico (M - (L - 1) * q) M)
    rw [Nat.card_Ico, Nat.card_Ico] at hu
    have h1 : (L - 1) * q ≤ L * q := Nat.mul_le_mul_right q (Nat.sub_le L 1)
    rw [← Finset.card_image_of_injective boundary (ZMod.val_injective M)]
    exact (Finset.card_le_card hsub).trans (by dsimp only [T] at *; omega)
  have hg_le_L : ∀ x : ZMod M, max (g x) 0 ≤ (L : ℝ) := fun x ↦ by
    have hsum : g x ≤ (L : ℝ) :=
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun t _ ↦ by
        dsimp only [f, zmodInd]; split_ifs <;> linarith).trans_eq (by simp)
    exact max_le hsum (Nat.cast_nonneg L)
  have hpart : ∑ x : ZMod M, max (g x) 0 =
      ∑ x ∈ interior, max (g x) 0 + ∑ x ∈ exterior, max (g x) 0 +
        ∑ x ∈ boundary, max (g x) 0 := by
    have hdisj1 : Disjoint interior exterior := Finset.disjoint_left.mpr fun x hi he ↦ by
      simp only [interior, exterior, Finset.mem_filter] at hi he; omega
    have hdisj2 : Disjoint (interior ∪ exterior) boundary :=
      Finset.disjoint_left.mpr fun x h hb ↦ by
        simp only [interior, exterior, boundary, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and] at h hb
        rcases h with h1 | h2 <;> [exact hb.1 h1; exact hb.2 h2]
    have huniv : Finset.univ = interior ∪ exterior ∪ boundary := by
      ext x; simp only [interior, exterior, boundary, Finset.mem_univ, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]; tauto
    rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hext_max : ∑ x ∈ exterior, max (g x) 0 = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [hext_zero x hx, max_self]
  have hbd_sum : ∑ x ∈ boundary, max (g x) 0 ≤ (2 / 100 : ℝ) * α ^ 2 * (M : ℝ) * (L : ℝ) := by
    calc ∑ x ∈ boundary, max (g x) 0 ≤ (boundary.card : ℝ) * (L : ℝ) :=
          (Finset.sum_le_sum fun x _ ↦ hg_le_L x).trans_eq (by simp)
      _ ≤ (2 * ((L : ℝ) * (q : ℝ))) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hbd_card) (Nat.cast_nonneg L)
      _ ≤ (2 * ((α ^ 2 / 100) * (M : ℝ))) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLq zero_le_two) (Nat.cast_nonneg L)
      _ = (2 / 100 : ℝ) * α ^ 2 * (M : ℝ) * (L : ℝ) := by ring
  linarith

end FourierStepHelpers

section SingleStepDensityIncrement

/-- **Single-step Fourier density increment**: if `A ⊆ Finset.range N` is `ThreeAPFree` with
density `α = A.card / N > 0`, `4 ≤ α ^ 2 * N`, and `L = ⌊(α ^ 2 / 100) * √(2 * N + 1)⌋₊ ≥ 1`,
then there exists an arithmetic progression `{x₀ + t * q | t < L} ⊆ Finset.range N` with
`0 < q ≤ ⌊√(2 * N + 1)⌋₊` whose density inside `A` is at least `α + α ^ 2 / 32`. -/
theorem exists_arithProg_density_increment {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Finset.range N) (hfree : ThreeAPFree (A : Set ℕ))
    (hpos : 0 < (A.card : ℝ) / (N : ℝ))
    (hL : 1 ≤ ⌊(((A.card : ℝ) / (N : ℝ)) ^ 2 / 100) * Real.sqrt (2 * (N : ℝ) + 1)⌋₊)
    (hN : 4 ≤ ((A.card : ℝ) / (N : ℝ)) ^ 2 * (N : ℝ)) :
    let α : ℝ := (A.card : ℝ) / (N : ℝ)
    ∃ x₀ q L : ℕ, 0 < q ∧ q ≤ Nat.floor (Real.sqrt (2 * (N : ℝ) + 1)) ∧
      L = ⌊(α ^ 2 / 100) * Real.sqrt (2 * (N : ℝ) + 1)⌋₊ ∧
      (∀ t < L, x₀ + t * q < N) ∧
      (α + α ^ 2 / 32) * (L : ℝ) ≤
        ((A.filter fun y ↦ ∃ t < L, y = x₀ + t * q).card : ℝ) := by
  have hNpos : 0 < N := _root_.Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
  let α : ℝ := (A.card : ℝ) / (N : ℝ); let M : ℕ := 2 * N + 1
  let L : ℕ := ⌊(α ^ 2 / 100) * Real.sqrt (M : ℝ)⌋₊
  have hα_le : α ≤ 1 := (div_le_one (by exact_mod_cast hNpos)).mpr
    (by exact_mod_cast (Finset.card_le_card hAN).trans_eq (Finset.card_range N))
  have hN_ge : 5000 ≤ N := by
    have hsqrtM_ge : (100 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      simpa [M] using sqrt_two_mul_add_one_ge_hundred hpos.le hα_le hL
    have hsq : (10000 : ℝ) ≤ (M : ℝ) := by
      calc (10000 : ℝ) = (100 : ℝ) ^ 2 := by norm_num
        _ ≤ Real.sqrt (M : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hsqrtM_ge 2
        _ = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M)
    have hM_ge : 10000 ≤ M := by exact_mod_cast hsq
    omega
  let f : ZMod M → ℝ := fun z ↦ zmodInd A z - α * zmodInd (Finset.range N) z
  obtain ⟨hf_sum, r, _, hr_large⟩ := exists_nonzero_freq_large_fourier hAN hfree hpos hN
  obtain ⟨q, hq_pos, hq_le, hdir⟩ := exists_good_step_dirichlet r hpos hα_le hL
  let g : ZMod M → ℝ := fun x ↦ ∑ t ∈ Finset.range L, f (x + ((t * q : ℕ) : ZMod M))
  have hg_sum_zero : ∑ x : ZMod M, g x = 0 := by
    simp only [g]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [Fintype.sum_equiv (Equiv.addRight ((t * q : ℕ) : ZMod M))
      (fun x ↦ f (x + ((t * q : ℕ) : ZMod M))) f (fun _ ↦ rfl), hf_sum]
  have hg_pos_sum :
      (α ^ 2 * (N : ℝ) / 8) * ((L : ℝ) * (92 / 100 : ℝ)) ≤ ∑ x : ZMod M, max (g x) 0 := by
    have hmod_le : ‖∑ x : ZMod M, (g x : ℂ) * ZMod.stdAddChar (r * x)‖ ≤ ∑ x : ZMod M, |g x| :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ by
        rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_eq_abs])
    have havg : ∑ x : ZMod M, (g x : ℂ) * ZMod.stdAddChar (r * x) = zmodFourier f r *
        ∑ t ∈ Finset.range L, ZMod.stdAddChar (-(r * ((t * q : ℕ) : ZMod M))) := by
      simpa [g, Complex.ofReal_sum] using zmodFourier_shift_avg f r q L
    have hg_abs_ge : (α ^ 2 * (N : ℝ) / 4) * ((L : ℝ) * (92 / 100 : ℝ)) ≤ ∑ x : ZMod M, |g x| :=
      (mul_le_mul hr_large hdir (by positivity) (norm_nonneg _)).trans
        (by rw [← norm_mul, ← havg]; exact hmod_le)
    have h2 : ∑ x : ZMod M, (2 * max (g x) 0 : ℝ) = ∑ x : ZMod M, |g x| := by
      calc ∑ x : ZMod M, 2 * max (g x) 0 = ∑ x : ZMod M, (|g x| + g x) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rcases le_total (g x) 0 with hx | hx
              · rw [max_eq_right hx, abs_of_nonpos hx]; ring
              · rw [max_eq_left hx, abs_of_nonneg hx]; ring
        _ = ∑ x : ZMod M, |g x| := by rw [Finset.sum_add_distrib, hg_sum_zero, add_zero]
    rw [← Finset.mul_sum] at h2; linarith
  have hLq_le : (L : ℝ) * (q : ℝ) ≤ (α ^ 2 / 100) * (M : ℝ) := by
    have hL_le : (L : ℝ) ≤ (α ^ 2 / 100) * Real.sqrt (M : ℝ) := Nat.floor_le (by positivity)
    have hq_leR : (q : ℝ) ≤ Real.sqrt (M : ℝ) :=
      (by exact_mod_cast hq_le : (q : ℝ) ≤ (⌊Real.sqrt (M : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (Real.sqrt_nonneg _))
    exact (mul_le_mul hL_le hq_leR (Nat.cast_nonneg q) (by positivity)).trans_eq
      (by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg M)])
  let interior : Finset (ZMod M) := Finset.univ.filter fun x ↦ x.val + (L - 1) * q < N
  have hinter_ne : interior.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hα2 : α ^ 2 ≤ 1 := by nlinarith
    have hM_eq : (M : ℝ) = 2 * (N : ℝ) + 1 := by push_cast [M]; rfl
    have h1 : (L * q : ℝ) ≤ (1 / 100 : ℝ) * (2 * (N : ℝ) + 1) := by
      rw [← hM_eq]
      exact hLq_le.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M))
    have hN_real : (5000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    have hLq_nat : L * q < N := by exact_mod_cast (show (L * q : ℝ) < (N : ℝ) by linarith)
    rw [ZMod.val_zero, zero_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right q (Nat.sub_le L 1)) hLq_nat⟩⟩
  have hinter_sum : (α ^ 2 / 32 : ℝ) * (M : ℝ) * (L : ℝ) ≤ ∑ x ∈ interior, max (g x) 0 := by
    have h5000 : (5000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    have hN_ge_M : (5000 / 10001 : ℝ) * (M : ℝ) ≤ (N : ℝ) := by push_cast [M]; linarith
    have h2 := mul_le_mul_of_nonneg_right
      (by norm_num : (1 / 32 : ℝ) ≤ (5000 / 10001 / 8) * (92 / 100) - (2 / 100))
      (by positivity : 0 ≤ α ^ 2 * (M : ℝ) * (L : ℝ))
    have hmul := mul_le_mul_of_nonneg_right hN_ge_M
      (by positivity : 0 ≤ α ^ 2 / 8 * ((L : ℝ) * (92 / 100 : ℝ)))
    linarith [hg_pos_sum, boundary_max_sum_le hAN hpos hLq_le]
  have hex_x : ∃ x ∈ interior, (α ^ 2 / 32 : ℝ) * (L : ℝ) ≤ max (g x) 0 := by
    by_contra hno; push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty hinter_ne hno
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hcard_le : (interior.card : ℝ) ≤ (M : ℝ) := by
      have : interior.card ≤ Fintype.card (ZMod M) := Finset.card_le_univ interior
      rw [ZMod.card] at this; exact_mod_cast this
    have := mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ (α ^ 2 / 32 : ℝ) * L)
    linarith
  obtain ⟨x, hx_int, hx_ge⟩ := hex_x
  have hgx_ge : (α ^ 2 / 32 : ℝ) * (L : ℝ) ≤ g x := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hpos_rhs : 0 < (α ^ 2 / 32 : ℝ) * (L : ℝ) := by positivity
    rcases le_total (g x) 0 with h0 | h0 <;>
      [rw [max_eq_right h0] at hx_ge; rwa [max_eq_left h0] at hx_ge]
    linarith
  have hx_bound : x.val + (L - 1) * q < N := (Finset.mem_filter.mp hx_int).2
  have hprog_lt : ∀ t < L, x.val + t * q < N := fun t ht ↦ by
    have ht_le : t ≤ L - 1 := Nat.le_sub_one_of_lt ht; nlinarith
  have hgx_eq : g x = ((A.filter fun y ↦ ∃ t < L, y = x.val + t * q).card : ℝ) - α * (L : ℝ) := by
    have hterm : ∀ t ∈ Finset.range L, f (x + ((t * q : ℕ) : ZMod M)) =
        (if x.val + t * q ∈ A then (1 : ℝ) else 0) - α := fun t ht ↦ by
      have hmem : x.val + t * q ∈ Finset.range N :=
        Finset.mem_range.mpr (hprog_lt t (Finset.mem_range.mp ht))
      have hval : (x + ((t * q : ℕ) : ZMod M)).val = x.val + t * q := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_add,
          ZMod.val_natCast_of_lt (by have := Finset.mem_range.mp hmem; omega)]
      simp only [f, zmodInd, hval, hmem, ↓reduceIte, mul_one]
    calc g x = (∑ t ∈ Finset.range L, if x.val + t * q ∈ A then (1 : ℝ) else 0) -
          ∑ _t ∈ Finset.range L, α :=
        (Finset.sum_congr rfl hterm).trans (Finset.sum_sub_distrib _ _)
      _ = ((A.filter fun y ↦ ∃ t < L, y = x.val + t * q).card : ℝ) - α * (L : ℝ) := by
          rw [Finset.sum_boole, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_comm (L : ℝ) α, card_filter_arithProg A x.val hq_pos L]
  refine ⟨x.val, q, L, hq_pos, ?_, by dsimp only [L, M]; push_cast; rfl, hprog_lt, by linarith⟩
  push_cast at hq_le; exact hq_le

end SingleStepDensityIncrement

section QuantitativeRoth

private theorem exp_exp_one_lt_sixteen : Real.exp (Real.exp 1) < 16 := by
  have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpow : (Real.exp ((11 : ℝ) / 4)) ^ 4 < (16 : ℝ) ^ 4 := by
    calc (Real.exp ((11 : ℝ) / 4)) ^ 4
        = Real.exp ((4 : ℕ) * ((11 : ℝ) / 4)) := (Real.exp_natCast_mul 4 ((11 : ℝ) / 4)).symm
      _ = (Real.exp 1) ^ 11 := by norm_num [Real.exp_natCast_mul]
      _ < (2.72 : ℝ) ^ 11 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      _ < (16 : ℝ) ^ 4 := by norm_num
  exact (Real.exp_lt_exp.mpr (h1.trans (by norm_num))).trans
    (lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow)

private theorem one_lt_log_log_of_sixteen_le {N : ℕ} (hN : 16 ≤ N) :
    1 < Real.log (Real.log (N : ℝ)) := by
  have hlogN : Real.exp 1 < Real.log (N : ℝ) := (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (exp_exp_one_lt_sixteen.trans_le (by exact_mod_cast hN))
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hlogN)).mpr hlogN

private theorem inv_sub_inv_density_step {α α' : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hstep : α + α ^ 2 / 32 ≤ α') : 1 / 33 ≤ 1 / α - 1 / α' := by
  have h1 : 1 / α' ≤ 1 / (α + α ^ 2 / 32) := one_div_le_one_div_of_le (by nlinarith) hstep
  have hden1 : 0 < α + α ^ 2 / 32 := by nlinarith
  have heq : 1 / α - 1 / (α + α ^ 2 / 32) = 1 / (32 + α) := by
    field_simp [hα0.ne', hden1.ne']; ring
  have h2 : 1 / 33 ≤ 1 / (32 + α) := one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

private theorem exists_max_step_nat {P : ℕ → Prop} (h0 : P 0) {m : ℕ} (hm : ¬ P m) :
    ∃ k < m, P k ∧ ¬ P (k + 1) := by
  induction m with
  | zero => exact (hm h0).elim
  | succ m ih =>
    by_cases hPm : P m
    · exact ⟨m, Nat.lt_succ_self m, hPm, hm⟩
    · obtain ⟨k, hkm, hk, hnk⟩ := ih hPm
      exact ⟨k, hkm.trans (Nat.lt_succ_self m), hk, hnk⟩

private theorem density_step_succ {N N' k : ℕ} {A' : Finset ℕ} {α₀ : ℝ}
    (hN'pos : 0 < N') (hA'N : A' ⊆ Finset.range N') (hA'free : ThreeAPFree (A' : Set ℕ))
    (hα₀_pos : 0 < α₀) (hα'_ge : α₀ ≤ (A'.card : ℝ) / (N' : ℝ))
    (hN'_lb : (α₀ ^ 2 / 200) ^ 2 * (N : ℝ) ^ ((1 / 2 : ℝ) ^ k) ≤ (N' : ℝ))
    (hk_inv : (k : ℝ) / 33 ≤ 1 / α₀ - 1 / ((A'.card : ℝ) / (N' : ℝ)))
    (hL_ok : 1 ≤ ⌊(((A'.card : ℝ) / (N' : ℝ)) ^ 2 / 100) * Real.sqrt (2 * (N' : ℝ) + 1)⌋₊) :
    ∃ (N'' : ℕ) (A'' : Finset ℕ),
      A'' ⊆ Finset.range N'' ∧ ThreeAPFree (A'' : Set ℕ) ∧ 0 < N'' ∧
      α₀ ≤ (A''.card : ℝ) / (N'' : ℝ) ∧
      (α₀ ^ 2 / 200) ^ 2 * (N : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) ≤ (N'' : ℝ) ∧
      ((k + 1 : ℕ) : ℝ) / 33 ≤ 1 / α₀ - 1 / ((A''.card : ℝ) / (N'' : ℝ)) := by
  let α' : ℝ := (A'.card : ℝ) / (N' : ℝ)
  have hα'_pos : 0 < α' := hα₀_pos.trans_le hα'_ge
  have hα'_le : α' ≤ 1 := (div_le_one (by exact_mod_cast hN'pos)).mpr
    (by exact_mod_cast (Finset.card_le_card hA'N).trans_eq (Finset.card_range N'))
  have hN'4 : 4 ≤ α' ^ 2 * (N' : ℝ) := by
    have h1 : (1 : ℝ) ≤ (α' ^ 2 / 100) * Real.sqrt (2 * (N' : ℝ) + 1) :=
      (by exact_mod_cast hL_ok : (1 : ℝ) ≤
        (⌊(α' ^ 2 / 100) * Real.sqrt (2 * (N' : ℝ) + 1)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have h100 : (100 : ℝ) ≤ α' ^ 2 * Real.sqrt (2 * (N' : ℝ) + 1) := by linarith
    have hsq : 10000 ≤ α' ^ 4 * (2 * (N' : ℝ) + 1) :=
      (by norm_num : (10000 : ℝ) = 100 ^ 2).trans_le
        ((pow_le_pow_left₀ (by norm_num) h100 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring))
    have hα'4 : α' ^ 4 ≤ α' ^ 2 := by
      have hα'2 : α' ^ 2 ≤ 1 := by nlinarith
      rw [show α' ^ 4 = α' ^ 2 * α' ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_left hα'2 (sq_nonneg _)).trans_eq (mul_one _)
    have hN'1 : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'pos
    have := mul_le_mul hα'4 (by linarith : 2 * (N' : ℝ) + 1 ≤ 3 * (N' : ℝ))
      (by positivity) (by positivity)
    linarith
  obtain ⟨x₀, q, L, hq_pos, _, hL_eq, _, hcard_ge⟩ :=
    exists_arithProg_density_increment hA'N hA'free hα'_pos hL_ok hN'4
  let A'' : Finset ℕ := (Finset.range L).filter fun t ↦ x₀ + t * q ∈ A'
  have hA''_free : ThreeAPFree (A'' : Set ℕ) := fun t₁ ht₁ t₂ ht₂ t₃ ht₃ heq ↦ by
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
    have h3 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₃)).2
    have := hA'free h1 h2 h3 (by calc x₀ + t₁ * q + (x₀ + t₃ * q)
        = 2 * x₀ + (t₁ + t₃) * q := by ring
      _ = 2 * x₀ + (t₂ + t₂) * q := by rw [heq]
      _ = x₀ + t₂ * q + (x₀ + t₂ * q) := by ring)
    have : q ≠ 0 := hq_pos.ne'; nlinarith
  have hL_pos : 0 < L := by rw [← hL_eq] at hL_ok; omega
  have hα''_ge : α' + α' ^ 2 / 32 ≤ (A''.card : ℝ) / (L : ℝ) := by
    rw [card_filter_arithProg A' x₀ hq_pos L, le_div_iff₀ (by exact_mod_cast hL_pos)]
    exact hcard_ge
  let c : ℝ := α₀ ^ 2 / 200; have hc_pos : 0 < c := by positivity
  have hL_lb : c ^ 2 * (N : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) ≤ (L : ℝ) := by
    let x : ℝ := (α' ^ 2 / 100) * Real.sqrt (2 * (N' : ℝ) + 1)
    have hx_half : x / 2 ≤ (L : ℝ) := by
      have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
      linarith [hL_eq ▸ Nat.lt_floor_add_one x]
    have hc_lb : c * Real.sqrt (N' : ℝ) ≤ (L : ℝ) := by
      have hα'2_ge : α₀ ^ 2 ≤ α' ^ 2 := by nlinarith
      have hsqrt_le := Real.sqrt_le_sqrt
        (by linarith [show (0 : ℝ) ≤ (N' : ℝ) from by positivity] : (N' : ℝ) ≤ 2 * (N' : ℝ) + 1)
      calc c * Real.sqrt (N' : ℝ) = (α₀ ^ 2 / 200) * Real.sqrt (N' : ℝ) := rfl
        _ ≤ (α' ^ 2 / 200) * Real.sqrt (2 * (N' : ℝ) + 1) :=
            mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        _ = x / 2 := by dsimp only [x]; ring
        _ ≤ (L : ℝ) := hx_half
    have hsqrt_N' : c * (N : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) ≤ Real.sqrt (N' : ℝ) := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
      calc c * (N : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1))
          = Real.sqrt (c ^ 2) * Real.sqrt ((N : ℝ) ^ ((1 / 2 : ℝ) ^ k)) := by
            rw [Real.sqrt_sq hc_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hN0, pow_succ]
        _ = Real.sqrt (c ^ 2 * (N : ℝ) ^ ((1 / 2 : ℝ) ^ k)) := (Real.sqrt_mul (sq_nonneg c) _).symm
        _ ≤ Real.sqrt (N' : ℝ) := Real.sqrt_le_sqrt hN'_lb
    calc c ^ 2 * (N : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1))
        = c * (c * (N : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1))) := by ring
      _ ≤ c * Real.sqrt (N' : ℝ) := mul_le_mul_of_nonneg_left hsqrt_N' hc_pos.le
      _ ≤ (L : ℝ) := hc_lb
  have hk1_inv : ((k + 1 : ℕ) : ℝ) / 33 ≤ 1 / α₀ - 1 / ((A''.card : ℝ) / (L : ℝ)) := by
    have hstep_inv := inv_sub_inv_density_step hα'_pos hα'_le hα''_ge
    dsimp only [α'] at hstep_inv hk_inv; push_cast; linarith
  exact ⟨L, A'', Finset.filter_subset _ _, hA''_free, hL_pos,
    hα'_ge.trans (by nlinarith [hα''_ge]), hL_lb, hk1_inv⟩

private theorem log_log_bound_of_pow_lt {N k : ℕ} {α₀ : ℝ}
    (hN16 : 16 ≤ N) (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1) (hk_le : (k : ℝ) ≤ 33 / α₀)
    (hN_pow_lt : (N : ℝ) ^ ((1 / 2 : ℝ) ^ k) < 400000000 / α₀ ^ 8) :
    α₀ ≤ 71 / Real.log (Real.log (N : ℝ)) := by
  have hNpos : 0 < N := by omega
  have hlog_ub : Real.log (400000000 / α₀ ^ 8) < 38 / α₀ := by
    have hexp30 : (400000000 : ℝ) < Real.exp 30 :=
      (by norm_num : (400000000 : ℝ) < (2 : ℝ) ^ 30).trans (by
        simpa [Real.exp_natCast_mul] using
          pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num : 30 ≠ 0))
    have hlog4e8 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp30
    have hlog_inv := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / α₀)
    have h1_le : (1 : ℝ) ≤ 1 / α₀ := (one_le_div hα₀_pos).mpr hα₀_le
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]
    have hlog_neg : -Real.log α₀ = Real.log (1 / α₀) := by rw [one_div, Real.log_inv]
    have h38 : 30 + 8 * (1 / α₀) ≤ 38 / α₀ := by
      calc 30 + 8 * (1 / α₀) ≤ 30 * (1 / α₀) + 8 * (1 / α₀) := by linarith
        _ = 38 / α₀ := by ring
    push_cast; linarith
  have hlogN_lt : Real.log (N : ℝ) < (2 : ℝ) ^ k * (38 / α₀) := by
    have h1 : ((1 / 2 : ℝ) ^ k) * Real.log (N : ℝ) < 38 / α₀ := by
      rw [← Real.log_rpow (by exact_mod_cast hNpos)]
      exact (Real.log_lt_log (Real.rpow_pos_of_pos (by exact_mod_cast hNpos) _)
        hN_pow_lt).trans hlog_ub
    calc Real.log (N : ℝ) = (2 : ℝ) ^ k * (((1 / 2 : ℝ) ^ k) * Real.log (N : ℝ)) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ < (2 : ℝ) ^ k * (38 / α₀) := mul_lt_mul_of_pos_left h1 (by positivity)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hloglog_lt : Real.log (Real.log (N : ℝ)) < 71 / α₀ := by
    have h1 := Real.log_lt_log hlogN_pos hlogN_lt
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr Real.exp_one_gt_two
    have hlog38 := Real.log_le_sub_one_of_pos (by positivity : 0 < 38 / α₀)
    have hklog2 : (k : ℝ) * Real.log 2 ≤ 33 / α₀ :=
      (mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg k)).trans (by linarith [hk_le])
    rw [show (71 : ℝ) / α₀ = 33 / α₀ + 38 / α₀ by ring]; linarith
  rw [le_div_iff₀ (zero_lt_one.trans (one_lt_log_log_of_sixteen_le hN16))]
  have := (lt_div_iff₀ hα₀_pos).mp hloglog_lt; linarith

private theorem density_bound_of_threeAPFree {N : ℕ} (hN16 : 16 ≤ N) {A : Finset ℕ}
    (hAN : A ⊆ Finset.range N) (hfree : ThreeAPFree (A : Set ℕ)) (hApos : 0 < A.card) :
    (A.card : ℝ) ≤ 71 * (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  have hNpos : 0 < N := by omega
  let α₀ : ℝ := (A.card : ℝ) / (N : ℝ)
  have hAposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hα₀_pos : 0 < α₀ := _root_.div_pos hAposR hNposR
  have hα₀_le : α₀ ≤ 1 := (div_le_one hNposR).mpr
    (by exact_mod_cast (Finset.card_le_card hAN).trans_eq (Finset.card_range N))
  let CanReach : ℕ → Prop := fun k ↦ ∃ (N' : ℕ) (A' : Finset ℕ),
      A' ⊆ Finset.range N' ∧ ThreeAPFree (A' : Set ℕ) ∧ 0 < N' ∧ α₀ ≤ (A'.card : ℝ) / (N' : ℝ) ∧
      (α₀ ^ 2 / 200) ^ 2 * (N : ℝ) ^ ((1 / 2 : ℝ) ^ k) ≤ (N' : ℝ) ∧
      (k : ℝ) / 33 ≤ 1 / α₀ - 1 / ((A'.card : ℝ) / (N' : ℝ))
  have hCan0 : CanReach 0 := ⟨N, A, hAN, hfree, hNpos, le_rfl, by
    simp only [pow_zero, Real.rpow_one]; have hα2 : α₀ ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (Nat.cast_nonneg N) (by nlinarith), by
    rw [sub_self, Nat.cast_zero, zero_div]⟩
  have hnot_max : ¬ CanReach (⌊33 / α₀⌋₊ + 1) := by
    rintro ⟨N', A', _, _, _, hα'_ge, _, hk⟩
    have hinv_pos : 0 < 1 / ((A'.card : ℝ) / (N' : ℝ)) :=
      one_div_pos.mpr (hα₀_pos.trans_le hα'_ge)
    have hlt : 1 / α₀ < ((⌊33 / α₀⌋₊ + 1 : ℕ) : ℝ) / 33 := by
      have hgt : 33 / α₀ < ((⌊33 / α₀⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_floor_add_one (33 / α₀)
      rw [lt_div_iff₀ (by norm_num), show 1 / α₀ * 33 = 33 / α₀ by ring]; exact hgt
    linarith
  obtain ⟨k, hk_lt, ⟨N', A', hA'N, hA'free, hN'pos, hα'_ge, hN'_lb, hk_inv⟩, hnot_k1⟩ :=
    exists_max_step_nat hCan0 hnot_max
  let α' : ℝ := (A'.card : ℝ) / (N' : ℝ)
  have hL_lt : (α' ^ 2 / 100) * Real.sqrt (2 * (N' : ℝ) + 1) < 1 := by
    by_contra hge; push Not at hge
    exact hnot_k1 (density_step_succ hN'pos hA'N hA'free hα₀_pos hα'_ge hN'_lb hk_inv
      (_root_.Nat.le_floor (by simpa using hge)))
  have hN'_ub : (N' : ℝ) < 10000 / α₀ ^ 4 := by
    have hsqrt_le := Real.sqrt_le_sqrt
      (by linarith [show (0 : ℝ) ≤ (N' : ℝ) from by positivity] : (N' : ℝ) ≤ 2 * (N' : ℝ) + 1)
    have hα02 : α₀ ^ 2 ≤ α' ^ 2 := by nlinarith
    have h1 : (α₀ ^ 2 / 100) * Real.sqrt (N' : ℝ) < 1 :=
      (mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity)).trans_lt hL_lt
    have h2 : Real.sqrt (N' : ℝ) < 100 / α₀ ^ 2 := by rw [lt_div_iff₀ (by positivity)]; linarith
    exact (Real.sq_sqrt (Nat.cast_nonneg N')).symm.trans_lt
      ((pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring))
  have hN_pow_lt : (N : ℝ) ^ ((1 / 2 : ℝ) ^ k) < 400000000 / α₀ ^ 8 := by
    have heq : (α₀ ^ 2 / 200) ^ 2 = α₀ ^ 4 / 40000 := by ring
    have h1 : (α₀ ^ 4 / 40000) * (N : ℝ) ^ ((1 / 2 : ℝ) ^ k) < 10000 / α₀ ^ 4 :=
      (heq ▸ hN'_lb).trans_lt hN'_ub
    calc (N : ℝ) ^ ((1 / 2 : ℝ) ^ k)
        = (40000 / α₀ ^ 4) * ((α₀ ^ 4 / 40000) * (N : ℝ) ^ ((1 / 2 : ℝ) ^ k)) := by
          field_simp [hα₀_pos.ne']
      _ < (40000 / α₀ ^ 4) * (10000 / α₀ ^ 4) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 400000000 / α₀ ^ 8 := by ring
  have hk_le : (k : ℝ) ≤ 33 / α₀ :=
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk_lt)).trans (Nat.floor_le (by positivity))
  have hα₀_bound := log_log_bound_of_pow_lt hN16 hα₀_pos hα₀_le hk_le hN_pow_lt
  have hA_eq : (A.card : ℝ) = α₀ * (N : ℝ) := by
    dsimp only [α₀]; field_simp [(_root_.Nat.cast_ne_zero (R := ℝ)).mpr hNpos.ne']
  calc (A.card : ℝ) = α₀ * (N : ℝ) := hA_eq
    _ ≤ (71 / Real.log (Real.log (N : ℝ))) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hα₀_bound (Nat.cast_nonneg N)
    _ = 71 * (N : ℝ) / Real.log (Real.log (N : ℝ)) := by ring

/-- **Quantitative Roth's Theorem (1953)**: there exists an absolute constant `C > 0` such that
for every `N ≥ 16`, `rothNumberNat N ≤ C * N / Real.log (Real.log N)`. -/
theorem exists_const_rothNumberNat_le_div_log_log :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
      (rothNumberNat N : ℝ) ≤ C * (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  refine ⟨71, by norm_num, fun N hN ↦ ?_⟩
  obtain ⟨A, hAN, hAcard, hfree⟩ := rothNumberNat_spec N
  rw [← hAcard]
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have hll_pos := zero_lt_one.trans (one_lt_log_log_of_sixteen_le hN)
    positivity
  · exact density_bound_of_threeAPFree hN hAN hfree hpos

/-- **Quantitative Roth's Theorem on `{1, ..., N}`**: there exists `C > 0` such that for every
`N ≥ 16` and every `ThreeAPFree` subset `A ⊆ Finset.Icc 1 N`,
`A.card ≤ C * N / Real.log (Real.log N)`. -/
theorem exists_const_card_le_div_log_log_of_threeAPFree_Icc :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → ThreeAPFree (A : Set ℕ) →
      (A.card : ℝ) ≤ C * (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_rothNumberNat_le_div_log_log
  refine ⟨C, hC, fun N hN A hA hfree ↦ ?_⟩
  have hle : A.card ≤ rothNumberNat N := by
    rw [← maxThreeAPFreeIcc_eq_rothNumberNat]
    exact card_le_maxThreeAPFreeIcc_of_threeAPFree hA hfree
  exact (Nat.cast_le (α := ℝ).mpr hle).trans (hbound N hN)

/-- **Roth's Theorem (1953, asymptotic form)**: `rothNumberNat N / N → 0` as `N → ∞`, i.e.,
`rothNumberNat N = o(N)`. -/
theorem tendsto_rothNumberNat_div_atTop :
    Filter.Tendsto (fun N : ℕ ↦ (rothNumberNat N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hbound⟩ := exists_const_rothNumberNat_le_div_log_log
  have hlog : Filter.Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Filter.Tendsto (fun N : ℕ ↦ C / Real.log (Real.log (N : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun N ↦ by positivity) ?_
  refine (Filter.eventually_ge_atTop 16).mono fun N hN ↦ ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [div_le_iff₀ hN_pos]
  calc (rothNumberNat N : ℝ)
      ≤ C * (N : ℝ) / Real.log (Real.log (N : ℝ)) := hbound N hN
    _ = (C / Real.log (Real.log (N : ℝ))) * (N : ℝ) := by ring

/-- **Roth's Theorem on `{1, ..., N}` (asymptotic form)**: `maxThreeAPFreeIcc N / N → 0` as
`N → ∞`, i.e., `maxThreeAPFreeIcc N = o(N)`. -/
theorem tendsto_maxThreeAPFreeIcc_div_atTop :
    Filter.Tendsto (fun N : ℕ ↦ (maxThreeAPFreeIcc N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  simpa only [maxThreeAPFreeIcc_eq_rothNumberNat] using tendsto_rothNumberNat_div_atTop

/-- **Sharpness of the sublinear decay**: no positive linear density `c > 0` bounds
`rothNumberNat N` from below for all large `N`; in fact, by Roth's theorem, for every `c > 0`
there exists `N ≥ 2` with `rothNumberNat N < c * N`. -/
theorem not_forall_linear_lower_bound_rothNumberNat (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, 2 ≤ N ∧ (rothNumberNat N : ℝ) < c * (N : ℝ) := by
  have hlim := tendsto_rothNumberNat_div_atTop
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨M, hM⟩ := hlim c hc
  refine ⟨max M 2, le_max_right _ _, ?_⟩
  have hN_ge : M ≤ max M 2 := le_max_left _ _
  have hN_pos : (0 : ℝ) < ((max M 2 : ℕ) : ℝ) := by positivity
  have hdist := hM (max M 2) hN_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  exact (div_lt_iff₀ hN_pos).mp hdist

/-- **Sharpness of the `rothNumberNat N` upper ceiling**: no `ThreeAPFree` subset of
`Finset.Icc 1 N` can have cardinality strictly exceeding `rothNumberNat N`. -/
theorem not_exists_threeAPFree_Icc_gt_rothNumberNat (N : ℕ) :
    ¬ ∃ S ⊆ Finset.Icc 1 N, ThreeAPFree (S : Set ℕ) ∧ rothNumberNat N < S.card := by
  rintro ⟨S, hSsub, hSAP, hgt⟩
  have hle : S.card ≤ maxThreeAPFreeIcc N :=
    card_le_maxThreeAPFreeIcc_of_threeAPFree hSsub hSAP
  rw [maxThreeAPFreeIcc_eq_rothNumberNat] at hle
  omega

end QuantitativeRoth

section ConcreteWitnesses

/-- Positive concrete witness: `{1, 2, 4, 5}` is a `3`-AP-free subset of `Finset.Icc 1 16`,
giving `4 ≤ maxThreeAPFreeIcc 16`. -/
theorem threeAPFree_witness_Icc_16 :
    ({1, 2, 4, 5} : Finset ℕ) ⊆ Finset.Icc 1 16 ∧
      ThreeAPFree (({1, 2, 4, 5} : Finset ℕ) : Set ℕ) ∧ 4 ≤ maxThreeAPFreeIcc 16 := by
  have hsub : ({1, 2, 4, 5} : Finset ℕ) ⊆ Finset.Icc 1 16 := by decide
  have hfree : ThreeAPFree (({1, 2, 4, 5} : Finset ℕ) : Set ℕ) := by decide
  have hcard : ({1, 2, 4, 5} : Finset ℕ).card = 4 := by decide
  exact ⟨hsub, hfree, hcard ▸ card_le_maxThreeAPFreeIcc_of_threeAPFree hsub hfree⟩

/-- Negative concrete witness: `{1, 2, 3}` is not `ThreeAPFree`. -/
theorem not_threeAPFree_one_two_three :
    ¬ ThreeAPFree (({1, 2, 3} : Finset ℕ) : Set ℕ) := by
  intro hfree
  have h1 : (1 : ℕ) ∈ (({1, 2, 3} : Finset ℕ) : Set ℕ) := by simp
  have h2 : (2 : ℕ) ∈ (({1, 2, 3} : Finset ℕ) : Set ℕ) := by simp
  have h3 : (3 : ℕ) ∈ (({1, 2, 3} : Finset ℕ) : Set ℕ) := by simp
  have := hfree h1 h2 h3 (by norm_num); omega

end ConcreteWitnesses

end PaperLib.Nat
