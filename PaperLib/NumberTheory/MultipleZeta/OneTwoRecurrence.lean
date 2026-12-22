module

public import PaperLib.NumberTheory.MultipleZeta.EulerSum
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recurrence Theory and Positive-Axis Bounds for Alternating $(1, \overline{2})$-Block Sums

This module develops the exact second-order recurrence and positive-axis growth bounds for the
finite alternating multiple harmonic sums $H_k(\{1, \overline{2}\}_\ell^{\mathrm{rev}})$ and
their generating polynomials
$$S_k(t) = \sum_{\ell = 0}^{k} (8t)^\ell H_k(\{1, \overline{2}\}_\ell^{\mathrm{rev}}).$$

## Main declarations

- `MultipleZeta.multipleHarmonic_cons_succ`: one-step recurrence in the upper bound for
  `MultipleZeta.multipleHarmonic` on a nonempty index list
- `MultipleZeta.altOneTwoList`, `MultipleZeta.altOneTwoHarmonic`,
  `MultipleZeta.altOneTwoPolyReal`, `MultipleZeta.altOneTwoPoly`: alternating
  $(1, \overline{2})$-block index lists, finite partial sums, and generating polynomials
- `MultipleZeta.altOneTwoHarmonic_recurrence`, `MultipleZeta.altOneTwoPolyReal_recurrence`,
  `MultipleZeta.altOneTwoPoly_recurrence`: exact second-order recurrences
- `MultipleZeta.cubicPartialProd`: partial products $\prod_{j=1}^m (1 + t / j^3)$
- `MultipleZeta.altOneTwoPolyReal_pos_and_ratio`: positivity and invariant ratio bounds
  $1 + 2t/m^2 \le S_{2m}(t) / S_{2m-1}(t) \le 3 + 2t/m^2$ for all $m \ge 1$ and $t \ge 0$
- `MultipleZeta.altOneTwoPolyReal_even_le_poly_mul_cubicPartialProd`: uniform upper bound
  $S_{2m}(t) \le (2M^2 + 3M) \prod_{j=1}^m (1 + t / j^3)$ for $m \ge M$ when
  $(M - 1)^3 \le t \le M^3$

## References

* Ce Xu, Jianqiang Zhao, *On Some Unramified Families of Motivic Euler Sums*, arXiv:2309.06925
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

open Filter Finset
open scoped Topology

/-! ### Section 1: Step Recurrence for Finite Alternating Harmonic Sums -/

section StepRecurrence

/-- One-step recurrence in the upper cutoff for `MultipleZeta.multipleHarmonic` on a `List.cons`
list: separating tuples whose leading index equals $n$ from those bounded above by $n - 1$. -/
theorem multipleHarmonic_cons_succ (n : ℕ) (x : SignedIndex) (s : List SignedIndex) :
    multipleHarmonic (n + 1) (x :: s) =
      multipleHarmonic n (x :: s) +
        x.sgn ^ (n + 1) / ((n + 1 : ℝ) ^ x.abs) * multipleHarmonic n s := by
  rw [multipleHarmonic_def, multipleHarmonic_def, multipleHarmonic_def]
  dsimp only [List.length_cons]
  let e : ({k : Fin (s.length + 1) → Fin n // StrictAnti k} ⊕
      {k : Fin s.length → Fin n // StrictAnti k}) ≃
      {k : Fin (s.length + 1) → Fin (n + 1) // StrictAnti k} :=
    { toFun := fun y ↦ match y with
        | Sum.inl k =>
          ⟨fun i ↦ (k.val i).castSucc, fun _ _ hij ↦ Fin.castSucc_lt_castSucc_iff.mpr
              (k.property hij)⟩
        | Sum.inr k =>
          ⟨Fin.cons (Fin.last n) (fun i ↦ (k.val i).castSucc), by
            intro i₁ i₂
            refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;>
              refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hij
            · exact (lt_irrefl _ hij).elim
            · simp only [Fin.cons_zero, Fin.cons_succ]
              exact (k.val i₂').castSucc_lt_last
            · exact (not_lt_of_gt (Fin.succ_pos i₁') hij).elim
            · simp only [Fin.cons_succ]
              exact Fin.castSucc_lt_castSucc_iff.mpr (k.property (Fin.succ_lt_succ_iff.mp hij))⟩
      invFun := fun k ↦
        if h : (k.val 0 : ℕ) < n then
          Sum.inl ⟨fun i ↦ ⟨(k.val i : ℕ), by
              rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hi
              · exact h
              · exact lt_trans (k.property hi) h⟩,
            fun _ _ hij ↦ k.property hij⟩
        else
          Sum.inr ⟨fun i ↦ ⟨(k.val i.succ : ℕ), by
              have h0 : (k.val 0 : ℕ) = n := by omega
              have hlt : (k.val i.succ : ℕ) < (k.val 0 : ℕ) := k.property (Fin.succ_pos i)
              omega⟩,
            fun _ _ hij ↦ k.property (Fin.succ_lt_succ_iff.mpr hij)⟩
      left_inv := fun y ↦ by
        rcases y with k | k
        · dsimp only
          have h : ((k.val 0).castSucc : ℕ) < n := (k.val 0).isLt
          simp only [h, ↓reduceDIte]
          rfl
        · dsimp only
          have h : ¬ ((Fin.last n : Fin (n + 1)) : ℕ) < n := by simp
          simp only [Fin.cons_zero, h, ↓reduceDIte, Fin.cons_succ]
          rfl
      right_inv := fun k ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · have h0 : (k.val 0 : ℕ) = n := by omega
          refine Subtype.ext (funext fun i ↦ ?_)
          refine Fin.cases ?_ (fun _ ↦ rfl) i
          exact Fin.ext h0.symm }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp [e]

/-- The ascending $(1, \overline{2})$-block index list $\{1, \overline{2}\}_\ell$ of length
$2\ell$. -/
def altOneTwoList (l : ℕ) : List SignedIndex :=
  List.flatten (List.replicate l [.pos 1, .neg 2])

/-- Explicit formula for `MultipleZeta.altOneTwoList`. -/
theorem altOneTwoList_def (l : ℕ) :
    altOneTwoList l = List.flatten (List.replicate l [.pos 1, .neg 2]) := by rfl

/-- At $\ell = 0$, `MultipleZeta.altOneTwoList` is empty. -/
@[simp]
theorem altOneTwoList_zero : altOneTwoList 0 = [] := by rfl

/-- Successor formula for `MultipleZeta.altOneTwoList`. -/
theorem altOneTwoList_succ (l : ℕ) :
    altOneTwoList (l + 1) = [.pos 1, .neg 2] ++ altOneTwoList l := by
  simp [altOneTwoList_def, List.replicate_succ]

/-- Reversed successor formula for `MultipleZeta.altOneTwoList`. -/
theorem altOneTwoList_succ_reverse (l : ℕ) :
    (altOneTwoList (l + 1)).reverse = .neg 2 :: .pos 1 :: (altOneTwoList l).reverse := by
  induction l with
  | zero => rfl
  | succ l _ =>
    have h1 : altOneTwoList (l + 2) = altOneTwoList (l + 1) ++ [.pos 1, .neg 2] := by
      simp only [altOneTwoList_def, List.replicate_succ', List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [h1, List.reverse_append]
    rfl

/-- Length of `MultipleZeta.altOneTwoList`. -/
@[simp]
theorem length_altOneTwoList (l : ℕ) : (altOneTwoList l).length = 2 * l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [altOneTwoList_succ, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

/-- The $k$-th finite partial sum of the ascending alternating Euler sum
$\zeta(\{1, \overline{2}\}_\ell)$. -/
noncomputable def altOneTwoHarmonic (k l : ℕ) : ℝ :=
  multipleHarmonic k (altOneTwoList l).reverse

/-- Explicit definition of `MultipleZeta.altOneTwoHarmonic`. -/
theorem altOneTwoHarmonic_def (k l : ℕ) :
    altOneTwoHarmonic k l = multipleHarmonic k (altOneTwoList l).reverse := by rfl

/-- At $\ell = 0$, `MultipleZeta.altOneTwoHarmonic` equals $1$. -/
@[simp]
theorem altOneTwoHarmonic_zero_right (k : ℕ) : altOneTwoHarmonic k 0 = 1 := by
  simp [altOneTwoHarmonic_def]

/-- When $k < 2\ell$, `MultipleZeta.altOneTwoHarmonic` vanishes. -/
theorem altOneTwoHarmonic_eq_zero_of_lt {k l : ℕ} (h : k < 2 * l) :
    altOneTwoHarmonic k l = 0 := by
  rw [altOneTwoHarmonic_def]
  apply multipleHarmonic_of_lt_length
  simpa [List.length_reverse] using h

/-- Exact second-order telescoping recurrence for `MultipleZeta.altOneTwoHarmonic`:
$$(k+1)\Bigl[(k+2)^2\bigl(T_{\ell+1}(k+2)-T_{\ell+1}(k+1)\bigr)
  + (k+1)^2\bigl(T_{\ell+1}(k+1)-T_{\ell+1}(k)\bigr)\Bigr] = (-1)^k T_\ell(k).$$ -/
theorem altOneTwoHarmonic_recurrence (k l : ℕ) :
    ((k + 1 : ℕ) : ℝ) *
      (((k + 2 : ℕ) : ℝ) ^ 2 *
          (altOneTwoHarmonic (k + 2) (l + 1) - altOneTwoHarmonic (k + 1) (l + 1)) +
        ((k + 1 : ℕ) : ℝ) ^ 2 *
          (altOneTwoHarmonic (k + 1) (l + 1) - altOneTwoHarmonic k (l + 1))) =
      (-1 : ℝ) ^ k * altOneTwoHarmonic k l := by
  have hstep1 :
      altOneTwoHarmonic (k + 1) (l + 1) - altOneTwoHarmonic k (l + 1) =
        (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ 2 *
          multipleHarmonic k (.pos 1 :: (altOneTwoList l).reverse) := by
    rw [altOneTwoHarmonic_def, altOneTwoHarmonic_def, altOneTwoList_succ_reverse,
      multipleHarmonic_cons_succ]
    simp only [SignedIndex.neg_sgn, SignedIndex.neg_abs, PNat.val_ofNat, Nat.cast_add,
      Nat.cast_one]
    ring
  have hstep2 :
      altOneTwoHarmonic (k + 2) (l + 1) - altOneTwoHarmonic (k + 1) (l + 1) =
        (-1 : ℝ) ^ (k + 2) / ((k + 2 : ℕ) : ℝ) ^ 2 *
          multipleHarmonic (k + 1) (.pos 1 :: (altOneTwoList l).reverse) := by
    rw [altOneTwoHarmonic_def, altOneTwoHarmonic_def, altOneTwoList_succ_reverse,
      multipleHarmonic_cons_succ]
    simp only [SignedIndex.neg_sgn, SignedIndex.neg_abs, PNat.val_ofNat, Nat.cast_add,
      Nat.cast_one]
    ring
  have hmid :
      multipleHarmonic (k + 1) (.pos 1 :: (altOneTwoList l).reverse) -
        multipleHarmonic k (.pos 1 :: (altOneTwoList l).reverse) =
      (1 : ℝ) / ((k + 1 : ℕ) : ℝ) * altOneTwoHarmonic k l := by
    rw [multipleHarmonic_cons_succ, altOneTwoHarmonic_def]
    simp only [SignedIndex.pos_sgn, one_pow, SignedIndex.pos_abs, PNat.val_ofNat, pow_one,
      Nat.cast_add, Nat.cast_one]
    ring
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hstep2, hstep1]
  have h1 :
      ((k + 2 : ℕ) : ℝ) ^ 2 *
          ((-1 : ℝ) ^ (k + 2) / ((k + 2 : ℕ) : ℝ) ^ 2 *
            multipleHarmonic (k + 1) (.pos 1 :: (altOneTwoList l).reverse)) =
        (-1 : ℝ) ^ k * multipleHarmonic (k + 1) (.pos 1 :: (altOneTwoList l).reverse) := by
    have hpow : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by ring
    rw [hpow]
    field_simp
  have h2 :
      ((k + 1 : ℕ) : ℝ) ^ 2 *
          ((-1 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ 2 *
            multipleHarmonic k (.pos 1 :: (altOneTwoList l).reverse)) =
        -((-1 : ℝ) ^ k * multipleHarmonic k (.pos 1 :: (altOneTwoList l).reverse)) := by
    have hpow : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by ring
    rw [hpow]
    field_simp
  rw [h1, h2]
  calc
    ((k + 1 : ℕ) : ℝ) *
        ((-1 : ℝ) ^ k * multipleHarmonic (k + 1) (.pos 1 :: (altOneTwoList l).reverse) +
          -((-1 : ℝ) ^ k * multipleHarmonic k (.pos 1 :: (altOneTwoList l).reverse))) =
      ((k + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ k *
        (multipleHarmonic (k + 1) (.pos 1 :: (altOneTwoList l).reverse) -
          multipleHarmonic k (.pos 1 :: (altOneTwoList l).reverse))) := by ring
    _ = ((k + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ k * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) *
          altOneTwoHarmonic k l)) := by rw [hmid]
    _ = (-1 : ℝ) ^ k * altOneTwoHarmonic k l := by field_simp

/-- The $k$-th real generating polynomial
$S_k(t) = \sum_{\ell = 0}^{k} (8t)^\ell H_k(\{1, \overline{2}\}_\ell^{\mathrm{rev}})$. -/
noncomputable def altOneTwoPolyReal (k : ℕ) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (k + 1), (8 * t) ^ l * altOneTwoHarmonic k l

/-- Explicit formula for `MultipleZeta.altOneTwoPolyReal`. -/
theorem altOneTwoPolyReal_def (k : ℕ) (t : ℝ) :
    altOneTwoPolyReal k t =
      ∑ l ∈ Finset.range (k + 1), (8 * t) ^ l * altOneTwoHarmonic k l := by rfl

/-- The $k$-th complex generating polynomial
$S_k(t) = \sum_{\ell = 0}^{k} (8t)^\ell H_k(\{1, \overline{2}\}_\ell^{\mathrm{rev}})$. -/
noncomputable def altOneTwoPoly (k : ℕ) (t : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (k + 1), (8 * t) ^ l * (altOneTwoHarmonic k l : ℂ)

/-- Explicit formula for `MultipleZeta.altOneTwoPoly`. -/
theorem altOneTwoPoly_def (k : ℕ) (t : ℂ) :
    altOneTwoPoly k t =
      ∑ l ∈ Finset.range (k + 1), (8 * t) ^ l * (altOneTwoHarmonic k l : ℂ) := by rfl

/-- Compatibility of `MultipleZeta.altOneTwoPolyReal` and `MultipleZeta.altOneTwoPoly` on
$\mathbb{R} \hookrightarrow \mathbb{C}$. -/
@[simp]
theorem ofReal_altOneTwoPolyReal (k : ℕ) (t : ℝ) :
    (altOneTwoPolyReal k t : ℂ) = altOneTwoPoly k (t : ℂ) := by
  simp [altOneTwoPolyReal_def, altOneTwoPoly_def]

/-- Truncation invariance of `MultipleZeta.altOneTwoPolyReal` for any upper range $N \ge k$. -/
theorem altOneTwoPolyReal_eq_sum_range {k N : ℕ} (hN : k ≤ N) (t : ℝ) :
    altOneTwoPolyReal k t =
      ∑ l ∈ Finset.range (N + 1), (8 * t) ^ l * altOneTwoHarmonic k l := by
  rw [altOneTwoPolyReal_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun l _ hl ↦ ?_
  rw [Finset.mem_range] at hl
  have hlt : k < 2 * l := by omega
  rw [altOneTwoHarmonic_eq_zero_of_lt hlt, mul_zero]

/-- Truncation invariance of `MultipleZeta.altOneTwoPoly` for any upper range $N \ge k$. -/
theorem altOneTwoPoly_eq_sum_range {k N : ℕ} (hN : k ≤ N) (t : ℂ) :
    altOneTwoPoly k t =
      ∑ l ∈ Finset.range (N + 1), (8 * t) ^ l * (altOneTwoHarmonic k l : ℂ) := by
  rw [altOneTwoPoly_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun l _ hl ↦ ?_
  rw [Finset.mem_range] at hl
  have hlt : k < 2 * l := by omega
  rw [altOneTwoHarmonic_eq_zero_of_lt hlt, Complex.ofReal_zero, mul_zero]

/-- Value at $k = 0$: $S_0(t) = 1$. -/
@[simp]
theorem altOneTwoPolyReal_zero (t : ℝ) : altOneTwoPolyReal 0 t = 1 := by
  simp [altOneTwoPolyReal_def]

/-- Value at $k = 1$: $S_1(t) = 1$. -/
@[simp]
theorem altOneTwoPolyReal_one (t : ℝ) : altOneTwoPolyReal 1 t = 1 := by
  rw [altOneTwoPolyReal_def, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : altOneTwoHarmonic 1 1 = 0 := altOneTwoHarmonic_eq_zero_of_lt (by omega)
  simp [h0]

/-- Value at $k = 2$: $S_2(t) = 1 + 2t$. -/
theorem altOneTwoPolyReal_two (t : ℝ) : altOneTwoPolyReal 2 t = 1 + 2 * t := by
  rw [altOneTwoPolyReal_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h2 : altOneTwoHarmonic 2 2 = 0 := altOneTwoHarmonic_eq_zero_of_lt (by omega)
  have h1 : altOneTwoHarmonic 2 1 = 1 / 4 := by
    have hrec := altOneTwoHarmonic_recurrence 0 0
    have hz1 : altOneTwoHarmonic 1 1 = 0 := altOneTwoHarmonic_eq_zero_of_lt (by omega)
    have hz0 : altOneTwoHarmonic 0 1 = 0 := altOneTwoHarmonic_eq_zero_of_lt (by omega)
    simp only [altOneTwoHarmonic_zero_right, hz1, hz0] at hrec
    norm_num at hrec
    linarith
  simp [h1, h2]
  ring

/-- Complex value at $k = 0$: $S_0(t) = 1$. -/
@[simp]
theorem altOneTwoPoly_zero (t : ℂ) : altOneTwoPoly 0 t = 1 := by
  simp [altOneTwoPoly_def]

/-- Complex value at $k = 1$: $S_1(t) = 1$. -/
@[simp]
theorem altOneTwoPoly_one (t : ℂ) : altOneTwoPoly 1 t = 1 := by
  rw [altOneTwoPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : altOneTwoHarmonic 1 1 = 0 := altOneTwoHarmonic_eq_zero_of_lt (by omega)
  simp [h0]

/-- Exact second-order recurrence for `MultipleZeta.altOneTwoPolyReal`:
$$(k+1)(k+2)^2 S_{k+2}(t) = (k+1)(2k+3) S_{k+1}(t) + \bigl((k+1)^3 + (-1)^k 8t\bigr) S_k(t).$$ -/
theorem altOneTwoPolyReal_recurrence (k : ℕ) (t : ℝ) :
    ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ^ 2 * altOneTwoPolyReal (k + 2) t =
      ((k + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 3) * altOneTwoPolyReal (k + 1) t +
        (((k + 1 : ℕ) : ℝ) ^ 3 + (-1 : ℝ) ^ k * (8 * t)) * altOneTwoPolyReal k t := by
  have hdiff :
      ((k + 1 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) ^ 2 * (altOneTwoPolyReal (k + 2) t - altOneTwoPolyReal (k + 1) t) +
          ((k + 1 : ℕ) : ℝ) ^ 2 * (altOneTwoPolyReal (k + 1) t - altOneTwoPolyReal k t)) =
      (-1 : ℝ) ^ k * (8 * t) * altOneTwoPolyReal k t := by
    conv_lhs =>
      rw [altOneTwoPolyReal_eq_sum_range (by omega : k + 2 ≤ k + 2),
        altOneTwoPolyReal_eq_sum_range (by omega : k + 1 ≤ k + 2),
        altOneTwoPolyReal_eq_sum_range (by omega : k ≤ k + 2)]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    have hsplit :
        ∑ l ∈ Finset.range (k + 3),
          ((k + 1 : ℕ) : ℝ) *
            (((k + 2 : ℕ) : ℝ) ^ 2 *
                ((8 * t) ^ l * altOneTwoHarmonic (k + 2) l -
                  (8 * t) ^ l * altOneTwoHarmonic (k + 1) l) +
              ((k + 1 : ℕ) : ℝ) ^ 2 *
                ((8 * t) ^ l * altOneTwoHarmonic (k + 1) l -
                  (8 * t) ^ l * altOneTwoHarmonic k l)) =
        ∑ l ∈ Finset.range (k + 2),
          (8 * t) ^ (l + 1) * ((-1 : ℝ) ^ k * altOneTwoHarmonic k l) := by
      rw [Finset.sum_range_succ']
      simp only [altOneTwoHarmonic_zero_right, sub_self, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hr := altOneTwoHarmonic_recurrence k l
      calc
        ((k + 1 : ℕ) : ℝ) *
            (((k + 2 : ℕ) : ℝ) ^ 2 *
                ((8 * t) ^ (l + 1) * altOneTwoHarmonic (k + 2) (l + 1) -
                  (8 * t) ^ (l + 1) * altOneTwoHarmonic (k + 1) (l + 1)) +
              ((k + 1 : ℕ) : ℝ) ^ 2 *
                ((8 * t) ^ (l + 1) * altOneTwoHarmonic (k + 1) (l + 1) -
                  (8 * t) ^ (l + 1) * altOneTwoHarmonic k (l + 1))) =
          (8 * t) ^ (l + 1) *
            (((k + 1 : ℕ) : ℝ) *
              (((k + 2 : ℕ) : ℝ) ^ 2 *
                  (altOneTwoHarmonic (k + 2) (l + 1) - altOneTwoHarmonic (k + 1) (l + 1)) +
                ((k + 1 : ℕ) : ℝ) ^ 2 *
                  (altOneTwoHarmonic (k + 1) (l + 1) - altOneTwoHarmonic k (l + 1)))) := by ring
        _ = (8 * t) ^ (l + 1) * ((-1 : ℝ) ^ k * altOneTwoHarmonic k l) := by rw [hr]
    rw [hsplit, altOneTwoPolyReal_eq_sum_range (by omega : k ≤ k + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  calc
    ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ^ 2 * altOneTwoPolyReal (k + 2) t =
      ((k + 1 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) ^ 2 * (altOneTwoPolyReal (k + 2) t - altOneTwoPolyReal (k + 1) t) +
          ((k + 1 : ℕ) : ℝ) ^ 2 * (altOneTwoPolyReal (k + 1) t - altOneTwoPolyReal k t)) +
        ((k + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 3) * altOneTwoPolyReal (k + 1) t +
        ((k + 1 : ℕ) : ℝ) ^ 3 * altOneTwoPolyReal k t := by
          push_cast
          ring
    _ = ((k + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 3) * altOneTwoPolyReal (k + 1) t +
          (((k + 1 : ℕ) : ℝ) ^ 3 + (-1 : ℝ) ^ k * (8 * t)) * altOneTwoPolyReal k t := by
          rw [hdiff]
          ring

/-- Exact second-order recurrence for `MultipleZeta.altOneTwoPoly` on $\mathbb{C}$. -/
theorem altOneTwoPoly_recurrence (k : ℕ) (t : ℂ) :
    ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) ^ 2 * altOneTwoPoly (k + 2) t =
      ((k + 1 : ℕ) : ℂ) * (2 * (k : ℂ) + 3) * altOneTwoPoly (k + 1) t +
        (((k + 1 : ℕ) : ℂ) ^ 3 + (-1 : ℂ) ^ k * (8 * t)) * altOneTwoPoly k t := by
  have hdiff :
      ((k + 1 : ℕ) : ℂ) *
        (((k + 2 : ℕ) : ℂ) ^ 2 * (altOneTwoPoly (k + 2) t - altOneTwoPoly (k + 1) t) +
          ((k + 1 : ℕ) : ℂ) ^ 2 * (altOneTwoPoly (k + 1) t - altOneTwoPoly k t)) =
      (-1 : ℂ) ^ k * (8 * t) * altOneTwoPoly k t := by
    conv_lhs =>
      rw [altOneTwoPoly_eq_sum_range (by omega : k + 2 ≤ k + 2),
        altOneTwoPoly_eq_sum_range (by omega : k + 1 ≤ k + 2),
        altOneTwoPoly_eq_sum_range (by omega : k ≤ k + 2)]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    have hsplit :
        ∑ l ∈ Finset.range (k + 3),
          ((k + 1 : ℕ) : ℂ) *
            (((k + 2 : ℕ) : ℂ) ^ 2 *
                ((8 * t) ^ l * (altOneTwoHarmonic (k + 2) l : ℂ) -
                  (8 * t) ^ l * (altOneTwoHarmonic (k + 1) l : ℂ)) +
              ((k + 1 : ℕ) : ℂ) ^ 2 *
                ((8 * t) ^ l * (altOneTwoHarmonic (k + 1) l : ℂ) -
                  (8 * t) ^ l * (altOneTwoHarmonic k l : ℂ))) =
        ∑ l ∈ Finset.range (k + 2),
          (8 * t) ^ (l + 1) * ((-1 : ℂ) ^ k * (altOneTwoHarmonic k l : ℂ)) := by
      rw [Finset.sum_range_succ']
      simp only [altOneTwoHarmonic_zero_right, Complex.ofReal_one, sub_self, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hr :
          ((k + 1 : ℕ) : ℂ) *
            (((k + 2 : ℕ) : ℂ) ^ 2 *
                ((altOneTwoHarmonic (k + 2) (l + 1) : ℂ) -
                  (altOneTwoHarmonic (k + 1) (l + 1) : ℂ)) +
              ((k + 1 : ℕ) : ℂ) ^ 2 *
                ((altOneTwoHarmonic (k + 1) (l + 1) : ℂ) -
                  (altOneTwoHarmonic k (l + 1) : ℂ))) =
          (-1 : ℂ) ^ k * (altOneTwoHarmonic k l : ℂ) := by
        exact_mod_cast altOneTwoHarmonic_recurrence k l
      calc
        ((k + 1 : ℕ) : ℂ) *
            (((k + 2 : ℕ) : ℂ) ^ 2 *
                ((8 * t) ^ (l + 1) * (altOneTwoHarmonic (k + 2) (l + 1) : ℂ) -
                  (8 * t) ^ (l + 1) * (altOneTwoHarmonic (k + 1) (l + 1) : ℂ)) +
              ((k + 1 : ℕ) : ℂ) ^ 2 *
                ((8 * t) ^ (l + 1) * (altOneTwoHarmonic (k + 1) (l + 1) : ℂ) -
                  (8 * t) ^ (l + 1) * (altOneTwoHarmonic k (l + 1) : ℂ))) =
          (8 * t) ^ (l + 1) *
            (((k + 1 : ℕ) : ℂ) *
              (((k + 2 : ℕ) : ℂ) ^ 2 *
                  ((altOneTwoHarmonic (k + 2) (l + 1) : ℂ) -
                    (altOneTwoHarmonic (k + 1) (l + 1) : ℂ)) +
                ((k + 1 : ℕ) : ℂ) ^ 2 *
                  ((altOneTwoHarmonic (k + 1) (l + 1) : ℂ) -
                    (altOneTwoHarmonic k (l + 1) : ℂ)))) := by ring
        _ = (8 * t) ^ (l + 1) * ((-1 : ℂ) ^ k * (altOneTwoHarmonic k l : ℂ)) := by rw [hr]
    rw [hsplit, altOneTwoPoly_eq_sum_range (by omega : k ≤ k + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  calc
    ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) ^ 2 * altOneTwoPoly (k + 2) t =
      ((k + 1 : ℕ) : ℂ) *
        (((k + 2 : ℕ) : ℂ) ^ 2 * (altOneTwoPoly (k + 2) t - altOneTwoPoly (k + 1) t) +
          ((k + 1 : ℕ) : ℂ) ^ 2 * (altOneTwoPoly (k + 1) t - altOneTwoPoly k t)) +
        ((k + 1 : ℕ) : ℂ) * (2 * (k : ℂ) + 3) * altOneTwoPoly (k + 1) t +
        ((k + 1 : ℕ) : ℂ) ^ 3 * altOneTwoPoly k t := by
          push_cast
          ring
    _ = ((k + 1 : ℕ) : ℂ) * (2 * (k : ℂ) + 3) * altOneTwoPoly (k + 1) t +
          (((k + 1 : ℕ) : ℂ) ^ 3 + (-1 : ℂ) ^ k * (8 * t)) * altOneTwoPoly k t := by
          rw [hdiff]
          ring

end StepRecurrence

/-! ### Section 2: Positivity, Ratio Invariants, and Positive-Axis Growth Bounds -/

section PositiveAxis

/-- The $m$-th partial product $\prod_{j = 1}^{m} (1 + t / j^3)$. -/
noncomputable def cubicPartialProd (m : ℕ) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.range m, (1 + t / ((j + 1 : ℕ) : ℝ) ^ 3)

/-- Explicit formula for `MultipleZeta.cubicPartialProd`. -/
theorem cubicPartialProd_def (m : ℕ) (t : ℝ) :
    cubicPartialProd m t = ∏ j ∈ Finset.range m, (1 + t / ((j + 1 : ℕ) : ℝ) ^ 3) := by rfl

/-- At $m = 0$, `MultipleZeta.cubicPartialProd` equals $1$. -/
@[simp]
theorem cubicPartialProd_zero (t : ℝ) : cubicPartialProd 0 t = 1 := by
  simp [cubicPartialProd_def]

/-- Successor formula for `MultipleZeta.cubicPartialProd`. -/
theorem cubicPartialProd_succ (m : ℕ) (t : ℝ) :
    cubicPartialProd (m + 1) t = cubicPartialProd m t * (1 + t / ((m + 1 : ℕ) : ℝ) ^ 3) := by
  simp [cubicPartialProd_def, Finset.prod_range_succ]

/-- Positivity of `MultipleZeta.cubicPartialProd` for $t \ge 0$. -/
theorem cubicPartialProd_pos (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 < cubicPartialProd m t := by
  rw [cubicPartialProd_def]
  exact Finset.prod_pos fun j _ ↦ by positivity

private lemma altOneTwoPolyReal_odd_step (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    2 * (m : ℝ) * (2 * (m : ℝ) + 1) ^ 2 * altOneTwoPolyReal (2 * m + 1) t =
      2 * (m : ℝ) * (4 * (m : ℝ) + 1) * altOneTwoPolyReal (2 * m) t +
        8 * ((m : ℝ) ^ 3 - t) * altOneTwoPolyReal (2 * m - 1) t := by
  have hrec := altOneTwoPolyReal_recurrence (2 * m - 1) t
  have hidx2 : 2 * m - 1 + 2 = 2 * m + 1 := by omega
  have hidx1 : 2 * m - 1 + 1 = 2 * m := by omega
  rw [hidx2, hidx1] at hrec
  have hpow : (-1 : ℝ) ^ (2 * m - 1) = -1 := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
    have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [this, pow_succ, pow_mul]
    norm_num
  have hcast3 : (2 * ((2 * m - 1 : ℕ) : ℝ) + 3) = 4 * (m : ℝ) + 1 := by
    have h1 : 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [hpow, hcast3] at hrec
  push_cast at hrec
  linarith

private lemma altOneTwoPolyReal_even_step (m : ℕ) (t : ℝ) :
    4 * (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 * altOneTwoPolyReal (2 * m + 2) t =
      (2 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * altOneTwoPolyReal (2 * m + 1) t +
        ((2 * (m : ℝ) + 1) ^ 3 + 8 * t) * altOneTwoPolyReal (2 * m) t := by
  have hrec := altOneTwoPolyReal_recurrence (2 * m) t
  have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have hcast1 : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m : ℝ) + 1) := by push_cast; ring
  have hcast3 : (2 * ((2 * m : ℕ) : ℝ) + 3) = 4 * (m : ℝ) + 3 := by push_cast; ring
  rw [hpow, hcast1, hcast2, hcast3] at hrec
  linarith

private lemma mobius_ratio_bounds {m t s : ℝ} (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hs_pos : 0 < s)
    (hlo : s ≤ (m ^ 2 * (2 * m + 1) + 2 * t) / ((2 * m + 1) * (m ^ 2 + 2 * t)) ∨
      s ≤ (4 * m ^ 4 + 12 * m ^ 3 + 3 * m ^ 2 + 4 * m * t + 2 * t) /
        ((2 * m + 1) ^ 2 * (3 * m ^ 2 + 2 * t)))
    (hhi : (m ^ 2 * (2 * m + 1) + 2 * t) / ((2 * m + 1) * (m ^ 2 + 2 * t)) ≤ s ∨
      (4 * m ^ 4 + 12 * m ^ 3 + 3 * m ^ 2 + 4 * m * t + 2 * t) /
        ((2 * m + 1) ^ 2 * (3 * m ^ 2 + 2 * t)) ≤ s) :
    1 + 2 * t / (m + 1) ^ 2 ≤
      (4 * m + 3) / (4 * (m + 1) ^ 2) +
        ((2 * m + 1) ^ 3 + 8 * t) / (4 * (2 * m + 1) * (m + 1) ^ 2) / s ∧
    (4 * m + 3) / (4 * (m + 1) ^ 2) +
        ((2 * m + 1) ^ 3 + 8 * t) / (4 * (2 * m + 1) * (m + 1) ^ 2) / s ≤
      3 + 2 * t / (m + 1) ^ 2 := by
  have hm_pos : 0 < m := by linarith
  have h2m1_pos : 0 < 2 * m + 1 := by positivity
  have hm1_pos : 0 < m + 1 := by positivity
  have hcoeff_pos : 0 < ((2 * m + 1) ^ 3 + 8 * t) / (4 * (2 * m + 1) * (m + 1) ^ 2) := by
    positivity
  set sL : ℝ := (m ^ 2 * (2 * m + 1) + 2 * t) / ((2 * m + 1) * (m ^ 2 + 2 * t))
  set sU : ℝ := (4 * m ^ 4 + 12 * m ^ 3 + 3 * m ^ 2 + 4 * m * t + 2 * t) /
    ((2 * m + 1) ^ 2 * (3 * m ^ 2 + 2 * t))
  have hsL_pos : 0 < sL := by positivity
  have hsU_pos : 0 < sU := by positivity
  have hL_ge : 1 + 2 * t / (m + 1) ^ 2 ≤
      (4 * m + 3) / (4 * (m + 1) ^ 2) +
        ((2 * m + 1) ^ 3 + 8 * t) / (4 * (2 * m + 1) * (m + 1) ^ 2) / sL := by
    have hd1 : 0 < m ^ 2 * (2 * m + 1) + 2 * t := by positivity
    rw [sub_nonneg.symm]
    have hdiff :
        (4 * m + 3) / (4 * (m + 1) ^ 2) +
          ((2 * m + 1) ^ 3 + 8 * t) / (4 * (2 * m + 1) * (m + 1) ^ 2) / sL -
          (1 + 2 * t / (m + 1) ^ 2) =
        4 * m * t * (4 * m + 1) / (4 * (m + 1) ^ 2 * (m ^ 2 * (2 * m + 1) + 2 * t)) := by
      dsimp only [sL]
      field_simp [ne_of_gt h2m1_pos, ne_of_gt hm1_pos, ne_of_gt hd1]
      ring
    rw [hdiff]
    positivity
  have hL_le :
      (4 * m + 3) / (4 * (m + 1) ^ 2) +
        ((2 * m + 1) ^ 3 + 8 * t) / (4 * (2 * m + 1) * (m + 1) ^ 2) / sL ≤
      3 + 2 * t / (m + 1) ^ 2 := by
    have hd1 : 0 < m ^ 2 * (2 * m + 1) + 2 * t := by positivity
    rw [sub_nonneg.symm]
    have hdiff :
        3 + 2 * t / (m + 1) ^ 2 -
          ((4 * m + 3) / (4 * (m + 1) ^ 2) +
            ((2 * m + 1) ^ 3 + 8 * t) / (4 * (2 * m + 1) * (m + 1) ^ 2) / sL) =
        (8 * m ^ 2 * (m + 1) ^ 2 * (2 * m + 1) + 4 * t * (7 * m + 4)) /
          (4 * (m + 1) ^ 2 * (m ^ 2 * (2 * m + 1) + 2 * t)) := by
      dsimp only [sL]
      field_simp [ne_of_gt h2m1_pos, ne_of_gt hm1_pos, ne_of_gt hd1]
      ring
    rw [hdiff]
    positivity
  have hU_ge : 1 + 2 * t / (m + 1) ^ 2 ≤
      (4 * m + 3) / (4 * (m + 1) ^ 2) +
        ((2 * m + 1) ^ 3 + 8 * t) / (4 * (2 * m + 1) * (m + 1) ^ 2) / sU := by
    have hd1 : 0 < 4 * m ^ 4 + 12 * m ^ 3 + 3 * m ^ 2 + 4 * m * t + 2 * t := by positivity
    rw [sub_nonneg.symm]
    have hdiff :
        (4 * m + 3) / (4 * (m + 1) ^ 2) +
          ((2 * m + 1) ^ 3 + 8 * t) / (4 * (2 * m + 1) * (m + 1) ^ 2) / sU -
          (1 + 2 * t / (m + 1) ^ 2) =
        (8 * m ^ 4 * (2 * m + 1) ^ 2 + 4 * m * (6 * m + 1) * t) /
          (4 * (m + 1) ^ 2 * (4 * m ^ 4 + 12 * m ^ 3 + 3 * m ^ 2 + 4 * m * t + 2 * t)) := by
      dsimp only [sU]
      field_simp [ne_of_gt h2m1_pos, ne_of_gt hm1_pos, ne_of_gt hd1]
      ring
    rw [hdiff]
    positivity
  have hU_le :
      (4 * m + 3) / (4 * (m + 1) ^ 2) +
        ((2 * m + 1) ^ 3 + 8 * t) / (4 * (2 * m + 1) * (m + 1) ^ 2) / sU ≤
      3 + 2 * t / (m + 1) ^ 2 := by
    have hd1 : 0 < 4 * m ^ 4 + 12 * m ^ 3 + 3 * m ^ 2 + 4 * m * t + 2 * t := by positivity
    rw [sub_nonneg.symm]
    have hdiff :
        3 + 2 * t / (m + 1) ^ 2 -
          ((4 * m + 3) / (4 * (m + 1) ^ 2) +
            ((2 * m + 1) ^ 3 + 8 * t) / (4 * (2 * m + 1) * (m + 1) ^ 2) / sU) =
        (8 * m ^ 2 * (16 * m ^ 3 + 30 * m ^ 2 + 18 * m + 3) +
          (32 * m ^ 3 + 56 * m ^ 2 + 60 * m + 16) * t) /
          (4 * (m + 1) ^ 2 * (4 * m ^ 4 + 12 * m ^ 3 + 3 * m ^ 2 + 4 * m * t + 2 * t)) := by
      dsimp only [sU]
      field_simp [ne_of_gt h2m1_pos, ne_of_gt hm1_pos, ne_of_gt hd1]
      ring
    rw [hdiff]
    positivity
  constructor
  · rcases hlo with hsL | hsU
    · exact hL_ge.trans (by gcongr)
    · exact hU_ge.trans (by gcongr)
  · rcases hhi with hsL | hsU
    · exact (show _ ≤ _ by gcongr).trans hL_le
    · exact (show _ ≤ _ by gcongr).trans hU_le

/-- Positivity and invariant ratio bounds on the nonnegative real axis: for all $m \ge 1$ and
$t \ge 0$, $S_{2m-1}(t) > 0$, $S_{2m}(t) > 0$, and
$$1 + \frac{2t}{m^2} \le \frac{S_{2m}(t)}{S_{2m-1}(t)} \le 3 + \frac{2t}{m^2}.$$ -/
theorem altOneTwoPolyReal_pos_and_ratio {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    0 < altOneTwoPolyReal (2 * m - 1) t ∧
    0 < altOneTwoPolyReal (2 * m) t ∧
    1 + 2 * t / (m : ℝ) ^ 2 ≤ altOneTwoPolyReal (2 * m) t / altOneTwoPolyReal (2 * m - 1) t ∧
    altOneTwoPolyReal (2 * m) t / altOneTwoPolyReal (2 * m - 1) t ≤ 3 + 2 * t / (m : ℝ) ^ 2 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
  induction n with
  | zero =>
    have h1 : 2 * Nat.succ 0 - 1 = 1 := rfl
    have h2 : 2 * Nat.succ 0 = 2 := rfl
    rw [h1, h2, altOneTwoPolyReal_one, altOneTwoPolyReal_two]
    simp only [Nat.cast_one, one_pow, div_one]
    refine ⟨by norm_num, by linarith, by linarith, by linarith⟩
  | succ k ih =>
    set m : ℕ := k + 1
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    obtain ⟨hodd_pos, heven_pos, hr_lo, hr_hi⟩ := ih (by omega)
    change 0 < altOneTwoPolyReal (2 * m - 1) t at hodd_pos
    change 0 < altOneTwoPolyReal (2 * m) t at heven_pos
    change 1 + 2 * t / (m : ℝ) ^ 2 ≤
      altOneTwoPolyReal (2 * m) t / altOneTwoPolyReal (2 * m - 1) t at hr_lo
    change altOneTwoPolyReal (2 * m) t / altOneTwoPolyReal (2 * m - 1) t ≤
      3 + 2 * t / (m : ℝ) ^ 2 at hr_hi
    set r : ℝ := altOneTwoPolyReal (2 * m) t / altOneTwoPolyReal (2 * m - 1) t
    have hr_pos : 0 < r := div_pos heven_pos hodd_pos
    have hstep1 := altOneTwoPolyReal_odd_step m hm1 t
    have hratio_odd :
        altOneTwoPolyReal (2 * m + 1) t / altOneTwoPolyReal (2 * m - 1) t =
          1 + (4 * (m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 * (r - (1 + 2 * t / (m : ℝ) ^ 2)) +
            2 * t / ((m : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) := by
      have hden : 2 * (m : ℝ) * (2 * (m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      have hS2m : altOneTwoPolyReal (2 * m) t = r * altOneTwoPolyReal (2 * m - 1) t :=
        (div_mul_cancel₀ _ (ne_of_gt hodd_pos)).symm
      rw [hS2m] at hstep1
      have hdiv : altOneTwoPolyReal (2 * m + 1) t / altOneTwoPolyReal (2 * m - 1) t =
          (2 * (m : ℝ) * (4 * (m : ℝ) + 1) * r + 8 * ((m : ℝ) ^ 3 - t)) /
            (2 * (m : ℝ) * (2 * (m : ℝ) + 1) ^ 2) := by
        rw [div_eq_div_iff (ne_of_gt hodd_pos) hden]
        linarith
      rw [hdiv]
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (m : ℝ)),
        ne_of_gt (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1)]
      ring
    have hodd_next_pos : 0 < altOneTwoPolyReal (2 * m + 1) t := by
      have hge1 : 1 ≤ altOneTwoPolyReal (2 * m + 1) t / altOneTwoPolyReal (2 * m - 1) t := by
        rw [hratio_odd]
        have h1 : 0 ≤ (4 * (m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 *
            (r - (1 + 2 * t / (m : ℝ) ^ 2)) :=
          mul_nonneg (by positivity) (by linarith)
        have h2 : 0 ≤ 2 * t / ((m : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) := by positivity
        linarith
      exact (lt_div_iff₀ hodd_pos).mp (lt_of_lt_of_le zero_lt_one hge1) |> fun h ↦ by linarith
    have hstep2 := altOneTwoPolyReal_even_step m t
    have heven_next_pos : 0 < altOneTwoPolyReal (2 * m + 2) t := by
      have hden_pos : 0 < 4 * (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 := by positivity
      have hrhs_pos : 0 < (2 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) *
            altOneTwoPolyReal (2 * m + 1) t +
          ((2 * (m : ℝ) + 1) ^ 3 + 8 * t) * altOneTwoPolyReal (2 * m) t := by positivity
      nlinarith
    set s : ℝ := altOneTwoPolyReal (2 * m + 1) t / altOneTwoPolyReal (2 * m) t
    have hs_pos : 0 < s := div_pos hodd_next_pos heven_pos
    have hs_eq : s = (4 * (m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 +
        4 * ((m : ℝ) ^ 3 - t) / ((m : ℝ) * (2 * (m : ℝ) + 1) ^ 2 * r) := by
      have hS2m : altOneTwoPolyReal (2 * m) t = r * altOneTwoPolyReal (2 * m - 1) t :=
        (div_mul_cancel₀ _ (ne_of_gt hodd_pos)).symm
      have hs_alt : s =
          (2 * (m : ℝ) * (4 * (m : ℝ) + 1) * r + 8 * ((m : ℝ) ^ 3 - t)) /
            (2 * (m : ℝ) * (2 * (m : ℝ) + 1) ^ 2 * r) := by
        dsimp only [s]
        rw [hS2m] at hstep1 ⊢
        rw [div_eq_div_iff (by positivity) (by positivity)]
        have : 2 * (m : ℝ) * (2 * (m : ℝ) + 1) ^ 2 * altOneTwoPolyReal (2 * m + 1) t * r =
            (2 * (m : ℝ) * (4 * (m : ℝ) + 1) * (r * altOneTwoPolyReal (2 * m - 1) t) +
              8 * ((m : ℝ) ^ 3 - t) * altOneTwoPolyReal (2 * m - 1) t) * r :=
          congr_arg (· * r) hstep1
        linarith
      rw [hs_alt]
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (m : ℝ)),
        ne_of_gt (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1), ne_of_gt hr_pos]
      ring
    have hrm_next_eq :
        altOneTwoPolyReal (2 * m + 2) t / altOneTwoPolyReal (2 * m + 1) t =
          (4 * (m : ℝ) + 3) / (4 * ((m : ℝ) + 1) ^ 2) +
            ((2 * (m : ℝ) + 1) ^ 3 + 8 * t) /
              (4 * (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) ^ 2) / s := by
      have hS2m1 : altOneTwoPolyReal (2 * m + 1) t = s * altOneTwoPolyReal (2 * m) t :=
        (div_mul_cancel₀ _ (ne_of_gt heven_pos)).symm
      have hrm_alt : altOneTwoPolyReal (2 * m + 2) t / altOneTwoPolyReal (2 * m + 1) t =
          ((2 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * s + ((2 * (m : ℝ) + 1) ^ 3 + 8 * t)) /
            (4 * (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 * s) := by
        rw [hS2m1] at hstep2 ⊢
        rw [div_eq_div_iff (by positivity) (by positivity)]
        have : 4 * (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 * altOneTwoPolyReal (2 * m + 2) t * s =
            ((2 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * (s * altOneTwoPolyReal (2 * m) t) +
              ((2 * (m : ℝ) + 1) ^ 3 + 8 * t) * altOneTwoPolyReal (2 * m) t) * s :=
          congr_arg (· * s) hstep2
        linarith
      rw [hrm_alt]
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (m : ℝ) + 1),
        ne_of_gt (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1), ne_of_gt hs_pos]
    set sL : ℝ := ((m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) + 2 * t) /
      ((2 * (m : ℝ) + 1) * ((m : ℝ) ^ 2 + 2 * t))
    set sU : ℝ := (4 * (m : ℝ) ^ 4 + 12 * (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 +
        4 * (m : ℝ) * t + 2 * t) /
      ((2 * (m : ℝ) + 1) ^ 2 * (3 * (m : ℝ) ^ 2 + 2 * t))
    have hsL_eq : (4 * (m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 +
        4 * ((m : ℝ) ^ 3 - t) / ((m : ℝ) * (2 * (m : ℝ) + 1) ^ 2 * (1 + 2 * t / (m : ℝ) ^ 2)) =
        sL := by
      dsimp only [sL]
      have hd1 : (m : ℝ) ^ 2 + 2 * t ≠ 0 := by positivity
      have hd2 : 1 + 2 * t / (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (m : ℝ)),
        ne_of_gt (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1), hd1, hd2]
      ring
    have hsU_eq : (4 * (m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 +
        4 * ((m : ℝ) ^ 3 - t) / ((m : ℝ) * (2 * (m : ℝ) + 1) ^ 2 * (3 + 2 * t / (m : ℝ) ^ 2)) =
        sU := by
      dsimp only [sU]
      have hd1 : 3 * (m : ℝ) ^ 2 + 2 * t ≠ 0 := by positivity
      have hd2 : 3 + 2 * t / (m : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (m : ℝ)),
        ne_of_gt (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1), hd1, hd2]
      ring
    have hs_between : (s ≤ sL ∨ s ≤ sU) ∧ (sL ≤ s ∨ sU ≤ s) := by
      by_cases hsign : t ≤ (m : ℝ) ^ 3
      · have hnum_nn : 0 ≤ 4 * ((m : ℝ) ^ 3 - t) := by linarith
        have hs_le_sL : s ≤ sL := by
          rw [hs_eq, ← hsL_eq]
          gcongr
        have hsU_le_s : sU ≤ s := by
          rw [hs_eq, ← hsU_eq]
          gcongr
        exact ⟨Or.inl hs_le_sL, Or.inr hsU_le_s⟩
      · have hnum_nn : 0 ≤ 4 * (t - (m : ℝ) ^ 3) := by linarith
        have hrew : ∀ x : ℝ, (4 * (m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 +
            4 * ((m : ℝ) ^ 3 - t) / ((m : ℝ) * (2 * (m : ℝ) + 1) ^ 2 * x) =
            (4 * (m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 -
            4 * (t - (m : ℝ) ^ 3) / ((m : ℝ) * (2 * (m : ℝ) + 1) ^ 2 * x) := by
          intro x; ring
        have hsL_le_s : sL ≤ s := by
          rw [← hsL_eq, hs_eq, hrew, hrew]
          refine sub_le_sub_left ?_ _
          exact div_le_div_of_nonneg_left hnum_nn (by positivity)
            (mul_le_mul_of_nonneg_left hr_lo (by positivity))
        have hs_le_sU : s ≤ sU := by
          rw [hs_eq, ← hsU_eq, hrew, hrew]
          refine sub_le_sub_left ?_ _
          exact div_le_div_of_nonneg_left hnum_nn (by positivity)
            (mul_le_mul_of_nonneg_left hr_hi (by positivity))
        exact ⟨Or.inr hs_le_sU, Or.inl hsL_le_s⟩
    obtain ⟨hnext_lo, hnext_hi⟩ :=
      mobius_ratio_bounds hm_real ht hs_pos hs_between.1 hs_between.2
    have hidx1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hidx2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have hcast_m1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hidx1, hidx2, hcast_m1, hrm_next_eq]
    exact ⟨hodd_next_pos, heven_next_pos, hnext_lo, hnext_hi⟩

/-- Uniform positive-axis upper bound: if $t \ge 0$ and $M \ge 1$ satisfies
$(M - 1)^3 \le t \le M^3$, then for every $m \ge M$,
$$S_{2m}(t) \le (2M^2 + 3M) \prod_{j=1}^{m} \left(1 + \frac{t}{j^3}\right).$$ -/
theorem altOneTwoPolyReal_even_le_poly_mul_cubicPartialProd
    {t : ℝ} (ht : 0 ≤ t) {M : ℕ} (hM : 1 ≤ M)
    (hlo : ((M - 1 : ℕ) : ℝ) ^ 3 ≤ t) (hhi : t ≤ (M : ℝ) ^ 3)
    {m : ℕ} (hm : M ≤ m) :
    altOneTwoPolyReal (2 * m) t ≤ (2 * (M : ℝ) ^ 2 + 3 * (M : ℝ)) * cubicPartialProd m t := by
  have hpre : ∀ k : ℕ, 1 ≤ k → k ≤ M →
      altOneTwoPolyReal (2 * k - 1) t ≤ (k : ℝ) * cubicPartialProd (k - 1) t := by
    intro k hk1 hkM
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨n, rfl⟩
    induction n with
    | zero =>
      have h1 : 2 * Nat.succ 0 - 1 = 1 := rfl
      have h0 : Nat.succ 0 - 1 = 0 := rfl
      rw [h1, h0, altOneTwoPolyReal_one, cubicPartialProd_zero]
      simp
    | succ j ih =>
      set r : ℕ := j + 1
      have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le j)
      have hr_lt : r ≤ M - 1 := by omega
      have htr : (r : ℝ) ^ 3 ≤ t := by
        have hle : (r : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hr_lt
        exact (pow_le_pow_left₀ (by positivity) hle 3).trans hlo
      have hih := ih (by omega) (by omega)
      change altOneTwoPolyReal (2 * r - 1) t ≤ (r : ℝ) * cubicPartialProd (r - 1) t at hih
      obtain ⟨hodd_pos, _, _, hr_hi⟩ := altOneTwoPolyReal_pos_and_ratio hr1 ht
      have hstep1 := altOneTwoPolyReal_odd_step r hr1 t
      have hS2r_le : altOneTwoPolyReal (2 * r) t ≤
          (3 + 2 * t / (r : ℝ) ^ 2) * altOneTwoPolyReal (2 * r - 1) t :=
        (div_le_iff₀ hodd_pos).mp hr_hi
      have hquot :
          altOneTwoPolyReal (2 * r + 1) t / altOneTwoPolyReal (2 * r - 1) t ≤
            (1 + t / (r : ℝ) ^ 3) * (((r : ℝ) + 1) / (r : ℝ)) := by
        have hden_pos : 0 < 2 * (r : ℝ) * (2 * (r : ℝ) + 1) ^ 2 := by positivity
        have hstep_le :
            altOneTwoPolyReal (2 * r + 1) t / altOneTwoPolyReal (2 * r - 1) t ≤
              1 + 2 * (4 * (r : ℝ) + 1) / (2 * (r : ℝ) + 1) ^ 2 +
                2 * t / ((r : ℝ) ^ 2 * (2 * (r : ℝ) + 1)) := by
          have h1 : altOneTwoPolyReal (2 * r + 1) t ≤
              ((2 * (r : ℝ) * (4 * (r : ℝ) + 1) * (3 + 2 * t / (r : ℝ) ^ 2) +
                8 * ((r : ℝ) ^ 3 - t)) / (2 * (r : ℝ) * (2 * (r : ℝ) + 1) ^ 2)) *
                altOneTwoPolyReal (2 * r - 1) t := by
            have hmul : 2 * (r : ℝ) * (2 * (r : ℝ) + 1) ^ 2 *
                altOneTwoPolyReal (2 * r + 1) t ≤
                (2 * (r : ℝ) * (4 * (r : ℝ) + 1) * (3 + 2 * t / (r : ℝ) ^ 2) +
                  8 * ((r : ℝ) ^ 3 - t)) * altOneTwoPolyReal (2 * r - 1) t := by
              have hfac_pos : 0 ≤ 2 * (r : ℝ) * (4 * (r : ℝ) + 1) := by positivity
              nlinarith [hstep1, hS2r_le]
            rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
            linarith
          have hdiv := (div_le_iff₀ hodd_pos).mpr h1
          have halg : (2 * (r : ℝ) * (4 * (r : ℝ) + 1) * (3 + 2 * t / (r : ℝ) ^ 2) +
                8 * ((r : ℝ) ^ 3 - t)) / (2 * (r : ℝ) * (2 * (r : ℝ) + 1) ^ 2) =
              1 + 2 * (4 * (r : ℝ) + 1) / (2 * (r : ℝ) + 1) ^ 2 +
                2 * t / ((r : ℝ) ^ 2 * (2 * (r : ℝ) + 1)) := by
            field_simp [ne_of_gt (by positivity : (0 : ℝ) < (r : ℝ)),
              ne_of_gt (by positivity : (0 : ℝ) < 2 * (r : ℝ) + 1)]
            ring
          linarith
        refine hstep_le.trans ?_
        rw [sub_nonneg.symm]
        have hdiff :
            (1 + t / (r : ℝ) ^ 3) * (((r : ℝ) + 1) / (r : ℝ)) -
              (1 + 2 * (4 * (r : ℝ) + 1) / (2 * (r : ℝ) + 1) ^ 2 +
                2 * t / ((r : ℝ) ^ 2 * (2 * (r : ℝ) + 1))) =
            ((r : ℝ) ^ 3 * ((2 * (r : ℝ) + 1) ^ 2 - 2 * (r : ℝ) * (4 * (r : ℝ) + 1)) +
              t * (3 * (r : ℝ) + 1) * (2 * (r : ℝ) + 1)) /
              ((r : ℝ) ^ 4 * (2 * (r : ℝ) + 1) ^ 2) := by
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < (r : ℝ)),
            ne_of_gt (by positivity : (0 : ℝ) < 2 * (r : ℝ) + 1)]
          ring
        rw [hdiff]
        have hnum_nn : 0 ≤ (r : ℝ) ^ 3 * ((2 * (r : ℝ) + 1) ^ 2 - 2 * (r : ℝ) * (4 * (r : ℝ) + 1)) +
            t * (3 * (r : ℝ) + 1) * (2 * (r : ℝ) + 1) := by
          have hr_pos : 0 < (r : ℝ) := by positivity
          have h1 : (r : ℝ) ^ 3 * (3 * (r : ℝ) + 1) * (2 * (r : ℝ) + 1) ≤
              t * (3 * (r : ℝ) + 1) * (2 * (r : ℝ) + 1) := by
            nlinarith [htr]
          have h2 : (r : ℝ) ^ 3 * ((2 * (r : ℝ) + 1) ^ 2 - 2 * (r : ℝ) * (4 * (r : ℝ) + 1)) +
              (r : ℝ) ^ 3 * (3 * (r : ℝ) + 1) * (2 * (r : ℝ) + 1) =
              (r : ℝ) ^ 3 * (2 * (r : ℝ) ^ 2 + 7 * (r : ℝ) + 2) := by ring
          have h3 : 0 ≤ (r : ℝ) ^ 3 * (2 * (r : ℝ) ^ 2 + 7 * (r : ℝ) + 2) := by positivity
          linarith
        exact div_nonneg hnum_nn (by positivity)
      have hidx : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      have hsub : r + 1 - 1 = (r - 1) + 1 := by omega
      rw [hidx, hsub, cubicPartialProd_succ]
      have hidx_r : ((r - 1 + 1 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast (by omega : r - 1 + 1 = r)
      rw [hidx_r]
      have hnext := (div_le_iff₀ hodd_pos).mp hquot
      calc altOneTwoPolyReal (2 * r + 1) t
          ≤ (1 + t / (r : ℝ) ^ 3) * (((r : ℝ) + 1) / (r : ℝ)) *
              altOneTwoPolyReal (2 * r - 1) t := hnext
        _ ≤ (1 + t / (r : ℝ) ^ 3) * (((r : ℝ) + 1) / (r : ℝ)) *
              ((r : ℝ) * cubicPartialProd (r - 1) t) := by
            exact mul_le_mul_of_nonneg_left hih (by positivity)
        _ = ((r + 1 : ℕ) : ℝ) * (cubicPartialProd (r - 1) t * (1 + t / (r : ℝ) ^ 3)) := by
            push_cast
            field_simp [ne_of_gt (by positivity : (0 : ℝ) < (r : ℝ))]
  have hbase : altOneTwoPolyReal (2 * M) t ≤
      (2 * (M : ℝ) ^ 2 + 3 * (M : ℝ)) * cubicPartialProd M t := by
    have hM_odd := hpre M hM le_rfl
    obtain ⟨hodd_pos, _, _, hr_hi⟩ := altOneTwoPolyReal_pos_and_ratio hM ht
    have hS2M := (div_le_iff₀ hodd_pos).mp hr_hi
    have hprod_le : cubicPartialProd (M - 1) t ≤ cubicPartialProd M t := by
      have hsub : M = (M - 1) + 1 := by omega
      conv_rhs => rw [hsub, cubicPartialProd_succ]
      have hfac : 1 ≤ 1 + t / ((M - 1 + 1 : ℕ) : ℝ) ^ 3 := by
        have : 0 ≤ t / ((M - 1 + 1 : ℕ) : ℝ) ^ 3 := by positivity
        linarith
      have hpos : 0 < cubicPartialProd (M - 1) t := cubicPartialProd_pos (M - 1) ht
      nlinarith
    have hfac_le : (3 + 2 * t / (M : ℝ) ^ 2) * (M : ℝ) ≤ 2 * (M : ℝ) ^ 2 + 3 * (M : ℝ) := by
      have hM_pos : 0 < (M : ℝ) := by positivity
      have hdiv : 2 * t / (M : ℝ) ^ 2 ≤ 2 * (M : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hhi]
      nlinarith [mul_le_mul_of_nonneg_right hdiv (le_of_lt hM_pos)]
    calc altOneTwoPolyReal (2 * M) t
        ≤ (3 + 2 * t / (M : ℝ) ^ 2) * altOneTwoPolyReal (2 * M - 1) t := hS2M
      _ ≤ (3 + 2 * t / (M : ℝ) ^ 2) * ((M : ℝ) * cubicPartialProd (M - 1) t) :=
          mul_le_mul_of_nonneg_left hM_odd (by positivity)
      _ = ((3 + 2 * t / (M : ℝ) ^ 2) * (M : ℝ)) * cubicPartialProd (M - 1) t := by ring
      _ ≤ (2 * (M : ℝ) ^ 2 + 3 * (M : ℝ)) * cubicPartialProd (M - 1) t :=
          mul_le_mul_of_nonneg_right hfac_le (le_of_lt (cubicPartialProd_pos _ ht))
      _ ≤ (2 * (M : ℝ) ^ 2 + 3 * (M : ℝ)) * cubicPartialProd M t :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    set k : ℕ := M + d
    have hkM : M ≤ k := Nat.le_add_right M d
    have hk1 : 1 ≤ k := le_trans hM hkM
    have htk : t ≤ (k : ℝ) ^ 3 := by
      have hMk : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkM
      exact hhi.trans (pow_le_pow_left₀ (by positivity) hMk 3)
    obtain ⟨hodd_pos, heven_pos, hr_lo, _⟩ := altOneTwoPolyReal_pos_and_ratio hk1 ht
    have hstep1 := altOneTwoPolyReal_odd_step k hk1 t
    have hstep2 := altOneTwoPolyReal_even_step k t
    have hs_le : altOneTwoPolyReal (2 * k + 1) t / altOneTwoPolyReal (2 * k) t ≤
        ((k : ℝ) ^ 2 * (2 * (k : ℝ) + 1) + 2 * t) /
          ((2 * (k : ℝ) + 1) * ((k : ℝ) ^ 2 + 2 * t)) := by
      set r : ℝ := altOneTwoPolyReal (2 * k) t / altOneTwoPolyReal (2 * k - 1) t
      have hr_pos : 0 < r := div_pos heven_pos hodd_pos
      have hs_eq : altOneTwoPolyReal (2 * k + 1) t / altOneTwoPolyReal (2 * k) t =
          (4 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ 2 +
            4 * ((k : ℝ) ^ 3 - t) / ((k : ℝ) * (2 * (k : ℝ) + 1) ^ 2 * r) := by
        have hS2k : altOneTwoPolyReal (2 * k) t = r * altOneTwoPolyReal (2 * k - 1) t :=
          (div_mul_cancel₀ _ (ne_of_gt hodd_pos)).symm
        have hs_alt : altOneTwoPolyReal (2 * k + 1) t / altOneTwoPolyReal (2 * k) t =
            (2 * (k : ℝ) * (4 * (k : ℝ) + 1) * r + 8 * ((k : ℝ) ^ 3 - t)) /
              (2 * (k : ℝ) * (2 * (k : ℝ) + 1) ^ 2 * r) := by
          rw [hS2k] at hstep1 ⊢
          rw [div_eq_div_iff (by positivity) (by positivity)]
          have : 2 * (k : ℝ) * (2 * (k : ℝ) + 1) ^ 2 * altOneTwoPolyReal (2 * k + 1) t * r =
              (2 * (k : ℝ) * (4 * (k : ℝ) + 1) * (r * altOneTwoPolyReal (2 * k - 1) t) +
                8 * ((k : ℝ) ^ 3 - t) * altOneTwoPolyReal (2 * k - 1) t) * r :=
            congr_arg (· * r) hstep1
          linarith
        rw [hs_alt]
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < (k : ℝ)),
          ne_of_gt (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1), ne_of_gt hr_pos]
        ring
      have hnum_nn : 0 ≤ 4 * ((k : ℝ) ^ 3 - t) := by linarith
      have hle_L :
          (4 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ 2 +
            4 * ((k : ℝ) ^ 3 - t) / ((k : ℝ) * (2 * (k : ℝ) + 1) ^ 2 * r) ≤
          (4 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ 2 +
            4 * ((k : ℝ) ^ 3 - t) /
              ((k : ℝ) * (2 * (k : ℝ) + 1) ^ 2 * (1 + 2 * t / (k : ℝ) ^ 2)) := by
        gcongr
      have halg : (4 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ 2 +
            4 * ((k : ℝ) ^ 3 - t) /
              ((k : ℝ) * (2 * (k : ℝ) + 1) ^ 2 * (1 + 2 * t / (k : ℝ) ^ 2)) =
          ((k : ℝ) ^ 2 * (2 * (k : ℝ) + 1) + 2 * t) /
            ((2 * (k : ℝ) + 1) * ((k : ℝ) ^ 2 + 2 * t)) := by
        have hd1 : (k : ℝ) ^ 2 + 2 * t ≠ 0 := by positivity
        have hd2 : 1 + 2 * t / (k : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < (k : ℝ)),
          ne_of_gt (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1), hd1, hd2]
        ring
      linarith
    have hstep_ratio :
        altOneTwoPolyReal (2 * k + 2) t / altOneTwoPolyReal (2 * k) t ≤
          1 + t / ((k + 1 : ℕ) : ℝ) ^ 3 := by
      have hden_pos : 0 < 4 * (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 := by positivity
      have heq : altOneTwoPolyReal (2 * k + 2) t / altOneTwoPolyReal (2 * k) t =
          (4 * (k : ℝ) + 3) / (4 * ((k : ℝ) + 1) ^ 2) *
            (altOneTwoPolyReal (2 * k + 1) t / altOneTwoPolyReal (2 * k) t) +
          ((2 * (k : ℝ) + 1) ^ 3 + 8 * t) /
            (4 * (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) := by
        field_simp [ne_of_gt heven_pos, ne_of_gt hden_pos]
        linarith
      rw [heq]
      have hle1 :
          (4 * (k : ℝ) + 3) / (4 * ((k : ℝ) + 1) ^ 2) *
              (altOneTwoPolyReal (2 * k + 1) t / altOneTwoPolyReal (2 * k) t) +
            ((2 * (k : ℝ) + 1) ^ 3 + 8 * t) /
              (4 * (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) ≤
          (4 * (k : ℝ) + 3) / (4 * ((k : ℝ) + 1) ^ 2) *
              (((k : ℝ) ^ 2 * (2 * (k : ℝ) + 1) + 2 * t) /
                ((2 * (k : ℝ) + 1) * ((k : ℝ) ^ 2 + 2 * t))) +
            ((2 * (k : ℝ) + 1) ^ 3 + 8 * t) /
              (4 * (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) := by
        gcongr
      refine hle1.trans ?_
      rw [sub_nonneg.symm]
      have hcast_k1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast_k1]
      have hd1 : (k : ℝ) ^ 2 + 2 * t ≠ 0 := by positivity
      have hdiff :
          1 + t / ((k : ℝ) + 1) ^ 3 -
            ((4 * (k : ℝ) + 3) / (4 * ((k : ℝ) + 1) ^ 2) *
                (((k : ℝ) ^ 2 * (2 * (k : ℝ) + 1) + 2 * t) /
                  ((2 * (k : ℝ) + 1) * ((k : ℝ) ^ 2 + 2 * t))) +
              ((2 * (k : ℝ) + 1) ^ 3 + 8 * t) /
                (4 * (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2)) =
          t * (4 * (k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 2 * t) /
            (((k : ℝ) + 1) ^ 3 * (2 * (k : ℝ) + 1) * ((k : ℝ) ^ 2 + 2 * t)) := by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < (k : ℝ) + 1),
          ne_of_gt (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1), hd1]
        ring
      rw [hdiff]
      have hnum_nn : 0 ≤ t * (4 * (k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 2 * t) := by
        have hk_nn : 0 ≤ (k : ℝ) := by positivity
        exact mul_nonneg ht (by nlinarith [htk])
      exact div_nonneg hnum_nn (by positivity)
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [show M + (d + 1) = k + 1 by omega, hidx, cubicPartialProd_succ]
    have hmul := (div_le_iff₀ heven_pos).mp hstep_ratio
    have hih : altOneTwoPolyReal (2 * k) t ≤
        (2 * (M : ℝ) ^ 2 + 3 * (M : ℝ)) * cubicPartialProd k t := ih hkM
    calc altOneTwoPolyReal (2 * k + 2) t
        ≤ (1 + t / ((k + 1 : ℕ) : ℝ) ^ 3) * altOneTwoPolyReal (2 * k) t := hmul
      _ ≤ (1 + t / ((k + 1 : ℕ) : ℝ) ^ 3) *
            ((2 * (M : ℝ) ^ 2 + 3 * (M : ℝ)) * cubicPartialProd k t) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ = (2 * (M : ℝ) ^ 2 + 3 * (M : ℝ)) *
            (cubicPartialProd k t * (1 + t / ((k + 1 : ℕ) : ℝ) ^ 3)) := by ring

end PositiveAxis

end MultipleZeta
