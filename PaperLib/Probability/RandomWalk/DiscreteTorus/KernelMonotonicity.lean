module

public import PaperLib.Probability.RandomWalk.DiscreteTorus.SpectralKernel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# One-Dimensional Cosine-Kernel Monotonicity and Spatial Unimodality on Discrete Tori

On the one-dimensional discrete torus $\mathbb{Z}/N\mathbb{Z}$, this module establishes temporal
monotonicity, uniform-in-$N$ exponential lower bounds, and spatial unimodality along
$\{0, 1, \dots, \lfloor N / 2 \rfloor\}$ for the double-rate cosine heat kernel
`ProbabilityTheory.torusDoubleSrw1D`:

1. **Temporal antitonicity and uniform-in-$N$ exponential lower bounds**:
   `antitone_torusDoubleSrw1D_zero`, `inv_le_torusDoubleSrw1D_zero`,
   `exp_neg_four_mul_le_torusDoubleSrw1D_zero`, `torusDoubleSrw1D_zero_le_one`, spectral expansions
   and antitonicity of the first difference $p_t(0) - p_t(1)$, second difference
   $\frac{3}{2} p_t(0) - 2 p_t(1) + \frac{1}{2} p_t(2)$, and quadratic difference
   $p_t(0)^2 - 2 p_t(1)^2 + p_t(0) p_t(2)$, together with their uniform-in-$N$ exponential lower
   bounds on $[0, \infty)$.
2. **Spatial unimodality and $N = 2$ sharpness**:
   `torusDoubleSrw1D_natCast_succ_le` via Poisson uniformization (`unifStepCLM`),
   `torusDoubleSrw1D_two_le_one` for `3 ≤ N` and `0 ≤ t` (with equality at `N = 3`),
   `torusDoubleSrw1D_quad_diff_le`, and the strict failure `torusDoubleSrw1D_two_one_lt_two` at
   `N = 2`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.antitone_torusDoubleSrw1D_zero`,
  `ProbabilityTheory.exp_neg_four_mul_le_torusDoubleSrw1D_zero_sub_one`,
  `ProbabilityTheory.le_torusDoubleSrw1D_second_diff`,
  `ProbabilityTheory.exp_neg_eight_mul_le_torusDoubleSrw1D_quad_diff`.
* `ProbabilityTheory.torusDoubleSrw1D_natCast_succ_le`,
  `ProbabilityTheory.torusDoubleSrw1D_two_le_one`,
  `ProbabilityTheory.torusDoubleSrw1D_quad_diff_le`,
  `ProbabilityTheory.torusDoubleSrw1D_two_one_lt_two`.

## References

* Federico Sau, *Concentration and local smoothness of the averaging process*, arXiv:2311.14176
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set

namespace ProbabilityTheory

private lemma natCast_ne_zero_zmod {k N : ℕ} (hk : 1 ≤ k) (hkN : k < N) :
    (k : ZMod N) ≠ 0 := fun h0 ↦ by
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k N).mp h0)
  omega

/-- `t ↦ torusDoubleSrw1D N t 0` is antitone on `ℝ`. -/
theorem antitone_torusDoubleSrw1D_zero (N : ℕ) :
    Antitone (fun t : ℝ ↦ torusDoubleSrw1D N t 0) := fun _ _ hst ↦ by
  simp only [torusDoubleSrw1D_def, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div,
    Real.cos_zero, one_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  exact Real.exp_le_exp.mpr (by nlinarith [torusEigenvalue1D_nonneg N j])

/-- Lower bound `N⁻¹ ≤ torusDoubleSrw1D N t 0` for `[NeZero N]` and every `t : ℝ`. -/
theorem inv_le_torusDoubleSrw1D_zero {N : ℕ} [NeZero N] (t : ℝ) :
    (N : ℝ)⁻¹ ≤ torusDoubleSrw1D N t 0 := by
  rw [torusDoubleSrw1D_def, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (NeZero.pos N))]
  simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
    torusEigenvalue1D_zero, Real.exp_zero, one_mul]
  have hrest : 0 ≤ ∑ j ∈ (Finset.range N).erase 0, Real.exp (-2 * torusEigenvalue1D N j * t) :=
    Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [inv_nonneg.mpr hN]

/-- Strict positivity `0 < torusDoubleSrw1D N t 0` for `[NeZero N]` and every `t : ℝ`. -/
theorem torusDoubleSrw1D_zero_pos {N : ℕ} [NeZero N] (t : ℝ) :
    0 < torusDoubleSrw1D N t 0 :=
  (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).trans_le (inv_le_torusDoubleSrw1D_zero t)

/-- Uniform-in-$N$ exponential lower bound `exp(-4 * t) ≤ torusDoubleSrw1D N t 0` for `[NeZero N]`
and `0 ≤ t`. -/
theorem exp_neg_four_mul_le_torusDoubleSrw1D_zero {N : ℕ} [NeZero N] {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-4 * t) ≤ torusDoubleSrw1D N t 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hle : (N : ℝ)⁻¹ * ∑ _j ∈ Finset.range N, Real.exp (-4 * t) ≤ torusDoubleSrw1D N t 0 := by
    simp only [torusDoubleSrw1D_def, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div,
      Real.cos_zero, one_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith [torusEigenvalue1D_le_two N j])
  simpa [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hN] using hle

/-- Upper bound `torusDoubleSrw1D N t 0 ≤ 1` for `[NeZero N]` and `0 ≤ t`. -/
theorem torusDoubleSrw1D_zero_le_one {N : ℕ} [NeZero N] {t : ℝ} (ht : 0 ≤ t) :
    torusDoubleSrw1D N t 0 ≤ 1 := by
  simpa using antitone_torusDoubleSrw1D_zero N ht

/-- Spectral representation of the first spatial difference
`torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1` for `2 ≤ N`. -/
theorem torusDoubleSrw1D_zero_sub_one_eq {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1 =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        torusEigenvalue1D N j * Real.exp (-2 * torusEigenvalue1D N j * t) := by
  have _ : Fact (1 < N) := ⟨by omega⟩
  rw [torusDoubleSrw1D_def, torusDoubleSrw1D_def, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ZMod.val_zero, ZMod.val_one, torusEigenvalue1D_def]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, zero_div, Real.cos_zero, one_mul]
  ring

/-- For `2 ≤ N`, `t ↦ torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1` is antitone on `ℝ`. -/
theorem antitone_torusDoubleSrw1D_zero_sub_one {N : ℕ} (hN : 2 ≤ N) :
    Antitone (fun t : ℝ ↦ torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1) := fun _ _ hst ↦ by
  simp only [torusDoubleSrw1D_zero_sub_one_eq hN]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [torusEigenvalue1D_nonneg N j]))
    (torusEigenvalue1D_nonneg N j)

/-- Restriction of `antitone_torusDoubleSrw1D_zero_sub_one` to `Set.Ici 0`. -/
theorem antitoneOn_torusDoubleSrw1D_zero_sub_one {N : ℕ} (hN : 2 ≤ N) :
    AntitoneOn (fun t : ℝ ↦ torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1) (Set.Ici 0) :=
  (antitone_torusDoubleSrw1D_zero_sub_one hN).antitoneOn (Set.Ici 0)

/-- Uniform-in-$N$ lower bound
`exp(-4 * t) ≤ torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1` for `2 ≤ N` and `0 ≤ t`. -/
theorem exp_neg_four_mul_le_torusDoubleSrw1D_zero_sub_one {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : 0 ≤ t) :
    Real.exp (-4 * t) ≤ torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1 := by
  have _ : NeZero N := ⟨by omega⟩
  have h10 : (1 : ZMod N) ≠ 0 := by simpa using natCast_ne_zero_zmod le_rfl hN
  have h0_val : torusDoubleSrw1D N 0 0 - torusDoubleSrw1D N 0 1 = 1 := by simp [h10]
  have hle : Real.exp (-4 * t) * (torusDoubleSrw1D N 0 0 - torusDoubleSrw1D N 0 1) ≤
      torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1 := by
    rw [torusDoubleSrw1D_zero_sub_one_eq hN 0, torusDoubleSrw1D_zero_sub_one_eq hN t,
      mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    rw [mul_zero, Real.exp_zero, mul_one, mul_comm (Real.exp (-4 * t))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [torusEigenvalue1D_le_two N j]))
      (torusEigenvalue1D_nonneg N j)
  rwa [h0_val, mul_one] at hle

/-- Strict inequality `torusDoubleSrw1D N t 1 < torusDoubleSrw1D N t 0` for `2 ≤ N` and all
`t : ℝ`. -/
theorem torusDoubleSrw1D_one_lt_zero {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    torusDoubleSrw1D N t 1 < torusDoubleSrw1D N t 0 := by
  rw [← sub_pos, torusDoubleSrw1D_zero_sub_one_eq hN]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
    (Finset.sum_pos' (fun j _ ↦ mul_nonneg (torusEigenvalue1D_nonneg N j) (Real.exp_nonneg _))
      ⟨1, Finset.mem_range.mpr hN, mul_pos (torusEigenvalue1D_pos le_rfl hN) (Real.exp_pos _)⟩)

private lemma val_two_zmod_of_three_le {N : ℕ} (hN : 3 ≤ N) : ((2 : ZMod N).val : ℝ) = 2 := by
  have _ : NeZero N := ⟨by omega⟩
  exact_mod_cast ZMod.val_natCast_of_lt (by omega : 2 < N)

/-- Spectral representation of `(3 / 2) * p_t(0) - 2 * p_t(1) + (1 / 2) * p_t(2)` for `3 ≤ N`. -/
theorem torusDoubleSrw1D_second_diff_eq {N : ℕ} (hN : 3 ≤ N) (t : ℝ) :
    (3 / 2 : ℝ) * torusDoubleSrw1D N t 0 - 2 * torusDoubleSrw1D N t 1 +
        (1 / 2 : ℝ) * torusDoubleSrw1D N t 2 =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        torusEigenvalue1D N j ^ 2 * Real.exp (-2 * torusEigenvalue1D N j * t) := by
  have _ : Fact (1 < N) := ⟨by omega⟩
  rw [torusDoubleSrw1D_def, torusDoubleSrw1D_def, torusDoubleSrw1D_def]
  have hlin : ∀ A B C : ℝ,
      (3 / 2 : ℝ) * ((N : ℝ)⁻¹ * A) - 2 * ((N : ℝ)⁻¹ * B) + (1 / 2 : ℝ) * ((N : ℝ)⁻¹ * C) =
        (N : ℝ)⁻¹ * ((3 / 2 : ℝ) * A - 2 * B + (1 / 2 : ℝ) * C) := fun _ _ _ ↦ by ring
  rw [hlin]
  congr 1
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ZMod.val_zero, ZMod.val_one, val_two_zmod_of_three_le hN, torusEigenvalue1D_def]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, zero_div, Real.cos_zero, one_mul]
  rw [show 2 * Real.pi * 2 * (j : ℝ) / (N : ℝ) = 2 * (2 * Real.pi * (j : ℝ) / (N : ℝ)) by ring,
    Real.cos_two_mul]
  ring

/-- For `3 ≤ N`, `t ↦ (3 / 2) * p_t(0) - 2 * p_t(1) + (1 / 2) * p_t(2)` is antitone on `ℝ`. -/
theorem antitone_torusDoubleSrw1D_second_diff {N : ℕ} (hN : 3 ≤ N) :
    Antitone (fun t : ℝ ↦
      (3 / 2 : ℝ) * torusDoubleSrw1D N t 0 - 2 * torusDoubleSrw1D N t 1 +
        (1 / 2 : ℝ) * torusDoubleSrw1D N t 2) := fun _ _ hst ↦ by
  simp only [torusDoubleSrw1D_second_diff_eq hN]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [torusEigenvalue1D_nonneg N j])) (sq_nonneg _)

/-- Uniform-in-$N$ lower bound
`(3 / 2) * exp(-4 * t) ≤ (3 / 2) * p_t(0) - 2 * p_t(1) + (1 / 2) * p_t(2)` for `3 ≤ N`, `0 ≤ t`. -/
theorem le_torusDoubleSrw1D_second_diff {N : ℕ} (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    (3 / 2 : ℝ) * Real.exp (-4 * t) ≤
      (3 / 2 : ℝ) * torusDoubleSrw1D N t 0 - 2 * torusDoubleSrw1D N t 1 +
        (1 / 2 : ℝ) * torusDoubleSrw1D N t 2 := by
  have _ : NeZero N := ⟨by omega⟩
  have h10 : (1 : ZMod N) ≠ 0 := by simpa using natCast_ne_zero_zmod le_rfl (by omega : 1 < N)
  have h20 : (2 : ZMod N) ≠ 0 := by
    simpa using natCast_ne_zero_zmod (by omega : 1 ≤ 2) (by omega : 2 < N)
  have h0_val : (3 / 2 : ℝ) * torusDoubleSrw1D N 0 0 - 2 * torusDoubleSrw1D N 0 1 +
      (1 / 2 : ℝ) * torusDoubleSrw1D N 0 2 = 3 / 2 := by simp [h10, h20]
  have hle : Real.exp (-4 * t) *
      ((3 / 2 : ℝ) * torusDoubleSrw1D N 0 0 - 2 * torusDoubleSrw1D N 0 1 +
        (1 / 2 : ℝ) * torusDoubleSrw1D N 0 2) ≤
      (3 / 2 : ℝ) * torusDoubleSrw1D N t 0 - 2 * torusDoubleSrw1D N t 1 +
        (1 / 2 : ℝ) * torusDoubleSrw1D N t 2 := by
    rw [torusDoubleSrw1D_second_diff_eq hN 0, torusDoubleSrw1D_second_diff_eq hN t,
      mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    rw [mul_zero, Real.exp_zero, mul_one, mul_comm (Real.exp (-4 * t))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [torusEigenvalue1D_le_two N j])) (sq_nonneg _)
  rw [h0_val] at hle; linarith

private lemma torusDoubleSrw1D_quad_diff_eq {N : ℕ} (hN : 3 ≤ N) (t : ℝ) :
    torusDoubleSrw1D N t 0 ^ 2 - 2 * torusDoubleSrw1D N t 1 ^ 2 +
        torusDoubleSrw1D N t 0 * torusDoubleSrw1D N t 2 =
      ((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) -
            Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) ^ 2 *
          Real.exp (-2 * (torusEigenvalue1D N j + torusEigenvalue1D N k) * t) := by
  have _ : Fact (1 < N) := ⟨by omega⟩
  let c : ℕ → ℝ := fun j ↦ Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ))
  let e : ℕ → ℝ := fun j ↦ Real.exp (-2 * torusEigenvalue1D N j * t)
  have hp0 : torusDoubleSrw1D N t 0 = (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, e j := by
    simp [torusDoubleSrw1D_def, e]
  have hp1 : torusDoubleSrw1D N t 1 = (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, c j * e j := by
    simp [torusDoubleSrw1D_def, ZMod.val_one, c, e]
  have hp2 : torusDoubleSrw1D N t 2 =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (2 * c j ^ 2 - 1) * e j := by
    rw [torusDoubleSrw1D_def, val_two_zmod_of_three_le hN]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * Real.pi * 2 * (j : ℝ) / (N : ℝ) = 2 * (2 * Real.pi * (j : ℝ) / (N : ℝ)) by ring,
      Real.cos_two_mul]
  have hprod_sum : ∀ f g : ℕ → ℝ,
      (∑ j ∈ Finset.range N, f j) * (∑ k ∈ Finset.range N, g k) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, f j * g k := fun f g ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hsymm : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, e j * ((2 * c k ^ 2 - 1) * e k)) =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        ((2 * c k ^ 2 - 1) + (2 * c j ^ 2 - 1)) * (e j * e k) := by
    have hcomm : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, e j * ((2 * c k ^ 2 - 1) * e k)) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, e k * ((2 * c j ^ 2 - 1) * e j) :=
      Finset.sum_comm
    have hadd : 2 * (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          e j * ((2 * c k ^ 2 - 1) * e k)) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((2 * c k ^ 2 - 1) + (2 * c j ^ 2 - 1)) * (e j * e k) := by
      conv_lhs => rw [two_mul]
      conv_lhs => rhs; rw [hcomm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hlin : ∀ A B C : ℝ,
      (N : ℝ)⁻¹ ^ 2 * A - 2 * ((N : ℝ)⁻¹ ^ 2 * B) + (N : ℝ)⁻¹ ^ 2 * ((1 / 2 : ℝ) * C) =
        (N : ℝ)⁻¹ ^ 2 * (A - 2 * B + (1 / 2 : ℝ) * C) := fun _ _ _ ↦ by ring
  rw [hp0, hp1, hp2, mul_pow, mul_pow, mul_mul_mul_comm, ← sq ((N : ℝ)⁻¹)]
  rw [pow_two (∑ j ∈ Finset.range N, e j), pow_two (∑ j ∈ Finset.range N, c j * e j),
    hprod_sum, hprod_sum, hprod_sum, hsymm, hlin, inv_pow]
  congr 1
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoef : e j * e k - 2 * (c j * e j * (c k * e k)) +
      1 / 2 * ((2 * c k ^ 2 - 1 + (2 * c j ^ 2 - 1)) * (e j * e k)) =
      (c j - c k) ^ 2 * (e j * e k) := by ring
  rw [hcoef]
  simp only [c, e, ← Real.exp_add]
  congr 2; ring

/-- For `3 ≤ N`, `t ↦ p_t(0)^2 - 2 * p_t(1)^2 + p_t(0) * p_t(2)` is antitone on `ℝ`. -/
theorem antitone_torusDoubleSrw1D_quad_diff {N : ℕ} (hN : 3 ≤ N) :
    Antitone (fun t : ℝ ↦
      torusDoubleSrw1D N t 0 ^ 2 - 2 * torusDoubleSrw1D N t 1 ^ 2 +
        torusDoubleSrw1D N t 0 * torusDoubleSrw1D N t 2) := fun _ _ hst ↦ by
  simp only [torusDoubleSrw1D_quad_diff_eq hN]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact Real.exp_le_exp.mpr
    (by nlinarith [torusEigenvalue1D_nonneg N j, torusEigenvalue1D_nonneg N k])

/-- Uniform-in-$N$ lower bound
`exp(-8 * t) ≤ p_t(0)^2 - 2 * p_t(1)^2 + p_t(0) * p_t(2)` for `3 ≤ N` and `0 ≤ t`. -/
theorem exp_neg_eight_mul_le_torusDoubleSrw1D_quad_diff {N : ℕ} (hN : 3 ≤ N) {t : ℝ}
    (ht : 0 ≤ t) :
    Real.exp (-8 * t) ≤
      torusDoubleSrw1D N t 0 ^ 2 - 2 * torusDoubleSrw1D N t 1 ^ 2 +
        torusDoubleSrw1D N t 0 * torusDoubleSrw1D N t 2 := by
  have _ : NeZero N := ⟨by omega⟩
  have h10 : (1 : ZMod N) ≠ 0 := by simpa using natCast_ne_zero_zmod le_rfl (by omega : 1 < N)
  have h20 : (2 : ZMod N) ≠ 0 := by
    simpa using natCast_ne_zero_zmod (by omega : 1 ≤ 2) (by omega : 2 < N)
  have h0_val : torusDoubleSrw1D N 0 0 ^ 2 - 2 * torusDoubleSrw1D N 0 1 ^ 2 +
      torusDoubleSrw1D N 0 0 * torusDoubleSrw1D N 0 2 = 1 := by simp [h10, h20]
  have hle : Real.exp (-8 * t) *
      (torusDoubleSrw1D N 0 0 ^ 2 - 2 * torusDoubleSrw1D N 0 1 ^ 2 +
        torusDoubleSrw1D N 0 0 * torusDoubleSrw1D N 0 2) ≤
      torusDoubleSrw1D N t 0 ^ 2 - 2 * torusDoubleSrw1D N t 1 ^ 2 +
        torusDoubleSrw1D N t 0 * torusDoubleSrw1D N t 2 := by
    rw [torusDoubleSrw1D_quad_diff_eq hN 0, torusDoubleSrw1D_quad_diff_eq hN t,
      mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_zero, Real.exp_zero, mul_one, mul_comm (Real.exp (-8 * t))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact Real.exp_le_exp.mpr
      (by nlinarith [torusEigenvalue1D_le_two N j, torusEigenvalue1D_le_two N k])
  rwa [h0_val, mul_one] at hle

private lemma natCast_mono_of_succ_le {N : ℕ} {G : ZMod N → ℝ}
    (hstep : ∀ k < N / 2, G ((k + 1 : ℕ) : ZMod N) ≤ G (k : ZMod N)) :
    ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ N / 2 → G (b : ZMod N) ≤ G (a : ZMod N) := by
  intro a b hab hb
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction m with
  | zero => simp
  | succ m ih => exact (hstep (a + m) (by omega)).trans (ih (by omega) (by omega))

private lemma unifClockRate_torusSrwRate_one_ge_four {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    4 ≤ unifClockRate (torusSrwRate 1 N) := by
  rw [unifClockRate_def]
  have hrow : ∀ x : Fin 1 → ZMod N, ∑ y : Fin 1 → ZMod N, |torusSrwRate 1 N x y| = 1 := fun x ↦ by
    simp_rw [show ∀ y, |torusSrwRate 1 N x y| = torusSrwRate 1 N x y from
        fun y ↦ abs_of_nonneg (torusSrwRate_nonneg 1 N x y),
      torusSrwRate_apply, ← SimpleGraph.mem_neighborFinset]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
    have hdeg := SimpleGraph.discreteTorusGraph_degree_of_three_le (d := 1) hN x
    rw [SimpleGraph.degree] at hdeg
    rw [hdeg]; norm_num
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, pow_one, nsmul_eq_mul, mul_one]
  have hN_cast : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  linarith

/-- Spatial unimodality of `torusDoubleSrw1D N t` along `{0, 1, …, ⌊N / 2⌋}`: for `3 ≤ N`,
`0 ≤ t`, and `k < N / 2`, `torusDoubleSrw1D N t (k + 1) ≤ torusDoubleSrw1D N t k`. -/
theorem torusDoubleSrw1D_natCast_succ_le {N : ℕ} (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hk : k < N / 2) :
    torusDoubleSrw1D N t ((k + 1 : ℕ) : ZMod N) ≤ torusDoubleSrw1D N t (k : ZMod N) := by
  have _ : NeZero N := ⟨by omega⟩
  let q := torusSrwRate 1 N
  let f₀ : (Fin 1 → ZMod N) → ℝ := fun z ↦ if z = 0 then 1 else 0
  let IsUnimodal : ((Fin 1 → ZMod N) → ℝ) → Prop := fun g ↦
    (∀ x, g (-x) = g x) ∧
      ∀ m < N / 2, g (fun _ ↦ ((m + 1 : ℕ) : ZMod N)) ≤ g (fun _ ↦ (m : ZMod N))
  have hstep_uni : ∀ {g}, IsUnimodal g → IsUnimodal (unifStepCLM q g) := by
    rintro g ⟨hsym, hdec⟩
    let α : ℝ := (unifClockRate q)⁻¹ * (1 / 2)
    have hΛ : 4 ≤ unifClockRate q := unifClockRate_torusSrwRate_one_ge_four hN
    have hα_nn : 0 ≤ α := by positivity
    have h14α : 0 ≤ 1 - 4 * α := by
      have hle : 4 * α ≤ 1 := by
        simp only [α]
        rw [show 4 * ((unifClockRate q)⁻¹ * (1 / 2)) = 2 / unifClockRate q by ring,
          div_le_one (by linarith)]
        linarith
      linarith
    have hstep_eval : ∀ z : Fin 1 → ZMod N,
        unifStepCLM q g z =
          (1 - 2 * α) * g z + α * g (fun _ ↦ z 0 + 1) + α * g (fun _ ↦ z 0 - 1) := fun z ↦ by
      rw [unifStepCLM_apply, jumpGenerator_torusSrwRate_eq_sum_coord hN g z, Fin.sum_univ_one,
        show Function.update z 0 (z 0 + 1) = fun _ ↦ z 0 + 1 from
          funext fun i ↦ by fin_cases i; simp,
        show Function.update z 0 (z 0 - 1) = fun _ ↦ z 0 - 1 from
          funext fun i ↦ by fin_cases i; simp]
      simp only [α]; ring
    refine ⟨fun z ↦ ?_, fun m hm ↦ ?_⟩
    · rw [hstep_eval (-z), hstep_eval z, hsym z,
        show (fun _ : Fin 1 ↦ (-z) 0 + 1) = -(fun _ : Fin 1 ↦ z 0 - 1) from
          funext fun i ↦ by fin_cases i; simp [sub_eq_add_neg, add_comm],
        show (fun _ : Fin 1 ↦ (-z) 0 - 1) = -(fun _ : Fin 1 ↦ z 0 + 1) from
          funext fun i ↦ by fin_cases i; simp [sub_eq_add_neg, add_comm],
        hsym, hsym]
      ring
    · let G : ZMod N → ℝ := fun w ↦ g (fun _ ↦ w)
      have hG_sym : ∀ w, G (-w) = G w := fun w ↦ hsym (fun _ ↦ w)
      have hG_mono := natCast_mono_of_succ_le (G := G) hdec
      rw [hstep_eval (fun _ ↦ ((m + 1 : ℕ) : ZMod N)), hstep_eval (fun _ ↦ (m : ZMod N))]
      have hdiff1 : 0 ≤ G (m : ZMod N) - G ((m + 1 : ℕ) : ZMod N) := sub_nonneg.mpr (hdec m hm)
      have hdiff2 : 0 ≤ G ((m : ZMod N) - 1) - G ((m + 1 : ℕ) : ZMod N) := by
        rcases m with _ | m'
        · rw [show ((0 : ℕ) : ZMod N) - 1 = -(((0 + 1 : ℕ) : ZMod N)) by simp, hG_sym, sub_self]
        · rw [show (((m' + 1 : ℕ) : ZMod N) - 1) = (m' : ZMod N) by push_cast; ring, sub_nonneg]
          exact hG_mono (by omega) (by omega)
      have hdiff3 : 0 ≤ G (m : ZMod N) - G (((m + 1 : ℕ) : ZMod N) + 1) := by
        rw [show (((m + 1 : ℕ) : ZMod N) + 1) = ((m + 2 : ℕ) : ZMod N) by push_cast; ring,
          sub_nonneg]
        by_cases hm2_le : m + 2 ≤ N / 2
        · exact hG_mono (by omega) hm2_le
        · have hsumN : (m + 2) + (m + N % 2) = N := by omega
          have hcast : ((m + 2 : ℕ) : ZMod N) = -(((m + N % 2 : ℕ)) : ZMod N) :=
            eq_neg_of_add_eq_zero_left
              (by exact_mod_cast (by rw [hsumN, ZMod.natCast_self] :
                (((m + 2) + (m + N % 2) : ℕ) : ZMod N) = 0))
          rw [hcast, hG_sym]
          exact hG_mono (by omega) (by omega)
      have halg : ((1 - 2 * α) * G (m : ZMod N) + α * G ((m : ZMod N) + 1) +
            α * G ((m : ZMod N) - 1)) -
          ((1 - 2 * α) * G ((m + 1 : ℕ) : ZMod N) + α * G (((m + 1 : ℕ) : ZMod N) + 1) +
            α * G (((m + 1 : ℕ) : ZMod N) - 1)) =
          (1 - 4 * α) * (G (m : ZMod N) - G ((m + 1 : ℕ) : ZMod N)) +
            α * (G ((m : ZMod N) - 1) - G ((m + 1 : ℕ) : ZMod N)) +
            α * (G (m : ZMod N) - G (((m + 1 : ℕ) : ZMod N) + 1)) := by
        rw [show (m : ZMod N) + 1 = ((m + 1 : ℕ) : ZMod N) by push_cast; rfl,
          show ((m + 1 : ℕ) : ZMod N) - 1 = (m : ZMod N) by push_cast; ring]
        ring
      have hcomb_nn := add_nonneg (add_nonneg (mul_nonneg h14α hdiff1) (mul_nonneg hα_nn hdiff2))
        (mul_nonneg hα_nn hdiff3)
      change ((1 - 2 * α) * G ((m + 1 : ℕ) : ZMod N) + α * G (((m + 1 : ℕ) : ZMod N) + 1) +
          α * G (((m + 1 : ℕ) : ZMod N) - 1)) ≤
        (1 - 2 * α) * G (m : ZMod N) + α * G ((m : ZMod N) + 1) + α * G ((m : ZMod N) - 1)
      linarith
  have hf₀_uni : IsUnimodal f₀ := ⟨fun z ↦ by simp [f₀, neg_eq_zero], fun m hm ↦ by
    have hm_ne : ((m + 1 : ℕ) : ZMod N) ≠ 0 := natCast_ne_zero_zmod (by omega) (by omega)
    have hfn_ne : (fun _ : Fin 1 ↦ ((m + 1 : ℕ) : ZMod N)) ≠ 0 := fun h ↦ hm_ne (congrFun h 0)
    simp only [f₀, hfn_ne, ↓reduceIte]
    split_ifs <;> norm_num⟩
  have hpow_uni : ∀ n : ℕ, IsUnimodal ((unifStepCLM q ^ n) f₀) :=
    Nat.rec hf₀_uni fun _ ih ↦ by rw [pow_succ', mul_apply_eq_comp]; exact hstep_uni ih
  have hsum_k := hasSum_jumpSemigroup_unif q (2 * t) f₀ (fun _ ↦ (k : ZMod N))
  have hsum_k1 := hasSum_jumpSemigroup_unif q (2 * t) f₀ (fun _ ↦ ((k + 1 : ℕ) : ZMod N))
  have hdiff_nn : 0 ≤ jumpSemigroup q (2 * t) f₀ (fun _ ↦ (k : ZMod N)) -
      jumpSemigroup q (2 * t) f₀ (fun _ ↦ ((k + 1 : ℕ) : ZMod N)) := by
    refine (hsum_k.sub hsum_k1).nonneg fun n ↦ ?_
    rw [← mul_sub]
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (pow_nonneg (mul_nonneg (unifClockRate_pos q).le (by linarith)) n)
        (Nat.cast_nonneg _))) (sub_nonneg.mpr ((hpow_uni n).2 k hk))
  rw [← heatKernelMatrix_apply_eq_jumpSemigroup, ← heatKernelMatrix_apply_eq_jumpSemigroup,
    heatKernelMatrix_torusSrwRate_one_two_mul hN t,
    heatKernelMatrix_torusSrwRate_one_two_mul hN t] at hdiff_nn
  linarith

/-- At modulus `N = 3`, `(2 : ZMod 3) = -1`, so
`torusDoubleSrw1D 3 t 2 = torusDoubleSrw1D 3 t 1`. -/
theorem torusDoubleSrw1D_three_two_eq_one (t : ℝ) :
    torusDoubleSrw1D 3 t 2 = torusDoubleSrw1D 3 t 1 := by
  rw [show (2 : ZMod 3) = -(1 : ZMod 3) by decide, torusDoubleSrw1D_neg]

/-- Spatial monotonicity `torusDoubleSrw1D N t 2 ≤ torusDoubleSrw1D N t 1` for all `3 ≤ N` and
`0 ≤ t`. -/
theorem torusDoubleSrw1D_two_le_one {N : ℕ} (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    torusDoubleSrw1D N t 2 ≤ torusDoubleSrw1D N t 1 := by
  by_cases hN3 : N = 3
  · subst hN3; exact (torusDoubleSrw1D_three_two_eq_one t).le
  · simpa using torusDoubleSrw1D_natCast_succ_le (N := N) hN ht (k := 1) (by omega)

/-- Upper bound `p_t(0)^2 - 2 * p_t(1)^2 + p_t(0) * p_t(2) ≤ 3 * p_t(0) * (p_t(0) - p_t(1))`
for `3 ≤ N` and `0 ≤ t`. -/
theorem torusDoubleSrw1D_quad_diff_le {N : ℕ} (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    torusDoubleSrw1D N t 0 ^ 2 - 2 * torusDoubleSrw1D N t 1 ^ 2 +
        torusDoubleSrw1D N t 0 * torusDoubleSrw1D N t 2 ≤
      3 * torusDoubleSrw1D N t 0 * (torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1) := by
  have _ : NeZero N := ⟨by omega⟩
  have hp0 : 0 ≤ torusDoubleSrw1D N t 0 := (torusDoubleSrw1D_zero_pos t).le
  have hp1 : 0 ≤ torusDoubleSrw1D N t 1 := torusDoubleSrw1D_nonneg hN ht 1
  have hp10 : torusDoubleSrw1D N t 1 ≤ torusDoubleSrw1D N t 0 :=
    (torusDoubleSrw1D_one_lt_zero (by omega) t).le
  have hp21 : torusDoubleSrw1D N t 2 ≤ torusDoubleSrw1D N t 1 :=
    torusDoubleSrw1D_two_le_one hN ht
  nlinarith

/-- Hypothesis-sharpness witness at `N = 2`: because `(2 : ZMod 2) = 0`,
`torusDoubleSrw1D 2 t 1 < torusDoubleSrw1D 2 t 2` for every `t : ℝ`, so `p_t(2) ≤ p_t(1)` fails
at `N = 2`. -/
theorem torusDoubleSrw1D_two_one_lt_two (t : ℝ) :
    torusDoubleSrw1D 2 t 1 < torusDoubleSrw1D 2 t 2 := by
  rw [show (2 : ZMod 2) = 0 by decide]
  exact torusDoubleSrw1D_one_lt_zero le_rfl t

end ProbabilityTheory

end
