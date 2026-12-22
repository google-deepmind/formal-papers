module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Interval Hölder Spaces, Uniform Derivative Bounds, Products, and Smooth Bump Functions

This module develops one-dimensional $\beta$-Hölder spaces $\Sigma(\beta, L)$ on compact intervals
`Set.Icc a b` for arbitrary positive smoothness $\beta > 0$:

1. the integer order `Real.holderOrder` ($k = \lceil \beta \rceil - 1$ for $\beta > 0$) and the
   interval $\beta$-Hölder predicate `Real.IsBetaHolderOn` with closure under scalar
   multiplication, negation, addition, subtraction, constant monotonicity, and subinterval
   restriction;
2. uniform bounds on all intermediate derivatives $1 \le r \le k$ via $r$-fold forward
   differences and Lagrange's mean value theorem
   (`Real.exists_uniform_bound_iteratedDerivWithin_of_isBetaHolderOn`);
3. closure of bounded $\beta$-Hölder functions under pointwise products
   (`Real.exists_isBetaHolderOn_mul`);
4. affine rescaling (`Real.isBetaHolderOn_affine_comp`) and finite sums with $\delta$-separated
   supports (`Real.isBetaHolderOn_sum_disjoint_support`);
5. the canonical smooth unit bump `Real.smoothUnitBump` constructed from `_root_.expNegInvGlue`,
   its derivative-normalized rescaling `Real.normalizedSmoothBump`, positivity and small-scale
   $L^2$-norm control, and positive and negative regularity witnesses.

## Main declarations

* `Real.holderOrder`, `Real.holderOrder_lt`, `Real.le_holderOrder_add_one`,
  `Real.sub_holderOrder_pos`, `Real.sub_holderOrder_le_one`, `Real.holderOrder_of_le_one`,
  `Real.holderOrder_add_one`: integer derivative order $k = \lceil \beta \rceil - 1$.
* `Real.IsBetaHolderOn`, `Real.isBetaHolderOn_iff`, `Real.IsBetaHolderOn.mono_const`,
  `Real.IsBetaHolderOn.mono_interval`, `Real.isBetaHolderOn_const`, `Real.IsBetaHolderOn.neg`,
  `Real.IsBetaHolderOn.smul`, `Real.IsBetaHolderOn.add`, `Real.IsBetaHolderOn.sub`:
  $\beta$-Hölder regularity on `[a, b]` and its algebraic/order API.
* `Real.exists_mem_Icc_abs_iteratedDerivWithin_le`,
  `Real.exists_uniform_bound_iteratedDerivWithin_of_isBetaHolderOn`: forward-difference mean value
  estimate and uniform intermediate-derivative bounds.
* `Real.exists_isBetaHolderOn_mul`: product closure for uniformly bounded $\beta$-Hölder
  functions on `[a, b]`.
* `Real.isBetaHolderOn_affine_comp`, `Real.isBetaHolderOn_sum_disjoint_support`: affine rescaling
  and disjoint-support finite-sum $\beta$-Hölder estimates.
* `Real.smoothUnitBump`, `Real.smoothUnitBumpDerivSup`, `Real.normalizedSmoothBump`,
  `Real.contDiff_normalizedSmoothBump`, `Real.normalizedSmoothBump_eq_zero_of_notMem`,
  `Real.normalizedSmoothBump_pos_of_mem`, `Real.abs_iteratedDeriv_normalizedSmoothBump_le`,
  `Real.integral_sq_smoothUnitBump_pos`, `Real.integral_sq_normalizedSmoothBump_pos`,
  `Real.exists_integral_sq_normalizedSmoothBump_lt`, `Real.isBetaHolderOn_normalizedSmoothBump`:
  smooth bump construction, derivative normalization, and $L^2$ scaling.
* `Real.isBetaHolderOn_sq_three_halves`, `Real.not_isBetaHolderOn_abs_sub_half`,
  `Real.isBetaHolderOn_normalizedSmoothBump_witness`: positive and negative witnesses.

## References

* Reihaneh Malekian, Hao Xing, Arian Maleki, *Is speckle noise more challenging to mitigate than
  additive noise?*, arXiv:2409.16585 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Real

/-! ### 1. Hölder Integer Order -/

section HolderOrder

/-- The integer derivative order `⌈β⌉ - 1` (truncated to `ℕ`) associated with a Hölder exponent
`β > 0`, i.e., the largest integer strictly less than `β`. -/
def holderOrder (β : ℝ) : ℕ :=
  (Int.ceil β - 1).toNat

/-- Definitional unfolding of `Real.holderOrder`. -/
theorem holderOrder_def (β : ℝ) : holderOrder β = (Int.ceil β - 1).toNat :=
  rfl

/-- For `β > 0`, `holderOrder β` casts to `⌈β⌉ - 1` in `ℤ`. -/
theorem coe_int_holderOrder_of_pos {β : ℝ} (hβ : 0 < β) :
    (holderOrder β : ℤ) = Int.ceil β - 1 := by
  rw [holderOrder_def, Int.toNat_of_nonneg]
  exact sub_nonneg.mpr (Int.ceil_pos.mpr hβ)

/-- For `β > 0`, `holderOrder β` casts to `(⌈β⌉ : ℝ) - 1` in `ℝ`. -/
theorem coe_holderOrder_of_pos {β : ℝ} (hβ : 0 < β) :
    (holderOrder β : ℝ) = (Int.ceil β : ℝ) - 1 := by
  exact_mod_cast coe_int_holderOrder_of_pos hβ

/-- For `β > 0`, the integer order `holderOrder β` is strictly less than `β`. -/
theorem holderOrder_lt {β : ℝ} (hβ : 0 < β) : (holderOrder β : ℝ) < β := by
  rw [coe_holderOrder_of_pos hβ]
  linarith [Int.ceil_lt_add_one β]

/-- For `β > 0`, `β ≤ holderOrder β + 1`. -/
theorem le_holderOrder_add_one {β : ℝ} (hβ : 0 < β) : β ≤ (holderOrder β : ℝ) + 1 := by
  rw [coe_holderOrder_of_pos hβ]
  linarith [Int.le_ceil β]

/-- For `β > 0`, the fractional Hölder exponent `β - holderOrder β` is strictly positive. -/
theorem sub_holderOrder_pos {β : ℝ} (hβ : 0 < β) : 0 < β - (holderOrder β : ℝ) :=
  sub_pos.mpr (holderOrder_lt hβ)

/-- For `β > 0`, the fractional Hölder exponent `β - holderOrder β` is at most `1`. -/
theorem sub_holderOrder_le_one {β : ℝ} (hβ : 0 < β) : β - (holderOrder β : ℝ) ≤ 1 :=
  sub_le_iff_le_add'.mpr (le_holderOrder_add_one hβ)

/-- For `β ≤ 1`, `holderOrder β = 0`. -/
@[simp]
theorem holderOrder_of_le_one {β : ℝ} (hβ : β ≤ 1) : holderOrder β = 0 := by
  rw [holderOrder_def]
  exact Int.toNat_of_nonpos (sub_nonpos.mpr (Int.ceil_le.mpr (by exact_mod_cast hβ)))

/-- Adding `1` to a positive exponent `β > 0` increases `holderOrder` by `1`. -/
@[simp]
theorem holderOrder_add_one {β : ℝ} (hβ : 0 < β) :
    holderOrder (β + 1) = holderOrder β + 1 := by
  have hnonneg : 0 ≤ Int.ceil β - 1 := sub_nonneg.mpr (Int.ceil_pos.mpr hβ)
  rw [holderOrder_def, holderOrder_def, Int.ceil_add_one, add_sub_right_comm]
  exact Int.toNat_add hnonneg zero_le_one

/-- For every natural number `n`, `holderOrder (n : ℝ) = n - 1`. -/
theorem holderOrder_natCast (n : ℕ) : holderOrder (n : ℝ) = n - 1 := by
  rw [holderOrder_def, Int.ceil_natCast]
  omega

/-- `Real.holderOrder` is monotone in `β`. -/
theorem holderOrder_mono : Monotone holderOrder := fun _ _ hβ ↦
  Int.toNat_le_toNat (sub_le_sub_right (Int.ceil_mono hβ) 1)

/-- Characterization of `holderOrder β = k` for `β > 0`: `k < β ≤ k + 1`. -/
theorem holderOrder_eq_iff {β : ℝ} (hβ : 0 < β) {k : ℕ} :
    holderOrder β = k ↔ (k : ℝ) < β ∧ β ≤ (k : ℝ) + 1 := by
  refine ⟨fun h ↦ h ▸ ⟨holderOrder_lt hβ, le_holderOrder_add_one hβ⟩, fun ⟨hk₁, hk₂⟩ ↦ ?_⟩
  have hlt : (k : ℤ) < Int.ceil β := by exact_mod_cast hk₁.trans_le (Int.le_ceil β)
  have hle : Int.ceil β ≤ (k : ℤ) + 1 := Int.ceil_le.mpr (by exact_mod_cast hk₂)
  have hceil : Int.ceil β = (k : ℤ) + 1 := by omega
  rw [holderOrder_def, hceil, add_sub_cancel_right]
  exact Int.toNat_natCast k

end HolderOrder

/-! ### 2. Interval Hölder Class `IsBetaHolderOn` -/

section IsBetaHolderOn

/-- A real function `f : ℝ → ℝ` is `β`-Hölder with constant `L` on `[a, b]` if `f` is `C^k` on
`[a, b]` (with `k = holderOrder β`) and its `k`-th derivative within `[a, b]` satisfies the
`(β - k)`-Hölder inequality with constant `L`. -/
def IsBetaHolderOn (β L a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (holderOrder β) f (Icc a b) ∧
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |iteratedDerivWithin (holderOrder β) f (Icc a b) x -
          iteratedDerivWithin (holderOrder β) f (Icc a b) y| ≤
        L * |x - y| ^ (β - (holderOrder β : ℝ))

/-- Definitional unfolding of `Real.IsBetaHolderOn`. -/
theorem isBetaHolderOn_def (β L a b : ℝ) (f : ℝ → ℝ) :
    IsBetaHolderOn β L a b f =
      (ContDiffOn ℝ (holderOrder β) f (Icc a b) ∧
        ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
          |iteratedDerivWithin (holderOrder β) f (Icc a b) x -
              iteratedDerivWithin (holderOrder β) f (Icc a b) y| ≤
            L * |x - y| ^ (β - (holderOrder β : ℝ))) :=
  rfl

/-- Characterization of `Real.IsBetaHolderOn`. -/
@[simp, grind =]
theorem isBetaHolderOn_iff {β L a b : ℝ} {f : ℝ → ℝ} :
    IsBetaHolderOn β L a b f ↔
      ContDiffOn ℝ (holderOrder β) f (Icc a b) ∧
        ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
          |iteratedDerivWithin (holderOrder β) f (Icc a b) x -
              iteratedDerivWithin (holderOrder β) f (Icc a b) y| ≤
            L * |x - y| ^ (β - (holderOrder β : ℝ)) :=
  Iff.rfl

/-- Extracting the `C^(holderOrder β)` regularity on `[a, b]` from `IsBetaHolderOn`. -/
theorem IsBetaHolderOn.contDiffOn {β L a b : ℝ} {f : ℝ → ℝ} (hf : IsBetaHolderOn β L a b f) :
    ContDiffOn ℝ (holderOrder β) f (Icc a b) :=
  hf.1

/-- Extracting the top-derivative Hölder inequality on `[a, b]` from `IsBetaHolderOn`. -/
theorem IsBetaHolderOn.holder_iteratedDerivWithin {β L a b : ℝ} {f : ℝ → ℝ}
    (hf : IsBetaHolderOn β L a b f) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |iteratedDerivWithin (holderOrder β) f (Icc a b) x -
        iteratedDerivWithin (holderOrder β) f (Icc a b) y| ≤
      L * |x - y| ^ (β - (holderOrder β : ℝ)) :=
  hf.2 x hx y hy

/-- On a non-degenerate interval `a < b`, `IsBetaHolderOn β L a b f` forces `0 ≤ L`. -/
theorem IsBetaHolderOn.nonneg_const {β L a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : IsBetaHolderOn β L a b f) : 0 ≤ L := by
  have hle := hf.2 a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le)
  have hpos : 0 < |a - b| ^ (β - (holderOrder β : ℝ)) :=
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hab.ne)) _
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hle) hpos

/-- Monotonicity of `IsBetaHolderOn` in the Hölder constant `L`. -/
theorem IsBetaHolderOn.mono_const {β L L' a b : ℝ} {f : ℝ → ℝ}
    (hf : IsBetaHolderOn β L a b f) (hL : L ≤ L') : IsBetaHolderOn β L' a b f :=
  ⟨hf.1, fun x hx y hy ↦ (hf.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (abs_nonneg _) _))⟩

/-- Restriction of `IsBetaHolderOn` to any subinterval `[a', b'] ⊆ [a, b]`. -/
theorem IsBetaHolderOn.mono_interval {β L a b a' b' : ℝ} {f : ℝ → ℝ}
    (hf : IsBetaHolderOn β L a b f) (ha : a ≤ a') (hb : b' ≤ b) :
    IsBetaHolderOn β L a' b' f := by
  refine ⟨hf.1.mono (Icc_subset_Icc ha hb), fun x hx y hy ↦ ?_⟩
  rcases lt_or_ge a' b' with hab' | hba'
  · have hab : a < b := ha.trans_lt (hab'.trans_le hb)
    have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
    have hdx : iteratedDerivWithin (holderOrder β) f (Icc a' b') x =
        iteratedDerivWithin (holderOrder β) f (Icc a b) x := by
      simp only [iteratedDerivWithin]
      rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab') (uniqueDiffOn_Icc hab)
        hf.1 hx]
    have hdy : iteratedDerivWithin (holderOrder β) f (Icc a' b') y =
        iteratedDerivWithin (holderOrder β) f (Icc a b) y := by
      simp only [iteratedDerivWithin]
      rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab') (uniqueDiffOn_Icc hab)
        hf.1 hy]
    rw [hdx, hdy]
    exact hf.2 x (hsub hx) y (hsub hy)
  · have hxy : x = y := by linarith [hx.1, hx.2, hy.1, hy.2, hba']
    subst hxy
    rw [sub_self, abs_zero]
    have hxab : x ∈ Icc a b := ⟨ha.trans hx.1, hx.2.trans hb⟩
    simpa using hf.2 x hxab x hxab

/-- Constant functions satisfy `IsBetaHolderOn` for any nonnegative constant `L ≥ 0`. -/
theorem isBetaHolderOn_const {β L a b : ℝ} (hL : 0 ≤ L) (c : ℝ) :
    IsBetaHolderOn β L a b (fun _ ↦ c) := by
  refine ⟨contDiffOn_const, fun x _ y _ ↦ ?_⟩
  rw [iteratedDerivWithin_const, iteratedDerivWithin_const, sub_self, abs_zero]
  exact mul_nonneg hL (Real.rpow_nonneg (abs_nonneg _) _)

/-- The zero function satisfies `IsBetaHolderOn` for any `L ≥ 0`. -/
theorem isBetaHolderOn_zero {β L a b : ℝ} (hL : 0 ≤ L) : IsBetaHolderOn β L a b 0 :=
  isBetaHolderOn_const hL 0

/-- Extensionality of `IsBetaHolderOn` on `[a, b]`. -/
theorem IsBetaHolderOn.congr {β L a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsBetaHolderOn β L a b f) (hfg : EqOn f g (Icc a b)) :
    IsBetaHolderOn β L a b g := by
  refine ⟨hf.1.congr hfg.symm, fun x hx y hy ↦ ?_⟩
  rw [← iteratedDerivWithin_congr hfg hx, ← iteratedDerivWithin_congr hfg hy]
  exact hf.2 x hx y hy

/-- Negation preserves `IsBetaHolderOn`. -/
theorem IsBetaHolderOn.neg {β L a b : ℝ} {f : ℝ → ℝ}
    (hf : IsBetaHolderOn β L a b f) : IsBetaHolderOn β L a b (-f) := by
  refine ⟨hf.1.neg, fun x hx y hy ↦ ?_⟩
  rw [iteratedDerivWithin_neg, iteratedDerivWithin_neg, neg_sub_neg, abs_sub_comm]
  exact hf.2 x hx y hy

/-- Scalar multiplication scales the Hölder constant by `|c|`. -/
theorem IsBetaHolderOn.smul {β L a b : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IsBetaHolderOn β L a b f) : IsBetaHolderOn β (|c| * L) a b (c • f) := by
  refine ⟨hf.1.const_smul c, fun x hx y hy ↦ ?_⟩
  rw [iteratedDerivWithin_const_smul_field, iteratedDerivWithin_const_smul_field,
    smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 x hx y hy) (abs_nonneg c)

/-- Addition of `IsBetaHolderOn` functions adds their Hölder constants. -/
theorem IsBetaHolderOn.add {β L₁ L₂ a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsBetaHolderOn β L₁ a b f) (hg : IsBetaHolderOn β L₂ a b g) :
    IsBetaHolderOn β (L₁ + L₂) a b (f + g) := by
  refine ⟨hf.1.add hg.1, fun x hx y hy ↦ ?_⟩
  rcases lt_or_ge a b with hab | hba
  · have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    rw [iteratedDerivWithin_add hx hU (hf.1 x hx) (hg.1 x hx),
      iteratedDerivWithin_add hy hU (hf.1 y hy) (hg.1 y hy)]
    set fx := iteratedDerivWithin (holderOrder β) f (Icc a b) x
    set fy := iteratedDerivWithin (holderOrder β) f (Icc a b) y
    set gx := iteratedDerivWithin (holderOrder β) g (Icc a b) x
    set gy := iteratedDerivWithin (holderOrder β) g (Icc a b) y
    have hsub : fx + gx - (fy + gy) = (fx - fy) + (gx - gy) := by ring
    rw [hsub]
    calc
      |(fx - fy) + (gx - gy)| ≤ |fx - fy| + |gx - gy| := abs_add_le _ _
      _ ≤ L₁ * |x - y| ^ (β - (holderOrder β : ℝ)) +
            L₂ * |x - y| ^ (β - (holderOrder β : ℝ)) :=
          add_le_add (hf.2 x hx y hy) (hg.2 x hx y hy)
      _ = (L₁ + L₂) * |x - y| ^ (β - (holderOrder β : ℝ)) := by ring
  · have hxy : x = y := by linarith [hx.1, hx.2, hy.1, hy.2, hba]
    subst hxy
    rw [sub_self, abs_zero, add_mul]
    have hf0 := hf.2 x hx x hx
    have hg0 := hg.2 x hx x hx
    rw [sub_self, abs_zero] at hf0 hg0
    exact add_nonneg hf0 hg0

/-- Subtraction of `IsBetaHolderOn` functions adds their Hölder constants. -/
theorem IsBetaHolderOn.sub {β L₁ L₂ a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsBetaHolderOn β L₁ a b f) (hg : IsBetaHolderOn β L₂ a b g) :
    IsBetaHolderOn β (L₁ + L₂) a b (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end IsBetaHolderOn

/-! ### 3. Forward Differences and Uniform Bounds on All Derivatives -/

section AllDerivatives

private def forwardDiff : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, f, x => f x
  | m + 1, h, f, x => forwardDiff m h f (x + h) - forwardDiff m h f x

private lemma abs_forwardDiff_le {m : ℕ} {h M : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ∀ j : ℕ, j ≤ m → |f (x + (j : ℝ) * h)| ≤ M) :
    |forwardDiff m h f x| ≤ (2 : ℝ) ^ m * M := by
  induction m generalizing x with
  | zero => simpa [forwardDiff] using hf 0 le_rfl
  | succ m ih =>
    have hx₁ : ∀ j : ℕ, j ≤ m → |f (x + h + (j : ℝ) * h)| ≤ M := fun j hj ↦ by
      have harg : x + h + (j : ℝ) * h = x + ((j + 1 : ℕ) : ℝ) * h := by push_cast; ring
      rw [harg]
      exact hf (j + 1) (Nat.add_le_add_right hj 1)
    have hx₀ : ∀ j : ℕ, j ≤ m → |f (x + (j : ℝ) * h)| ≤ M :=
      fun j hj ↦ hf j (hj.trans (Nat.le_succ m))
    calc
      |forwardDiff (m + 1) h f x|
          = |forwardDiff m h f (x + h) - forwardDiff m h f x| := rfl
      _ ≤ |forwardDiff m h f (x + h)| + |forwardDiff m h f x| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ m * M + (2 : ℝ) ^ m * M := add_le_add (ih hx₁) (ih hx₀)
      _ = (2 : ℝ) ^ (m + 1) * M := by rw [pow_succ]; ring

private lemma contDiffOn_derivWithin_of_contDiffOn_succ {m : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ (m + 1 : ℕ) g (Icc a b)) :
    ContDiffOn ℝ m (derivWithin g (Icc a b)) (Icc a b) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hU]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [← iteratedDerivWithin_succ']
    exact hg.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.add_le_add_right hj 1) hU
  · rw [← iteratedDerivWithin_succ']
    exact hg.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.add_lt_add_right hj 1) hU

private lemma continuousOn_forwardDiff {m : ℕ} {a b u h : ℝ} {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Icc a b)) (hau : a ≤ u) (huh : 0 ≤ h)
    (hub : u + (m + 1 : ℕ) * h ≤ b) :
    ContinuousOn (forwardDiff m h g) (Icc u (u + h)) := by
  induction m generalizing u with
  | zero =>
    exact hcont.mono fun x hx ↦ ⟨hau.trans hx.1, hx.2.trans (by simpa using hub)⟩
  | succ m ih =>
    have ih₀ : ContinuousOn (forwardDiff m h g) (Icc u (u + h)) := by
      refine ih hau ?_
      have hle : ((m + 1 : ℕ) : ℝ) * h ≤ ((m + 1 + 1 : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by norm_cast; omega) huh
      linarith
    have ih₁ : ContinuousOn (fun x ↦ forwardDiff m h g (x + h)) (Icc u (u + h)) := by
      have ih_shift : ContinuousOn (forwardDiff m h g) (Icc (u + h) (u + h + h)) := by
        refine ih (by linarith) ?_
        have h_eq : u + h + ((m + 1 : ℕ) : ℝ) * h = u + ((m + 1 + 1 : ℕ) : ℝ) * h := by
          push_cast; ring
        linarith
      exact ih_shift.comp (continuous_id.add continuous_const).continuousOn
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ih₁.sub ih₀

private lemma hasDerivAt_forwardDiff {m : ℕ} {a b u h : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc a b)) (hau : a ≤ u) (huh : 0 < h)
    (hub : u + (m + 1 : ℕ) * h ≤ b) :
    ∀ x ∈ Ioo u (u + h),
      HasDerivAt (forwardDiff m h g) (forwardDiff m h (derivWithin g (Icc a b)) x) x := by
  induction m generalizing u with
  | zero =>
    intro x hx
    have hdiff : DifferentiableOn ℝ g (Icc a b) := hg.differentiableOn one_ne_zero
    have hxab : x ∈ Ioo a b := ⟨hau.trans_lt hx.1, hx.2.trans_le (by simpa using hub)⟩
    exact (hdiff x (Ioo_subset_Icc_self hxab)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hxab.1 hxab.2)
  | succ m ih =>
    intro x hx
    have ih₀ : HasDerivAt (forwardDiff m h g) (forwardDiff m h (derivWithin g (Icc a b)) x) x := by
      refine ih hau ?_ x hx
      have hle : ((m + 1 : ℕ) : ℝ) * h ≤ ((m + 1 + 1 : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by norm_cast; omega) huh.le
      linarith
    have ih₁ : HasDerivAt (fun t ↦ forwardDiff m h g (t + h))
        (forwardDiff m h (derivWithin g (Icc a b)) (x + h)) x := by
      have h_eq : u + h + ((m + 1 : ℕ) : ℝ) * h = u + ((m + 1 + 1 : ℕ) : ℝ) * h := by
        push_cast; ring
      have hshift := ih (u := u + h) (by linarith) (by linarith)
        (x + h) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact hshift.comp_add_const x h
    exact ih₁.sub ih₀

private lemma exists_mem_Icc_forwardDiff_eq {m : ℕ} {a b u h : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ m g (Icc a b)) (hau : a ≤ u) (huh : 0 < h)
    (hub : u + (m : ℕ) * h ≤ b) :
    ∃ ξ ∈ Icc a b, forwardDiff m h g u = h ^ m * iteratedDerivWithin m g (Icc a b) ξ := by
  induction m generalizing u g with
  | zero =>
    refine ⟨u, ⟨hau, by simpa using hub⟩, by simp [forwardDiff]⟩
  | succ m ih =>
    have hg1 : ContDiffOn ℝ 1 g (Icc a b) := hg.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have hab : a < b := by
      have hmpos : 0 < ((m + 1 : ℕ) : ℝ) * h := mul_pos (by positivity) huh
      linarith
    obtain ⟨x₀, hx₀, hsl⟩ := exists_hasDerivAt_eq_slope (forwardDiff m h g)
      (forwardDiff m h (derivWithin g (Icc a b))) (by linarith : u < u + h)
      (continuousOn_forwardDiff hg1.continuousOn hau huh.le hub)
      (hasDerivAt_forwardDiff hg1 hau huh hub)
    have hstep : forwardDiff (m + 1) h g u = h * forwardDiff m h (derivWithin g (Icc a b)) x₀ := by
      rw [hsl, add_sub_cancel_left]
      field_simp [huh.ne']
      rfl
    have hg' : ContDiffOn ℝ m (derivWithin g (Icc a b)) (Icc a b) :=
      contDiffOn_derivWithin_of_contDiffOn_succ hab (by exact_mod_cast hg)
    have h_eq : u + h + (m : ℕ) * h = u + ((m + 1 : ℕ) : ℝ) * h := by push_cast; ring
    obtain ⟨ξ, hξ, hξeq⟩ := ih hg' (hau.trans hx₀.1.le) (by linarith [hx₀.2])
    refine ⟨ξ, hξ, ?_⟩
    rw [hstep, hξeq, ← iteratedDerivWithin_succ', pow_succ']
    ring

/-- Forward-difference mean value estimate on `[a, b]`: if `f` is `C^r` on `[a, b]` (`a < b`)
and `|f x| ≤ M` on `[a, b]`, then there exists `ξ ∈ [a, b]` such that
`|iteratedDerivWithin r f (Icc a b) ξ| ≤ (2 * r / (b - a)) ^ r * M`. -/
theorem exists_mem_Icc_abs_iteratedDerivWithin_le {r : ℕ} {a b M : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Icc a b)) (hab : a < b) (hbound : ∀ x ∈ Icc a b, |f x| ≤ M) :
    ∃ ξ ∈ Icc a b, |iteratedDerivWithin r f (Icc a b) ξ| ≤ (2 * r / (b - a)) ^ r * M := by
  rcases eq_or_ne r 0 with rfl | hr
  · refine ⟨a, left_mem_Icc.mpr hab.le, ?_⟩
    simpa using hbound a (left_mem_Icc.mpr hab.le)
  · have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    have hba : 0 < b - a := sub_pos.mpr hab
    set h : ℝ := (b - a) / r
    have hh : 0 < h := div_pos hba hrpos
    have hrh : a + (r : ℝ) * h = b := by dsimp [h]; field_simp [hrpos.ne']; ring
    have hfwd_bound : |forwardDiff r h f a| ≤ (2 : ℝ) ^ r * M := by
      refine abs_forwardDiff_le fun j hj ↦ hbound _ ⟨?_, ?_⟩
      · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh.le)
      · have hj' : (j : ℝ) * h ≤ (r : ℝ) * h :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh.le
        linarith
    obtain ⟨ξ, hξ, hξeq⟩ := exists_mem_Icc_forwardDiff_eq hf le_rfl hh (by linarith [hrh])
    refine ⟨ξ, hξ, ?_⟩
    have hmul : h ^ r * |iteratedDerivWithin r f (Icc a b) ξ| ≤ (2 : ℝ) ^ r * M := by
      rw [← abs_of_pos (pow_pos hh r), ← abs_mul, ← hξeq]
      exact hfwd_bound
    have hdiv : |iteratedDerivWithin r f (Icc a b) ξ| ≤ (2 : ℝ) ^ r * M / h ^ r :=
      (le_div_iff₀' (pow_pos hh r)).mpr hmul
    have hfrac : (2 : ℝ) / h = 2 * (r : ℝ) / (b - a) := by
      dsimp [h]
      field_simp [hrpos.ne', hba.ne']
    calc
      |iteratedDerivWithin r f (Icc a b) ξ|
          ≤ (2 : ℝ) ^ r * M / h ^ r := hdiv
      _ = (2 / h) ^ r * M := by rw [mul_div_right_comm, ← div_pow]
      _ = (2 * (r : ℝ) / (b - a)) ^ r * M := by rw [hfrac]

private lemma abs_iteratedDerivWithin_sub_le_of_bound {r : ℕ} {a b C : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (r + 1 : ℕ) f (Icc a b)) (hab : a < b)
    (hC : ∀ z ∈ Icc a b, |iteratedDerivWithin (r + 1) f (Icc a b) z| ≤ C)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |iteratedDerivWithin r f (Icc a b) x - iteratedDerivWithin r f (Icc a b) y| ≤
      C * |x - y| := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin r f (Icc a b)) (Icc a b) :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self r) hU
  have hbound : ∀ z ∈ Icc a b, ‖derivWithin (iteratedDerivWithin r f (Icc a b)) (Icc a b) z‖ ≤ C :=
    fun z hz ↦ by rw [← iteratedDerivWithin_succ, Real.norm_eq_abs]; exact hC z hz
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le hdiff hbound hy hx

/-- **Uniform derivative bounds for $\beta$-Hölder functions**.
Given `β > 0`, `L > 0`, `a < b`, and `M ≥ 0`, there exists a constant `c > 0` depending only on
`β, L, a, b, M` such that every `f` with `|f x| ≤ M` on `[a, b]` and `IsBetaHolderOn β L a b f`
satisfies `|iteratedDerivWithin r f (Icc a b) x| ≤ c` for every `1 ≤ r ≤ holderOrder β` and
`x ∈ [a, b]`. -/
theorem exists_uniform_bound_iteratedDerivWithin_of_isBetaHolderOn
    {β L a b M : ℝ} (hβ : 0 < β) (hL : 0 < L) (hab : a < b) (hM : 0 ≤ M) :
    ∃ c > 0, ∀ f : ℝ → ℝ, (∀ x ∈ Icc a b, |f x| ≤ M) → IsBetaHolderOn β L a b f →
      ∀ r : ℕ, 1 ≤ r → r ≤ holderOrder β → ∀ x ∈ Icc a b,
        |iteratedDerivWithin r f (Icc a b) x| ≤ c := by
  set k : ℕ := holderOrder β
  have hα_pos : 0 < β - (k : ℝ) := sub_holderOrder_pos hβ
  have hba : 0 < b - a := sub_pos.mpr hab
  suffices hdesc : ∀ d : ℕ, ∃ c > 0,
      ∀ f : ℝ → ℝ, (∀ x ∈ Icc a b, |f x| ≤ M) → IsBetaHolderOn β L a b f →
        ∀ r : ℕ, k - d ≤ r → r ≤ k → 1 ≤ r → ∀ x ∈ Icc a b,
          |iteratedDerivWithin r f (Icc a b) x| ≤ c by
    obtain ⟨c, hc, hmain⟩ := hdesc k
    exact ⟨c, hc, fun f hfM hf r hr₁ hrk x hx ↦ hmain f hfM hf r (by simp) hrk hr₁ x hx⟩
  intro d
  induction d with
  | zero =>
    refine ⟨(2 * (k : ℝ) / (b - a)) ^ k * M + L * (b - a) ^ (β - (k : ℝ)) + 1,
      by positivity, fun f hfM hf r hkr hrk _ x hx ↦ ?_⟩
    have hr_eq : r = k := le_antisymm hrk (by simpa using hkr)
    rw [hr_eq]
    obtain ⟨ξ, hξ, hξle⟩ := exists_mem_Icc_abs_iteratedDerivWithin_le
      (by exact_mod_cast hf.1) hab hfM
    have hdist : |x - ξ| ≤ b - a := abs_sub_le_iff.mpr ⟨by linarith [hx.2, hξ.1],
      by linarith [hξ.2, hx.1]⟩
    have hrpow : |x - ξ| ^ (β - (k : ℝ)) ≤ (b - a) ^ (β - (k : ℝ)) :=
      Real.rpow_le_rpow (abs_nonneg _) hdist hα_pos.le
    have htri := abs_sub_le (iteratedDerivWithin k f (Icc a b) x)
      (iteratedDerivWithin k f (Icc a b) ξ) 0
    simp only [sub_zero] at htri
    linarith [hf.2 x hx ξ hξ, mul_le_mul_of_nonneg_left hrpow hL.le]
  | succ d ih =>
    obtain ⟨c_d, hc_d_pos, hcd⟩ := ih
    set r₀ : ℕ := k - (d + 1)
    by_cases hvalid : 1 ≤ r₀ ∧ r₀ < k - d
    · refine ⟨max c_d ((2 * (r₀ : ℝ) / (b - a)) ^ r₀ * M + c_d * (b - a)),
        lt_of_lt_of_le hc_d_pos (le_max_left _ _), fun f hfM hf r hrl hrk hr₁ x hx ↦ ?_⟩
      by_cases hr_old : k - d ≤ r
      · exact (hcd f hfM hf r hr_old hrk hr₁ x hx).trans (le_max_left _ _)
      · have hr_eq : r = r₀ := by dsimp [r₀]; omega
        rw [hr_eq]
        have hr_lt_k : r₀ < k := lt_of_lt_of_le hvalid.2 (Nat.sub_le k d)
        obtain ⟨ξ, hξ, hξle⟩ := exists_mem_Icc_abs_iteratedDerivWithin_le
          (hf.1.of_le (by exact_mod_cast hr_lt_k.le)) hab hfM
        have hmv := abs_iteratedDerivWithin_sub_le_of_bound
          (hf.1.of_le (by exact_mod_cast hr_lt_k)) hab
          (fun z hz ↦ hcd f hfM hf (r₀ + 1) (by omega) hr_lt_k (Nat.le_add_left 1 r₀) z hz)
          hx hξ
        have hdist : |x - ξ| ≤ b - a := abs_sub_le_iff.mpr ⟨by linarith [hx.2, hξ.1],
          by linarith [hξ.2, hx.1]⟩
        have htri := abs_sub_le (iteratedDerivWithin r₀ f (Icc a b) x)
          (iteratedDerivWithin r₀ f (Icc a b) ξ) 0
        simp only [sub_zero] at htri
        have hcomb : |iteratedDerivWithin r₀ f (Icc a b) x| ≤
            (2 * (r₀ : ℝ) / (b - a)) ^ r₀ * M + c_d * (b - a) := by
          linarith [hmv, mul_le_mul_of_nonneg_left hdist hc_d_pos.le]
        exact hcomb.trans (le_max_right _ _)
    · refine ⟨c_d, hc_d_pos, fun f hfM hf r hrl hrk hr₁ x hx ↦ ?_⟩
      exact hcd f hfM hf r (by dsimp [r₀] at hvalid; omega) hrk hr₁ x hx

end AllDerivatives

/-! ### 4. Product Closure in `IsBetaHolderOn` -/

section Product

private lemma le_rpow_of_le_of_pos_le_one {t D α : ℝ} (ht₀ : 0 ≤ t) (htD : t ≤ D)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) : t ≤ D ^ (1 - α) * t ^ α := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
  · rw [Real.zero_rpow hα₀.ne', mul_zero]
  · have hpow : t ^ (1 - α) ≤ D ^ (1 - α) :=
      Real.rpow_le_rpow ht₀ htD (sub_nonneg.mpr hα₁)
    calc
      t = t ^ ((1 - α) + α) := by simp
      _ = t ^ (1 - α) * t ^ α := Real.rpow_add ht_pos _ _
      _ ≤ D ^ (1 - α) * t ^ α := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ht₀ _)

/-- **Product closure for `IsBetaHolderOn`**.
For `β > 0`, `L > 0`, and `a < b`, there exists `C > 0` depending only on `β, L, a, b` such that
whenever `f, g` satisfy `|f| ≤ 1`, `|g| ≤ 1` on `[a, b]` and `IsBetaHolderOn β L a b f`,
`IsBetaHolderOn β L a b g`, their pointwise product `fun x ↦ f x * g x` belongs to
`IsBetaHolderOn β C a b`. -/
theorem exists_isBetaHolderOn_mul {β L a b : ℝ} (hβ : 0 < β) (hL : 0 < L) (hab : a < b) :
    ∃ C > 0, ∀ f g : ℝ → ℝ, (∀ x ∈ Icc a b, |f x| ≤ 1) → (∀ x ∈ Icc a b, |g x| ≤ 1) →
      IsBetaHolderOn β L a b f → IsBetaHolderOn β L a b g →
      IsBetaHolderOn β C a b (fun x ↦ f x * g x) := by
  set k : ℕ := holderOrder β
  have hα_pos : 0 < β - (k : ℝ) := sub_holderOrder_pos hβ
  have hα_le : β - (k : ℝ) ≤ 1 := sub_holderOrder_le_one hβ
  obtain ⟨c, _, hc_bound⟩ :=
    exists_uniform_bound_iteratedDerivWithin_of_isBetaHolderOn hβ hL hab zero_le_one
  set B : ℝ := max c 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set H : ℝ := max L (B * (b - a) ^ (1 - (β - (k : ℝ))))
  have hH_pos : 0 < H := lt_of_lt_of_le hL (le_max_left _ _)
  set C : ℝ := (2 : ℝ) ^ k * (2 * B * H)
  refine ⟨C, by positivity, fun f g hf1 hg1 hf hg ↦ ?_⟩
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have h_all_bound : ∀ h : ℝ → ℝ, (∀ x ∈ Icc a b, |h x| ≤ 1) → IsBetaHolderOn β L a b h →
      ∀ r : ℕ, r ≤ k → ∀ x ∈ Icc a b, |iteratedDerivWithin r h (Icc a b) x| ≤ B := by
    intro h hh1 hh r hrk x hx
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simpa only [iteratedDerivWithin_zero] using (hh1 x hx).trans (le_max_right c 1)
    · exact (hc_bound h hh1 hh r hrpos hrk x hx).trans (le_max_left c 1)
  have h_all_hold : ∀ h : ℝ → ℝ, (∀ x ∈ Icc a b, |h x| ≤ 1) → IsBetaHolderOn β L a b h →
      ∀ r : ℕ, r ≤ k → ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        |iteratedDerivWithin r h (Icc a b) x - iteratedDerivWithin r h (Icc a b) y| ≤
          H * |x - y| ^ (β - (k : ℝ)) := by
    intro h hh1 hh r hrk x hx y hy
    rcases eq_or_lt_of_le hrk with rfl | hr_lt
    · exact (hh.2 x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (abs_nonneg _) _))
    · have hmv := abs_iteratedDerivWithin_sub_le_of_bound (hh.1.of_le (by exact_mod_cast hr_lt))
        hab (fun z hz ↦ h_all_bound h hh1 hh (r + 1) hr_lt z hz) hx hy
      have hdist : |x - y| ≤ b - a := abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1],
        by linarith [hy.2, hx.1]⟩
      have hrpow := le_rpow_of_le_of_pos_le_one (abs_nonneg _) hdist hα_pos hα_le
      calc
        |iteratedDerivWithin r h (Icc a b) x - iteratedDerivWithin r h (Icc a b) y|
            ≤ B * |x - y| := hmv
        _ ≤ B * (b - a) ^ (1 - (β - (k : ℝ))) * |x - y| ^ (β - (k : ℝ)) := by
            nlinarith [mul_le_mul_of_nonneg_left hrpow hB_pos.le]
        _ ≤ H * |x - y| ^ (β - (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨hf.1.mul hg.1, fun x hx y hy ↦ ?_⟩
  change |iteratedDerivWithin k (f * g) (Icc a b) x -
      iteratedDerivWithin k (f * g) (Icc a b) y| ≤ C * |x - y| ^ (β - (k : ℝ))
  rw [iteratedDerivWithin_mul hx hU (hf.1 x hx) (hg.1 x hx),
    iteratedDerivWithin_mul hy hU (hf.1 y hy) (hg.1 y hy), ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      |(k.choose i : ℝ) * iteratedDerivWithin i f (Icc a b) x *
          iteratedDerivWithin (k - i) g (Icc a b) x -
        (k.choose i : ℝ) * iteratedDerivWithin i f (Icc a b) y *
          iteratedDerivWithin (k - i) g (Icc a b) y| ≤
      (k.choose i : ℝ) * (2 * B * H * |x - y| ^ (β - (k : ℝ))) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hki : k - i ≤ k := Nat.sub_le k i
    set fx := iteratedDerivWithin i f (Icc a b) x
    set fy := iteratedDerivWithin i f (Icc a b) y
    set gx := iteratedDerivWithin (k - i) g (Icc a b) x
    set gy := iteratedDerivWithin (k - i) g (Icc a b) y
    have hsplit : (k.choose i : ℝ) * fx * gx - (k.choose i : ℝ) * fy * gy =
        (k.choose i : ℝ) * ((fx - fy) * gx + fy * (gx - gy)) := by ring
    rw [hsplit, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc
      |(fx - fy) * gx + fy * (gx - gy)|
          ≤ |fx - fy| * |gx| + |fy| * |gx - gy| := by
            simpa only [abs_mul] using abs_add_le ((fx - fy) * gx) (fy * (gx - gy))
      _ ≤ (H * |x - y| ^ (β - (k : ℝ))) * B + B * (H * |x - y| ^ (β - (k : ℝ))) :=
          add_le_add
            (mul_le_mul (h_all_hold f hf1 hf i hik x hx y hy)
              (h_all_bound g hg1 hg (k - i) hki x hx) (abs_nonneg _) (by positivity))
            (mul_le_mul (h_all_bound f hf1 hf i hik y hy)
              (h_all_hold g hg1 hg (k - i) hki x hx y hy) (abs_nonneg _) hB_pos.le)
      _ = 2 * B * H * |x - y| ^ (β - (k : ℝ)) := by ring
  calc
    |∑ i ∈ Finset.range (k + 1), _|
        ≤ ∑ i ∈ Finset.range (k + 1), _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * B * H * |x - y| ^ (β - (k : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = C * |x - y| ^ (β - (k : ℝ)) := by
        rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k
          from mod_cast Nat.sum_range_choose k]
        dsimp [C]; ring

end Product

/-! ### 5. Affine Rescaling and Disjoint-Support Sums -/

section AffineAndDisjointSum

private lemma iteratedDeriv_eq_zero_of_notMem_Ioo {m : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : ∀ u, u ∉ Ioo (-1 / 2 : ℝ) (1 / 2) → φ u = 0)
    {r : ℕ} (hr : r ≤ m) {u : ℝ} (hu : u ∉ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    iteratedDeriv r φ u = 0 := by
  have hlt : ∀ z : ℝ, z < -1 / 2 → iteratedDeriv r φ z = 0 := fun z hz ↦ by
    have hev : φ =ᶠ[nhds z] 0 := Filter.eventually_of_mem (Iio_mem_nhds hz)
      fun w hw ↦ hsupp w fun hw' ↦ hw'.1.not_gt hw
    simpa using hev.iteratedDeriv_eq r
  have hgt : ∀ z : ℝ, 1 / 2 < z → iteratedDeriv r φ z = 0 := fun z hz ↦ by
    have hev : φ =ᶠ[nhds z] 0 := Filter.eventually_of_mem (Ioi_mem_nhds hz)
      fun w hw ↦ hsupp w fun hw' ↦ hw'.2.not_gt hw
    simpa using hev.iteratedDeriv_eq r
  have hcont : Continuous (iteratedDeriv r φ) :=
    hφ.continuous_iteratedDeriv r (by exact_mod_cast hr)
  rcases not_and_or.mp hu with hu₁ | hu₂
  · rcases lt_or_eq_of_le (not_lt.mp hu₁) with h | rfl
    · exact hlt u h
    · have hlim : Filter.Tendsto (iteratedDeriv r φ) (nhdsWithin (-1 / 2) (Iio (-1 / 2)))
          (nhds (iteratedDeriv r φ (-1 / 2))) := hcont.continuousAt.continuousWithinAt
      have hzero : Filter.Tendsto (iteratedDeriv r φ) (nhdsWithin (-1 / 2) (Iio (-1 / 2)))
          (nhds 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hlt z hz).symm)
      exact tendsto_nhds_unique hlim hzero
  · rcases lt_or_eq_of_le (not_lt.mp hu₂) with h | rfl
    · exact hgt u h
    · have hlim : Filter.Tendsto (iteratedDeriv r φ) (nhdsWithin (1 / 2) (Ioi (1 / 2)))
          (nhds (iteratedDeriv r φ (1 / 2))) := hcont.continuousAt.continuousWithinAt
      have hzero : Filter.Tendsto (iteratedDeriv r φ) (nhdsWithin (1 / 2) (Ioi (1 / 2)))
          (nhds 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hgt z hz).symm)
      exact tendsto_nhds_unique hlim hzero

private lemma abs_iteratedDeriv_sub_le_of_support {β M : ℝ} {φ : ℝ → ℝ}
    (hβ : 0 < β) (hφ : ContDiff ℝ (holderOrder β + 1) φ)
    (hsupp : ∀ u, u ∉ Ioo (-1 / 2 : ℝ) (1 / 2) → φ u = 0)
    (hM : ∀ u, |iteratedDeriv (holderOrder β + 1) φ u| ≤ M) (u v : ℝ) :
    |iteratedDeriv (holderOrder β) φ u - iteratedDeriv (holderOrder β) φ v| ≤
      M * |u - v| ^ (β - (holderOrder β : ℝ)) := by
  set k : ℕ := holderOrder β
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hα_pos : 0 < β - (k : ℝ) := sub_holderOrder_pos hβ
  have hα_le : β - (k : ℝ) ≤ 1 := sub_holderOrder_le_one hβ
  have hk_diff : Differentiable ℝ (iteratedDeriv k φ) :=
    hφ.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)
  have hlip : ∀ s t : ℝ, |iteratedDeriv k φ s - iteratedDeriv k φ t| ≤ M * |s - t| :=
    fun s t ↦ by
      simpa only [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hk_diff z)
          (fun z _ ↦ by rw [Real.norm_eq_abs, ← iteratedDeriv_succ]; exact hM z) trivial trivial
  have hvanish : ∀ z : ℝ, z ∉ Ioo (-1 / 2 : ℝ) (1 / 2) → iteratedDeriv k φ z = 0 :=
    fun z hz ↦ iteratedDeriv_eq_zero_of_notMem_Ioo hφ hsupp (Nat.le_succ k) hz
  by_cases huv : |u - v| ≤ 1
  · exact (hlip u v).trans (mul_le_mul_of_nonneg_left
      (by simpa using le_rpow_of_le_of_pos_le_one (abs_nonneg (u - v)) huv hα_pos hα_le) hM₀)
  · have hrpow_ge : 1 ≤ |u - v| ^ (β - (k : ℝ)) :=
      Real.one_le_rpow (not_le.mp huv).le hα_pos.le
    have hhalf : iteratedDeriv k φ (1 / 2) = 0 := hvanish (1 / 2) (by simp)
    by_cases hu : u ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
    · have hv : v ∉ Ioo (-1 / 2 : ℝ) (1 / 2) := fun hv ↦ by
        have : |u - v| < 1 := abs_sub_lt_iff.mpr ⟨by linarith [hu.2, hv.1],
          by linarith [hv.2, hu.1]⟩
        exact huv this.le
      rw [hvanish v hv, ← hhalf]
      have hu1 : |u - 1 / 2| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact (hlip u (1 / 2)).trans (by nlinarith [hM₀, hrpow_ge])
    · by_cases hv : v ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
      · rw [hvanish u hu, ← hhalf]
        have hv1 : |1 / 2 - v| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
        exact (hlip (1 / 2) v).trans (by nlinarith [hM₀, hrpow_ge])
      · rw [hvanish u hu, hvanish v hv, sub_self, abs_zero]
        exact mul_nonneg hM₀ (Real.rpow_nonneg (abs_nonneg _) _)

private lemma contDiff_affine_comp {n : WithTop ℕ∞} {β δ b : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ n φ) : ContDiff ℝ n (fun x ↦ δ ^ β * φ ((x - b) / δ)) :=
  contDiff_const.mul (hφ.comp ((contDiff_id.sub contDiff_const).div_const δ))

private lemma iteratedDeriv_affine_comp {k : ℕ} {β δ b : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ k φ) (hδ : 0 < δ) (x : ℝ) :
    iteratedDeriv k (fun z ↦ δ ^ β * φ ((z - b) / δ)) x =
      δ ^ (β - (k : ℝ)) * iteratedDeriv k φ ((x - b) / δ) := by
  have hfun : (fun z ↦ φ ((z - b) / δ)) = fun z ↦ (fun t ↦ φ (δ⁻¹ * t)) (z - b) := by
    ext z; rw [div_eq_inv_mul]
  rw [iteratedDeriv_const_mul_field, hfun,
    congrFun (iteratedDeriv_comp_sub_const k (fun t ↦ φ (δ⁻¹ * t)) b) x,
    congrFun (iteratedDeriv_comp_const_mul hφ δ⁻¹) (x - b), ← div_eq_inv_mul, ← mul_assoc]
  congr 1
  rw [Real.rpow_sub hδ, Real.rpow_natCast, inv_pow, div_eq_mul_inv]

private lemma abs_iteratedDeriv_affine_comp_sub_le {β M δ b : ℝ} {φ : ℝ → ℝ}
    (hβ : 0 < β) (hφ : ContDiff ℝ (holderOrder β + 1) φ)
    (hsupp : ∀ u, u ∉ Ioo (-1 / 2 : ℝ) (1 / 2) → φ u = 0)
    (hM : ∀ u, |iteratedDeriv (holderOrder β + 1) φ u| ≤ M)
    (hδ : 0 < δ) (x y : ℝ) :
    |iteratedDeriv (holderOrder β) (fun z ↦ δ ^ β * φ ((z - b) / δ)) x -
        iteratedDeriv (holderOrder β) (fun z ↦ δ ^ β * φ ((z - b) / δ)) y| ≤
      M * |x - y| ^ (β - (holderOrder β : ℝ)) := by
  set k : ℕ := holderOrder β
  have hφk : ContDiff ℝ k φ := hφ.of_le (by exact_mod_cast Nat.le_succ k)
  rw [iteratedDeriv_affine_comp hφk hδ x, iteratedDeriv_affine_comp hφk hδ y, ← mul_sub, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hδ _)]
  have hhold := abs_iteratedDeriv_sub_le_of_support hβ hφ hsupp hM ((x - b) / δ) ((y - b) / δ)
  have hdiff : |(x - b) / δ - (y - b) / δ| = |x - y| / δ := by
    rw [show (x - b) / δ - (y - b) / δ = (x - y) / δ by ring, abs_div, abs_of_pos hδ]
  have hstep : δ ^ (β - (k : ℝ)) * |(x - b) / δ - (y - b) / δ| ^ (β - (k : ℝ)) =
      |x - y| ^ (β - (k : ℝ)) := by
    rw [hdiff, Real.div_rpow (abs_nonneg _) hδ.le]
    field_simp [(Real.rpow_pos_of_pos hδ _).ne']
  calc
    δ ^ (β - (k : ℝ)) *
        |iteratedDeriv k φ ((x - b) / δ) - iteratedDeriv k φ ((y - b) / δ)|
        ≤ δ ^ (β - (k : ℝ)) * (M * |(x - b) / δ - (y - b) / δ| ^ (β - (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hhold (Real.rpow_nonneg hδ.le _)
    _ = M * (δ ^ (β - (k : ℝ)) * |(x - b) / δ - (y - b) / δ| ^ (β - (k : ℝ))) := by ring
    _ = M * |x - y| ^ (β - (k : ℝ)) := by rw [hstep]

/-- **Affine rescaling of compactly supported smooth bumps**.
If `φ` is `C^(holderOrder β + 1)` on `ℝ`, vanishes outside `(-1/2, 1/2)`, and satisfies
`|φ^(holderOrder β + 1)| ≤ M`, then for any `β > 0`, `δ > 0`, `b : ℝ`, and `a ≤ b₀`, the rescaled
function `x ↦ δ ^ β * φ ((x - b) / δ)` satisfies `IsBetaHolderOn β M a b₀`. -/
theorem isBetaHolderOn_affine_comp {β M δ a b₀ : ℝ} {φ : ℝ → ℝ}
    (hβ : 0 < β) (hφ : ContDiff ℝ (holderOrder β + 1) φ)
    (hsupp : ∀ u, u ∉ Ioo (-1 / 2 : ℝ) (1 / 2) → φ u = 0)
    (hM : ∀ u, |iteratedDeriv (holderOrder β + 1) φ u| ≤ M)
    (hδ : 0 < δ) (hab₀ : a ≤ b₀) (b : ℝ) :
    IsBetaHolderOn β M a b₀ (fun x ↦ δ ^ β * φ ((x - b) / δ)) := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hψ : ContDiff ℝ (holderOrder β) (fun x ↦ δ ^ β * φ ((x - b) / δ)) :=
    (contDiff_affine_comp hφ).of_le (by exact_mod_cast Nat.le_succ (holderOrder β))
  refine ⟨hψ.contDiffOn, fun x hx y hy ↦ ?_⟩
  rcases hab₀.lt_or_eq with hab₀_lt | rfl
  · have hU : UniqueDiffOn ℝ (Icc a b₀) := uniqueDiffOn_Icc hab₀_lt
    rw [iteratedDerivWithin_eq_iteratedDeriv hU hψ.contDiffAt hx,
      iteratedDerivWithin_eq_iteratedDeriv hU hψ.contDiffAt hy]
    exact abs_iteratedDeriv_affine_comp_sub_le hβ hφ hsupp hM hδ x y
  · have hxy : x = y := by linarith [hx.1, hx.2, hy.1, hy.2]
    subst hxy
    rw [sub_self, abs_zero]
    exact mul_nonneg hM₀ (Real.rpow_nonneg (abs_nonneg _) _)

/-- **Finite sums of `δ`-separated affine-rescaled bumps**.
If the centers `(b j)_{j ∈ s}` are `δ`-separated (`δ ≤ |b j - b j'|` for `j ≠ j'`) and
`0 ≤ c j ≤ 1` for all `j ∈ s`, then `x ↦ ∑ j ∈ s, c j * (δ ^ β * φ ((x - b j) / δ))`
satisfies `IsBetaHolderOn β (2 * M) a b₀`. -/
theorem isBetaHolderOn_sum_disjoint_support {ι : Type*} {β M δ a b₀ : ℝ} {φ : ℝ → ℝ}
    (hβ : 0 < β) (hφ : ContDiff ℝ (holderOrder β + 1) φ)
    (hsupp : ∀ u, u ∉ Ioo (-1 / 2 : ℝ) (1 / 2) → φ u = 0)
    (hM : ∀ u, |iteratedDeriv (holderOrder β + 1) φ u| ≤ M)
    (hδ : 0 < δ) (hab₀ : a ≤ b₀) (s : Finset ι) (c b : ι → ℝ)
    (hc : ∀ j ∈ s, 0 ≤ c j ∧ c j ≤ 1)
    (hb : ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' → δ ≤ |b j - b j'|) :
    IsBetaHolderOn β (2 * M) a b₀ (fun x ↦ ∑ j ∈ s, c j * (δ ^ β * φ ((x - b j) / δ))) := by
  classical
  set k : ℕ := holderOrder β
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hφk : ContDiff ℝ k φ := hφ.of_le (by exact_mod_cast Nat.le_succ k)
  let ψ₀ : ι → ℝ → ℝ := fun j x ↦ δ ^ β * φ ((x - b j) / δ)
  let ψ : ι → ℝ → ℝ := fun j x ↦ c j * ψ₀ j x
  have hψ_cd : ∀ j : ι, ContDiff ℝ k (ψ j) := fun j ↦
    contDiff_const.mul (contDiff_affine_comp hφk)
  have hg_cd : ContDiff ℝ k (fun x ↦ ∑ j ∈ s, ψ j x) := ContDiff.sum fun j _ ↦ hψ_cd j
  refine ⟨hg_cd.contDiffOn, fun x hx y hy ↦ ?_⟩
  rcases hab₀.lt_or_eq with hab₀_lt | rfl
  · have hU : UniqueDiffOn ℝ (Icc a b₀) := uniqueDiffOn_Icc hab₀_lt
    rw [iteratedDerivWithin_eq_iteratedDeriv hU hg_cd.contDiffAt hx,
      iteratedDerivWithin_eq_iteratedDeriv hU hg_cd.contDiffAt hy,
      iteratedDeriv_fun_sum fun j _ ↦ (hψ_cd j).contDiffAt,
      iteratedDeriv_fun_sum fun j _ ↦ (hψ_cd j).contDiffAt]
    have hψ_zero : ∀ j : ι, ∀ z : ℝ, (z - b j) / δ ∉ Ioo (-1 / 2 : ℝ) (1 / 2) →
        iteratedDeriv k (ψ j) z = 0 := fun j z hz ↦ by
      change iteratedDeriv k (fun t ↦ c j * ψ₀ j t) z = 0
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_affine_comp hφk hδ z,
        iteratedDeriv_eq_zero_of_notMem_Ioo hφ hsupp (Nat.le_succ k) hz, mul_zero, mul_zero]
    have hdisj : ∀ j ∈ s, ∀ j' ∈ s, ∀ z : ℝ,
        (z - b j) / δ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) →
        (z - b j') / δ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) → j = j' := by
      intro j hj j' hj' z hzj hzj'
      by_contra hne
      have hsep := hb j hj j' hj' hne
      have hd₁ : |z - b j| < δ / 2 := by
        have hlt : |(z - b j) / δ| < 1 / 2 := abs_lt.mpr ⟨by linarith [hzj.1], hzj.2⟩
        rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ] at hlt
        linarith
      have hd₂ : |z - b j'| < δ / 2 := by
        have hlt : |(z - b j') / δ| < 1 / 2 := abs_lt.mpr ⟨by linarith [hzj'.1], hzj'.2⟩
        rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ] at hlt
        linarith
      have htri : |b j - b j'| ≤ |z - b j| + |z - b j'| := by
        rw [show b j - b j' = (z - b j') - (z - b j) by ring]
        exact (abs_sub _ _).trans_eq (add_comm _ _)
      linarith
    have hψ_hold : ∀ j ∈ s, ∀ z w : ℝ,
        |iteratedDeriv k (ψ j) z - iteratedDeriv k (ψ j) w| ≤ M * |z - w| ^ (β - (k : ℝ)) := by
      intro j hj z w
      have hψ_smul : ψ j = c j • ψ₀ j := rfl
      rw [hψ_smul, iteratedDeriv_const_smul_field, iteratedDeriv_const_smul_field,
        smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg (hc j hj).1]
      have hcore := abs_iteratedDeriv_affine_comp_sub_le (b := b j) hβ hφ hsupp hM hδ z w
      change c j * |iteratedDeriv k (ψ₀ j) z - iteratedDeriv k (ψ₀ j) w| ≤
        M * |z - w| ^ (β - (k : ℝ))
      calc
        c j * |iteratedDeriv k (ψ₀ j) z - iteratedDeriv k (ψ₀ j) w|
            ≤ c j * (M * |z - w| ^ (β - (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hcore (hc j hj).1
        _ ≤ 1 * (M * |z - w| ^ (β - (k : ℝ))) :=
              mul_le_mul_of_nonneg_right (hc j hj).2
                (mul_nonneg hM₀ (Real.rpow_nonneg (abs_nonneg _) _))
        _ = M * |z - w| ^ (β - (k : ℝ)) := one_mul _
    have hsum_eq : ∀ z : ℝ, ∀ j₀ ∈ s, (z - b j₀) / δ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) →
        ∑ j ∈ s, iteratedDeriv k (ψ j) z = iteratedDeriv k (ψ j₀) z := by
      intro z j₀ hj₀ hzj₀
      refine Finset.sum_eq_single j₀
        (fun j hj hne ↦ hψ_zero j z fun hzj ↦ hne (hdisj j hj j₀ hj₀ z hzj hzj₀))
        (fun h ↦ absurd hj₀ h)
    have hsum_zero : ∀ z : ℝ, (∀ j ∈ s, (z - b j) / δ ∉ Ioo (-1 / 2 : ℝ) (1 / 2)) →
        ∑ j ∈ s, iteratedDeriv k (ψ j) z = 0 :=
      fun z hz ↦ Finset.sum_eq_zero fun j hj ↦ hψ_zero j z (hz j hj)
    have hrpow_nn : 0 ≤ |x - y| ^ (β - (k : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
    by_cases hx_s : ∃ j ∈ s, (x - b j) / δ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) <;>
      by_cases hy_s : ∃ j ∈ s, (y - b j) / δ ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
    · obtain ⟨j₁, hj₁, hxj₁⟩ := hx_s
      obtain ⟨j₂, hj₂, hyj₂⟩ := hy_s
      rw [hsum_eq x j₁ hj₁ hxj₁, hsum_eq y j₂ hj₂ hyj₂]
      by_cases hj_eq : j₁ = j₂
      · subst hj_eq
        exact (hψ_hold j₁ hj₁ x y).trans (by nlinarith [hM₀, hrpow_nn])
      · have h1 := hψ_hold j₁ hj₁ x y
        have h2 := hψ_hold j₂ hj₂ y x
        rw [hψ_zero j₁ y (fun h ↦ hj_eq (hdisj j₁ hj₁ j₂ hj₂ y h hyj₂)), sub_zero] at h1
        rw [hψ_zero j₂ x (fun h ↦ hj_eq (hdisj j₁ hj₁ j₂ hj₂ x hxj₁ h)),
          sub_zero, abs_sub_comm y x] at h2
        exact (abs_sub _ _).trans (by linarith)
    · obtain ⟨j₁, hj₁, hxj₁⟩ := hx_s
      have hy' : ∀ j ∈ s, (y - b j) / δ ∉ Ioo (-1 / 2 : ℝ) (1 / 2) := fun j hj h ↦ hy_s ⟨j, hj, h⟩
      rw [hsum_eq x j₁ hj₁ hxj₁, hsum_zero y hy', ← hψ_zero j₁ y (hy' j₁ hj₁)]
      exact (hψ_hold j₁ hj₁ x y).trans (by nlinarith [hM₀, hrpow_nn])
    · obtain ⟨j₂, hj₂, hyj₂⟩ := hy_s
      have hx' : ∀ j ∈ s, (x - b j) / δ ∉ Ioo (-1 / 2 : ℝ) (1 / 2) := fun j hj h ↦ hx_s ⟨j, hj, h⟩
      rw [hsum_zero x hx', hsum_eq y j₂ hj₂ hyj₂, ← hψ_zero j₂ x (hx' j₂ hj₂)]
      exact (hψ_hold j₂ hj₂ x y).trans (by nlinarith [hM₀, hrpow_nn])
    · rw [hsum_zero x (fun j hj h ↦ hx_s ⟨j, hj, h⟩),
        hsum_zero y (fun j hj h ↦ hy_s ⟨j, hj, h⟩), sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg zero_le_two hM₀) hrpow_nn
  · have hxy : x = y := by linarith [hx.1, hx.2, hy.1, hy.2]
    subst hxy
    rw [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hM₀) (Real.rpow_nonneg (abs_nonneg _) _)

end AffineAndDisjointSum

/-! ### 6. Smooth Unit Bump Function and Normalized Scaling -/

section SmoothBump

/-- The standard smooth unit bump function `φ₀(x) = exp (-1 / (1/4 - x^2))` for `|x| < 1/2`
and `0` otherwise, constructed via `_root_.expNegInvGlue (1 / 4 - x ^ 2)`. -/
def smoothUnitBump (x : ℝ) : ℝ :=
  _root_.expNegInvGlue (1 / 4 - x ^ 2)

/-- Definitional unfolding of `Real.smoothUnitBump`. -/
theorem smoothUnitBump_def :
    smoothUnitBump = fun x ↦ _root_.expNegInvGlue (1 / 4 - x ^ 2) :=
  rfl

/-- Pointwise evaluation of `Real.smoothUnitBump`. -/
@[simp, grind =]
theorem smoothUnitBump_apply (x : ℝ) :
    smoothUnitBump x = _root_.expNegInvGlue (1 / 4 - x ^ 2) :=
  rfl

/-- `Real.smoothUnitBump` is infinitely smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_smoothUnitBump : ContDiff ℝ ∞ smoothUnitBump := by
  change ContDiff ℝ ∞ (fun x ↦ _root_.expNegInvGlue (1 / 4 - x ^ 2))
  exact _root_.expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

/-- `Real.smoothUnitBump` is nonnegative everywhere on `ℝ`. -/
theorem smoothUnitBump_nonneg (x : ℝ) : 0 ≤ smoothUnitBump x :=
  _root_.expNegInvGlue.nonneg _

/-- `Real.smoothUnitBump` vanishes outside `(-1/2, 1/2)`. -/
theorem smoothUnitBump_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    smoothUnitBump x = 0 := by
  rw [smoothUnitBump_apply]
  apply _root_.expNegInvGlue.zero_of_nonpos
  rcases not_and_or.mp hx with h | h <;> nlinarith

/-- `Real.smoothUnitBump` is strictly positive on `(-1/2, 1/2)`. -/
theorem smoothUnitBump_pos_of_mem {x : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    0 < smoothUnitBump x := by
  rw [smoothUnitBump_apply]
  exact _root_.expNegInvGlue.pos_of_pos (by nlinarith [hx.1, hx.2])

/-- The supremum of `|iteratedDeriv (holderOrder β + 1) smoothUnitBump x|` over `[-1/2, 1/2]`. -/
def smoothUnitBumpDerivSup (β : ℝ) : ℝ :=
  sSup ((fun x ↦ |iteratedDeriv (holderOrder β + 1) smoothUnitBump x|) ''
    Icc (-1 / 2 : ℝ) (1 / 2))

/-- Definitional unfolding of `Real.smoothUnitBumpDerivSup`. -/
theorem smoothUnitBumpDerivSup_def (β : ℝ) :
    smoothUnitBumpDerivSup β =
      sSup ((fun x ↦ |iteratedDeriv (holderOrder β + 1) smoothUnitBump x|) ''
        Icc (-1 / 2 : ℝ) (1 / 2)) :=
  rfl

private lemma bddAbove_smoothUnitBumpDeriv_image (m : ℕ) :
    BddAbove ((fun x ↦ |iteratedDeriv m smoothUnitBump x|) '' Icc (-1 / 2 : ℝ) (1 / 2)) := by
  have hcont : Continuous (fun x ↦ |iteratedDeriv m smoothUnitBump x|) :=
    (contDiff_smoothUnitBump.continuous_iteratedDeriv m (by simp)).abs
  exact (isCompact_Icc.image hcont).bddAbove

private lemma exists_ne_zero_iteratedDeriv_smoothUnitBump (m : ℕ) :
    ∃ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2), iteratedDeriv m smoothUnitBump x ≠ 0 := by
  induction m with
  | zero =>
    refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [iteratedDeriv_zero]
    exact (smoothUnitBump_pos_of_mem ⟨by norm_num, by norm_num⟩).ne'
  | succ m ih =>
    obtain ⟨x, hx, hne⟩ := ih
    by_contra hzero
    push Not at hzero
    have hcd : ContDiff ℝ (m + 1) smoothUnitBump := contDiff_smoothUnitBump.of_le (by simp)
    have hderiv : ∀ z : ℝ, deriv (iteratedDeriv m smoothUnitBump) z = 0 := fun z ↦ by
      rw [← iteratedDeriv_succ]
      by_cases hz : z ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
      · exact hzero z hz
      · exact iteratedDeriv_eq_zero_of_notMem_Ioo hcd
          (fun _ hu ↦ smoothUnitBump_eq_zero_of_notMem hu) le_rfl hz
    have hdiff : Differentiable ℝ (iteratedDeriv m smoothUnitBump) :=
      contDiff_smoothUnitBump.differentiable_iteratedDeriv m
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
    have h1 : iteratedDeriv m smoothUnitBump 1 = 0 :=
      iteratedDeriv_eq_zero_of_notMem_Ioo (contDiff_smoothUnitBump.of_le (by simp))
        (fun _ hu ↦ smoothUnitBump_eq_zero_of_notMem hu) le_rfl (by norm_num)
    exact hne ((is_const_of_deriv_eq_zero hdiff hderiv x 1).trans h1)

/-- `Real.smoothUnitBumpDerivSup β` is strictly positive for every `β`. -/
theorem smoothUnitBumpDerivSup_pos (β : ℝ) : 0 < smoothUnitBumpDerivSup β := by
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_iteratedDeriv_smoothUnitBump (holderOrder β + 1)
  have hmem := (abs_pos.mpr hne).trans_le
    (le_csSup (bddAbove_smoothUnitBumpDeriv_image (holderOrder β + 1))
      ⟨x, Ioo_subset_Icc_self hx, rfl⟩)
  exact hmem

/-- Pointwise bound on the `(holderOrder β + 1)`-th derivative of `smoothUnitBump` in terms of
`smoothUnitBumpDerivSup β`. -/
theorem abs_iteratedDeriv_smoothUnitBump_le (β x : ℝ) :
    |iteratedDeriv (holderOrder β + 1) smoothUnitBump x| ≤ smoothUnitBumpDerivSup β := by
  by_cases hx : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
  · exact le_csSup (bddAbove_smoothUnitBumpDeriv_image (holderOrder β + 1))
      ⟨x, Ioo_subset_Icc_self hx, rfl⟩
  · rw [iteratedDeriv_eq_zero_of_notMem_Ioo (contDiff_smoothUnitBump.of_le (by simp))
      (fun _ hu ↦ smoothUnitBump_eq_zero_of_notMem hu) le_rfl hx, abs_zero]
    exact (smoothUnitBumpDerivSup_pos β).le

/-- The normalized smooth bump function scaled by `c * (L / 2) / smoothUnitBumpDerivSup β`,
matching the standard smooth bump construction of Tsybakov (*Introduction to Nonparametric
Estimation*, Section 2.5). -/
def normalizedSmoothBump (β L c : ℝ) (x : ℝ) : ℝ :=
  (c * (L / 2) / smoothUnitBumpDerivSup β) * smoothUnitBump x

/-- Definitional unfolding of `Real.normalizedSmoothBump`. -/
theorem normalizedSmoothBump_def (β L c : ℝ) :
    normalizedSmoothBump β L c =
      fun x ↦ (c * (L / 2) / smoothUnitBumpDerivSup β) * smoothUnitBump x :=
  rfl

/-- Pointwise evaluation of `Real.normalizedSmoothBump`. -/
@[simp, grind =]
theorem normalizedSmoothBump_apply (β L c x : ℝ) :
    normalizedSmoothBump β L c x =
      (c * (L / 2) / smoothUnitBumpDerivSup β) * smoothUnitBump x :=
  rfl

/-- Property (a): `Real.normalizedSmoothBump β L c` is infinitely smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_normalizedSmoothBump (β L c : ℝ) :
    ContDiff ℝ ∞ (normalizedSmoothBump β L c) :=
  contDiff_const.mul contDiff_smoothUnitBump

/-- Property (b): `Real.normalizedSmoothBump β L c` vanishes outside `(-1/2, 1/2)`. -/
theorem normalizedSmoothBump_eq_zero_of_notMem (β L c : ℝ) {x : ℝ}
    (hx : x ∉ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    normalizedSmoothBump β L c x = 0 := by
  rw [normalizedSmoothBump_apply, smoothUnitBump_eq_zero_of_notMem hx, mul_zero]

/-- Property (c): `Real.normalizedSmoothBump β L c` is strictly positive on `(-1/2, 1/2)` for
`L > 0` and `c > 0`. -/
theorem normalizedSmoothBump_pos_of_mem {β L c : ℝ} (hL : 0 < L) (hc : 0 < c) {x : ℝ}
    (hx : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    0 < normalizedSmoothBump β L c x :=
  mul_pos (div_pos (mul_pos hc (half_pos hL)) (smoothUnitBumpDerivSup_pos β))
    (smoothUnitBump_pos_of_mem hx)

/-- `Real.normalizedSmoothBump β L c` is nonnegative everywhere when `L ≥ 0` and `c ≥ 0`. -/
theorem normalizedSmoothBump_nonneg {β L c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (x : ℝ) :
    0 ≤ normalizedSmoothBump β L c x :=
  mul_nonneg (div_nonneg (mul_nonneg hc (by positivity)) (smoothUnitBumpDerivSup_pos β).le)
    (smoothUnitBump_nonneg x)

/-- Quantitative derivative bound:
`|(normalizedSmoothBump β L c)^(holderOrder β + 1) x| ≤ c * (L / 2)` for `L ≥ 0` and `c ≥ 0`. -/
theorem abs_iteratedDeriv_normalizedSmoothBump_le_mul {β L c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c)
    (x : ℝ) :
    |iteratedDeriv (holderOrder β + 1) (normalizedSmoothBump β L c) x| ≤ c * (L / 2) := by
  have hsup := smoothUnitBumpDerivSup_pos β
  have hscale : 0 ≤ c * (L / 2) / smoothUnitBumpDerivSup β := by positivity
  rw [normalizedSmoothBump_def, iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg hscale]
  calc
    c * (L / 2) / smoothUnitBumpDerivSup β *
        |iteratedDeriv (holderOrder β + 1) smoothUnitBump x|
        ≤ c * (L / 2) / smoothUnitBumpDerivSup β * smoothUnitBumpDerivSup β :=
          mul_le_mul_of_nonneg_left (abs_iteratedDeriv_smoothUnitBump_le β x) hscale
    _ = c * (L / 2) := div_mul_cancel₀ _ hsup.ne'

/-- Property (d): for `L > 0` and `0 ≤ c ≤ 1`,
`|iteratedDeriv (holderOrder β + 1) (normalizedSmoothBump β L c) x| ≤ L`. -/
theorem abs_iteratedDeriv_normalizedSmoothBump_le {β L c : ℝ} (hL : 0 < L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (x : ℝ) :
    |iteratedDeriv (holderOrder β + 1) (normalizedSmoothBump β L c) x| ≤ L :=
  (abs_iteratedDeriv_normalizedSmoothBump_le_mul hL.le hc₀ x).trans (by nlinarith)

/-- The squared unit bump `(smoothUnitBump x)^2` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sq_smoothUnitBump : Integrable (fun x : ℝ ↦ (smoothUnitBump x) ^ 2) := by
  have hcont : Continuous (fun x : ℝ ↦ (smoothUnitBump x) ^ 2) :=
    contDiff_smoothUnitBump.continuous.pow 2
  have hsupp : HasCompactSupport (fun x : ℝ ↦ (smoothUnitBump x) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)) fun x hx ↦ ?_
    by_contra hnot
    exact hx (by
      dsimp only
      rw [smoothUnitBump_eq_zero_of_notMem fun h ↦ hnot (Ioo_subset_Icc_self h)]
      norm_num)
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- The squared normalized bump `(normalizedSmoothBump β L c x)^2` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sq_normalizedSmoothBump (β L c : ℝ) :
    Integrable (fun x : ℝ ↦ (normalizedSmoothBump β L c x) ^ 2) := by
  have hfun : (fun x : ℝ ↦ (normalizedSmoothBump β L c x) ^ 2) =
      fun x ↦ (c * (L / 2) / smoothUnitBumpDerivSup β) ^ 2 * (smoothUnitBump x) ^ 2 := by
    ext x; rw [normalizedSmoothBump_apply, mul_pow]
  rw [hfun]
  exact integrable_sq_smoothUnitBump.const_mul _

/-- Property (e), part 1: the squared $L^2$ integral `∫ x, (smoothUnitBump x) ^ 2` is strictly
positive. -/
theorem integral_sq_smoothUnitBump_pos : 0 < ∫ x : ℝ, (smoothUnitBump x) ^ 2 := by
  have hpos : 0 < smoothUnitBump 0 := smoothUnitBump_pos_of_mem ⟨by norm_num, by norm_num⟩
  exact integral_pos_of_integrable_nonneg_ne_zero (contDiff_smoothUnitBump.continuous.pow 2)
    integrable_sq_smoothUnitBump (fun x ↦ sq_nonneg _) (by positivity)

/-- Property (e), part 2: for `L > 0` and `c > 0`, `0 < ∫ x, (normalizedSmoothBump β L c x) ^ 2`. -/
theorem integral_sq_normalizedSmoothBump_pos {β L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    0 < ∫ x : ℝ, (normalizedSmoothBump β L c x) ^ 2 := by
  have hfun : (fun x : ℝ ↦ (normalizedSmoothBump β L c x) ^ 2) =
      fun x ↦ (c * (L / 2) / smoothUnitBumpDerivSup β) ^ 2 * (smoothUnitBump x) ^ 2 := by
    ext x; rw [normalizedSmoothBump_apply, mul_pow]
  rw [hfun, integral_const_mul]
  have hscale : 0 < (c * (L / 2) / smoothUnitBumpDerivSup β) ^ 2 :=
    sq_pos_of_pos (div_pos (mul_pos hc (half_pos hL)) (smoothUnitBumpDerivSup_pos β))
  exact mul_pos hscale integral_sq_smoothUnitBump_pos

/-- Property (e), part 3: for any `L > 0` and `ε > 0`, there exists `c ∈ (0, 1]` such that
`∫ x, (normalizedSmoothBump β L c x) ^ 2 < ε`. -/
theorem exists_integral_sq_normalizedSmoothBump_lt {β L : ℝ} (hL : 0 < L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c ∈ Ioc (0 : ℝ) 1, ∫ x : ℝ, (normalizedSmoothBump β L c x) ^ 2 < ε := by
  set I₀ : ℝ := ∫ x : ℝ, (smoothUnitBump x) ^ 2
  have hI₀ : 0 < I₀ := integral_sq_smoothUnitBump_pos
  set K : ℝ := (L / 2 / smoothUnitBumpDerivSup β) ^ 2 * I₀
  have hK : 0 < K := mul_pos (sq_pos_of_pos (div_pos (half_pos hL)
    (smoothUnitBumpDerivSup_pos β))) hI₀
  set c : ℝ := min 1 (Real.sqrt (ε / (2 * K)))
  refine ⟨c, ⟨lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos hε (mul_pos zero_lt_two hK))),
    min_le_left _ _⟩, ?_⟩
  have hfun : (fun x : ℝ ↦ (normalizedSmoothBump β L c x) ^ 2) =
      fun x ↦ c ^ 2 * ((L / 2 / smoothUnitBumpDerivSup β) ^ 2 * (smoothUnitBump x) ^ 2) := by
    ext x; rw [normalizedSmoothBump_apply]; ring
  rw [hfun, integral_const_mul, integral_const_mul]
  have hc_sq : c ^ 2 ≤ ε / (2 * K) := by
    calc
      c ^ 2 ≤ (Real.sqrt (ε / (2 * K))) ^ 2 := by
        have hle := min_le_right (1 : ℝ) (Real.sqrt (ε / (2 * K)))
        gcongr
      _ = ε / (2 * K) := Real.sq_sqrt (div_pos hε (mul_pos zero_lt_two hK)).le
  calc
    c ^ 2 * K ≤ (ε / (2 * K)) * K := mul_le_mul_of_nonneg_right hc_sq hK.le
    _ = ε / 2 := by field_simp [hK.ne']
    _ < ε := half_lt_self hε

/-- Affine-rescaled `normalizedSmoothBump β L c` belongs to `IsBetaHolderOn β L a b₀` on any
interval `a ≤ b₀` whenever `β > 0`, `L > 0`, `0 ≤ c ≤ 1`, and `δ > 0`. -/
theorem isBetaHolderOn_normalizedSmoothBump {β L c δ a b₀ : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hδ : 0 < δ) (hab₀ : a ≤ b₀) (b : ℝ) :
    IsBetaHolderOn β L a b₀ (fun x ↦ δ ^ β * normalizedSmoothBump β L c ((x - b) / δ)) :=
  isBetaHolderOn_affine_comp hβ ((contDiff_normalizedSmoothBump β L c).of_le (by simp))
    (fun _ hu ↦ normalizedSmoothBump_eq_zero_of_notMem β L c hu)
    (fun u ↦ abs_iteratedDeriv_normalizedSmoothBump_le hL hc₀ hc₁ u) hδ hab₀ b

end SmoothBump

/-! ### 7. Positive and Negative Regularity Witnesses -/

section Witnesses

/-- Positive witness: `x ↦ x ^ 2` belongs to `IsBetaHolderOn (3 / 2) 2 0 1`. -/
theorem isBetaHolderOn_sq_three_halves :
    IsBetaHolderOn (3 / 2) 2 0 1 (fun x ↦ x ^ 2) := by
  have hk : holderOrder (3 / 2 : ℝ) = 1 :=
    (holderOrder_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hsq : ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 2) := (contDiff_id.pow 2).of_le le_top
  refine ⟨by rw [hk]; exact hsq.contDiffOn, fun x hx y hy ↦ ?_⟩
  rw [hk]
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  rw [iteratedDerivWithin_eq_iteratedDeriv hU hsq.contDiffAt hx,
    iteratedDerivWithin_eq_iteratedDeriv hU hsq.contDiffAt hy, iteratedDeriv_one]
  have hderiv : ∀ z : ℝ, deriv (fun t : ℝ ↦ t ^ 2) z = 2 * z := fun z ↦ by simp
  rw [hderiv x, hderiv y, ← mul_sub, abs_mul, abs_of_pos zero_lt_two]
  have hxy : |x - y| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
  have hrpow : |x - y| ≤ |x - y| ^ ((3 / 2 : ℝ) - (1 : ℕ)) := by
    rw [show (3 / 2 : ℝ) - (1 : ℕ) = 1 / 2 by norm_num]
    simpa using le_rpow_of_le_of_pos_le_one (abs_nonneg (x - y)) hxy (by norm_num) (by norm_num)
  exact mul_le_mul_of_nonneg_left hrpow zero_le_two

/-- Negative witness: `x ↦ |x - 1 / 2|` does not belong to `IsBetaHolderOn (3 / 2) L 0 1` for
any `L : ℝ`. -/
theorem not_isBetaHolderOn_abs_sub_half (L : ℝ) :
    ¬ IsBetaHolderOn (3 / 2) L 0 1 (fun x ↦ |x - 1 / 2|) := by
  intro h
  have hk : holderOrder (3 / 2 : ℝ) = 1 :=
    (holderOrder_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hcd : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (fun x : ℝ ↦ |x - 1 / 2|) (Icc (0 : ℝ) 1) := by
    convert h.1
    rw [hk]
  have hdiffOn : DifferentiableOn ℝ (fun x : ℝ ↦ |x - 1 / 2|) (Icc (0 : ℝ) 1) :=
    hcd.differentiableOn (by simp)
  have hdiffAt : DifferentiableAt ℝ (fun x : ℝ ↦ |x - 1 / 2|) ((0 : ℝ) + 1 / 2) := by
    rw [zero_add]
    exact (hdiffOn (1 / 2) ⟨by norm_num, by norm_num⟩).differentiableAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
    have hadd : DifferentiableAt ℝ (fun t : ℝ ↦ t + 1 / 2) 0 := by fun_prop
    simpa [Function.comp_def] using hdiffAt.comp (0 : ℝ) hadd
  exact not_differentiableAt_abs_zero hcomp

/-- Non-vacuity witness: `normalizedSmoothBump (3 / 2) 1 1` is `IsBetaHolderOn (3 / 2) 1 0 1`,
strictly positive at `0`, and has positive squared $L^2$ integral. -/
theorem isBetaHolderOn_normalizedSmoothBump_witness :
    IsBetaHolderOn (3 / 2) 1 0 1 (normalizedSmoothBump (3 / 2) 1 1) ∧
      0 < normalizedSmoothBump (3 / 2) 1 1 0 ∧
      0 < ∫ x : ℝ, (normalizedSmoothBump (3 / 2) 1 1 x) ^ 2 := by
  refine ⟨?_, normalizedSmoothBump_pos_of_mem zero_lt_one zero_lt_one ⟨by norm_num, by norm_num⟩,
    integral_sq_normalizedSmoothBump_pos zero_lt_one zero_lt_one⟩
  have h := isBetaHolderOn_normalizedSmoothBump (β := 3 / 2) (L := 1) (c := 1) (δ := 1)
    (a := 0) (b₀ := 1) (by norm_num) zero_lt_one zero_le_one le_rfl zero_lt_one zero_le_one 0
  simpa only [sub_zero, div_one, Real.one_rpow, one_mul] using h

end Witnesses

end Real

end
