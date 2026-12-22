/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# One-Dimensional Bilateral Z-Transforms, Finite Stencils, and Unit-Disk Stability

This module develops the foundational theory of the one-dimensional bilateral Z-transform
`Complex.zTransform1D X z = ∑' n : ℤ, X n * z ^ (-n)` for complex-valued sequences `X : ℤ → ℂ`
at `z : ℂ`:

1. **Definition, summability predicate, and linearity**:
   `Complex.zTransform1D`, `Complex.zTransform1DSummable`, linearity under `0`, negation, addition,
   subtraction, scalar multiplication, finite sums, unit impulses `Pi.single`, and automatic
   summability for finitely supported sequences.
2. **Bilateral shifting and Laurent polynomial bridge**:
   invariance of `zTransform1DSummable` under integer shifts for `z ≠ 0`, exact shift laws
   `zTransform1D (fun n ↦ X (n + k)) z = z ^ k * zTransform1D X z` and
   `zTransform1D (fun n ↦ X (n - k)) z = z ^ (-k) * zTransform1D X z`, and identification with
   `LaurentPolynomial.eval₂` for coefficients of `p : LaurentPolynomial ℂ`.
3. **Finite-stencil difference operators and rational transfer functions**:
   `Complex.stencilApply1D c X n = ∑ k ∈ c.support, c k * X (n + k)`, the difference-equation
   Z-transform convolution theorem, and the 1D difference-equation rational transfer theorem.
4. **Causal geometric modes and unit-disk stability**:
   `Complex.causalGeom1D a n = if 0 ≤ n then a ^ n.toNat else 0`, sharp region of convergence
   `‖a‖ < ‖z‖` on `ℂ \ {0}` with closed form `z / (z - a)`, asymptotic decay for `‖a‖ < 1`,
   sustained unit-modulus `±1` oscillation and non-summability on `0 < ‖z‖ ≤ 1` for `a = -1`,
   and concrete convergence/oscillation witnesses.

## Main declarations

* `Complex.zTransform1D`, `Complex.zTransform1DSummable`: bilateral 1D Z-transform and its
  unconditional summability predicate.
* `Complex.zTransform1D_zero`, `Complex.zTransform1D_neg`, `Complex.zTransform1D_add`,
  `Complex.zTransform1D_sub`, `Complex.zTransform1D_const_mul`, `Complex.zTransform1D_single`,
  `Complex.zTransform1DSummable_of_finite_support`: algebraic linearity and finite-support sums.
* `Complex.zTransform1DSummable_shift_iff`, `Complex.zTransform1D_shift_add`,
  `Complex.zTransform1D_shift_sub`: bilateral time-shifting identities.
* `Complex.zTransform1D_laurentCoeff_neg`, `Complex.zTransform1D_laurentCoeff`: bridge to
  `LaurentPolynomial.eval₂` on `ℂˣ`.
* `Complex.stencilApply1D`, `Complex.zTransform1DSummable_stencilApply1D`,
  `Complex.zTransform1D_stencilApply1D`, `Complex.zTransform1D_div_eq_of_stencilApply1D_eq`:
  finite-stencil difference operator, convolution theorem, and rational transfer formula.
* `Complex.causalGeom1D`, `Complex.zTransform1DSummable_causalGeom1D_iff`,
  `Complex.hasSum_zTransform1D_causalGeom1D`, `Complex.zTransform1D_causalGeom1D`,
  `Complex.tendsto_causalGeom1D_atTop_nhds_zero`,
  `Complex.not_zTransform1DSummable_causalGeom1D_neg_one`,
  `Complex.causalGeom1D_half_witness`, `Complex.causalGeom1D_neg_one_witness`:
  unit-disk geometric stability, boundary oscillation at `-1`, and explicit witnesses.

## References

* Sethupathy Subramanian, Udaya Kumar, *Stable Galerkin Finite Element Scheme for the Simulation
  of Problems Involving Conductors Moving Rectilinearly in Magnetic Fields*, arXiv:1608.01185
  (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace Complex

/-! ### Bilateral 1D Z-transform and summability -/

section Basic1D

/-- The bilateral one-dimensional Z-transform of `X : ℤ → ℂ` at `z : ℂ`, defined as the
unconditional integer sum `∑' n : ℤ, X n * z ^ (-n)` (evaluating to `0` when non-summable). -/
noncomputable def zTransform1D (X : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, X n * z ^ (-n)

/-- Definitional unfolding of `zTransform1D`. -/
theorem zTransform1D_def (X : ℤ → ℂ) (z : ℂ) :
    zTransform1D X z = ∑' n : ℤ, X n * z ^ (-n) :=
  rfl

/-- Extensionality of `zTransform1D` with respect to pointwise equality of sequences. -/
theorem zTransform1D_congr {X Y : ℤ → ℂ} {z : ℂ} (h : ∀ n : ℤ, X n = Y n) :
    zTransform1D X z = zTransform1D Y z := by
  simp only [zTransform1D_def]
  exact tsum_congr fun n ↦ by rw [h n]

/-- Summability predicate for the bilateral one-dimensional Z-transform of `X : ℤ → ℂ` at
`z : ℂ`. -/
def zTransform1DSummable (X : ℤ → ℂ) (z : ℂ) : Prop :=
  Summable (fun n : ℤ ↦ X n * z ^ (-n))

/-- Definitional equality for `zTransform1DSummable`. -/
theorem zTransform1DSummable_def (X : ℤ → ℂ) (z : ℂ) :
    zTransform1DSummable X z = Summable (fun n : ℤ ↦ X n * z ^ (-n)) :=
  rfl

/-- Unfolding equivalence for `zTransform1DSummable`. -/
@[simp]
theorem zTransform1DSummable_iff (X : ℤ → ℂ) (z : ℂ) :
    zTransform1DSummable X z ↔ Summable (fun n : ℤ ↦ X n * z ^ (-n)) :=
  Iff.rfl

/-- `zTransform1DSummable` respects pointwise equality of sequences. -/
theorem zTransform1DSummable_congr {X Y : ℤ → ℂ} {z : ℂ} (h : ∀ n : ℤ, X n = Y n) :
    zTransform1DSummable X z ↔ zTransform1DSummable Y z := by
  simp only [zTransform1DSummable_iff]
  exact summable_congr fun n ↦ by rw [h n]

/-- The zero sequence is Z-transform summable at every complex point. -/
theorem zTransform1DSummable_zero (z : ℂ) : zTransform1DSummable 0 z := by
  simp [zTransform1DSummable_iff]

/-- Negation preserves Z-transform summability. -/
theorem zTransform1DSummable.neg {X : ℤ → ℂ} {z : ℂ} (hX : zTransform1DSummable X z) :
    zTransform1DSummable (-X) z := by
  rw [zTransform1DSummable_iff] at hX ⊢
  simpa only [Pi.neg_apply, neg_mul] using hX.neg

/-- Negation preserves Z-transform summability in both directions. -/
theorem zTransform1DSummable_neg_iff (X : ℤ → ℂ) (z : ℂ) :
    zTransform1DSummable (-X) z ↔ zTransform1DSummable X z :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Addition of Z-transform summable sequences is Z-transform summable. -/
theorem zTransform1DSummable.add {X Y : ℤ → ℂ} {z : ℂ}
    (hX : zTransform1DSummable X z) (hY : zTransform1DSummable Y z) :
    zTransform1DSummable (X + Y) z := by
  rw [zTransform1DSummable_iff] at hX hY ⊢
  simpa only [Pi.add_apply, add_mul] using hX.add hY

/-- Subtraction of Z-transform summable sequences is Z-transform summable. -/
theorem zTransform1DSummable.sub {X Y : ℤ → ℂ} {z : ℂ}
    (hX : zTransform1DSummable X z) (hY : zTransform1DSummable Y z) :
    zTransform1DSummable (X - Y) z := by
  rw [zTransform1DSummable_iff] at hX hY ⊢
  simpa only [Pi.sub_apply, sub_mul] using hX.sub hY

/-- Left scalar multiplication preserves Z-transform summability. -/
theorem zTransform1DSummable.const_mul {X : ℤ → ℂ} {z : ℂ}
    (hX : zTransform1DSummable X z) (c : ℂ) :
    zTransform1DSummable (fun n ↦ c * X n) z := by
  rw [zTransform1DSummable_iff] at hX ⊢
  simpa only [mul_assoc] using hX.mul_left c

/-- Pointwise scalar multiplication preserves Z-transform summability. -/
theorem zTransform1DSummable.smul {X : ℤ → ℂ} {z : ℂ}
    (hX : zTransform1DSummable X z) (c : ℂ) :
    zTransform1DSummable (c • X) z :=
  hX.const_mul c

/-- Finite sums of Z-transform summable sequences are Z-transform summable. -/
theorem zTransform1DSummable_finset_sum {ι : Type*} {s : Finset ι} {X : ι → ℤ → ℂ} {z : ℂ}
    (hX : ∀ i ∈ s, zTransform1DSummable (X i) z) :
    zTransform1DSummable (fun n ↦ ∑ i ∈ s, X i n) z := by
  rw [zTransform1DSummable_iff]
  simp_rw [Finset.sum_mul]
  exact summable_sum fun i hi ↦ (zTransform1DSummable_iff (X i) z).1 (hX i hi)

/-- Every finitely supported sequence is Z-transform summable at every complex point. -/
theorem zTransform1DSummable_of_finite_support {X : ℤ → ℂ}
    (hX : (Function.support X).Finite) (z : ℂ) :
    zTransform1DSummable X z := by
  rw [zTransform1DSummable_iff]
  refine summable_of_hasFiniteSupport ?_
  refine hX.subset ?_
  intro n hn
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hn ⊢
  exact hn.1

/-- Every unit impulse sequence `Pi.single k a` is Z-transform summable at every complex point. -/
theorem zTransform1DSummable_single (k : ℤ) (a z : ℂ) :
    zTransform1DSummable (Pi.single k a) z := by
  refine zTransform1DSummable_of_finite_support ?_ z
  exact (Set.finite_singleton k).subset Pi.support_single_subset

/-- The Z-transform of the zero sequence vanishes identically. -/
@[simp]
theorem zTransform1D_zero (z : ℂ) : zTransform1D 0 z = 0 := by
  simp [zTransform1D_def]

/-- The Z-transform commutes with negation unconditionally. -/
@[simp]
theorem zTransform1D_neg (X : ℤ → ℂ) (z : ℂ) : zTransform1D (-X) z = -zTransform1D X z := by
  simp [zTransform1D_def, tsum_neg]

/-- Additivity of `zTransform1D` on Z-transform summable sequences. -/
theorem zTransform1D_add {X Y : ℤ → ℂ} {z : ℂ}
    (hX : zTransform1DSummable X z) (hY : zTransform1DSummable Y z) :
    zTransform1D (X + Y) z = zTransform1D X z + zTransform1D Y z := by
  simp only [zTransform1D_def, Pi.add_apply, add_mul]
  exact hX.tsum_add hY

/-- Subtractivity of `zTransform1D` on Z-transform summable sequences. -/
theorem zTransform1D_sub {X Y : ℤ → ℂ} {z : ℂ}
    (hX : zTransform1DSummable X z) (hY : zTransform1DSummable Y z) :
    zTransform1D (X - Y) z = zTransform1D X z - zTransform1D Y z := by
  simp only [zTransform1D_def, Pi.sub_apply, sub_mul]
  exact hX.tsum_sub hY

/-- The Z-transform commutes with left scalar multiplication unconditionally. -/
@[simp]
theorem zTransform1D_const_mul (c : ℂ) (X : ℤ → ℂ) (z : ℂ) :
    zTransform1D (fun n ↦ c * X n) z = c * zTransform1D X z := by
  simp_rw [zTransform1D_def, mul_assoc]
  exact tsum_mul_left

/-- The Z-transform commutes with pointwise scalar multiplication unconditionally. -/
@[simp]
theorem zTransform1D_smul (c : ℂ) (X : ℤ → ℂ) (z : ℂ) :
    zTransform1D (c • X) z = c * zTransform1D X z :=
  zTransform1D_const_mul c X z

/-- Linearity of `zTransform1D` over finite sums of Z-transform summable sequences. -/
theorem zTransform1D_finset_sum {ι : Type*} {s : Finset ι} {X : ι → ℤ → ℂ} {z : ℂ}
    (hX : ∀ i ∈ s, zTransform1DSummable (X i) z) :
    zTransform1D (fun n ↦ ∑ i ∈ s, X i n) z = ∑ i ∈ s, zTransform1D (X i) z := by
  simp only [zTransform1D_def]
  simp_rw [Finset.sum_mul]
  exact Summable.tsum_finsetSum fun i hi ↦ (zTransform1DSummable_iff (X i) z).1 (hX i hi)

/-- The Z-transform of a single impulse `Pi.single k a` at `z` equals `a * z ^ (-k)`. -/
@[simp]
theorem zTransform1D_single (k : ℤ) (a z : ℂ) :
    zTransform1D (Pi.single k a) z = a * z ^ (-k) := by
  rw [zTransform1D_def, tsum_eq_single k (fun n hn ↦ by simp [Pi.single_eq_of_ne hn])]
  simp

/-- When `Function.support X` is contained in a `Finset`, `zTransform1D X z` reduces to a finite
sum over that `Finset`. -/
theorem zTransform1D_eq_sum_of_support_subset {X : ℤ → ℂ} {s : Finset ℤ}
    (hs : Function.support X ⊆ s) (z : ℂ) :
    zTransform1D X z = ∑ n ∈ s, X n * z ^ (-n) := by
  rw [zTransform1D_def]
  refine tsum_eq_sum fun n hn ↦ ?_
  have hXn : X n = 0 := Function.notMem_support.mp fun hmem ↦ hn (hs hmem)
  simp [hXn]

/-- When `X` has finite support, `zTransform1D X z` equals the finite sum over `hX.toFinset`. -/
theorem zTransform1D_eq_sum_of_finite_support {X : ℤ → ℂ}
    (hX : (Function.support X).Finite) (z : ℂ) :
    zTransform1D X z = ∑ n ∈ hX.toFinset, X n * z ^ (-n) :=
  zTransform1D_eq_sum_of_support_subset (fun _ hn ↦ hX.mem_toFinset.2 hn) z

end Basic1D

/-! ### Bilateral shifting property and Laurent polynomial bridge -/

section ShiftAndLaurent

/-- Shifting a sequence preserves Z-transform summability at every nonzero `z : ℂ`. -/
theorem zTransform1DSummable_shift_iff {X : ℤ → ℂ} {z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    zTransform1DSummable (fun n ↦ X (n + k)) z ↔ zTransform1DSummable X z := by
  rw [zTransform1DSummable_iff, zTransform1DSummable_iff]
  have hterm : (fun n : ℤ ↦ X (n + k) * z ^ (-n)) =
      fun n : ℤ ↦ z ^ k * (X (n + k) * z ^ (-(n + k))) := by
    ext n
    rw [mul_left_comm, ← zpow_add₀ hz]
    congr 2
    ring
  rw [hterm, summable_mul_left_iff (zpow_ne_zero k hz)]
  exact (Equiv.addRight k).summable_iff (f := fun m : ℤ ↦ X m * z ^ (-m))

/-- Subtracting an integer index offset preserves Z-transform summability at every nonzero
`z : ℂ`. -/
theorem zTransform1DSummable_shift_sub_iff {X : ℤ → ℂ} {z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    zTransform1DSummable (fun n ↦ X (n - k)) z ↔ zTransform1DSummable X z := by
  simpa only [sub_eq_add_neg] using zTransform1DSummable_shift_iff (X := X) hz (-k)

/-- Bilateral forward-shift property of `zTransform1D` for nonzero `z : ℂ`. -/
theorem zTransform1D_shift_add (X : ℤ → ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    zTransform1D (fun n ↦ X (n + k)) z = z ^ k * zTransform1D X z := by
  rw [zTransform1D_def, zTransform1D_def]
  have hterm : (fun n : ℤ ↦ X (n + k) * z ^ (-n)) =
      fun n : ℤ ↦ z ^ k * (X (n + k) * z ^ (-(n + k))) := by
    ext n
    rw [mul_left_comm, ← zpow_add₀ hz]
    congr 2
    ring
  rw [hterm, tsum_mul_left]
  congr 1
  exact (Equiv.addRight k).tsum_eq (fun m : ℤ ↦ X m * z ^ (-m))

/-- Bilateral backward-shift property of `zTransform1D` for nonzero `z : ℂ`. -/
theorem zTransform1D_shift_sub (X : ℤ → ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    zTransform1D (fun n ↦ X (n - k)) z = z ^ (-k) * zTransform1D X z := by
  simpa only [sub_eq_add_neg] using zTransform1D_shift_add X hz (-k)

/-- The coefficient sequence of any Laurent polynomial over `ℂ` is Z-transform summable at every
complex point. -/
theorem zTransform1DSummable_laurentCoeff (p : LaurentPolynomial ℂ) (z : ℂ) :
    zTransform1DSummable (fun n ↦ p.coeff n) z := by
  refine zTransform1DSummable_of_finite_support ?_ z
  exact p.coeff.support.finite_toSet.subset (by simp)

/-- The reflected coefficient sequence `n ↦ p.coeff (-n)` of any Laurent polynomial over `ℂ` is
Z-transform summable at every complex point. -/
theorem zTransform1DSummable_laurentCoeff_neg (p : LaurentPolynomial ℂ) (z : ℂ) :
    zTransform1DSummable (fun n ↦ p.coeff (-n)) z := by
  simpa only [LaurentPolynomial.invert_apply] using
    zTransform1DSummable_laurentCoeff (LaurentPolynomial.invert p) z

/-- Explicit finite-sum representation of the Z-transform of `p.coeff` over `p.coeff.support`. -/
theorem zTransform1D_laurentCoeff_eq_sum (p : LaurentPolynomial ℂ) (z : ℂ) :
    zTransform1D (fun n ↦ p.coeff n) z = ∑ n ∈ p.coeff.support, p.coeff n * z ^ (-n) :=
  zTransform1D_eq_sum_of_support_subset (fun _ hn ↦ Finsupp.mem_support_iff.mpr hn) z

/-- Evaluating the Z-transform of the reflected coefficients `n ↦ p.coeff (-n)` at a nonzero
`z : ℂ` recovers `LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz) p`. -/
theorem zTransform1D_laurentCoeff_neg (p : LaurentPolynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    zTransform1D (fun n ↦ p.coeff (-n)) z =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz) p := by
  rw [zTransform1D_def]
  have hneg :
      (∑' n : ℤ, p.coeff (-n) * z ^ (-n)) = ∑' m : ℤ, p.coeff m * z ^ m :=
    (Equiv.neg ℤ).tsum_eq (fun m : ℤ ↦ p.coeff m * z ^ m)
  rw [hneg, tsum_eq_sum (s := p.coeff.support) (fun m hm ↦ by
    simp [Finsupp.notMem_support_iff.mp hm])]
  rw [← Algebra.algebraMap_self, LaurentPolynomial.eval₂_eq_smeval, LaurentPolynomial.smeval_eq_sum,
    Finsupp.sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp

/-- Evaluating the Z-transform of `p.coeff` at a nonzero `z : ℂ` evaluates `p` at
`(Units.mk0 z hz)⁻¹`. -/
theorem zTransform1D_laurentCoeff (p : LaurentPolynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    zTransform1D (fun n ↦ p.coeff n) z =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz)⁻¹ p := by
  rw [zTransform1D_laurentCoeff_eq_sum]
  rw [← Algebra.algebraMap_self, LaurentPolynomial.eval₂_eq_smeval, LaurentPolynomial.smeval_eq_sum,
    Finsupp.sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [inv_zpow']

/-- Evaluating the Z-transform of `p.coeff` at a nonzero `z : ℂ` equals
`LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz) (LaurentPolynomial.invert p)`. -/
theorem zTransform1D_laurentCoeff_eq_eval₂_invert (p : LaurentPolynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    zTransform1D (fun n ↦ p.coeff n) z =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz) (LaurentPolynomial.invert p) := by
  have h := zTransform1D_laurentCoeff_neg (LaurentPolynomial.invert p) hz
  simpa only [LaurentPolynomial.invert_apply, neg_neg] using h

end ShiftAndLaurent

/-! ### Finite-stencil difference operators and rational transfer functions -/

section Stencil1D

/-- Apply a finitely supported 1D stencil `c : ℤ →₀ ℂ` to a sequence `X : ℤ → ℂ` via
`(stencilApply1D c X) n = ∑ k ∈ c.support, c k * X (n + k)`. -/
def stencilApply1D (c : ℤ →₀ ℂ) (X : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ k ∈ c.support, c k * X (n + k)

/-- Definitional equality for `stencilApply1D`. -/
theorem stencilApply1D_def (c : ℤ →₀ ℂ) (X : ℤ → ℂ) :
    stencilApply1D c X = fun n ↦ ∑ k ∈ c.support, c k * X (n + k) :=
  rfl

/-- Pointwise evaluation of `stencilApply1D` as a finite sum over `c.support`. -/
@[simp, grind =]
theorem stencilApply1D_apply (c : ℤ →₀ ℂ) (X : ℤ → ℂ) (n : ℤ) :
    stencilApply1D c X n = ∑ k ∈ c.support, c k * X (n + k) :=
  rfl

/-- Applying any finite stencil to the zero sequence yields the zero sequence. -/
theorem stencilApply1D_zero_seq (c : ℤ →₀ ℂ) : stencilApply1D c 0 = 0 := by
  ext n
  simp

/-- Applying the zero stencil to any sequence yields the zero sequence. -/
theorem stencilApply1D_zero_coeff (X : ℤ → ℂ) : stencilApply1D 0 X = 0 := by
  ext n
  simp

/-- Finite-stencil application commutes with negation of the input sequence. -/
theorem stencilApply1D_neg_seq (c : ℤ →₀ ℂ) (X : ℤ → ℂ) :
    stencilApply1D c (-X) = -stencilApply1D c X := by
  ext n
  simp [Finset.sum_neg_distrib]

/-- Finite-stencil application is additive in the input sequence. -/
theorem stencilApply1D_add_seq (c : ℤ →₀ ℂ) (X Y : ℤ → ℂ) :
    stencilApply1D c (X + Y) = stencilApply1D c X + stencilApply1D c Y := by
  ext n
  simp [mul_add, Finset.sum_add_distrib]

/-- Finite-stencil application is subtractive in the input sequence. -/
theorem stencilApply1D_sub_seq (c : ℤ →₀ ℂ) (X Y : ℤ → ℂ) :
    stencilApply1D c (X - Y) = stencilApply1D c X - stencilApply1D c Y := by
  ext n
  simp [mul_sub, Finset.sum_sub_distrib]

/-- Finite-stencil application commutes with left scalar multiplication of the input sequence. -/
theorem stencilApply1D_const_mul_seq (c : ℤ →₀ ℂ) (a : ℂ) (X : ℤ → ℂ) (n : ℤ) :
    stencilApply1D c (fun m ↦ a * X m) n = a * stencilApply1D c X n := by
  simp only [stencilApply1D_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Finite-stencil application commutes with pointwise scalar multiplication. -/
theorem stencilApply1D_smul_seq (c : ℤ →₀ ℂ) (a : ℂ) (X : ℤ → ℂ) :
    stencilApply1D c (a • X) = a • stencilApply1D c X := by
  ext n
  exact stencilApply1D_const_mul_seq c a X n

/-- Finite-stencil application is additive in the stencil coefficients. -/
theorem stencilApply1D_add_coeff (c d : ℤ →₀ ℂ) (X : ℤ → ℂ) :
    stencilApply1D (c + d) X = stencilApply1D c X + stencilApply1D d X := by
  ext n
  simp only [stencilApply1D_apply, Pi.add_apply]
  change (c + d).sum (fun k v ↦ v * X (n + k)) =
      c.sum (fun k v ↦ v * X (n + k)) + d.sum (fun k v ↦ v * X (n + k))
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Applying a single-point stencil `Finsupp.single k a` evaluates the shifted sequence scaled by
`a`. -/
theorem stencilApply1D_single (k : ℤ) (a : ℂ) (X : ℤ → ℂ) (n : ℤ) :
    stencilApply1D (Finsupp.single k a) X n = a * X (n + k) := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [Finsupp.support_single k ha]

/-- Applying a finite stencil preserves Z-transform summability at every nonzero `z : ℂ`. -/
theorem zTransform1DSummable_stencilApply1D (c : ℤ →₀ ℂ) {X : ℤ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (hX : zTransform1DSummable X z) :
    zTransform1DSummable (stencilApply1D c X) z := by
  refine zTransform1DSummable_finset_sum fun k _ ↦ ?_
  exact ((zTransform1DSummable_shift_iff hz k).mpr hX).const_mul (c k)

/-- **Difference-equation Z-transform convolution theorem**: for `z ≠ 0` and any Z-transform
summable sequence `X`, the Z-transform of `stencilApply1D c X` equals the Laurent polynomial symbol
`∑ k ∈ c.support, c k * z ^ k` multiplied by `zTransform1D X z`. -/
theorem zTransform1D_stencilApply1D (c : ℤ →₀ ℂ) {X : ℤ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (hX : zTransform1DSummable X z) :
    zTransform1D (stencilApply1D c X) z =
      (∑ k ∈ c.support, c k * z ^ k) * zTransform1D X z := by
  have hshift : ∀ k ∈ c.support, zTransform1DSummable (fun n ↦ c k * X (n + k)) z :=
    fun k _ ↦ ((zTransform1DSummable_shift_iff hz k).mpr hX).const_mul (c k)
  rw [zTransform1D_congr (fun n ↦ stencilApply1D_apply c X n)]
  rw [zTransform1D_finset_sum hshift, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zTransform1D_const_mul, zTransform1D_shift_add X hz k, mul_assoc]

/-- **1D difference-equation transfer theorem**: if `stencilApply1D a U = stencilApply1D b V` at
a nonzero point `z : ℂ` where `U` and `V` are Z-transform summable, `zTransform1D V z ≠ 0`, and
`∑ k ∈ a.support, a k * z ^ k ≠ 0`, then the ratio `zTransform1D U z / zTransform1D V z` equals
the rational transfer symbol `(∑ k ∈ b.support, b k * z ^ k) / (∑ k ∈ a.support, a k * z ^ k)`. -/
theorem zTransform1D_div_eq_of_stencilApply1D_eq {a b : ℤ →₀ ℂ} {U V : ℤ → ℂ} {z : ℂ}
    (hab : stencilApply1D a U = stencilApply1D b V) (hz : z ≠ 0)
    (hU : zTransform1DSummable U z) (hV : zTransform1DSummable V z)
    (hVz : zTransform1D V z ≠ 0) (ha : ∑ k ∈ a.support, a k * z ^ k ≠ 0) :
    zTransform1D U z / zTransform1D V z =
      (∑ k ∈ b.support, b k * z ^ k) / (∑ k ∈ a.support, a k * z ^ k) := by
  have hzt := congrArg (fun X ↦ zTransform1D X z) hab
  rw [zTransform1D_stencilApply1D a hz hU, zTransform1D_stencilApply1D b hz hV] at hzt
  rw [div_eq_div_iff hVz ha, mul_comm, hzt]

end Stencil1D

/-! ### Causal geometric modes, unit-disk stability, and oscillation at `-1` -/

section CausalGeometric1D

/-- The causal geometric sequence with base `a : ℂ`, taking value `a ^ n.toNat` for `0 ≤ n` and
`0` for `n < 0`. -/
def causalGeom1D (a : ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then a ^ n.toNat else 0

/-- Definitional unfolding of `causalGeom1D`. -/
theorem causalGeom1D_def (a : ℂ) :
    causalGeom1D a = fun n : ℤ ↦ if 0 ≤ n then a ^ n.toNat else 0 :=
  rfl

/-- Pointwise evaluation of `causalGeom1D`. -/
theorem causalGeom1D_apply (a : ℂ) (n : ℤ) :
    causalGeom1D a n = if 0 ≤ n then a ^ n.toNat else 0 :=
  rfl

/-- On nonnegative integers `(n : ℕ)`, `causalGeom1D a n` evaluates to `a ^ n`. -/
@[simp]
theorem causalGeom1D_natCast (a : ℂ) (n : ℕ) : causalGeom1D a n = a ^ n := by
  simp [causalGeom1D_apply]

/-- On negative integers `n < 0`, `causalGeom1D a n` vanishes. -/
@[simp]
theorem causalGeom1D_of_neg (a : ℂ) {n : ℤ} (hn : n < 0) : causalGeom1D a n = 0 := by
  simp [causalGeom1D_apply, not_le.mpr hn]

/-- At index `0`, `causalGeom1D a 0 = 1`. -/
@[simp]
theorem causalGeom1D_zero (a : ℂ) : causalGeom1D a 0 = 1 := by
  simp [causalGeom1D_apply]

private lemma causalGeom1D_neg_succ_mul (a z : ℂ) (n : ℕ) :
    causalGeom1D a (-(n + 1 : ℤ)) * z ^ (-(-(n + 1 : ℤ))) = 0 := by
  have hn : (-(n + 1 : ℤ)) < 0 := by omega
  rw [causalGeom1D_of_neg a hn, zero_mul]

private lemma causalGeom1D_nat_mul_eq (a z : ℂ) (n : ℕ) :
    causalGeom1D a n * z ^ (-(n : ℤ)) = (a / z) ^ n := by
  rw [causalGeom1D_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, div_eq_mul_inv]

/-- For nonzero `z : ℂ`, `causalGeom1D a` is Z-transform summable at `z` if and only if
`‖a‖ < ‖z‖`. -/
theorem zTransform1DSummable_causalGeom1D_iff (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    zTransform1DSummable (causalGeom1D a) z ↔ ‖a‖ < ‖z‖ := by
  rw [zTransform1DSummable_iff]
  have hneg : Summable fun n : ℕ ↦ causalGeom1D a (-(n + 1 : ℤ)) * z ^ (-(-(n + 1 : ℤ))) := by
    simp only [causalGeom1D_neg_succ_mul]
    exact summable_zero
  have hnat :
      (Summable fun n : ℕ ↦ causalGeom1D a n * z ^ (-(n : ℤ))) ↔ ‖a‖ < ‖z‖ := by
    simp_rw [causalGeom1D_nat_mul_eq, summable_geometric_iff_norm_lt_one, norm_div]
    exact div_lt_one (norm_pos_iff.mpr hz)
  refine ⟨fun h ↦ hnat.mp (h.comp_injective Nat.cast_injective),
    fun h ↦ Summable.of_nat_of_neg_add_one (hnat.mpr h) hneg⟩

/-- When `‖a‖ < ‖z‖`, the bilateral Z-transform series of `causalGeom1D a` has sum
`z / (z - a)`. -/
theorem hasSum_zTransform1D_causalGeom1D {a z : ℂ} (h : ‖a‖ < ‖z‖) :
    HasSum (fun n : ℤ ↦ causalGeom1D a n * z ^ (-n)) (z / (z - a)) := by
  have hz : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg a).trans_lt h)
  have hdiv_norm : ‖a / z‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hz)]
    exact h
  have hnat : HasSum (fun n : ℕ ↦ causalGeom1D a n * z ^ (-(n : ℤ))) (z / (z - a)) := by
    have hgeom : HasSum (fun n : ℕ ↦ (a / z) ^ n) (1 - a / z)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hdiv_norm
    have hsub : (1 : ℂ) - a / z = (z - a) / z := by
      rw [sub_div, div_self hz]
    have hval : (1 - a / z)⁻¹ = z / (z - a) := by
      rw [hsub, inv_div]
    rw [hval] at hgeom
    exact hgeom.congr_fun fun n ↦ causalGeom1D_nat_mul_eq a z n
  have hneg :
      HasSum (fun n : ℕ ↦ causalGeom1D a (-(n + 1 : ℤ)) * z ^ (-(-(n + 1 : ℤ)))) 0 :=
    hasSum_zero.congr_fun fun n ↦ causalGeom1D_neg_succ_mul a z n
  rw [← add_zero (z / (z - a))]
  exact HasSum.of_nat_of_neg_add_one (f := fun n : ℤ ↦ causalGeom1D a n * z ^ (-n)) hnat hneg

/-- When `‖a‖ < ‖z‖`, `causalGeom1D a` is Z-transform summable at `z`. -/
theorem zTransform1DSummable_causalGeom1D {a z : ℂ} (h : ‖a‖ < ‖z‖) :
    zTransform1DSummable (causalGeom1D a) z :=
  (hasSum_zTransform1D_causalGeom1D h).summable

/-- Closed-form Z-transform `z / (z - a)` of `causalGeom1D a` whenever `‖a‖ < ‖z‖`. -/
theorem zTransform1D_causalGeom1D {a z : ℂ} (h : ‖a‖ < ‖z‖) :
    zTransform1D (causalGeom1D a) z = z / (z - a) :=
  (hasSum_zTransform1D_causalGeom1D h).tsum_eq

/-- If `‖a‖ < 1` and `1 ≤ ‖z‖`, then `causalGeom1D a` is Z-transform summable at `z`. -/
theorem zTransform1DSummable_causalGeom1D_of_norm_lt_one {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : 1 ≤ ‖z‖) :
    zTransform1DSummable (causalGeom1D a) z :=
  zTransform1DSummable_causalGeom1D (ha.trans_le hz)

/-- If `‖a‖ < 1` and `1 ≤ ‖z‖`, then `zTransform1D (causalGeom1D a) z = z / (z - a)`. -/
theorem zTransform1D_causalGeom1D_of_norm_lt_one {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : 1 ≤ ‖z‖) :
    zTransform1D (causalGeom1D a) z = z / (z - a) :=
  zTransform1D_causalGeom1D (ha.trans_le hz)

private lemma causalGeom1D_mul_zero_zpow (a : ℂ) (n : ℤ) :
    causalGeom1D a n * (0 : ℂ) ^ (-n) = (Pi.single (0 : ℤ) (1 : ℂ) : ℤ → ℂ) n := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · simp [causalGeom1D_of_neg a hn, Pi.single_eq_of_ne hn.ne]
  · simp
  · have hneg : -n < 0 := by omega
    have hpow : (0 : ℂ) ^ (-n) = 0 := by
      obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hneg.le
      have hk0 : k ≠ 0 := by omega
      rw [hk, zpow_neg, zpow_natCast, zero_pow hk0, inv_zero]
    simp [hpow, Pi.single_eq_of_ne hn.ne']

/-- Under Mathlib's totalized `zpow` convention `0 ^ (-n) = 0` for `n > 0`, the bilateral series of
`causalGeom1D a` at `z = 0` collapses to `Pi.single 0 1` and is trivially summable. -/
theorem zTransform1DSummable_causalGeom1D_at_zero (a : ℂ) :
    zTransform1DSummable (causalGeom1D a) 0 := by
  rw [zTransform1DSummable_iff]
  simpa only [causalGeom1D_mul_zero_zpow] using
    (hasSum_pi_single (0 : ℤ) (1 : ℂ) : HasSum (Pi.single (0 : ℤ) (1 : ℂ) : ℤ → ℂ) 1).summable

/-- Under Mathlib's totalized `zpow` convention `0 ^ (-n) = 0` for `n > 0`, the bilateral
Z-transform of `causalGeom1D a` at `z = 0` equals `1`. -/
theorem zTransform1D_causalGeom1D_at_zero (a : ℂ) :
    zTransform1D (causalGeom1D a) 0 = 1 := by
  rw [zTransform1D_def]
  simp only [causalGeom1D_mul_zero_zpow, tsum_pi_single]

/-- Every causal geometric mode with `‖a‖ < 1` decays to `0` as `n → ∞`. -/
theorem tendsto_causalGeom1D_atTop_nhds_zero {a : ℂ} (ha : ‖a‖ < 1) :
    Tendsto (fun n : ℕ ↦ causalGeom1D a n) atTop (𝓝 0) := by
  simpa only [causalGeom1D_natCast] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha

/-- On nonnegative integers, the boundary mode `causalGeom1D (-1)` is `(-1 : ℂ) ^ n`. -/
theorem causalGeom1D_neg_one_natCast (n : ℕ) :
    causalGeom1D (-1) n = (-1 : ℂ) ^ n :=
  causalGeom1D_natCast (-1) n

/-- Every nonnegative term of the boundary mode `causalGeom1D (-1)` has unit modulus. -/
theorem norm_causalGeom1D_neg_one_natCast (n : ℕ) :
    ‖causalGeom1D (-1) n‖ = 1 := by
  simp [causalGeom1D_natCast]

/-- The alternating mode `causalGeom1D (-1)` does not converge to any limit `c : ℂ` as
`n → ∞`. -/
theorem not_tendsto_causalGeom1D_neg_one (c : ℂ) :
    ¬ Tendsto (fun n : ℕ ↦ causalGeom1D (-1) n) atTop (𝓝 c) := by
  intro h
  have h2 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have h21 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have heven : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 c) := by
    refine (h.comp h2).congr fun k ↦ ?_
    simp [causalGeom1D_natCast, pow_mul]
  have hodd : Tendsto (fun _ : ℕ ↦ (-1 : ℂ)) atTop (𝓝 c) := by
    refine (h.comp h21).congr fun k ↦ ?_
    simp [causalGeom1D_natCast, pow_add, pow_mul]
  have h1 : c = 1 := tendsto_nhds_unique heven tendsto_const_nhds
  have hm1 : c = -1 := tendsto_nhds_unique hodd tendsto_const_nhds
  norm_num [h1] at hm1

/-- The alternating mode `causalGeom1D (-1)` does not converge to `0` as `n → ∞`. -/
theorem not_tendsto_causalGeom1D_neg_one_nhds_zero :
    ¬ Tendsto (fun n : ℕ ↦ causalGeom1D (-1) n) atTop (𝓝 0) :=
  not_tendsto_causalGeom1D_neg_one 0

/-- For every nonzero `z : ℂ` in the closed unit disk `‖z‖ ≤ 1`, the boundary mode
`causalGeom1D (-1)` fails to be Z-transform summable at `z`. -/
theorem not_zTransform1DSummable_causalGeom1D_neg_one {z : ℂ} (hz : z ≠ 0) (hz_le : ‖z‖ ≤ 1) :
    ¬ zTransform1DSummable (causalGeom1D (-1)) z := by
  rw [zTransform1DSummable_causalGeom1D_iff (-1) hz]
  simpa using hz_le

/-- Concrete convergent witness inside the unit disk (`a = 1 / 2`, `z = 1`): `causalGeom1D (1 / 2)`
is Z-transform summable at `1` with transform value `2`, and decays to `0` as `n → ∞`. -/
theorem causalGeom1D_half_witness :
    zTransform1DSummable (causalGeom1D (1 / 2)) 1 ∧
      zTransform1D (causalGeom1D (1 / 2)) 1 = 2 ∧
      Tendsto (fun n : ℕ ↦ causalGeom1D (1 / 2) n) atTop (𝓝 0) := by
  have ha : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hz : (1 : ℝ) ≤ ‖(1 : ℂ)‖ := by norm_num
  refine ⟨zTransform1DSummable_causalGeom1D_of_norm_lt_one ha hz, ?_,
    tendsto_causalGeom1D_atTop_nhds_zero ha⟩
  rw [zTransform1D_causalGeom1D_of_norm_lt_one ha hz]
  norm_num

/-- Concrete boundary-oscillation witness (`a = -1`, `z = 1`): `causalGeom1D (-1)` is not
Z-transform summable at `1`, does not decay to `0`, and maintains unit modulus `‖·‖ = 1` for all
`n : ℕ`. -/
theorem causalGeom1D_neg_one_witness :
    ¬ zTransform1DSummable (causalGeom1D (-1)) 1 ∧
      ¬ Tendsto (fun n : ℕ ↦ causalGeom1D (-1) n) atTop (𝓝 0) ∧
      ∀ n : ℕ, ‖causalGeom1D (-1) n‖ = 1 :=
  ⟨not_zTransform1DSummable_causalGeom1D_neg_one one_ne_zero (by norm_num),
    not_tendsto_causalGeom1D_neg_one_nhds_zero,
    norm_causalGeom1D_neg_one_natCast⟩

/-- Concrete difference-equation witness: applying the two-point backward stencil
`Finsupp.single 0 1 - Finsupp.single (-1) (1 / 2)` to `causalGeom1D (1 / 2)` yields the unit
impulse `Pi.single 0 1`. -/
theorem causalGeom1D_half_difference_witness :
    stencilApply1D (Finsupp.single 0 (1 : ℂ) - Finsupp.single (-1) (1 / 2))
      (causalGeom1D (1 / 2)) = Pi.single 0 1 := by
  ext n
  have hsub :
      Finsupp.single (0 : ℤ) (1 : ℂ) - Finsupp.single (-1) (1 / 2) =
        Finsupp.single (0 : ℤ) (1 : ℂ) + Finsupp.single (-1) (-(1 / 2)) := by
    simp [sub_eq_add_neg]
  rw [hsub, stencilApply1D_add_coeff, Pi.add_apply, stencilApply1D_single, stencilApply1D_single]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hn1 : n + -1 < 0 := by omega
    simp [causalGeom1D_of_neg _ hn, causalGeom1D_of_neg _ hn1, Pi.single_eq_of_ne hn.ne]
  · simp [causalGeom1D_apply]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - 1)
    have hn_eq : n = ((k + 1 : ℕ) : ℤ) := by omega
    have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [hn_eq, add_zero, show ((k + 1 : ℕ) : ℤ) + -1 = (k : ℤ) by omega]
    simp only [one_mul, causalGeom1D_natCast, pow_succ', neg_mul, Pi.single_eq_of_ne hne]
    ring

end CausalGeometric1D

end Complex
