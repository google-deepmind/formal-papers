/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.UnitDiskStability
public import TauCeti.Algebra.Polynomial.Sturm.CauchyIndex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Complex Left Half-Plane Stability and the Hermite–Biehler Cauchy-Index Theorem

This module develops open left-half-plane stability (`Polynomial.IsLeftHalfPlaneStable`) and
complex open unit-disk stability (`Polynomial.IsComplexUnitDiskStable`) for univariate complex
polynomials, the degree-`n` Cayley–Möbius transform (`Polynomial.cayleyHalfPlaneTransform`),
imaginary-axis decomposition (`Polynomial.imagAxisRealPoly`, `Polynomial.imagAxisImagPoly`,
`Polynomial.bilharzMainPoly`, `Polynomial.bilharzAuxPoly`), and the bidirectional Hermite–Biehler
Cauchy-index characterization:

1. **Left half-plane and complex unit-disk stability (`Polynomial`)**:
   `Polynomial.IsLeftHalfPlaneStable`, `Polynomial.IsComplexUnitDiskStable`, algebraic closure
   properties (`@[simp, grind =]`), and bridge to `Polynomial.HasRootsInUnitDisk`.
2. **Cayley–Möbius polynomial transform**:
   `Polynomial.cayleyHalfPlaneTransform n f = ∑ k ≤ n, C (f.coeff k) * (X + 1)^k * (X - 1)^(n - k)`,
   preserving degree `n` when `f.natDegree ≤ n` and `f.eval 1 ≠ 0`, with leading coefficient
   `f.eval 1`, and establishing `f.IsComplexUnitDiskStable ↔ f.eval 1 ≠ 0 ∧
   (cayleyHalfPlaneTransform n f).IsLeftHalfPlaneStable`.
3. **Imaginary-axis splitting and Hermite–Biehler characterization**:
   `p.eval (I * w) = I ^ n * (aeval w B - I * aeval w C)` for `B = bilharzMainPoly n p` and
   `C = bilharzAuxPoly n p`, explicit parity formulas matching `(-1)^m g` / `(-1)^m h`, and
   the bidirectional Hermite–Biehler theorem `p.IsLeftHalfPlaneStable ↔ B.cauchyIndex C univ = n`
   for `p.natDegree = n` with positive real leading coefficient.

## Main declarations

* `Polynomial.IsLeftHalfPlaneStable`, `Polynomial.isLeftHalfPlaneStable_def`,
  `Polynomial.isLeftHalfPlaneStable_iff`, `Polynomial.isLeftHalfPlaneStable_iff_eval_ne_zero`.
* `Polynomial.IsComplexUnitDiskStable`, `Polynomial.isComplexUnitDiskStable_def`,
  `Polynomial.isComplexUnitDiskStable_iff`,
  `Polynomial.hasRootsInUnitDisk_iff_isComplexUnitDiskStable`.
* `Polynomial.cayleyHalfPlaneTransform`, `Polynomial.cayleyHalfPlaneTransform_def`,
  `Polynomial.eval_cayleyHalfPlaneTransform`,
  `Polynomial.isComplexUnitDiskStable_iff_cayleyHalfPlaneTransform`.
* `Polynomial.imagAxisRealPoly`, `Polynomial.imagAxisRealPoly_def`,
  `Polynomial.imagAxisImagPoly`, `Polynomial.imagAxisImagPoly_def`,
  `Polynomial.bilharzMainPoly`, `Polynomial.bilharzAuxPoly`,
  `Polynomial.bilharzPoly_even`, `Polynomial.bilharzPoly_odd`,
  `Polynomial.eval_I_mul_eq_bilharz`, `Polynomial.isLeftHalfPlaneStable_iff_cauchyIndex_eq`.

## References

* Pavel Khrapov, Nikita Volkov, *Comparative analysis of Jacobi and Gauss-Seidel iterative
  methods*, arXiv:2307.09809 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial Set SignType

namespace Polynomial

/-! ### 1. Complex Left Half-Plane Stability, Unit-Disk Stability, and Cayley Transform -/

section ComplexStability

/-- A univariate complex polynomial `p : ℂ[X]` is left-half-plane Hurwitz stable if `p ≠ 0`
and every root `z : ℂ` of `p` satisfies `z.re < 0`. -/
def IsLeftHalfPlaneStable (p : ℂ[X]) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, p.eval z = 0 → z.re < 0

/-- Definitional equality for `Polynomial.IsLeftHalfPlaneStable`. -/
theorem isLeftHalfPlaneStable_def (p : ℂ[X]) :
    p.IsLeftHalfPlaneStable = (p ≠ 0 ∧ ∀ z : ℂ, p.eval z = 0 → z.re < 0) := by rfl

/-- `p.IsLeftHalfPlaneStable` holds iff `p ≠ 0` and all roots lie in `{z : ℂ | z.re < 0}`. -/
@[grind =]
theorem isLeftHalfPlaneStable_iff {p : ℂ[X]} :
    p.IsLeftHalfPlaneStable ↔ p ≠ 0 ∧ ∀ z : ℂ, p.eval z = 0 → z.re < 0 := by rfl

/-- `p` is left-half-plane stable iff it has no zero in the closed right half-plane `0 ≤ z.re`. -/
theorem isLeftHalfPlaneStable_iff_eval_ne_zero {p : ℂ[X]} :
    p.IsLeftHalfPlaneStable ↔ ∀ z : ℂ, 0 ≤ z.re → p.eval z ≠ 0 := by
  refine ⟨fun ⟨_, h⟩ z hz h0 ↦ not_lt_of_ge hz (h z h0), fun h ↦ ⟨fun h0 ↦ ?_, fun z h0 ↦ ?_⟩⟩
  · exact h 0 (by simp) (by simp [h0])
  · by_contra hle; push Not at hle; exact h z hle h0

/-- A left-half-plane stable polynomial is nonzero. -/
theorem IsLeftHalfPlaneStable.ne_zero {p : ℂ[X]} (hp : p.IsLeftHalfPlaneStable) : p ≠ 0 := by
  exact hp.1

/-- Every root of a left-half-plane stable polynomial has strictly negative real part. -/
theorem IsLeftHalfPlaneStable.re_lt_zero {p : ℂ[X]} (hp : p.IsLeftHalfPlaneStable) {z : ℂ}
    (hz : p.eval z = 0) : z.re < 0 := by exact hp.2 z hz

@[simp] theorem not_isLeftHalfPlaneStable_zero : ¬ (0 : ℂ[X]).IsLeftHalfPlaneStable := by
  intro h; exact h.ne_zero rfl

@[simp, grind =] theorem isLeftHalfPlaneStable_C_iff {c : ℂ} :
    (C c).IsLeftHalfPlaneStable ↔ c ≠ 0 := by
  rw [isLeftHalfPlaneStable_iff_eval_ne_zero]
  exact ⟨fun h hc ↦ h 0 (by simp) (by simp [hc]), fun hc _ _ ↦ by simpa using hc⟩

@[simp] theorem isLeftHalfPlaneStable_one : (1 : ℂ[X]).IsLeftHalfPlaneStable := by
  simpa using isLeftHalfPlaneStable_C_iff.mpr one_ne_zero

@[simp, grind =] theorem isLeftHalfPlaneStable_X_sub_C_iff {w : ℂ} :
    (X - C w).IsLeftHalfPlaneStable ↔ w.re < 0 := by
  rw [isLeftHalfPlaneStable_iff_eval_ne_zero]
  refine ⟨fun h ↦ ?_, fun hw z hz heq ↦ ?_⟩
  · by_contra hle; push Not at hle; exact h w hle (by simp)
  · have hzw : z = w := sub_eq_zero.mp (by simpa using heq)
    rw [hzw] at hz; exact not_lt_of_ge hz hw

@[simp, grind =] theorem isLeftHalfPlaneStable_mul_iff {p q : ℂ[X]} :
    (p * q).IsLeftHalfPlaneStable ↔ p.IsLeftHalfPlaneStable ∧ q.IsLeftHalfPlaneStable := by
  simp_rw [isLeftHalfPlaneStable_iff_eval_ne_zero, eval_mul, mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨fun z hz ↦ (h z hz).1, fun z hz ↦ (h z hz).2⟩,
    fun ⟨hp, hq⟩ z hz ↦ ⟨hp z hz, hq z hz⟩⟩

/-- Scaling a complex polynomial by a nonzero constant preserves left-half-plane stability. -/
theorem isLeftHalfPlaneStable_C_mul_iff {c : ℂ} (hc : c ≠ 0) (p : ℂ[X]) :
    (C c * p).IsLeftHalfPlaneStable ↔ p.IsLeftHalfPlaneStable := by
  rw [isLeftHalfPlaneStable_mul_iff, isLeftHalfPlaneStable_C_iff, and_iff_right hc]

/-- Complexification of a real polynomial is left-half-plane stable iff `p ≠ 0` and every complex
root `z` of `p` has `z.re < 0`. -/
theorem isLeftHalfPlaneStable_map_iff (p : ℝ[X]) :
    (p.map (algebraMap ℝ ℂ)).IsLeftHalfPlaneStable ↔
      p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → z.re < 0 := by
  rw [isLeftHalfPlaneStable_iff]
  simp only [Polynomial.eval_map_algebraMap, Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective]

/-- A univariate complex polynomial `f : ℂ[X]` is open unit-disk stable if `f ≠ 0` and every
complex root `z` of `f` satisfies `‖z‖ < 1`. -/
def IsComplexUnitDiskStable (f : ℂ[X]) : Prop :=
  f ≠ 0 ∧ ∀ z : ℂ, f.eval z = 0 → ‖z‖ < 1

/-- Definitional equality for `Polynomial.IsComplexUnitDiskStable`. -/
theorem isComplexUnitDiskStable_def (f : ℂ[X]) :
    f.IsComplexUnitDiskStable = (f ≠ 0 ∧ ∀ z : ℂ, f.eval z = 0 → ‖z‖ < 1) := by rfl

/-- `f.IsComplexUnitDiskStable` holds iff `f ≠ 0` and all complex roots satisfy `‖z‖ < 1`. -/
@[grind =]
theorem isComplexUnitDiskStable_iff {f : ℂ[X]} :
    f.IsComplexUnitDiskStable ↔ f ≠ 0 ∧ ∀ z : ℂ, f.eval z = 0 → ‖z‖ < 1 := by rfl

/-- A unit-disk stable complex polynomial is nonzero. -/
theorem IsComplexUnitDiskStable.ne_zero {f : ℂ[X]} (hf : f.IsComplexUnitDiskStable) : f ≠ 0 := by
  exact hf.1

/-- Every root of a unit-disk stable complex polynomial satisfies `‖z‖ < 1`. -/
theorem IsComplexUnitDiskStable.norm_lt_one {f : ℂ[X]} (hf : f.IsComplexUnitDiskStable) {z : ℂ}
    (hz : f.eval z = 0) : ‖z‖ < 1 := by exact hf.2 z hz

/-- Every unit-disk stable complex polynomial does not vanish at `1`. -/
theorem IsComplexUnitDiskStable.eval_one_ne_zero {f : ℂ[X]} (hf : f.IsComplexUnitDiskStable) :
    f.eval 1 ≠ 0 := by intro h1; have hlt := hf.norm_lt_one h1; simp at hlt

@[simp] theorem not_isComplexUnitDiskStable_zero : ¬ (0 : ℂ[X]).IsComplexUnitDiskStable := by
  intro h; exact h.ne_zero rfl

@[simp, grind =] theorem isComplexUnitDiskStable_C_iff {c : ℂ} :
    (C c).IsComplexUnitDiskStable ↔ c ≠ 0 := by
  refine ⟨fun h hc ↦ h.ne_zero (by simp [hc]), fun hc ↦ ⟨C_ne_zero.mpr hc, fun z hz ↦ ?_⟩⟩
  simp only [eval_C] at hz; exact absurd hz hc

@[simp, grind =] theorem isComplexUnitDiskStable_mul_iff {f g : ℂ[X]} :
    (f * g).IsComplexUnitDiskStable ↔ f.IsComplexUnitDiskStable ∧ g.IsComplexUnitDiskStable := by
  simp only [isComplexUnitDiskStable_iff, mul_ne_zero_iff, eval_mul, mul_eq_zero]
  exact ⟨fun ⟨⟨hf, hg⟩, h⟩ ↦ ⟨⟨hf, fun z hz ↦ h z (Or.inl hz)⟩,
      ⟨hg, fun z hz ↦ h z (Or.inr hz)⟩⟩,
    fun ⟨⟨hf, h1⟩, ⟨hg, h2⟩⟩ ↦ ⟨⟨hf, hg⟩, fun z hz ↦ hz.elim (h1 z) (h2 z)⟩⟩

/-- Bridge between `Polynomial.HasRootsInUnitDisk` for `p : ℝ[X]` and
`Polynomial.IsComplexUnitDiskStable` for its complexification `p.map (algebraMap ℝ ℂ)`. -/
theorem hasRootsInUnitDisk_iff_isComplexUnitDiskStable (p : ℝ[X]) :
    p.HasRootsInUnitDisk ↔ (p.map (algebraMap ℝ ℂ)).IsComplexUnitDiskStable := by
  rw [hasRootsInUnitDisk_iff, isComplexUnitDiskStable_iff]
  simp only [Polynomial.eval_map_algebraMap, Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective]
  refine ⟨fun h ↦ ⟨fun h0 ↦ ?_, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hlt := h 1 (by simp [h0])
  simp at hlt

/-- Degree-`n` Cayley–Möbius transform of `f : ℂ[X]`, sending
`∑ k ≤ n, a_k λ^k` to `∑ k ≤ n, a_k (X + 1)^k (X - 1)^(n - k)`. -/
noncomputable def cayleyHalfPlaneTransform (n : ℕ) (f : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (f.coeff k) * (X + 1) ^ k * (X - 1) ^ (n - k)

/-- Definitional formula for `Polynomial.cayleyHalfPlaneTransform`. -/
theorem cayleyHalfPlaneTransform_def (n : ℕ) (f : ℂ[X]) :
    cayleyHalfPlaneTransform n f =
      ∑ k ∈ Finset.range (n + 1), C (f.coeff k) * (X + 1) ^ k * (X - 1) ^ (n - k) := by rfl

@[simp, grind =] theorem cayleyHalfPlaneTransform_zero_right (n : ℕ) :
    cayleyHalfPlaneTransform n 0 = 0 := by simp [cayleyHalfPlaneTransform_def]

@[simp, grind =] theorem cayleyHalfPlaneTransform_zero_left (f : ℂ[X]) :
    cayleyHalfPlaneTransform 0 f = C (f.coeff 0) := by simp [cayleyHalfPlaneTransform_def]

private lemma coeff_X_add_one_pow_mul_X_sub_one_pow (k m : ℕ) :
    ((X + 1 : ℂ[X]) ^ k * (X - 1) ^ m).natDegree ≤ k + m ∧
      ((X + 1 : ℂ[X]) ^ k * (X - 1) ^ m).coeff (k + m) = 1 := by
  have hm1 : ((X + 1 : ℂ[X]) ^ k).Monic := (monic_X_add_C (1 : ℂ)).pow k
  have hm2 : ((X - 1 : ℂ[X]) ^ m).Monic := (monic_X_sub_C (1 : ℂ)).pow m
  have hprod : ((X + 1 : ℂ[X]) ^ k * (X - 1) ^ m).Monic := hm1.mul hm2
  have hd1 : (X + 1 : ℂ[X]).natDegree = 1 := by rw [← C_1]; exact natDegree_X_add_C 1
  have hd2 : (X - 1 : ℂ[X]).natDegree = 1 := by rw [← C_1]; exact natDegree_X_sub_C 1
  have hdeg : ((X + 1 : ℂ[X]) ^ k * (X - 1) ^ m).natDegree = k + m := by
    rw [natDegree_mul hm1.ne_zero hm2.ne_zero, natDegree_pow, natDegree_pow,
      hd1, hd2, mul_one, mul_one]
  exact ⟨hdeg.le, hdeg ▸ hprod.leadingCoeff⟩

/-- Degree bound `(cayleyHalfPlaneTransform n f).natDegree ≤ n` for every `f : ℂ[X]`. -/
theorem natDegree_cayleyHalfPlaneTransform_le (n : ℕ) (f : ℂ[X]) :
    (cayleyHalfPlaneTransform n f).natDegree ≤ n := by
  rw [cayleyHalfPlaneTransform_def]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_assoc]
  refine (natDegree_C_mul_le (f.coeff k) _).trans ?_
  have hle := (coeff_X_add_one_pow_mul_X_sub_one_pow k (n - k)).1
  omega

/-- The `n`-th coefficient of `cayleyHalfPlaneTransform n f` equals `f.eval 1` when
`f.natDegree ≤ n`. -/
theorem coeff_cayleyHalfPlaneTransform_self {n : ℕ} {f : ℂ[X]} (hf : f.natDegree ≤ n) :
    (cayleyHalfPlaneTransform n f).coeff n = f.eval 1 := by
  rw [cayleyHalfPlaneTransform_def, finsetSum_coeff]
  have hsum : (∑ k ∈ Finset.range (n + 1),
      (C (f.coeff k) * (X + 1) ^ k * (X - 1) ^ (n - k)).coeff n) =
      ∑ k ∈ Finset.range (n + 1), f.coeff k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, coeff_C_mul]
    have hc := (coeff_X_add_one_pow_mul_X_sub_one_pow k (n - k)).2
    rw [show k + (n - k) = n by omega] at hc
    rw [hc, mul_one]
  rw [hsum, eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  simp

/-- When `f.natDegree ≤ n` and `f.eval 1 ≠ 0`, `cayleyHalfPlaneTransform n f` has exact degree `n`
and leading coefficient `f.eval 1`. -/
theorem natDegree_cayleyHalfPlaneTransform_eq {n : ℕ} {f : ℂ[X]} (hf : f.natDegree ≤ n)
    (h1 : f.eval 1 ≠ 0) :
    (cayleyHalfPlaneTransform n f).natDegree = n ∧
      (cayleyHalfPlaneTransform n f).leadingCoeff = f.eval 1 := by
  have hcn : (cayleyHalfPlaneTransform n f).coeff n ≠ 0 := by
    rw [coeff_cayleyHalfPlaneTransform_self hf]; exact h1
  have hdeg : (cayleyHalfPlaneTransform n f).natDegree = n :=
    le_antisymm (natDegree_cayleyHalfPlaneTransform_le n f) (le_natDegree_of_ne_zero hcn)
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg, coeff_cayleyHalfPlaneTransform_self hf]

/-- Evaluation of `cayleyHalfPlaneTransform n f` at `1` equals `f.coeff n * 2 ^ n`. -/
@[simp, grind =] theorem eval_cayleyHalfPlaneTransform_one (n : ℕ) (f : ℂ[X]) :
    (cayleyHalfPlaneTransform n f).eval 1 = f.coeff n * 2 ^ n := by
  rw [cayleyHalfPlaneTransform_def, eval_finsetSum, Finset.sum_eq_single n]
  · simp [show (1 + 1 : ℂ) = 2 by norm_num]
  · intro k hk hne
    have hkn : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne
    have hpos : n - k ≠ 0 := by omega
    simp [zero_pow hpos]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- For `f.natDegree ≤ n` and `w ≠ 1`,
`(cayleyHalfPlaneTransform n f).eval w = (w - 1) ^ n * f.eval ((w + 1) / (w - 1))`. -/
theorem eval_cayleyHalfPlaneTransform {n : ℕ} {f : ℂ[X]} (hf : f.natDegree ≤ n) {w : ℂ}
    (hw : w ≠ 1) :
    (cayleyHalfPlaneTransform n f).eval w = (w - 1) ^ n * f.eval ((w + 1) / (w - 1)) := by
  have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  rw [cayleyHalfPlaneTransform_def, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hf),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_X, eval_one, div_pow]
  have hpow : (w - 1) ^ n = (w - 1) ^ k * (w - 1) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  rw [hpow]
  field_simp [pow_ne_zero k hsub, pow_ne_zero (n - k) hsub]

/-- **Cayley–Möbius unit-disk equivalence**: a polynomial `f : ℂ[X]` of degree `n` has all roots in
the open unit disk if and only if `f.eval 1 ≠ 0` and its degree-`n` Cayley–Möbius transform
`cayleyHalfPlaneTransform n f` is left-half-plane stable. -/
theorem isComplexUnitDiskStable_iff_cayleyHalfPlaneTransform {n : ℕ} {f : ℂ[X]}
    (hdeg : f.natDegree = n) :
    f.IsComplexUnitDiskStable ↔
      f.eval 1 ≠ 0 ∧ (cayleyHalfPlaneTransform n f).IsLeftHalfPlaneStable := by
  constructor
  · intro hf
    have h1 : f.eval 1 ≠ 0 := hf.eval_one_ne_zero
    refine ⟨h1, ?_⟩
    have hqne : cayleyHalfPlaneTransform n f ≠ 0 := by
      intro h0
      have hc := (natDegree_cayleyHalfPlaneTransform_eq hdeg.le h1).2
      rw [h0, leadingCoeff_zero] at hc
      exact h1 hc.symm
    refine ⟨hqne, fun w hw ↦ ?_⟩
    have hw1 : w ≠ 1 := by
      intro hweq; subst hweq
      rw [eval_cayleyHalfPlaneTransform_one, ← hdeg, ← Polynomial.leadingCoeff, mul_eq_zero] at hw
      exact hf.ne_zero (leadingCoeff_eq_zero.mp
        (hw.resolve_right (pow_ne_zero f.natDegree (by norm_num))))
    rw [eval_cayleyHalfPlaneTransform hdeg.le hw1, mul_eq_zero] at hw
    have hfz : f.eval ((w + 1) / (w - 1)) = 0 :=
      hw.resolve_left (pow_ne_zero n (sub_ne_zero.mpr hw1))
    exact (norm_cayley_lt_one_iff hw1).mp (hf.norm_lt_one hfz)
  · rintro ⟨h1, hq⟩
    have hf0 : f ≠ 0 := fun h0 ↦ h1 (by simp [h0])
    refine ⟨hf0, fun z hz ↦ ?_⟩
    have hz1 : z ≠ 1 := fun hzeq ↦ h1 (hzeq ▸ hz)
    let w : ℂ := (z + 1) / (z - 1)
    have hw1 : w ≠ 1 := cayley_ne_one hz1
    have hqw : (cayleyHalfPlaneTransform n f).eval w = 0 := by
      rw [eval_cayleyHalfPlaneTransform hdeg.le hw1, cayley_involutive hz1, hz, mul_zero]
    exact (re_cayley_neg_iff hz1).mp (hq.re_lt_zero hqw)

end ComplexStability

/-! ### 2. Imaginary-Axis Decomposition and Parity Conventions -/

section ImagAxisDecomposition

/-- Real part `g(ω)` of `p(i * ω)` along the imaginary axis `z = i * ω`, `ω ∈ ℝ`. -/
noncomputable def imagAxisRealPoly (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * Complex.I ^ k).re * X ^ k

/-- Imaginary part `h(ω)` of `p(i * ω)` along the imaginary axis `z = i * ω`, `ω ∈ ℝ`. -/
noncomputable def imagAxisImagPoly (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * Complex.I ^ k).im * X ^ k

/-- Definitional formula for `Polynomial.imagAxisRealPoly`. -/
theorem imagAxisRealPoly_def (p : ℂ[X]) :
    imagAxisRealPoly p =
      ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * Complex.I ^ k).re * X ^ k := by rfl

/-- Definitional formula for `Polynomial.imagAxisImagPoly`. -/
theorem imagAxisImagPoly_def (p : ℂ[X]) :
    imagAxisImagPoly p =
      ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * Complex.I ^ k).im * X ^ k := by rfl

@[simp, grind =] theorem imagAxisRealPoly_zero : imagAxisRealPoly 0 = 0 := by
  simp [imagAxisRealPoly]

@[simp, grind =] theorem imagAxisImagPoly_zero : imagAxisImagPoly 0 = 0 := by
  simp [imagAxisImagPoly]

private lemma coeff_sum_C_mul_X_pow (m : ℕ) (c : ℕ → ℝ) (j : ℕ) :
    (∑ k ∈ Finset.range m, C (c k) * X ^ k).coeff j = if j < m then c j else 0 := by
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with hjm
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne; exact ite_eq_right (fun h ↦ hne h.symm)
    · intro hnot; exact absurd (Finset.mem_range.mpr hjm) hnot
  · exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun hkj ↦ by
      subst hkj; exact hjm (Finset.mem_range.mp hk)

@[simp, grind =] theorem coeff_imagAxisRealPoly (p : ℂ[X]) (j : ℕ) :
    (imagAxisRealPoly p).coeff j = (p.coeff j * Complex.I ^ j).re := by
  rw [imagAxisRealPoly, coeff_sum_C_mul_X_pow]
  split_ifs with hj
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, Complex.zero_re]

@[simp, grind =] theorem coeff_imagAxisImagPoly (p : ℂ[X]) (j : ℕ) :
    (imagAxisImagPoly p).coeff j = (p.coeff j * Complex.I ^ j).im := by
  rw [imagAxisImagPoly, coeff_sum_C_mul_X_pow]
  split_ifs with hj
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, Complex.zero_im]

/-- Real Bilharz polynomial `B(ω) = Re((-i)^n p(iω))` of formal degree `n`. -/
noncomputable def bilharzMainPoly (n : ℕ) (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((-Complex.I) ^ n * (p.coeff k * Complex.I ^ k)).re * X ^ k

/-- Auxiliary Bilharz polynomial `C(ω) = -Im((-i)^n p(iω))` of formal degree `≤ n - 1`. -/
noncomputable def bilharzAuxPoly (n : ℕ) (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (-((-Complex.I) ^ n * (p.coeff k * Complex.I ^ k)).im) * X ^ k

/-- Definitional formula for `Polynomial.bilharzMainPoly`. -/
theorem bilharzMainPoly_def (n : ℕ) (p : ℂ[X]) :
    bilharzMainPoly n p =
      ∑ k ∈ Finset.range (n + 1),
        C ((-Complex.I) ^ n * (p.coeff k * Complex.I ^ k)).re * X ^ k := by rfl

/-- Definitional formula for `Polynomial.bilharzAuxPoly`. -/
theorem bilharzAuxPoly_def (n : ℕ) (p : ℂ[X]) :
    bilharzAuxPoly n p =
      ∑ k ∈ Finset.range (n + 1),
        C (-((-Complex.I) ^ n * (p.coeff k * Complex.I ^ k)).im) * X ^ k := by rfl

@[simp, grind =] theorem bilharzMainPoly_zero_right (n : ℕ) : bilharzMainPoly n 0 = 0 := by
  simp [bilharzMainPoly_def]

@[simp, grind =] theorem bilharzAuxPoly_zero_right (n : ℕ) : bilharzAuxPoly n 0 = 0 := by
  simp [bilharzAuxPoly_def]

@[simp, grind =] theorem coeff_bilharzMainPoly (n : ℕ) (p : ℂ[X]) (j : ℕ) :
    (bilharzMainPoly n p).coeff j =
      if j ≤ n then ((-Complex.I) ^ n * (p.coeff j * Complex.I ^ j)).re else 0 := by
  rw [bilharzMainPoly_def, coeff_sum_C_mul_X_pow]
  simp

@[simp, grind =] theorem coeff_bilharzAuxPoly (n : ℕ) (p : ℂ[X]) (j : ℕ) :
    (bilharzAuxPoly n p).coeff j =
      if j ≤ n then -((-Complex.I) ^ n * (p.coeff j * Complex.I ^ j)).im else 0 := by
  rw [bilharzAuxPoly_def, coeff_sum_C_mul_X_pow]
  simp

/-- Degree upper bound `(bilharzMainPoly n p).natDegree ≤ n`. -/
theorem natDegree_bilharzMainPoly_le (n : ℕ) (p : ℂ[X]) :
    (bilharzMainPoly n p).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦ by
    rw [coeff_bilharzMainPoly, ite_eq_right (by omega)]

/-- Degree upper bound `(bilharzAuxPoly n p).natDegree ≤ n`. -/
theorem natDegree_bilharzAuxPoly_le (n : ℕ) (p : ℂ[X]) :
    (bilharzAuxPoly n p).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦ by
    rw [coeff_bilharzAuxPoly, ite_eq_right (by omega)]

/-- For `p` with real `n`-th coefficient `(p.coeff n).im = 0`, the `n`-th coefficient of
`bilharzAuxPoly n p` vanishes, so `(bilharzAuxPoly n p).natDegree ≤ n - 1`. -/
theorem natDegree_bilharzAuxPoly_le_sub_one {n : ℕ} {p : ℂ[X]} (him : (p.coeff n).im = 0) :
    (bilharzAuxPoly n p).natDegree ≤ n - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  rw [coeff_bilharzAuxPoly]
  split_ifs with hjn
  · have hje : j = n := by omega
    subst hje
    have hid : (-Complex.I) ^ j * (p.coeff j * Complex.I ^ j) = p.coeff j := by
      rw [mul_left_comm, ← mul_pow, show (-Complex.I * Complex.I : ℂ) = 1 by simp,
        one_pow, mul_one]
    rw [hid, him, neg_zero]
  · rfl

/-- When `p.natDegree = n` and `0 < p.leadingCoeff.re`, `(bilharzMainPoly n p).natDegree = n`
and `(bilharzMainPoly n p).leadingCoeff = p.leadingCoeff.re`. -/
theorem natDegree_bilharzMainPoly_eq {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree = n)
    (hre : 0 < p.leadingCoeff.re) :
    (bilharzMainPoly n p).natDegree = n ∧
      (bilharzMainPoly n p).leadingCoeff = p.leadingCoeff.re := by
  have hid : (-Complex.I) ^ n * (p.coeff n * Complex.I ^ n) = p.coeff n := by
    rw [mul_left_comm, ← mul_pow, show (-Complex.I * Complex.I : ℂ) = 1 by simp,
      one_pow, mul_one]
  have hcn : (bilharzMainPoly n p).coeff n = p.leadingCoeff.re := by
    simp only [coeff_bilharzMainPoly, le_rfl, ↓reduceIte, hid, leadingCoeff, hdeg]
  have hne : (bilharzMainPoly n p).coeff n ≠ 0 := by rw [hcn]; exact hre.ne'
  have hnd : (bilharzMainPoly n p).natDegree = n :=
    le_antisymm (natDegree_bilharzMainPoly_le n p) (le_natDegree_of_ne_zero hne)
  exact ⟨hnd, by rw [leadingCoeff, hnd, hcn]⟩

/-- Even-degree parity identification (`n = 2 * m`): `bilharzMainPoly (2 * m) p =
(-1)^m • imagAxisRealPoly p` and `bilharzAuxPoly (2 * m) p = -((-1)^m • imagAxisImagPoly p)`. -/
theorem bilharzPoly_even {m : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ 2 * m) :
    bilharzMainPoly (2 * m) p = (-1 : ℝ) ^ m • imagAxisRealPoly p ∧
      bilharzAuxPoly (2 * m) p = -((-1 : ℝ) ^ m • imagAxisImagPoly p) := by
  have hpow : (-Complex.I) ^ (2 * m) = ((((-1 : ℝ) ^ m : ℝ) : ℂ)) := by
    rw [pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp [Complex.I_sq]]; push_cast; rfl
  constructor <;> ext j <;> simp only [coeff_bilharzMainPoly, coeff_bilharzAuxPoly,
    AddMonoidAlgebra.coeff_smul_apply, coeff_neg, coeff_imagAxisRealPoly, coeff_imagAxisImagPoly,
    smul_eq_mul, hpow, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  · split_ifs with hjm
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, Complex.zero_re, mul_zero]
  · split_ifs with hjm
    · ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, Complex.zero_im, mul_zero, neg_zero]

/-- Odd-degree parity identification (`n = 2 * m + 1`): `bilharzMainPoly (2 * m + 1) p =
(-1)^m • imagAxisImagPoly p` and `bilharzAuxPoly (2 * m + 1) p =
(-1)^m • imagAxisRealPoly p`. -/
theorem bilharzPoly_odd {m : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ 2 * m + 1) :
    bilharzMainPoly (2 * m + 1) p = (-1 : ℝ) ^ m • imagAxisImagPoly p ∧
      bilharzAuxPoly (2 * m + 1) p = (-1 : ℝ) ^ m • imagAxisRealPoly p := by
  have hpow : (-Complex.I) ^ (2 * m + 1) = ((((-1 : ℝ) ^ m : ℝ) : ℂ)) * (-Complex.I) := by
    rw [pow_succ, pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp [Complex.I_sq]]; push_cast; rfl
  have hre_negI (z : ℂ) : (-Complex.I * z).re = z.im := by simp
  have him_negI (z : ℂ) : (-Complex.I * z).im = -z.re := by simp
  constructor <;> ext j <;> simp only [coeff_bilharzMainPoly, coeff_bilharzAuxPoly,
    AddMonoidAlgebra.coeff_smul_apply, coeff_imagAxisRealPoly, coeff_imagAxisImagPoly, smul_eq_mul,
    hpow, mul_assoc, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  · split_ifs with hjm
    · rw [hre_negI]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, Complex.zero_im, mul_zero]
  · split_ifs with hjm
    · rw [him_negI]; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, Complex.zero_re, mul_zero]

/-- **Fundamental imaginary-axis identity**: for `p.natDegree ≤ n` and every `w : ℂ`,
`p.eval (I * w) = I ^ n * (aeval w (bilharzMainPoly n p) - I * aeval w (bilharzAuxPoly n p))`. -/
theorem eval_I_mul_eq_bilharz {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ n) (w : ℂ) :
    p.eval (Complex.I * w) =
      Complex.I ^ n *
        (aeval w (bilharzMainPoly n p) - Complex.I * aeval w (bilharzAuxPoly n p)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Nat.succ_eq_add_one,
    bilharzMainPoly_def, bilharzAuxPoly_def, map_sum, map_sum,
    Finset.mul_sum (a := Complex.I), ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoe (x : ℝ) : (algebraMap ℝ ℂ) x = (x : ℂ) := rfl
  simp only [map_mul, map_pow, aeval_C, aeval_X, hcoe]
  set z : ℂ := (-Complex.I) ^ n * (p.coeff k * Complex.I ^ k)
  have hre_im : (z.re : ℂ) - Complex.I * ((-z.im : ℝ) : ℂ) = z := by
    apply Complex.ext <;> simp
  have hcancel : Complex.I ^ n * (-Complex.I) ^ n = 1 := by
    rw [← mul_pow, show (Complex.I * -Complex.I : ℂ) = 1 by simp, one_pow]
  calc p.coeff k * (Complex.I * w) ^ k
      = (p.coeff k * Complex.I ^ k) * w ^ k := by rw [mul_pow]; ring
    _ = Complex.I ^ n * z * w ^ k := by
        dsimp [z]; rw [← mul_assoc (Complex.I ^ n), hcancel, one_mul]
    _ = Complex.I ^ n * (((z.re : ℂ) - Complex.I * ((-z.im : ℝ) : ℂ)) * w ^ k) := by
        rw [hre_im, mul_assoc]
    _ = Complex.I ^ n * ((z.re : ℂ) * w ^ k - Complex.I * (((-z.im : ℝ) : ℂ) * w ^ k)) := by
        ring

/-- Specialization of `Polynomial.eval_I_mul_eq_bilharz` to `ω : ℝ`. -/
theorem eval_I_mul_ofReal_eq_bilharz {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ n) (ω : ℝ) :
    p.eval (Complex.I * ω) =
      Complex.I ^ n *
        (((Polynomial.eval ω (bilharzMainPoly n p) : ℝ) : ℂ) -
          Complex.I * ((Polynomial.eval ω (bilharzAuxPoly n p) : ℝ) : ℂ)) := by
  have hev (Q : ℝ[X]) : aeval (ω : ℂ) Q = ((Polynomial.eval ω Q : ℝ) : ℂ) := by
    change aeval (algebraMap ℝ ℂ ω) Q = algebraMap ℝ ℂ (Polynomial.eval ω Q)
    rw [aeval_algebraMap_apply, aeval_def, Algebra.algebraMap_self, eval₂_id]
  have h := eval_I_mul_eq_bilharz hdeg (ω : ℂ)
  rwa [hev, hev] at h

end ImagAxisDecomposition

/-! ### 3. Hermite–Biehler Cauchy-Index Characterization -/

section HermiteBiehler

private lemma prod_mul_factor_bilharz {n : ℕ} (z₀ : ℂ) {q : ℂ[X]} (hq : q.natDegree ≤ n) :
    bilharzMainPoly (n + 1) ((X - C z₀) * q) =
      (X - C z₀.im) * bilharzMainPoly n q - C (-z₀.re) * bilharzAuxPoly n q ∧
    bilharzAuxPoly (n + 1) ((X - C z₀) * q) =
      (X - C z₀.im) * bilharzAuxPoly n q + C (-z₀.re) * bilharzMainPoly n q := by
  have hpdeg : ((X - C z₀) * q).natDegree ≤ n + 1 :=
    natDegree_mul_le.trans (by have := natDegree_X_sub_C z₀; omega)
  have hpt (ω : ℝ) :
      ((Polynomial.eval ω (bilharzMainPoly (n + 1) ((X - C z₀) * q)) : ℝ) : ℂ) -
        Complex.I * ((Polynomial.eval ω (bilharzAuxPoly (n + 1) ((X - C z₀) * q)) : ℝ) : ℂ) =
      ((((X - C z₀.im) * bilharzMainPoly n q -
          C (-z₀.re) * bilharzAuxPoly n q).eval ω : ℝ) : ℂ) -
        Complex.I * ((((X - C z₀.im) * bilharzAuxPoly n q +
          C (-z₀.re) * bilharzMainPoly n q).eval ω : ℝ) : ℂ) := by
    let b1 : ℝ := (bilharzMainPoly n q).eval ω
    let c1 : ℝ := (bilharzAuxPoly n q).eval ω
    have hR1 : ((X - C z₀.im) * bilharzMainPoly n q - C (-z₀.re) * bilharzAuxPoly n q).eval ω =
        (ω - z₀.im) * b1 - (-z₀.re) * c1 := by simp [b1, c1]
    have hR2 : ((X - C z₀.im) * bilharzAuxPoly n q + C (-z₀.re) * bilharzMainPoly n q).eval ω =
        (ω - z₀.im) * c1 + (-z₀.re) * b1 := by simp [b1, c1]
    rw [hR1, hR2]
    have hI : Complex.I ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) Complex.I_ne_zero
    apply mul_left_cancel₀ hI
    rw [← eval_I_mul_ofReal_eq_bilharz hpdeg ω, eval_mul, eval_sub, eval_X, eval_C,
      eval_I_mul_ofReal_eq_bilharz hq ω, pow_succ']
    have hsplit : Complex.I * (ω : ℂ) - z₀ =
        Complex.I * ((ω : ℂ) - (z₀.im : ℂ) - Complex.I * ((-z₀.re : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp
    rw [hsplit]
    have hrew : Complex.I * ((ω : ℂ) - (z₀.im : ℂ) - Complex.I * ((-z₀.re : ℝ) : ℂ)) *
        (Complex.I ^ n * ((b1 : ℂ) - Complex.I * (c1 : ℂ))) =
      Complex.I * Complex.I ^ n * ((↑((ω - z₀.im) * b1 - (-z₀.re) * c1) : ℂ) -
        Complex.I * (↑((ω - z₀.im) * c1 + (-z₀.re) * b1) : ℂ)) := by
      apply Complex.ext <;> simp <;> ring
    exact hrew
  constructor <;> apply Polynomial.funext <;> intro ω <;> have h := hpt ω
  · have hre := congrArg Complex.re h
    simpa [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im] using hre
  · have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at him
    linarith

private lemma derivative_prod_sign_at_sorted {n : ℕ} (b₀ : ℝ) (hb₀ : 0 < b₀) {r : Fin n → ℝ}
    (hr : StrictMono r) (B : ℝ[X]) (hB : B = C b₀ * ∏ j : Fin n, (X - C (r j))) (i : Fin n) :
    0 < (-1 : ℝ) ^ (n - 1 - (i : ℕ)) * B.derivative.eval (r i) := by
  rw [hB, derivative_C_mul, eval_mul, eval_C, derivative_prod_finset, eval_finsetSum]
  have hsum : (∑ j ∈ Finset.univ,
      ((∏ k ∈ Finset.univ.erase j, (X - C (r k))) * (X - C (r j)).derivative).eval (r i)) =
      ∏ k ∈ Finset.univ.erase i, (r i - r k) := by
    rw [Finset.sum_eq_single i]
    · simp [eval_prod]
    · intro j _ hji
      simp only [derivative_X_sub_C, mul_one, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (sub_self _)
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum]
  have herase : Finset.univ.erase i =
      (Finset.univ.filter fun k : Fin n ↦ k < i) ∪
        (Finset.univ.filter fun k : Fin n ↦ i < k) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ k < i)
      (Finset.univ.filter fun k : Fin n ↦ i < k) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  rw [herase, Finset.prod_union hdisj]
  have hcard : (Finset.univ.filter fun k : Fin n ↦ i < k).card = n - 1 - (i : ℕ) := by
    have hbij : Finset.univ.filter (fun k : Fin n ↦ i < k) = Finset.Ioi i := by ext k; simp
    rw [hbij, Fin.card_Ioi]
  have hprod_lt : 0 < ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), (r i - r k) :=
    Finset.prod_pos fun k hk ↦ sub_pos.mpr (hr (Finset.mem_filter.mp hk).2)
  have hprod_gt : 0 < (-1 : ℝ) ^ (n - 1 - (i : ℕ)) *
      ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k), (r i - r k) := by
    rw [← hcard, ← Finset.prod_const (b := (-1 : ℝ)), ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun k hk ↦ ?_
    have hik : i < k := (Finset.mem_filter.mp hk).2
    linarith [hr hik]
  have halg : (-1 : ℝ) ^ (n - 1 - (i : ℕ)) *
      (b₀ * ((∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), (r i - r k)) *
        ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k), (r i - r k))) =
      b₀ * (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), (r i - r k)) *
        ((-1 : ℝ) ^ (n - 1 - (i : ℕ)) *
          ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k), (r i - r k)) := by ring
  rw [halg]
  exact mul_pos (mul_pos hb₀ hprod_lt) hprod_gt

private lemma prod_sign_between_sorted {n : ℕ} (b₀ : ℝ) (hb₀ : 0 < b₀) (r : Fin n → ℝ)
    (B : ℝ[X]) (hB : B = C b₀ * ∏ i : Fin n, (X - C (r i))) (j : ℕ) (x : ℝ)
    (hlo : ∀ i : Fin n, (i : ℕ) < j → r i < x)
    (hhi : ∀ i : Fin n, j ≤ (i : ℕ) → x < r i) :
    0 < (-1 : ℝ) ^ (n - j) * B.eval x := by
  rw [hB, eval_mul, eval_C, eval_prod]
  simp_rw [eval_sub, eval_X, eval_C]
  have hpart : (Finset.univ : Finset (Fin n)) =
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < j) ∪
        (Finset.univ.filter fun i : Fin n ↦ j ≤ (i : ℕ)) := by
    ext i; simp [lt_or_ge]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < j)
      (Finset.univ.filter fun i : Fin n ↦ j ≤ (i : ℕ)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (not_le_of_gt h1) h2
  rw [hpart, Finset.prod_union hdisj]
  have hcard : (Finset.univ.filter fun i : Fin n ↦ j ≤ (i : ℕ)).card = n - j := by
    have hbij : Finset.univ.filter (fun i : Fin n ↦ j ≤ (i : ℕ)) =
        (Finset.Ico j n).attach.image fun k ↦ ⟨k.val, (Finset.mem_Ico.mp k.property).2⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Fin.ext_iff, Subtype.exists, Finset.mem_Ico]
      exact ⟨fun hij ↦ ⟨i.val, ⟨hij, i.isLt⟩, rfl⟩, fun ⟨_, ⟨hm1, _⟩, hmeq⟩ ↦ hmeq ▸ hm1⟩
    rw [hbij, Finset.card_image_of_injective _ fun a b h ↦ by
      cases a; cases b; simp only [Fin.mk.injEq] at h; exact Subtype.ext h,
      Finset.card_attach, Nat.card_Ico]
  have hlt : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < j), (x - r i) :=
    Finset.prod_pos fun i hi ↦ sub_pos.mpr (hlo i (Finset.mem_filter.mp hi).2)
  have hgt : 0 < (-1 : ℝ) ^ (n - j) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j ≤ (i : ℕ)), (x - r i) := by
    rw [← hcard, ← Finset.prod_const (b := (-1 : ℝ)), ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun i hi ↦ ?_
    have hji : j ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
    linarith [hhi i hji]
  have halg : (-1 : ℝ) ^ (n - j) *
      (b₀ * ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < j), (x - r i)) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j ≤ (i : ℕ)), (x - r i))) =
      b₀ * (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < j), (x - r i)) *
        ((-1 : ℝ) ^ (n - j) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j ≤ (i : ℕ)), (x - r i)) := by ring
  rw [halg]
  exact mul_pos (mul_pos hb₀ hlt) hgt

private lemma exists_root_between_opposite_signs (P : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hneg : P.eval a * P.eval b < 0) : ∃ x ∈ Set.Ioo a b, P.eval x = 0 := by
  have hne_a : P.eval a ≠ 0 := fun ha ↦ by rw [ha, zero_mul] at hneg; exact lt_irrefl 0 hneg
  have hne_b : P.eval b ≠ 0 := fun hb ↦ by rw [hb, mul_zero] at hneg; exact lt_irrefl 0 hneg
  rcases mul_neg_iff.mp hneg with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (P.eval b) (P.eval a) := ⟨hb.le, ha.le⟩
    obtain ⟨x, hx_mem, hx0⟩ :=
      _root_.intermediate_value_Icc' hab.le P.continuous.continuousOn hmem
    exact ⟨x, ⟨lt_of_le_of_ne hx_mem.1 fun h ↦ hne_a (h ▸ hx0),
      lt_of_le_of_ne hx_mem.2 fun h ↦ hne_b (h ▸ hx0)⟩, hx0⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (P.eval a) (P.eval b) := ⟨ha.le, hb.le⟩
    obtain ⟨x, hx_mem, hx0⟩ :=
      _root_.intermediate_value_Icc hab.le P.continuous.continuousOn hmem
    exact ⟨x, ⟨lt_of_le_of_ne hx_mem.1 fun h ↦ hne_a (h ▸ hx0),
      lt_of_le_of_ne hx_mem.2 fun h ↦ hne_b (h ▸ hx0)⟩, hx0⟩

private lemma exists_eval_sign_atTop_and_atBot {n : ℕ} {P : ℝ[X]}
    (hdeg : P.natDegree = n) (hlc : 0 < P.leadingCoeff) (a b : ℝ) :
    (∃ u : ℝ, b < u ∧ 0 < P.eval u) ∧ (∃ l : ℝ, l < a ∧ 0 < (-1 : ℝ) ^ n * P.eval l) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hP : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    have hlc0 : 0 < P.coeff 0 := by rwa [leadingCoeff, hdeg] at hlc
    refine ⟨⟨b + 1, lt_add_one b, by nth_rw 1 [hP]; rw [eval_C]; exact hlc0⟩,
      ⟨a - 1, sub_one_lt a, by nth_rw 1 [hP]; rw [eval_C, pow_zero, one_mul]; exact hlc0⟩⟩
  · have ht_top : Tendsto (fun x : ℝ ↦ P.eval x) atTop atTop :=
      P.tendsto_atTop_of_leadingCoeff_nonneg
        (by rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hlc.ne'), hdeg]
            exact_mod_cast Nat.pos_of_ne_zero hn)
        hlc.le
    obtain ⟨u, hbu, hu⟩ := ((eventually_gt_atTop b).and (tendsto_atTop.mp ht_top 1)).exists
    let Q : ℝ[X] := C ((-1 : ℝ) ^ n) * P.comp (-X)
    have hQdeg : Q.natDegree = n := by
      have hcomp_deg : (P.comp (-X)).natDegree = n := by
        rw [natDegree_comp, natDegree_neg, natDegree_X, hdeg, mul_one]
      rw [natDegree_C_mul (pow_ne_zero n (by norm_num)), hcomp_deg]
    have hQlc : 0 < Q.leadingCoeff := by
      have hcomp_lc : (P.comp (-X)).leadingCoeff = P.leadingCoeff * (-1 : ℝ) ^ n := by
        rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; exact one_ne_zero),
          leadingCoeff_neg, leadingCoeff_X, hdeg]
      have hQlc_eq : Q.leadingCoeff = (-1 : ℝ) ^ n * (P.comp (-X)).leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_C]
      rw [hQlc_eq, hcomp_lc]
      have hsq : (-1 : ℝ) ^ n * (P.leadingCoeff * (-1 : ℝ) ^ n) =
          ((-1 : ℝ) ^ n) ^ 2 * P.leadingCoeff := by ring
      rw [hsq, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]; exact hlc
    have ht_bot : Tendsto (fun x : ℝ ↦ Q.eval x) atTop atTop :=
      Q.tendsto_atTop_of_leadingCoeff_nonneg
        (by rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hQlc.ne'), hQdeg]
            exact_mod_cast Nat.pos_of_ne_zero hn)
        hQlc.le
    obtain ⟨t, hta, ht⟩ := ((eventually_gt_atTop (-a)).and (tendsto_atTop.mp ht_bot 1)).exists
    have hQt : Q.eval t = (-1 : ℝ) ^ n * P.eval (-t) := by
      dsimp [Q]; simp [eval_comp]
    refine ⟨⟨u, hbu, by linarith⟩, ⟨-t, by linarith, by rw [← hQt]; linarith⟩⟩

private lemma eq_C_mul_prod_of_strictMono_roots {n : ℕ} {P : ℝ[X]} (hdeg : P.natDegree = n)
    {b₀ : ℝ} (hb₀_pos : 0 < b₀) (hb₀ : P.leadingCoeff = b₀) {s : Fin n → ℝ} (hs : StrictMono s)
    (hroots : ∀ j : Fin n, P.eval (s j) = 0) :
    P = C b₀ * ∏ j : Fin n, (X - C (s j)) := by
  have hP0 : P ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hb₀]; exact hb₀_pos.ne')
  have hprod_dvd : (∏ j : Fin n, (X - C (s j))) ∣ P := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) fun a _ ↦ dvd_iff_isRoot.mpr (hroots a)
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hs.injective.ne hab)).isUnit
  obtain ⟨R, hR⟩ := hprod_dvd
  have hR0 : R ≠ 0 := fun h0 ↦ hP0 (by rw [hR, h0, mul_zero])
  have hmon : (∏ j : Fin n, (X - C (s j))).Monic := monic_prod_X_sub_C s Finset.univ
  have hprod_deg : (∏ j : Fin n, (X - C (s j))).natDegree = n := by
    rw [natDegree_prod_of_monic (h := fun j _ ↦ monic_X_sub_C (s j))]
    simp
  have hR_deg : R.natDegree = 0 := by
    have hdm := natDegree_mul hmon.ne_zero hR0
    rw [← hR, hdeg, hprod_deg] at hdm; omega
  have hR_C : R = C R.leadingCoeff := by
    rw [leadingCoeff, hR_deg]; exact eq_C_of_natDegree_eq_zero hR_deg
  have hR_lc : R.leadingCoeff = b₀ := by
    have hlm := leadingCoeff_mul (∏ j : Fin n, (X - C (s j))) R
    rw [← hR, hb₀, hmon.leadingCoeff, one_mul] at hlm; exact hlm.symm
  rw [hR, hR_C, hR_lc, mul_comm]

private lemma eq_zero_of_natDegree_le_zero_of_coeff_zero {P : ℝ[X]} (hd : P.natDegree ≤ 0)
    (hc : P.coeff 0 = 0) : P = 0 := by
  have h0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hd
  have hC := eq_C_of_natDegree_eq_zero h0
  rw [hc, C_0] at hC
  exact hC

private lemma bilharz_interlacing_roots :
    ∀ (n : ℕ) (p : ℂ[X]), p.natDegree = n → 0 < p.leadingCoeff.re → p.leadingCoeff.im = 0 →
      p.IsLeftHalfPlaneStable →
      ∃ r : Fin n → ℝ, StrictMono r ∧
        bilharzMainPoly n p = C p.leadingCoeff.re * ∏ i : Fin n, (X - C (r i)) ∧
        ∀ i : Fin n,
          0 < (bilharzAuxPoly n p).eval (r i) * (bilharzMainPoly n p).derivative.eval (r i)
  | 0, p, hdeg, hre, him, _ => by
    have hmain : bilharzMainPoly 0 p = C p.leadingCoeff.re := by
      ext j; simp only [coeff_bilharzMainPoly, coeff_C]
      rcases eq_or_ne j 0 with rfl | hj
      · simp [leadingCoeff, hdeg]
      · simp [hj]
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp [hmain], fun i ↦ Fin.elim0 i⟩
  | n + 1, p, hdeg, hre, him, hstab => by
    have hdeg_pos : 0 < p.natDegree := by omega
    have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp (fun h0 ↦ by rw [h0] at hre; simp at hre)
    have hdegC : p.degree ≠ 0 := by
      rw [degree_eq_natDegree hp0]; exact Nat.cast_ne_zero.mpr hdeg_pos.ne'
    obtain ⟨z₀, hz₀⟩ := (IsAlgClosed.splits p).exists_eval_eq_zero hdegC
    obtain ⟨q, hq_eq⟩ := dvd_iff_isRoot.mpr hz₀
    have hq_ne : q ≠ 0 := fun hq0 ↦ hstab.ne_zero (by rw [hq_eq, hq0, mul_zero])
    have hq_deg : q.natDegree = n := by
      have hm := natDegree_mul (X_sub_C_ne_zero z₀) hq_ne
      rw [← hq_eq, hdeg, natDegree_X_sub_C] at hm; omega
    have hq_lc : q.leadingCoeff = p.leadingCoeff := by
      have hm := leadingCoeff_mul (X - C z₀) q
      rw [← hq_eq, (monic_X_sub_C z₀).leadingCoeff, one_mul] at hm; exact hm.symm
    have hq_re : 0 < q.leadingCoeff.re := hq_lc ▸ hre
    have hq_im : q.leadingCoeff.im = 0 := hq_lc ▸ him
    have hq_stab : q.IsLeftHalfPlaneStable :=
      (isLeftHalfPlaneStable_mul_iff.mp (hq_eq ▸ hstab)).2
    have hα : 0 < -z₀.re := neg_pos.mpr (hstab.re_lt_zero hz₀)
    let α : ℝ := -z₀.re
    let β : ℝ := z₀.im
    obtain ⟨r, hr_mono, hBq_eq, hCq_pos⟩ :=
      bilharz_interlacing_roots n q hq_deg hq_re hq_im hq_stab
    obtain ⟨hBp_eq, hCp_eq⟩ := prod_mul_factor_bilharz z₀ hq_deg.le
    rw [← hq_eq] at hBp_eq hCp_eq
    set Bp := bilharzMainPoly (n + 1) p
    set Cp := bilharzAuxPoly (n + 1) p
    set Bq := bilharzMainPoly n q
    set Cq := bilharzAuxPoly n q
    have hBp_deg : Bp.natDegree = n + 1 ∧ Bp.leadingCoeff = p.leadingCoeff.re :=
      natDegree_bilharzMainPoly_eq hdeg hre
    have hwronsk (x : ℝ) : Cp.eval x * Bq.eval x - Bp.eval x * Cq.eval x =
        α * (Bq.eval x ^ 2 + Cq.eval x ^ 2) := by
      have h1 : Bp.eval x = (x - β) * Bq.eval x - α * Cq.eval x := by
        rw [hBp_eq]; simp [α, β]
      have h2 : Cp.eval x = (x - β) * Cq.eval x + α * Bq.eval x := by
        rw [hCp_eq]; simp [α, β]
      rw [h1, h2]; ring
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hBq_c : Bq = C p.leadingCoeff.re := by simpa [← hq_lc] using hBq_eq
      have hCq_0 : Cq = 0 := by
        have hcd := natDegree_bilharzAuxPoly_le_sub_one (n := 0) (p := q)
          (by rw [← hq_deg]; exact hq_im)
        have hc0 : Cq.coeff 0 = 0 := by
          simp only [Cq, coeff_bilharzAuxPoly, Nat.zero_le, ↓reduceIte, pow_zero, one_mul,
            neg_eq_zero]
          rw [← hq_deg, mul_one, ← leadingCoeff]; exact hq_im
        exact eq_zero_of_natDegree_le_zero_of_coeff_zero hcd hc0
      have hBp_lin : Bp = C p.leadingCoeff.re * ∏ _ : Fin 1, (X - C β) := by
        rw [hBp_eq, hBq_c, hCq_0, mul_zero, sub_zero, Fin.prod_univ_one]; ring
      have hCp_c : Cp = C (α * p.leadingCoeff.re) := by
        rw [hCp_eq, hBq_c, hCq_0, mul_zero, zero_add, ← C_mul]
      refine ⟨fun _ ↦ β, fun i j hij ↦ absurd hij (by omega), hBp_lin, fun i ↦ ?_⟩
      have hderiv : Bp.derivative = C p.leadingCoeff.re := by
        rw [hBp_lin, Fin.prod_univ_one, derivative_C_mul, derivative_X_sub_C, mul_one]
      rw [hCp_c, hderiv, eval_C, eval_C]
      exact mul_pos (mul_pos hα hre) hre
    · have hBp_at_r (i : Fin n) : 0 < (-1 : ℝ) ^ (n - (i : ℕ)) * Bp.eval (r i) := by
        have hBq0 : Bq.eval (r i) = 0 := by
          rw [hBq_eq, eval_mul, eval_prod,
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
        have hBpd := derivative_prod_sign_at_sorted q.leadingCoeff.re hq_re hr_mono Bq hBq_eq i
        have hCq_sgn : 0 < (-1 : ℝ) ^ (n - 1 - (i : ℕ)) * Cq.eval (r i) := by
          have hmul := mul_pos (hCq_pos i) hBpd
          have hid : ((-1 : ℝ) ^ (n - 1 - (i : ℕ)) * Cq.eval (r i)) *
              (Bq.derivative.eval (r i) ^ 2) =
              (Cq.eval (r i) * Bq.derivative.eval (r i)) *
                ((-1 : ℝ) ^ (n - 1 - (i : ℕ)) * Bq.derivative.eval (r i)) := by ring
          have hpos_rhs : 0 < ((-1 : ℝ) ^ (n - 1 - (i : ℕ)) * Cq.eval (r i)) *
              (Bq.derivative.eval (r i) ^ 2) := by rw [hid]; exact hmul
          have hd_ne : Bq.derivative.eval (r i) ≠ 0 := fun h0 ↦ by
            rw [h0, mul_zero] at hBpd; exact lt_irrefl 0 hBpd
          exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hd_ne)).mp hpos_rhs
        have hBp_r : Bp.eval (r i) = -α * Cq.eval (r i) := by
          rw [hBp_eq]; simp [hBq0, α]
        have hexp : n - (i : ℕ) = (n - 1 - (i : ℕ)) + 1 := by omega
        rw [hBp_r, hexp, pow_succ]
        have halg : (-1 : ℝ) ^ (n - 1 - (i : ℕ)) * (-1) * (-α * Cq.eval (r i)) =
            α * ((-1 : ℝ) ^ (n - 1 - (i : ℕ)) * Cq.eval (r i)) := by ring
        rw [halg]; exact mul_pos hα hCq_sgn
      obtain ⟨⟨u, hru, hu_pos⟩, ⟨l, hlr, hl_pos⟩⟩ :=
        exists_eval_sign_atTop_and_atBot hBp_deg.1 (by rw [hBp_deg.2]; exact hre)
          (r ⟨0, hn⟩) (r ⟨n - 1, by omega⟩)
      have hex_root : ∀ j : ℕ, j ≤ n →
          ∃ x : ℝ, Bp.eval x = 0 ∧
            (∀ i : Fin n, (i : ℕ) < j → r i < x) ∧
            (∀ i : Fin n, j ≤ (i : ℕ) → x < r i) := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0
          have hr0 := hBp_at_r ⟨0, hn⟩
          have hneg : Bp.eval l * Bp.eval (r ⟨0, hn⟩) < 0 := by
            have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow]
            have hid : Bp.eval l * Bp.eval (r ⟨0, hn⟩) =
                -(((-1 : ℝ) ^ (n + 1) * Bp.eval l) *
                    ((-1 : ℝ) ^ (n - 0) * Bp.eval (r ⟨0, hn⟩))) := by
              rw [pow_succ, Nat.sub_zero]
              calc Bp.eval l * Bp.eval (r ⟨0, hn⟩)
                  = ((-1 : ℝ) ^ n) ^ 2 * (Bp.eval l * Bp.eval (r ⟨0, hn⟩)) := by rw [hsq, one_mul]
                _ = _ := by ring
            rw [hid]; exact neg_lt_zero.mpr (mul_pos hl_pos hr0)
          obtain ⟨x, ⟨_, hx2⟩, hx0⟩ := exists_root_between_opposite_signs Bp hlr hneg
          refine ⟨x, hx0, fun i hi ↦ absurd hi (by omega), fun i _ ↦ ?_⟩
          exact hx2.trans_le (hr_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
        · by_cases hjn : j = n
          · have hrn := hBp_at_r ⟨n - 1, by omega⟩
            have hpow1 : (-1 : ℝ) ^ (n - (n - 1)) = -1 := by
              rw [show n - (n - 1) = 1 by omega, pow_one]
            rw [hpow1] at hrn
            have hneg : Bp.eval (r ⟨n - 1, by omega⟩) * Bp.eval u < 0 :=
              mul_neg_of_neg_of_pos (by linarith) hu_pos
            obtain ⟨x, ⟨hx1, _⟩, hx0⟩ := exists_root_between_opposite_signs Bp hru hneg
            refine ⟨x, hx0, fun i _ ↦ ?_, fun i hi ↦ absurd hi (by have := i.isLt; omega)⟩
            exact (hr_mono.monotone (Fin.mk_le_mk.mpr (by have := i.isLt; omega))).trans_lt hx1
          · let ia : Fin n := ⟨j - 1, by omega⟩
            let ib : Fin n := ⟨j, by omega⟩
            have hab : r ia < r ib := hr_mono (Fin.mk_lt_mk.mpr (by omega))
            have ha := hBp_at_r ia
            have hb := hBp_at_r ib
            have hexp : n - (ia : ℕ) = (n - (ib : ℕ)) + 1 := by
              change n - (j - 1) = n - j + 1; omega
            have hneg : Bp.eval (r ia) * Bp.eval (r ib) < 0 := by
              have hsq : ((-1 : ℝ) ^ (n - (ib : ℕ))) ^ 2 = 1 := by
                rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
              have hid : Bp.eval (r ia) * Bp.eval (r ib) =
                  -(((-1 : ℝ) ^ (n - (ia : ℕ)) * Bp.eval (r ia)) *
                      ((-1 : ℝ) ^ (n - (ib : ℕ)) * Bp.eval (r ib))) := by
                rw [hexp, pow_succ]
                calc Bp.eval (r ia) * Bp.eval (r ib)
                    = ((-1 : ℝ) ^ (n - (ib : ℕ))) ^ 2 *
                        (Bp.eval (r ia) * Bp.eval (r ib)) := by rw [hsq, one_mul]
                  _ = _ := by ring
              rw [hid]; exact neg_lt_zero.mpr (mul_pos ha hb)
            obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ := exists_root_between_opposite_signs Bp hab hneg
            refine ⟨x, hx0, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
            · exact (hr_mono.monotone (Fin.mk_le_mk.mpr (by omega))).trans_lt hx1
            · exact hx2.trans_le (hr_mono.monotone (Fin.mk_le_mk.mpr hi))
      choose s hs_spec using fun j : Fin (n + 1) ↦ hex_root j.val (Nat.lt_succ_iff.mp j.isLt)
      have hs_mono : StrictMono s := fun j₁ j₂ hj ↦ by
        let im : Fin n := ⟨j₁.val, by omega⟩
        have h1 : s j₁ < r im := (hs_spec j₁).2.2 im (by dsimp [im]; exact le_rfl)
        have h2 : r im < s j₂ := (hs_spec j₂).2.1 im (by dsimp [im]; exact hj)
        exact h1.trans h2
      have hBp_fac : Bp = C p.leadingCoeff.re * ∏ j : Fin (n + 1), (X - C (s j)) :=
        eq_C_mul_prod_of_strictMono_roots hBp_deg.1 hre hBp_deg.2 hs_mono
          fun j ↦ (hs_spec j).1
      refine ⟨s, hs_mono, hBp_fac, fun j ↦ ?_⟩
      have hBpd := derivative_prod_sign_at_sorted p.leadingCoeff.re hre hs_mono Bp hBp_fac j
      have hBqd := prod_sign_between_sorted q.leadingCoeff.re hq_re r Bq hBq_eq
        j.val (s j) (hs_spec j).2.1 (hs_spec j).2.2
      have hwr := hwronsk (s j)
      rw [(hs_spec j).1, zero_mul, sub_zero] at hwr
      have hBq_ne : Bq.eval (s j) ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hBqd; exact lt_irrefl 0 hBqd
      have hCpBq_pos : 0 < Cp.eval (s j) * Bq.eval (s j) := by
        rw [hwr]
        exact mul_pos hα (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hBq_ne) (sq_nonneg _))
      have hprod3 := mul_pos hCpBq_pos (mul_pos hBqd hBpd)
      have hsq : ((-1 : ℝ) ^ (n - (j : ℕ))) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
      have halg : (Cp.eval (s j) * Bq.eval (s j)) *
          (((-1 : ℝ) ^ (n - (j : ℕ)) * Bq.eval (s j)) *
            ((-1 : ℝ) ^ (n + 1 - 1 - (j : ℕ)) * Bp.derivative.eval (s j))) =
          (Cp.eval (s j) * Bp.derivative.eval (s j)) *
            (Bq.eval (s j) ^ 2 * ((-1 : ℝ) ^ (n - (j : ℕ))) ^ 2) := by
        rw [show n + 1 - 1 - (j : ℕ) = n - (j : ℕ) by omega]; ring
      rw [halg, hsq, mul_one] at hprod3
      exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hBq_ne)).mp hprod3

private lemma cauchyJump_eq_one_of_prod_roots {n : ℕ} {B Q : ℝ[X]} {b₀ : ℝ} (hb₀ : 0 < b₀)
    {r : Fin n → ℝ} (hr : StrictMono r) (hB : B = C b₀ * ∏ i : Fin n, (X - C (r i)))
    (hpos : ∀ i : Fin n, 0 < Q.eval (r i) * B.derivative.eval (r i)) (i : Fin n) :
    B.cauchyJump Q (r i) = 1 := by
  have hprod_split : (∏ j : Fin n, (X - C (r j))) =
      (X - C (r i)) * ∏ j ∈ Finset.univ.erase i, (X - C (r j)) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (r j)) (Finset.mem_univ i)).symm
  set G : ℝ[X] := C b₀ * ∏ j ∈ Finset.univ.erase i, (X - C (r j))
  have hB_fac : B = (X - C (r i)) * G := by rw [hB, hprod_split]; dsimp [G]; ring
  have hG0 : G ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hb₀.ne') (monic_prod_X_sub_C r (Finset.univ.erase i)).ne_zero
  have hGri : G.eval (r i) ≠ 0 := by
    rw [eval_mul, eval_C, eval_prod]
    refine mul_ne_zero hb₀.ne' (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simpa [sub_eq_zero] using hr.injective.ne hji.symm
  have hrmB : B.rootMultiplicity (r i) = 1 := by
    rw [hB_fac, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hG0),
      rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero hGri, add_zero]
  have hQri : Q.eval (r i) ≠ 0 := fun h0 ↦ by
    have h := hpos i; rw [h0, zero_mul] at h; exact lt_irrefl 0 h
  have hrmQ : Q.rootMultiplicity (r i) = 0 := rootMultiplicity_eq_zero hQri
  have hderB : B.derivative.eval (r i) = G.eval (r i) := by
    rw [hB_fac, derivative_mul, derivative_X_sub_C, one_mul]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  have hBri : B.eval (r i) = 0 := by
    rw [hB_fac, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hBQ_dsr : signRight (r i) (B * Q) = 1 := by
    rw [signRight_mul, signRight_of_eval_eq_zero hBri,
      signRight_of_eval_ne_zero (by rwa [hderB]),
      signRight_of_eval_ne_zero hQri, ← sign_mul, mul_comm (B.derivative.eval (r i))]
    exact sign_pos (hpos i)
  rw [cauchyJump_def, hrmB, hrmQ]
  simp [hBQ_dsr]

private lemma lagrange_partial_fraction {n : ℕ} (hn : 1 ≤ n) {B Q : ℝ[X]}
    (hBdeg : B.natDegree = n) (hQdeg : Q.natDegree ≤ n - 1)
    (hBnodup : B.roots.Nodup) (hBcard : B.roots.card = n)
    (hBder : ∀ r ∈ B.roots.toFinset, B.derivative.eval r ≠ 0) :
    Q = ∑ r ∈ B.roots.toFinset,
      C (Q.eval r / B.derivative.eval r) * (B /ₘ (X - C r)) := by
  let L : ℝ[X] := ∑ r ∈ B.roots.toFinset,
    C (Q.eval r / B.derivative.eval r) * (B /ₘ (X - C r))
  have hdiv_deg : ∀ r ∈ B.roots.toFinset, (B /ₘ (X - C r)).natDegree ≤ n - 1 := fun r _ ↦ by
    rw [natDegree_divByMonic B (monic_X_sub_C r), natDegree_X_sub_C, hBdeg]
  have hLdeg : L.natDegree ≤ n - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun r hr ↦ (natDegree_C_mul_le _ _).trans (hdiv_deg r hr)
  have hB0 : B ≠ 0 := fun h0 ↦ by rw [h0, roots_zero, Multiset.card_zero] at hBcard; omega
  have hfac : ∀ r ∈ B.roots.toFinset, (X - C r) * (B /ₘ (X - C r)) = B :=
    fun r hr ↦ mul_divByMonic_eq_iff_isRoot.mpr ((mem_roots hB0).mp (Multiset.mem_toFinset.mp hr))
  have heval_L : ∀ s ∈ B.roots.toFinset, L.eval s = Q.eval s := by
    intro s hs
    rw [eval_finsetSum, Finset.sum_eq_single s]
    · have hder : B.derivative.eval s = (B /ₘ (X - C s)).eval s := by
        have hf := congrArg derivative (hfac s hs).symm
        rw [derivative_mul, derivative_X_sub_C, one_mul] at hf
        simpa using congrArg (eval s) hf
      rw [eval_mul, eval_C, ← hder, div_mul_cancel₀ _ (hBder s hs)]
    · intro r hr hrs
      have hBs : B.eval s = 0 := (mem_roots hB0).mp (Multiset.mem_toFinset.mp hs)
      have hev := congrArg (eval s) (hfac r hr)
      rw [eval_mul, eval_sub, eval_X, eval_C, hBs, mul_eq_zero] at hev
      rw [eval_mul, hev.resolve_left (sub_ne_zero.mpr hrs.symm), mul_zero]
    · intro hnot; exact absurd hs hnot
  by_contra hne
  have hsub0 : Q - L ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (Q - L).natDegree < n := by have hle := natDegree_sub_le Q L; omega
  have hsub_roots : B.roots.toFinset ⊆ (Q - L).roots.toFinset := fun s hs ↦ by
    rw [Multiset.mem_toFinset, mem_roots hsub0, IsRoot.def, eval_sub, heval_L s hs, sub_self]
  have hcard_le : n ≤ (Q - L).roots.card := by
    have hc1 : B.roots.toFinset.card = n := by
      rw [Multiset.toFinset_card_of_nodup hBnodup, hBcard]
    have hc2 := Finset.card_le_card hsub_roots
    have hc3 : (Q - L).roots.toFinset.card ≤ (Q - L).roots.card := Multiset.toFinset_card_le _
    omega
  have hcard_roots := card_roots' (Q - L)
  omega

/-- **Hermite–Biehler Cauchy-index criterion**: for a complex polynomial `p : ℂ[X]` of degree `n`
with positive real leading coefficient (`0 < p.leadingCoeff.re` and `p.leadingCoeff.im = 0`),
`p` is left-half-plane stable if and only if the whole-line Cauchy index of
`(bilharzAuxPoly n p) / (bilharzMainPoly n p)` equals `n`. -/
theorem isLeftHalfPlaneStable_iff_cauchyIndex_eq {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree = n)
    (hre : 0 < p.leadingCoeff.re) (him : p.leadingCoeff.im = 0) :
    p.IsLeftHalfPlaneStable ↔
      (bilharzMainPoly n p).cauchyIndex (bilharzAuxPoly n p) Set.univ = n := by
  set B := bilharzMainPoly n p
  set Q := bilharzAuxPoly n p
  have hBdeg : B.natDegree = n ∧ B.leadingCoeff = p.leadingCoeff.re :=
    natDegree_bilharzMainPoly_eq hdeg hre
  have hQdeg : Q.natDegree ≤ n - 1 :=
    natDegree_bilharzAuxPoly_le_sub_one (by rw [← hdeg]; exact him)
  have hB0 : B ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hBdeg.2]; exact hre.ne')
  constructor
  · intro hstab
    obtain ⟨r, hr_mono, hB_fac, hpos⟩ := bilharz_interlacing_roots n p hdeg hre him hstab
    rw [cauchyIndex_eq_sum]
    simp only [Set.mem_univ, Finset.filter_true]
    have hroots_eq : B.roots.toFinset = Finset.univ.image r := by
      ext x
      simp only [Multiset.mem_toFinset, mem_roots hB0, IsRoot.def, Finset.mem_image,
        Finset.mem_univ, true_and]
      dsimp only [B]
      rw [hB_fac, eval_mul, eval_C, eval_prod, mul_eq_zero, or_iff_right hre.ne',
        Finset.prod_eq_zero_iff]
      constructor
      · rintro ⟨i, _, hi⟩; exact ⟨i, by simpa [sub_eq_zero, eq_comm] using hi⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ i, by simp⟩
    rw [hroots_eq, Finset.sum_image (fun i _ j _ hij ↦ hr_mono.injective hij)]
    calc ∑ i : Fin n, B.cauchyJump Q (r i)
        = ∑ _ : Fin n, (1 : ℤ) :=
          Finset.sum_congr rfl fun i _ ↦ cauchyJump_eq_one_of_prod_roots hre hr_mono hB_fac hpos i
      _ = n := by simp
  · intro hcauchy
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hp : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
      have hlc0 : p.coeff 0 ≠ 0 := fun h0 ↦ by
        have hlc := hre; rw [leadingCoeff, hdeg, h0] at hlc; simp at hlc
      rw [hp, isLeftHalfPlaneStable_C_iff]; exact hlc0
    · rw [cauchyIndex_eq_sum] at hcauchy
      simp only [Set.mem_univ, Finset.filter_true] at hcauchy
      have hjump_le : ∀ x ∈ B.roots.toFinset, B.cauchyJump Q x ≤ 1 := fun x _ ↦ by
        rw [cauchyJump_def]
        split_ifs
        · cases (B * Q).derivSignRight x <;> decide
        · norm_num
      have hsum_le : ∑ x ∈ B.roots.toFinset, B.cauchyJump Q x ≤ B.roots.toFinset.card :=
        (Finset.sum_le_sum hjump_le).trans (by simp)
      have hcard_le1 : B.roots.toFinset.card ≤ B.roots.card := Multiset.toFinset_card_le _
      have hcard_le2 : B.roots.card ≤ n := by rw [← hBdeg.1]; exact card_roots' B
      have hcard_fin : B.roots.toFinset.card = n := by omega
      have hcard_roots : B.roots.card = n := by omega
      have hdedup : B.roots.dedup = B.roots := Multiset.eq_of_le_of_card_le (Multiset.dedup_le _)
        (by change B.roots.card ≤ B.roots.toFinset.card; omega)
      have hnodup : B.roots.Nodup := hdedup ▸ Multiset.nodup_dedup B.roots
      have hjump_eq : ∀ r ∈ B.roots.toFinset, B.cauchyJump Q r = 1 := fun r hr ↦ by
        by_contra hne
        have hlt : B.cauchyJump Q r ≤ 0 := by have := hjump_le r hr; omega
        have hrest : ∑ x ∈ B.roots.toFinset.erase r, B.cauchyJump Q x ≤
            (B.roots.toFinset.erase r).card :=
          (Finset.sum_le_sum fun x hx ↦ hjump_le x (Finset.mem_of_mem_erase hx)).trans (by simp)
        have hadd := Finset.add_sum_erase B.roots.toFinset (B.cauchyJump Q) hr
        have hcard_er : (B.roots.toFinset.erase r).card + 1 = n := by
          rw [Finset.card_erase_of_mem hr, hcard_fin]; have := Finset.card_pos.mpr ⟨r, hr⟩; omega
        omega
      have hBsplits : B.Splits := splits_iff_card_roots.mpr (hcard_roots.trans hBdeg.1.symm)
      have hB_prod : B = C B.leadingCoeff * (B.roots.map fun r ↦ X - C r).prod :=
        hBsplits.eq_prod_roots
      have hB_der_ne : ∀ r ∈ B.roots.toFinset, B.derivative.eval r ≠ 0 := by
        intro r hr
        have hrmem : r ∈ B.roots := Multiset.mem_toFinset.mp hr
        obtain ⟨m', hm'_eq⟩ := Multiset.exists_cons_of_mem hrmem
        have hrnot : r ∉ m' := by
          have hnd := hnodup
          rw [hm'_eq, Multiset.nodup_cons] at hnd; exact hnd.1
        have hfac' : B = (X - C r) * (C B.leadingCoeff *
            (m'.map fun x ↦ X - C x).prod) := by
          conv_lhs => rw [hB_prod, hm'_eq, Multiset.map_cons, Multiset.prod_cons]
          ring
        rw [hfac', derivative_mul, derivative_X_sub_C, one_mul]
        simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
          eval_multiset_prod]
        refine mul_ne_zero (leadingCoeff_ne_zero.mpr hB0) (Multiset.prod_ne_zero fun hy ↦ ?_)
        obtain ⟨y, hy1, hy0⟩ := Multiset.mem_map.mp hy
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy1
        have hxr : x ≠ r := fun h ↦ hrnot (h ▸ hx)
        simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hy0
        exact hxr hy0.symm
      have hpos_coeff : ∀ r ∈ B.roots.toFinset, 0 < Q.eval r / B.derivative.eval r := by
        intro r hr
        obtain ⟨hpole, _, hdr⟩ := cauchyJump_eq_one_iff.mp (hjump_eq r hr)
        have hBri : B.eval r = 0 := (mem_roots hB0).mp (Multiset.mem_toFinset.mp hr)
        have hQ0 : Q ≠ 0 := fun h0 ↦ by simp [h0] at hdr
        have hBrm : B.rootMultiplicity r = 1 := by
          have hrc : B.roots.count r = 1 :=
            Multiset.count_eq_one_of_mem hnodup (Multiset.mem_toFinset.mp hr)
          rw [Polynomial.count_roots] at hrc; exact hrc
        have hQrm : Q.rootMultiplicity r = 0 := by omega
        have hQri : Q.eval r ≠ 0 := fun h0 ↦ by
          have hpos := (Polynomial.rootMultiplicity_pos hQ0).mpr h0; omega
        rw [derivSignRight_eq_signRight, signRight_mul, signRight_of_eval_eq_zero hBri,
          signRight_of_eval_ne_zero (hB_der_ne r hr),
          signRight_of_eval_ne_zero hQri, ← sign_mul] at hdr
        have hmul_pos : 0 < B.derivative.eval r * Q.eval r := sign_eq_one_iff.mp hdr
        have hdiv : Q.eval r / B.derivative.eval r =
            (B.derivative.eval r * Q.eval r) / (B.derivative.eval r ^ 2) := by
          field_simp [hB_der_ne r hr]
        rw [hdiv]
        exact div_pos hmul_pos (sq_pos_of_ne_zero (hB_der_ne r hr))
      have hlag := lagrange_partial_fraction hn hBdeg.1 hQdeg hnodup hcard_roots hB_der_ne
      have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp (fun h0 ↦ by rw [h0] at hre; simp at hre)
      refine ⟨hp0, fun z hz ↦ ?_⟩
      by_contra hle; push Not at hle
      let w : ℂ := -Complex.I * z
      have hIw : Complex.I * w = z := by
        dsimp [w]; rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      have hw_im : w.im ≤ 0 := by
        have : w.im = -z.re := by dsimp [w]; simp
        linarith
      have hzero : aeval w B - Complex.I * aeval w Q = 0 := by
        have hev := eval_I_mul_eq_bilharz hdeg.le w
        rw [hIw, hz] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero n Complex.I_ne_zero)
      have hBw_ne : aeval w B ≠ 0 := by
        intro hB0w
        have hQw0 : aeval w Q = 0 := by
          rw [hB0w, zero_sub, neg_eq_zero, mul_eq_zero] at hzero
          exact hzero.resolve_left Complex.I_ne_zero
        have hB_aeval : aeval w B = (B.leadingCoeff : ℂ) *
            (B.roots.map fun r : ℝ ↦ w - (r : ℂ)).prod := by
          conv_lhs => rw [hB_prod]
          simp only [map_mul, aeval_C, map_multiset_prod, Multiset.map_map, Function.comp_def,
            map_sub, aeval_X]; rfl
        rw [hB_aeval, mul_eq_zero,
          or_iff_right (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hB0)),
          Multiset.prod_eq_zero_iff, Multiset.mem_map] at hB0w
        obtain ⟨r, hr, hwr0⟩ := hB0w
        have hwr : w = (r : ℂ) := sub_eq_zero.mp hwr0
        rw [hwr] at hQw0
        change aeval (algebraMap ℝ ℂ r) Q = 0 at hQw0
        rw [aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
          eval₂_id, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective] at hQw0
        have hcpos := hpos_coeff r (Multiset.mem_toFinset.mpr hr)
        rw [hQw0, zero_div] at hcpos
        exact lt_irrefl 0 hcpos
      have hratio : aeval w Q / aeval w B = -Complex.I := by
        have h1 : aeval w B = Complex.I * aeval w Q := sub_eq_zero.mp hzero
        rw [h1, div_eq_iff (by rwa [← h1]), neg_mul, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
          neg_neg]
      have hpf : aeval w Q / aeval w B = ∑ r ∈ B.roots.toFinset,
          ((Q.eval r / B.derivative.eval r : ℝ) : ℂ) * (w - (r : ℂ))⁻¹ := by
        conv_lhs => rw [hlag]
        rw [map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hfacr : (X - C r) * (B /ₘ (X - C r)) = B :=
          mul_divByMonic_eq_iff_isRoot.mpr ((mem_roots hB0).mp (Multiset.mem_toFinset.mp hr))
        have hevf : (w - (r : ℂ)) * aeval w (B /ₘ (X - C r)) = aeval w B := by
          have := congrArg (aeval w) hfacr
          simpa [map_mul, map_sub, aeval_X, aeval_C] using this
        have hwr_ne : w - (r : ℂ) ≠ 0 := fun h0 ↦ by
          rw [h0, zero_mul] at hevf; exact hBw_ne hevf.symm
        have hdiv_eq : aeval w (B /ₘ (X - C r)) / aeval w B = (w - (r : ℂ))⁻¹ := by
          rw [div_eq_iff hBw_ne, ← hevf, ← mul_assoc, inv_mul_cancel₀ hwr_ne, one_mul]
        simp only [map_mul, aeval_C, mul_div_assoc, hdiv_eq]; rfl
      have him_eq : (-Complex.I).im = ∑ r ∈ B.roots.toFinset,
          (Q.eval r / B.derivative.eval r) * ((w - (r : ℂ))⁻¹).im := by
        have hcongr := congrArg Complex.im (hratio.symm.trans hpf)
        simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using hcongr
      have hsum_nn : 0 ≤ ∑ r ∈ B.roots.toFinset,
          (Q.eval r / B.derivative.eval r) * ((w - (r : ℂ))⁻¹).im := by
        refine Finset.sum_nonneg fun r hr ↦ mul_nonneg (hpos_coeff r hr).le ?_
        rw [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact div_nonneg (neg_nonneg.mpr hw_im) (Complex.normSq_nonneg _)
      simp only [Complex.neg_im, Complex.I_im] at him_eq
      linarith

end HermiteBiehler

end Polynomial
