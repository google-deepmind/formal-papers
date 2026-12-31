/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Centered Modulo Sampling and Residue Decomposition

Centered modulo folding `Real.centeredModulo` onto `[-λ, λ)` and its complementary
piecewise-constant staircase residue `Real.moduloResidue`, forming the algebraic core of modulo
sampling.

## Main declarations

- `Real.centeredModulo`, `Real.moduloResidue`: centered modulo operator
  `M_λ(x) = 2 λ (fract(x / (2 λ) + 1 / 2) - 1 / 2)` and residue `R_λ(x) = x - M_λ(x)`.
- `Real.centeredModulo_def`, `Real.moduloResidue_def`, `Real.eq_centeredModulo_add_moduloResidue`,
  `Real.centeredModulo_add_moduloResidue`, `Real.moduloResidue_add_centeredModulo`,
  `Real.centeredModulo_zero`, `Real.moduloResidue_zero`: definitional equations and additive
  decomposition identities.
- `Real.neg_le_centeredModulo`, `Real.centeredModulo_lt`, `Real.centeredModulo_mem_Ico`,
  `Real.abs_centeredModulo_le`, `Real.centeredModulo_eq_self`,
  `Real.moduloResidue_eq_zero_of_mem_Ico`, `Real.centeredModulo_eq_self_iff`,
  `Real.moduloResidue_eq_zero_iff`, `Real.centeredModulo_centeredModulo`,
  `Real.moduloResidue_centeredModulo`, `Real.centeredModulo_neg_self`,
  `Real.centeredModulo_self`, `Real.moduloResidue_self`: half-open range `[-λ, λ)`, principal
  interval identity, boundary evaluations, and idempotence.
- `Real.moduloResidue_eq_two_mul_floor`, `Real.exists_int_moduloResidue_eq`,
  `Real.exists_int_sub_moduloResidue_eq`, `Real.sub_centeredModulo_eq_sub_moduloResidue`,
  `Real.exists_int_sub_centeredModulo_eq`: floor representation and `2 λ ℤ`-quantization of the
  residue and pairwise residue differences.
- `Real.centeredModulo_add_int_mul`, `Real.centeredModulo_sub_int_mul`,
  `Real.centeredModulo_add_two_mul`, `Real.centeredModulo_sub_two_mul`,
  `Real.moduloResidue_add_int_mul`, `Real.moduloResidue_sub_int_mul`,
  `Real.moduloResidue_moduloResidue`, `Real.centeredModulo_moduloResidue`,
  `Real.centeredModulo_eq_iff`, `Real.centeredModulo_mul_pos`, `Real.moduloResidue_mul_pos`:
  lattice periodicity, fiber characterization, and positive homogeneous scaling.
- `Real.periodic_centeredModulo`, `Real.periodic_moduloResidue`,
  `Real.periodic_centeredModulo_of_add_int_mul`, `Real.abs_sub_le_of_centeredModulo_eq`,
  `Real.centeredModulo_sub_centeredModulo`, `Real.centeredModulo_sub_centeredModulo_eq_sub`:
  periodicity preservation and first-difference recovery on sub-threshold increments.
- `Real.centeredModulo_witness_fold`, `Real.centeredModulo_shift_collision`: concrete folding
  and `2 λ`-shift non-injectivity witnesses under standard Lean axioms.

## References

* Ayush Bhandari, *Back in the US-SR: Unlimited Sampling and Sparse Super-Resolution with its
  Hardware Validation*, arXiv:2207.13230 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

/-! ### 1. Definitions and Additive Residue Decomposition -/

/-- Centered modulo operator `M_λ(x) = 2 λ (fract(x / (2 λ) + 1 / 2) - 1 / 2)` folding `ℝ` into
`[-λ, λ)` when `0 < λ`. -/
noncomputable def centeredModulo (lam x : ℝ) : ℝ :=
  2 * lam * (Int.fract (x / (2 * lam) + 1 / 2) - 1 / 2)

/-- Complementary modulo residue `R_λ(x) = x - M_λ(x)` capturing the integer-multiple folding
offset removed by `Real.centeredModulo`. -/
noncomputable def moduloResidue (lam x : ℝ) : ℝ :=
  x - centeredModulo lam x

/-- Definitional equation for `Real.centeredModulo`. -/
theorem centeredModulo_def (lam x : ℝ) :
    centeredModulo lam x = 2 * lam * (Int.fract (x / (2 * lam) + 1 / 2) - 1 / 2) := rfl

/-- Definitional equation for `Real.moduloResidue`. -/
theorem moduloResidue_def (lam x : ℝ) :
    moduloResidue lam x = x - centeredModulo lam x := rfl

/-- Additive decomposition `x = M_λ(x) + R_λ(x)` of any real number into its centered modulo
part and modulo residue. -/
theorem eq_centeredModulo_add_moduloResidue (lam x : ℝ) :
    x = centeredModulo lam x + moduloResidue lam x := by
  rw [moduloResidue_def]
  ring

/-- Adding the centered modulo value and the modulo residue recovers the input. -/
@[simp, grind =]
theorem centeredModulo_add_moduloResidue (lam x : ℝ) :
    centeredModulo lam x + moduloResidue lam x = x :=
  (eq_centeredModulo_add_moduloResidue lam x).symm

/-- Adding the modulo residue and the centered modulo value recovers the input. -/
@[simp, grind =]
theorem moduloResidue_add_centeredModulo (lam x : ℝ) :
    moduloResidue lam x + centeredModulo lam x = x := by
  rw [moduloResidue_def]
  ring

/-- The centered modulo operator vanishes at `0` for every parameter `λ`. -/
@[simp, grind =]
theorem centeredModulo_zero (lam : ℝ) : centeredModulo lam 0 = 0 := by
  rw [centeredModulo_def, zero_div, zero_add, Int.fract_eq_self.2 (by norm_num), sub_self,
    mul_zero]

/-- The modulo residue vanishes at `0` for every parameter `λ`. -/
@[simp, grind =]
theorem moduloResidue_zero (lam : ℝ) : moduloResidue lam 0 = 0 := by
  simp [moduloResidue_def]

/-! ### 2. Range Bounds and Principal-Interval Identity -/

-- Relate the existing totalized formula to Mathlib's interval reduction only
-- for positive thresholds, keeping the original definition unchanged.
private theorem centeredModulo_eq_toIcoMod {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    centeredModulo lam x =
      _root_.toIcoMod (show 0 < 2 * lam by positivity) (-lam) x := by
  rw [centeredModulo_def, _root_.toIcoMod_eq_add_fract_mul]
  have harg : (x - -lam) / (2 * lam) = x / (2 * lam) + 1 / 2 := by
    field_simp [hlam.ne']
    ring
  rw [harg]
  ring

/-- Lower bound `-λ ≤ M_λ(x)` on the centered modulo output for `0 < λ`. -/
theorem neg_le_centeredModulo {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    -lam ≤ centeredModulo lam x := by
  simpa only [centeredModulo_eq_toIcoMod hlam] using
    _root_.left_le_toIcoMod (show 0 < 2 * lam by positivity) (-lam) x

/-- Strict upper bound `M_λ(x) < λ` on the centered modulo output for `0 < λ`. -/
theorem centeredModulo_lt {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    centeredModulo lam x < lam := by
  simpa only [centeredModulo_eq_toIcoMod hlam, show -lam + 2 * lam = lam by ring] using
    _root_.toIcoMod_lt_right (show 0 < 2 * lam by positivity) (-lam) x

/-- For `0 < λ`, the centered modulo value `M_λ(x)` lies in the half-open interval `[-λ, λ)`. -/
theorem centeredModulo_mem_Ico {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    centeredModulo lam x ∈ Set.Ico (-lam) lam :=
  ⟨neg_le_centeredModulo hlam x, centeredModulo_lt hlam x⟩

/-- Absolute value bound `|M_λ(x)| ≤ λ` on the centered modulo output for `0 < λ`. -/
theorem abs_centeredModulo_le {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    |centeredModulo lam x| ≤ lam :=
  abs_le.2 ⟨neg_le_centeredModulo hlam x, (centeredModulo_lt hlam x).le⟩

/-- On the half-open principal interval `[-λ, λ)`, `Real.centeredModulo` acts as the identity. -/
@[simp, grind =]
theorem centeredModulo_eq_self {lam x : ℝ} (hlo : -lam ≤ x) (hhi : x < lam) :
    centeredModulo lam x = x := by
  have hlam : 0 < lam := by linarith
  have hmem : x ∈ Set.Ico (-lam) (-lam + 2 * lam) := ⟨hlo, by linarith⟩
  rw [centeredModulo_eq_toIcoMod hlam]
  exact (_root_.toIcoMod_eq_self (show 0 < 2 * lam by positivity)).mpr hmem

/-- On the half-open principal interval `[-λ, λ)`, the modulo residue vanishes. -/
@[simp, grind =]
theorem moduloResidue_eq_zero_of_mem_Ico {lam x : ℝ} (hlo : -lam ≤ x) (hhi : x < lam) :
    moduloResidue lam x = 0 := by
  rw [moduloResidue_def, centeredModulo_eq_self hlo hhi, sub_self]

/-- For `0 < λ`, `M_λ(x) = x` if and only if `x ∈ [-λ, λ)`. -/
theorem centeredModulo_eq_self_iff {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    centeredModulo lam x = x ↔ -lam ≤ x ∧ x < lam :=
  ⟨fun h ↦ h ▸ centeredModulo_mem_Ico hlam x, fun ⟨hlo, hhi⟩ ↦ centeredModulo_eq_self hlo hhi⟩

/-- For `0 < λ`, `R_λ(x) = 0` if and only if `x ∈ [-λ, λ)`. -/
theorem moduloResidue_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    moduloResidue lam x = 0 ↔ -lam ≤ x ∧ x < lam := by
  rw [moduloResidue_def, sub_eq_zero, eq_comm, centeredModulo_eq_self_iff hlam x]

/-- Idempotence `M_λ(M_λ(x)) = M_λ(x)` of the centered modulo operator for `0 < λ`. -/
@[simp, grind =]
theorem centeredModulo_centeredModulo {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    centeredModulo lam (centeredModulo lam x) = centeredModulo lam x :=
  centeredModulo_eq_self (neg_le_centeredModulo hlam x) (centeredModulo_lt hlam x)

/-- Applying `Real.moduloResidue lam` to a centered modulo value yields `0` for `0 < λ`. -/
@[simp, grind =]
theorem moduloResidue_centeredModulo {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    moduloResidue lam (centeredModulo lam x) = 0 :=
  moduloResidue_eq_zero_of_mem_Ico (neg_le_centeredModulo hlam x) (centeredModulo_lt hlam x)

/-- At the lower endpoint `-λ` (`0 < λ`), `M_λ(-λ) = -λ`. -/
@[grind =]
theorem centeredModulo_neg_self {lam : ℝ} (hlam : 0 < lam) :
    centeredModulo lam (-lam) = -lam :=
  centeredModulo_eq_self le_rfl (by linarith)

/-! ### 3. Floor Representation and Quantization of the Residue -/

/-- Floor representation `R_λ(x) = 2 λ ⌊x / (2 λ) + 1 / 2⌋` of the modulo residue for `0 < λ`. -/
theorem moduloResidue_eq_two_mul_floor {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    moduloResidue lam x = 2 * lam * ⌊x / (2 * lam) + 1 / 2⌋ := by
  rw [moduloResidue_def, centeredModulo_def, Int.fract]
  field_simp
  ring

/-- For `0 < λ`, the modulo residue `R_λ(x)` is an integer multiple of `2 λ`. -/
theorem exists_int_moduloResidue_eq {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    ∃ k : ℤ, moduloResidue lam x = (k : ℝ) * (2 * lam) :=
  ⟨⌊x / (2 * lam) + 1 / 2⌋, by rw [moduloResidue_eq_two_mul_floor hlam x, mul_comm]⟩

/-- For `0 < λ`, the difference `R_λ(y) - R_λ(x)` between two modulo residues is an integer
multiple of `2 λ`. -/
theorem exists_int_sub_moduloResidue_eq {lam : ℝ} (hlam : 0 < lam) (x y : ℝ) :
    ∃ k : ℤ, moduloResidue lam y - moduloResidue lam x = (k : ℝ) * (2 * lam) := by
  obtain ⟨ky, hy⟩ := exists_int_moduloResidue_eq hlam y
  obtain ⟨kx, hx⟩ := exists_int_moduloResidue_eq hlam x
  refine ⟨ky - kx, ?_⟩
  rw [hy, hx, Int.cast_sub]
  ring

/-- Difference identity `M_λ(y) - M_λ(x) = (y - x) - (R_λ(y) - R_λ(x))`. -/
theorem sub_centeredModulo_eq_sub_moduloResidue (lam x y : ℝ) :
    centeredModulo lam y - centeredModulo lam x =
      (y - x) - (moduloResidue lam y - moduloResidue lam x) := by
  rw [moduloResidue_def, moduloResidue_def]
  ring

/-- For `0 < λ`, `M_λ(y) - M_λ(x)` differs from `y - x` by an integer multiple of `2 λ`. -/
theorem exists_int_sub_centeredModulo_eq {lam : ℝ} (hlam : 0 < lam) (x y : ℝ) :
    ∃ k : ℤ, centeredModulo lam y - centeredModulo lam x = (y - x) + (k : ℝ) * (2 * lam) := by
  obtain ⟨k, hk⟩ := exists_int_sub_moduloResidue_eq hlam x y
  refine ⟨-k, ?_⟩
  rw [sub_centeredModulo_eq_sub_moduloResidue, hk, Int.cast_neg]
  ring

/-! ### 4. Lattice Periodicity, Equivalence, and Scaling -/

/-- Lattice periodicity `M_λ(x + 2 k λ) = M_λ(x)` for all `k ∈ ℤ` and `0 < λ`. -/
@[simp, grind =]
theorem centeredModulo_add_int_mul {lam : ℝ} (hlam : 0 < lam) (x : ℝ) (k : ℤ) :
    centeredModulo lam (x + (k : ℝ) * (2 * lam)) = centeredModulo lam x := by
  simpa only [centeredModulo_eq_toIcoMod hlam] using
    _root_.toIcoMod_add_intCast_mul (show 0 < 2 * lam by positivity) (-lam) x k

/-- Lattice periodicity `M_λ(x - 2 k λ) = M_λ(x)` for all `k ∈ ℤ` and `0 < λ`. -/
@[simp, grind =]
theorem centeredModulo_sub_int_mul {lam : ℝ} (hlam : 0 < lam) (x : ℝ) (k : ℤ) :
    centeredModulo lam (x - (k : ℝ) * (2 * lam)) = centeredModulo lam x := by
  simpa [sub_eq_add_neg, neg_mul] using centeredModulo_add_int_mul hlam x (-k)

/-- Periodicity `M_λ(x + 2 λ) = M_λ(x)` of the centered modulo operator for `0 < λ`. -/
@[simp, grind =]
theorem centeredModulo_add_two_mul {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    centeredModulo lam (x + 2 * lam) = centeredModulo lam x := by
  simpa using centeredModulo_add_int_mul hlam x 1

/-- Periodicity `M_λ(x - 2 λ) = M_λ(x)` of the centered modulo operator for `0 < λ`. -/
@[simp, grind =]
theorem centeredModulo_sub_two_mul {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    centeredModulo lam (x - 2 * lam) = centeredModulo lam x := by
  simpa using centeredModulo_sub_int_mul hlam x 1

/-- At the upper threshold `λ` (`0 < λ`), `M_λ(λ) = -λ`. -/
@[simp, grind =]
theorem centeredModulo_self {lam : ℝ} (hlam : 0 < lam) :
    centeredModulo lam lam = -lam := by
  conv_lhs => arg 2; rw [show lam = -lam + 2 * lam by ring]
  rw [centeredModulo_add_two_mul hlam, centeredModulo_neg_self hlam]

/-- At the upper threshold `λ` (`0 < λ`), `R_λ(λ) = 2 λ`. -/
@[simp, grind =]
theorem moduloResidue_self {lam : ℝ} (hlam : 0 < lam) :
    moduloResidue lam lam = 2 * lam := by
  rw [moduloResidue_def, centeredModulo_self hlam]
  ring

/-- Lattice equivariance `R_λ(x + 2 k λ) = R_λ(x) + 2 k λ` of the modulo residue for `0 < λ`. -/
@[simp, grind =]
theorem moduloResidue_add_int_mul {lam : ℝ} (hlam : 0 < lam) (x : ℝ) (k : ℤ) :
    moduloResidue lam (x + (k : ℝ) * (2 * lam)) =
      moduloResidue lam x + (k : ℝ) * (2 * lam) := by
  rw [moduloResidue_def, centeredModulo_add_int_mul hlam, moduloResidue_def]
  ring

/-- Lattice equivariance `R_λ(x - 2 k λ) = R_λ(x) - 2 k λ` of the modulo residue for `0 < λ`. -/
@[simp, grind =]
theorem moduloResidue_sub_int_mul {lam : ℝ} (hlam : 0 < lam) (x : ℝ) (k : ℤ) :
    moduloResidue lam (x - (k : ℝ) * (2 * lam)) =
      moduloResidue lam x - (k : ℝ) * (2 * lam) := by
  rw [moduloResidue_def, centeredModulo_sub_int_mul hlam, moduloResidue_def]
  ring

/-- Idempotence `R_λ(R_λ(x)) = R_λ(x)` of the modulo residue operator for `0 < λ`. -/
@[simp, grind =]
theorem moduloResidue_moduloResidue {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    moduloResidue lam (moduloResidue lam x) = moduloResidue lam x := by
  obtain ⟨k, hk⟩ := exists_int_moduloResidue_eq hlam x
  rw [hk]
  simpa using moduloResidue_add_int_mul hlam 0 k

/-- Applying `Real.centeredModulo lam` to any modulo residue yields `0` for `0 < λ`. -/
@[simp, grind =]
theorem centeredModulo_moduloResidue {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    centeredModulo lam (moduloResidue lam x) = 0 := by
  obtain ⟨k, hk⟩ := exists_int_moduloResidue_eq hlam x
  rw [hk]
  simpa using centeredModulo_add_int_mul hlam 0 k

/-- For `0 < λ`, `M_λ(x) = M_λ(y)` if and only if `x - y` is an integer multiple of `2 λ`. -/
theorem centeredModulo_eq_iff {lam : ℝ} (hlam : 0 < lam) (x y : ℝ) :
    centeredModulo lam x = centeredModulo lam y ↔ ∃ k : ℤ, x - y = (k : ℝ) * (2 * lam) := by
  calc
    centeredModulo lam x = centeredModulo lam y ↔
        centeredModulo lam y = centeredModulo lam x := eq_comm
    _ ↔ ∃ k : ℤ, x - y = (k : ℝ) * (2 * lam) := by
      simpa only [centeredModulo_eq_toIcoMod hlam, zsmul_eq_mul] using
        _root_.toIcoMod_eq_toIcoMod (a := -lam) (b := y) (c := x)
          (show 0 < 2 * lam by positivity)

/-- Positive homogeneous scaling `M_{c λ}(c x) = c M_λ(x)` for `0 < c`. -/
theorem centeredModulo_mul_pos {c : ℝ} (hc : 0 < c) (lam x : ℝ) :
    centeredModulo (c * lam) (c * x) = c * centeredModulo lam x := by
  rw [centeredModulo_def, centeredModulo_def]
  have hdiv : (c * x) / (2 * (c * lam)) = x / (2 * lam) := by
    have hmul : 2 * (c * lam) = c * (2 * lam) := by ring
    rw [hmul, mul_div_mul_left _ _ hc.ne']
  rw [hdiv]
  ring

/-- Positive homogeneous scaling `R_{c λ}(c x) = c R_λ(x)` for `0 < c`. -/
theorem moduloResidue_mul_pos {c : ℝ} (hc : 0 < c) (lam x : ℝ) :
    moduloResidue (c * lam) (c * x) = c * moduloResidue lam x := by
  rw [moduloResidue_def, centeredModulo_mul_pos hc, moduloResidue_def]
  ring

/-! ### 5. Periodicity Preservation and First-Difference Increment Recovery -/

/-- Post-composing a `τ`-periodic function with `Real.centeredModulo lam` preserves
`τ`-periodicity. -/
theorem periodic_centeredModulo (lam : ℝ) {g : ℝ → ℝ} {τ : ℝ} (hg : Function.Periodic g τ) :
    Function.Periodic (fun t ↦ centeredModulo lam (g t)) τ := fun t ↦ by
  simp only [hg t]

/-- Post-composing a `τ`-periodic function with `Real.moduloResidue lam` preserves
`τ`-periodicity. -/
theorem periodic_moduloResidue (lam : ℝ) {g : ℝ → ℝ} {τ : ℝ} (hg : Function.Periodic g τ) :
    Function.Periodic (fun t ↦ moduloResidue lam (g t)) τ := fun t ↦ by
  simp only [moduloResidue_def, hg t]

/-- If `g` shifts by a fixed integer multiple of `2 λ` over `τ` (`0 < λ`), then
`t ↦ M_λ(g t)` is `τ`-periodic. -/
theorem periodic_centeredModulo_of_add_int_mul {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ} {τ : ℝ}
    (k : ℤ) (hg : ∀ t : ℝ, g (t + τ) = g t + (k : ℝ) * (2 * lam)) :
    Function.Periodic (fun t ↦ centeredModulo lam (g t)) τ := fun t ↦ by
  dsimp only
  rw [hg t, centeredModulo_add_int_mul hlam]

/-- Points within strict distance `2 λ` (`0 < λ`) that have equal centered modulo values
must coincide. -/
theorem abs_sub_le_of_centeredModulo_eq {lam : ℝ} (hlam : 0 < lam) {x y : ℝ}
    (hxy : |x - y| < 2 * lam) (hmod : centeredModulo lam x = centeredModulo lam y) : x = y := by
  obtain ⟨k, hk⟩ := (centeredModulo_eq_iff hlam x y).1 hmod
  have hk0 : k = 0 := by
    by_contra hne
    have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hge : 2 * lam ≤ |(k : ℝ) * (2 * lam)| := by
      rw [abs_mul, abs_of_pos (show 0 < 2 * lam by linarith)]
      exact le_mul_of_one_le_left (by linarith) habs
    rw [hk] at hxy
    linarith
  have hsub : x - y = 0 := by simp [hk, hk0]
  linarith

/-- First-difference identity `M_λ(M_λ(y) - M_λ(x)) = M_λ(y - x)` for all `x, y ∈ ℝ` and
`0 < λ`. -/
theorem centeredModulo_sub_centeredModulo {lam : ℝ} (hlam : 0 < lam) (x y : ℝ) :
    centeredModulo lam (centeredModulo lam y - centeredModulo lam x) =
      centeredModulo lam (y - x) := by
  obtain ⟨k, hk⟩ := exists_int_sub_moduloResidue_eq hlam x y
  rw [sub_centeredModulo_eq_sub_moduloResidue, hk, centeredModulo_sub_int_mul hlam]

/-- Exact increment recovery `M_λ(M_λ(y) - M_λ(x)) = y - x` whenever `y - x ∈ [-λ, λ)` and
`0 < λ`. -/
theorem centeredModulo_sub_centeredModulo_eq_sub {lam : ℝ} (hlam : 0 < lam) {x y : ℝ}
    (hlo : -lam ≤ y - x) (hhi : y - x < lam) :
    centeredModulo lam (centeredModulo lam y - centeredModulo lam x) = y - x := by
  rw [centeredModulo_sub_centeredModulo hlam, centeredModulo_eq_self hlo hhi]

/-! ### 6. Concrete Positive and Negative Witnesses -/

/-- Concrete folding witness under standard Lean axioms: for threshold `λ = 1`, the value
`7 / 2` outside `[-1, 1)` folds to `M_1(7 / 2) = -1 / 2` with residue `R_1(7 / 2) = 4`. -/
theorem centeredModulo_witness_fold :
    centeredModulo 1 (7 / 2) = -1 / 2 ∧
      moduloResidue 1 (7 / 2) = 4 ∧
      (7 / 2 : ℝ) = centeredModulo 1 (7 / 2) + moduloResidue 1 (7 / 2) := by
  have hmod : centeredModulo 1 (7 / 2) = -1 / 2 := by
    have hsplit : (7 / 2 : ℝ) = (-1 / 2) + ((2 : ℤ) : ℝ) * (2 * 1) := by norm_num
    rw [hsplit, centeredModulo_add_int_mul zero_lt_one,
      centeredModulo_eq_self (by norm_num) (by norm_num)]
  have hres : moduloResidue 1 (7 / 2) = 4 := by
    rw [moduloResidue_def, hmod]
    norm_num
  exact ⟨hmod, hres, eq_centeredModulo_add_moduloResidue 1 (7 / 2)⟩

/-- Concrete negative witness under standard Lean axioms: shifting any signal by `2 λ = 2`
alters every point value while leaving all centered modulo samples unchanged, so
`Real.centeredModulo 1` is non-injective. -/
theorem centeredModulo_shift_collision :
    (∀ t : ℝ, centeredModulo 1 (t + 2) = centeredModulo 1 t) ∧
      (∀ t : ℝ, t + 2 ≠ t) ∧
      ¬ Function.Injective (centeredModulo 1) := by
  have hshift : ∀ t : ℝ, centeredModulo 1 (t + 2) = centeredModulo 1 t := fun t ↦ by
    simpa using centeredModulo_add_int_mul zero_lt_one t 1
  refine ⟨hshift, fun t h ↦ by linarith, fun hinj ↦ ?_⟩
  have h0 : (0 : ℝ) + 2 = 0 := hinj (hshift 0)
  linarith

end Real
