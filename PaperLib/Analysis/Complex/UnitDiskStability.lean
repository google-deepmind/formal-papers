/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Order.Polynomial
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Unit-Disk Polynomial Stability, the Jury–Schur–Cohn Criterion, and Block-Triangular Schur Matrices

This module develops open and closed unit-disk root stability for real polynomials, the
Cayley–Möbius transform between the open unit disk and the open left half-plane, exact quadratic
and cubic Jury–Schur–Cohn criteria, and spectral/block-triangular/Frobenius-norm consequences for
`Matrix.IsSchurStable` (reusing `PaperLib.Analysis.ODE.RouthHurwitz`,
`PaperLib.Optimization.Control.DiscreteLyapunov.Stein`, and
`TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo`):

1. **Polynomial open and closed unit-disk stability and Cayley–Möbius bijection (`Polynomial`)**:
   `Polynomial.HasRootsInUnitDisk`, `Polynomial.HasRootsInClosedUnitDisk`, their `_def`/`_iff`
   APIs, evaluation at `1` and `-1`, the Cayley–Möbius equivalence
   `‖(w + 1) / (w - 1)‖ < 1 ↔ w.re < 0`, and its involutive inverse `(z + 1) / (z - 1)`.
2. **Quadratic and cubic Jury–Schur–Cohn criteria (`Polynomial`)**:
   exact bidirectional open- and closed-disk criteria
   (`Polynomial.hasRootsInUnitDisk_quadratic_iff`,
   `Polynomial.hasRootsInClosedUnitDisk_quadratic_iff`,
   `Polynomial.forall_norm_lt_one_of_quadratic_iff`,
   `Polynomial.forall_norm_le_one_of_quadratic_iff`, general-coefficient `a * z^2 + b * z + c`
   equivalences, `Polynomial.hasRootsInUnitDisk_cubic_iff`,
   `Polynomial.forall_norm_lt_one_of_cubic_iff`, and
   `Polynomial.hasRootsInUnitDisk_cubic_iff_minimal`).
3. **Matrix Schur stability, Neumann series, block triangular reduction, and low-dimensional Jury
   criteria (`Matrix`)**:
   public exponential Frobenius-norm decay `Matrix.IsSchurStable.exists_frobenius_pow_bound`,
   invertibility of `1 - A` (`isUnit_one_sub`, `det_one_sub_ne_zero`), Neumann series
   (`summable_pow`, `hasSum_pow_inv_one_sub`), characteristic-polynomial and eigenvalue
   equivalences (`Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk`,
   `Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one`,
   `Matrix.forall_eigenvalue_norm_le_one_iff_charpoly`), block-triangular reduction
   `Matrix.isSchurStable_fromBlocks_zero₁₂` and `Matrix.isSchurStable_fromBlocks_zero₂₁`, scalar
   `Fin 1` criterion `Matrix.isSchurStable_fin_one_iff`, open and closed `Fin 2` criteria
   (`Matrix.isSchurStable_fin_two_iff`, `Matrix.forall_eigenvalue_norm_lt_one_iff_fin_two`,
   `Matrix.forall_eigenvalue_norm_le_one_iff_fin_two`), and `Fin 3` Jury criterion
   `Matrix.isSchurStable_fin_three_iff_jury`.
4. **Non-vacuity and sharpness witnesses**:
   positive witnesses (`X ^ 3`, coupled `2 × 2` and `3 × 3` Schur-stable matrices) and negative
   sharpness witnesses isolating every quadratic and cubic Jury inequality individually via explicit
   unit-circle roots and unstable matrices.

## Main declarations

* `Polynomial.HasRootsInUnitDisk`, `Polynomial.HasRootsInClosedUnitDisk`,
  `Polynomial.hasRootsInUnitDisk_def`, `Polynomial.hasRootsInClosedUnitDisk_def`,
  `Polynomial.hasRootsInUnitDisk_iff`, `Polynomial.hasRootsInClosedUnitDisk_iff`,
  `Polynomial.HasRootsInUnitDisk.eval_one_ne_zero`,
  `Polynomial.HasRootsInUnitDisk.eval_neg_one_ne_zero`, `Polynomial.hasRootsInUnitDisk_mul_iff`,
  `Polynomial.hasRootsInClosedUnitDisk_mul_iff`,
  `Polynomial.HasRootsInUnitDisk.hasRootsInClosedUnitDisk`.
* `Polynomial.norm_cayley_lt_one_iff`, `Polynomial.re_cayley_neg_iff`,
  `Polynomial.cayley_ne_one`, `Polynomial.cayley_involutive`,
  `Polynomial.hasRootsInUnitDisk_quadratic_iff`,
  `Polynomial.hasRootsInClosedUnitDisk_quadratic_iff`,
  `Polynomial.forall_norm_lt_one_of_quadratic_iff`,
  `Polynomial.forall_norm_le_one_of_quadratic_iff`,
  `Polynomial.forall_norm_lt_one_of_pos_quadratic_iff`,
  `Polynomial.forall_norm_le_one_of_pos_quadratic_iff`, `Polynomial.norm_lt_one_of_pos_quadratic`,
  `Polynomial.norm_le_one_of_pos_quadratic`, `Polynomial.hasRootsInUnitDisk_cubic_iff`,
  `Polynomial.forall_norm_lt_one_of_cubic_iff`, `Polynomial.hasRootsInUnitDisk_cubic_iff_minimal`.
* `Matrix.IsSchurStable.exists_frobenius_pow_bound`, `Matrix.IsSchurStable.summable_pow`,
  `Matrix.IsSchurStable.isUnit_one_sub`, `Matrix.IsSchurStable.det_one_sub_ne_zero`,
  `Matrix.IsSchurStable.hasSum_pow_inv_one_sub`,
  `Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk`,
  `Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one`,
  `Matrix.forall_eigenvalue_norm_le_one_iff_charpoly`,
  `Matrix.isSchurStable_fromBlocks_zero₁₂`, `Matrix.isSchurStable_fromBlocks_zero₂₁`,
  `Matrix.isSchurStable_fin_one_iff`, `Matrix.isSchurStable_fin_two_iff`,
  `Matrix.forall_eigenvalue_norm_lt_one_iff_fin_two`,
  `Matrix.forall_det_sub_norm_lt_one_iff_fin_two`,
  `Matrix.forall_eigenvalue_norm_le_one_iff_fin_two`,
  `Matrix.forall_det_sub_norm_le_one_iff_fin_two`, `Matrix.isSchurStable_fin_three_iff_jury`.
* `Polynomial.exists_hasRootsInUnitDisk_cubic_witnesses`,
  `Polynomial.exists_not_hasRootsInUnitDisk_cubic_sharpness`,
  `Polynomial.exists_hasRootsInClosedUnitDisk_quadratic_sharpness`,
  `Matrix.exists_isSchurStable_fin_two_witnesses`,
  `Matrix.exists_isSchurStable_fin_three_witnesses`.

## References

* Yogesh Trivedi, Ram Singh, Anushaya Mohapatra, *The evolutionary stability of partial
  migration with Allee effects*, arXiv:2203.00321 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Polynomial
open scoped Topology Matrix

/-! ### 1. Polynomial Unit-Disk Stability and Cayley–Möbius Transform -/

namespace Polynomial

section UnitDiskStability

/-- A real polynomial `p : ℝ[X]` has all complex roots strictly inside the open unit disk
(`p.HasRootsInUnitDisk`) if every `z : ℂ` with `aeval z p = 0` satisfies `‖z‖ < 1`. -/
def HasRootsInUnitDisk (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ < 1

/-- Definitional equality for `Polynomial.HasRootsInUnitDisk`. -/
theorem hasRootsInUnitDisk_def (p : ℝ[X]) :
    p.HasRootsInUnitDisk = ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ < 1 := rfl

/-- `p.HasRootsInUnitDisk` holds iff every complex root `z` of `p` satisfies `‖z‖ < 1`. -/
@[simp, grind =]
theorem hasRootsInUnitDisk_iff {p : ℝ[X]} :
    p.HasRootsInUnitDisk ↔ ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ < 1 := Iff.rfl

private lemma aeval_ofReal_eq_zero_iff (p : ℝ[X]) (r : ℝ) :
    Polynomial.aeval (r : ℂ) p = 0 ↔ p.eval r = 0 := by
  have hcast :
      Polynomial.aeval (r : ℂ) p = algebraMap ℝ ℂ (p.eval r) := by
    change Polynomial.aeval (algebraMap ℝ ℂ r) p = _
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id]
  rw [hcast, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]

/-- If `p` has all complex roots inside the open unit disk, then `p.eval 1 ≠ 0`. -/
theorem HasRootsInUnitDisk.eval_one_ne_zero {p : ℝ[X]} (hp : p.HasRootsInUnitDisk) :
    p.eval 1 ≠ 0 := by
  intro h1
  have hlt : ‖(1 : ℂ)‖ < 1 :=
    hp 1 (by simpa only [Complex.ofReal_one] using (aeval_ofReal_eq_zero_iff p 1).mpr h1)
  simp at hlt

/-- If `p` has all complex roots inside the open unit disk, then `p.eval (-1) ≠ 0`. -/
theorem HasRootsInUnitDisk.eval_neg_one_ne_zero {p : ℝ[X]} (hp : p.HasRootsInUnitDisk) :
    p.eval (-1) ≠ 0 := by
  intro hm1
  have hlt : ‖(-1 : ℂ)‖ < 1 :=
    hp (-1) (by
      simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
        (aeval_ofReal_eq_zero_iff p (-1)).mpr hm1)
  simp at hlt

/-- A product `p * q` of real polynomials has all complex roots inside the open unit disk if and
only if both `p` and `q` do. -/
@[grind =]
theorem hasRootsInUnitDisk_mul_iff {p q : ℝ[X]} :
    (p * q).HasRootsInUnitDisk ↔ p.HasRootsInUnitDisk ∧ q.HasRootsInUnitDisk := by
  simp only [hasRootsInUnitDisk_iff, map_mul, mul_eq_zero]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
    fun ⟨hp, hq⟩ z hz ↦ hz.elim (hp z) (hq z)⟩

/-- A real polynomial `p : ℝ[X]` has all complex roots in the closed unit disk
(`p.HasRootsInClosedUnitDisk`) if every `z : ℂ` with `aeval z p = 0` satisfies `‖z‖ ≤ 1`. -/
def HasRootsInClosedUnitDisk (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ ≤ 1

/-- Definitional equality for `Polynomial.HasRootsInClosedUnitDisk`. -/
theorem hasRootsInClosedUnitDisk_def (p : ℝ[X]) :
    p.HasRootsInClosedUnitDisk = ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ ≤ 1 := rfl

/-- `p.HasRootsInClosedUnitDisk` holds iff every complex root `z` of `p` satisfies `‖z‖ ≤ 1`. -/
@[simp, grind =]
theorem hasRootsInClosedUnitDisk_iff {p : ℝ[X]} :
    p.HasRootsInClosedUnitDisk ↔ ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ ≤ 1 := Iff.rfl

/-- Every open unit-disk polynomial has all complex roots inside the closed unit disk. -/
theorem HasRootsInUnitDisk.hasRootsInClosedUnitDisk {p : ℝ[X]} (hp : p.HasRootsInUnitDisk) :
    p.HasRootsInClosedUnitDisk := fun z hz ↦ (hp z hz).le

/-- A product `p * q` of real polynomials has all complex roots inside the closed unit disk if and
only if both `p` and `q` do. -/
@[grind =]
theorem hasRootsInClosedUnitDisk_mul_iff {p q : ℝ[X]} :
    (p * q).HasRootsInClosedUnitDisk ↔
      p.HasRootsInClosedUnitDisk ∧ q.HasRootsInClosedUnitDisk := by
  simp only [hasRootsInClosedUnitDisk_iff, map_mul, mul_eq_zero]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
    fun ⟨hp, hq⟩ z hz ↦ hz.elim (hp z) (hq z)⟩

/-- **Cayley–Möbius transform from the left half-plane to the open unit disk**: for every
`w : ℂ` with `w ≠ 1`, `‖(w + 1) / (w - 1)‖ < 1` if and only if `w.re < 0`. -/
theorem norm_cayley_lt_one_iff {w : ℂ} (hw : w ≠ 1) :
    ‖(w + 1) / (w - 1)‖ < 1 ↔ w.re < 0 := by
  have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have hden_pos : 0 < ‖w - 1‖ := norm_pos_iff.mpr hsub
  rw [norm_div, div_lt_one hden_pos, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, add_zero, sub_zero]
  constructor <;> intro h <;> nlinarith

/-- **Inverse Cayley–Möbius transform from the open unit disk to the left half-plane**: for every
`z : ℂ` with `z ≠ 1`, `((z + 1) / (z - 1)).re < 0` if and only if `‖z‖ < 1`. -/
theorem re_cayley_neg_iff {z : ℂ} (hz : z ≠ 1) :
    ((z + 1) / (z - 1)).re < 0 ↔ ‖z‖ < 1 := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hinv_ne : (z + 1) / (z - 1) ≠ 1 := by
    intro heq
    have h1 : z + 1 = z - 1 := (div_eq_iff hsub).mp heq |>.trans (one_mul _)
    have h2 : (2 : ℂ) = 0 := by linear_combination h1
    exact two_ne_zero h2
  have hvol : ((z + 1) / (z - 1) + 1) / ((z + 1) / (z - 1) - 1) = z := by
    field_simp [hsub]
    ring
  rw [← norm_cayley_lt_one_iff hinv_ne, hvol]

/-- **Involutivity of the Cayley–Möbius transform**: for every `z : ℂ` with `z ≠ 1`,
`((z + 1) / (z - 1) + 1) / ((z + 1) / (z - 1) - 1) = z`. -/
theorem cayley_involutive {z : ℂ} (hz : z ≠ 1) :
    ((z + 1) / (z - 1) + 1) / ((z + 1) / (z - 1) - 1) = z := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  field_simp [hsub]
  ring

/-- **Punctured-plane preservation under the Cayley–Möbius transform**: for every `z : ℂ` with
`z ≠ 1`, `(z + 1) / (z - 1) ≠ 1`. -/
theorem cayley_ne_one {z : ℂ} (hz : z ≠ 1) : (z + 1) / (z - 1) ≠ 1 := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  intro heq
  have h1 : z + 1 = z - 1 := by simpa [one_mul] using (div_eq_iff hsub).mp heq
  have h2 : (2 : ℂ) = 0 := by linear_combination h1
  exact two_ne_zero h2

/-! ### 2. Quadratic and Cubic Jury–Schur–Cohn Criteria -/

private lemma forall_re_neg_of_quadratic_iff (p q : ℝ) :
    (∀ w : ℂ, w ^ 2 + (p : ℂ) * w + (q : ℂ) = 0 → w.re < 0) ↔ 0 < p ∧ 0 < q := by
  have hcubic := forall_re_neg_of_cubic_iff (p + 1) (p + q) q
  have hfac (w : ℂ) :
      w ^ 3 + ((p + 1 : ℝ) : ℂ) * w ^ 2 + ((p + q : ℝ) : ℂ) * w + (q : ℂ) =
        (w + 1) * (w ^ 2 + (p : ℂ) * w + (q : ℂ)) := by
    push_cast; ring
  constructor
  · intro hquad
    have hall : ∀ w : ℂ,
        w ^ 3 + ((p + 1 : ℝ) : ℂ) * w ^ 2 + ((p + q : ℝ) : ℂ) * w + (q : ℂ) = 0 →
          w.re < 0 := by
      intro w hw
      rw [hfac w, mul_eq_zero] at hw
      rcases hw with h1 | h2
      · have hw1 : w = -1 := eq_neg_of_add_eq_zero_left h1
        rw [hw1]; norm_num
      · exact hquad w h2
    obtain ⟨h₁, h₂, h₃, hprod⟩ := hcubic.mp hall
    have hp : 0 < p := by nlinarith
    exact ⟨hp, h₃⟩
  · rintro ⟨hp, hq⟩ w hw
    have hcond : 0 < p + 1 ∧ 0 < p + q ∧ 0 < q ∧ q < (p + 1) * (p + q) := by
      refine ⟨by linarith, by linarith, hq, by nlinarith⟩
    exact hcubic.mpr hcond w (by rw [hfac w, hw, mul_zero])

private lemma monic_eval_one_nonneg_of_hasRootsInClosedUnitDisk {p : ℝ[X]} (hmon : p.Monic)
    (hp : p.HasRootsInClosedUnitDisk) : 0 ≤ p.eval 1 := by
  by_contra hlt
  push Not at hlt
  have htend : Tendsto (fun x : ℝ ↦ p.eval x) atTop atTop := by
    rcases eq_or_ne p.natDegree 0 with hd0 | hdne
    · have hp1 : p = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
        simpa [Polynomial.leadingCoeff, hd0] using congrArg C hmon.leadingCoeff
      rw [hp1, eval_one] at hlt
      linarith
    · exact p.tendsto_atTop_of_leadingCoeff_nonneg
        (by
          rw [Polynomial.degree_eq_natDegree hmon.ne_zero]
          exact_mod_cast Nat.pos_of_ne_zero hdne)
        (by rw [hmon.leadingCoeff]; exact zero_le_one)
  obtain ⟨b, hb1, hbp⟩ : ∃ b : ℝ, 1 ≤ b ∧ 0 ≤ p.eval b := by
    have hge := (tendsto_atTop.mp htend 0).and (eventually_ge_atTop (1 : ℝ))
    obtain ⟨b, hbp, hb1⟩ := hge.exists
    exact ⟨b, hb1, hbp⟩
  have hcont : ContinuousOn (fun x : ℝ ↦ p.eval x) (Set.Icc 1 b) :=
    p.continuousOn
  obtain ⟨r, hr_mem, hr0⟩ :=
    intermediate_value_Icc hb1 hcont ⟨hlt.le, hbp⟩
  have hr_gt : 1 < r := lt_of_le_of_ne hr_mem.1 fun h1 ↦ by rw [← h1] at hr0; linarith
  have hle : ‖(r : ℂ)‖ ≤ 1 := hp (r : ℂ) ((aeval_ofReal_eq_zero_iff p r).mpr hr0)
  have hrabs : |r| ≤ 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hle
  linarith [(abs_le.mp hrabs).2]

private lemma monic_eval_one_pos_of_hasRootsInUnitDisk {p : ℝ[X]} (hmon : p.Monic)
    (hp : p.HasRootsInUnitDisk) : 0 < p.eval 1 :=
  lt_of_le_of_ne
    (monic_eval_one_nonneg_of_hasRootsInClosedUnitDisk hmon hp.hasRootsInClosedUnitDisk)
    hp.eval_one_ne_zero.symm

/-- **Quadratic Jury / Schur–Cohn criterion**: a real monic quadratic `X ^ 2 + C a₁ * X + C a₀`
has all complex roots strictly inside the open unit disk if and only if `0 < 1 + a₁ + a₀`,
`0 < 1 - a₁ + a₀`, and `|a₀| < 1`. -/
theorem hasRootsInUnitDisk_quadratic_iff (a₁ a₀ : ℝ) :
    (X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk ↔
      0 < 1 + a₁ + a₀ ∧ 0 < 1 - a₁ + a₀ ∧ |a₀| < 1 := by
  let p : ℝ[X] := X ^ 2 + C a₁ * X + C a₀
  have haeval (z : ℂ) : aeval z p = z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) := by
    simp only [p, map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl
  have htrans (w : ℂ) (hw : w ≠ 1) :
      (w - 1) ^ 2 * (((w + 1) / (w - 1)) ^ 2 + (a₁ : ℂ) * ((w + 1) / (w - 1)) + (a₀ : ℂ)) =
        ((1 + a₁ + a₀ : ℝ) : ℂ) * w ^ 2 + ((2 * (1 - a₀) : ℝ) : ℂ) * w +
          ((1 - a₁ + a₀ : ℝ) : ℂ) := by
    have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw
    push_cast
    field_simp [hsub]
    ring
  set c₂ : ℝ := 1 + a₁ + a₀
  set c₁ : ℝ := 2 * (1 - a₀)
  set c₀ : ℝ := 1 - a₁ + a₀
  have hcond_iff :
      (0 < c₂ ∧ 0 < c₁ / c₂ ∧ 0 < c₀ / c₂) ↔ 0 < 1 + a₁ + a₀ ∧ 0 < 1 - a₁ + a₀ ∧ |a₀| < 1 := by
    constructor
    · rintro ⟨hc₂, hc₁, hc₀⟩
      have h1 : 0 < c₁ := (div_pos_iff_of_pos_right hc₂).mp hc₁
      have h0 : 0 < c₀ := (div_pos_iff_of_pos_right hc₂).mp hc₀
      refine ⟨hc₂, h0, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> (dsimp [c₂, c₁, c₀] at *; linarith)
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨h3l, h3u⟩ := abs_lt.mp h3
      have hc₂ : 0 < c₂ := h1
      have hc₁ : 0 < c₁ := by dsimp [c₁]; linarith
      have hc₀ : 0 < c₀ := h2
      exact ⟨hc₂, div_pos hc₁ hc₂, div_pos hc₀ hc₂⟩
  rw [← hcond_iff]
  constructor
  · intro hdisk
    have hmon : p.Monic := by
      dsimp [p]
      have hdeg : (C a₁ * X + C a₀ : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by
        rw [natDegree_X_pow]; compute_degree!
      simpa only [add_assoc] using (monic_X_pow 2).add_of_left (degree_lt_degree hdeg)
    have hp1_pos : 0 < c₂ := by
      have hpos := monic_eval_one_pos_of_hasRootsInUnitDisk hmon hdisk
      have hev1 : p.eval 1 = c₂ := by
        simp only [p, c₂, eval_add, eval_mul, eval_pow, eval_X, eval_C, one_pow, mul_one]
      rwa [hev1] at hpos
    refine ⟨hp1_pos, ?_⟩
    rw [← forall_re_neg_of_quadratic_iff (c₁ / c₂) (c₀ / c₂)]
    intro w hw
    have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp1_pos.ne'
    have hq0 : (c₂ : ℂ) * w ^ 2 + (c₁ : ℂ) * w + (c₀ : ℂ) = 0 := by
      have hmul := congrArg ((c₂ : ℂ) * ·) hw
      simp only [mul_zero, Complex.ofReal_div] at hmul
      field_simp [hc₂C] at hmul
      linear_combination hmul
    have hw_ne : w ≠ 1 := by
      intro h1
      rw [h1] at hq0
      have hsum : (c₂ : ℂ) * 1 ^ 2 + (c₁ : ℂ) * 1 + (c₀ : ℂ) = (4 : ℂ) := by
        dsimp [c₂, c₁, c₀]; push_cast; ring
      rw [hsum] at hq0
      exact (by norm_num : (4 : ℂ) ≠ 0) hq0
    have hz0 : aeval ((w + 1) / (w - 1)) p = 0 := by
      rw [haeval]
      have hmul := htrans w hw_ne
      rw [hq0] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hw_ne))
    exact (norm_cayley_lt_one_iff hw_ne).mp (hdisk _ hz0)
  · rintro ⟨hc₂, hq1, hq0⟩ z hz
    rw [haeval] at hz
    have hz_ne : z ≠ 1 := by
      intro h1
      rw [h1] at hz
      have hc₂_eq : (1 : ℂ) ^ 2 + (a₁ : ℂ) * 1 + (a₀ : ℂ) = (c₂ : ℂ) := by
        dsimp [c₂]; push_cast; ring
      rw [hc₂_eq] at hz
      exact (Complex.ofReal_ne_zero.mpr hc₂.ne') hz
    set w : ℂ := (z + 1) / (z - 1)
    have hw_ne : w ≠ 1 := cayley_ne_one hz_ne
    have hvol : (w + 1) / (w - 1) = z := cayley_involutive hz_ne
    have hpoly : (c₂ : ℂ) * w ^ 2 + (c₁ : ℂ) * w + (c₀ : ℂ) = 0 := by
      have htr := htrans w hw_ne
      rw [hvol, hz, mul_zero] at htr
      exact htr.symm
    have hmonic : w ^ 2 + ((c₁ / c₂ : ℝ) : ℂ) * w + ((c₀ / c₂ : ℝ) : ℂ) = 0 := by
      have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂.ne'
      apply mul_left_cancel₀ hc₂C
      rw [mul_zero]
      push_cast
      field_simp [hc₂C]
      linear_combination hpoly
    have hw_re : w.re < 0 :=
      (forall_re_neg_of_quadratic_iff (c₁ / c₂) (c₀ / c₂)).mpr ⟨hq1, hq0⟩ w hmonic
    exact (re_cayley_neg_iff hz_ne).mp hw_re

/-- **Quadratic Jury / Schur–Cohn criterion (direct complex-root form)**: every complex root `z`
of `z ^ 2 + a₁ * z + a₀ = 0` satisfies `‖z‖ < 1` if and only if `0 < 1 + a₁ + a₀`,
`0 < 1 - a₁ + a₀`, and `|a₀| < 1`. -/
theorem forall_norm_lt_one_of_quadratic_iff (a₁ a₀ : ℝ) :
    (∀ z : ℂ, z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
      0 < 1 + a₁ + a₀ ∧ 0 < 1 - a₁ + a₀ ∧ |a₀| < 1 := by
  have heq : ∀ z : ℂ,
      aeval z (X ^ 2 + C a₁ * X + C a₀) = z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) := fun z ↦ by
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl
  simpa only [hasRootsInUnitDisk_iff, heq] using hasRootsInUnitDisk_quadratic_iff a₁ a₀

/-- **Closed unit-disk quadratic Jury / Schur–Cohn criterion**: a real monic quadratic
`X ^ 2 + C a₁ * X + C a₀` has all complex roots in the closed unit disk `‖z‖ ≤ 1` if and only if
`0 ≤ 1 + a₁ + a₀`, `0 ≤ 1 - a₁ + a₀`, and `|a₀| ≤ 1`. -/
theorem hasRootsInClosedUnitDisk_quadratic_iff (a₁ a₀ : ℝ) :
    (X ^ 2 + C a₁ * X + C a₀).HasRootsInClosedUnitDisk ↔
      0 ≤ 1 + a₁ + a₀ ∧ 0 ≤ 1 - a₁ + a₀ ∧ |a₀| ≤ 1 := by
  let p : ℝ[X] := X ^ 2 + C a₁ * X + C a₀
  have hmon : ∀ b₁ b₀ : ℝ, (X ^ 2 + C b₁ * X + C b₀).Monic := fun b₁ b₀ ↦ by
    have hdeg : (C b₁ * X + C b₀ : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by
      rw [natDegree_X_pow]; compute_degree!
    simpa only [add_assoc] using (monic_X_pow 2).add_of_left (degree_lt_degree hdeg)
  have haeval : ∀ (b₁ b₀ : ℝ) (z : ℂ),
      aeval z (X ^ 2 + C b₁ * X + C b₀) = z ^ 2 + (b₁ : ℂ) * z + (b₀ : ℂ) := fun b₁ b₀ z ↦ by
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl
  constructor
  · intro hdisk
    have hp1 : 0 ≤ 1 + a₁ + a₀ := by
      have h := monic_eval_one_nonneg_of_hasRootsInClosedUnitDisk (hmon a₁ a₀) hdisk
      simpa [eval_add, eval_mul, eval_pow, eval_X, eval_C] using h
    have hq : (X ^ 2 + C (-a₁) * X + C a₀).HasRootsInClosedUnitDisk := by
      rw [hasRootsInClosedUnitDisk_iff]
      intro z hz
      rw [haeval] at hz
      have hneg : aeval (-z) p = 0 := by
        rw [haeval]
        push_cast at hz
        linear_combination hz
      simpa only [norm_neg] using hdisk (-z) hneg
    have hpm1 : 0 ≤ 1 - a₁ + a₀ := by
      have h := monic_eval_one_nonneg_of_hasRootsInClosedUnitDisk (hmon (-a₁) a₀) hq
      have hev : (X ^ 2 + C (-a₁) * X + C a₀).eval 1 = 1 - a₁ + a₀ := by
        simp [eval_add, eval_mul, eval_pow, eval_X, eval_C]; ring
      rwa [hev] at h
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((a₁ : ℂ) ^ 2 - 4 * (a₀ : ℂ)) two_pos
    let r₁ : ℂ := (-(a₁ : ℂ) + s) / 2
    let r₂ : ℂ := (-(a₁ : ℂ) - s) / 2
    have hsq : s ^ 2 = (a₁ : ℂ) ^ 2 - 4 * (a₀ : ℂ) := by simpa using hs
    have hr₁ : aeval r₁ p = 0 := by
      rw [haeval]
      have hcalc : r₁ ^ 2 + (a₁ : ℂ) * r₁ + (a₀ : ℂ) =
          (s ^ 2 - ((a₁ : ℂ) ^ 2 - 4 * (a₀ : ℂ))) / 4 := by
        dsimp only [r₁]; ring
      rw [hcalc, hsq, sub_self, zero_div]
    have hr₂ : aeval r₂ p = 0 := by
      rw [haeval]
      have hcalc : r₂ ^ 2 + (a₁ : ℂ) * r₂ + (a₀ : ℂ) =
          (s ^ 2 - ((a₁ : ℂ) ^ 2 - 4 * (a₀ : ℂ))) / 4 := by
        dsimp only [r₂]; ring
      rw [hcalc, hsq, sub_self, zero_div]
    have hprod : r₁ * r₂ = (a₀ : ℂ) := by
      have hcalc : r₁ * r₂ = (a₀ : ℂ) - (s ^ 2 - ((a₁ : ℂ) ^ 2 - 4 * (a₀ : ℂ))) / 4 := by
        dsimp only [r₁, r₂]; ring
      rw [hcalc, hsq, sub_self, zero_div, sub_zero]
    have hle₁ : ‖r₁‖ ≤ 1 := hdisk r₁ hr₁
    have hle₂ : ‖r₂‖ ≤ 1 := hdisk r₂ hr₂
    have ha₀ : |a₀| ≤ 1 := by
      have hnorm : |a₀| = ‖r₁‖ * ‖r₂‖ := by
        rw [← norm_mul, hprod, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm]
      exact (mul_le_of_le_one_left (norm_nonneg r₂) hle₁).trans hle₂
    exact ⟨hp1, hpm1, ha₀⟩
  · rintro ⟨h1, h2, h3⟩
    rw [hasRootsInClosedUnitDisk_iff]
    intro z hz
    rw [haeval] at hz
    by_contra hlt
    push Not at hlt
    let R : ℝ := (1 + ‖z‖) / 2
    have hR_gt : 1 < R := by dsimp only [R]; linarith
    have hR_lt : R < ‖z‖ := by dsimp only [R]; linarith
    have hR_pos : 0 < R := zero_lt_one.trans hR_gt
    have ha₀_le : a₀ ≤ 1 := (abs_le.mp h3).2
    have hcond : 0 < 1 + a₁ / R + a₀ / R ^ 2 ∧ 0 < 1 - a₁ / R + a₀ / R ^ 2 ∧
        |a₀ / R ^ 2| < 1 := by
      have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
      have hnum_pos : 0 < (R - 1) * (R - a₀) := mul_pos (by linarith) (by linarith)
      refine ⟨?_, ?_, ?_⟩
      · have hid : 1 + a₁ / R + a₀ / R ^ 2 =
            (R * (1 + a₁ + a₀) + (R - 1) * (R - a₀)) / R ^ 2 := by
          field_simp [hR_pos.ne']; ring
        rw [hid]
        exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg hR_pos.le h1) hnum_pos) hR2_pos
      · have hid : 1 - a₁ / R + a₀ / R ^ 2 =
            (R * (1 - a₁ + a₀) + (R - 1) * (R - a₀)) / R ^ 2 := by
          field_simp [hR_pos.ne']; ring
        rw [hid]
        exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg hR_pos.le h2) hnum_pos) hR2_pos
      · rw [abs_div, abs_of_pos hR2_pos, div_lt_one hR2_pos]
        exact h3.trans_lt (by nlinarith)
    have hscaled : (z / (R : ℂ)) ^ 2 + ((a₁ / R : ℝ) : ℂ) * (z / (R : ℂ)) +
        ((a₀ / R ^ 2 : ℝ) : ℂ) = 0 := by
      have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      push_cast
      have hid : (z / (R : ℂ)) ^ 2 + (a₁ : ℂ) / (R : ℂ) * (z / (R : ℂ)) +
          (a₀ : ℂ) / (R : ℂ) ^ 2 =
          (z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ)) / (R : ℂ) ^ 2 := by
        field_simp [hRC]
      rw [hid, hz, zero_div]
    have hw_lt := (forall_norm_lt_one_of_quadratic_iff (a₁ / R) (a₀ / R ^ 2)).mpr hcond
      (z / (R : ℂ)) hscaled
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, div_lt_one hR_pos]
      at hw_lt
    linarith

/-- **Closed unit-disk quadratic Jury criterion (direct complex-root form)**: every complex root
`z` of `z ^ 2 + a₁ * z + a₀ = 0` satisfies `‖z‖ ≤ 1` if and only if `0 ≤ 1 + a₁ + a₀`,
`0 ≤ 1 - a₁ + a₀`, and `|a₀| ≤ 1`. -/
theorem forall_norm_le_one_of_quadratic_iff (a₁ a₀ : ℝ) :
    (∀ z : ℂ, z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ ≤ 1) ↔
      0 ≤ 1 + a₁ + a₀ ∧ 0 ≤ 1 - a₁ + a₀ ∧ |a₀| ≤ 1 := by
  have heq : ∀ z : ℂ,
      aeval z (X ^ 2 + C a₁ * X + C a₀) = z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) := fun z ↦ by
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl
  simpa only [hasRootsInClosedUnitDisk_iff, heq] using hasRootsInClosedUnitDisk_quadratic_iff a₁ a₀

/-- **General positive-leading-coefficient quadratic open unit-disk criterion**: for `0 < a`, every
complex root `z` of `a * z ^ 2 + b * z + c = 0` satisfies `‖z‖ < 1` if and only if
`0 < a + b + c`, `0 < a - b + c`, and `|c| < a`. -/
theorem forall_norm_lt_one_of_pos_quadratic_iff {a b c : ℝ} (ha : 0 < a) :
    (∀ z : ℂ, (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔
      0 < a + b + c ∧ 0 < a - b + c ∧ |c| < a := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hnorm_eq : ∀ z : ℂ,
      (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 ↔
        z ^ 2 + ((b / a : ℝ) : ℂ) * z + ((c / a : ℝ) : ℂ) = 0 := fun z ↦ by
    push_cast
    have hid : z ^ 2 + (b : ℂ) / (a : ℂ) * z + (c : ℂ) / (a : ℂ) =
        ((a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ)) / (a : ℂ) := by
      field_simp [haC]
    rw [hid, div_eq_zero_iff, or_iff_left haC]
  have hcond_eq :
      (0 < 1 + b / a + c / a ∧ 0 < 1 - b / a + c / a ∧ |c / a| < 1) ↔
        0 < a + b + c ∧ 0 < a - b + c ∧ |c| < a := by
    have h1 : 1 + b / a + c / a = (a + b + c) / a := by field_simp [ha.ne']
    have h2 : 1 - b / a + c / a = (a - b + c) / a := by field_simp [ha.ne']
    rw [h1, h2, abs_div, abs_of_pos ha, div_pos_iff_of_pos_right ha, div_pos_iff_of_pos_right ha,
      div_lt_one ha]
  simp_rw [hnorm_eq]
  exact (forall_norm_lt_one_of_quadratic_iff (b / a) (c / a)).trans hcond_eq

/-- **General positive-leading-coefficient quadratic closed unit-disk criterion**: for `0 < a`,
every complex root `z` of `a * z ^ 2 + b * z + c = 0` satisfies `‖z‖ ≤ 1` if and only if
`0 ≤ a + b + c`, `0 ≤ a - b + c`, and `|c| ≤ a`. -/
theorem forall_norm_le_one_of_pos_quadratic_iff {a b c : ℝ} (ha : 0 < a) :
    (∀ z : ℂ, (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ ≤ 1) ↔
      0 ≤ a + b + c ∧ 0 ≤ a - b + c ∧ |c| ≤ a := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hnorm_eq : ∀ z : ℂ,
      (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 ↔
        z ^ 2 + ((b / a : ℝ) : ℂ) * z + ((c / a : ℝ) : ℂ) = 0 := fun z ↦ by
    push_cast
    have hid : z ^ 2 + (b : ℂ) / (a : ℂ) * z + (c : ℂ) / (a : ℂ) =
        ((a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ)) / (a : ℂ) := by
      field_simp [haC]
    rw [hid, div_eq_zero_iff, or_iff_left haC]
  have hcond_eq :
      (0 ≤ 1 + b / a + c / a ∧ 0 ≤ 1 - b / a + c / a ∧ |c / a| ≤ 1) ↔
        0 ≤ a + b + c ∧ 0 ≤ a - b + c ∧ |c| ≤ a := by
    have h1 : 1 + b / a + c / a = (a + b + c) / a := by field_simp [ha.ne']
    have h2 : 1 - b / a + c / a = (a - b + c) / a := by field_simp [ha.ne']
    rw [h1, h2, abs_div, abs_of_pos ha, div_nonneg_iff, div_nonneg_iff, div_le_one ha]
    constructor
    · rintro ⟨⟨h1n, _⟩ | ⟨_, ha_le⟩, ⟨h2n, _⟩ | ⟨_, ha_le'⟩, h3⟩
      · exact ⟨h1n, h2n, h3⟩
      · linarith
      · linarith
      · linarith
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Or.inl ⟨h1, ha.le⟩, Or.inl ⟨h2, ha.le⟩, h3⟩
  simp_rw [hnorm_eq]
  exact (forall_norm_le_one_of_quadratic_iff (b / a) (c / a)).trans hcond_eq

/-- Forward implication of `Polynomial.forall_norm_lt_one_of_pos_quadratic_iff` at a given root. -/
theorem norm_lt_one_of_pos_quadratic {a b c : ℝ} (ha : 0 < a) (h1 : 0 < a + b + c)
    (h2 : 0 < a - b + c) (h3 : |c| < a) {z : ℂ}
    (hz : (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) : ‖z‖ < 1 :=
  (forall_norm_lt_one_of_pos_quadratic_iff ha).mpr ⟨h1, h2, h3⟩ z hz

/-- Forward implication of `Polynomial.forall_norm_le_one_of_pos_quadratic_iff` at a given root. -/
theorem norm_le_one_of_pos_quadratic {a b c : ℝ} (ha : 0 < a) (h1 : 0 ≤ a + b + c)
    (h2 : 0 ≤ a - b + c) (h3 : |c| ≤ a) {z : ℂ}
    (hz : (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) : ‖z‖ ≤ 1 :=
  (forall_norm_le_one_of_pos_quadratic_iff ha).mpr ⟨h1, h2, h3⟩ z hz

/-- **Cubic Jury / Schur–Cohn criterion**: a real monic cubic
`X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀` has all complex roots strictly inside the open unit disk
if and only if:
1. `0 < 1 + a₂ + a₁ + a₀` (`p(1) > 0`),
2. `-1 + a₂ - a₁ + a₀ < 0` (`p(-1) < 0`),
3. `|a₀| < 1`, and
4. `|a₀ * a₂ - a₁| < 1 - a₀ ^ 2`. -/
theorem hasRootsInUnitDisk_cubic_iff (a₂ a₁ a₀ : ℝ) :
    (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk ↔
      0 < 1 + a₂ + a₁ + a₀ ∧ -1 + a₂ - a₁ + a₀ < 0 ∧ |a₀| < 1 ∧
        |a₀ * a₂ - a₁| < 1 - a₀ ^ 2 := by
  let p : ℝ[X] := X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
  have haeval (z : ℂ) : aeval z p = z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) := by
    simp only [p, map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl
  set c₃ : ℝ := 1 + a₂ + a₁ + a₀
  set c₂ : ℝ := 3 + a₂ - a₁ - 3 * a₀
  set c₁ : ℝ := 3 - a₂ - a₁ + 3 * a₀
  set c₀ : ℝ := 1 - a₂ + a₁ - a₀
  have htrans (w : ℂ) (hw : w ≠ 1) :
      (w - 1) ^ 3 *
        (((w + 1) / (w - 1)) ^ 3 + (a₂ : ℂ) * ((w + 1) / (w - 1)) ^ 2 +
          (a₁ : ℂ) * ((w + 1) / (w - 1)) + (a₀ : ℂ)) =
        (c₃ : ℂ) * w ^ 3 + (c₂ : ℂ) * w ^ 2 + (c₁ : ℂ) * w + (c₀ : ℂ) := by
    have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw
    dsimp [c₃, c₂, c₁, c₀]
    push_cast
    field_simp [hsub]
    ring
  have hrouth_id : c₂ * c₁ - c₃ * c₀ = 8 * (1 - a₀ ^ 2 + (a₀ * a₂ - a₁)) := by
    dsimp [c₃, c₂, c₁, c₀]; ring
  have hcond_iff :
      (0 < c₃ ∧ 0 < c₂ / c₃ ∧ 0 < c₁ / c₃ ∧ 0 < c₀ / c₃ ∧
        c₀ / c₃ < (c₂ / c₃) * (c₁ / c₃)) ↔
      0 < 1 + a₂ + a₁ + a₀ ∧ -1 + a₂ - a₁ + a₀ < 0 ∧ |a₀| < 1 ∧
        |a₀ * a₂ - a₁| < 1 - a₀ ^ 2 := by
    constructor
    · rintro ⟨hc₃, hc₂d, hc₁d, hc₀d, hdetd⟩
      have hc₂ : 0 < c₂ := (div_pos_iff_of_pos_right hc₃).mp hc₂d
      have hc₁ : 0 < c₁ := (div_pos_iff_of_pos_right hc₃).mp hc₁d
      have hc₀ : 0 < c₀ := (div_pos_iff_of_pos_right hc₃).mp hc₀d
      have hdet : 0 < c₂ * c₁ - c₃ * c₀ := by
        have hmul := mul_lt_mul_of_pos_right hdetd (mul_pos hc₃ hc₃)
        have hlhs : c₀ / c₃ * (c₃ * c₃) = c₃ * c₀ := by field_simp [hc₃.ne']
        have hrhs : c₂ / c₃ * (c₁ / c₃) * (c₃ * c₃) = c₂ * c₁ := by field_simp [hc₃.ne']
        linarith
      have ha₀_abs : |a₀| < 1 := by
        have h1 : c₂ + c₀ = 4 * (1 - a₀) := by dsimp [c₂, c₀]; ring
        have h2 : c₃ + c₁ = 4 * (1 + a₀) := by dsimp [c₃, c₁]; ring
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hupper : a₀ * a₂ - a₁ < 1 - a₀ ^ 2 := by
        have hid : (1 - a₀) * c₃ + (1 + a₀) * c₀ = 2 * (1 - a₀ ^ 2 - (a₀ * a₂ - a₁)) := by
          dsimp [c₃, c₀]; ring
        obtain ⟨h1l, h1u⟩ := abs_lt.mp ha₀_abs
        have hpos : 0 < (1 - a₀) * c₃ + (1 + a₀) * c₀ := by nlinarith
        linarith
      have hlower : -(1 - a₀ ^ 2) < a₀ * a₂ - a₁ := by
        linarith [hrouth_id]
      exact ⟨hc₃, by dsimp [c₀] at hc₀; linarith, ha₀_abs, abs_lt.mpr ⟨hlower, hupper⟩⟩
    · rintro ⟨hp1, hpm1, ha₀_abs, hdet_abs⟩
      obtain ⟨ha₀_gt, ha₀_lt⟩ := abs_lt.mp ha₀_abs
      obtain ⟨hdet_gt, hdet_lt⟩ := abs_lt.mp hdet_abs
      have hc₃ : 0 < c₃ := hp1
      have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith
      have hdet : 0 < c₂ * c₁ - c₃ * c₀ := by linarith [hrouth_id]
      have hprod_pos : 0 < c₂ * c₁ := by nlinarith
      have hlin : (1 + a₀) * c₂ + (1 - a₀) * c₁ =
          4 * (1 - a₀ ^ 2) + 2 * (1 - a₀ ^ 2 + (a₀ * a₂ - a₁)) := by
        dsimp [c₂, c₁]; ring
      have hlin_pos : 0 < (1 + a₀) * c₂ + (1 - a₀) * c₁ := by nlinarith
      have hc₂ : 0 < c₂ := by
        by_contra hle
        push Not at hle
        have hc₁_le : c₁ ≤ 0 := by nlinarith
        nlinarith
      have hc₁ : 0 < c₁ := by nlinarith
      refine ⟨hc₃, div_pos hc₂ hc₃, div_pos hc₁ hc₃, div_pos hc₀ hc₃, ?_⟩
      have hden : 0 < c₃ * c₃ := mul_pos hc₃ hc₃
      rw [div_mul_div_comm, div_lt_div_iff₀ hc₃ hden]
      nlinarith
  rw [← hcond_iff]
  constructor
  · intro hdisk
    have hmon : p.Monic := by
      dsimp [p]
      have hdeg : (C a₂ * X ^ 2 + C a₁ * X + C a₀ : ℝ[X]).natDegree <
          (X ^ 3 : ℝ[X]).natDegree := by
        rw [natDegree_X_pow]; compute_degree!
      have hp_eq : X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ =
          X ^ 3 + (C a₂ * X ^ 2 + C a₁ * X + C a₀) := by ring
      rw [hp_eq]
      exact (monic_X_pow 3).add_of_left (degree_lt_degree hdeg)
    have hp1_pos : 0 < c₃ := by
      have hpos := monic_eval_one_pos_of_hasRootsInUnitDisk hmon hdisk
      have hev1 : p.eval 1 = c₃ := by
        simp only [p, c₃, eval_add, eval_mul, eval_pow, eval_X, eval_C, one_pow, mul_one]
      rwa [hev1] at hpos
    refine ⟨hp1_pos, ?_⟩
    rw [← forall_re_neg_of_cubic_iff (c₂ / c₃) (c₁ / c₃) (c₀ / c₃)]
    intro w hw
    have hc₃C : (c₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp1_pos.ne'
    have hq0 : (c₃ : ℂ) * w ^ 3 + (c₂ : ℂ) * w ^ 2 + (c₁ : ℂ) * w + (c₀ : ℂ) = 0 := by
      have hmul := congrArg ((c₃ : ℂ) * ·) hw
      simp only [mul_zero, Complex.ofReal_div] at hmul
      field_simp [hc₃C] at hmul
      linear_combination hmul
    have hw_ne : w ≠ 1 := by
      intro h1
      rw [h1] at hq0
      have hsum : (c₃ : ℂ) * 1 ^ 3 + (c₂ : ℂ) * 1 ^ 2 + (c₁ : ℂ) * 1 + (c₀ : ℂ) = (8 : ℂ) := by
        dsimp [c₃, c₂, c₁, c₀]; push_cast; ring
      rw [hsum] at hq0
      exact (by norm_num : (8 : ℂ) ≠ 0) hq0
    have hz0 : aeval ((w + 1) / (w - 1)) p = 0 := by
      rw [haeval]
      have hmul := htrans w hw_ne
      rw [hq0] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 (sub_ne_zero.mpr hw_ne))
    exact (norm_cayley_lt_one_iff hw_ne).mp (hdisk _ hz0)
  · rintro ⟨hc₃, hrh⟩ z hz
    rw [haeval] at hz
    have hz_ne : z ≠ 1 := by
      intro h1
      rw [h1] at hz
      have hc₃_eq : (1 : ℂ) ^ 3 + (a₂ : ℂ) * 1 ^ 2 + (a₁ : ℂ) * 1 + (a₀ : ℂ) = (c₃ : ℂ) := by
        dsimp [c₃]; push_cast; ring
      rw [hc₃_eq] at hz
      exact (Complex.ofReal_ne_zero.mpr hc₃.ne') hz
    set w : ℂ := (z + 1) / (z - 1)
    have hw_ne : w ≠ 1 := cayley_ne_one hz_ne
    have hvol : (w + 1) / (w - 1) = z := cayley_involutive hz_ne
    have hpoly : (c₃ : ℂ) * w ^ 3 + (c₂ : ℂ) * w ^ 2 + (c₁ : ℂ) * w + (c₀ : ℂ) = 0 := by
      have htr := htrans w hw_ne
      rw [hvol, hz, mul_zero] at htr
      exact htr.symm
    have hmonic :
        w ^ 3 + ((c₂ / c₃ : ℝ) : ℂ) * w ^ 2 + ((c₁ / c₃ : ℝ) : ℂ) * w +
          ((c₀ / c₃ : ℝ) : ℂ) = 0 := by
      have hc₃C : (c₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₃.ne'
      apply mul_left_cancel₀ hc₃C
      rw [mul_zero]
      push_cast
      field_simp [hc₃C]
      linear_combination hpoly
    have hw_re : w.re < 0 :=
      (forall_re_neg_of_cubic_iff (c₂ / c₃) (c₁ / c₃) (c₀ / c₃)).mpr hrh w hmonic
    exact (re_cayley_neg_iff hz_ne).mp hw_re

/-- **Cubic Jury / Schur–Cohn criterion (direct complex-root form)**: every complex root `z` of
`z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0` satisfies `‖z‖ < 1` if and only if
`0 < 1 + a₂ + a₁ + a₀`, `-1 + a₂ - a₁ + a₀ < 0`, `|a₀| < 1`, and
`|a₀ * a₂ - a₁| < 1 - a₀ ^ 2`. -/
theorem forall_norm_lt_one_of_cubic_iff (a₂ a₁ a₀ : ℝ) :
    (∀ z : ℂ, z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
      0 < 1 + a₂ + a₁ + a₀ ∧ -1 + a₂ - a₁ + a₀ < 0 ∧ |a₀| < 1 ∧
        |a₀ * a₂ - a₁| < 1 - a₀ ^ 2 := by
  have heq : ∀ z : ℂ,
      aeval z (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) =
        z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) := fun z ↦ by
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl
  simpa only [hasRootsInUnitDisk_iff, heq] using hasRootsInUnitDisk_cubic_iff a₂ a₁ a₀

/-- **Minimal three-inequality form of the cubic Jury criterion**: `|a₀| < 1` and
`a₀ * a₂ - a₁ < 1 - a₀ ^ 2` follow automatically from `0 < 1 + a₂ + a₁ + a₀`,
`-1 + a₂ - a₁ + a₀ < 0`, and `-(1 - a₀ ^ 2) < a₀ * a₂ - a₁` together with `|a₀| < 1`;
more concisely, `|a₀ * a₂ - a₁| < 1 - a₀ ^ 2` already forces `|a₀| < 1`. -/
theorem hasRootsInUnitDisk_cubic_iff_minimal (a₂ a₁ a₀ : ℝ) :
    (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk ↔
      0 < 1 + a₂ + a₁ + a₀ ∧ -1 + a₂ - a₁ + a₀ < 0 ∧ |a₀ * a₂ - a₁| < 1 - a₀ ^ 2 := by
  rw [hasRootsInUnitDisk_cubic_iff]
  refine ⟨fun ⟨h₁, h₂, _, h₄⟩ ↦ ⟨h₁, h₂, h₄⟩, fun ⟨h₁, h₂, h₄⟩ ↦ ⟨h₁, h₂, ?_, h₄⟩⟩
  have hsq : a₀ ^ 2 < 1 := by linarith [abs_nonneg (a₀ * a₂ - a₁)]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

end UnitDiskStability

end Polynomial

/-! ### 3. Matrix Schur Stability, Frobenius Decay, Neumann Series, and Block Reduction -/

namespace Matrix

section SchurStabilitySpectral

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
/-- **Exponential Frobenius-norm power decay for Schur-stable matrices**: if `A : Matrix n n ℝ` is
Schur stable, then in the Frobenius norm (`Matrix.Norms.Frobenius`) there exist `C > 0` and
`η ∈ (0, 1)` such that `‖A ^ k‖ ≤ C * η ^ k` for all `k : ℕ`. -/
theorem IsSchurStable.exists_frobenius_pow_bound {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    ∃ C > 0, ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖A ^ k‖ ≤ C * η ^ k := by
  have hspec := isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA
  by_cases hne : Nonempty n
  · let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
    have hlt : spectralRadius ℂ Aℂ < (1 : NNReal) :=
      spectrum.spectralRadius_lt_of_forall_lt Aℂ (r := 1) fun μ hμ ↦ mod_cast hspec μ hμ
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt
    have hgr : gelfandRadius Aℂ < 1 := ENNReal.ofReal_lt_one.mp (by simpa using hlt)
    have hgr0 : 0 ≤ gelfandRadius Aℂ := gelfandRadius_nonneg Aℂ
    let η : ℝ := (gelfandRadius Aℂ + 1) / 2
    have hη_mem : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [η]; linarith, by dsimp [η]; linarith⟩
    have hη_gt : gelfandRadius Aℂ < η := by dsimp [η]; linarith
    obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Aℂ hη_gt
    refine ⟨C, hC, η, hη_mem, fun k ↦ ?_⟩
    have hmap : Aℂ ^ k = (A ^ k).map Complex.ofRealHom := by
      simpa [Aℂ] using (map_pow Complex.ofRealHom.mapMatrix A k).symm
    have hnorm : ‖Aℂ ^ k‖ = ‖A ^ k‖ := by
      rw [hmap]
      exact frobenius_norm_map_eq (A ^ k) Complex.ofRealHom Complex.norm_real
    exact hnorm ▸ hpow k
  · have : IsEmpty n := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k ↦ ?_⟩
    have hzero : A ^ k = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity

/-- For every Schur-stable real matrix `A`, the geometric power series `k ↦ A ^ k` is summable. -/
theorem IsSchurStable.summable_pow {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    Summable (fun k : ℕ ↦ A ^ k) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨C, hC, η, hη, hpow⟩ := hA.exists_frobenius_pow_bound
  have hg : Summable (fun k : ℕ ↦ C * η ^ k) :=
    (summable_geometric_of_lt_one hη.1.le hη.2).mul_left C
  exact Summable.of_norm_bounded hg hpow

/-- If `A` is Schur stable, then `1 - A` is invertible (`IsUnit (1 - A)`). -/
theorem IsSchurStable.isUnit_one_sub {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    IsUnit (1 - A) := by
  have hS := hA.summable_pow.hasSum
  have hshift : HasSum (fun k : ℕ ↦ A ^ (k + 1)) (∑' k : ℕ, A ^ k - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hS
    simpa only [Finset.sum_range_one, pow_zero] using h1
  have hmulL : HasSum (fun k : ℕ ↦ A * A ^ k) (A * ∑' k : ℕ, A ^ k) :=
    hS.mul_left A
  have hmulR : HasSum (fun k : ℕ ↦ A ^ k * A) ((∑' k : ℕ, A ^ k) * A) :=
    hS.mul_right A
  have hleft : (1 - A) * (∑' k : ℕ, A ^ k) = 1 := by
    have heq : A * (∑' k : ℕ, A ^ k) = (∑' k : ℕ, A ^ k) - 1 :=
      hmulL.unique (hshift.congr_fun fun k ↦ (pow_succ' A k).symm)
    rw [sub_mul, Matrix.one_mul, heq, sub_sub_cancel]
  have hright : (∑' k : ℕ, A ^ k) * (1 - A) = 1 := by
    have heq : (∑' k : ℕ, A ^ k) * A = (∑' k : ℕ, A ^ k) - 1 :=
      hmulR.unique (hshift.congr_fun fun k ↦ (pow_succ A k).symm)
    rw [mul_sub, Matrix.mul_one, heq, sub_sub_cancel]
  exact ⟨⟨1 - A, ∑' k : ℕ, A ^ k, hleft, hright⟩, rfl⟩

/-- If `A` is Schur stable, then `(1 - A).det ≠ 0`. -/
theorem IsSchurStable.det_one_sub_ne_zero {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    (1 - A).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (1 - A)).mp hA.isUnit_one_sub)

/-- **Neumann series for Schur-stable matrices**: if `A` is Schur stable, then
`∑' k, A ^ k = (1 - A)⁻¹` as a `HasSum` statement. -/
theorem IsSchurStable.hasSum_pow_inv_one_sub {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    HasSum (fun k : ℕ ↦ A ^ k) (1 - A)⁻¹ := by
  have hS := hA.summable_pow.hasSum
  have hshift : HasSum (fun k : ℕ ↦ A ^ (k + 1)) (∑' k : ℕ, A ^ k - 1) := by
    simpa only [Finset.sum_range_one, pow_zero] using (hasSum_nat_add_iff' 1).mpr hS
  have hmulL : HasSum (fun k : ℕ ↦ A * A ^ k) (A * ∑' k : ℕ, A ^ k) := hS.mul_left A
  have hleft : (1 - A) * (∑' k : ℕ, A ^ k) = 1 := by
    have heq : A * (∑' k : ℕ, A ^ k) = (∑' k : ℕ, A ^ k) - 1 :=
      hmulL.unique (hshift.congr_fun fun k ↦ (pow_succ' A k).symm)
    rw [sub_mul, Matrix.one_mul, heq, sub_sub_cancel]
  have hinv : ∑' k : ℕ, A ^ k = (1 - A)⁻¹ := by
    have hdet : IsUnit (1 - A).det := isUnit_iff_ne_zero.mpr hA.det_one_sub_ne_zero
    calc ∑' k : ℕ, A ^ k
        = (1 - A)⁻¹ * ((1 - A) * ∑' k : ℕ, A ^ k) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (1 - A)⁻¹ := by rw [hleft, Matrix.mul_one]
  rwa [← hinv]

/-- **Characteristic-polynomial characterization of Schur stability**: a real square matrix `A`
is Schur stable if and only if its characteristic polynomial has all complex roots strictly inside
the open unit disk. -/
theorem isSchurStable_iff_charpoly_hasRootsInUnitDisk {A : Matrix n n ℝ} :
    A.IsSchurStable ↔ A.charpoly.HasRootsInUnitDisk := by
  rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one, Polynomial.hasRootsInUnitDisk_iff]
  refine forall_congr' fun z ↦ ?_
  have hmem : z ∈ spectrum ℂ (A.map Complex.ofRealHom) ↔ Polynomial.aeval z A.charpoly = 0 := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_map]
    change (A.charpoly.map (algebraMap ℝ ℂ)).eval z = 0 ↔ _
    rw [Polynomial.eval_map_algebraMap]
  rw [hmem]

/-- **Lower block-triangular Schur stability reduction**: a block lower-triangular matrix
`fromBlocks M₁₁ 0 M₂₁ M₂₂` is Schur stable if and only if both diagonal blocks `M₁₁` and `M₂₂`
are Schur stable. -/
theorem isSchurStable_fromBlocks_zero₁₂ {m : Type*} [Fintype m] [DecidableEq m]
    (M₁₁ : Matrix m m ℝ) (M₂₁ : Matrix n m ℝ) (M₂₂ : Matrix n n ℝ) :
    (Matrix.fromBlocks M₁₁ 0 M₂₁ M₂₂).IsSchurStable ↔ M₁₁.IsSchurStable ∧ M₂₂.IsSchurStable := by
  rw [isSchurStable_iff_charpoly_hasRootsInUnitDisk,
    isSchurStable_iff_charpoly_hasRootsInUnitDisk,
    isSchurStable_iff_charpoly_hasRootsInUnitDisk,
    Matrix.charpoly_fromBlocks_zero₁₂, Polynomial.hasRootsInUnitDisk_mul_iff]

/-- **Upper block-triangular Schur stability reduction**: a block upper-triangular matrix
`fromBlocks M₁₁ M₁₂ 0 M₂₂` is Schur stable if and only if both diagonal blocks `M₁₁` and `M₂₂`
are Schur stable. -/
theorem isSchurStable_fromBlocks_zero₂₁ {m : Type*} [Fintype m] [DecidableEq m]
    (M₁₁ : Matrix m m ℝ) (M₁₂ : Matrix m n ℝ) (M₂₂ : Matrix n n ℝ) :
    (Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂).IsSchurStable ↔ M₁₁.IsSchurStable ∧ M₂₂.IsSchurStable := by
  rw [isSchurStable_iff_charpoly_hasRootsInUnitDisk,
    isSchurStable_iff_charpoly_hasRootsInUnitDisk,
    isSchurStable_iff_charpoly_hasRootsInUnitDisk,
    Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.hasRootsInUnitDisk_mul_iff]

private lemma det_sub_map_eq_zero_iff_exists_mulVec (M : Matrix n n ℝ) (z : ℂ) :
    (Matrix.scalar n z - M.map (algebraMap ℝ ℂ)).det = 0 ↔
      ∃ v : n → ℂ, v ≠ 0 ∧ M.map (algebraMap ℝ ℂ) *ᵥ v = z • v := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hmul : Matrix.scalar n z *ᵥ v = z • v := by
    rw [Matrix.scalar_apply]
    ext i
    rw [Matrix.mulVec_diagonal]
    rfl
  rw [Matrix.sub_mulVec, hmul, sub_eq_zero, eq_comm]

private lemma aeval_charpoly_eq_det_sub (M : Matrix n n ℝ) (z : ℂ) :
    Polynomial.aeval z M.charpoly =
      (Matrix.scalar n z - M.map (algebraMap ℝ ℂ)).det := by
  rw [← Matrix.eval_charpoly (M.map (algebraMap ℝ ℂ)) z, Matrix.charpoly_map]
  change Polynomial.aeval z M.charpoly = (M.charpoly.map (algebraMap ℝ ℂ)).eval z
  rw [Polynomial.eval_map_algebraMap]

/-- **Eigenvalue characterization of Schur stability**: a real square matrix `A` is Schur
stable if and only if every complex eigenvalue `z` of `A` (`A *ᵥ v = z • v` with `v ≠ 0`)
satisfies `‖z‖ < 1`. -/
theorem isSchurStable_iff_forall_eigenvalue_norm_lt_one {A : Matrix n n ℝ} :
    A.IsSchurStable ↔
      ∀ (z : ℂ) (v : n → ℂ), v ≠ 0 → A.map (algebraMap ℝ ℂ) *ᵥ v = z • v → ‖z‖ < 1 := by
  rw [isSchurStable_iff_charpoly_hasRootsInUnitDisk, Polynomial.hasRootsInUnitDisk_iff]
  constructor
  · intro h z v hv hmul
    exact h z ((aeval_charpoly_eq_det_sub A z).trans
      ((det_sub_map_eq_zero_iff_exists_mulVec A z).mpr ⟨v, hv, hmul⟩))
  · intro h z hz
    obtain ⟨v, hv, hmul⟩ :=
      (det_sub_map_eq_zero_iff_exists_mulVec A z).mp ((aeval_charpoly_eq_det_sub A z).symm.trans hz)
    exact h z v hv hmul

/-- **Eigenvalue characterization of closed-unit-disk polynomial stability**: every complex
eigenvalue `z` of a real square matrix `A` satisfies `‖z‖ ≤ 1` if and only if `A.charpoly` has all
complex roots inside the closed unit disk. -/
theorem forall_eigenvalue_norm_le_one_iff_charpoly {A : Matrix n n ℝ} :
    (∀ (z : ℂ) (v : n → ℂ), v ≠ 0 → A.map (algebraMap ℝ ℂ) *ᵥ v = z • v → ‖z‖ ≤ 1) ↔
      A.charpoly.HasRootsInClosedUnitDisk := by
  rw [Polynomial.hasRootsInClosedUnitDisk_iff]
  constructor
  · intro h z hz
    obtain ⟨v, hv, hmul⟩ :=
      (det_sub_map_eq_zero_iff_exists_mulVec A z).mp ((aeval_charpoly_eq_det_sub A z).symm.trans hz)
    exact h z v hv hmul
  · intro h z v hv hmul
    exact h z ((aeval_charpoly_eq_det_sub A z).trans
      ((det_sub_map_eq_zero_iff_exists_mulVec A z).mpr ⟨v, hv, hmul⟩))

end SchurStabilitySpectral

section LowDimSchur

/-- **`1 × 1` Schur stability criterion**: `A : Matrix (Fin 1) (Fin 1) ℝ` is Schur stable if and
only if `|A 0 0| < 1`. -/
theorem isSchurStable_fin_one_iff (A : Matrix (Fin 1) (Fin 1) ℝ) :
    A.IsSchurStable ↔ |A 0 0| < 1 := by
  rw [isSchurStable_iff_charpoly_hasRootsInUnitDisk, Polynomial.hasRootsInUnitDisk_iff]
  have hchar : A.charpoly = X - C (A 0 0) := by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
  have haeval (z : ℂ) : Polynomial.aeval z A.charpoly = z - (A 0 0 : ℂ) := by
    rw [hchar]; simp only [map_sub, aeval_X, aeval_C]; rfl
  simp_rw [haeval, sub_eq_zero]
  constructor
  · intro h
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h (A 0 0 : ℂ) rfl
  · intro h z hz
    rw [hz]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h

private lemma det_scalar_sub_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (Matrix.scalar (Fin 2) z - M.map (algebraMap ℝ ℂ)).det =
      z ^ 2 + ((-M.trace : ℝ) : ℂ) * z + (M.det : ℂ) := by
  have h1 : Matrix.scalar (Fin 2) z - M.map (algebraMap ℝ ℂ) =
      (-1 : ℂ) • M.map (algebraMap ℝ ℂ) - (-z) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    by_cases hij : i = j
    · simp [Matrix.scalar, hij]; ring
    · simp [Matrix.scalar, hij]
  have hdet : (M.map (algebraMap ℝ ℂ)).det = (M.det : ℂ) :=
    (RingHom.map_det (algebraMap ℝ ℂ) M).symm
  have htr : (M.map (algebraMap ℝ ℂ)).trace = (M.trace : ℂ) := by
    simp [Matrix.trace]
  rw [h1, TauCeti.Matrix.det_smul_sub_smul_one_fin_two, hdet, htr]
  push_cast
  ring

private lemma det_abs_lt_one_iff_lt_one {t d : ℝ} (h1 : 0 < 1 - t + d) (h2 : 0 < 1 + t + d) :
    |d| < 1 ↔ d < 1 :=
  ⟨fun h ↦ (abs_lt.mp h).2, fun h ↦ abs_lt.mpr ⟨by linarith, h⟩⟩

private lemma det_abs_le_one_iff_le_one {t d : ℝ} (h1 : 0 ≤ 1 - t + d) (h2 : 0 ≤ 1 + t + d) :
    |d| ≤ 1 ↔ d ≤ 1 :=
  ⟨fun h ↦ (abs_le.mp h).2, fun h ↦ abs_le.mpr ⟨by linarith, h⟩⟩

/-- **`2 × 2` matrix Jury–Schur–Cohn stability criterion**: a real `2 × 2` matrix `M` is Schur
stable if and only if `0 < 1 - M.trace + M.det`, `0 < 1 + M.trace + M.det`, and `|M.det| < 1`
(equivalently `M.det < 1`). -/
theorem isSchurStable_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsSchurStable ↔
      0 < 1 - M.trace + M.det ∧ 0 < 1 + M.trace + M.det ∧ |M.det| < 1 := by
  rw [isSchurStable_iff_charpoly_hasRootsInUnitDisk]
  have hchar : M.charpoly = X ^ 2 + C (-M.trace) * X + C M.det := by
    rw [Matrix.charpoly_fin_two, map_neg]; ring
  rw [hchar, Polynomial.hasRootsInUnitDisk_quadratic_iff,
    show (1 : ℝ) + -M.trace + M.det = 1 - M.trace + M.det by ring,
    show (1 : ℝ) - -M.trace + M.det = 1 + M.trace + M.det by ring]

/-- **Characteristic-determinant `2 × 2` open unit-disk criterion**: every complex root `z` of
`det(z I - M) = 0` for `M : Matrix (Fin 2) (Fin 2) ℝ` satisfies `‖z‖ < 1` if and only if
`M.det < 1`, `0 < 1 - M.trace + M.det`, and `0 < 1 + M.trace + M.det`. -/
theorem forall_det_sub_norm_lt_one_iff_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ z : ℂ, (Matrix.scalar (Fin 2) z - M.map (algebraMap ℝ ℂ)).det = 0 → ‖z‖ < 1) ↔
      M.det < 1 ∧ 0 < 1 - M.trace + M.det ∧ 0 < 1 + M.trace + M.det := by
  simp_rw [det_scalar_sub_fin_two M]
  rw [Polynomial.forall_norm_lt_one_of_quadratic_iff (-M.trace) M.det,
    show (1 : ℝ) + -M.trace + M.det = 1 - M.trace + M.det by ring,
    show (1 : ℝ) - -M.trace + M.det = 1 + M.trace + M.det by ring]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨(det_abs_lt_one_iff_lt_one h1 h2).mp h3, h1, h2⟩,
    fun ⟨h3, h1, h2⟩ ↦ ⟨h1, h2, (det_abs_lt_one_iff_lt_one h1 h2).mpr h3⟩⟩

/-- **Eigenvalue `2 × 2` open unit-disk criterion**: every complex eigenvalue `z` of
`M : Matrix (Fin 2) (Fin 2) ℝ` satisfies `‖z‖ < 1` if and only if `M.det < 1`,
`0 < 1 - M.trace + M.det`, and `0 < 1 + M.trace + M.det`. -/
theorem forall_eigenvalue_norm_lt_one_iff_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ (z : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → M.map (algebraMap ℝ ℂ) *ᵥ v = z • v → ‖z‖ < 1) ↔
      M.det < 1 ∧ 0 < 1 - M.trace + M.det ∧ 0 < 1 + M.trace + M.det := by
  have heq :
      (∀ (z : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → M.map (algebraMap ℝ ℂ) *ᵥ v = z • v → ‖z‖ < 1) ↔
        ∀ z : ℂ, (Matrix.scalar (Fin 2) z - M.map (algebraMap ℝ ℂ)).det = 0 → ‖z‖ < 1 := by
    refine ⟨fun h z hz ↦ ?_, fun h z v hv hmul ↦ ?_⟩
    · obtain ⟨v, hv, hmul⟩ := (det_sub_map_eq_zero_iff_exists_mulVec M z).mp hz
      exact h z v hv hmul
    · exact h z ((det_sub_map_eq_zero_iff_exists_mulVec M z).mpr ⟨v, hv, hmul⟩)
  exact heq.trans (forall_det_sub_norm_lt_one_iff_fin_two M)

/-- **Characteristic-determinant `2 × 2` closed unit-disk criterion**: every complex root `z` of
`det(z I - M) = 0` for `M : Matrix (Fin 2) (Fin 2) ℝ` satisfies `‖z‖ ≤ 1` if and only if
`M.det ≤ 1`, `0 ≤ 1 - M.trace + M.det`, and `0 ≤ 1 + M.trace + M.det`. -/
theorem forall_det_sub_norm_le_one_iff_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ z : ℂ, (Matrix.scalar (Fin 2) z - M.map (algebraMap ℝ ℂ)).det = 0 → ‖z‖ ≤ 1) ↔
      M.det ≤ 1 ∧ 0 ≤ 1 - M.trace + M.det ∧ 0 ≤ 1 + M.trace + M.det := by
  simp_rw [det_scalar_sub_fin_two M]
  rw [Polynomial.forall_norm_le_one_of_quadratic_iff (-M.trace) M.det,
    show (1 : ℝ) + -M.trace + M.det = 1 - M.trace + M.det by ring,
    show (1 : ℝ) - -M.trace + M.det = 1 + M.trace + M.det by ring]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨(det_abs_le_one_iff_le_one h1 h2).mp h3, h1, h2⟩,
    fun ⟨h3, h1, h2⟩ ↦ ⟨h1, h2, (det_abs_le_one_iff_le_one h1 h2).mpr h3⟩⟩

/-- **Eigenvalue `2 × 2` closed unit-disk criterion**: every complex eigenvalue `z` of
`M : Matrix (Fin 2) (Fin 2) ℝ` satisfies `‖z‖ ≤ 1` if and only if `M.det ≤ 1`,
`0 ≤ 1 - M.trace + M.det`, and `0 ≤ 1 + M.trace + M.det`. -/
theorem forall_eigenvalue_norm_le_one_iff_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ (z : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → M.map (algebraMap ℝ ℂ) *ᵥ v = z • v → ‖z‖ ≤ 1) ↔
      M.det ≤ 1 ∧ 0 ≤ 1 - M.trace + M.det ∧ 0 ≤ 1 + M.trace + M.det := by
  have heq :
      (∀ (z : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → M.map (algebraMap ℝ ℂ) *ᵥ v = z • v → ‖z‖ ≤ 1) ↔
        ∀ z : ℂ, (Matrix.scalar (Fin 2) z - M.map (algebraMap ℝ ℂ)).det = 0 → ‖z‖ ≤ 1 := by
    refine ⟨fun h z hz ↦ ?_, fun h z v hv hmul ↦ ?_⟩
    · obtain ⟨v, hv, hmul⟩ := (det_sub_map_eq_zero_iff_exists_mulVec M z).mp hz
      exact h z v hv hmul
    · exact h z ((det_sub_map_eq_zero_iff_exists_mulVec M z).mpr ⟨v, hv, hmul⟩)
  exact heq.trans (forall_det_sub_norm_le_one_iff_fin_two M)

/-- **`3 × 3` matrix Jury–Schur–Cohn criterion**: a real `3 × 3` matrix `M` with characteristic
polynomial `X ^ 3 - trace(M) X ^ 2 + principalMinorSum 2(M) X - det(M)` is Schur stable if and
only if its coefficients `a₂ = -M.trace`, `a₁ = M.principalMinorSum 2`, `a₀ = -M.det` satisfy all
four cubic Jury inequalities:
1. `0 < 1 - M.trace + M.principalMinorSum 2 - M.det`,
2. `-1 - M.trace - M.principalMinorSum 2 - M.det < 0`,
3. `|-M.det| < 1` (equivalently `|M.det| < 1`), and
4. `|M.det * M.trace - M.principalMinorSum 2| < 1 - M.det ^ 2`. -/
theorem isSchurStable_fin_three_iff_jury (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.IsSchurStable ↔
      0 < 1 - M.trace + M.principalMinorSum 2 - M.det ∧
      -1 - M.trace - M.principalMinorSum 2 - M.det < 0 ∧
      |M.det| < 1 ∧
      |M.det * M.trace - M.principalMinorSum 2| < 1 - M.det ^ 2 := by
  rw [isSchurStable_iff_charpoly_hasRootsInUnitDisk]
  have hchar :
      M.charpoly =
        X ^ 3 + C (-M.trace) * X ^ 2 + C (M.principalMinorSum 2) * X + C (-M.det) := by
    rw [Matrix.charpoly_fin_three, map_neg, map_neg]; ring
  rw [hchar, Polynomial.hasRootsInUnitDisk_cubic_iff]
  have h1 : 1 + -M.trace + M.principalMinorSum 2 + -M.det =
      1 - M.trace + M.principalMinorSum 2 - M.det := by ring
  have h2 : -1 + -M.trace - M.principalMinorSum 2 + -M.det =
      -1 - M.trace - M.principalMinorSum 2 - M.det := by ring
  have h3 : |-M.det| = |M.det| := abs_neg M.det
  have h4 : -M.det * -M.trace - M.principalMinorSum 2 =
      M.det * M.trace - M.principalMinorSum 2 := by ring
  have h5 : 1 - (-M.det) ^ 2 = 1 - M.det ^ 2 := by ring
  rw [h1, h2, h3, h4, h5]

end LowDimSchur

end Matrix

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

namespace Polynomial

/-- Positive witnesses for `Polynomial.HasRootsInUnitDisk`: the cubic `X ^ 3` (triple root `0`)
and a nontrivial cubic `X ^ 3 - (1 / 2) X ^ 2 + (1 / 4) X - 1 / 8` with nonzero coefficients. -/
theorem exists_hasRootsInUnitDisk_cubic_witnesses :
    (X ^ 3 : ℝ[X]).HasRootsInUnitDisk ∧
    (X ^ 3 + C (-1 / 2 : ℝ) * X ^ 2 + C (1 / 4 : ℝ) * X + C (-1 / 8 : ℝ)).HasRootsInUnitDisk := by
  constructor
  · rw [hasRootsInUnitDisk_iff]
    intro z hz
    have hz0 : z = 0 := by simpa using hz
    simp [hz0]
  · rw [hasRootsInUnitDisk_cubic_iff]
    norm_num

/-- Sharpness witnesses isolating each of the four cubic Jury inequalities individually on `ℝ[X]`:
1. **Boundary `p(1) = 0`** (`a₂ = -1, a₁ = 0, a₀ = 0`, root `z = 1`): C2, C3, C4 hold strictly yet
   `¬HasRootsInUnitDisk`.
2. **Boundary `p(-1) = 0`** (`a₂ = 1, a₁ = 0, a₀ = 0`, root `z = -1`): C1, C3, C4 hold strictly yet
   `¬HasRootsInUnitDisk`.
3. **Unit-circle complex-conjugate boundary `|a₀ * a₂ - a₁| = 1 - a₀ ^ 2`**
   (`a₂ = 0, a₁ = 1, a₀ = 0`, roots `0, ±i`): C1, C2, C3 hold strictly yet `¬HasRootsInUnitDisk`.
4. **Strict Jury-determinant violation** (`a₂ = 0, a₁ = 3 / 2, a₀ = 1 / 2`): C1, C2, C3 all hold
   strictly while `|a₀ * a₂ - a₁| > 1 - a₀ ^ 2` forces `¬HasRootsInUnitDisk`.
5. **Constant-term boundary `|a₀| = 1`** (`a₂ = 0, a₁ = 0, a₀ = 1`, root `-1`): C1 holds while
   `|a₀| ≥ 1` forces `¬HasRootsInUnitDisk`. -/
theorem exists_not_hasRootsInUnitDisk_cubic_sharpness :
    (∃ a₂ a₁ a₀ : ℝ,
      1 + a₂ + a₁ + a₀ = 0 ∧ -1 + a₂ - a₁ + a₀ < 0 ∧ |a₀| < 1 ∧
      |a₀ * a₂ - a₁| < 1 - a₀ ^ 2 ∧
      aeval (1 : ℂ) (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) = 0 ∧
      ¬ (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk) ∧
    (∃ a₂ a₁ a₀ : ℝ,
      0 < 1 + a₂ + a₁ + a₀ ∧ -1 + a₂ - a₁ + a₀ = 0 ∧ |a₀| < 1 ∧
      |a₀ * a₂ - a₁| < 1 - a₀ ^ 2 ∧
      aeval (-1 : ℂ) (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) = 0 ∧
      ¬ (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk) ∧
    (∃ a₂ a₁ a₀ : ℝ,
      0 < 1 + a₂ + a₁ + a₀ ∧ -1 + a₂ - a₁ + a₀ < 0 ∧ |a₀| < 1 ∧
      |a₀ * a₂ - a₁| = 1 - a₀ ^ 2 ∧
      aeval Complex.I (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) = 0 ∧
      ¬ (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk) ∧
    (∃ a₂ a₁ a₀ : ℝ,
      0 < 1 + a₂ + a₁ + a₀ ∧ -1 + a₂ - a₁ + a₀ < 0 ∧ |a₀| < 1 ∧
      1 - a₀ ^ 2 < |a₀ * a₂ - a₁| ∧
      ¬ (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk) ∧
    (∃ a₂ a₁ a₀ : ℝ,
      0 < 1 + a₂ + a₁ + a₀ ∧ 1 ≤ |a₀| ∧
      ¬ (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨-1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · simp
    · rw [hasRootsInUnitDisk_cubic_iff]; norm_num
  · refine ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · simp; norm_num
    · rw [hasRootsInUnitDisk_cubic_iff]; norm_num
  · refine ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · simp [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    · rw [hasRootsInUnitDisk_cubic_iff]; norm_num
  · refine ⟨0, 3 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hasRootsInUnitDisk_cubic_iff]; norm_num
  · refine ⟨0, 0, 1, by norm_num, by norm_num, ?_⟩
    rw [hasRootsInUnitDisk_cubic_iff]; norm_num

/-- Positive boundary/interior witnesses and individual inequality-isolation sharpness witnesses for
`Polynomial.HasRootsInClosedUnitDisk` on monic real quadratics:
1. Unit-circle boundary witnesses `X ^ 2 - 1` (roots `±1`) and `X ^ 2 + 1` (roots `±i`) lie in
   the closed unit disk without lying in the open unit disk, while `X ^ 2 - (1 / 2) X + 1 / 4` lies
   strictly in the open unit disk.
2. Violating `0 ≤ 1 + a₁ + a₀` (`p(1) = -1 < 0` with `a₁ = -2, a₀ = 0`), violating
   `0 ≤ 1 - a₁ + a₀` (`p(-1) = -1 < 0` with `a₁ = 2, a₀ = 0`), or violating `|a₀| ≤ 1`
   (`a₁ = 0, a₀ = 2`) individually breaks `HasRootsInClosedUnitDisk`. -/
theorem exists_hasRootsInClosedUnitDisk_quadratic_sharpness :
    ((X ^ 2 + C (-1 : ℝ)).HasRootsInClosedUnitDisk ∧
      ¬ (X ^ 2 + C (-1 : ℝ)).HasRootsInUnitDisk ∧
      (X ^ 2 + C (1 : ℝ)).HasRootsInClosedUnitDisk ∧
      ¬ (X ^ 2 + C (1 : ℝ)).HasRootsInUnitDisk ∧
      (X ^ 2 + C (-1 / 2 : ℝ) * X + C (1 / 4 : ℝ)).HasRootsInUnitDisk) ∧
    (∃ a₁ a₀ : ℝ,
      1 + a₁ + a₀ < 0 ∧ 0 ≤ 1 - a₁ + a₀ ∧ |a₀| ≤ 1 ∧
      ¬ (X ^ 2 + C a₁ * X + C a₀).HasRootsInClosedUnitDisk) ∧
    (∃ a₁ a₀ : ℝ,
      0 ≤ 1 + a₁ + a₀ ∧ 1 - a₁ + a₀ < 0 ∧ |a₀| ≤ 1 ∧
      ¬ (X ^ 2 + C a₁ * X + C a₀).HasRootsInClosedUnitDisk) ∧
    (∃ a₁ a₀ : ℝ,
      0 ≤ 1 + a₁ + a₀ ∧ 0 ≤ 1 - a₁ + a₀ ∧ 1 < |a₀| ∧
      ¬ (X ^ 2 + C a₁ * X + C a₀).HasRootsInClosedUnitDisk) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h := (hasRootsInClosedUnitDisk_quadratic_iff 0 (-1)).mpr (by norm_num)
    simpa only [C_0, zero_mul, add_zero] using h
  · have h : ¬ (X ^ 2 + C (0 : ℝ) * X + C (-1 : ℝ)).HasRootsInUnitDisk := by
      rw [hasRootsInUnitDisk_quadratic_iff]; norm_num
    simpa only [C_0, zero_mul, add_zero] using h
  · have h := (hasRootsInClosedUnitDisk_quadratic_iff 0 1).mpr (by norm_num)
    simpa only [C_0, zero_mul, add_zero] using h
  · have h : ¬ (X ^ 2 + C (0 : ℝ) * X + C (1 : ℝ)).HasRootsInUnitDisk := by
      rw [hasRootsInUnitDisk_quadratic_iff]; norm_num
    simpa only [C_0, zero_mul, add_zero] using h
  · rw [hasRootsInUnitDisk_quadratic_iff]; norm_num
  · refine ⟨-2, 0, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hasRootsInClosedUnitDisk_quadratic_iff]; norm_num
  · refine ⟨2, 0, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hasRootsInClosedUnitDisk_quadratic_iff]; norm_num
  · refine ⟨0, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hasRootsInClosedUnitDisk_quadratic_iff]; norm_num

end Polynomial

namespace Matrix

/-- Positive and boundary/unstable `[Nontrivial]` witnesses for `Matrix.IsSchurStable` on
`Matrix (Fin 2) (Fin 2) ℝ`:
1. A coupled non-diagonal, non-triangular `2 × 2` Schur-stable matrix with invertible `1 - M`.
2. A Jordan-shear boundary matrix (`trace = 2, det = 1`) whose eigenvalues all satisfy `‖z‖ ≤ 1`,
   yet `¬ M_shear.IsSchurStable`.
3. A non-stationary `2 × 2` matrix failing both open and closed unit-disk eigenvalue bounds. -/
theorem exists_isSchurStable_fin_two_witnesses :
    (∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M.IsSchurStable ∧ IsUnit (1 - M) ∧ (1 - M).det ≠ 0) ∧
    (∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M 0 1 ≠ 0 ∧
      (∀ (z : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → M.map (algebraMap ℝ ℂ) *ᵥ v = z • v → ‖z‖ ≤ 1) ∧
      ¬ M.IsSchurStable) ∧
    (∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ (∀ (z : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → M.map (algebraMap ℝ ℂ) *ᵥ v = z • v → ‖z‖ ≤ 1) ∧
      ¬ M.IsSchurStable) := by
  refine ⟨?_, ?_, ?_⟩
  · let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 / 2 | 0, 1 => 1 / 4 | 1, 0 => -1 / 4 | 1, 1 => 1 / 2
    have htr : M.trace = 1 := by rw [Matrix.trace_fin_two]; norm_num [M]
    have hdet : M.det = 5 / 16 := by rw [Matrix.det_fin_two]; norm_num [M]
    have hstab : M.IsSchurStable := by rw [isSchurStable_fin_two_iff, htr, hdet]; norm_num
    exact ⟨M, by norm_num [M], by norm_num [M], hstab, hstab.isUnit_one_sub,
      hstab.det_one_sub_ne_zero⟩
  · let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
    have htr : S.trace = 2 := by rw [Matrix.trace_fin_two]; norm_num [S]
    have hdet : S.det = 1 := by rw [Matrix.det_fin_two]; norm_num [S]
    refine ⟨S, by norm_num [S], ?_, ?_⟩
    · rw [forall_eigenvalue_norm_le_one_iff_fin_two, htr, hdet]; norm_num
    · rw [isSchurStable_fin_two_iff, htr, hdet]; norm_num
  · let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 3 / 2 | 0, 1 => 1 / 2 | 1, 0 => 0 | 1, 1 => 0
    have htr : B.trace = 3 / 2 := by rw [Matrix.trace_fin_two]; norm_num [B]
    have hdet : B.det = 0 := by rw [Matrix.det_fin_two]; norm_num [B]
    refine ⟨B, ?_, ?_⟩
    · rw [forall_eigenvalue_norm_le_one_iff_fin_two, htr, hdet]; norm_num
    · rw [isSchurStable_fin_two_iff, htr, hdet]; norm_num

/-- Positive `[Nontrivial]` witnesses for `Matrix.IsSchurStable` on `Matrix (Fin 3) (Fin 3) ℝ`,
including a coupled non-diagonal, non-triangular `3 × 3` Schur-stable matrix with invertible
`1 - M` and a convergent Neumann series. -/
theorem exists_isSchurStable_fin_three_witnesses :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 2 0 ≠ 0 ∧
      M.IsSchurStable ∧ IsUnit (1 - M) ∧ (1 - M).det ≠ 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 / 4 | 0, 1 => 1 / 4 | 1, 0 => -1 / 4 | 1, 1 => 1 / 4 | 1, 2 => 1 / 4
      | 2, 0 => 1 / 4 | 2, 2 => 1 / 4 | _, _ => 0
  have htr : M.trace = 3 / 4 := by rw [Matrix.trace_fin_three]; norm_num [M]
  have hm2 : M.principalMinorSum 2 = 1 / 4 := by
    rw [Matrix.principalMinorSum_two_fin_three]; norm_num [M]
  have hdet : M.det = 3 / 64 := by rw [Matrix.det_fin_three]; norm_num [M]
  have hstab : M.IsSchurStable := by
    rw [isSchurStable_fin_three_iff_jury, htr, hm2, hdet]; norm_num
  exact ⟨M, by norm_num [M], by norm_num [M], by norm_num [M], by norm_num [M],
    hstab, hstab.isUnit_one_sub, hstab.det_one_sub_ne_zero⟩

end Matrix

end
