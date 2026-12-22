/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.SkewOrthogonalPfaffian
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# De Bruijn's Pfaffian Simplex Integration Identities

This module develops De Bruijn's Pfaffian integration identities over the open ordered simplex
`(u, v)_<^m = {x : Fin m → ℝ | x_0 < ⋯ < x_{m-1} ∧ ∀ i, x_i ∈ (u, v)}` in both even and odd
dimensions under standard Lean axioms, together with the elementary-symmetric expansion and
positivity of lacunary Vandermonde determinants and the resulting `Pf = √det` formulas for
nonnegative monomial weights.

## Main declarations

* `ProbabilityTheory.simplexOrderedBox`, `ProbabilityTheory.simplexOrderedBox_def`,
  `ProbabilityTheory.mem_simplexOrderedBox`, `ProbabilityTheory.isOpen_simplexOrderedBox`,
  `ProbabilityTheory.measurableSet_simplexOrderedBox`,
  `ProbabilityTheory.simplexOrderedBox_eq_empty_of_ge`: the open ordered simplex in `(u, v)^m`.
* `ProbabilityTheory.simplexSkewEntry`, `ProbabilityTheory.simplexSkewMatrix`,
  `ProbabilityTheory.simplexSkewMatrix_transpose`,
  `ProbabilityTheory.simplexSkewMatrix_eq_two_smul_skewGram`,
  `ProbabilityTheory.simplexSkewEntry_eq_intervalIntegral`: skew-symmetric iterated simplex
  integral pairing and matrix, its identification with `2 • skewGram (Set.Ioo u v) f`, and its
  representation via interval integrals on `u..v` when `u ≤ v`.
* `ProbabilityTheory.pfaffian_smul`, `ProbabilityTheory.pfaffian_laplace_last`: homogeneous scaling
  `Pf(c • A) = c^k Pf(A)` and Laplace expansion of the Pfaffian of a skew-symmetric
  `2(k + 1) × 2(k + 1)` matrix along its last row and column.
* `ProbabilityTheory.integral_pi_Ioo_det_mul_realSign`,
  `ProbabilityTheory.integral_simplexOrderedBox_det_even`,
  `ProbabilityTheory.integral_simplexOrderedBox_det_odd`: permutation symmetrization on `(u, v)^N`
  and De Bruijn's ordered-simplex determinant integration formulas for `m = 2k` and `m = 2k + 1`.
* `ProbabilityTheory.det_lacunaryVandermonde_eq`,
  `ProbabilityTheory.det_lacunaryVandermonde_nonneg`,
  `ProbabilityTheory.pfaffian_simplexSkewMatrix_monomial_nonneg`,
  `ProbabilityTheory.pfaffian_simplexSkewMatrix_monomial_eq_sqrt_det`,
  `ProbabilityTheory.pfaffian_submatrix_simplexSkewMatrix_monomial_nonneg`,
  `ProbabilityTheory.pfaffian_submatrix_simplexSkewMatrix_monomial_eq_sqrt_det`,
  `ProbabilityTheory.integral_simplexOrderedBox_det_monomial_even_eq_sqrt_det`,
  `ProbabilityTheory.integral_simplexOrderedBox_det_monomial_odd_eq_sum_sqrt_det`: lacunary
  Vandermonde nonnegativity and `Pf = √det` reductions for nonnegative monomial weights on `(u, v)`
  with `0 ≤ u`.

## Formalization notes

None.

## References

* Armine Bagyan, Donald Richards, *Hoffmann-J{\o}rgensen Inequalities for Random Walks on the
  Cone of Positive Definite Matrices*, arXiv:2206.10138 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Matrix

namespace ProbabilityTheory

/-! ### Ordered simplex in `(u, v)^m` and skew-symmetric iterated simplex integrals -/

/-- The open ordered simplex `{x : Fin m → ℝ | StrictMono x ∧ ∀ i, x i ∈ Set.Ioo u v}` inside the
open hypercube `(u, v)^m`. -/
def simplexOrderedBox (m : ℕ) (u v : ℝ) : Set (Fin m → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Set.Ioo u v}

/-- Definitional expansion of `ProbabilityTheory.simplexOrderedBox`. -/
theorem simplexOrderedBox_def (m : ℕ) (u v : ℝ) :
    simplexOrderedBox m u v = {x | StrictMono x ∧ ∀ i, x i ∈ Set.Ioo u v} := by
  rfl

@[simp, grind =]
theorem mem_simplexOrderedBox {m : ℕ} {u v : ℝ} {x : Fin m → ℝ} :
    x ∈ simplexOrderedBox m u v ↔ StrictMono x ∧ ∀ i, x i ∈ Set.Ioo u v := by
  rfl

/-- The ordered simplex `simplexOrderedBox m u v` is an open subset of `Fin m → ℝ`. -/
theorem isOpen_simplexOrderedBox (m : ℕ) (u v : ℝ) :
    IsOpen (simplexOrderedBox m u v) := by
  have heq : simplexOrderedBox m u v =
      (⋂ (a : Fin m) (b : Fin m) (_ : a < b), {x : Fin m → ℝ | x a < x b}) ∩
        ⋂ i : Fin m, (fun x : Fin m → ℝ ↦ x i) ⁻¹' Set.Ioo u v := by
    ext x; simp [simplexOrderedBox_def, StrictMono]
  rw [heq]
  refine IsOpen.inter
    (isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply a) (continuous_apply b))
    (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i))

/-- The ordered simplex `simplexOrderedBox m u v` is Borel measurable. -/
theorem measurableSet_simplexOrderedBox (m : ℕ) (u v : ℝ) :
    MeasurableSet (simplexOrderedBox m u v) :=
  (isOpen_simplexOrderedBox m u v).measurableSet

/-- In positive dimension `0 < m`, `simplexOrderedBox m u v` is empty whenever `v ≤ u`. -/
theorem simplexOrderedBox_eq_empty_of_ge {m : ℕ} (hm : 0 < m) {u v : ℝ} (hvu : v ≤ u) :
    simplexOrderedBox m u v = ∅ := by
  ext x
  simp only [mem_simplexOrderedBox, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hx⟩
  obtain ⟨h1, h2⟩ := hx ⟨0, hm⟩
  linarith

/-- The skew-symmetric iterated integral pairing of `f, g : ℝ → ℝ` on `(u, v)`:
`(∫_{y ∈ (u, v)} g(y) ∫_{x ∈ (u, y)} f(x) dx dy) -
 (∫_{y ∈ (u, v)} f(y) ∫_{x ∈ (u, y)} g(x) dx dy)`. -/
def simplexSkewEntry (f g : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (∫ y in Set.Ioo u v, g y * (∫ x in Set.Ioo u y, f x)) -
    (∫ y in Set.Ioo u v, f y * (∫ x in Set.Ioo u y, g x))

/-- Definitional expansion of `ProbabilityTheory.simplexSkewEntry`. -/
theorem simplexSkewEntry_def (f g : ℝ → ℝ) (u v : ℝ) :
    simplexSkewEntry f g u v =
      (∫ y in Set.Ioo u v, g y * (∫ x in Set.Ioo u y, f x)) -
        (∫ y in Set.Ioo u v, f y * (∫ x in Set.Ioo u y, g x)) := by
  rfl

@[simp]
theorem simplexSkewEntry_self (f : ℝ → ℝ) (u v : ℝ) :
    simplexSkewEntry f f u v = 0 := by
  rw [simplexSkewEntry_def, sub_self]

/-- Skew-symmetry of `simplexSkewEntry` under swapping its two function arguments. -/
theorem simplexSkewEntry_swap (f g : ℝ → ℝ) (u v : ℝ) :
    simplexSkewEntry g f u v = -simplexSkewEntry f g u v := by
  rw [simplexSkewEntry_def, simplexSkewEntry_def, neg_sub]

/-- `simplexSkewEntry f g u v` depends only on the restrictions of `f` and `g` to `(u, v)`. -/
theorem simplexSkewEntry_congr {f₁ f₂ g₁ g₂ : ℝ → ℝ} {u v : ℝ}
    (hf : Set.EqOn f₁ f₂ (Set.Ioo u v)) (hg : Set.EqOn g₁ g₂ (Set.Ioo u v)) :
    simplexSkewEntry f₁ g₁ u v = simplexSkewEntry f₂ g₂ u v := by
  have hterm {a₁ a₂ b₁ b₂ : ℝ → ℝ}
      (ha : Set.EqOn a₁ a₂ (Set.Ioo u v)) (hb : Set.EqOn b₁ b₂ (Set.Ioo u v)) :
      (∫ y in Set.Ioo u v, b₁ y * (∫ x in Set.Ioo u y, a₁ x)) =
        ∫ y in Set.Ioo u v, b₂ y * (∫ x in Set.Ioo u y, a₂ x) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    rw [hb hy]
    congr 1
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      ha ⟨hx.1, hx.2.trans hy.2⟩
  rw [simplexSkewEntry_def, simplexSkewEntry_def, hterm hf hg, hterm hg hf]

/-- The `m × m` skew-symmetric matrix of iterated simplex integrals of a family
`f : Fin m → ℝ → ℝ` on `(u, v)`. -/
def simplexSkewMatrix {m : ℕ} (f : Fin m → ℝ → ℝ) (u v : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ simplexSkewEntry (f i) (f j) u v

/-- Definitional expansion of `ProbabilityTheory.simplexSkewMatrix`. -/
theorem simplexSkewMatrix_def {m : ℕ} (f : Fin m → ℝ → ℝ) (u v : ℝ) :
    simplexSkewMatrix f u v = Matrix.of fun i j ↦ simplexSkewEntry (f i) (f j) u v := by
  rfl

@[simp, grind =]
theorem simplexSkewMatrix_apply {m : ℕ} (f : Fin m → ℝ → ℝ) (u v : ℝ) (i j : Fin m) :
    simplexSkewMatrix f u v i j = simplexSkewEntry (f i) (f j) u v := by
  rfl

theorem simplexSkewMatrix_diag {m : ℕ} (f : Fin m → ℝ → ℝ) (u v : ℝ) (i : Fin m) :
    simplexSkewMatrix f u v i i = 0 := by
  rw [simplexSkewMatrix_apply, simplexSkewEntry_self]

/-- `simplexSkewMatrix f u v` is skew-symmetric for every family `f` and endpoints `u, v`. -/
theorem simplexSkewMatrix_transpose {m : ℕ} (f : Fin m → ℝ → ℝ) (u v : ℝ) :
    (simplexSkewMatrix f u v)ᵀ = -simplexSkewMatrix f u v := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, simplexSkewMatrix_apply, simplexSkewMatrix_apply,
    simplexSkewEntry_swap]

@[simp]
theorem simplexSkewMatrix_submatrix {m n : ℕ} (f : Fin m → ℝ → ℝ) (u v : ℝ)
    (e : Fin n → Fin m) :
    (simplexSkewMatrix f u v).submatrix e e = simplexSkewMatrix (f ∘ e) u v := by
  ext i j
  simp only [Matrix.submatrix_apply, simplexSkewMatrix_apply, Function.comp_apply]

/-- `simplexSkewMatrix f u v` depends only on the values of each `f i` on `Set.Ioo u v`. -/
theorem simplexSkewMatrix_congr {m : ℕ} {f₁ f₂ : Fin m → ℝ → ℝ} {u v : ℝ}
    (hf : ∀ i, Set.EqOn (f₁ i) (f₂ i) (Set.Ioo u v)) :
    simplexSkewMatrix f₁ u v = simplexSkewMatrix f₂ u v := by
  ext i j
  rw [simplexSkewMatrix_apply, simplexSkewMatrix_apply]
  exact simplexSkewEntry_congr (hf i) (hf j)

private lemma integrable_bounded_mul_prod_Ioo {u v : ℝ} {φ : ℝ × ℝ → ℝ} {g₁ g₂ : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hφ_bd : ∀ p, |φ p| ≤ 1)
    (hg₁ : IntegrableOn g₁ (Set.Ioo u v) volume)
    (hg₂ : IntegrableOn g₂ (Set.Ioo u v) volume) :
    Integrable (fun p : ℝ × ℝ ↦ φ p * g₁ p.1 * g₂ p.2)
      ((volume.restrict (Set.Ioo u v)).prod (volume.restrict (Set.Ioo u v))) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2)
      ((volume.restrict (Set.Ioo u v)).prod (volume.restrict (Set.Ioo u v))) :=
    hg₁.mul_prod hg₂
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ p * g₁ p.1 * g₂ p.2)
      ((volume.restrict (Set.Ioo u v)).prod (volume.restrict (Set.Ioo u v))) := by
    have h1 := hφ_meas.aestronglyMeasurable
      (μ := (volume.restrict (Set.Ioo u v)).prod (volume.restrict (Set.Ioo u v)))
    refine (h1.mul hprod.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.mul_apply, mul_assoc]
  refine MeasureTheory.Integrable.mono hprod hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (hφ_bd p)

private lemma integrableOn_ite_mul_Ioo {u v : ℝ} {p : ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {y | p y}) (c : ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo u v) volume) :
    IntegrableOn (fun y ↦ (if p y then (1 : ℝ) else 0) * c * g y) (Set.Ioo u v) volume := by
  have hm : Measurable (fun y : ℝ ↦ if p y then (1 : ℝ) else 0) :=
    measurable_const.ite hp measurable_const
  refine MeasureTheory.Integrable.mono (hg.const_mul c)
    ((hm.aestronglyMeasurable.mul (hg.const_mul c).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.mul_apply, mul_assoc]))
    (Filter.Eventually.of_forall fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (by split_ifs <;> norm_num))

/-- Fubini representation of `simplexSkewEntry f g u v` as a double integral against
`realSign (y - x)` over `(u, v) × (u, v)`. -/
theorem simplexSkewEntry_eq_integral_realSign {f g : ℝ → ℝ} {u v : ℝ}
    (hf : IntegrableOn f (Set.Ioo u v) volume) (hg : IntegrableOn g (Set.Ioo u v) volume) :
    simplexSkewEntry f g u v =
      ∫ x in Set.Ioo u v, ∫ y in Set.Ioo u v, realSign (y - x) * f x * g y := by
  let s := Set.Ioo u v
  have hlt_int {a b : ℝ → ℝ} (ha : IntegrableOn a s volume) (hb : IntegrableOn b s volume) :
      Integrable (fun p : ℝ × ℝ ↦ (if p.1 < p.2 then (1 : ℝ) else 0) * a p.1 * b p.2)
        ((volume.restrict s).prod (volume.restrict s)) :=
    integrable_bounded_mul_prod_Ioo
      (measurable_const.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const)
      (fun _ ↦ by split_ifs <;> norm_num) ha hb
  have hgt_int :
      Integrable (fun p : ℝ × ℝ ↦ (if p.2 < p.1 then (1 : ℝ) else 0) * f p.1 * g p.2)
        ((volume.restrict s).prod (volume.restrict s)) :=
    integrable_bounded_mul_prod_Ioo
      (measurable_const.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const)
      (fun _ ↦ by split_ifs <;> norm_num) hf hg
  have hiter {a b : ℝ → ℝ} (ha : IntegrableOn a s volume) (hb : IntegrableOn b s volume) :
      (∫ y in s, b y * (∫ x in Set.Ioo u y, a x)) =
        ∫ x in s, ∫ y in s, (if x < y then (1 : ℝ) else 0) * a x * b y := by
    rw [MeasureTheory.integral_integral_swap (hlt_int ha hb)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hsub : Set.Ioo u y = s ∩ Set.Iio y := by
      ext x; simp only [s, Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Iio]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hy.2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hsub, ← MeasureTheory.integral_const_mul,
      show (∫ x in s ∩ Set.Iio y, b y * a x) =
        ∫ x in Set.Iio y, b y * a x ∂(volume.restrict s) from by
          rw [Measure.restrict_restrict measurableSet_Iio, Set.inter_comm],
      ← MeasureTheory.integral_indicator measurableSet_Iio]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    by_cases h : x < y <;> simp [h, mul_comm]
  rw [simplexSkewEntry_def, hiter hf hg, hiter hg hf]
  have hswap :
      (∫ x in s, ∫ y in s, (if x < y then (1 : ℝ) else 0) * g x * f y) =
        ∫ x in s, ∫ y in s, (if y < x then (1 : ℝ) else 0) * f x * g y := by
    rw [MeasureTheory.integral_integral_swap (hlt_int hg hf)]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring))
  rw [hswap, ← MeasureTheory.integral_sub (hlt_int hf hg).integral_prod_left
    hgt_int.integral_prod_left]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  have h1 := integrableOn_ite_mul_Ioo (p := fun y ↦ x < y) measurableSet_Ioi (f x) hg
  have h2 := integrableOn_ite_mul_Ioo (p := fun y ↦ y < x) measurableSet_Iio (f x) hg
  dsimp only; rw [← MeasureTheory.integral_sub h1 h2]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  rw [realSign_def]
  rcases lt_trichotomy x y with h | rfl | h
  · simp [h, sub_pos.mpr h, not_lt.mpr h.le]
  · simp
  · simp [h, not_lt.mpr h.le, sub_neg.mpr h]

/-- For any family `f : Fin m → ℝ → ℝ` integrable on `(u, v)`, the iterated simplex matrix
`simplexSkewMatrix f u v` equals twice the skew-symmetric Gram matrix `skewGram (Set.Ioo u v) f`. -/
theorem simplexSkewMatrix_eq_two_smul_skewGram {m : ℕ} {u v : ℝ} {f : Fin m → ℝ → ℝ}
    (hf : ∀ i, IntegrableOn (f i) (Set.Ioo u v) volume) :
    simplexSkewMatrix f u v = (2 : ℝ) • skewGram (Set.Ioo u v) f := by
  ext i j
  rw [simplexSkewMatrix_apply, Matrix.smul_apply, smul_eq_mul, skewGram_def,
    simplexSkewEntry_eq_integral_realSign (hf i) (hf j)]
  ring

/-- For `u ≤ v`, `simplexSkewEntry f g u v` coincides with the difference of oriented interval
integrals `(∫ t in u..v, g t * ∫ s in u..t, f s) - (∫ t in u..v, f t * ∫ s in u..t, g s)`. -/
theorem simplexSkewEntry_eq_intervalIntegral (f g : ℝ → ℝ) {u v : ℝ} (huv : u ≤ v) :
    simplexSkewEntry f g u v =
      (∫ t in u..v, g t * (∫ s in u..t, f s)) -
        (∫ t in u..v, f t * (∫ s in u..t, g s)) := by
  have hterm (a b : ℝ → ℝ) :
      (∫ t in Set.Ioo u v, b t * (∫ s in Set.Ioo u t, a s)) =
        ∫ t in u..v, b t * (∫ s in u..t, a s) := by
    rw [intervalIntegral.integral_of_le huv, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [simplexSkewEntry_def, hterm f g, hterm g f]

/-! ### Homogeneous scaling of Pfaffians and even-dimensional simplex De Bruijn identity -/

/-- Homogeneous degree-`k` scaling of the Pfaffian of a `2k × 2k` real matrix:
`pfaffian (c • A) = c ^ k * pfaffian A`. -/
@[simp]
theorem pfaffian_smul {k : ℕ} (c : ℝ) (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) :
    pfaffian (c • A) = c ^ k * pfaffian A := by
  rw [pfaffian_def, pfaffian_def]
  have hterm (σ : Equiv.Perm (Fin (2 * k))) :
      (Equiv.Perm.sign σ : ℝ) *
          (∏ r : Fin k, (c • A) (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) =
        c ^ k * ((Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin k, A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

private lemma volume_eq_zero_coord_eq {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (volume : Measure (Fin N → ℝ)) {x : Fin N → ℝ | x i = x j} = 0 := by
  let S : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {x : Fin N → ℝ | x i = x j}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; linarith
      zero_mem' := rfl
      smul_mem' := fun c {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply] at ha ⊢; rw [ha] }
  refine MeasureTheory.Measure.addHaar_submodule volume S fun htop ↦ ?_
  have hv : (fun k : Fin N ↦ if k = i then (1 : ℝ) else 0) ∈ S := htop ▸ Submodule.mem_top
  have h1 : (if i = i then (1 : ℝ) else 0) = if j = i then 1 else 0 := hv
  simp [hij.symm] at h1

private lemma abs_prod_le_one_finset {ι : Type*} (t : Finset ι) {g : ι → ℝ}
    (hg : ∀ i ∈ t, |g i| ≤ 1) : |∏ i ∈ t, g i| ≤ 1 := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    exact (mul_le_mul (hg a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) (abs_nonneg _) zero_le_one).trans_eq
      (mul_one 1)

/-- Symmetrization of `det(f_i(x_j)) ∏_{i < j} sgn(x_j - x_i)` over `Perm (Fin N)` on `(u, v)^N`,
reducing the hypercube integral to `N!` times the integral over `simplexOrderedBox N u v`. -/
theorem integral_pi_Ioo_det_mul_realSign (N : ℕ) {u v : ℝ}
    {f : Fin N → ℝ → ℝ} (hf : ∀ i : Fin N, IntegrableOn (f i) (Set.Ioo u v) volume) :
    ∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioo u v),
        (Matrix.of fun i j ↦ f i (x j)).det *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) =
      (Nat.factorial N : ℝ) *
        ∫ x in simplexOrderedBox N u v, (Matrix.of fun i j ↦ f i (x j)).det := by
  classical
  let F : (Fin N → ℝ) → ℝ := fun x ↦
    (Matrix.of fun i j ↦ f i (x j)).det *
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)
  have hF_symm (τ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : F (x ∘ τ) = F x := by
    dsimp only [F, Function.comp_apply]
    have hdet : (Matrix.of fun i j ↦ f i (x (τ j))).det =
        (Equiv.Perm.sign τ : ℝ) * (Matrix.of fun i j ↦ f i (x j)).det := by
      rw [show (Matrix.of fun i j ↦ f i (x (τ j))) =
        (Matrix.of fun i j ↦ f i (x j)).submatrix id τ from by ext i j; rfl,
        Matrix.det_permute']
    have hsgn : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x (τ j) - x (τ i))) =
        (Equiv.Perm.sign τ : ℝ) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i) :=
      τ.prod_Ioi_comp_eq_sign_mul_prod (f := fun i j ↦ realSign (x j - x i))
        (fun i j ↦ by rw [← neg_sub (x i) (x j), realSign_neg])
    have hsq : ((Equiv.Perm.sign τ : ℤ) : ℝ) ^ 2 = 1 := by
      have h1 : (Equiv.Perm.sign τ : ℤ) ^ 2 = 1 := by
        rw [sq, ← Units.val_mul, ← sq, Int.units_sq, Units.val_one]
      exact_mod_cast h1
    rw [hdet, hsgn]
    calc (Equiv.Perm.sign τ : ℝ) * (Matrix.of fun i j ↦ f i (x j)).det *
          ((Equiv.Perm.sign τ : ℝ) * ∏ i, ∏ j ∈ Finset.Ioi i, realSign (x j - x i))
        = ((Equiv.Perm.sign τ : ℤ) : ℝ) ^ 2 *
            ((Matrix.of fun i j ↦ f i (x j)).det *
              ∏ i, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) := by ring
      _ = F x := by rw [hsq, one_mul]
  have hpi_box :
      (volume : Measure (Fin N → ℝ)).restrict (Set.univ.pi fun _ : Fin N ↦ Set.Ioo u v) =
        Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ).restrict (Set.Ioo u v) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin N ↦ (volume : Measure ℝ)) _
  have hdet_int :
      IntegrableOn (fun x : Fin N → ℝ ↦ (Matrix.of fun i j ↦ f i (x j)).det)
        (Set.univ.pi fun _ : Fin N ↦ Set.Ioo u v) volume := by
    simp_rw [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    refine MeasureTheory.integrable_finsetSum _ fun σ _ ↦ ?_
    rw [hpi_box]
    exact (Integrable.fintype_prod fun j ↦ hf (σ j)).const_mul _
  have hF_int : IntegrableOn F (Set.univ.pi fun _ : Fin N ↦ Set.Ioo u v) volume := by
    have hms : AEStronglyMeasurable
        (fun x : Fin N → ℝ ↦ ∏ i, ∏ j ∈ Finset.Ioi i, realSign (x j - x i))
        (volume.restrict (Set.univ.pi fun _ : Fin N ↦ Set.Ioo u v)) :=
      (Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
        measurable_realSign.comp ((measurable_pi_apply j).sub (measurable_pi_apply i)))
        |>.aestronglyMeasurable
    refine MeasureTheory.Integrable.mono hdet_int (hdet_int.aestronglyMeasurable.mul hms)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_prod_le_one_finset _ fun _ _ ↦ abs_prod_le_one_finset _ fun _ _ ↦ abs_realSign_le_one _)
  let Δ : Equiv.Perm (Fin N) → Set (Fin N → ℝ) := fun τ ↦
    {x : Fin N → ℝ | StrictMono (x ∘ τ) ∧ ∀ i, x i ∈ Set.Ioo u v}
  have hΔ_meas (τ : Equiv.Perm (Fin N)) : MeasurableSet (Δ τ) := by
    have heq : Δ τ =
        (⋂ (a : Fin N) (b : Fin N) (_ : a < b), {x : Fin N → ℝ | x (τ a) < x (τ b)}) ∩
          Set.univ.pi (fun _ : Fin N ↦ Set.Ioo u v) := by
      ext x; simp [Δ, StrictMono]
    rw [heq]
    refine MeasurableSet.inter ?_ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
    refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_lt (measurable_pi_apply (τ a)) (measurable_pi_apply (τ b))
  have hΔ_disj : Pairwise (Function.onFun Disjoint Δ) := by
    intro τ₁ τ₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x h1 h2
    set ρ : Equiv.Perm (Fin N) := τ₁.symm * τ₂
    have hcomp : StrictMono ((x ∘ τ₁) ∘ ρ) := by
      have heq : (x ∘ τ₁) ∘ ρ = x ∘ τ₂ := funext fun i ↦ by simp [ρ, Equiv.Perm.coe_mul]
      rw [heq]; exact h2.1
    have hperm : StrictMono (ρ : Fin N → Fin N) := fun a b hab ↦ h1.1.lt_iff_lt.mp (hcomp hab)
    have hge_nat : ∀ n (hn : n < N), n ≤ (ρ ⟨n, hn⟩).val := fun n ↦ by
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have h1' := ih (Nat.lt_of_succ_lt hn)
        have h2' : (ρ ⟨n, Nat.lt_of_succ_lt hn⟩).val < (ρ ⟨n + 1, hn⟩).val :=
          hperm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
        omega
    have hρ_id : ρ = 1 := by
      ext i; by_contra hne'
      have hge (k : Fin N) : k.val ≤ (ρ k).val := hge_nat k.val k.isLt
      have hgt : i.val < (ρ i).val := lt_of_le_of_ne (hge i) (Ne.symm hne')
      have hsum_eq : ∑ k : Fin N, (ρ k).val = ∑ k : Fin N, k.val :=
        Equiv.sum_comp ρ (fun k : Fin N ↦ k.val)
      have hsum_lt : ∑ k : Fin N, k.val < ∑ k : Fin N, (ρ k).val :=
        Finset.sum_lt_sum (fun k _ ↦ hge k) ⟨i, Finset.mem_univ i, hgt⟩
      omega
    exact hne (inv_mul_eq_one.mp hρ_id)
  have hΔ_sub (τ : Equiv.Perm (Fin N)) : Δ τ ⊆ Set.univ.pi (fun _ : Fin N ↦ Set.Ioo u v) :=
    fun _ hx i _ ↦ hx.2 i
  have hae : (Set.univ.pi (fun _ : Fin N ↦ Set.Ioo u v)) =ᵐ[volume]
      ⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), Δ τ := by
    refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
    · have hdiff_sub :
          (Set.univ.pi (fun _ : Fin N ↦ Set.Ioo u v)) \
              (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), Δ τ) ⊆
            ⋃ p ∈ ({p : Fin N × Fin N | p.1 ≠ p.2} : Set _),
              {x : Fin N → ℝ | x p.1 = x p.2} := by
        intro x ⟨hx_s, hx_not⟩
        by_contra hno
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hno
        have hinj : Function.Injective x := fun a b hab ↦ by
          by_contra hne; exact hno (a, b) hne hab
        let τ : Equiv.Perm (Fin N) := Tuple.sort x
        have hsmono : StrictMono (x ∘ τ) :=
          (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp τ.injective)
        exact hx_not (Set.mem_biUnion (Finset.mem_univ τ) ⟨hsmono, fun i ↦ hx_s i (Set.mem_univ i)⟩)
      refine measure_mono_null hdiff_sub ?_
      rw [MeasureTheory.measure_biUnion_null_iff (Set.to_countable _)]
      exact fun _ hp ↦ volume_eq_zero_coord_eq hp
    · rw [Set.sdiff_eq_empty.mpr (Set.iUnion₂_subset fun τ _ ↦ hΔ_sub τ), measure_empty]
  have hterm (τ : Equiv.Perm (Fin N)) :
      ∫ x in Δ τ, F x = ∫ x in simplexOrderedBox N u v, F x := by
    let e : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) τ.symm
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N ↦ (volume : Measure ℝ)) τ.symm
    have he_app (x : Fin N → ℝ) : e x = x ∘ τ := by
      ext i; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have hpre : e ⁻¹' simplexOrderedBox N u v = Δ τ := by
      ext x
      simp only [Set.mem_preimage, mem_simplexOrderedBox, Δ, Set.mem_ofPred_eq, he_app,
        Function.comp_apply]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ by simpa using h2 (τ.symm i)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ h2 (τ i)⟩⟩
    rw [← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding F (simplexOrderedBox N u v)]
    refine MeasureTheory.setIntegral_congr_fun (hpre.symm ▸ hΔ_meas τ) fun x _ ↦ ?_
    rw [he_app, hF_symm τ x]
  rw [MeasureTheory.setIntegral_congr_set hae,
    MeasureTheory.integral_biUnion_finset Finset.univ
      (fun τ _ ↦ hΔ_meas τ) (fun τ₁ _ τ₂ _ hne ↦ hΔ_disj hne)
      (fun τ _ ↦ hF_int.mono_set (hΔ_sub τ))]
  calc ∑ τ : Equiv.Perm (Fin N), ∫ x in Δ τ, F x
      = ∑ _τ : Equiv.Perm (Fin N), ∫ x in simplexOrderedBox N u v, F x :=
        Finset.sum_congr rfl fun τ _ ↦ hterm τ
    _ = (Nat.factorial N : ℝ) * ∫ x in simplexOrderedBox N u v, F x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = (Nat.factorial N : ℝ) *
          ∫ x in simplexOrderedBox N u v, (Matrix.of fun i j ↦ f i (x j)).det := by
        congr 1
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_simplexOrderedBox N u v)
          fun x hx ↦ ?_
        dsimp only [F]
        have h1 : ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i) = 1 :=
          Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦
            realSign_of_pos (sub_pos.mpr (hx.1 (Finset.mem_Ioi.mp hj)))
        rw [h1, mul_one]

/-- **Even-dimensional De Bruijn Pfaffian simplex identity**: for `f : Fin (2 * k) → ℝ → ℝ`
integrable on `Set.Ioo u v`, the integral of `det(f_i(x_j))` over `simplexOrderedBox (2 * k) u v`
equals `pfaffian (simplexSkewMatrix f u v)`. -/
theorem integral_simplexOrderedBox_det_even (k : ℕ) {u v : ℝ}
    {f : Fin (2 * k) → ℝ → ℝ} (hf : ∀ i, IntegrableOn (f i) (Set.Ioo u v) volume) :
    ∫ x in simplexOrderedBox (2 * k) u v, (Matrix.of fun i j ↦ f i (x j)).det =
      pfaffian (simplexSkewMatrix f u v) := by
  have hdeb := debruijn_integral_eq_pfaffian (s := Set.Ioo u v) measurableSet_Ioo hf
  rw [integral_pi_Ioo_det_mul_realSign (2 * k) hf] at hdeb
  have hfac : (((2 * k).factorial : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [simplexSkewMatrix_eq_two_smul_skewGram hf, pfaffian_smul, ← hdeb]
  field_simp [hfac, h2]

/-! ### Laplace expansion of Pfaffians and odd-dimensional simplex De Bruijn identity -/

private def embedCastSucc (k : ℕ) : Fin (2 * k + 1) ↪ Fin (2 * (k + 1)) where
  toFun x := ⟨x.val, by omega⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)

private def liftCyclePerm {k : ℕ} (j : Fin (2 * k + 1))
    (τ : Equiv.Perm (Fin (2 * k))) : Equiv.Perm (Fin (2 * (k + 1))) :=
  Equiv.Perm.viaFintypeEmbedding
    (j.cycleRange.symm * Equiv.Perm.viaFintypeEmbedding τ (Fin.succEmb (2 * k)) *
      (Fin.last (2 * k)).cycleRange)
    (embedCastSucc k)

private lemma liftCyclePerm_eval {k : ℕ} (j : Fin (2 * k + 1))
    (τ : Equiv.Perm (Fin (2 * k))) :
    (liftCyclePerm j τ ⟨2 * k, by omega⟩ = Fin.castSucc j) ∧
      (liftCyclePerm j τ ⟨2 * k + 1, by omega⟩ = Fin.last (2 * k + 1)) ∧
      (∀ i : Fin (2 * k),
        liftCyclePerm j τ ⟨i.val, by omega⟩ = Fin.castSucc (j.succAbove (τ i))) := by
  have h0_not_succ : (0 : Fin (2 * k + 1)) ∉ Set.range (Fin.succEmb (2 * k)) := by
    rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · have harg : (⟨2 * k, by omega⟩ : Fin (2 * (k + 1))) = embedCastSucc k (Fin.last (2 * k)) :=
      Fin.ext rfl
    rw [harg, liftCyclePerm, Equiv.Perm.viaFintypeEmbedding_apply_image,
      Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
      Fin.cycleRange_self,
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ (Fin.succEmb (2 * k)) h0_not_succ,
      Fin.cycleRange_symm_zero]
    exact Fin.ext rfl
  · have hnot : (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 1))) ∉ Set.range (embedCastSucc k) := by
      rintro ⟨x, hx⟩
      have hxlt := x.isLt
      have hv := congrArg Fin.val hx
      change x.val = 2 * k + 1 at hv
      omega
    rw [liftCyclePerm, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ (embedCastSucc k) hnot]
    exact Fin.ext rfl
  · have harg : (⟨i.val, by omega⟩ : Fin (2 * (k + 1))) = embedCastSucc k i.castSucc :=
      Fin.ext rfl
    have hcr : (Fin.last (2 * k)).cycleRange i.castSucc = Fin.succEmb (2 * k) i := by
      ext
      rw [Fin.coe_cycleRange_of_lt (Fin.castSucc_lt_last i)]
      rfl
    rw [harg, liftCyclePerm, Equiv.Perm.viaFintypeEmbedding_apply_image,
      Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
      hcr, Equiv.Perm.viaFintypeEmbedding_apply_image,
      show (Fin.succEmb (2 * k) (τ i) : Fin (2 * k + 1)) = (τ i).succ from rfl,
      Fin.cycleRange_symm_succ]
    exact Fin.ext rfl

private lemma sign_liftCyclePerm {k : ℕ} (j : Fin (2 * k + 1))
    (τ : Equiv.Perm (Fin (2 * k))) :
    (Equiv.Perm.sign (liftCyclePerm j τ) : ℝ) =
      (-1 : ℝ) ^ j.val * (Equiv.Perm.sign τ : ℝ) := by
  rw [liftCyclePerm, Equiv.Perm.viaFintypeEmbedding_sign, map_mul, map_mul,
    Equiv.Perm.sign_symm, Fin.sign_cycleRange, Equiv.Perm.viaFintypeEmbedding_sign,
    Fin.sign_cycleRange]
  push_cast
  have heven : (-1 : ℝ) ^ (2 * k) = 1 := by
    rw [pow_mul]; norm_num
  rw [heven, mul_one]

private def flipLastPair (k : ℕ) (b : Bool) : Equiv.Perm (Fin (2 * (k + 1))) :=
  if b then Equiv.swap ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ else 1

private def swapLastBlock {k : ℕ} (r₀ : Fin (k + 1)) : Equiv.Perm (Fin (2 * (k + 1))) :=
  if r₀.val = k then 1
  else
    Equiv.swap ⟨2 * r₀.val, by omega⟩ ⟨2 * k, by omega⟩ *
      Equiv.swap ⟨2 * r₀.val + 1, by omega⟩ ⟨2 * k + 1, by omega⟩

private lemma sign_swapLastBlock {k : ℕ} (r₀ : Fin (k + 1)) :
    Equiv.Perm.sign (swapLastBlock r₀) = 1 := by
  dsimp only [swapLastBlock]
  split_ifs with hr
  · simp
  · have h1 : (⟨2 * r₀.val, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * k, by omega⟩ :=
      fun h ↦ hr (by have := congrArg Fin.val h; simp only at this; omega)
    have h2 : (⟨2 * r₀.val + 1, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * k + 1, by omega⟩ :=
      fun h ↦ hr (by have := congrArg Fin.val h; simp only at this; omega)
    rw [map_mul, Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2]
    decide

private lemma swapLastBlock_apply_r₀ {k : ℕ} (r₀ : Fin (k + 1)) :
    swapLastBlock r₀ ⟨2 * r₀.val, by omega⟩ = ⟨2 * k, by omega⟩ ∧
      swapLastBlock r₀ ⟨2 * r₀.val + 1, by omega⟩ = ⟨2 * k + 1, by omega⟩ := by
  dsimp only [swapLastBlock]
  split_ifs with hr
  · exact ⟨Fin.ext (by simp [hr]), Fin.ext (by simp [hr])⟩
  · constructor
    · have hne1 : (⟨2 * r₀.val, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * r₀.val + 1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
      have hne2 : (⟨2 * r₀.val, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * k + 1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
      rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
        Equiv.swap_apply_left]
    · have hne1 : (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * r₀.val, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
      have hne2 : (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * k, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
      rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- **Laplace expansion of the Pfaffian along the last row and column**: for every skew-symmetric
`2(k + 1) × 2(k + 1)` real matrix `A` (`Aᵀ = -A`), expanding along `Fin.last (2 * k + 1)` gives
`pfaffian A = ∑ j : Fin (2 * k + 1), (-1)^j * A (castSucc j) last * Pf(A_{delete j, last})`. -/
theorem pfaffian_laplace_last {k : ℕ} {A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ}
    (hA : Aᵀ = -A) :
    pfaffian A =
      ∑ j : Fin (2 * k + 1),
        (-1 : ℝ) ^ j.val * A (Fin.castSucc j) (Fin.last (2 * k + 1)) *
          pfaffian (A.submatrix (Fin.castSucc ∘ Fin.succAbove j)
            (Fin.castSucc ∘ Fin.succAbove j)) := by
  classical
  let Φ : Fin (2 * k + 1) × Fin (k + 1) × Bool × Equiv.Perm (Fin (2 * k)) →
      Equiv.Perm (Fin (2 * (k + 1))) := fun ⟨j, r₀, b, τ⟩ ↦
    liftCyclePerm j τ * flipLastPair k b * swapLastBlock r₀
  have hΦ_block (j : Fin (2 * k + 1)) (r₀ : Fin (k + 1)) (b : Bool)
      (τ : Equiv.Perm (Fin (2 * k))) :
      (Φ ⟨j, r₀, b, τ⟩ ⟨2 * r₀.val, by omega⟩ =
          if b then Fin.last (2 * k + 1) else Fin.castSucc j) ∧
        (Φ ⟨j, r₀, b, τ⟩ ⟨2 * r₀.val + 1, by omega⟩ =
          if b then Fin.castSucc j else Fin.last (2 * k + 1)) := by
    obtain ⟨hs0, hs1⟩ := swapLastBlock_apply_r₀ r₀
    obtain ⟨hl0, hl1, _⟩ := liftCyclePerm_eval j τ
    dsimp only [Φ]
    cases b
    · simp [flipLastPair, hs0, hs1, hl0, hl1]
    · simp [flipLastPair, hs0, hs1, hl0, hl1]
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨j₁, r₁, b₁, τ₁⟩ ⟨j₂, r₂, b₂, τ₂⟩ heq
    have hlast_slot (j : Fin (2 * k + 1)) (r₀ : Fin (k + 1)) (b : Bool)
        (τ : Equiv.Perm (Fin (2 * k))) :
        ((Φ ⟨j, r₀, b, τ⟩).symm (Fin.last (2 * k + 1))).val =
          2 * r₀.val + (if b then 0 else 1) := by
      obtain ⟨h0, h1⟩ := hΦ_block j r₀ b τ
      cases b
      · have hs : (Φ ⟨j, r₀, false, τ⟩).symm (Fin.last (2 * k + 1)) =
            ⟨2 * r₀.val + 1, by omega⟩ :=
          (Φ ⟨j, r₀, false, τ⟩).injective (by rw [Equiv.apply_symm_apply]; simpa using h1.symm)
        rw [hs]; simp
      · have hs : (Φ ⟨j, r₀, true, τ⟩).symm (Fin.last (2 * k + 1)) =
            ⟨2 * r₀.val, by omega⟩ :=
          (Φ ⟨j, r₀, true, τ⟩).injective (by rw [Equiv.apply_symm_apply]; simpa using h0.symm)
        rw [hs]; simp
    have hidx : ((Φ ⟨j₁, r₁, b₁, τ₁⟩).symm (Fin.last (2 * k + 1))).val =
        ((Φ ⟨j₂, r₂, b₂, τ₂⟩).symm (Fin.last (2 * k + 1))).val :=
      congrArg (fun σ ↦ (σ.symm (Fin.last (2 * k + 1))).val) heq
    rw [hlast_slot, hlast_slot] at hidx
    have hr_eq : r₁ = r₂ := by
      ext; cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hidx <;> omega
    subst hr_eq
    have hb_eq : b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hidx <;>
        first | rfl | omega
    subst hb_eq
    have hj_eq : j₁ = j₂ := by
      apply Fin.castSucc_injective
      cases b₁
      · have h0 : Φ ⟨j₁, r₁, false, τ₁⟩ ⟨2 * r₁.val, by omega⟩ =
            Φ ⟨j₂, r₁, false, τ₂⟩ ⟨2 * r₁.val, by omega⟩ :=
          congrArg (fun σ ↦ σ ⟨2 * r₁.val, by omega⟩) heq
        rwa [(hΦ_block j₁ r₁ false τ₁).1, (hΦ_block j₂ r₁ false τ₂).1] at h0
      · have h1 : Φ ⟨j₁, r₁, true, τ₁⟩ ⟨2 * r₁.val + 1, by omega⟩ =
            Φ ⟨j₂, r₁, true, τ₂⟩ ⟨2 * r₁.val + 1, by omega⟩ :=
          congrArg (fun σ ↦ σ ⟨2 * r₁.val + 1, by omega⟩) heq
        rwa [(hΦ_block j₁ r₁ true τ₁).2, (hΦ_block j₂ r₁ true τ₂).2] at h1
    subst hj_eq
    have hlift_eq : liftCyclePerm j₁ τ₁ = liftCyclePerm j₁ τ₂ :=
      mul_right_cancel (mul_right_cancel heq)
    have hτ_eq : τ₁ = τ₂ := by
      ext i
      have hi := congrArg (fun σ ↦ σ ⟨i.val, by omega⟩) hlift_eq
      rw [(liftCyclePerm_eval j₁ τ₁).2.2 i, (liftCyclePerm_eval j₁ τ₂).2.2 i] at hi
      exact congrArg Fin.val (j₁.succAbove_right_injective (Fin.castSucc_injective _ hi))
    subst hτ_eq
    rfl
  have hcard :
      Fintype.card (Fin (2 * k + 1) × Fin (k + 1) × Bool × Equiv.Perm (Fin (2 * k))) =
        Fintype.card (Equiv.Perm (Fin (2 * (k + 1)))) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_perm]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ (2 * k + 1),
      Nat.factorial_succ (2 * k)]
    ring
  let eΦ := Equiv.ofBijective Φ ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard⟩)
  rw [pfaffian_def, ← Equiv.sum_comp eΦ]
  have hterm (j : Fin (2 * k + 1)) (r₀ : Fin (k + 1)) (b : Bool)
      (τ : Equiv.Perm (Fin (2 * k))) :
      (Equiv.Perm.sign (eΦ (j, r₀, b, τ)) : ℝ) *
          (∏ r : Fin (k + 1),
            A (eΦ (j, r₀, b, τ) ⟨2 * r.val, by omega⟩)
              (eΦ (j, r₀, b, τ) ⟨2 * r.val + 1, by omega⟩)) =
        (-1 : ℝ) ^ j.val * A (Fin.castSucc j) (Fin.last (2 * k + 1)) *
          ((Equiv.Perm.sign τ : ℝ) *
            ∏ s : Fin k,
              A (Fin.castSucc (Fin.succAbove j (τ ⟨2 * s.val, by omega⟩)))
                (Fin.castSucc (Fin.succAbove j (τ ⟨2 * s.val + 1, by omega⟩)))) := by
    change (Equiv.Perm.sign (Φ (j, r₀, b, τ)) : ℝ) *
        (∏ r : Fin (k + 1),
          A (Φ (j, r₀, b, τ) ⟨2 * r.val, by omega⟩)
            (Φ (j, r₀, b, τ) ⟨2 * r.val + 1, by omega⟩)) = _
    have hsgn : (Equiv.Perm.sign (Φ (j, r₀, b, τ)) : ℝ) =
        (-1 : ℝ) ^ j.val * (Equiv.Perm.sign τ : ℝ) * (if b then -1 else 1) := by
      dsimp only [Φ]
      rw [map_mul, map_mul, sign_swapLastBlock, mul_one]
      push_cast
      rw [sign_liftCyclePerm]
      cases b
      · simp [flipLastPair]
      · have hne : (⟨2 * k, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * k + 1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
        simp [flipLastPair, Equiv.Perm.sign_swap hne]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    have hfac0 : (if b then (-1 : ℝ) else 1) *
        A (Φ (j, r₀, b, τ) ⟨2 * r₀.val, by omega⟩)
          (Φ (j, r₀, b, τ) ⟨2 * r₀.val + 1, by omega⟩) =
        A (Fin.castSucc j) (Fin.last (2 * k + 1)) := by
      rw [(hΦ_block j r₀ b τ).1, (hΦ_block j r₀ b τ).2]
      cases b
      · simp
      · have hskew : A (Fin.last (2 * k + 1)) (Fin.castSucc j) =
            -A (Fin.castSucc j) (Fin.last (2 * k + 1)) := by
          have := congrArg (fun M ↦ M (Fin.castSucc j) (Fin.last (2 * k + 1))) hA
          simpa [Matrix.transpose_apply] using this
        simp [hskew]
    let ρ : Fin k → Fin (k + 1) := fun s ↦
      if s.val = r₀.val then ⟨k, by omega⟩ else ⟨s.val, by omega⟩
    have hρ_inj : Function.Injective ρ := by
      intro s₁ s₂ h
      dsimp only [ρ] at h
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (h1.trans h2.symm)
      · have hv := Fin.mk.inj h; omega
      · have hv := Fin.mk.inj h; omega
      · exact Fin.ext (Fin.mk.inj h)
    have hρ_img : Finset.univ.image ρ = Finset.univ.erase r₀ := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hr
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        dsimp only [ρ]; split_ifs with hs
        · intro he; have := congrArg Fin.val he; simp only at this; omega
        · intro he; exact hs (congrArg Fin.val he)
      · rw [Finset.card_image_of_injective _ hρ_inj,
          Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin]; omega
    have hrest :
        (∏ r ∈ Finset.univ.erase r₀,
          A (Φ (j, r₀, b, τ) ⟨2 * r.val, by omega⟩)
            (Φ (j, r₀, b, τ) ⟨2 * r.val + 1, by omega⟩)) =
        ∏ s : Fin k,
          A (Fin.castSucc (Fin.succAbove j (τ ⟨2 * s.val, by omega⟩)))
            (Fin.castSucc (Fin.succAbove j (τ ⟨2 * s.val + 1, by omega⟩))) := by
      rw [← hρ_img, Finset.prod_image (fun _ _ _ _ h ↦ hρ_inj h)]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      have hsp (p : ℕ) (hp : p < 2) :
          swapLastBlock r₀ ⟨2 * (ρ s).val + p, by omega⟩ = ⟨2 * s.val + p, by omega⟩ := by
        dsimp only [ρ, swapLastBlock]
        by_cases hsr : s.val = r₀.val
        · have hrk : r₀.val ≠ k := by omega
          simp only [hsr, ↓reduceIte, hrk]
          rcases Nat.eq_zero_or_pos p with rfl | hp1
          · have hne1 : (⟨2 * k + 0, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * r₀.val + 1, by omega⟩ :=
              fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
            have hne2 : (⟨2 * k + 0, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * k + 1, by omega⟩ :=
              fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
            rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            have heq : (⟨2 * k + 0, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * k, by omega⟩ :=
              Fin.ext (by simp)
            rw [heq, Equiv.swap_apply_right]
            exact Fin.ext (by simp)
          · have hp_eq : p = 1 := by omega
            subst hp_eq
            have hne1 : (⟨2 * r₀.val + 1, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * r₀.val, by omega⟩ :=
              fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
            have hne2 : (⟨2 * r₀.val + 1, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * k, by omega⟩ :=
              fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
            rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · simp only [hsr, ↓reduceIte]
          split_ifs with hrk
          · rfl
          · have hne1 : (⟨2 * s.val + p, by omega⟩ : Fin (2 * (k + 1))) ≠
                ⟨2 * r₀.val + 1, by omega⟩ :=
              fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
            have hne2 : (⟨2 * s.val + p, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * k + 1, by omega⟩ :=
              fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
            have hne3 : (⟨2 * s.val + p, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * r₀.val, by omega⟩ :=
              fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
            have hne4 : (⟨2 * s.val + p, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * k, by omega⟩ :=
              fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
            rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
              Equiv.swap_apply_of_ne_of_ne hne3 hne4]
      have heval (p : ℕ) (hp : p < 2) :
          Φ (j, r₀, b, τ) ⟨2 * (ρ s).val + p, by omega⟩ =
            Fin.castSucc (Fin.succAbove j (τ ⟨2 * s.val + p, by omega⟩)) := by
        dsimp only [Φ]
        rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
          hsp p hp]
        have hfl : flipLastPair k b ⟨2 * s.val + p, by omega⟩ = ⟨2 * s.val + p, by omega⟩ := by
          cases b
          · rfl
          · dsimp only [flipLastPair]; simp only [↓reduceIte]
            exact Equiv.swap_apply_of_ne_of_ne
              (fun h ↦ by have := congrArg Fin.val h; simp only at this; omega)
              (fun h ↦ by have := congrArg Fin.val h; simp only at this; omega)
        rw [hfl]
        exact (liftCyclePerm_eval j τ).2.2 ⟨2 * s.val + p, by omega⟩
      have h0eq : (⟨2 * (ρ s).val, by omega⟩ : Fin (2 * (k + 1))) =
          ⟨2 * (ρ s).val + 0, by omega⟩ := Fin.ext (by simp)
      rw [h0eq, heval 0 (by omega), heval 1 (by omega)]
      rfl
    rw [hsgn, hrest]
    calc (-1 : ℝ) ^ j.val * (Equiv.Perm.sign τ : ℝ) * (if b then -1 else 1) *
          (A (Φ (j, r₀, b, τ) ⟨2 * r₀.val, by omega⟩)
              (Φ (j, r₀, b, τ) ⟨2 * r₀.val + 1, by omega⟩) *
            ∏ s : Fin k,
              A (Fin.castSucc (Fin.succAbove j (τ ⟨2 * s.val, by omega⟩)))
                (Fin.castSucc (Fin.succAbove j (τ ⟨2 * s.val + 1, by omega⟩))))
        = (-1 : ℝ) ^ j.val *
            ((if b then (-1 : ℝ) else 1) *
              A (Φ (j, r₀, b, τ) ⟨2 * r₀.val, by omega⟩)
                (Φ (j, r₀, b, τ) ⟨2 * r₀.val + 1, by omega⟩)) *
            ((Equiv.Perm.sign τ : ℝ) *
              ∏ s : Fin k,
                A (Fin.castSucc (Fin.succAbove j (τ ⟨2 * s.val, by omega⟩)))
                  (Fin.castSucc (Fin.succAbove j (τ ⟨2 * s.val + 1, by omega⟩)))) := by ring
      _ = _ := by rw [hfac0]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hterm, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_bool, Fintype.card_fin]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pfaffian_def]
  simp only [Matrix.submatrix_apply, Function.comp_apply, nsmul_eq_mul]
  have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hp1 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hp2 : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  have hp3 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [hfac, pow_succ']
  push_cast
  field_simp [hp1, hp2, hp3]

/-- **Odd-dimensional De Bruijn Pfaffian simplex identity**: for `f : Fin (2 * k + 1) → ℝ → ℝ`
integrable on `Set.Ioo u v`, the integral of `det(f_i(x_j))` over
`simplexOrderedBox (2 * k + 1) u v` expands into an alternating sum of single integrals times
`(2k) × (2k)` principal submatrix Pfaffians of `simplexSkewMatrix f u v`. -/
theorem integral_simplexOrderedBox_det_odd (k : ℕ) {u v : ℝ}
    {f : Fin (2 * k + 1) → ℝ → ℝ} (hf : ∀ i, IntegrableOn (f i) (Set.Ioo u v) volume) :
    ∫ x in simplexOrderedBox (2 * k + 1) u v, (Matrix.of fun i j ↦ f i (x j)).det =
      ∑ j : Fin (2 * k + 1),
        (-1 : ℝ) ^ j.val * (∫ t in Set.Ioo u v, f j t) *
          pfaffian ((simplexSkewMatrix f u v).submatrix (Fin.succAbove j) (Fin.succAbove j)) := by
  rcases le_or_gt u v with huv | hvu
  · let g : Fin (2 * (k + 1)) → ℝ → ℝ :=
      Fin.snoc (α := fun _ ↦ ℝ → ℝ) (fun i : Fin (2 * k + 1) ↦ (Set.Ioo u v).indicator (f i))
        ((Set.Ioo v (v + 1)).indicator 1)
    have hg_cast (i : Fin (2 * k + 1)) :
        g (Fin.castSucc i) = (Set.Ioo u v).indicator (f i) :=
      Fin.snoc_castSucc (α := fun _ ↦ ℝ → ℝ) _ _ i
    have hg_last : g (Fin.last (2 * k + 1)) = (Set.Ioo v (v + 1)).indicator 1 :=
      Fin.snoc_last (α := fun _ ↦ ℝ → ℝ) _ _
    have hg_int : ∀ i : Fin (2 * (k + 1)), IntegrableOn (g i) (Set.Ioo u (v + 1)) volume := by
      refine Fin.lastCases (motive := fun i ↦ IntegrableOn (g i) (Set.Ioo u (v + 1)) volume) ?_ ?_
      · change IntegrableOn (g (Fin.last (2 * k + 1))) (Set.Ioo u (v + 1)) volume
        rw [hg_last]
        have h1 : IntegrableOn (1 : ℝ → ℝ) (Set.Ioo v (v + 1)) volume :=
          MeasureTheory.integrableOn_const (by simp [Real.volume_Ioo])
        exact ((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).mpr h1).integrableOn
      · intro i
        rw [hg_cast]
        exact ((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).mpr (hf i)).integrableOn
    have heven := integral_simplexOrderedBox_det_even (k + 1) hg_int
    have hM_top (i j : Fin (2 * k + 1)) :
        simplexSkewMatrix g u (v + 1) (Fin.castSucc i) (Fin.castSucc j) =
          simplexSkewMatrix f u v i j := by
      simp only [simplexSkewMatrix_apply, simplexSkewEntry_def, hg_cast]
      have hterm (a b : ℝ → ℝ) :
          (∫ y in Set.Ioo u (v + 1),
              (Set.Ioo u v).indicator b y * (∫ x in Set.Ioo u y, (Set.Ioo u v).indicator a x)) =
            ∫ y in Set.Ioo u v, b y * (∫ x in Set.Ioo u y, a x) := by
        have hind :
            (fun y ↦ (Set.Ioo u v).indicator b y *
              (∫ x in Set.Ioo u y, (Set.Ioo u v).indicator a x)) =
              (Set.Ioo u v).indicator
                (fun y ↦ b y * (∫ x in Set.Ioo u y, (Set.Ioo u v).indicator a x)) := by
          ext y; by_cases hy : y ∈ Set.Ioo u v <;> simp [hy]
        have hsub : Set.Ioo u v ⊆ Set.Ioo u (v + 1) :=
          fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩
        rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_self_of_subset_right hsub]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        congr 1
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have hxv : x ∈ Set.Ioo u v := ⟨hx.1, hx.2.trans hy.2⟩
        exact Set.indicator_of_mem hxv a
      rw [hterm (f i) (f j), hterm (f j) (f i)]
    have hM_last (i : Fin (2 * k + 1)) :
        simplexSkewMatrix g u (v + 1) (Fin.castSucc i) (Fin.last (2 * k + 1)) =
          ∫ t in Set.Ioo u v, f i t := by
      rw [simplexSkewMatrix_apply, simplexSkewEntry_def, hg_cast, hg_last]
      have hsecond :
          (∫ y in Set.Ioo u (v + 1),
            (Set.Ioo u v).indicator (f i) y *
              (∫ x in Set.Ioo u y, (Set.Ioo v (v + 1)).indicator 1 x)) = 0 := by
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
        by_cases hy : y ∈ Set.Ioo u v
        · have hz : (∫ x in Set.Ioo u y, (Set.Ioo v (v + 1)).indicator (1 : ℝ → ℝ) x) = 0 :=
            MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
              Set.indicator_of_notMem (fun hxv ↦ by linarith [hx.2, hy.2, hxv.1]) _
          simp [hz]
        · simp [Set.indicator_of_notMem hy]
      have hfirst :
          (∫ y in Set.Ioo u (v + 1),
            (Set.Ioo v (v + 1)).indicator (1 : ℝ → ℝ) y *
              (∫ x in Set.Ioo u y, (Set.Ioo u v).indicator (f i) x)) =
            ∫ t in Set.Ioo u v, f i t := by
        have hind :
            (fun y ↦ (Set.Ioo v (v + 1)).indicator (1 : ℝ → ℝ) y *
              (∫ x in Set.Ioo u y, (Set.Ioo u v).indicator (f i) x)) =
              (Set.Ioo v (v + 1)).indicator
                (fun y ↦ ∫ x in Set.Ioo u y, (Set.Ioo u v).indicator (f i) x) := by
          ext y; by_cases hy : y ∈ Set.Ioo v (v + 1) <;> simp [hy]
        have hsub : Set.Ioo v (v + 1) ⊆ Set.Ioo u (v + 1) :=
          fun y hy ↦ ⟨huv.trans_lt hy.1, hy.2⟩
        rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_self_of_subset_right hsub]
        have hcongr :
            (∫ y in Set.Ioo v (v + 1), ∫ x in Set.Ioo u y, (Set.Ioo u v).indicator (f i) x) =
              ∫ _y in Set.Ioo v (v + 1), ∫ t in Set.Ioo u v, f i t := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
          have hsub_y : Set.Ioo u v ⊆ Set.Ioo u y :=
            fun x hx ↦ ⟨hx.1, hx.2.trans hy.1⟩
          rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo,
            Set.inter_eq_self_of_subset_right hsub_y]
        rw [hcongr, MeasureTheory.setIntegral_const, Real.volume_real_Ioo,
          show v + 1 - v = 1 by ring, max_eq_left zero_le_one, one_smul]
      rw [hfirst, hsecond, sub_zero]
    have hpf :
        pfaffian (simplexSkewMatrix g u (v + 1)) =
          ∑ j : Fin (2 * k + 1),
            (-1 : ℝ) ^ j.val * (∫ t in Set.Ioo u v, f j t) *
              pfaffian ((simplexSkewMatrix f u v).submatrix
                (Fin.succAbove j) (Fin.succAbove j)) := by
      rw [pfaffian_laplace_last (simplexSkewMatrix_transpose g u (v + 1))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hM_last j]
      congr 2
      ext a b
      simpa only [Matrix.submatrix_apply, Function.comp_apply] using
        hM_top (Fin.succAbove j a) (Fin.succAbove j b)
    have hint_lhs :
        ∫ x in simplexOrderedBox (2 * (k + 1)) u (v + 1),
            (Matrix.of fun i j ↦ g i (x j)).det =
          ∫ y in simplexOrderedBox (2 * k + 1) u v,
            (Matrix.of fun i j ↦ f i (y j)).det := by
      let e := MeasurableEquiv.piFinSuccAbove (n := 2 * k + 1)
        (fun _ : Fin (2 * (k + 1)) ↦ ℝ) (Fin.last (2 * k + 1))
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (2 * (k + 1)) ↦ ℝ) (Fin.last (2 * k + 1))
      rw [← MeasureTheory.integral_indicator (measurableSet_simplexOrderedBox _ _ _)]
      change ∫ x : Fin ((2 * k + 1) + 1) → ℝ,
          (simplexOrderedBox (2 * (k + 1)) u (v + 1)).indicator
            (fun x : Fin (2 * (k + 1)) → ℝ ↦ (Matrix.of fun i j ↦ g i (x j)).det) x = _
      rw [← hmp.symm.integral_comp']
      have hpt (p : ℝ × (Fin (2 * k + 1) → ℝ)) :
          (simplexOrderedBox (2 * (k + 1)) u (v + 1)).indicator
              (fun x : Fin (2 * (k + 1)) → ℝ ↦ (Matrix.of fun i j ↦ g i (x j)).det)
              (e.symm p) =
            (Set.Ioo v (v + 1)).indicator (1 : ℝ → ℝ) p.1 *
              (simplexOrderedBox (2 * k + 1) u v).indicator
                (fun y : Fin (2 * k + 1) → ℝ ↦ (Matrix.of fun i j ↦ f i (y j)).det) p.2 := by
        rcases p with ⟨t, y⟩
        have he_symm : e.symm (t, y) = Fin.snoc (α := fun _ ↦ ℝ) y t := by
          ext j
          simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
          rw [Fin.insertNth_last']
        rw [he_symm]
        by_cases ht : t ∈ Set.Ioo v (v + 1)
        · by_cases hy : y ∈ simplexOrderedBox (2 * k + 1) u v
          · have hmem :
                Fin.snoc (α := fun _ ↦ ℝ) y t ∈
                  simplexOrderedBox (2 * (k + 1)) u (v + 1) := by
              refine ⟨?_, ?_⟩
              · intro a b hab
                refine Fin.lastCases (motive := fun b ↦ a < b →
                    Fin.snoc (α := fun _ ↦ ℝ) y t a < Fin.snoc (α := fun _ ↦ ℝ) y t b)
                  ?_ (fun b' ↦ ?_) b hab
                · intro hab'
                  obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hab')
                  rw [Fin.snoc_castSucc]
                  change y a' < Fin.snoc (α := fun _ ↦ ℝ) y t (Fin.last (2 * k + 1))
                  rw [Fin.snoc_last (α := fun _ ↦ ℝ)]
                  exact (hy.2 a').2.trans ht.1
                · intro hab'
                  obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last
                    (ne_of_lt (hab'.trans (Fin.castSucc_lt_last b')))
                  rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                  exact hy.1 (Fin.castSucc_lt_castSucc_iff.mp hab')
              · refine Fin.lastCases
                  (motive := fun j ↦ Fin.snoc (α := fun _ ↦ ℝ) y t j ∈ Set.Ioo u (v + 1)) ?_
                  (fun j ↦ ?_)
                · rw [Fin.snoc_last (α := fun _ ↦ ℝ)]; exact ⟨huv.trans_lt ht.1, ht.2⟩
                · rw [Fin.snoc_castSucc]; exact ⟨(hy.2 j).1, by linarith [(hy.2 j).2]⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ht, Pi.one_apply, one_mul,
              Set.indicator_of_mem hy]
            let M : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ :=
              Matrix.of fun i j ↦ g i (Fin.snoc (α := fun _ ↦ ℝ) y t j)
            change M.det = _
            rw [Matrix.det_succ_row M (Fin.last (2 * k + 1))]
            have hsingle :
                (∑ c : Fin (2 * (k + 1)),
                  (-1 : ℝ) ^ ((Fin.last (2 * k + 1)).val + c.val) *
                    M (Fin.last (2 * k + 1)) c *
                    (M.submatrix (Fin.last (2 * k + 1)).succAbove c.succAbove).det) =
                  (-1 : ℝ) ^ ((Fin.last (2 * k + 1)).val + (Fin.last (2 * k + 1)).val) *
                    M (Fin.last (2 * k + 1)) (Fin.last (2 * k + 1)) *
                    (M.submatrix (Fin.last (2 * k + 1)).succAbove
                      (Fin.last (2 * k + 1)).succAbove).det := by
              refine Finset.sum_eq_single (Fin.last (2 * k + 1)) (fun c _ hc ↦ ?_)
                (fun h ↦ absurd (Finset.mem_univ _) h)
              obtain ⟨c', rfl⟩ := Fin.eq_castSucc_of_ne_last hc
              have hz : M (Fin.last (2 * k + 1)) (Fin.castSucc c') = 0 := by
                dsimp only [M, Matrix.of_apply]
                change g (Fin.last (2 * k + 1)) (Fin.snoc (α := fun _ ↦ ℝ) y t c'.castSucc) = 0
                rw [hg_last, Fin.snoc_castSucc]
                exact Set.indicator_of_notMem
                  (fun (h : y c' ∈ Set.Ioo v (v + 1)) ↦ not_lt.mpr h.1.le (hy.2 c').2) _
              rw [hz, mul_zero, zero_mul]
            change (∑ c : Fin (2 * (k + 1)),
                (-1 : ℝ) ^ ((Fin.last (2 * k + 1)).val + c.val) *
                  M (Fin.last (2 * k + 1)) c *
                  (M.submatrix (Fin.last (2 * k + 1)).succAbove c.succAbove).det) = _
            rw [hsingle]
            have hdiag : M (Fin.last (2 * k + 1)) (Fin.last (2 * k + 1)) = 1 := by
              dsimp only [M, Matrix.of_apply]
              change g (Fin.last (2 * k + 1)) (Fin.snoc (α := fun _ ↦ ℝ) y t (Fin.last _)) = 1
              rw [hg_last, Fin.snoc_last (α := fun _ ↦ ℝ), Set.indicator_of_mem ht, Pi.one_apply]
            have hsign : (-1 : ℝ) ^ ((Fin.last (2 * k + 1)).val + (Fin.last (2 * k + 1)).val) =
                1 := by
              rw [← two_mul, pow_mul]; norm_num
            rw [hdiag, hsign, mul_one, one_mul, Fin.succAbove_last]
            congr 1; ext a b
            dsimp only [M, Matrix.submatrix_apply, Matrix.of_apply]
            rw [hg_cast, Fin.snoc_castSucc, Set.indicator_of_mem (hy.2 b)]
          · rw [Set.indicator_of_notMem hy, mul_zero]
            by_cases hmem :
                Fin.snoc (α := fun _ ↦ ℝ) y t ∈ simplexOrderedBox (2 * (k + 1)) u (v + 1)
            · rw [Set.indicator_of_mem hmem]
              have hy_mono : StrictMono y := fun a b hab ↦ by
                have := hmem.1 (Fin.castSucc_lt_castSucc_iff.mpr hab)
                simpa only [Fin.snoc_castSucc] using this
              have hy_gt_u (j : Fin (2 * k + 1)) : u < y j := by
                have := (hmem.2 (Fin.castSucc j)).1
                simpa only [Fin.snoc_castSucc] using this
              have hnot_all : ¬ ∀ j : Fin (2 * k + 1), y j < v := fun hall ↦
                hy ⟨hy_mono, fun j ↦ ⟨hy_gt_u j, hall j⟩⟩
              push Not at hnot_all
              obtain ⟨j₀, hj₀⟩ := hnot_all
              let jmax : Fin (2 * k + 1) := Fin.last (2 * k)
              have hjmax_ge : v ≤ y jmax := hj₀.trans (hy_mono.monotone (Fin.le_last j₀))
              have hjmax_lt_t : y jmax < t := by
                have := hmem.1 (Fin.castSucc_lt_last jmax)
                simpa only [Fin.snoc_castSucc, Fin.snoc_last] using this
              rcases eq_or_lt_of_le hjmax_ge with hv_eq | hv_lt
              · refine Matrix.det_eq_zero_of_column_eq_zero (Fin.castSucc jmax) fun i ↦ ?_
                simp only [Matrix.of_apply, Fin.snoc_castSucc, ← hv_eq]
                refine Fin.lastCases (motive := fun i ↦ g i v = 0) ?_ (fun i' ↦ ?_) i
                · change g (Fin.last (2 * k + 1)) v = 0
                  rw [hg_last]
                  exact Set.indicator_of_notMem
                    (fun (h : v ∈ Set.Ioo v (v + 1)) ↦ lt_irrefl v h.1) _
                · rw [hg_cast]
                  exact Set.indicator_of_notMem (fun (h : v ∈ Set.Ioo u v) ↦ lt_irrefl v h.2) _
              · have hy_in : y jmax ∈ Set.Ioo v (v + 1) := ⟨hv_lt, hjmax_lt_t.trans ht.2⟩
                refine Matrix.det_zero_of_column_eq
                  (i := Fin.castSucc jmax) (j := Fin.last (2 * k + 1))
                  (Fin.castSucc_ne_last jmax) fun i ↦ ?_
                simp only [Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]
                refine Fin.lastCases
                  (motive := fun i ↦ g i (y jmax) = g i t) ?_ (fun i' ↦ ?_) i
                · change g (Fin.last (2 * k + 1)) (y jmax) = g (Fin.last (2 * k + 1)) t
                  rw [hg_last, Set.indicator_of_mem hy_in, Set.indicator_of_mem ht,
                    Pi.one_apply, Pi.one_apply]
                · rw [hg_cast,
                    Set.indicator_of_notMem
                      (fun (h : y jmax ∈ Set.Ioo u v) ↦ not_lt.mpr hv_lt.le h.2),
                    Set.indicator_of_notMem
                      (fun (h : t ∈ Set.Ioo u v) ↦ not_lt.mpr ht.1.le h.2)]
            · exact Set.indicator_of_notMem hmem _
        · rw [Set.indicator_of_notMem ht, zero_mul]
          by_cases hmem :
              Fin.snoc (α := fun _ ↦ ℝ) y t ∈ simplexOrderedBox (2 * (k + 1)) u (v + 1)
          · rw [Set.indicator_of_mem hmem]
            have ht_lt : t < v + 1 := by
              have := (hmem.2 (Fin.last (2 * k + 1))).2
              simpa only [Fin.snoc_last] using this
            have ht_le_v : t ≤ v := by
              by_contra hgt; exact ht ⟨not_le.mp hgt, ht_lt⟩
            refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last (2 * k + 1)) fun j ↦ ?_
            simp only [Matrix.of_apply]
            change g (Fin.last (2 * k + 1)) (Fin.snoc (α := fun _ ↦ ℝ) y t j) = 0
            rw [hg_last]
            have hxj_le_t : Fin.snoc (α := fun _ ↦ ℝ) y t j ≤ t := by
              have := hmem.1.monotone (Fin.le_last (n := 2 * k + 1) j)
              simpa only [Fin.snoc_last] using this
            exact Set.indicator_of_notMem
              (fun (h : Fin.snoc (α := fun _ ↦ ℝ) y t j ∈ Set.Ioo v (v + 1)) ↦
                not_lt.mpr (hxj_le_t.trans ht_le_v) h.1) _
          · exact Set.indicator_of_notMem hmem _
      simp_rw [hpt]
      rw [MeasureTheory.integral_prod_mul,
        MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.integral_indicator (measurableSet_simplexOrderedBox _ _ _),
        Pi.one_def, MeasureTheory.setIntegral_const, Real.volume_real_Ioo,
        show v + 1 - v = 1 by ring, max_eq_left zero_le_one, one_smul, one_mul]
    rw [← hint_lhs, heven, hpf]
  · have hempty : Set.Ioo u v = ∅ := Set.Ioo_eq_empty hvu.not_gt
    rw [simplexOrderedBox_eq_empty_of_ge (by omega) hvu.le, MeasureTheory.setIntegral_empty]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hempty, MeasureTheory.setIntegral_empty, mul_zero, zero_mul]

/-! ### Lacunary Vandermonde determinants and `Pf = √det` for nonnegative monomial weights -/

/-- **Lacunary Vandermonde determinant identity**: deleting exponent `l : Fin (m + 1)` from the
Vandermonde powers `{0, 1, …, m}` evaluates the `m × m` determinant
`det((x_j)^{succAbove l i})` as the Vandermonde product times the `(m - l)`-th elementary
symmetric polynomial of `x_0, …, x_{m-1}`. -/
theorem det_lacunaryVandermonde_eq {m : ℕ} (x : Fin m → ℝ) (l : Fin (m + 1)) :
    (Matrix.of fun i j : Fin m ↦ (x j) ^ ((Fin.succAbove l i).val)).det =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
        ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - l.val), ∏ i ∈ t, x i := by
  let v : Fin (m + 1) → Polynomial ℝ :=
    Fin.snoc (fun j : Fin m ↦ Polynomial.C (x j)) Polynomial.X
  let V : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℝ) := Matrix.vandermonde v
  let M : Fin (m + 1) → Matrix (Fin m) (Fin m) ℝ := fun c ↦
    Matrix.of fun i j : Fin m ↦ (x j) ^ ((Fin.succAbove c i).val)
  have hcoeff_laplace : V.det.coeff l.val = (-1 : ℝ) ^ (m + l.val) * (M l).det := by
    rw [Matrix.det_succ_row V (Fin.last m), Polynomial.finsetSum_coeff]
    have hterm (c : Fin (m + 1)) :
        ((-1) ^ ((Fin.last m).val + c.val) * V (Fin.last m) c *
            (V.submatrix (Fin.last m).succAbove c.succAbove).det).coeff l.val =
          if c = l then (-1 : ℝ) ^ (m + l.val) * (M l).det else 0 := by
      have hVc : V (Fin.last m) c = Polynomial.X ^ c.val := by
        simp [V, v, Matrix.vandermonde_apply]
      have hsub : (V.submatrix (Fin.last m).succAbove c.succAbove).det =
          Polynomial.C (M c).det := by
        rw [Fin.succAbove_last, ← Matrix.det_transpose (M c),
          RingHom.map_det (Polynomial.C : ℝ →+* Polynomial ℝ) (M c)ᵀ]
        change (V.submatrix Fin.castSucc c.succAbove).det =
          ((Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix (M c)ᵀ).det
        congr 1; ext j i
        simp [V, v, M, Matrix.vandermonde_apply]
      have hsign_poly : ((-1 : Polynomial ℝ) ^ ((Fin.last m).val + c.val)) =
          Polynomial.C ((-1 : ℝ) ^ (m + c.val)) := by
        rw [Fin.val_last, map_pow, map_neg, map_one]
      rw [hVc, hsub, hsign_poly, mul_right_comm, ← map_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hcl : c = l
      · subst hcl; simp
      · have hne : l.val ≠ c.val := fun h ↦ hcl (Fin.ext h.symm)
        simp [hcl, hne]
    simp_rw [hterm]
    simp
  have hcoeff_prod :
      V.det.coeff l.val =
        (-1 : ℝ) ^ (m - l.val) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
          ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - l.val), ∏ i ∈ t, x i := by
    have hvand : V.det =
        Polynomial.C (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
          ∏ i : Fin m, (Polynomial.X + Polynomial.C (-x i)) := by
      rw [Matrix.det_vandermonde, Fin.prod_univ_castSucc]
      have hlast : (∏ b ∈ Finset.Ioi (Fin.last m), (v b - v (Fin.last m))) = 1 :=
        Finset.prod_eq_one fun b hb ↦
          absurd (Finset.mem_Ioi.mp hb) (not_lt.mpr (Fin.le_last b))
      rw [hlast, mul_one]
      have hfactor (i : Fin m) :
          (∏ b ∈ Finset.Ioi (Fin.castSucc i), (v b - v (Fin.castSucc i))) =
            Polynomial.C (∏ j ∈ Finset.Ioi i, (x j - x i)) *
              (Polynomial.X + Polynomial.C (-x i)) := by
        have hsplit : Finset.Ioi (Fin.castSucc i) =
            insert (Fin.last m) ((Finset.Ioi i).map Fin.castSuccEmb) := by
          ext b
          simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
          refine Fin.lastCases ?_ (fun j ↦ ?_) b
          · simp [Fin.castSucc_lt_last]
          · simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]
        have hnotmem : Fin.last m ∉ (Finset.Ioi i).map Fin.castSuccEmb := by simp
        rw [hsplit, Finset.prod_insert hnotmem, Finset.prod_map]
        have h1 : v (Fin.last m) - v (Fin.castSucc i) = Polynomial.X + Polynomial.C (-x i) := by
          simp [v, sub_eq_add_neg]
        have h2 : (∏ j ∈ Finset.Ioi i, (v (Fin.castSuccEmb j) - v (Fin.castSucc i))) =
            Polynomial.C (∏ j ∈ Finset.Ioi i, (x j - x i)) := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [v, map_sub]
        rw [h1, h2, mul_comm]
      simp_rw [hfactor, Finset.prod_mul_distrib, ← map_prod]
    rw [hvand, Polynomial.coeff_C_mul,
      Finset.prod_X_add_C_coeff Finset.univ (fun i : Fin m ↦ -x i)
        (by simp only [Finset.card_univ, Fintype.card_fin]; omega)]
    simp only [Finset.card_univ, Fintype.card_fin]
    have hneg_sum :
        (∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - l.val), ∏ i ∈ t, -x i) =
          (-1 : ℝ) ^ (m - l.val) *
            ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - l.val), ∏ i ∈ t, x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htc : t.card = m - l.val := (Finset.mem_powersetCard.mp ht).2
      calc (∏ i ∈ t, -x i) = ∏ i ∈ t, ((-1 : ℝ) * x i) := by simp
        _ = (-1 : ℝ) ^ t.card * ∏ i ∈ t, x i := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (-1 : ℝ) ^ (m - l.val) * ∏ i ∈ t, x i := by rw [htc]
    rw [hneg_sum]
    ring
  have heq : (-1 : ℝ) ^ (m + l.val) * (M l).det =
      (-1 : ℝ) ^ (m - l.val) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
        ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - l.val), ∏ i ∈ t, x i :=
    hcoeff_laplace.symm.trans hcoeff_prod
  have hs1 : (-1 : ℝ) ^ (m + l.val) * (-1 : ℝ) ^ (m + l.val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hs2 : (-1 : ℝ) ^ (m + l.val) * (-1 : ℝ) ^ (m - l.val) = 1 := by
    rw [← pow_add, show m + l.val + (m - l.val) = 2 * m by omega, pow_mul]; norm_num
  calc (M l).det
      = (-1 : ℝ) ^ (m + l.val) * ((-1 : ℝ) ^ (m + l.val) * (M l).det) := by
          rw [← mul_assoc, hs1, one_mul]
    _ = (-1 : ℝ) ^ (m + l.val) * (-1 : ℝ) ^ (m - l.val) *
          ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
            ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - l.val), ∏ i ∈ t, x i) := by
          rw [heq]; ring
    _ = _ := by rw [hs2, one_mul]

/-- Nonnegativity of the lacunary Vandermonde determinant `det((x_j)^{succAbove l i})` for any
monotone tuple `x : Fin m → ℝ` of nonnegative reals and any omitted exponent `l : Fin (m + 1)`. -/
theorem det_lacunaryVandermonde_nonneg {m : ℕ} {x : Fin m → ℝ}
    (hx_mono : Monotone x) (hx_nonneg : ∀ i, 0 ≤ x i) (l : Fin (m + 1)) :
    0 ≤ (Matrix.of fun i j : Fin m ↦ (x j) ^ ((Fin.succAbove l i).val)).det := by
  rw [det_lacunaryVandermonde_eq]
  refine mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦
      sub_nonneg.mpr (hx_mono (Finset.mem_Ioi.mp hj).le)
  · exact Finset.sum_nonneg fun t _ ↦ Finset.prod_nonneg fun i _ ↦ hx_nonneg i

/-- For a nonnegative weight `w` on `(u, v)` with `0 ≤ u` and integrable monomial family
`f i t = t ^ i.val * w t` (`i : Fin (2 * k)`), the Pfaffian of `simplexSkewMatrix f u v` is
nonnegative. -/
theorem pfaffian_simplexSkewMatrix_monomial_nonneg (k : ℕ) {u v : ℝ} (hu : 0 ≤ u)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Ioo u v, 0 ≤ w t)
    (hf : ∀ i : Fin (2 * k), IntegrableOn (fun t ↦ t ^ i.val * w t) (Set.Ioo u v) volume) :
    0 ≤ pfaffian (simplexSkewMatrix (fun i : Fin (2 * k) ↦ fun t ↦ t ^ i.val * w t) u v) := by
  rw [← integral_simplexOrderedBox_det_even k hf]
  refine MeasureTheory.setIntegral_nonneg (measurableSet_simplexOrderedBox _ _ _) fun x hx ↦ ?_
  have hfac :
      (Matrix.of fun i j : Fin (2 * k) ↦ (x j) ^ i.val * w (x j)) =
        (Matrix.of fun i j : Fin (2 * k) ↦
            (x j) ^ ((Fin.succAbove (Fin.last (2 * k)) i).val)) *
          Matrix.diagonal (fun j : Fin (2 * k) ↦ w (x j)) := by
    ext i j; simp [Matrix.mul_diagonal, Fin.succAbove_last]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_nonneg ?_ (Finset.prod_nonneg fun j _ ↦ hw (x j) (hx.2 j))
  exact det_lacunaryVandermonde_nonneg hx.1.monotone
    (fun j ↦ hu.trans (hx.2 j).1.le) (Fin.last (2 * k))

/-- For a nonnegative weight `w` on `(u, v)` with `0 ≤ u`, the Pfaffian of the even-dimensional
monomial skew matrix `simplexSkewMatrix (fun i t ↦ t ^ i.val * w t) u v` equals the nonnegative
square root of its determinant. -/
theorem pfaffian_simplexSkewMatrix_monomial_eq_sqrt_det (k : ℕ) {u v : ℝ} (hu : 0 ≤ u)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Ioo u v, 0 ≤ w t)
    (hf : ∀ i : Fin (2 * k), IntegrableOn (fun t ↦ t ^ i.val * w t) (Set.Ioo u v) volume) :
    pfaffian (simplexSkewMatrix (fun i : Fin (2 * k) ↦ fun t ↦ t ^ i.val * w t) u v) =
      √(simplexSkewMatrix (fun i : Fin (2 * k) ↦ fun t ↦ t ^ i.val * w t) u v).det := by
  let R := simplexSkewMatrix (fun i : Fin (2 * k) ↦ fun t ↦ t ^ i.val * w t) u v
  have hnn : 0 ≤ pfaffian R := pfaffian_simplexSkewMatrix_monomial_nonneg k hu hw hf
  have hsq : (pfaffian R) ^ 2 = R.det := pfaffian_sq_eq_det (simplexSkewMatrix_transpose _ u v)
  rw [← hsq, Real.sqrt_sq hnn]

/-- For a nonnegative weight `w` on `(u, v)` with `0 ≤ u` and any deleted index
`l : Fin (2 * k + 1)` in odd dimension `2 * k + 1`, the `(2k) × (2k)` principal submatrix Pfaffian
of `simplexSkewMatrix (fun i t ↦ t ^ i.val * w t) u v` is nonnegative. -/
theorem pfaffian_submatrix_simplexSkewMatrix_monomial_nonneg (k : ℕ) {u v : ℝ} (hu : 0 ≤ u)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Ioo u v, 0 ≤ w t)
    (hf : ∀ i : Fin (2 * k + 1), IntegrableOn (fun t ↦ t ^ i.val * w t) (Set.Ioo u v) volume)
    (l : Fin (2 * k + 1)) :
    0 ≤ pfaffian ((simplexSkewMatrix
      (fun i : Fin (2 * k + 1) ↦ fun t ↦ t ^ i.val * w t) u v).submatrix
      (Fin.succAbove l) (Fin.succAbove l)) := by
  rw [simplexSkewMatrix_submatrix]
  change 0 ≤ pfaffian
    (simplexSkewMatrix (fun i : Fin (2 * k) ↦ fun t ↦ t ^ ((Fin.succAbove l i).val) * w t) u v)
  rw [← integral_simplexOrderedBox_det_even k (fun i ↦ hf (Fin.succAbove l i))]
  refine MeasureTheory.setIntegral_nonneg (measurableSet_simplexOrderedBox _ _ _) fun x hx ↦ ?_
  have hfac :
      (Matrix.of fun i j : Fin (2 * k) ↦ (x j) ^ ((Fin.succAbove l i).val) * w (x j)) =
        (Matrix.of fun i j : Fin (2 * k) ↦ (x j) ^ ((Fin.succAbove l i).val)) *
          Matrix.diagonal (fun j : Fin (2 * k) ↦ w (x j)) := by
    ext i j; simp [Matrix.mul_diagonal]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_nonneg ?_ (Finset.prod_nonneg fun j _ ↦ hw (x j) (hx.2 j))
  exact det_lacunaryVandermonde_nonneg hx.1.monotone (fun j ↦ hu.trans (hx.2 j).1.le) l

/-- For a nonnegative weight `w` on `(u, v)` with `0 ≤ u` and any deleted index
`l : Fin (2 * k + 1)`, the `(2k) × (2k)` principal submatrix Pfaffian of
`simplexSkewMatrix (fun i t ↦ t ^ i.val * w t) u v` equals the square root of its determinant. -/
theorem pfaffian_submatrix_simplexSkewMatrix_monomial_eq_sqrt_det (k : ℕ) {u v : ℝ} (hu : 0 ≤ u)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Ioo u v, 0 ≤ w t)
    (hf : ∀ i : Fin (2 * k + 1), IntegrableOn (fun t ↦ t ^ i.val * w t) (Set.Ioo u v) volume)
    (l : Fin (2 * k + 1)) :
    pfaffian ((simplexSkewMatrix
        (fun i : Fin (2 * k + 1) ↦ fun t ↦ t ^ i.val * w t) u v).submatrix
        (Fin.succAbove l) (Fin.succAbove l)) =
      √((simplexSkewMatrix
        (fun i : Fin (2 * k + 1) ↦ fun t ↦ t ^ i.val * w t) u v).submatrix
        (Fin.succAbove l) (Fin.succAbove l)).det := by
  let R := (simplexSkewMatrix
    (fun i : Fin (2 * k + 1) ↦ fun t ↦ t ^ i.val * w t) u v).submatrix
    (Fin.succAbove l) (Fin.succAbove l)
  have hnn : 0 ≤ pfaffian R :=
    pfaffian_submatrix_simplexSkewMatrix_monomial_nonneg k hu hw hf l
  have hskew : Rᵀ = -R := by
    dsimp only [R]
    rw [simplexSkewMatrix_submatrix]
    exact simplexSkewMatrix_transpose _ u v
  have hsq : (pfaffian R) ^ 2 = R.det := pfaffian_sq_eq_det hskew
  rw [← hsq, Real.sqrt_sq hnn]

/-- Even-dimensional ordered-simplex Vandermonde weight integral in `√det` form:
for `0 ≤ u` and nonnegative `w` on `(u, v)`, the simplex integral of
`det((x_j)^i * w(x_j))` equals `√det(simplexSkewMatrix (fun i t ↦ t^i * w t) u v)`. -/
theorem integral_simplexOrderedBox_det_monomial_even_eq_sqrt_det (k : ℕ) {u v : ℝ} (hu : 0 ≤ u)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Ioo u v, 0 ≤ w t)
    (hf : ∀ i : Fin (2 * k), IntegrableOn (fun t ↦ t ^ i.val * w t) (Set.Ioo u v) volume) :
    ∫ x in simplexOrderedBox (2 * k) u v,
        (Matrix.of fun i j : Fin (2 * k) ↦ (x j) ^ i.val * w (x j)).det =
      √(simplexSkewMatrix (fun i : Fin (2 * k) ↦ fun t ↦ t ^ i.val * w t) u v).det := by
  rw [integral_simplexOrderedBox_det_even k hf,
    pfaffian_simplexSkewMatrix_monomial_eq_sqrt_det k hu hw hf]

/-- Odd-dimensional ordered-simplex Vandermonde weight integral in `√det` form:
for `0 ≤ u` and nonnegative `w` on `(u, v)`, the simplex integral of
`det((x_j)^i * w(x_j))` equals the alternating sum of single moments times square-root principal
minor determinants of `simplexSkewMatrix`. -/
theorem integral_simplexOrderedBox_det_monomial_odd_eq_sum_sqrt_det (k : ℕ) {u v : ℝ} (hu : 0 ≤ u)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Ioo u v, 0 ≤ w t)
    (hf : ∀ i : Fin (2 * k + 1), IntegrableOn (fun t ↦ t ^ i.val * w t) (Set.Ioo u v) volume) :
    ∫ x in simplexOrderedBox (2 * k + 1) u v,
        (Matrix.of fun i j : Fin (2 * k + 1) ↦ (x j) ^ i.val * w (x j)).det =
      ∑ j : Fin (2 * k + 1),
        (-1 : ℝ) ^ j.val * (∫ t in Set.Ioo u v, t ^ j.val * w t) *
          √((simplexSkewMatrix
            (fun i : Fin (2 * k + 1) ↦ fun t ↦ t ^ i.val * w t) u v).submatrix
            (Fin.succAbove j) (Fin.succAbove j)).det := by
  rw [integral_simplexOrderedBox_det_odd k hf]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pfaffian_submatrix_simplexSkewMatrix_monomial_eq_sqrt_det k hu hw hf j]

end ProbabilityTheory
