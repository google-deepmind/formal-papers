/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bivariate Weak Convexity and Regularizer Specializations

Theory of bivariate `(ρ₁, ρ₂)`-weak convexity on products of sets
`X ×ˢ Y` in real inner product spaces `H₁ × H₂`, including secant characterizations, closure
under monotonicity, addition, nonnegative scaling, partial slices, the bilinear-convex product
theorem `(x, y) ↦ x * P y`, and specializations to the coordinate `ℓ₁` and group `ℓ₂,₁`
regularizers.

## Main declarations

- `IsBivariateWeaklyConvexOn`, `isBivariateWeaklyConvexOn_def`, `isBivariateWeaklyConvexOn_iff`,
  `isBivariateWeaklyConvexOn_iff_secant`.
- `IsBivariateWeaklyConvexOn.mono`, `IsBivariateWeaklyConvexOn.add`,
  `IsBivariateWeaklyConvexOn.smul`, `IsBivariateWeaklyConvexOn.isWeaklyConvexOn_left`,
  `IsBivariateWeaklyConvexOn.isWeaklyConvexOn_right`.
- `isBivariateWeaklyConvexOn_mul_of_convexOn_lipschitz`,
  `isBivariateWeaklyConvexOn_l1_regularizer`, `isBivariateWeaklyConvexOn_group_l21_regularizer`.

## References

* Xiaoning Bai, Shangzhi Zeng, Jin Zhang, Lezhi Zhang, *Alternating Gradient-Type Algorithm for
  Bilevel Optimization with Inexact Lower-Level Solutions via Moreau Envelope-based
  Reformulation*, arXiv:2412.18929 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped InnerProductSpace BigOperators

namespace Optimization.Bilevel

private lemma norm_convex_combo_sq' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
  ring

section BivariateWeakConvexity

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- `h : H₁ × H₂ → ℝ` is *(ρ₁, ρ₂)-weakly convex on `X ×ˢ Y`* if
`(x, y) ↦ h (x, y) + (ρ₁ / 2) * ‖x‖ ^ 2 + (ρ₂ / 2) * ‖y‖ ^ 2` is convex on `X ×ˢ Y`. -/
def IsBivariateWeaklyConvexOn (ρ₁ ρ₂ : ℝ) (X : Set H₁) (Y : Set H₂) (h : H₁ × H₂ → ℝ) : Prop :=
  ConvexOn ℝ (X ×ˢ Y) (fun p ↦ h p + (ρ₁ / 2) * ‖p.1‖ ^ 2 + (ρ₂ / 2) * ‖p.2‖ ^ 2)

/-- Definitional unfolding of `IsBivariateWeaklyConvexOn`. -/
theorem isBivariateWeaklyConvexOn_def (ρ₁ ρ₂ : ℝ) (X : Set H₁) (Y : Set H₂) (h : H₁ × H₂ → ℝ) :
    IsBivariateWeaklyConvexOn ρ₁ ρ₂ X Y h =
      ConvexOn ℝ (X ×ˢ Y) (fun p ↦ h p + (ρ₁ / 2) * ‖p.1‖ ^ 2 + (ρ₂ / 2) * ‖p.2‖ ^ 2) := rfl

@[simp, grind =]
theorem isBivariateWeaklyConvexOn_iff {ρ₁ ρ₂ : ℝ} {X : Set H₁} {Y : Set H₂} {h : H₁ × H₂ → ℝ} :
    IsBivariateWeaklyConvexOn ρ₁ ρ₂ X Y h ↔
      ConvexOn ℝ (X ×ˢ Y) (fun p ↦ h p + (ρ₁ / 2) * ‖p.1‖ ^ 2 + (ρ₂ / 2) * ‖p.2‖ ^ 2) := Iff.rfl

/-- Secant characterization of bivariate `(ρ₁, ρ₂)`-weak convexity on `X ×ˢ Y`. -/
theorem isBivariateWeaklyConvexOn_iff_secant {ρ₁ ρ₂ : ℝ} {X : Set H₁} {Y : Set H₂}
    {h : H₁ × H₂ → ℝ} :
    IsBivariateWeaklyConvexOn ρ₁ ρ₂ X Y h ↔
      Convex ℝ (X ×ˢ Y) ∧
        ∀ x₁ ∈ X, ∀ y₁ ∈ Y, ∀ x₂ ∈ X, ∀ y₂ ∈ Y, ∀ {a b : ℝ},
          0 ≤ a → 0 ≤ b → a + b = 1 →
            h (a • x₁ + b • x₂, a • y₁ + b • y₂) ≤
              a * h (x₁, y₁) + b * h (x₂, y₂) +
                (ρ₁ / 2) * a * b * ‖x₁ - x₂‖ ^ 2 + (ρ₂ / 2) * a * b * ‖y₁ - y₂‖ ^ 2 := by
  rw [isBivariateWeaklyConvexOn_iff]
  refine ⟨fun hh ↦ ⟨hh.1, fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ a b ha hb hab ↦ ?_⟩,
    fun ⟨hXY, hsec⟩ ↦ ⟨hXY, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩⟩
  · have hc := hh.2 (x := (x₁, y₁)) ⟨hx₁, hy₁⟩ (y := (x₂, y₂)) ⟨hx₂, hy₂⟩ ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
    rw [norm_convex_combo_sq' x₁ x₂ ha hb hab, norm_convex_combo_sq' y₁ y₂ ha hb hab] at hc
    linarith
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    rw [norm_convex_combo_sq' p₁.1 p₂.1 ha hb hab, norm_convex_combo_sq' p₁.2 p₂.2 ha hb hab]
    have hp : a • p₁ + b • p₂ = (a • p₁.1 + b • p₂.1, a • p₁.2 + b • p₂.2) := Prod.ext rfl rfl
    rw [hp]; linarith [hsec p₁.1 hp₁.1 p₁.2 hp₁.2 p₂.1 hp₂.1 p₂.2 hp₂.2 ha hb hab]

/-- Monotonicity of `IsBivariateWeaklyConvexOn` in `(ρ₁, ρ₂)`. -/
theorem IsBivariateWeaklyConvexOn.mono {ρ₁ ρ₂ ρ₁' ρ₂' : ℝ} {X : Set H₁} {Y : Set H₂}
    {h : H₁ × H₂ → ℝ} (hh : IsBivariateWeaklyConvexOn ρ₁ ρ₂ X Y h)
    (h₁ : ρ₁ ≤ ρ₁') (h₂ : ρ₂ ≤ ρ₂') : IsBivariateWeaklyConvexOn ρ₁' ρ₂' X Y h := by
  rw [isBivariateWeaklyConvexOn_iff_secant] at hh ⊢
  refine ⟨hh.1, fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  nlinarith [hh.2 x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ ha hb hab,
    show 0 ≤ a * b * ‖x₁ - x₂‖ ^ 2 by positivity, show 0 ≤ a * b * ‖y₁ - y₂‖ ^ 2 by positivity]

/-- Addition of bivariate weakly convex functions adds their moduli componentwise. -/
theorem IsBivariateWeaklyConvexOn.add {ρ₁ ρ₂ ρ₁' ρ₂' : ℝ} {X : Set H₁} {Y : Set H₂}
    {h₁ h₂ : H₁ × H₂ → ℝ} (hh₁ : IsBivariateWeaklyConvexOn ρ₁ ρ₂ X Y h₁)
    (hh₂ : IsBivariateWeaklyConvexOn ρ₁' ρ₂' X Y h₂) :
    IsBivariateWeaklyConvexOn (ρ₁ + ρ₁') (ρ₂ + ρ₂') X Y (h₁ + h₂) := by
  rw [isBivariateWeaklyConvexOn_iff] at hh₁ hh₂ ⊢
  convert ConvexOn.add hh₁ hh₂ using 1; ext p; simp only [Pi.add_apply]; ring

/-- Nonnegative scalar multiplication scales both bivariate weak convexity moduli. -/
theorem IsBivariateWeaklyConvexOn.smul {ρ₁ ρ₂ c : ℝ} {X : Set H₁} {Y : Set H₂}
    {h : H₁ × H₂ → ℝ} (hh : IsBivariateWeaklyConvexOn ρ₁ ρ₂ X Y h) (hc : 0 ≤ c) :
    IsBivariateWeaklyConvexOn (c * ρ₁) (c * ρ₂) X Y (c • h) := by
  rw [isBivariateWeaklyConvexOn_iff] at hh ⊢
  convert ConvexOn.smul hc hh using 1; ext p; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Fixing `y ∈ Y` yields a `ρ₁`-weakly convex slice on `X`. -/
theorem IsBivariateWeaklyConvexOn.isWeaklyConvexOn_left {ρ₁ ρ₂ : ℝ} {X : Set H₁} {Y : Set H₂}
    {h : H₁ × H₂ → ℝ} (hh : IsBivariateWeaklyConvexOn ρ₁ ρ₂ X Y h) {y : H₂} (hy : y ∈ Y) :
    NonsmoothOptimization.IsWeaklyConvexOn ρ₁ X (fun x ↦ h (x, y)) := by
  rw [NonsmoothOptimization.isWeaklyConvexOn_iff]
  refine ⟨fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦
      by simpa using (hh.1 (x := (x₁, y)) ⟨hx₁, hy⟩ (y := (x₂, y)) ⟨hx₂, hy⟩ ha hb hab).1,
    fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hc := hh.2 (x := (x₁, y)) ⟨hx₁, hy⟩ (y := (x₂, y)) ⟨hx₂, hy⟩ ha hb hab
  have hyy : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
  simp only [Prod.smul_mk, Prod.mk_add_mk, hyy, smul_eq_mul] at hc ⊢
  nlinarith [show a * ((ρ₂ / 2) * ‖y‖ ^ 2) + b * ((ρ₂ / 2) * ‖y‖ ^ 2) = (ρ₂ / 2) * ‖y‖ ^ 2 by
    rw [← add_mul, hab, one_mul]]

/-- Fixing `x ∈ X` yields a `ρ₂`-weakly convex slice on `Y`. -/
theorem IsBivariateWeaklyConvexOn.isWeaklyConvexOn_right {ρ₁ ρ₂ : ℝ} {X : Set H₁} {Y : Set H₂}
    {h : H₁ × H₂ → ℝ} (hh : IsBivariateWeaklyConvexOn ρ₁ ρ₂ X Y h) {x : H₁} (hx : x ∈ X) :
    NonsmoothOptimization.IsWeaklyConvexOn ρ₂ Y (fun y ↦ h (x, y)) := by
  rw [NonsmoothOptimization.isWeaklyConvexOn_iff]
  refine ⟨fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦
      by simpa using (hh.1 (x := (x, y₁)) ⟨hx, hy₁⟩ (y := (x, y₂)) ⟨hx, hy₂⟩ ha hb hab).2,
    fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hc := hh.2 (x := (x, y₁)) ⟨hx, hy₁⟩ (y := (x, y₂)) ⟨hx, hy₂⟩ ha hb hab
  have hxx : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
  simp only [Prod.smul_mk, Prod.mk_add_mk, hxx, smul_eq_mul] at hc ⊢
  nlinarith [show a * ((ρ₁ / 2) * ‖x‖ ^ 2) + b * ((ρ₁ / 2) * ‖x‖ ^ 2) = (ρ₁ / 2) * ‖x‖ ^ 2 by
    rw [← add_mul, hab, one_mul]]

/-- **Bilinear-convex product theorem**: if `P : H₂ → ℝ` is convex and `L_P`-Lipschitz on `Y`,
`0 ≤ ρ₁`, `0 ≤ ρ₂`, and `L_P ^ 2 ≤ ρ₁ * ρ₂`, then `(x, y) ↦ x * P y` is `(ρ₁, ρ₂)`-weakly convex
on `[0, ∞) × Y`. -/
theorem isBivariateWeaklyConvexOn_mul_of_convexOn_lipschitz {Y : Set H₂} {P : H₂ → ℝ}
    {L_P ρ₁ ρ₂ : ℝ} (hP : ConvexOn ℝ Y P)
    (hLip : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, |P y₁ - P y₂| ≤ L_P * ‖y₁ - y₂‖)
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hL : L_P ^ 2 ≤ ρ₁ * ρ₂) :
    IsBivariateWeaklyConvexOn ρ₁ ρ₂ (Set.Ici (0 : ℝ)) Y (fun p : ℝ × H₂ ↦ p.1 * P p.2) := by
  rw [isBivariateWeaklyConvexOn_iff_secant]
  refine ⟨(convex_Ici 0).prod hP.1, fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hPcomb := hP.2 hy₁ hy₂ ha hb hab; simp only [smul_eq_mul] at hPcomb ⊢
  have hmul := mul_le_mul_of_nonneg_left hPcomb (add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂))
  have hid : a * (x₁ * P y₁) + b * (x₂ * P y₂) - (a * x₁ + b * x₂) * (a * P y₁ + b * P y₂) =
      a * b * (x₁ - x₂) * (P y₁ - P y₂) := by
    linear_combination (x₁ * P y₁) * (a * hab.symm) + (x₂ * P y₂) * (b * hab.symm)
  have habs : -(x₁ - x₂) * (P y₁ - P y₂) ≤ |x₁ - x₂| * (L_P * ‖y₁ - y₂‖) := by
    calc -(x₁ - x₂) * (P y₁ - P y₂) ≤ |(-(x₁ - x₂)) * (P y₁ - P y₂)| := le_abs_self _
      _ = |x₁ - x₂| * |P y₁ - P y₂| := by rw [abs_mul, abs_neg]
      _ ≤ |x₁ - x₂| * (L_P * ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left (hLip y₁ hy₁ y₂ hy₂) (abs_nonneg _)
  have hquad : |x₁ - x₂| * (L_P * ‖y₁ - y₂‖) ≤
      (ρ₁ / 2) * ‖x₁ - x₂‖ ^ 2 + (ρ₂ / 2) * ‖y₁ - y₂‖ ^ 2 := by
    rw [Real.norm_eq_abs]
    rcases eq_or_lt_of_le hρ₁ with rfl | hρ₁pos
    · have hL0 : L_P = 0 := by nlinarith [sq_nonneg L_P]
      subst hL0; simp only [zero_mul, mul_zero]; positivity
    · have hsq : 0 ≤ (ρ₁ * |x₁ - x₂| - L_P * ‖y₁ - y₂‖) ^ 2 +
          (ρ₁ * ρ₂ - L_P ^ 2) * ‖y₁ - y₂‖ ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hL) (sq_nonneg _))
      nlinarith [show 2 * ρ₁ * ((ρ₁ / 2) * |x₁ - x₂| ^ 2 + (ρ₂ / 2) * ‖y₁ - y₂‖ ^ 2 -
          |x₁ - x₂| * (L_P * ‖y₁ - y₂‖)) =
          (ρ₁ * |x₁ - x₂| - L_P * ‖y₁ - y₂‖) ^ 2 + (ρ₁ * ρ₂ - L_P ^ 2) * ‖y₁ - y₂‖ ^ 2 by ring]
  linarith [mul_le_mul_of_nonneg_left (habs.trans hquad) (mul_nonneg ha hb)]

/-- Coordinate `ℓ₁` regularizer `(x, y) ↦ x * ∑ i, |y i|` is `(m, 1)`-weakly convex on
`[0, ∞) × ℝᵐ`. -/
theorem isBivariateWeaklyConvexOn_l1_regularizer (m : ℕ) :
    IsBivariateWeaklyConvexOn (m : ℝ) 1 (Set.Ici (0 : ℝ)) Set.univ
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ p.1 * ∑ i : Fin m, |p.2 i|) := by
  refine isBivariateWeaklyConvexOn_mul_of_convexOn_lipschitz (H₂ := EuclideanSpace ℝ (Fin m))
    (Y := Set.univ) (P := fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, |y i|)
    (L_P := Real.sqrt m) ?_ ?_ (Nat.cast_nonneg m) zero_le_one
    (by rw [Real.sq_sqrt (Nat.cast_nonneg m), mul_one])
  · refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * y₁ i + b * y₂ i| ≤ |a * y₁ i| + |b * y₂ i| := abs_add_le _ _
      _ = a * |y₁ i| + b * |y₂ i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  · intro y₁ _ y₂ _
    have hsum : abs ((∑ i : Fin m, |y₁ i|) - ∑ i : Fin m, |y₂ i|) ≤ ∑ i : Fin m, |y₁ i - y₂ i| := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ abs_abs_sub_abs_le _ _)
    have hcs : (∑ i : Fin m, |y₁ i - y₂ i|) ^ 2 ≤ (Real.sqrt m * ‖y₁ - y₂‖) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ))
        (fun i ↦ |y₁ i - y₂ i|)
      have hnorm : ∑ i : Fin m, |y₁ i - y₂ i| ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), ← hnorm]; simpa using h
    exact hsum.trans (abs_le_of_sq_le_sq' hcs (by positivity)).2

/-- Group `ℓ₂,₁` regularizer `(x, y) ↦ ∑ j, x j * ‖y j‖` is `(1, 1)`-weakly convex on
`{x | ∀ j, 0 ≤ x j} × univ`. -/
theorem isBivariateWeaklyConvexOn_group_l21_regularizer {J : ℕ} {H : Fin J → Type*}
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)] :
    IsBivariateWeaklyConvexOn 1 1 {x : EuclideanSpace ℝ (Fin J) | ∀ j, 0 ≤ x j} Set.univ
      (fun p : EuclideanSpace ℝ (Fin J) × PiLp 2 (fun j : Fin J ↦ H j) ↦
        ∑ j : Fin J, p.1 j * ‖p.2 j‖) := by
  have hX : Convex ℝ {x : EuclideanSpace ℝ (Fin J) | ∀ j, 0 ≤ x j} :=
    fun x₁ hx₁ x₂ hx₂ a b ha hb _ j ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx₁ j)) (mul_nonneg hb (hx₂ j))
  rw [isBivariateWeaklyConvexOn_iff_secant]
  refine ⟨hX.prod convex_univ, fun x₁ hx₁ y₁ _ x₂ hx₂ y₂ _ a b ha hb hab ↦ ?_⟩
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    (isBivariateWeaklyConvexOn_iff_secant.1
      (isBivariateWeaklyConvexOn_mul_of_convexOn_lipschitz (H₂ := H j) (Y := Set.univ)
        (P := fun v : H j ↦ ‖v‖) (L_P := 1) (ρ₁ := 1) (ρ₂ := 1) convexOn_univ_norm
        (fun v₁ _ v₂ _ ↦ by simpa using abs_norm_sub_norm_le v₁ v₂)
        zero_le_one zero_le_one (by norm_num))).2
      (x₁ j) (hx₁ j) (y₁ j) trivial (x₂ j) (hx₂ j) (y₂ j) trivial ha hb hab
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hxnorm : ∑ j : Fin J, ‖x₁ j - x₂ j‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have hynorm : ∑ j : Fin J, ‖y₁ j - y₂ j‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; rfl
  rw [hxnorm, hynorm] at hsum
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hsum

end BivariateWeakConvexity

end Optimization.Bilevel
