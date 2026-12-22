module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Minkowski Mixed-Norm Inequality and Nested Hadamard Interpolation

This module provides two reusable building blocks for discrete multilinear interpolation on finite
product spaces:

1. `Interpolation.minkowski_finset_rpow`: discrete Minkowski integral inequality for
   exponents `1 ≤ p₁ ≤ p₂`, bounding the `ℓ^{p₂}(β; ℓ^{p₁}(α))` mixed norm by the
   `ℓ^{p₁}(α; ℓ^{p₂}(β))` mixed norm.
2. `Interpolation.nestedMixedNorm` and `Interpolation.norm_sum_le_of_hadamard_nested`:
   three-level nested mixed norms `ℓ^q(A; ℓ^r(B; ℓ^s(C)))` and Stein–Weiss / Hadamard three-lines
   interpolation of trilinear dual pairings `∑ a b c, b a b c * ψ a b c` across mixed-norm
   exponent pairs `(r₀, s₀)` and `(r₁, s₁)`.

## Main declarations

* `Interpolation.minkowski_finset_rpow`: discrete Minkowski mixed-norm inequality on finite types.
* `Interpolation.nestedMixedNorm`: three-level nested mixed norm `(∑ a, (∑ b, (∑ c,
  ‖ψ a b c‖^s)^{r/s})^{q/r})^{1/q}`, with `nestedMixedNorm_def` and `nestedMixedNorm_nonneg`.
* `Interpolation.norm_sum_le_of_hadamard_nested`: Hadamard three-lines interpolation for
  three-level nested mixed norms.

## References

* Daniel M. Pellegrino, Anselmo Raposo Junior, *Subexponential Bohnenblust-Hille Inequalities on
  Finite Cyclic Groups*, arXiv:2608.05366 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace Interpolation

private lemma rpow_affine_le_max {c x₀ x₁ t : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    c ^ ((1 - t) * x₀ + t * x₁) ≤ max (c ^ x₀) (c ^ x₁) := by
  rcases le_total x₀ x₁ with hle | hle
  · rcases le_or_gt 1 c with hc1 | hc1
    · exact (Real.rpow_le_rpow_of_exponent_le hc1 (by nlinarith)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hc hc1.le (by nlinarith)).trans (le_max_left _ _)
  · rcases le_or_gt 1 c with hc1 | hc1
    · exact (Real.rpow_le_rpow_of_exponent_le hc1 (by nlinarith)).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hc hc1.le (by nlinarith)).trans (le_max_right _ _)

/-- **Discrete Minkowski mixed-norm inequality**: for finite types `α`, `β`, exponents
`1 ≤ p₁ ≤ p₂`, and a nonnegative array `a : α → β → ℝ`,
`(∑ y : β, (∑ x : α, a x y ^ p₁) ^ (p₂ / p₁)) ^ (1 / p₂) ≤
(∑ x : α, (∑ y : β, a x y ^ p₂) ^ (p₁ / p₂)) ^ (1 / p₁)`. -/
theorem minkowski_finset_rpow {α β : Type*} [Fintype α] [Fintype β]
    {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (a : α → β → ℝ)
    (ha : ∀ x y, 0 ≤ a x y) :
    (∑ y : β, (∑ x : α, a x y ^ p₁) ^ (p₂ / p₁)) ^ (1 / p₂) ≤
      (∑ x : α, (∑ y : β, a x y ^ p₂) ^ (p₁ / p₂)) ^ (1 / p₁) := by
  have hp₁_pos : 0 < p₁ := by linarith
  have hp₂_pos : 0 < p₂ := by linarith
  rcases eq_or_lt_of_le hp₁₂ with rfl | hlt
  · simp only [div_self hp₁_pos.ne', Real.rpow_one]
    rw [Finset.sum_comm]
  · let B : β → ℝ := fun y ↦ ∑ x : α, a x y ^ p₁
    have hB_nn : ∀ y, 0 ≤ B y := fun y ↦
      Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (ha x y) _
    let S : ℝ := ∑ y : β, B y ^ (p₂ / p₁)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hB_nn y) _
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · have hS_eq0 : S = 0 := hS0.symm
      change S ^ (1 / p₂) ≤ _
      rw [hS_eq0, Real.zero_rpow (one_div_ne_zero hp₂_pos.ne')]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (ha x y) _) _) _
    · have hr : 1 < p₂ / p₁ := (one_lt_div hp₁_pos).mpr hlt
      have hr' : 1 < p₂ / (p₂ - p₁) := (one_lt_div (sub_pos.mpr hlt)).mpr (by linarith)
      have hconj : Real.HolderConjugate (p₂ / p₁) (p₂ / (p₂ - p₁)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨hr, ?_⟩
        field_simp [hp₁_pos.ne', hp₂_pos.ne', (sub_pos.mpr hlt).ne']
        ring
      have hS_split : S = ∑ x : α, ∑ y : β, a x y ^ p₁ * B y ^ (p₂ / p₁ - 1) := by
        calc S = ∑ y : β, B y * B y ^ (p₂ / p₁ - 1) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rcases eq_or_lt_of_le (hB_nn y) with hB0 | hBp
              · have hB_eq0 : B y = 0 := hB0.symm
                rw [hB_eq0, zero_mul, Real.zero_rpow (div_ne_zero hp₂_pos.ne' hp₁_pos.ne')]
              · conv_rhs => arg 1; rw [← Real.rpow_one (B y)]
                rw [← Real.rpow_add hBp]
                congr 1; ring
          _ = ∑ y : β, ∑ x : α, a x y ^ p₁ * B y ^ (p₂ / p₁ - 1) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              dsimp [B]; rw [Finset.sum_mul]
          _ = ∑ x : α, ∑ y : β, a x y ^ p₁ * B y ^ (p₂ / p₁ - 1) := Finset.sum_comm
      have hHolder_x : ∀ x : α, ∑ y : β, a x y ^ p₁ * B y ^ (p₂ / p₁ - 1) ≤
          (∑ y : β, a x y ^ p₂) ^ (p₁ / p₂) * S ^ (1 - p₁ / p₂) := by
        intro x
        have hh := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
          (f := fun y ↦ a x y ^ p₁) (g := fun y ↦ B y ^ (p₂ / p₁ - 1)) hconj
          (fun y _ ↦ Real.rpow_nonneg (ha x y) _) (fun y _ ↦ Real.rpow_nonneg (hB_nn y) _)
        have hf_eq : (∑ y : β, (a x y ^ p₁) ^ (p₂ / p₁)) ^ (1 / (p₂ / p₁)) =
            (∑ y : β, a x y ^ p₂) ^ (p₁ / p₂) := by
          rw [one_div_div]
          congr 1
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Real.rpow_mul (ha x y), mul_div_cancel₀ _ hp₁_pos.ne']
        have hg_eq : (∑ y : β, (B y ^ (p₂ / p₁ - 1)) ^ (p₂ / (p₂ - p₁))) ^
            (1 / (p₂ / (p₂ - p₁))) = S ^ (1 - p₁ / p₂) := by
          have hexp1 : 1 / (p₂ / (p₂ - p₁)) = 1 - p₁ / p₂ := by
            field_simp [hp₂_pos.ne', (sub_pos.mpr hlt).ne']
          rw [hexp1]
          congr 1
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Real.rpow_mul (hB_nn y)]
          congr 1
          field_simp [hp₁_pos.ne', hp₂_pos.ne', (sub_pos.mpr hlt).ne']
        rwa [hf_eq, hg_eq] at hh
      have hS_le : S ≤ (∑ x : α, (∑ y : β, a x y ^ p₂) ^ (p₁ / p₂)) * S ^ (1 - p₁ / p₂) := by
        calc S = ∑ x : α, ∑ y : β, a x y ^ p₁ * B y ^ (p₂ / p₁ - 1) := hS_split
          _ ≤ ∑ x : α, (∑ y : β, a x y ^ p₂) ^ (p₁ / p₂) * S ^ (1 - p₁ / p₂) :=
              Finset.sum_le_sum fun x _ ↦ hHolder_x x
          _ = (∑ x : α, (∑ y : β, a x y ^ p₂) ^ (p₁ / p₂)) * S ^ (1 - p₁ / p₂) := by
              rw [← Finset.sum_mul]
      have hSpow : S ^ (p₁ / p₂) ≤ ∑ x : α, (∑ y : β, a x y ^ p₂) ^ (p₁ / p₂) := by
        have hS1 : S = S ^ (p₁ / p₂) * S ^ (1 - p₁ / p₂) := by
          conv_lhs => rw [← Real.rpow_one S]
          rw [← Real.rpow_add hS_pos]; congr 1; ring
        have hS_le' : S ^ (p₁ / p₂) * S ^ (1 - p₁ / p₂) ≤
            (∑ x : α, (∑ y : β, a x y ^ p₂) ^ (p₁ / p₂)) * S ^ (1 - p₁ / p₂) :=
          hS1.symm.trans_le hS_le
        exact le_of_mul_le_mul_right hS_le' (Real.rpow_pos_of_pos hS_pos _)
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) hSpow
        (by positivity : (0 : ℝ) ≤ 1 / p₁)
      have hexp : p₁ / p₂ * (1 / p₁) = 1 / p₂ := by field_simp [hp₁_pos.ne', hp₂_pos.ne']
      rwa [← Real.rpow_mul hS_nn, hexp] at hp

/-- Three-level nested mixed norm `(∑ a, (∑ b, (∑ c, ‖ψ a b c‖^s)^{r/s})^{q/r})^{1/q}` on
finite product spaces `A → B → C → ℂ`. -/
noncomputable def nestedMixedNorm {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (q r s : ℝ) (ψ : A → B → C → ℂ) : ℝ :=
  (∑ a : A, (∑ b' : B, (∑ c : C, ‖ψ a b' c‖ ^ s) ^ (r / s)) ^ (q / r)) ^ (1 / q)

/-- Definitional unfolding of `Interpolation.nestedMixedNorm`. -/
theorem nestedMixedNorm_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (q r s : ℝ) (ψ : A → B → C → ℂ) :
    nestedMixedNorm q r s ψ =
      (∑ a : A, (∑ b' : B, (∑ c : C, ‖ψ a b' c‖ ^ s) ^ (r / s)) ^ (q / r)) ^ (1 / q) := by
  rw [nestedMixedNorm]

/-- Nonnegativity of `Interpolation.nestedMixedNorm`. -/
theorem nestedMixedNorm_nonneg {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (q r s : ℝ) (ψ : A → B → C → ℂ) : 0 ≤ nestedMixedNorm q r s ψ :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) _) _

/-- **Hadamard three-lines interpolation for three-level nested mixed norms**: if a linear
functional `ψ ↦ ∑ a, ∑ b', ∑ c, b a b' c * ψ a b' c` is bounded by `K₀` in
`nestedMixedNorm q r₀ s₀` and by `K₁` in `nestedMixedNorm q r₁ s₁`, then for `0 < θ < 1` and
reciprocal-interpolated exponents `1 / rθ = (1 - θ) / r₀ + θ / r₁` and
`1 / sθ = (1 - θ) / s₀ + θ / s₁`, it is bounded by `K₀ ^ (1 - θ) * K₁ ^ θ` in
`nestedMixedNorm q rθ sθ`. -/
theorem norm_sum_le_of_hadamard_nested {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (b : A → B → C → ℂ) {q r₀ r₁ s₀ s₁ rθ sθ K₀ K₁ θ : ℝ}
    (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁) (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁)
    (hrθ : 1 ≤ rθ) (hsθ : 1 ≤ sθ) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hr_eq : 1 / rθ = (1 - θ) / r₀ + θ / r₁)
    (hs_eq : 1 / sθ = (1 - θ) / s₀ + θ / s₁)
    (h0 : ∀ ψ : A → B → C → ℂ,
      ‖∑ a : A, ∑ b' : B, ∑ c : C, b a b' c * ψ a b' c‖ ≤ K₀ * nestedMixedNorm q r₀ s₀ ψ)
    (h1 : ∀ ψ : A → B → C → ℂ,
      ‖∑ a : A, ∑ b' : B, ∑ c : C, b a b' c * ψ a b' c‖ ≤ K₁ * nestedMixedNorm q r₁ s₁ ψ)
    (ψ : A → B → C → ℂ) :
    ‖∑ a : A, ∑ b' : B, ∑ c : C, b a b' c * ψ a b' c‖ ≤
      K₀ ^ (1 - θ) * K₁ ^ θ * nestedMixedNorm q rθ sθ ψ := by
  have hq_pos : 0 < q := by linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hr₁_pos : 0 < r₁ := by linarith
  have hs₀_pos : 0 < s₀ := by linarith
  have hs₁_pos : 0 < s₁ := by linarith
  have hrθ_pos : 0 < rθ := by linarith
  have hsθ_pos : 0 < sθ := by linarith
  let Nψ : ℝ := nestedMixedNorm q rθ sθ ψ
  rcases eq_or_lt_of_le (nestedMixedNorm_nonneg q rθ sθ ψ) with hN0 | hN_pos
  · have hψ0 : ∀ a b' c, ψ a b' c = 0 := by
      intro a b' c
      have hN0' : Nψ = 0 := hN0.symm
      have hsumA : ∑ a' : A, (∑ b'' : B, (∑ c' : C, ‖ψ a' b'' c'‖ ^ sθ) ^ (rθ / sθ)) ^
          (q / rθ) = 0 := by
        by_contra hne
        have hp : 0 < ∑ a' : A, (∑ b'' : B, (∑ c' : C, ‖ψ a' b'' c'‖ ^ sθ) ^ (rθ / sθ)) ^
            (q / rθ) :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) _) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hp (1 / q)).ne' hN0'
      have hA0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) _).mp
        hsumA a (Finset.mem_univ _)
      have hsumB : ∑ b'' : B, (∑ c' : C, ‖ψ a b'' c'‖ ^ sθ) ^ (rθ / sθ) = 0 :=
        (Real.rpow_eq_zero (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
          (div_ne_zero hq_pos.ne' hrθ_pos.ne')).mp hA0
      have hB0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _).mp
        hsumB b' (Finset.mem_univ _)
      have hsumC : ∑ c' : C, ‖ψ a b' c'‖ ^ sθ = 0 :=
        (Real.rpow_eq_zero (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (div_ne_zero hrθ_pos.ne' hsθ_pos.ne')).mp hB0
      have hC0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _).mp hsumC c (Finset.mem_univ _)
      exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hsθ_pos.ne').mp hC0)
    simp_rw [hψ0, mul_zero, Finset.sum_const_zero, norm_zero]
    positivity
  · let U (a : A) (b' : B) (c : C) : ℝ := ‖ψ a b' c‖ ^ sθ
    let V (a : A) (b' : B) : ℝ := (∑ c : C, U a b' c) ^ (rθ / sθ)
    let W (a : A) : ℝ := ∑ b' : B, V a b'
    have hU_nn : ∀ a b' c, 0 ≤ U a b' c := fun a b' c ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hV_nn : ∀ a b', 0 ≤ V a b' := fun a b' ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun c _ ↦ hU_nn a b' c) _
    have hW_nn : ∀ a, 0 ≤ W a := fun a ↦ Finset.sum_nonneg fun b' _ ↦ hV_nn a b'
    have hU_pos : ∀ {a b' c}, ψ a b' c ≠ 0 → 0 < U a b' c := fun h ↦
      Real.rpow_pos_of_pos (norm_pos_iff.mpr h) _
    have hV_pos : ∀ {a b' c}, ψ a b' c ≠ 0 → 0 < V a b' := by
      intro a b' c h
      have hs : 0 < ∑ c' : C, U a b' c' :=
        lt_of_lt_of_le (hU_pos h) (Finset.single_le_sum (fun c' _ ↦ hU_nn a b' c')
          (Finset.mem_univ c))
      exact Real.rpow_pos_of_pos hs _
    have hW_pos : ∀ {a b' c}, ψ a b' c ≠ 0 → 0 < W a := by
      intro a b' c h
      exact lt_of_lt_of_le (hV_pos h) (Finset.single_le_sum (fun b'' _ ↦ hV_nn a b'')
        (Finset.mem_univ b'))
    have hN_pow : ∑ a : A, W a ^ (q / rθ) = Nψ ^ q := by
      dsimp [Nψ, nestedMixedNorm, W, V, U]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) _),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    let αs (z : ℂ) : ℂ := ((1 - z) / (s₀ : ℂ) + z / (s₁ : ℂ))
    let β (z : ℂ) : ℂ :=
      (1 - z) * (((1 / r₀ - (sθ / rθ) / s₀) : ℝ) : ℂ) +
        z * (((1 / r₁ - (sθ / rθ) / s₁) : ℝ) : ℂ)
    let γ (z : ℂ) : ℂ :=
      (1 - z) * (((1 / rθ - 1 / r₀) : ℝ) : ℂ) +
        z * (((1 / rθ - 1 / r₁) : ℝ) : ℂ)
    let Ψ (z : ℂ) (a : A) (b' : B) (c : C) : ℂ :=
      if ψ a b' c = 0 then 0 else
        (ψ a b' c / (‖ψ a b' c‖ : ℂ)) *
          ((U a b' c : ℂ) ^ αs z) * ((V a b' : ℂ) ^ β z) * ((W a : ℂ) ^ γ z)
    let F : ℂ → ℂ := fun z ↦ ∑ a : A, ∑ b' : B, ∑ c : C, b a b' c * Ψ z a b' c
    have hΨ_norm : ∀ (z : ℂ) (a : A) (b' : B) (c : C),
        ‖Ψ z a b' c‖ =
          if ψ a b' c = 0 then 0 else
            U a b' c ^ ((1 - z.re) / s₀ + z.re / s₁) *
              V a b' ^ ((1 - z.re) * (1 / r₀ - (sθ / rθ) / s₀) +
                z.re * (1 / r₁ - (sθ / rθ) / s₁)) *
              W a ^ ((1 - z.re) * (1 / rθ - 1 / r₀) + z.re * (1 / rθ - 1 / r₁)) := by
      intro z a b' c
      dsimp [Ψ]
      split_ifs with h0'
      · simp
      · have h1 : ‖ψ a b' c / (‖ψ a b' c‖ : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr h0')]
        rw [norm_mul, norm_mul, norm_mul, h1, one_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos (hU_pos h0'),
          Complex.norm_cpow_eq_rpow_re_of_pos (hV_pos h0'),
          Complex.norm_cpow_eq_rpow_re_of_pos (hW_pos h0')]
        congr 1
        · congr 1
          · congr 1
            dsimp [αs]
            simp [Complex.sub_re]
          · congr 1
            dsimp [β]
            simp [Complex.mul_re, Complex.sub_re]
        · congr 1
          dsimp [γ]
          simp [Complex.mul_re, Complex.sub_re]
    have hStrip0 : ∀ z : ℂ, z.re = 0 → nestedMixedNorm q r₀ s₀ (Ψ z) ≤ Nψ := by
      intro z hz
      dsimp [nestedMixedNorm]
      refine (Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) _)
        ?_ (by positivity : (0 : ℝ) ≤ 1 / q)).trans_eq (by
          rw [← Real.rpow_mul hN_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one])
      · calc ∑ a : A, (∑ b' : B, (∑ c : C, ‖Ψ z a b' c‖ ^ s₀) ^ (r₀ / s₀)) ^ (q / r₀)
            ≤ ∑ a : A, W a ^ (q / rθ) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              have hB_le : ∑ b' : B, (∑ c : C, ‖Ψ z a b' c‖ ^ s₀) ^ (r₀ / s₀) ≤
                  W a ^ (r₀ / rθ) := by
                calc ∑ b' : B, (∑ c : C, ‖Ψ z a b' c‖ ^ s₀) ^ (r₀ / s₀)
                    ≤ ∑ b' : B, V a b' * W a ^ (r₀ / rθ - 1) := by
                      refine Finset.sum_le_sum fun b' _ ↦ ?_
                      have hC_le : ∑ c : C, ‖Ψ z a b' c‖ ^ s₀ ≤
                          (∑ c : C, U a b' c) * V a b' ^ (s₀ / r₀ - sθ / rθ) *
                            W a ^ (s₀ * (1 / rθ - 1 / r₀)) := by
                        rw [Finset.sum_mul, Finset.sum_mul]
                        refine Finset.sum_le_sum fun c _ ↦ ?_
                        rw [hΨ_norm z a b' c, hz]
                        split_ifs with h0'
                        · simp [h0', U, Real.zero_rpow hsθ_pos.ne', Real.zero_rpow hs₀_pos.ne']
                        · simp only [sub_zero, one_div, zero_div, add_zero, one_mul, zero_mul]
                          rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hU_nn a b' c) _)
                              (Real.rpow_nonneg (hV_nn a b') _))
                            (Real.rpow_nonneg (hW_nn a) _),
                            Real.mul_rpow (Real.rpow_nonneg (hU_nn a b' c) _)
                              (Real.rpow_nonneg (hV_nn a b') _),
                            ← Real.rpow_mul (hU_nn a b' c), inv_mul_cancel₀ hs₀_pos.ne',
                            Real.rpow_one, ← Real.rpow_mul (hV_nn a b'),
                            ← Real.rpow_mul (hW_nn a)]
                          refine le_of_eq ?_
                          congr 1
                          · congr 1; congr 1; field_simp [hr₀_pos.ne', hs₀_pos.ne']
                          · congr 1; ring
                      rcases eq_or_lt_of_le (Finset.sum_nonneg fun c _ ↦ hU_nn a b' c) with
                        hU0 | hUp
                      · have hC0 : ∑ c : C, ‖Ψ z a b' c‖ ^ s₀ ≤ 0 := by
                          refine hC_le.trans_eq ?_
                          rw [← hU0, zero_mul, zero_mul]
                        have hCeq0 : ∑ c : C, ‖Ψ z a b' c‖ ^ s₀ = 0 :=
                          le_antisymm hC0 (Finset.sum_nonneg fun _ _ ↦
                            Real.rpow_nonneg (norm_nonneg _) _)
                        rw [hCeq0, Real.zero_rpow (div_ne_zero hr₀_pos.ne' hs₀_pos.ne')]
                        exact mul_nonneg (hV_nn a b') (Real.rpow_nonneg (hW_nn a) _)
                      · have hVp : 0 < V a b' := Real.rpow_pos_of_pos hUp _
                        have hC_eq : (∑ c : C, U a b' c) * V a b' ^ (s₀ / r₀ - sθ / rθ) =
                            V a b' ^ (s₀ / r₀) := by
                          have hsumU : ∑ c : C, U a b' c = V a b' ^ (sθ / rθ) := by
                            dsimp [V]
                            rw [← Real.rpow_mul hUp.le, div_mul_div_cancel₀ hsθ_pos.ne',
                              div_self hrθ_pos.ne', Real.rpow_one]
                          rw [hsumU, ← Real.rpow_add hVp]
                          congr 1; ring
                        rw [hC_eq] at hC_le
                        refine (Real.rpow_le_rpow
                          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                          hC_le (by positivity)).trans_eq ?_
                        rw [Real.mul_rpow (Real.rpow_nonneg hVp.le _)
                            (Real.rpow_nonneg (hW_nn a) _),
                          ← Real.rpow_mul hVp.le, div_mul_div_cancel₀ hr₀_pos.ne',
                          div_self hs₀_pos.ne', Real.rpow_one, ← Real.rpow_mul (hW_nn a)]
                        congr 2; field_simp [hr₀_pos.ne', hs₀_pos.ne']
                  _ = W a ^ (r₀ / rθ) := by
                      rw [← Finset.sum_mul]
                      change W a * W a ^ (r₀ / rθ - 1) = W a ^ (r₀ / rθ)
                      rcases eq_or_lt_of_le (hW_nn a) with hW0 | hWp
                      · have hWeq0 : W a = 0 := hW0.symm
                        rw [hWeq0, zero_mul, Real.zero_rpow (div_ne_zero hr₀_pos.ne' hrθ_pos.ne')]
                      · conv_lhs => arg 1; rw [← Real.rpow_one (W a)]
                        rw [← Real.rpow_add hWp]; congr 1; ring
              refine (Real.rpow_le_rpow
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
                  (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
                hB_le (by positivity)).trans_eq ?_
              rw [← Real.rpow_mul (hW_nn a), mul_comm (r₀ / rθ), div_mul_div_cancel₀ hr₀_pos.ne']
          _ = Nψ ^ q := hN_pow
    have hStrip1 : ∀ z : ℂ, z.re = 1 → nestedMixedNorm q r₁ s₁ (Ψ z) ≤ Nψ := by
      intro z hz
      dsimp [nestedMixedNorm]
      refine (Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) _)
        ?_ (by positivity : (0 : ℝ) ≤ 1 / q)).trans_eq (by
          rw [← Real.rpow_mul hN_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one])
      · calc ∑ a : A, (∑ b' : B, (∑ c : C, ‖Ψ z a b' c‖ ^ s₁) ^ (r₁ / s₁)) ^ (q / r₁)
            ≤ ∑ a : A, W a ^ (q / rθ) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              have hB_le : ∑ b' : B, (∑ c : C, ‖Ψ z a b' c‖ ^ s₁) ^ (r₁ / s₁) ≤
                  W a ^ (r₁ / rθ) := by
                calc ∑ b' : B, (∑ c : C, ‖Ψ z a b' c‖ ^ s₁) ^ (r₁ / s₁)
                    ≤ ∑ b' : B, V a b' * W a ^ (r₁ / rθ - 1) := by
                      refine Finset.sum_le_sum fun b' _ ↦ ?_
                      have hC_le : ∑ c : C, ‖Ψ z a b' c‖ ^ s₁ ≤
                          (∑ c : C, U a b' c) * V a b' ^ (s₁ / r₁ - sθ / rθ) *
                            W a ^ (s₁ * (1 / rθ - 1 / r₁)) := by
                        rw [Finset.sum_mul, Finset.sum_mul]
                        refine Finset.sum_le_sum fun c _ ↦ ?_
                        rw [hΨ_norm z a b' c, hz]
                        split_ifs with h0'
                        · simp [h0', U, Real.zero_rpow hsθ_pos.ne', Real.zero_rpow hs₁_pos.ne']
                        · simp only [sub_self, zero_div, zero_add, one_div, one_mul, zero_mul]
                          rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hU_nn a b' c) _)
                              (Real.rpow_nonneg (hV_nn a b') _))
                            (Real.rpow_nonneg (hW_nn a) _),
                            Real.mul_rpow (Real.rpow_nonneg (hU_nn a b' c) _)
                              (Real.rpow_nonneg (hV_nn a b') _),
                            ← Real.rpow_mul (hU_nn a b' c), inv_mul_cancel₀ hs₁_pos.ne',
                            Real.rpow_one, ← Real.rpow_mul (hV_nn a b'),
                            ← Real.rpow_mul (hW_nn a)]
                          refine le_of_eq ?_
                          congr 1
                          · congr 1; congr 1; field_simp [hr₁_pos.ne', hs₁_pos.ne']
                          · congr 1; ring
                      rcases eq_or_lt_of_le (Finset.sum_nonneg fun c _ ↦ hU_nn a b' c) with
                        hU0 | hUp
                      · have hC0 : ∑ c : C, ‖Ψ z a b' c‖ ^ s₁ ≤ 0 := by
                          refine hC_le.trans_eq ?_
                          rw [← hU0, zero_mul, zero_mul]
                        have hCeq0 : ∑ c : C, ‖Ψ z a b' c‖ ^ s₁ = 0 :=
                          le_antisymm hC0 (Finset.sum_nonneg fun _ _ ↦
                            Real.rpow_nonneg (norm_nonneg _) _)
                        rw [hCeq0, Real.zero_rpow (div_ne_zero hr₁_pos.ne' hs₁_pos.ne')]
                        exact mul_nonneg (hV_nn a b') (Real.rpow_nonneg (hW_nn a) _)
                      · have hVp : 0 < V a b' := Real.rpow_pos_of_pos hUp _
                        have hC_eq : (∑ c : C, U a b' c) * V a b' ^ (s₁ / r₁ - sθ / rθ) =
                            V a b' ^ (s₁ / r₁) := by
                          have hsumU : ∑ c : C, U a b' c = V a b' ^ (sθ / rθ) := by
                            dsimp [V]
                            rw [← Real.rpow_mul hUp.le, div_mul_div_cancel₀ hsθ_pos.ne',
                              div_self hrθ_pos.ne', Real.rpow_one]
                          rw [hsumU, ← Real.rpow_add hVp]
                          congr 1; ring
                        rw [hC_eq] at hC_le
                        refine (Real.rpow_le_rpow
                          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                          hC_le (by positivity)).trans_eq ?_
                        rw [Real.mul_rpow (Real.rpow_nonneg hVp.le _)
                            (Real.rpow_nonneg (hW_nn a) _),
                          ← Real.rpow_mul hVp.le, div_mul_div_cancel₀ hr₁_pos.ne',
                          div_self hs₁_pos.ne', Real.rpow_one, ← Real.rpow_mul (hW_nn a)]
                        congr 2; field_simp [hr₁_pos.ne', hs₁_pos.ne']
                  _ = W a ^ (r₁ / rθ) := by
                      rw [← Finset.sum_mul]
                      change W a * W a ^ (r₁ / rθ - 1) = W a ^ (r₁ / rθ)
                      rcases eq_or_lt_of_le (hW_nn a) with hW0 | hWp
                      · have hWeq0 : W a = 0 := hW0.symm
                        rw [hWeq0, zero_mul, Real.zero_rpow (div_ne_zero hr₁_pos.ne' hrθ_pos.ne')]
                      · conv_lhs => arg 1; rw [← Real.rpow_one (W a)]
                        rw [← Real.rpow_add hWp]; congr 1; ring
              refine (Real.rpow_le_rpow
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
                  (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
                hB_le (by positivity)).trans_eq ?_
              rw [← Real.rpow_mul (hW_nn a), mul_comm (r₁ / rθ), div_mul_div_cancel₀ hr₁_pos.ne']
          _ = Nψ ^ q := hN_pow
    have hDiff : Differentiable ℂ F := by
      refine Differentiable.fun_sum fun a _ ↦ Differentiable.fun_sum fun b' _ ↦
        Differentiable.fun_sum fun c _ ↦ ?_
      dsimp [Ψ]
      split_ifs with h0'
      · simp
      · have hU_ne : (U a b' c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hU_pos h0').ne'
        have hV_ne : (V a b' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hV_pos h0').ne'
        have hW_ne : (W a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hW_pos h0').ne'
        have hα_diff : Differentiable ℂ αs := by dsimp [αs]; fun_prop
        have hβ_diff : Differentiable ℂ β := by dsimp [β]; fun_prop
        have hγ_diff : Differentiable ℂ γ := by dsimp [γ]; fun_prop
        exact ((((hα_diff.const_cpow (Or.inl hU_ne)).const_mul _).mul
          (hβ_diff.const_cpow (Or.inl hV_ne))).mul
          (hγ_diff.const_cpow (Or.inl hW_ne))).const_mul _
    have hBdd : BddAbove (norm ∘ F '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
      let M : ℝ := ∑ a : A, ∑ b' : B, ∑ c : C,
        if h0' : ψ a b' c = 0 then 0 else
          ‖b a b' c‖ *
            max (U a b' c ^ (1 / s₀)) (U a b' c ^ (1 / s₁)) *
            max (V a b' ^ (1 / r₀ - (sθ / rθ) / s₀)) (V a b' ^ (1 / r₁ - (sθ / rθ) / s₁)) *
            max (W a ^ (1 / rθ - 1 / r₀)) (W a ^ (1 / rθ - 1 / r₁))
      refine ⟨M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ⟨hz0, hz1⟩
      dsimp [Function.comp, F]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b' _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)))
      rw [norm_mul, hΨ_norm]
      split_ifs with h0'
      · simp
      · have hU_max : U a b' c ^ ((1 - z.re) / s₀ + z.re / s₁) ≤
            max (U a b' c ^ (1 / s₀)) (U a b' c ^ (1 / s₁)) := by
          have hexp : (1 - z.re) / s₀ + z.re / s₁ = (1 - z.re) * (1 / s₀) + z.re * (1 / s₁) := by
            ring
          rw [hexp]; exact rpow_affine_le_max (hU_pos h0') hz0 hz1
        have hV_max : V a b' ^ ((1 - z.re) * (1 / r₀ - (sθ / rθ) / s₀) +
            z.re * (1 / r₁ - (sθ / rθ) / s₁)) ≤
            max (V a b' ^ (1 / r₀ - (sθ / rθ) / s₀)) (V a b' ^ (1 / r₁ - (sθ / rθ) / s₁)) :=
          rpow_affine_le_max (hV_pos h0') hz0 hz1
        have hW_max : W a ^ ((1 - z.re) * (1 / rθ - 1 / r₀) + z.re * (1 / rθ - 1 / r₁)) ≤
            max (W a ^ (1 / rθ - 1 / r₀)) (W a ^ (1 / rθ - 1 / r₁)) :=
          rpow_affine_le_max (hW_pos h0') hz0 hz1
        calc ‖b a b' c‖ *
              (U a b' c ^ ((1 - z.re) / s₀ + z.re / s₁) *
                V a b' ^ ((1 - z.re) * (1 / r₀ - (sθ / rθ) / s₀) +
                  z.re * (1 / r₁ - (sθ / rθ) / s₁)) *
                W a ^ ((1 - z.re) * (1 / rθ - 1 / r₀) + z.re * (1 / rθ - 1 / r₁)))
            ≤ ‖b a b' c‖ *
              (max (U a b' c ^ (1 / s₀)) (U a b' c ^ (1 / s₁)) *
                max (V a b' ^ (1 / r₀ - (sθ / rθ) / s₀)) (V a b' ^ (1 / r₁ - (sθ / rθ) / s₁)) *
                max (W a ^ (1 / rθ - 1 / r₀)) (W a ^ (1 / rθ - 1 / r₁))) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact mul_le_mul (mul_le_mul hU_max hV_max (Real.rpow_nonneg (hV_nn a b') _)
                (le_trans (Real.rpow_nonneg (hU_nn a b' c) _) (le_max_left _ _)))
                hW_max (Real.rpow_nonneg (hW_nn a) _)
                (mul_nonneg (le_trans (Real.rpow_nonneg (hU_nn a b' c) _) (le_max_left _ _))
                  (le_trans (Real.rpow_nonneg (hV_nn a b') _) (le_max_left _ _)))
          _ = ‖b a b' c‖ * max (U a b' c ^ (1 / s₀)) (U a b' c ^ (1 / s₁)) *
                max (V a b' ^ (1 / r₀ - (sθ / rθ) / s₀)) (V a b' ^ (1 / r₁ - (sθ / rθ) / s₁)) *
                max (W a ^ (1 / rθ - 1 / r₀)) (W a ^ (1 / rθ - 1 / r₁)) := by ring
    have hF_theta : F (θ : ℂ) = ∑ a : A, ∑ b' : B, ∑ c : C, b a b' c * ψ a b' c := by
      dsimp [F]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b' _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp [Ψ]
      split_ifs with h0'
      · simp [h0']
      · have hα_th : αs (θ : ℂ) = ((1 / sθ : ℝ) : ℂ) := by
          dsimp [αs]; exact_mod_cast hs_eq.symm
        have hβ_th : β (θ : ℂ) = 0 := by
          dsimp [β]
          have hreal : (1 - θ) * (1 / r₀ - (sθ / rθ) / s₀) +
              θ * (1 / r₁ - (sθ / rθ) / s₁) = 0 := by
            have hlin : (1 - θ) * (1 / r₀ - (sθ / rθ) / s₀) +
                θ * (1 / r₁ - (sθ / rθ) / s₁) =
                ((1 - θ) / r₀ + θ / r₁) - (sθ / rθ) * ((1 - θ) / s₀ + θ / s₁) := by ring
            rw [hlin, ← hr_eq, ← hs_eq]
            field_simp [hrθ_pos.ne', hsθ_pos.ne']
            ring
          exact_mod_cast hreal
        have hγ_th : γ (θ : ℂ) = 0 := by
          dsimp [γ]
          have hreal : (1 - θ) * (1 / rθ - 1 / r₀) + θ * (1 / rθ - 1 / r₁) = 0 := by
            have hlin : (1 - θ) * (1 / rθ - 1 / r₀) + θ * (1 / rθ - 1 / r₁) =
                1 / rθ - ((1 - θ) / r₀ + θ / r₁) := by ring
            rw [hlin, ← hr_eq, sub_self]
          exact_mod_cast hreal
        rw [hα_th, hβ_th, hγ_th, Complex.cpow_zero, Complex.cpow_zero, mul_one, mul_one,
          ← Complex.ofReal_cpow (hU_nn a b' c)]
        have hU_pow : U a b' c ^ (1 / sθ) = ‖ψ a b' c‖ := by
          dsimp [U]
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hsθ_pos.ne', Real.rpow_one]
        rw [hU_pow, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0'))]
    have hHadamard := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F
      (z := (θ : ℂ)) (a := K₀ * Nψ) (b := K₁ * Nψ)
      (by simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ0.le, hθ1.le])
      hDiff.diffContOnCl hBdd
      (fun z hz ↦ (h0 (Ψ z)).trans (mul_le_mul_of_nonneg_left (hStrip0 z hz) hK₀.le))
      (fun z hz ↦ (h1 (Ψ z)).trans (mul_le_mul_of_nonneg_left (hStrip1 z hz) hK₁.le))
    rw [hF_theta] at hHadamard
    simp only [Complex.ofReal_re] at hHadamard
    refine hHadamard.trans_eq ?_
    rw [Real.mul_rpow hK₀.le hN_pos.le, Real.mul_rpow hK₁.le hN_pos.le]
    calc K₀ ^ (1 - θ) * Nψ ^ (1 - θ) * (K₁ ^ θ * Nψ ^ θ)
        = K₀ ^ (1 - θ) * K₁ ^ θ * (Nψ ^ (1 - θ) * Nψ ^ θ) := by ring
      _ = K₀ ^ (1 - θ) * K₁ ^ θ * Nψ ^ ((1 - θ) + θ) := by rw [← Real.rpow_add hN_pos]
      _ = K₀ ^ (1 - θ) * K₁ ^ θ * Nψ := by simp

end Interpolation
