module

public import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Third-Order Carathéodory Coefficient Parameterization and Extremal Uniqueness

This module extends `PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur` to third-order
extremal rational functions and uniqueness for the normalized Carathéodory class $\mathcal{P}$ on
`Metric.ball (0 : ℂ) 1`. It defines the third-order extremal rational function
`Complex.caratheodoryExtremalThree`, proves its Carathéodory membership and exact Taylor
coefficients up to order three, proves the third-order rotational scaling and normalization
`c₁ ∈ [0, 2]` parameterization (building on
`Complex.IsNormalizedCaratheodory.exists_coeff_one_two_three_repr`), and characterizes third-order
extremal uniqueness when `‖t₁‖ < 1`, `‖t₂‖ < 1`, and `‖t₃‖ = 1`.

## Main declarations

- `Complex.caratheodoryExtremalThree`, `Complex.caratheodoryExtremalThree_def`,
  `Complex.caratheodoryExtremalThree_apply`, `Complex.caratheodoryExtremalThree_zero`,
  `Complex.isNormalizedCaratheodory_caratheodoryExtremalThree`: the third-order extremal rational
  Carathéodory function $p_3(t_1, t_2, t_3; z)$ and its Carathéodory membership on
  `Metric.ball (0 : ℂ) 1`.
- `Complex.deriv_caratheodoryExtremalThree_zero`,
  `Complex.iteratedDeriv_two_caratheodoryExtremalThree_zero_div_two`,
  `Complex.iteratedDeriv_three_caratheodoryExtremalThree_zero_div_six`: exact first-, second-, and
  third-order Taylor coefficients of `caratheodoryExtremalThree` at `0`.
- `Complex.IsNormalizedCaratheodory.iteratedDeriv_three_comp_mul_zero_div_six`,
  `Complex.IsNormalizedCaratheodory.exists_rotation_deriv_zero_nonneg`: rotational scaling of
  the third coefficient and normalization `c₁ ∈ [0, 2]`.
- `Complex.IsNormalizedCaratheodory.exists_coeff_one_two_three_repr_of_nonneg`: real-`τ₁`
  third-order Carathéodory coefficient parameterization.
- `Complex.IsNormalizedCaratheodory.eqOn_caratheodoryExtremalThree_of_coeff`: uniqueness on
  `Metric.ball (0 : ℂ) 1` when `‖t₁‖ < 1`, `‖t₂‖ < 1`, and `‖t₃‖ = 1`.
- `Complex.isNormalizedCaratheodory_caratheodoryExtremalThree_zero_zero_one`,
  `Complex.not_exists_isNormalizedCaratheodory_coeff_two_zero_three_one`: non-vacuity and
  sharpness witnesses.

## References

* Nabadwip Sarkar, Pradip Das, *Sharp Hankel and Hermitian--Toeplitz Determinants Involving
  Logarithmic and Inverse Logarithmic Coefficients for the class \(\mathcal{S}_{car}^*\)*,
  arXiv:2608.05915 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Third-order extremal Carathéodory rational function -/

section ExtremalThree

/-- Third-order extremal Carathéodory function
`p_3(t₁, t₂, t₃; z)` parameterized by `t₁, t₂, t₃ : ℂ`. -/
noncomputable def caratheodoryExtremalThree (t₁ t₂ t₃ z : ℂ) : ℂ :=
  (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁) * z +
      (starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂) * z ^ 2 + t₃ * z ^ 3) /
    (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁) * z +
      (starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂) * z ^ 2 - t₃ * z ^ 3)

/-- Definitional formula for `Complex.caratheodoryExtremalThree t₁ t₂ t₃` as `ℂ → ℂ`. -/
theorem caratheodoryExtremalThree_def (t₁ t₂ t₃ : ℂ) :
    caratheodoryExtremalThree t₁ t₂ t₃ = fun z ↦
      (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁) * z +
          (starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂) * z ^ 2 + t₃ * z ^ 3) /
        (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁) * z +
          (starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂) * z ^ 2 - t₃ * z ^ 3) := by
  rfl

/-- Pointwise evaluation formula for `Complex.caratheodoryExtremalThree`. -/
@[simp, grind =]
theorem caratheodoryExtremalThree_apply (t₁ t₂ t₃ z : ℂ) :
    caratheodoryExtremalThree t₁ t₂ t₃ z =
      (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁) * z +
          (starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂) * z ^ 2 + t₃ * z ^ 3) /
        (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁) * z +
          (starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂) * z ^ 2 - t₃ * z ^ 3) := by
  rfl

/-- Every third-order extremal Carathéodory function takes the value `1` at `0`. -/
theorem caratheodoryExtremalThree_zero (t₁ t₂ t₃ : ℂ) :
    caratheodoryExtremalThree t₁ t₂ t₃ 0 = 1 := by
  simp

private lemma one_add_div_one_sub_eq_caratheodoryExtremalThree {t₁ t₂ t₃ z : ℂ}
    (hD₂ : 1 + starRingEnd ℂ t₂ * t₃ * z ≠ 0)
    (hD₁ : 1 + starRingEnd ℂ t₁ * (z * ((t₂ + t₃ * z) / (1 + starRingEnd ℂ t₂ * t₃ * z))) ≠ 0) :
    let h := (t₂ + t₃ * z) / (1 + starRingEnd ℂ t₂ * t₃ * z)
    let ψ := (t₁ + z * h) / (1 + starRingEnd ℂ t₁ * (z * h))
    let ω := z * ψ
    (1 + ω) / (1 - ω) = caratheodoryExtremalThree t₁ t₂ t₃ z := by
  intro h ψ ω
  rw [caratheodoryExtremalThree_apply]
  let A : ℂ := 1 + starRingEnd ℂ t₂ * t₃ * z
  let B : ℂ := t₂ + t₃ * z
  let D₀ : ℂ := A + starRingEnd ℂ t₁ * (z * B)
  have hA : A ≠ 0 := hD₂
  have heq : D₀ = A * (1 + starRingEnd ℂ t₁ * (z * h)) := by
    dsimp only [D₀, h, A, B]
    field_simp [hA]
  have hD₀ : D₀ ≠ 0 := by
    rw [heq]
    exact mul_ne_zero hA hD₁
  have hnum_ψ : t₁ + z * h = (t₁ * A + z * B) / A := by
    rw [eq_div_iff hA, add_mul, mul_assoc]
    change t₁ * A + z * (B / A * A) = t₁ * A + z * B
    rw [div_mul_cancel₀ B hA]
  have hden_ψ : 1 + starRingEnd ℂ t₁ * (z * h) = D₀ / A := by
    rw [eq_div_iff hA, mul_comm, ← heq]
  have hω : ω = (z * (t₁ * A + z * B)) / D₀ := by
    dsimp only [ω, ψ]
    rw [hnum_ψ, hden_ψ, div_div_div_cancel_right₀ hA]
    ring
  have hnum : 1 + ω =
      (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁) * z +
        (starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂) * z ^ 2 + t₃ * z ^ 3) / D₀ := by
    rw [hω, eq_div_iff hD₀]
    have hexp : D₀ + z * (t₁ * A + z * B) =
        1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁) * z +
          (starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂) * z ^ 2 + t₃ * z ^ 3 := by
      dsimp only [D₀, A, B]
      ring
    rw [← hexp]
    field_simp [hD₀]
  have hden : 1 - ω =
      (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁) * z +
        (starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂) * z ^ 2 - t₃ * z ^ 3) / D₀ := by
    rw [hω, eq_div_iff hD₀]
    have hexp : D₀ - z * (t₁ * A + z * B) =
        1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁) * z +
          (starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂) * z ^ 2 - t₃ * z ^ 3 := by
      dsimp only [D₀, A, B]
      ring
    rw [← hexp]
    field_simp [hD₀]
  rw [hnum, hden, div_div_div_cancel_right₀ hD₀]

private lemma one_add_conj_mul_ne_zero_of_lt_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) :
    1 + starRingEnd ℂ a * b ≠ 0 := by
  have hprod : ‖starRingEnd ℂ a * b‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    have hmul : ‖a‖ * ‖b‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg a)
    linarith [mul_one ‖a‖]
  intro h0
  have heq : -(starRingEnd ℂ a * b) = 1 := by linear_combination -h0
  have hnorm : ‖starRingEnd ℂ a * b‖ = 1 := by simpa [norm_neg] using congrArg norm heq
  linarith

/-- For every `t₁, t₂, t₃ : ℂ` with `‖t₁‖ < 1`, `‖t₂‖ < 1`, and `‖t₃‖ ≤ 1`,
`Complex.caratheodoryExtremalThree t₁ t₂ t₃` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalThree {t₁ t₂ t₃ : ℂ} (ht₁ : ‖t₁‖ < 1)
    (ht₂ : ‖t₂‖ < 1) (ht₃ : ‖t₃‖ ≤ 1) :
    IsNormalizedCaratheodory (caratheodoryExtremalThree t₁ t₂ t₃) := by
  let h : ℂ → ℂ := fun z ↦ (t₂ + t₃ * z) / (1 + starRingEnd ℂ t₂ * t₃ * z)
  let u : ℂ → ℂ := fun z ↦ z * h z
  let ψ : ℂ → ℂ := fun z ↦ (t₁ + u z) / (1 + starRingEnd ℂ t₁ * u z)
  let ω : ℂ → ℂ := fun z ↦ z * ψ z
  have hneg₂ : ‖-t₂‖ < 1 := by simpa using ht₂
  have hneg₁ : ‖-t₁‖ < 1 := by simpa using ht₁
  have hlin_maps : MapsTo (fun z : ℂ ↦ t₃ * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖t₃‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht₃ (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hh_eq : h = (fun w : ℂ ↦ (w - (-t₂)) / (1 - starRingEnd ℂ (-t₂) * w)) ∘
      fun z : ℂ ↦ t₃ * z := by
    ext z
    simp only [h, Function.comp_apply, sub_neg_eq_add, map_neg, neg_mul, add_comm t₂ (t₃ * z),
      mul_assoc]
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) := by
    rw [hh_eq]
    exact (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg₂).comp
      ((differentiableOn_const t₃).mul differentiableOn_id) hlin_maps
  have hh_maps : MapsTo h (ball 0 1) (ball 0 1) := by
    rw [hh_eq]
    exact (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg₂).comp hlin_maps
  have hu_diff : DifferentiableOn ℂ u (ball 0 1) := differentiableOn_id.mul hh_diff
  have hu_maps : MapsTo u (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    have hhz : ‖h z‖ < 1 := mem_ball_zero_iff.mp (hh_maps hz)
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    calc ‖z‖ * ‖h z‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hhz.le (norm_nonneg z)
      _ < 1 := by linarith
  have hψ_eq : ψ = (fun w : ℂ ↦ (w - (-t₁)) / (1 - starRingEnd ℂ (-t₁) * w)) ∘ u := by
    ext z
    simp only [ψ, Function.comp_apply, sub_neg_eq_add, map_neg, neg_mul, add_comm t₁ (u z)]
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := by
    rw [hψ_eq]
    exact (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg₁).comp
      hu_diff hu_maps
  have hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1) := by
    rw [hψ_eq]
    exact (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg₁).comp hu_maps
  refine isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨ω, differentiableOn_id.mul hψ_diff, by simp [ω], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [norm_mul]
    have hlt : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
    calc ‖z‖ * ‖ψ z‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg z)
      _ = ‖z‖ := mul_one _
  · have hD₂ : 1 + starRingEnd ℂ t₂ * t₃ * z ≠ 0 := by
      have hlt : ‖t₃ * z‖ ≤ 1 := (mem_ball_zero_iff.mp (hlin_maps hz)).le
      simpa only [mul_assoc] using one_add_conj_mul_ne_zero_of_lt_one ht₂ hlt
    have hD₁ : 1 + starRingEnd ℂ t₁ * (z * ((t₂ + t₃ * z) / (1 + starRingEnd ℂ t₂ * t₃ * z))) ≠
        0 := by
      have hlt : ‖u z‖ ≤ 1 := (mem_ball_zero_iff.mp (hu_maps hz)).le
      exact one_add_conj_mul_ne_zero_of_lt_one ht₁ hlt
    exact (one_add_div_one_sub_eq_caratheodoryExtremalThree hD₂ hD₁).symm

private lemma iteratedDeriv_cubic_zero (c₀ c₁ c₂ c₃ : ℂ) :
    let P : ℂ → ℂ := fun z ↦ c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3
    AnalyticAt ℂ P 0 ∧ P 0 = c₀ ∧ deriv P 0 = c₁ ∧
      iteratedDeriv 2 P 0 = 2 * c₂ ∧ iteratedDeriv 3 P 0 = 6 * c₃ := by
  intro P
  have hP_diff : Differentiable ℂ P :=
    (((differentiable_const c₀).add (differentiable_id.const_mul c₁)).add
      ((differentiable_id.pow 2).const_mul c₂)).add ((differentiable_id.pow 3).const_mul c₃)
  have hP_an : AnalyticAt ℂ P 0 :=
    (hP_diff.differentiableOn.analyticOnNhd isOpen_univ) 0 (mem_univ 0)
  have h0 : P 0 = c₀ := by simp [P]
  have hP1 : ∀ z, deriv P z = c₁ + 2 * c₂ * z + 3 * c₃ * z ^ 2 := fun z ↦ by
    have hd0 : HasDerivAt (fun w : ℂ ↦ c₀ + c₁ * w) c₁ z := by
      simpa using ((hasDerivAt_id z).const_mul c₁).const_add c₀
    have hd2 : HasDerivAt (fun w : ℂ ↦ c₂ * w ^ 2) (2 * c₂ * z) z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 2 z).const_mul c₂)
    have hd3 : HasDerivAt (fun w : ℂ ↦ c₃ * w ^ 3) (3 * c₃ * z ^ 2) z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 3 z).const_mul c₃)
    exact ((hd0.add hd2).add hd3).deriv
  have h1 : deriv P 0 = c₁ := by simp [hP1]
  have hP2 : ∀ z, deriv (deriv P) z = 2 * c₂ + 6 * c₃ * z := fun z ↦ by
    rw [show deriv P = fun w ↦ c₁ + 2 * c₂ * w + 3 * c₃ * w ^ 2 from funext hP1]
    have hd0 : HasDerivAt (fun w : ℂ ↦ c₁ + 2 * c₂ * w) (2 * c₂) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * c₂)).const_add c₁
    have hd2 : HasDerivAt (fun w : ℂ ↦ 3 * c₃ * w ^ 2) (6 * c₃ * z) z := by
      have hpow := (hasDerivAt_pow 2 z).const_mul (3 * c₃)
      refine hpow.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    exact (hd0.add hd2).deriv
  have h2 : iteratedDeriv 2 P 0 = 2 * c₂ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hP2]
    ring
  have h3 : iteratedDeriv 3 P 0 = 6 * c₃ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (deriv P) = fun w ↦ 2 * c₂ + 6 * c₃ * w from funext hP2]
    have hd : HasDerivAt (fun w : ℂ ↦ 2 * c₂ + 6 * c₃ * w) (6 * c₃) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (6 * c₃)).const_add (2 * c₂)
    exact hd.deriv
  exact ⟨hP_an, h0, h1, h2, h3⟩

private lemma deriv_mul_eq_of_eventuallyEq {f g h : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℂ (1 : ℕ) f x) (hg : ContDiffAt ℂ (1 : ℕ) g x)
    (heq : (fun z ↦ f z * g z) =ᶠ[𝓝 x] h) :
    deriv f x * g x + f x * deriv g x = deriv h x := by
  rw [← heq.deriv_eq,
    deriv_fun_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]

private lemma iteratedDeriv_two_mul_eq_of_eventuallyEq {f g h : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℂ (2 : ℕ) f x) (hg : ContDiffAt ℂ (2 : ℕ) g x)
    (heq : (fun z ↦ f z * g z) =ᶠ[𝓝 x] h) :
    iteratedDeriv 2 f x * g x + 2 * deriv f x * deriv g x + f x * iteratedDeriv 2 g x =
      iteratedDeriv 2 h x := by
  have hm := iteratedDeriv_fun_mul hf hg
  rw [heq.iteratedDeriv_eq 2] at hm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero, Nat.reduceSub,
    iteratedDeriv_one, show (2 : ℕ).choose 1 = 2 by decide, Nat.cast_ofNat] at hm
  linear_combination -hm

private lemma iteratedDeriv_three_mul_eq_of_eventuallyEq {f g h : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℂ (3 : ℕ) f x) (hg : ContDiffAt ℂ (3 : ℕ) g x)
    (heq : (fun z ↦ f z * g z) =ᶠ[𝓝 x] h) :
    iteratedDeriv 3 f x * g x + 3 * iteratedDeriv 2 f x * deriv g x +
        3 * deriv f x * iteratedDeriv 2 g x + f x * iteratedDeriv 3 g x =
      iteratedDeriv 3 h x := by
  have hm := iteratedDeriv_fun_mul hf hg
  rw [heq.iteratedDeriv_eq 3] at hm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero, Nat.reduceSub,
    iteratedDeriv_one, show (3 : ℕ).choose 1 = 3 by decide, show (3 : ℕ).choose 2 = 3 by decide,
    Nat.cast_ofNat] at hm
  linear_combination -hm

private lemma deriv_iteratedDeriv_two_three_caratheodoryExtremalThree (t₁ t₂ t₃ : ℂ) :
    deriv (caratheodoryExtremalThree t₁ t₂ t₃) 0 = 2 * t₁ ∧
      iteratedDeriv 2 (caratheodoryExtremalThree t₁ t₂ t₃) 0 / 2 =
        2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ∧
      iteratedDeriv 3 (caratheodoryExtremalThree t₁ t₂ t₃) 0 / 6 =
        2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ := by
  let a₁ : ℂ := starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁
  let a₂ : ℂ := starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂
  let b₁ : ℂ := starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁
  let b₂ : ℂ := starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂
  let N : ℂ → ℂ := fun z ↦ 1 + a₁ * z + a₂ * z ^ 2 + t₃ * z ^ 3
  let D : ℂ → ℂ := fun z ↦ 1 + b₁ * z + b₂ * z ^ 2 + (-t₃) * z ^ 3
  let f : ℂ → ℂ := caratheodoryExtremalThree t₁ t₂ t₃
  obtain ⟨hN_an, _, hN1, hN2, hN3⟩ := iteratedDeriv_cubic_zero 1 a₁ a₂ t₃
  obtain ⟨hD_an, hD0, hD1, hD2, hD3⟩ := iteratedDeriv_cubic_zero 1 b₁ b₂ (-t₃)
  change deriv N 0 = a₁ at hN1
  change iteratedDeriv 2 N 0 = 2 * a₂ at hN2
  change iteratedDeriv 3 N 0 = 6 * t₃ at hN3
  change D 0 = 1 at hD0
  change deriv D 0 = b₁ at hD1
  change iteratedDeriv 2 D 0 = 2 * b₂ at hD2
  change iteratedDeriv 3 D 0 = 6 * -t₃ at hD3
  have hf_eq : f = fun z ↦ N z / D z := by
    ext z
    simp [f, N, D, a₁, a₂, b₁, b₂, caratheodoryExtremalThree_apply, sub_eq_add_neg, neg_mul]
  have hD0_ne : D 0 ≠ 0 := by rw [hD0]; exact one_ne_zero
  have hf_an : AnalyticAt ℂ f 0 := by
    rw [hf_eq]
    exact hN_an.div hD_an hD0_ne
  have hprod_ev : (fun z ↦ f z * D z) =ᶠ[𝓝 (0 : ℂ)] N := by
    have hne : ∀ᶠ z in 𝓝 (0 : ℂ), D z ≠ 0 :=
      hD_an.continuousAt.eventually_ne hD0_ne
    filter_upwards [hne] with z hz
    rw [hf_eq, div_mul_cancel₀ _ hz]
  have hf_cd : ∀ n : ℕ, ContDiffAt ℂ n f 0 := fun n ↦ hf_an.contDiffAt.of_le le_top
  have hD_cd : ∀ n : ℕ, ContDiffAt ℂ n D 0 := fun n ↦ hD_an.contDiffAt.of_le le_top
  have hf0 : f 0 = 1 := caratheodoryExtremalThree_zero t₁ t₂ t₃
  have hmul1 := deriv_mul_eq_of_eventuallyEq (hf_cd 1) (hD_cd 1) hprod_ev
  have hc1 : deriv f 0 = 2 * t₁ := by
    rw [hD0, hf0, hD1, hN1] at hmul1
    dsimp only [a₁, b₁] at hmul1
    linear_combination hmul1
  have hmul2 := iteratedDeriv_two_mul_eq_of_eventuallyEq (hf_cd 2) (hD_cd 2) hprod_ev
  have hconj1 : t₁ * starRingEnd ℂ t₁ = ((‖t₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, conj_mul', ofReal_pow]
  have hconj2 : t₂ * starRingEnd ℂ t₂ = ((‖t₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, conj_mul', ofReal_pow]
  have hcast1 : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 1 - ((‖t₁‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hcast2 : ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) = 1 - ((‖t₂‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hc2 : iteratedDeriv 2 f 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
    rw [hD0, hf0, hc1, hD1, hD2, hN2] at hmul2
    rw [hcast1, ← hconj1]
    dsimp only [a₂, b₁, b₂] at hmul2
    linear_combination hmul2 / 2
  have hf2_eq : iteratedDeriv 2 f 0 = 4 * t₁ ^ 2 + 4 * (1 - t₁ * starRingEnd ℂ t₁) * t₂ := by
    rw [show iteratedDeriv 2 f 0 = 2 * (iteratedDeriv 2 f 0 / 2) by ring, hc2, hcast1, ← hconj1]
    ring
  have hmul3 := iteratedDeriv_three_mul_eq_of_eventuallyEq (hf_cd 3) (hD_cd 3) hprod_ev
  refine ⟨hc1, hc2, ?_⟩
  rw [hD0, hf0, hc1, hf2_eq, hD1, hD2, hD3, hN3] at hmul3
  rw [hcast1, hcast2, ← hconj1, ← hconj2]
  dsimp only [b₁, b₂] at hmul3
  linear_combination hmul3 / 6

/-- First Taylor coefficient at `0` of `Complex.caratheodoryExtremalThree t₁ t₂ t₃`. -/
theorem deriv_caratheodoryExtremalThree_zero (t₁ t₂ t₃ : ℂ) :
    deriv (caratheodoryExtremalThree t₁ t₂ t₃) 0 = 2 * t₁ :=
  (deriv_iteratedDeriv_two_three_caratheodoryExtremalThree t₁ t₂ t₃).1

/-- Second Taylor coefficient at `0` of `Complex.caratheodoryExtremalThree t₁ t₂ t₃`. -/
theorem iteratedDeriv_two_caratheodoryExtremalThree_zero_div_two (t₁ t₂ t₃ : ℂ) :
    iteratedDeriv 2 (caratheodoryExtremalThree t₁ t₂ t₃) 0 / 2 =
      2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ :=
  (deriv_iteratedDeriv_two_three_caratheodoryExtremalThree t₁ t₂ t₃).2.1

/-- Third Taylor coefficient at `0` of `Complex.caratheodoryExtremalThree t₁ t₂ t₃`. -/
theorem iteratedDeriv_three_caratheodoryExtremalThree_zero_div_six (t₁ t₂ t₃ : ℂ) :
    iteratedDeriv 3 (caratheodoryExtremalThree t₁ t₂ t₃) 0 / 6 =
      2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ :=
  (deriv_iteratedDeriv_two_three_caratheodoryExtremalThree t₁ t₂ t₃).2.2

end ExtremalThree

/-! ### Rotational scaling and normalization `c₁ ∈ [0, 2]` -/

section RotationalNormalization

/-- Third Taylor coefficient of a scaled or rotated normalized Carathéodory function
`z ↦ p (u * z)` at `0`. -/
theorem IsNormalizedCaratheodory.iteratedDeriv_three_comp_mul_zero_div_six {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (u : ℂ) :
    iteratedDeriv 3 (fun z ↦ p (u * z)) 0 / 6 = u ^ 3 * (iteratedDeriv 3 p 0 / 6) := by
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), u * z ∈ ball (0 : ℂ) 1 := by
    have hcont : ContinuousAt (fun z : ℂ ↦ u * z) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    exact hcont.eventually (isOpen_ball.mem_nhds (by simp))
  have h1 : deriv (fun z ↦ p (u * z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv p (u * z) * u := by
    filter_upwards [hmem] with z hz
    have hpd : HasDerivAt p (deriv p (u * z)) (u * z) :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id z).const_mul u
    exact (hpd.comp z hlin).deriv
  have h2 : deriv (deriv (fun z ↦ p (u * z))) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ iteratedDeriv 2 p (u * z) * u ^ 2 := by
    filter_upwards [hmem, h1.eventuallyEq_nhds] with z hz hev
    have hp2 : HasDerivAt (deriv p) (iteratedDeriv 2 p (u * z)) (u * z) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hp_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id z).const_mul u
    have hEq := hev.deriv_eq.trans ((hp2.comp z hlin).mul_const u).deriv
    rw [hEq]
    ring
  have hp3 : HasDerivAt (iteratedDeriv 2 p) (iteratedDeriv 3 p (u * 0)) (u * 0) := by
    rw [mul_zero, show iteratedDeriv 3 p = deriv (iteratedDeriv 2 p) from iteratedDeriv_succ,
      show iteratedDeriv 2 p = deriv (deriv p) by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (((hp_diff.deriv isOpen_ball).deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hlin0 : HasDerivAt (fun z : ℂ ↦ u * z) u 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
  have h3 := ((hp3.comp 0 hlin0).mul_const (u ^ 2)).deriv
  change deriv (fun z ↦ iteratedDeriv 2 p (u * z) * u ^ 2) 0 =
    iteratedDeriv 3 p (u * 0) * u * u ^ 2 at h3
  rw [mul_zero] at h3
  rw [show iteratedDeriv 3 (fun z ↦ p (u * z)) 0 =
      deriv (deriv (deriv (fun z ↦ p (u * z)))) 0 by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero], h2.deriv_eq, h3]
  ring

/-- Rotational normalization to `c₁ ∈ [0, 2]`: for every `p ∈ IsNormalizedCaratheodory`, there
exists a unit-modulus rotation `u : ℂ` (`‖u‖ = 1`) such that `q := fun z ↦ p (u * z)` lies in
`IsNormalizedCaratheodory` with `0 ≤ (deriv q 0).re` and `(deriv q 0).im = 0`. -/
theorem IsNormalizedCaratheodory.exists_rotation_deriv_zero_nonneg {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ IsNormalizedCaratheodory (fun z ↦ p (u * z)) ∧
      0 ≤ (deriv (fun z ↦ p (u * z)) 0).re ∧ (deriv (fun z ↦ p (u * z)) 0).im = 0 := by
  by_cases h0 : deriv p 0 = 0
  · refine ⟨1, norm_one, hp.comp_mul norm_one.le, ?_, ?_⟩ <;>
      simp [h0]
  · let r : ℝ := ‖deriv p 0‖
    have hr_pos : 0 < r := norm_pos_iff.mpr h0
    let u : ℂ := starRingEnd ℂ (deriv p 0) / (r : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u, r]
      rw [norm_div, Complex.norm_conj, norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self hr_pos.ne']
    have hder : deriv (fun z ↦ p (u * z)) 0 = (r : ℂ) := by
      rw [hp.deriv_comp_mul_zero u]
      dsimp only [u, r]
      rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ (deriv p 0)) (deriv p 0), mul_conj', sq,
        mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hr_pos.ne')]
    refine ⟨u, hu_norm, hp.comp_mul hu_norm.le, ?_, ?_⟩ <;>
      simp [hder, hr_pos.le]

end RotationalNormalization

/-! ### Third-order Carathéodory coefficient parameterization and extremal uniqueness -/

section ParameterizationAndUniquenessThree

private lemma analyticAt_ball_zero {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) :
    AnalyticAt ℂ F 0 :=
  hF.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

private lemma taylorCoeff_id_mul {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (k : ℕ) :
    iteratedDeriv (k + 1) (fun z ↦ z * ψ z) 0 / ((k + 1).factorial : ℂ) =
      iteratedDeriv k ψ 0 / (k.factorial : ℂ) := by
  have hm := iteratedDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := ψ)
    (analyticAt_id.contDiffAt.of_le le_top) (hψ.contDiffAt.of_le le_top)
    (x := (0 : ℂ)) (n := k + 1)
  have hsum :
      ∑ i ∈ Finset.range (k + 1 + 1),
          ((k + 1).choose i : ℂ) * iteratedDeriv i (fun w : ℂ ↦ w) 0 *
            iteratedDeriv (k + 1 - i) ψ 0 =
        ((k + 1 : ℕ) : ℂ) * iteratedDeriv k ψ 0 := by
    calc ∑ i ∈ Finset.range (k + 1 + 1),
            ((k + 1).choose i : ℂ) * iteratedDeriv i (fun w : ℂ ↦ w) 0 *
              iteratedDeriv (k + 1 - i) ψ 0
        = ∑ i ∈ Finset.range (k + 1 + 1),
            if i = 1 then ((k + 1 : ℕ) : ℂ) * iteratedDeriv k ψ 0 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedDeriv_fun_id_zero]
          split_ifs with hi
          · subst hi
            simp [Nat.choose_one_right]
          · simp
      _ = ((k + 1 : ℕ) : ℂ) * iteratedDeriv k ψ 0 := by
          rw [Finset.sum_ite_eq']
          exact ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim
  rw [hm, hsum, Nat.factorial_succ, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))

private lemma cayleySchwarzMap_coeff_one_two_three {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    IsSchwarzMap (cayleySchwarzMap p) ∧
      deriv p 0 = 2 * deriv (cayleySchwarzMap p) 0 ∧
      iteratedDeriv 2 p 0 / 2 =
        2 * (deriv (cayleySchwarzMap p) 0) ^ 2 +
          2 * (iteratedDeriv 2 (cayleySchwarzMap p) 0 / 2) ∧
      iteratedDeriv 3 p 0 / 6 =
        2 * (deriv (cayleySchwarzMap p) 0) ^ 3 +
          4 * deriv (cayleySchwarzMap p) 0 * (iteratedDeriv 2 (cayleySchwarzMap p) 0 / 2) +
          2 * (iteratedDeriv 3 (cayleySchwarzMap p) 0 / 6) := by
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  let ω : ℂ → ℂ := cayleySchwarzMap p
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hp_cd : ∀ n : ℕ, ContDiffAt ℂ n p 0 :=
    fun n ↦ (analyticAt_ball_zero hp_diff).contDiffAt.of_le le_top
  have h1ω_cd : ∀ n : ℕ, ContDiffAt ℂ n (fun z ↦ 1 - ω z) 0 :=
    fun n ↦ (analyticAt_const.sub (analyticAt_ball_zero hω_diff)).contDiffAt.of_le le_top
  have hrel : (fun z ↦ p z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    rw [hp_eq z hz, div_mul_cancel₀ _ h1ω]
  have hid_eq : ∀ m : ℕ,
      iteratedDeriv (m + 1) (fun z ↦ 1 + ω z) 0 = iteratedDeriv (m + 1) ω 0 := fun m ↦ by
    have hd : deriv (fun z ↦ 1 + ω z) =ᶠ[𝓝 (0 : ℂ)] deriv ω :=
      Filter.Eventually.of_forall fun z ↦ deriv_const_add 1
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hd.iteratedDeriv_eq]
  have hsub_eq : ∀ m : ℕ,
      iteratedDeriv (m + 1) (fun z ↦ 1 - ω z) 0 = -iteratedDeriv (m + 1) ω 0 := fun m ↦ by
    have hd : deriv (fun z ↦ 1 - ω z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ -deriv ω z :=
      Filter.Eventually.of_forall fun z ↦ deriv_const_sub 1
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hd.iteratedDeriv_eq, iteratedDeriv_fun_neg]
  have hω0' : ω 0 = 0 := hω0
  have hm1 := deriv_mul_eq_of_eventuallyEq (hp_cd 1) (h1ω_cd 1) hrel
  have hd_sub0 : deriv (fun z ↦ 1 - ω z) 0 = -deriv ω 0 := by
    simp [← iteratedDeriv_one, hsub_eq 0]
  have hd_add0 : deriv (fun z ↦ 1 + ω z) 0 = deriv ω 0 := by
    simp [← iteratedDeriv_one, hid_eq 0]
  rw [hω0', sub_zero, mul_one, hp0, one_mul, hd_sub0, hd_add0] at hm1
  have hc1 : deriv p 0 = 2 * deriv ω 0 := by linear_combination hm1
  have hm2 := iteratedDeriv_two_mul_eq_of_eventuallyEq (hp_cd 2) (h1ω_cd 2) hrel
  rw [hω0', sub_zero, mul_one, hp0, one_mul, hd_sub0, hsub_eq 1, hid_eq 1, hc1] at hm2
  have hc2 : iteratedDeriv 2 p 0 / 2 = 2 * (deriv ω 0) ^ 2 + 2 * (iteratedDeriv 2 ω 0 / 2) := by
    linear_combination hm2 / 2
  have hm3 := iteratedDeriv_three_mul_eq_of_eventuallyEq (hp_cd 3) (h1ω_cd 3) hrel
  rw [hω0', sub_zero, mul_one, hp0, one_mul, hd_sub0, hsub_eq 1, hsub_eq 2, hid_eq 2] at hm3
  have hc3 : iteratedDeriv 3 p 0 / 6 =
      2 * (deriv ω 0) ^ 3 + 4 * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        2 * (iteratedDeriv 3 ω 0 / 6) := by
    have hp1' : deriv p 0 = 2 * deriv ω 0 := hc1
    have hp2' : iteratedDeriv 2 p 0 = 2 * (2 * (deriv ω 0) ^ 2 + 2 * (iteratedDeriv 2 ω 0 / 2)) :=
      by linear_combination 2 * hc2
    rw [hp1', hp2'] at hm3
    linear_combination hm3 / 6
  exact ⟨hω, hc1, hc2, hc3⟩

private lemma isSchwarzMap_dslope_and_moebius_coeffs {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (ht₁ : ‖deriv ω 0‖ < 1) :
    let t₁ := deriv ω 0
    let ψ := dslope ω 0
    let g := fun z ↦ (ψ z - t₁) / (1 - starRingEnd ℂ t₁ * ψ z)
    MapsTo ψ (ball 0 1) (ball 0 1) ∧ IsSchwarzMap g ∧
      deriv g 0 = (iteratedDeriv 2 ω 0 / 2) / ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) ∧
      iteratedDeriv 3 ω 0 / 6 =
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) -
          ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * (deriv g 0) ^ 2 := by
  intro t₁ ψ g
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hψ0 : ψ 0 = t₁ := dslope_same ω 0
  have hω_eq : ∀ z : ℂ, ω z = z * ψ z := fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  have hψ_an : AnalyticAt ℂ ψ 0 := analyticAt_ball_zero hψ_diff
  have hω2_eq : iteratedDeriv 2 ω 0 / 2 = deriv ψ 0 := by
    have ht := taylorCoeff_id_mul hψ_an 1
    simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, iteratedDeriv_one, ← hω_eq] at ht
    simpa [Nat.reduceMul, Nat.cast_ofNat] using ht
  have hω3_eq : iteratedDeriv 3 ω 0 / 6 = iteratedDeriv 2 ψ 0 / 2 := by
    have ht := taylorCoeff_id_mul hψ_an 2
    simp only [← hω_eq] at ht
    norm_num [Nat.factorial] at ht
    exact ht
  have hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
    have hismax : IsMaxOn (norm ∘ ψ) (ball 0 1) z := fun w hw ↦ by
      simp only [Function.comp_apply, hmax]
      exact hω.norm_dslope_le_one hw
    have hconst : EqOn ψ (Function.const ℂ (ψ z)) (ball 0 1) :=
      eq_const_of_exists_max hψ_diff hz hismax
    have h0 : ‖ψ 0‖ = 1 := by rw [hconst (mem_ball_self one_pos)]; exact hmax
    rw [hψ0] at h0
    linarith
  have hg : IsSchwarzMap g := isSchwarzMap_iff.mpr
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ht₁).comp hψ_diff hψ_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ht₁).comp hψ_maps, by
        simp [g, hψ0]⟩
  have hg_an : AnalyticAt ℂ g 0 := analyticAt_ball_zero hg.differentiableOn
  have hg0 : g 0 = 0 := hg.map_zero
  have h1t₁_eq : 1 - starRingEnd ℂ t₁ * t₁ = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [conj_mul', ofReal_sub, ofReal_one, ofReal_pow]
  have hrel : (fun z ↦ g z * (1 - starRingEnd ℂ t₁ * ψ z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ψ z - t₁ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hlt : ‖ψ z‖ ≤ 1 := (mem_ball_zero_iff.mp (hψ_maps hz)).le
    have hden : 1 - starRingEnd ℂ t₁ * ψ z ≠ 0 := by
      have hne := one_add_conj_mul_ne_zero_of_lt_one ht₁ (b := -ψ z) (by simpa using hlt)
      simpa [mul_neg, sub_eq_add_neg] using hne
    dsimp only [g]
    exact div_mul_cancel₀ _ hden
  have hden_cd : ∀ n : ℕ, ContDiffAt ℂ n (fun z ↦ 1 - starRingEnd ℂ t₁ * ψ z) 0 := fun n ↦
    (analyticAt_const.sub (analyticAt_const.mul hψ_an)).contDiffAt.of_le le_top
  have hg_cd : ∀ n : ℕ, ContDiffAt ℂ n g 0 := fun n ↦ hg_an.contDiffAt.of_le le_top
  have hsub_d2 : iteratedDeriv 2 (fun z ↦ ψ z - t₁) 0 = iteratedDeriv 2 ψ 0 := by
    have hev : (fun z ↦ deriv (fun w ↦ ψ w - t₁) z) =ᶠ[𝓝 (0 : ℂ)] deriv ψ :=
      Filter.Eventually.of_forall fun z ↦ deriv_sub_const t₁
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one]
  have hden_d1 : deriv (fun z ↦ 1 - starRingEnd ℂ t₁ * ψ z) 0 =
      -(starRingEnd ℂ t₁ * deriv ψ 0) := by
    rw [deriv_const_sub, deriv_const_mul _ hψ_an.differentiableAt]
  have hm1 := deriv_mul_eq_of_eventuallyEq (hg_cd 1) (hden_cd 1) hrel
  rw [deriv_sub_const, hψ0, hg0, zero_mul, add_zero, h1t₁_eq] at hm1
  have h1t₁_pos : 0 < 1 - ‖t₁‖ ^ 2 := by nlinarith [norm_nonneg t₁]
  have h1t₁_ne : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1t₁_pos.ne'
  have hg1 : deriv g 0 = (iteratedDeriv 2 ω 0 / 2) / ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [hω2_eq, ← hm1, mul_div_cancel_right₀ _ h1t₁_ne]
  have hm2 := iteratedDeriv_two_mul_eq_of_eventuallyEq (hg_cd 2) (hden_cd 2) hrel
  rw [hsub_d2, hψ0, hg0, zero_mul, add_zero, h1t₁_eq, hden_d1, ← hm1] at hm2
  refine ⟨hψ_maps, hg, hg1, ?_⟩
  rw [hω3_eq]
  linear_combination -hm2 / 2

private lemma isSchwarzMap_eqOn_mul_of_norm_deriv_zero_eq_one' {ω : ℂ → ℂ}
    (hω : IsSchwarzMap ω) (hnorm : ‖deriv ω 0‖ = 1) :
    EqOn ω (fun z ↦ deriv ω 0 * z) (ball 0 1) := by
  have hψ_diff : DifferentiableOn ℂ (dslope ω 0) (ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hψ0 : dslope ω 0 0 = deriv ω 0 := dslope_same ω 0
  have hismax : IsMaxOn (norm ∘ dslope ω 0) (ball 0 1) 0 := fun z hz ↦ by
    simp only [Function.comp_apply, hψ0, hnorm]
    exact hω.norm_dslope_le_one hz
  have hconst : EqOn (dslope ω 0) (Function.const ℂ (dslope ω 0 0)) (ball 0 1) :=
    eq_const_of_exists_max hψ_diff (mem_ball_self one_pos) hismax
  intro z hz
  have hsub := sub_smul_dslope ω 0 z
  rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at hsub
  rw [← hsub, hconst hz, Function.const_apply, hψ0, mul_comm]

/-- **Third-order Carathéodory coefficient parameterization with `c₁ ≥ 0`.**
If `p ∈ IsNormalizedCaratheodory` satisfies `0 ≤ (deriv p 0).re` and `(deriv p 0).im = 0`, then
there exist `τ₁ ∈ [0, 1]` and `t₂, t₃ : ℂ` with `‖t₂‖ ≤ 1`, `‖t₃‖ ≤ 1` satisfying the
Libera–Złotkiewicz coefficient formulas. -/
theorem IsNormalizedCaratheodory.exists_coeff_one_two_three_repr_of_nonneg {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (hre : 0 ≤ (deriv p 0).re) (him : (deriv p 0).im = 0) :
    ∃ (τ₁ : ℝ) (t₂ t₃ : ℂ), τ₁ ∈ Icc (0 : ℝ) 1 ∧ ‖t₂‖ ≤ 1 ∧ ‖t₃‖ ≤ 1 ∧
      deriv p 0 = 2 * (τ₁ : ℂ) ∧
      iteratedDeriv 2 p 0 / 2 = 2 * (τ₁ : ℂ) ^ 2 + 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * t₂ ∧
      iteratedDeriv 3 p 0 / 6 =
        2 * (τ₁ : ℂ) ^ 3 + 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * t₂ -
          2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * t₂ ^ 2 +
          2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ := by
  obtain ⟨t₁, t₂, t₃, ht₁_le, ht₂_le, ht₃_le, hc1, hc2, hc3⟩ := hp.exists_coeff_one_two_three_repr
  have ht₁_im : t₁.im = 0 := by
    have h := congrArg im hc1
    simp only [him, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero] at h
    linarith
  have ht₁_re_nonneg : 0 ≤ t₁.re := by
    have h := congrArg re hc1
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at h
    linarith
  have ht₁_eq : t₁ = (t₁.re : ℂ) := Complex.ext rfl ht₁_im
  have hnorm_t₁ : ‖t₁‖ = t₁.re := by
    nth_rw 1 [ht₁_eq]
    rw [norm_real, Real.norm_of_nonneg ht₁_re_nonneg]
  have ht₁_mem : t₁.re ∈ Icc (0 : ℝ) 1 := ⟨ht₁_re_nonneg, hnorm_t₁ ▸ ht₁_le⟩
  have hconj : starRingEnd ℂ (t₁.re : ℂ) = (t₁.re : ℂ) := conj_ofReal _
  rw [hnorm_t₁] at hc2 hc3
  nth_rw 1 [ht₁_eq] at hc1
  rw [ht₁_eq] at hc2 hc3
  rw [hconj] at hc3
  exact ⟨t₁.re, t₂, t₃, ht₁_mem, ht₂_le, ht₃_le, hc1, hc2, hc3⟩

/-- **Third-order extremal uniqueness for $\mathcal{P}$.** If `p ∈ IsNormalizedCaratheodory` has
first three Taylor coefficients matching `t₁, t₂, t₃ : ℂ` with `‖t₁‖ < 1`, `‖t₂‖ < 1`, and
`‖t₃‖ = 1`, then `p` agrees on `Metric.ball (0 : ℂ) 1` with `caratheodoryExtremalThree t₁ t₂ t₃`.
-/
theorem IsNormalizedCaratheodory.eqOn_caratheodoryExtremalThree_of_coeff {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {t₁ t₂ t₃ : ℂ} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1)
    (ht₃ : ‖t₃‖ = 1) (hp₁ : deriv p 0 = 2 * t₁)
    (hp₂ : iteratedDeriv 2 p 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂)
    (hp₃ : iteratedDeriv 3 p 0 / 6 =
      2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃) :
    EqOn p (caratheodoryExtremalThree t₁ t₂ t₃) (ball 0 1) := by
  obtain ⟨hω, hc1, hc2, hc3⟩ := cayleySchwarzMap_coeff_one_two_three hp
  set ω : ℂ → ℂ := cayleySchwarzMap p
  have hdω : deriv ω 0 = t₁ := by linear_combination -(hp₁.symm.trans hc1) / 2
  have h1t₁_ne : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by nlinarith [norm_nonneg t₁])
  have hω2 : iteratedDeriv 2 ω 0 / 2 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
    have heq : 2 * (iteratedDeriv 2 ω 0 / 2) = 2 * (((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂) := by
      have h := hp₂.symm.trans hc2
      rw [hdω] at h
      linear_combination -h
    linear_combination heq / 2
  have hω_lt : ‖deriv ω 0‖ < 1 := by rwa [hdω]
  obtain ⟨hψ_maps, hg, hg1, hω3⟩ := isSchwarzMap_dslope_and_moebius_coeffs hω hω_lt
  let g : ℂ → ℂ := fun z ↦ (dslope ω 0 z - t₁) / (1 - starRingEnd ℂ t₁ * dslope ω 0 z)
  have hg' : IsSchwarzMap g := by
    rw [hdω] at hg
    exact hg
  have hdg : deriv g 0 = t₂ := by
    rw [hdω] at hg1
    change deriv g 0 = (iteratedDeriv 2 ω 0 / 2) / ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) at hg1
    rw [hg1, hω2, mul_div_cancel_left₀ _ h1t₁_ne]
  have h1t₂_ne : ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by nlinarith [norm_nonneg t₂])
  have hg2 : iteratedDeriv 2 g 0 / 2 = ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ := by
    have hω3' : iteratedDeriv 3 ω 0 / 6 =
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) -
          ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 := by
      rw [hdω] at hω3
      change iteratedDeriv 3 ω 0 / 6 =
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) -
          ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * (deriv g 0) ^ 2 at hω3
      rwa [hdg] at hω3
    have heq : 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) =
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃) := by
      have h := hp₃.symm.trans hc3
      rw [hdω, hω2, hω3'] at h
      linear_combination -h
    have heq' : (2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ)) * (iteratedDeriv 2 g 0 / 2) =
        (2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ)) * (((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃) := by
      linear_combination heq
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero h1t₁_ne) heq'
  have hg_lt : ‖deriv g 0‖ < 1 := by rwa [hdg]
  obtain ⟨hh_maps, hk, hk1, _⟩ := isSchwarzMap_dslope_and_moebius_coeffs hg' hg_lt
  let k : ℂ → ℂ := fun z ↦ (dslope g 0 z - t₂) / (1 - starRingEnd ℂ t₂ * dslope g 0 z)
  have hk' : IsSchwarzMap k := by
    rw [hdg] at hk
    exact hk
  have hdk : deriv k 0 = t₃ := by
    rw [hdg] at hk1
    change deriv k 0 = (iteratedDeriv 2 g 0 / 2) / ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) at hk1
    rw [hk1, hg2, mul_div_cancel_left₀ _ h1t₂_ne]
  have hk_eq : EqOn k (fun z ↦ t₃ * z) (ball 0 1) := by
    simpa [hdk] using isSchwarzMap_eqOn_mul_of_norm_deriv_zero_eq_one' hk' (by rwa [hdk])
  have hψ_maps' : MapsTo (dslope ω 0) (ball 0 1) (ball 0 1) := hψ_maps
  have hh_maps' : MapsTo (dslope g 0) (ball 0 1) (ball 0 1) := hh_maps
  have hω_dslope : ∀ z : ℂ, ω z = z * dslope ω 0 z := fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  have hg_dslope : ∀ z : ℂ, g z = z * dslope g 0 z := fun z ↦ by
    have h := sub_smul_dslope g 0 z
    rw [sub_zero, smul_eq_mul, hg'.map_zero, sub_zero] at h
    exact h.symm
  have hp_rep := hp.cayleySchwarzMap_spec.2.2.2
  intro z hz
  have hinv₂ := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ht₂ (hh_maps' hz)
  have hh_z : dslope g 0 z = (t₂ + t₃ * z) / (1 + starRingEnd ℂ t₂ * t₃ * z) := by
    have hkz : (dslope g 0 z - t₂) / (1 - starRingEnd ℂ t₂ * dslope g 0 z) = t₃ * z := hk_eq hz
    dsimp only at hinv₂
    rw [hkz] at hinv₂
    simpa only [sub_neg_eq_add, map_neg, neg_mul, add_comm (t₃ * z) t₂, mul_assoc] using hinv₂.symm
  have hinv₁ := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ht₁ (hψ_maps' hz)
  have hψ_z : dslope ω 0 z = (t₁ + z * dslope g 0 z) /
      (1 + starRingEnd ℂ t₁ * (z * dslope g 0 z)) := by
    have hgz : (dslope ω 0 z - t₁) / (1 - starRingEnd ℂ t₁ * dslope ω 0 z) = g z := rfl
    rw [hg_dslope z] at hgz
    dsimp only at hinv₁
    rw [hgz] at hinv₁
    simpa only [sub_neg_eq_add, map_neg, neg_mul, add_comm (z * dslope g 0 z) t₁] using hinv₁.symm
  have hD₂ : 1 + starRingEnd ℂ t₂ * t₃ * z ≠ 0 := by
    have hlt : ‖t₃ * z‖ ≤ 1 := by
      rw [norm_mul, ht₃, one_mul]
      exact (mem_ball_zero_iff.mp hz).le
    simpa only [mul_assoc] using one_add_conj_mul_ne_zero_of_lt_one ht₂ hlt
  have hD₁ : 1 + starRingEnd ℂ t₁ * (z * ((t₂ + t₃ * z) / (1 + starRingEnd ℂ t₂ * t₃ * z))) ≠
      0 := by
    have hgz_lt : ‖g z‖ ≤ 1 := (mem_ball_zero_iff.mp (hg'.mapsTo hz)).le
    have hne := one_add_conj_mul_ne_zero_of_lt_one ht₁ hgz_lt
    rwa [hg_dslope z, hh_z] at hne
  rw [hp_rep z hz, show cayleySchwarzMap p z = ω z from rfl, hω_dslope z, hψ_z, hh_z]
  exact one_add_div_one_sub_eq_caratheodoryExtremalThree hD₂ hD₁

end ParameterizationAndUniquenessThree

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness: `caratheodoryExtremalThree 0 0 1` (`z ↦ (1 + z^3)/(1 - z^3)`)
belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalThree_zero_zero_one :
    IsNormalizedCaratheodory (caratheodoryExtremalThree 0 0 1) :=
  isNormalizedCaratheodory_caratheodoryExtremalThree (by simp) (by simp) (by simp)

/-- Sharpness obstruction: no normalized Carathéodory function satisfies `c₁ = 2`, `c₂ = 0`, and
`c₃ = 1` simultaneously (indeed `c₁ = 2` forces `c₂ = 2`, `c₃ = 2`). -/
theorem not_exists_isNormalizedCaratheodory_coeff_two_zero_three_one :
    ¬ ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      deriv p 0 = 2 ∧ iteratedDeriv 2 p 0 / 2 = 0 ∧ iteratedDeriv 3 p 0 / 6 = 1 := by
  rintro ⟨p, hp, hp₁, _, hp₃⟩
  obtain ⟨t₁, t₂, t₃, _, _, _, hc1, _, hc3⟩ := hp.exists_coeff_one_two_three_repr
  have ht₁ : t₁ = 1 := by linear_combination -(hp₁.symm.trans hc1) / 2
  rw [ht₁] at hc3
  simp only [one_pow, norm_one, sub_self, ofReal_zero, zero_mul, mul_zero, add_zero, sub_zero,
    mul_one] at hc3
  have h12 : (1 : ℂ) = 2 := hp₃.symm.trans hc3
  norm_num at h12

end Witnesses

end Complex
