module

public import TauCeti.Analysis.Complex.Herglotz.Basic
public import TauCeti.Analysis.Complex.Herglotz.WeakConvergence

import PaperLib.Analysis.Bochner.CaratheodoryToeplitz
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Carathéodory Functions of Nonnegative Real Part and Toeplitz Positivity

Holomorphic functions on `Metric.ball (0 : ℂ) 1` with nonnegative real part connect disc function
theory to positive Borel measures on `Circle` via the Herglotz integral representation, expressing
Taylor coefficients as doubled circle moments and yielding Carathéodory's sharp coefficient bound,
Harnack–Riesz growth and derivative estimates, and Carathéodory–Toeplitz Hermitian positivity.

## Main declarations

- `Complex.IsCaratheodoryOnDisc`, `Complex.IsNormalizedCaratheodory`,
  `Complex.cayleyCaratheodoryKernel`, `Complex.caratheodoryToeplitzMatrix`: Carathéodory classes,
  extremal kernel `p_0(z) = (1 + z) / (1 - z)`, and `(N + 1) × (N + 1)` Toeplitz matrix `T_N(c)`.
- `Complex.IsCaratheodoryOnDisc.re_pos_or_eq_im_mul_I`, `Complex.IsNormalizedCaratheodory.inv`,
  `Complex.isNormalizedCaratheodory_iff_exists_schwarz`, `Complex.hasSum_herglotzTransform`,
  `Complex.re_zero_and_taylorCoeff_eq_of_eq_herglotzTransform_add`: cone laws, strict positivity
  dichotomy, Cayley–Schwarz equivalence, and Herglotz circle-moment Taylor expansion.
- `Complex.IsCaratheodoryOnDisc.norm_iteratedDeriv_zero_div_factorial_le`,
  `Complex.IsCaratheodoryOnDisc.re_zero_mul_one_sub_div_one_add_le_re`,
  `Complex.IsCaratheodoryOnDisc.re_le_re_zero_mul_one_add_div_one_sub`,
  `Complex.IsCaratheodoryOnDisc.norm_deriv_le_two_mul_re_div_one_sub_norm_sq`,
  `Complex.IsCaratheodoryOnDisc.two_mul_re_div_one_sub_norm_sq_le`,
  `Complex.IsCaratheodoryOnDisc.norm_le_re_zero_mul_one_add_div_one_sub`: Carathéodory's sharp
  coefficient inequality and Harnack–Riesz growth, derivative, and modulus bounds.
- `Complex.isHermitian_caratheodoryToeplitzMatrix`,
  `Complex.sum_caratheodoryToeplitzMatrix_eq_integral`,
  `Complex.IsCaratheodoryOnDisc.posSemidef_caratheodoryToeplitzMatrix`,
  `Complex.not_posSemidef_caratheodoryToeplitzMatrix_one_of_re_lt_zero_or_lt_norm`,
  `Complex.not_isCaratheodoryOnDisc_one_add_three_mul`,
  `Complex.not_posSemidef_caratheodoryToeplitzMatrix_one_three`: Hermitian positive
  semidefiniteness, integral quadratic form identity, and `N = 1` converse obstructions.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ComplexOrder Matrix ENNReal NNReal

namespace Complex

/-! ### Carathéodory classes, extremal kernel, and Carathéodory–Toeplitz matrices -/

section Defs

/-- A function `F : ℂ → ℂ` belongs to the Carathéodory class on the open unit disc
`Metric.ball (0 : ℂ) 1` if it is complex differentiable on `Metric.ball 0 1` and satisfies
`0 ≤ (F z).re` for every `z ∈ Metric.ball 0 1`. -/
def IsCaratheodoryOnDisc (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (F z).re

/-- Definitional characterization of `Complex.IsCaratheodoryOnDisc`. -/
@[simp, grind =]
theorem isCaratheodoryOnDisc_iff {F : ℂ → ℂ} : IsCaratheodoryOnDisc F ↔
    DifferentiableOn ℂ F (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (F z).re := by
  rw [IsCaratheodoryOnDisc]

/-- A function `F : ℂ → ℂ` belongs to the normalized Carathéodory class `𝒫` if it belongs to the
Carathéodory class on `Metric.ball 0 1` and satisfies `F 0 = 1`. -/
def IsNormalizedCaratheodory (F : ℂ → ℂ) : Prop := IsCaratheodoryOnDisc F ∧ F 0 = 1

/-- Definitional characterization of `Complex.IsNormalizedCaratheodory`. -/
@[simp, grind =]
theorem isNormalizedCaratheodory_iff {F : ℂ → ℂ} : IsNormalizedCaratheodory F ↔
    IsCaratheodoryOnDisc F ∧ F 0 = 1 := by rw [IsNormalizedCaratheodory]

/-- The extremal Cayley–Carathéodory kernel `p_0(z) = (1 + z) / (1 - z)` mapping the open unit disc
conformal-bijectively onto the open right half-plane `{w : ℂ | 0 < w.re}`. -/
noncomputable def cayleyCaratheodoryKernel (z : ℂ) : ℂ := (1 + z) / (1 - z)

/-- Definitional formula for `Complex.cayleyCaratheodoryKernel` as a function `ℂ → ℂ`. -/
theorem cayleyCaratheodoryKernel_def :
    cayleyCaratheodoryKernel = fun z ↦ (1 + z) / (1 - z) := by rfl

/-- Pointwise evaluation formula `cayleyCaratheodoryKernel z = (1 + z) / (1 - z)`. -/
@[simp, grind =]
theorem cayleyCaratheodoryKernel_apply (z : ℂ) :
    cayleyCaratheodoryKernel z = (1 + z) / (1 - z) := by rfl

/-- The extremal Cayley–Carathéodory kernel sends `0` to `1`. -/
theorem cayleyCaratheodoryKernel_zero : cayleyCaratheodoryKernel 0 = 1 := by simp

/-- The `(N + 1) × (N + 1)` Carathéodory–Toeplitz matrix `T_N(c)` associated to a sequence
`c : ℕ → ℂ`, with diagonal entries `2 * (c 0).re`, subdiagonal entries `c (j - k)` for `k < j`,
and superdiagonal entries `conj (c (k - j))` for `j < k`. -/
noncomputable def caratheodoryToeplitzMatrix (c : ℕ → ℂ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun j k : Fin (N + 1) ↦
    if (j : ℕ) = (k : ℕ) then (2 * (c 0).re : ℂ)
    else if (k : ℕ) < (j : ℕ) then c ((j : ℕ) - (k : ℕ))
    else starRingEnd ℂ (c ((k : ℕ) - (j : ℕ)))

/-- Definitional formula for `Complex.caratheodoryToeplitzMatrix`. -/
theorem caratheodoryToeplitzMatrix_def (c : ℕ → ℂ) (N : ℕ) :
    caratheodoryToeplitzMatrix c N = Matrix.of fun j k : Fin (N + 1) ↦
      if (j : ℕ) = (k : ℕ) then (2 * (c 0).re : ℂ)
      else if (k : ℕ) < (j : ℕ) then c ((j : ℕ) - (k : ℕ))
      else starRingEnd ℂ (c ((k : ℕ) - (j : ℕ))) := by rw [caratheodoryToeplitzMatrix]

/-- Diagonal evaluation of `Complex.caratheodoryToeplitzMatrix`: every diagonal entry equals
`2 * (c 0).re`. -/
@[simp]
theorem caratheodoryToeplitzMatrix_diag (c : ℕ → ℂ) (N : ℕ) (j : Fin (N + 1)) :
    caratheodoryToeplitzMatrix c N j j = (2 * (c 0).re : ℂ) := by
  simp [caratheodoryToeplitzMatrix]

/-- Subdiagonal evaluation (`k < j`) of `Complex.caratheodoryToeplitzMatrix`. -/
theorem caratheodoryToeplitzMatrix_of_lt (c : ℕ → ℂ) (N : ℕ) {j k : Fin (N + 1)}
    (h : (k : ℕ) < (j : ℕ)) : caratheodoryToeplitzMatrix c N j k = c ((j : ℕ) - (k : ℕ)) := by
  rw [caratheodoryToeplitzMatrix_def, Matrix.of_apply, ite_eq_right h.ne', ite_eq_left h]

/-- Superdiagonal evaluation (`j < k`) of `Complex.caratheodoryToeplitzMatrix`. -/
theorem caratheodoryToeplitzMatrix_of_gt (c : ℕ → ℂ) (N : ℕ) {j k : Fin (N + 1)}
    (h : (j : ℕ) < (k : ℕ)) :
    caratheodoryToeplitzMatrix c N j k = starRingEnd ℂ (c ((k : ℕ) - (j : ℕ))) := by
  rw [caratheodoryToeplitzMatrix_def, Matrix.of_apply, ite_eq_right h.ne,
    ite_eq_right (not_lt.mpr h.le)]

end Defs

/-! ### Convex cone laws and strict positivity dichotomy -/

section ConeAndPositivity

private lemma re_zero_nonneg_of_disc {F : ℂ → ℂ} (hF : IsCaratheodoryOnDisc F) : 0 ≤ (F 0).re :=
  hF.2 0 (mem_ball_self one_pos)

/-- The Carathéodory class on `Metric.ball 0 1` is closed under pointwise addition. -/
theorem IsCaratheodoryOnDisc.add {F G : ℂ → ℂ} (hF : IsCaratheodoryOnDisc F)
    (hG : IsCaratheodoryOnDisc G) : IsCaratheodoryOnDisc (F + G) :=
  ⟨hF.1.add hG.1, fun z hz ↦ add_nonneg (hF.2 z hz) (hG.2 z hz)⟩

/-- The Carathéodory class on `Metric.ball 0 1` is closed under nonnegative real scaling. -/
theorem IsCaratheodoryOnDisc.real_smul {F : ℂ → ℂ} (hF : IsCaratheodoryOnDisc F) {c : ℝ}
    (hc : 0 ≤ c) : IsCaratheodoryOnDisc (c • F) :=
  ⟨(hF.1.const_smul (c : ℂ)).congr fun _ _ ↦ by simp [Complex.real_smul],
    fun z hz ↦ by simp [mul_nonneg hc (hF.2 z hz)]⟩

/-- The Carathéodory class on `Metric.ball 0 1` is closed under right composition with holomorphic
self-maps of `Metric.ball 0 1`. -/
theorem IsCaratheodoryOnDisc.comp_mapsTo {F φ : ℂ → ℂ} (hF : IsCaratheodoryOnDisc F)
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    IsCaratheodoryOnDisc (F ∘ φ) :=
  ⟨hF.1.comp hφ hmaps, fun z hz ↦ hF.2 (φ z) (hmaps hz)⟩

/-- The normalized Carathéodory class `{F : ℂ → ℂ | IsNormalizedCaratheodory F}` is convex over
`ℝ`. -/
theorem convex_setOf_isNormalizedCaratheodory :
    Convex ℝ {F : ℂ → ℂ | IsNormalizedCaratheodory F} := by
  intro F hF G hG a b ha hb hab
  rw [Set.mem_ofPred_eq] at hF hG ⊢
  refine ⟨(hF.1.real_smul ha).add (hG.1.real_smul hb), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, hF.2, hG.2, Complex.real_smul, mul_one]
  exact_mod_cast hab

/-- **Strict positivity dichotomy for the Carathéodory class.** Every `F` in the Carathéodory class
on `Metric.ball 0 1` either satisfies `0 < (F z).re` at every point of `Metric.ball 0 1` or equals
a purely imaginary constant `b * I` (`b : ℝ`) throughout `Metric.ball 0 1`. -/
theorem IsCaratheodoryOnDisc.re_pos_or_eq_im_mul_I {F : ℂ → ℂ} (hF : IsCaratheodoryOnDisc F) :
    (∀ z ∈ ball (0 : ℂ) 1, 0 < (F z).re) ∨ ∃ b : ℝ, ∀ z ∈ ball (0 : ℂ) 1, F z = b * I := by
  by_cases hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (F z).re
  · exact Or.inl hpos
  · push Not at hpos
    obtain ⟨z₀, hz₀, hle⟩ := hpos
    have hz₀_re : (F z₀).re = 0 := le_antisymm hle (hF.2 z₀ hz₀)
    right
    refine ⟨(F z₀).im, fun z hz ↦ ?_⟩
    set g : ℂ → ℂ := fun w ↦ exp (-F w)
    have hg_max : IsMaxOn (norm ∘ g) (ball 0 1) z₀ := fun w hw ↦ by
      simp only [Function.comp_apply, g, norm_exp, neg_re, hz₀_re, neg_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (hF.2 w hw))
    have hg_const : EqOn g (Function.const ℂ (g z₀)) (ball 0 1) :=
      eq_const_of_exists_max hF.1.neg.cexp hz₀ hg_max
    have hderiv_zero : ∀ w ∈ ball (0 : ℂ) 1, deriv F w = 0 := fun w hw ↦ by
      have hd1 : HasDerivAt g (exp (-F w) * -deriv F w) w :=
        (hF.1.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.neg.cexp
      have hd2 : HasDerivAt g 0 w := (hasDerivAt_const w (g z₀)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hg_const)
      have heq := hd1.unique hd2
      rwa [mul_eq_zero, or_iff_right (exp_ne_zero _), neg_eq_zero] at heq
    have hF_const : F z = F z₀ := isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hF.1 hderiv_zero hz hz₀
    rw [hF_const, ← re_add_im (F z₀), hz₀_re]
    simp

/-- Every normalized Carathéodory function has strictly positive real part throughout
`Metric.ball 0 1`. -/
theorem IsNormalizedCaratheodory.re_pos {F : ℂ → ℂ} (hF : IsNormalizedCaratheodory F) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : 0 < (F z).re := by
  rcases hF.1.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
  · exact hpos z hz
  · have h0 := congrArg re (hb 0 (mem_ball_self one_pos))
    rw [hF.2] at h0; simp at h0

/-- Every normalized Carathéodory function is nowhere vanishing on `Metric.ball 0 1`. -/
theorem IsNormalizedCaratheodory.ne_zero {F : ℂ → ℂ} (hF : IsNormalizedCaratheodory F) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : F z ≠ 0 := fun hzero ↦ by
  have hpos := hF.re_pos hz; rw [hzero, zero_re] at hpos; exact lt_irrefl 0 hpos

/-- The pointwise reciprocal `z ↦ (F z)⁻¹` of a normalized Carathéodory function belongs to the
normalized Carathéodory class. -/
theorem IsNormalizedCaratheodory.inv {F : ℂ → ℂ} (hF : IsNormalizedCaratheodory F) :
    IsNormalizedCaratheodory (fun z ↦ (F z)⁻¹) :=
  ⟨⟨hF.1.1.inv fun _ hz ↦ hF.ne_zero hz,
    fun _ hz ↦ inv_re _ ▸ div_nonneg (hF.re_pos hz).le (normSq_nonneg _)⟩, by simp [hF.2]⟩

end ConeAndPositivity

/-! ### Cayley–Schwarz parameterization and the extremal Cayley–Carathéodory kernel -/

section CayleySchwarz

/-- The explicit Cayley–Schwarz contraction `(F z - 1) / (F z + 1)` associated to `F : ℂ → ℂ`. -/
noncomputable def cayleySchwarzMap (F : ℂ → ℂ) (z : ℂ) : ℂ := (F z - 1) / (F z + 1)

/-- Definitional formula for `Complex.cayleySchwarzMap F` as a function `ℂ → ℂ`. -/
theorem cayleySchwarzMap_def (F : ℂ → ℂ) :
    cayleySchwarzMap F = fun z ↦ (F z - 1) / (F z + 1) := by rfl

/-- Pointwise evaluation formula `cayleySchwarzMap F z = (F z - 1) / (F z + 1)`. -/
@[simp, grind =]
theorem cayleySchwarzMap_apply (F : ℂ → ℂ) (z : ℂ) :
    cayleySchwarzMap F z = (F z - 1) / (F z + 1) := by rfl

/-- Explicit properties of `Complex.cayleySchwarzMap F` for `IsNormalizedCaratheodory F`: it is
holomorphic on `Metric.ball 0 1`, fixes `0`, satisfies `‖ω z‖ ≤ ‖z‖`, and recovers `F` via
`F z = (1 + ω z) / (1 - ω z)`. -/
theorem IsNormalizedCaratheodory.cayleySchwarzMap_spec {F : ℂ → ℂ}
    (hF : IsNormalizedCaratheodory F) :
    DifferentiableOn ℂ (cayleySchwarzMap F) (ball 0 1) ∧ cayleySchwarzMap F 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖cayleySchwarzMap F z‖ ≤ ‖z‖) ∧
      ∀ z ∈ ball (0 : ℂ) 1, F z = (1 + cayleySchwarzMap F z) / (1 - cayleySchwarzMap F z) := by
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, F z + 1 ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg re h0; simp only [add_re, one_re, zero_re] at hre; linarith [hF.re_pos hz]
  have hω_diff : DifferentiableOn ℂ (cayleySchwarzMap F) (ball 0 1) := by
    rw [cayleySchwarzMap_def]
    exact (hF.1.1.sub (differentiableOn_const 1)).div
      (hF.1.1.add (differentiableOn_const 1)) hden_ne
  have hω0 : cayleySchwarzMap F 0 = 0 := by simp [hF.2]
  have hω_lt_one : ∀ z ∈ ball (0 : ℂ) 1, ‖cayleySchwarzMap F z‖ < 1 := fun z hz ↦ by
    rw [cayleySchwarzMap_apply, norm_div, div_lt_one (norm_pos_iff.mpr (hden_ne z hz))]
    have hdiff_sq : ‖F z + 1‖ ^ 2 - ‖F z - 1‖ ^ 2 = 4 * (F z).re := by
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, one_re, add_im, sub_im, one_im]
      ring
    nlinarith [hF.re_pos hz, norm_nonneg (F z - 1), norm_pos_iff.mpr (hden_ne z hz)]
  have hmaps : MapsTo (cayleySchwarzMap F) (ball 0 1) (closedBall 0 1) :=
    fun z hz ↦ mem_closedBall_zero_iff.mpr (hω_lt_one z hz).le
  refine ⟨hω_diff, hω0, fun z hz ↦ norm_le_norm_of_mapsTo_ball hω_diff hmaps hω0
    (mem_ball_zero_iff.mp hz), fun z hz ↦ ?_⟩
  have h1ω := (isUnit_one_sub_of_norm_lt_one (hω_lt_one z hz)).ne_zero
  have hFz1 := hden_ne z hz
  rw [cayleySchwarzMap_apply]; field_simp [hFz1, h1ω]; ring

/-- **Cayley–Schwarz characterization of the normalized Carathéodory class.** A function
`F : ℂ → ℂ` belongs to `IsNormalizedCaratheodory` if and only if there exists a holomorphic map
`ω : ℂ → ℂ` on `Metric.ball 0 1` with `ω 0 = 0` and `‖ω z‖ ≤ ‖z‖` on `Metric.ball 0 1` such that
`F z = (1 + ω z) / (1 - ω z)` for all `z ∈ Metric.ball 0 1`. -/
theorem isNormalizedCaratheodory_iff_exists_schwarz {F : ℂ → ℂ} :
    IsNormalizedCaratheodory F ↔
      ∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω (ball 0 1) ∧ ω 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖ω z‖ ≤ ‖z‖) ∧
        ∀ z ∈ ball (0 : ℂ) 1, F z = (1 + ω z) / (1 - ω z) := by
  refine ⟨fun hF ↦ ⟨cayleySchwarzMap F, hF.cayleySchwarzMap_spec⟩, ?_⟩
  rintro ⟨ω, hω_diff, hω0, hω_norm, hF_eq⟩
  have hω_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖ω z‖ < 1 :=
    fun z hz ↦ (hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)
  have hdiff : DifferentiableOn ℂ F (ball 0 1) :=
    (((differentiableOn_const 1).add hω_diff).div ((differentiableOn_const 1).sub hω_diff)
      fun z hz ↦ (isUnit_one_sub_of_norm_lt_one (hω_lt z hz)).ne_zero).congr fun z hz ↦ hF_eq z hz
  refine ⟨⟨hdiff, fun z hz ↦ ?_⟩, by rw [hF_eq 0 (mem_ball_self one_pos), hω0]; simp⟩
  have hker := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := ω z)) 1
  simp only [Function.comp_apply, poissonKernel_def, herglotzRieszKernel_def, sub_zero, norm_one,
    one_pow] at hker
  rw [hF_eq z hz, ← hker]
  exact div_nonneg (by nlinarith [hω_lt z hz, norm_nonneg (ω z)]) (sq_nonneg _)

/-- The extremal Cayley–Carathéodory kernel `p_0(z) = (1 + z) / (1 - z)` belongs to the normalized
Carathéodory class. -/
theorem isNormalizedCaratheodory_cayleyCaratheodoryKernel :
    IsNormalizedCaratheodory cayleyCaratheodoryKernel :=
  isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨id, differentiableOn_id, rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ cayleyCaratheodoryKernel_apply _⟩

/-- Positive witness: the extremal Cayley–Carathéodory kernel belongs to
`Complex.IsCaratheodoryOnDisc`. -/
theorem isCaratheodoryOnDisc_cayleyCaratheodoryKernel :
    IsCaratheodoryOnDisc cayleyCaratheodoryKernel :=
  isNormalizedCaratheodory_cayleyCaratheodoryKernel.1

/-- Convergent Taylor expansion `p_0(z) = 1 + 2 ∑_{n ≥ 1} z^n` of `cayleyCaratheodoryKernel` on
`Metric.ball 0 1`. -/
theorem hasSum_cayleyCaratheodoryKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else 2) * z ^ n)
      (cayleyCaratheodoryKernel z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hne : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hz1).ne_zero
  have hsub := ((hasSum_geometric_of_norm_lt_one hz1).mul_left (2 : ℂ)).sub
    (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
  have hval : 2 * (1 - z)⁻¹ - 1 = cayleyCaratheodoryKernel z := by
    rw [cayleyCaratheodoryKernel_apply]; field_simp [hne]; ring
  rw [← hval]
  refine hsub.congr_fun fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]; ring
  · simp [hn]

private lemma taylor_coeff_eq_of_hasSum_on_ball {F : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * w ^ n) (F w)) (n : ℕ) :
    iteratedDeriv n F 0 / (n.factorial : ℂ) = a n := by
  have hrad : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num) ?_
    refine (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_summable_norm ?_
    have hw : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    convert (hsum _ hw).summable.norm using 1
    ext k; simp
  have hev : F =ᶠ[𝓝 (0 : ℂ)] FormalMultilinearSeries.ofScalarsSum (E := ℂ) a :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun w hw ↦ by
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact (hsum w hw).tsum_eq.symm
  rw [hev.iteratedDeriv_eq, FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero a hrad n,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Every positive-order Taylor coefficient `p_0^{(n)}(0) / n!` (`1 ≤ n`) of the extremal
Cayley–Carathéodory kernel equals `2`. -/
theorem iteratedDeriv_cayleyCaratheodoryKernel_zero {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n cayleyCaratheodoryKernel 0 / (n.factorial : ℂ) = 2 := by
  rw [taylor_coeff_eq_of_hasSum_on_ball (fun _ hw ↦ hasSum_cayleyCaratheodoryKernel hw) n]
  simp [Nat.one_le_iff_ne_zero.mp hn]

end CayleySchwarz

/-! ### Herglotz moment expansion on the unit circle -/

section HerglotzMoments

/-- **Herglotz moment expansion.** For any finite Borel measure `μ` on `Circle` and any
`w ∈ Metric.ball 0 1`, `μ.herglotzTransform w` expands as the convergent power series
`μ(Circle) + ∑_{n ≥ 1} (2 ∫ conj(ζ)^n dμ(ζ)) w^n`. -/
theorem hasSum_herglotzTransform (μ : Measure Circle) [IsFiniteMeasure μ]
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      (if n = 0 then ((μ.real Set.univ : ℝ) : ℂ)
        else (2 : ℂ) * ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ n ∂μ) * w ^ n)
      (μ.herglotzTransform w) := by
  refine (MeasureTheory.Measure.hasSum_herglotzTransform μ hw).congr_fun fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hfun : (fun ζ : Circle ↦ (ζ : ℂ) ^ (-(n : ℤ))) =
        fun ζ : Circle ↦ (starRingEnd ℂ (ζ : ℂ)) ^ n := funext fun ζ ↦ by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
    rw [hfun]

/-- If `F : ℂ → ℂ` is represented on `Metric.ball 0 1` by
`F w = μ.herglotzTransform w + (F 0).im * I` for a finite Borel measure `μ` on `Circle`, then
`(F 0).re = μ.real Set.univ` and for every `1 ≤ n`,
`iteratedDeriv n F 0 / n! = 2 ∫ conj(ζ)^n dμ(ζ)`. -/
theorem re_zero_and_taylorCoeff_eq_of_eq_herglotzTransform_add {F : ℂ → ℂ}
    (μ : Measure Circle) [IsFiniteMeasure μ]
    (hrep : ∀ w ∈ ball (0 : ℂ) 1, F w = μ.herglotzTransform w + (F 0).im * I) :
    (F 0).re = μ.real Set.univ ∧
      ∀ n : ℕ, 1 ≤ n → iteratedDeriv n F 0 / (n.factorial : ℂ) =
        2 * ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ n ∂μ := by
  have h0_eq : (F 0).re = μ.real Set.univ := by
    simpa [Measure.herglotzTransform_zero] using congrArg re (hrep 0 (mem_ball_self one_pos))
  have hsum_F : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦
      (if n = 0 then F 0 else (2 : ℂ) * ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ n ∂μ) * w ^ n)
      (F w) := fun w hw ↦ by
    have htot := (hasSum_herglotzTransform μ hw).add (hasSum_ite_eq (0 : ℕ) (((F 0).im : ℂ) * I))
    rw [(hrep w hw).symm] at htot
    refine htot.congr_fun fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp only [ite_true, pow_zero, mul_one, ← h0_eq]; exact (re_add_im (F 0)).symm
    · simp [hn]
  refine ⟨h0_eq, fun n hn ↦ ?_⟩
  rw [taylor_coeff_eq_of_hasSum_on_ball hsum_F n]
  simp [Nat.one_le_iff_ne_zero.mp hn]

end HerglotzMoments

/-! ### Carathéodory's sharp coefficient inequality and Harnack–Riesz estimates -/

section BoundsAndDistortion

/-- **Carathéodory's sharp coefficient inequality.** For every `F` in the Carathéodory class on
`Metric.ball 0 1` and every `1 ≤ n`, `‖F^{(n)}(0) / n!‖ ≤ 2 * (F 0).re`. -/
theorem IsCaratheodoryOnDisc.norm_iteratedDeriv_zero_div_factorial_le {F : ℂ → ℂ}
    (hF : IsCaratheodoryOnDisc F) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ ≤ 2 * (F 0).re := by
  obtain ⟨μ, hμ, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hF.1 hF.2
  obtain ⟨h0_eq, hmom⟩ := re_zero_and_taylorCoeff_eq_of_eq_herglotzTransform_add μ hrep
  rw [hmom n hn, h0_eq, norm_mul, norm_ofNat]
  gcongr
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [Circle.norm_coe])

/-- **Carathéodory's sharp coefficient bound on `𝒫`.** Every normalized Carathéodory function `F`
satisfies `‖F^{(n)}(0) / n!‖ ≤ 2` for all `1 ≤ n`. -/
theorem IsNormalizedCaratheodory.norm_iteratedDeriv_zero_div_factorial_le {F : ℂ → ℂ}
    (hF : IsNormalizedCaratheodory F) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ ≤ 2 := by
  simpa [hF.2] using hF.1.norm_iteratedDeriv_zero_div_factorial_le hn

/-- Sharpness of Carathéodory's bound: `cayleyCaratheodoryKernel` belongs to
`IsNormalizedCaratheodory` and attains `‖p_0^{(n)}(0) / n!‖ = 2` for every `1 ≤ n`. -/
theorem norm_iteratedDeriv_cayleyCaratheodoryKernel_zero_div_factorial {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n cayleyCaratheodoryKernel 0 / (n.factorial : ℂ)‖ = 2 := by
  rw [iteratedDeriv_cayleyCaratheodoryKernel_zero hn]; norm_num

private lemma cayley_lower_bound {u : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hr : r < 1) :
    (1 - r) / (1 + r) ≤ ((1 + u) / (1 - u)).re := by
  have h1 : (1 - ‖u‖) / (1 + ‖u‖) ≤ ((1 + u) / (1 - u)).re := by
    simpa using le_re_herglotzRieszKernel (c := 0) (R := 1) (z := 1) (w := u)
      (by simp) (mem_ball_zero_iff.mpr (hu.trans_lt hr))
  refine le_trans ?_ h1
  rw [div_le_div_iff₀ (by linarith [norm_nonneg u]) (by linarith [norm_nonneg u])]
  nlinarith

private lemma cayley_norm_upper_bound {u : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hr : r < 1) :
    ‖(1 + u) / (1 - u)‖ ≤ (1 + r) / (1 - r) := by
  have h0u : 0 ≤ ‖u‖ := norm_nonneg u
  have h1r_pos : 0 < 1 - r := by linarith
  have h1u_pos : 0 < 1 - ‖u‖ := by linarith
  have hadd : ‖1 + u‖ ≤ 1 + ‖u‖ := by simpa using norm_add_le (1 : ℂ) u
  have hsub : 1 - ‖u‖ ≤ ‖1 - u‖ := by simpa using norm_sub_norm_le (1 : ℂ) u
  rw [norm_div]
  calc ‖1 + u‖ / ‖1 - u‖
      ≤ (1 + ‖u‖) / (1 - ‖u‖) := div_le_div₀ (by linarith) hadd h1u_pos hsub
    _ ≤ (1 + r) / (1 - r) := by rw [div_le_div_iff₀ h1u_pos h1r_pos]; nlinarith

private lemma normalized_of_re_zero_pos {F : ℂ → ℂ} (hF : IsCaratheodoryOnDisc F)
    (hc0 : 0 < (F 0).re) :
    IsNormalizedCaratheodory (fun z ↦ (F z - (F 0).im * I) / ((F 0).re : ℂ)) := by
  refine ⟨⟨(hF.1.sub (differentiableOn_const _)).div_const _, fun z hz ↦ ?_⟩, ?_⟩
  · rw [div_ofReal_re]
    exact div_nonneg (by simpa using hF.2 z hz) hc0.le
  · dsimp only
    rw [show F 0 - ((F 0).im : ℂ) * I = ((F 0).re : ℂ) by linear_combination -(re_add_im (F 0)),
      div_self (ofReal_ne_zero.mpr hc0.ne')]

private lemma eq_im_zero_mul_I_of_re_zero_eq_zero {F : ℂ → ℂ} (hF : IsCaratheodoryOnDisc F)
    (hc0 : (F 0).re = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    F z = ((F 0).im : ℂ) * I := by
  rcases hF.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
  · linarith [hpos 0 (mem_ball_self one_pos)]
  · have hb0 : (F 0).im = b := by simpa using congrArg im (hb 0 (mem_ball_self one_pos))
    rw [hb z hz, hb0]

/-- **Harnack–Riesz lower bound on `Re F(z)`.** For `IsCaratheodoryOnDisc F` and
`z ∈ Metric.ball 0 1`, `(F 0).re * ((1 - ‖z‖) / (1 + ‖z‖)) ≤ (F z).re`. -/
theorem IsCaratheodoryOnDisc.re_zero_mul_one_sub_div_one_add_le_re {F : ℂ → ℂ}
    (hF : IsCaratheodoryOnDisc F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (F 0).re * ((1 - ‖z‖) / (1 + ‖z‖)) ≤ (F z).re := by
  rcases (re_zero_nonneg_of_disc hF).eq_or_lt with hc0 | hc0
  · rw [← hc0, zero_mul]; exact hF.2 z hz
  · obtain ⟨_, _, hω_norm, hG_eq⟩ := (normalized_of_re_zero_pos hF hc0).cayleySchwarzMap_spec
    have hlow := cayley_lower_bound (hω_norm z hz) (mem_ball_zero_iff.mp hz)
    have hG_re : ((F z - (F 0).im * I) / ((F 0).re : ℂ)).re = (F z).re / (F 0).re := by
      rw [div_ofReal_re]; simp
    rw [← hG_eq z hz, hG_re, le_div_iff₀ hc0] at hlow
    linarith

/-- **Harnack–Riesz upper bound on `Re F(z)`.** For `IsCaratheodoryOnDisc F` and
`z ∈ Metric.ball 0 1`, `(F z).re ≤ (F 0).re * ((1 + ‖z‖) / (1 - ‖z‖))`. -/
theorem IsCaratheodoryOnDisc.re_le_re_zero_mul_one_add_div_one_sub {F : ℂ → ℂ}
    (hF : IsCaratheodoryOnDisc F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (F z).re ≤ (F 0).re * ((1 + ‖z‖) / (1 - ‖z‖)) := by
  rcases (re_zero_nonneg_of_disc hF).eq_or_lt with hc0 | hc0
  · rw [eq_im_zero_mul_I_of_re_zero_eq_zero hF hc0.symm hz, ← hc0]; simp
  · obtain ⟨_, _, hω_norm, hG_eq⟩ := (normalized_of_re_zero_pos hF hc0).cayleySchwarzMap_spec
    have hup := (re_le_norm _).trans (cayley_norm_upper_bound (hω_norm z hz)
      (mem_ball_zero_iff.mp hz))
    have hG_re : ((F z - (F 0).im * I) / ((F 0).re : ℂ)).re = (F z).re / (F 0).re := by
      rw [div_ofReal_re]; simp
    rw [← hG_eq z hz, hG_re, div_le_iff₀ hc0] at hup
    linarith

/-- **Harnack–Riesz hyperbolic derivative bound.** For `IsCaratheodoryOnDisc F` and
`z ∈ Metric.ball 0 1`, `‖deriv F z‖ ≤ 2 * (F z).re / (1 - ‖z‖ ^ 2)`. -/
theorem IsCaratheodoryOnDisc.norm_deriv_le_two_mul_re_div_one_sub_norm_sq {F : ℂ → ℂ}
    (hF : IsCaratheodoryOnDisc F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv F z‖ ≤ 2 * (F z).re / (1 - ‖z‖ ^ 2) := by
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hneg_norm : ‖-z‖ < 1 := by simpa using hz_norm
  let φ : ℂ → ℂ := fun w ↦ (w - (-z)) / (1 - starRingEnd ℂ (-z) * w)
  have hcomp : IsCaratheodoryOnDisc (F ∘ φ) := hF.comp_mapsTo
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_norm)
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_norm)
  have hφ0 : φ 0 = z := by simp [φ]
  have hd_φ : HasDerivAt φ (1 - ‖z‖ ^ 2) 0 :=
    (TauCeti.hasDerivAt_unitDiscMoebiusFormula (-z) 0 (by simp)).congr_deriv (by simp [conj_mul'])
  have hd_F : HasDerivAt F (deriv F z) (φ 0) := by
    rw [hφ0]; exact (hF.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hbound : ‖deriv (F ∘ φ) 0‖ ≤ 2 * (F (φ 0)).re := by
    simpa using hcomp.norm_iteratedDeriv_zero_div_factorial_le le_rfl
  rw [hφ0, (hd_F.comp 0 hd_φ).deriv, norm_mul] at hbound
  have hnorm_real : ‖(1 - (‖z‖ : ℂ) ^ 2)‖ = 1 - ‖z‖ ^ 2 := by
    rw [show (1 - (‖z‖ : ℂ) ^ 2) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg h1z2_pos.le]
  rwa [hnorm_real, ← le_div_iff₀ h1z2_pos] at hbound

/-- **Harnack–Riesz upper comparison for the derivative bound.** For `IsCaratheodoryOnDisc F` and
`z ∈ Metric.ball 0 1`, `2 * (F z).re / (1 - ‖z‖ ^ 2) ≤ 2 * (F 0).re / (1 - ‖z‖) ^ 2`. -/
theorem IsCaratheodoryOnDisc.two_mul_re_div_one_sub_norm_sq_le {F : ℂ → ℂ}
    (hF : IsCaratheodoryOnDisc F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    2 * (F z).re / (1 - ‖z‖ ^ 2) ≤ 2 * (F 0).re / (1 - ‖z‖) ^ 2 := by
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := by linarith
  have h1z_add_pos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hre_up := hF.re_le_re_zero_mul_one_add_div_one_sub hz
  calc 2 * (F z).re / (1 - ‖z‖ ^ 2)
      ≤ 2 * ((F 0).re * ((1 + ‖z‖) / (1 - ‖z‖))) / (1 - ‖z‖ ^ 2) := by gcongr
    _ = 2 * (F 0).re / (1 - ‖z‖) ^ 2 := by
        rw [show 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) by ring]
        field_simp [h1z_pos.ne', h1z_add_pos.ne']

/-- **Harnack–Riesz modulus bound for real-normalized Carathéodory functions.** When
`(F 0).im = 0`, every `F` in `IsCaratheodoryOnDisc` satisfies
`‖F z‖ ≤ (F 0).re * ((1 + ‖z‖) / (1 - ‖z‖))` on `Metric.ball 0 1`. -/
theorem IsCaratheodoryOnDisc.norm_le_re_zero_mul_one_add_div_one_sub {F : ℂ → ℂ}
    (hF : IsCaratheodoryOnDisc F) (him : (F 0).im = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖F z‖ ≤ (F 0).re * ((1 + ‖z‖) / (1 - ‖z‖)) := by
  rcases (re_zero_nonneg_of_disc hF).eq_or_lt with hc0 | hc0
  · rw [eq_im_zero_mul_I_of_re_zero_eq_zero hF hc0.symm hz, ← hc0, him]; simp
  · obtain ⟨_, _, hω_norm, hG_eq⟩ := (normalized_of_re_zero_pos hF hc0).cayleySchwarzMap_spec
    have hup := cayley_norm_upper_bound (hω_norm z hz) (mem_ball_zero_iff.mp hz)
    have hG_z : (F z - (F 0).im * I) / ((F 0).re : ℂ) = F z / ((F 0).re : ℂ) := by simp [him]
    rw [← hG_eq z hz, hG_z, norm_div, norm_real, Real.norm_of_nonneg hc0.le,
      div_le_iff₀ hc0] at hup
    linarith

/-- **Harnack–Riesz modulus bound on `𝒫`.** Every normalized Carathéodory function `F` satisfies
`‖F z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖)` on `Metric.ball 0 1`. -/
theorem IsNormalizedCaratheodory.norm_le_one_add_div_one_sub {F : ℂ → ℂ}
    (hF : IsNormalizedCaratheodory F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖F z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
  have him : (F 0).im = 0 := by simp [hF.2]
  simpa [hF.2] using hF.1.norm_le_re_zero_mul_one_add_div_one_sub him hz

end BoundsAndDistortion

/-! ### Carathéodory–Toeplitz Hermitian positivity and converse `N = 1` obstructions -/

section ToeplitzPositivity

/-- Every Carathéodory–Toeplitz matrix `caratheodoryToeplitzMatrix c N` is Hermitian. -/
theorem isHermitian_caratheodoryToeplitzMatrix (c : ℕ → ℂ) (N : ℕ) :
    (caratheodoryToeplitzMatrix c N).IsHermitian := by
  ext j k
  rcases lt_trichotomy (j : ℕ) (k : ℕ) with hjk | hjk | hjk
  · rw [Matrix.conjTranspose_apply, caratheodoryToeplitzMatrix_of_lt c N hjk,
      caratheodoryToeplitzMatrix_of_gt c N hjk, RCLike.star_def]
  · have heq : j = k := Fin.ext hjk; subst heq; simp [Matrix.conjTranspose_apply]
  · rw [Matrix.conjTranspose_apply, caratheodoryToeplitzMatrix_of_gt c N hjk,
      caratheodoryToeplitzMatrix_of_lt c N hjk, RCLike.star_def, RingHomCompTriple.comp_apply,
      RingHom.id_apply]

private lemma circle_conj_pow_mul_pow (ζ : Circle) (j k : ℕ) :
    (starRingEnd ℂ (ζ : ℂ)) ^ j * (ζ : ℂ) ^ k =
      if j = k then 1 else if k < j then (starRingEnd ℂ (ζ : ℂ)) ^ (j - k)
      else (ζ : ℂ) ^ (k - j) := by
  have hunit : starRingEnd ℂ (ζ : ℂ) = (ζ : ℂ)⁻¹ := (inv_eq_conj (Circle.norm_coe ζ)).symm
  have h0 : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · rw [ite_eq_right hjk.ne, ite_eq_right (not_lt.mpr hjk.le)]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    rw [show j + d + 1 - j = d + 1 by omega, hunit, inv_pow,
      show j + d + 1 = j + (d + 1) by omega, pow_add, inv_mul_cancel_left₀ (pow_ne_zero j h0)]
  · rw [ite_eq_left rfl, hunit, inv_pow, inv_mul_cancel₀ (pow_ne_zero j h0)]
  · rw [ite_eq_right hjk.ne', ite_eq_left hjk]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    rw [show k + d + 1 - k = d + 1 by omega, hunit, inv_pow, inv_pow,
      show k + d + 1 = (d + 1) + k by omega, pow_add, mul_inv, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero k h0), mul_one]

private lemma toeplitz_entry_eq_integral {a : ℕ → ℂ} (μ : Measure Circle)
    (ha0 : (a 0).re = μ.real Set.univ)
    (han : ∀ n : ℕ, 1 ≤ n → a n = 2 * ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ n ∂μ)
    (N : ℕ) (j k : Fin (N + 1)) : caratheodoryToeplitzMatrix a N j k =
      2 * ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ (j : ℕ) * (ζ : ℂ) ^ (k : ℕ) ∂μ := by
  rcases lt_trichotomy (j : ℕ) (k : ℕ) with hjk | hjk | hjk
  · rw [caratheodoryToeplitzMatrix_of_gt a N hjk, han ((k : ℕ) - (j : ℕ)) (by omega),
      map_mul, map_ofNat, ← integral_conj]
    congr 1; refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_); dsimp only
    rw [circle_conj_pow_mul_pow ζ j k, ite_eq_right hjk.ne, ite_eq_right (not_lt.mpr hjk.le),
      ← map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
  · have heq : j = k := Fin.ext hjk; subst heq
    rw [caratheodoryToeplitzMatrix_diag, ha0]
    rw [show (fun ζ : Circle ↦ (starRingEnd ℂ (ζ : ℂ)) ^ (j : ℕ) * (ζ : ℂ) ^ (j : ℕ)) =
      fun _ ↦ (1 : ℂ) from funext fun ζ ↦ by rw [circle_conj_pow_mul_pow ζ j j, ite_eq_left rfl]]
    simp
  · rw [caratheodoryToeplitzMatrix_of_lt a N hjk, han ((j : ℕ) - (k : ℕ)) (by omega)]
    congr 1; refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_); dsimp only
    rw [circle_conj_pow_mul_pow ζ j k, ite_eq_right hjk.ne', ite_eq_left hjk]

private lemma sum_toeplitz_eq_integral_of_moments {a : ℕ → ℂ}
    (μ : Measure Circle) [IsFiniteMeasure μ] (ha0 : (a 0).re = μ.real Set.univ)
    (han : ∀ n : ℕ, 1 ≤ n → a n = 2 * ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ n ∂μ)
    (N : ℕ) (v : Fin (N + 1) → ℂ) :
    (∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
        starRingEnd ℂ (v j) * caratheodoryToeplitzMatrix a N j k * v k) =
      (2 * ∫ ζ : Circle, ‖∑ j : Fin (N + 1), v j * (ζ : ℂ) ^ (j : ℕ)‖ ^ 2 ∂μ : ℂ) := by
  have hint_jk : ∀ j k : Fin (N + 1), Integrable (fun ζ : Circle ↦
      (2 : ℂ) * (starRingEnd ℂ (v j) * v k *
        ((starRingEnd ℂ (ζ : ℂ)) ^ (j : ℕ) * (ζ : ℂ) ^ (k : ℕ)))) μ := fun j k ↦ by
    have hcont : Continuous fun ζ : Circle ↦ (2 : ℂ) * (starRingEnd ℂ (v j) * v k *
        ((starRingEnd ℂ (ζ : ℂ)) ^ (j : ℕ) * (ζ : ℂ) ^ (k : ℕ))) :=
      continuous_const.mul (continuous_const.mul
        (((continuous_conj.comp continuous_subtypeVal).pow (j : ℕ)).mul
          ((continuous_subtypeVal : Continuous fun ζ : Circle ↦ (ζ : ℂ)).pow (k : ℕ))))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm : ∀ j k : Fin (N + 1),
      starRingEnd ℂ (v j) * caratheodoryToeplitzMatrix a N j k * v k =
        ∫ ζ : Circle, (2 : ℂ) * (starRingEnd ℂ (v j) * v k *
          ((starRingEnd ℂ (ζ : ℂ)) ^ (j : ℕ) * (ζ : ℂ) ^ (k : ℕ))) ∂μ := fun j k ↦ by
    rw [toeplitz_entry_eq_integral μ ha0 han N j k, ← integral_const_mul, ← integral_const_mul,
      ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
  simp_rw [hterm]
  simp_rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_jk _ k]
  rw [← integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hint_jk j k]
  have hint_real : (∫ ζ : Circle, ((‖∑ j : Fin (N + 1), v j * (ζ : ℂ) ^ (j : ℕ)‖ ^ 2 : ℝ) : ℂ)
      ∂μ) = ((∫ ζ : Circle, ‖∑ j : Fin (N + 1), v j * (ζ : ℂ) ^ (j : ℕ)‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  rw [← hint_real, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_); dsimp only
  set S : ℂ := ∑ j : Fin (N + 1), v j * (ζ : ℂ) ^ (j : ℕ)
  rw [show ((‖S‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ S * S by rw [conj_mul', ofReal_pow]]
  dsimp only [S]; rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_pow]; ring

/-- **Carathéodory–Toeplitz integral quadratic form identity.** For any Herglotz representing
measure `μ` of `F` on `Circle` (`F w = μ.herglotzTransform w + (F 0).im * I` on `ball 0 1`),
the Hermitian quadratic form of the Taylor-coefficient Toeplitz matrix equals
`2 ∫ ‖∑_{j=0}^N v_j ζ^j‖^2 dμ(ζ)`. -/
theorem sum_caratheodoryToeplitzMatrix_eq_integral {F : ℂ → ℂ}
    (μ : Measure Circle) [IsFiniteMeasure μ]
    (hrep : ∀ w ∈ ball (0 : ℂ) 1, F w = μ.herglotzTransform w + (F 0).im * I)
    (N : ℕ) (v : Fin (N + 1) → ℂ) :
    (∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
        starRingEnd ℂ (v j) *
          caratheodoryToeplitzMatrix (fun k ↦ iteratedDeriv k F 0 / (k.factorial : ℂ)) N j k *
          v k) =
      (2 * ∫ ζ : Circle, ‖∑ j : Fin (N + 1), v j * (ζ : ℂ) ^ (j : ℕ)‖ ^ 2 ∂μ : ℂ) := by
  obtain ⟨h0_eq, hmom⟩ := re_zero_and_taylorCoeff_eq_of_eq_herglotzTransform_add μ hrep
  exact sum_toeplitz_eq_integral_of_moments μ (by simpa using h0_eq) hmom N v

/-- **Carathéodory–Toeplitz positive semidefiniteness.** For every `F` in the Carathéodory class
on `Metric.ball 0 1` and every `N : ℕ`, the `(N + 1) × (N + 1)` Carathéodory–Toeplitz matrix of
Taylor coefficients `k ↦ F^{(k)}(0) / k!` is positive semidefinite. -/
theorem IsCaratheodoryOnDisc.posSemidef_caratheodoryToeplitzMatrix {F : ℂ → ℂ}
    (hF : IsCaratheodoryOnDisc F) (N : ℕ) :
    (caratheodoryToeplitzMatrix
      (fun k ↦ iteratedDeriv k F 0 / (k.factorial : ℂ)) N).PosSemidef := by
  obtain ⟨μ, hμ, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hF.1 hF.2
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_caratheodoryToeplitzMatrix _ N) fun v ↦ ?_
  rw [show star v ⬝ᵥ (caratheodoryToeplitzMatrix
        (fun k ↦ iteratedDeriv k F 0 / (k.factorial : ℂ)) N *ᵥ v) =
      ∑ j : Fin (N + 1), ∑ k : Fin (N + 1), starRingEnd ℂ (v j) *
        caratheodoryToeplitzMatrix (fun k ↦ iteratedDeriv k F 0 / (k.factorial : ℂ)) N j k * v k by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
      mul_assoc], sum_caratheodoryToeplitzMatrix_eq_integral μ hrep N v]
  have hint_nonneg : 0 ≤ (2 : ℝ) * ∫ ζ : Circle,
      ‖∑ j : Fin (N + 1), v j * (ζ : ℂ) ^ (j : ℕ)‖ ^ 2 ∂μ :=
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [show (2 * ∫ ζ : Circle, ‖∑ j : Fin (N + 1), v j * (ζ : ℂ) ^ (j : ℕ)‖ ^ 2 ∂μ : ℂ) =
    (((2 : ℝ) * ∫ ζ : Circle, ‖∑ j : Fin (N + 1), v j * (ζ : ℂ) ^ (j : ℕ)‖ ^ 2 ∂μ : ℝ) : ℂ) by
      push_cast; rfl, nonneg_iff]
  exact ⟨by simpa using hint_nonneg, by simp⟩

private lemma dotProduct_mulVec_two (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    star v ⬝ᵥ (M *ᵥ v) =
      star (v 0) * (M 0 0 * v 0 + M 0 1 * v 1) + star (v 1) * (M 1 0 * v 0 + M 1 1 * v 1) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

/-- If `(c 0).re < 0`, the `2 × 2` Carathéodory–Toeplitz matrix `T_1(c)` is not positive
semidefinite. -/
theorem not_posSemidef_caratheodoryToeplitzMatrix_one_of_re_lt_zero {c : ℕ → ℂ}
    (hc : (c 0).re < 0) : ¬ (caratheodoryToeplitzMatrix c 1).PosSemidef := by
  intro hpsd
  have h0 := hpsd.re_dotProduct_nonneg ![1, 0]
  rw [dotProduct_mulVec_two] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    caratheodoryToeplitzMatrix_diag, mul_one, mul_zero, add_zero, star_one, one_mul,
    RCLike.re_eq_complex_re] at h0
  norm_num at h0; linarith

/-- If `2 * (c 0).re < ‖c 1‖`, the `2 × 2` Carathéodory–Toeplitz matrix `T_1(c)` is not positive
semidefinite. -/
theorem not_posSemidef_caratheodoryToeplitzMatrix_one_of_two_mul_re_lt_norm {c : ℕ → ℂ}
    (hc : 2 * (c 0).re < ‖c 1‖) : ¬ (caratheodoryToeplitzMatrix c 1).PosSemidef := by
  by_cases hre : (c 0).re < 0
  · exact not_posSemidef_caratheodoryToeplitzMatrix_one_of_re_lt_zero hre
  push Not at hre
  have hc1_pos : 0 < ‖c 1‖ := by linarith
  intro hpsd
  let v : Fin 2 → ℂ := ![-starRingEnd ℂ (c 1), (‖c 1‖ : ℂ)]
  have h0 := hpsd.re_dotProduct_nonneg v
  have h10 : caratheodoryToeplitzMatrix c 1 1 0 = c 1 :=
    caratheodoryToeplitzMatrix_of_lt c 1 (by decide)
  have h01 : caratheodoryToeplitzMatrix c 1 0 1 = starRingEnd ℂ (c 1) :=
    caratheodoryToeplitzMatrix_of_gt c 1 (by decide)
  have hq : star v ⬝ᵥ (caratheodoryToeplitzMatrix c 1 *ᵥ v) =
      ((2 * ‖c 1‖ ^ 2 * (2 * (c 0).re - ‖c 1‖) : ℝ) : ℂ) := by
    rw [dotProduct_mulVec_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      caratheodoryToeplitzMatrix_diag, h01, h10, RCLike.star_def, map_neg,
      RingHomCompTriple.comp_apply, RingHom.id_apply, conj_ofReal]
    have hconj : c 1 * starRingEnd ℂ (c 1) = (‖c 1‖ : ℂ) ^ 2 := by rw [mul_comm, conj_mul']
    have h1 :
        -c 1 * (2 * ((c 0).re : ℂ) * -starRingEnd ℂ (c 1) + starRingEnd ℂ (c 1) * (‖c 1‖ : ℂ)) +
          (‖c 1‖ : ℂ) * (c 1 * -starRingEnd ℂ (c 1) + 2 * ((c 0).re : ℂ) * (‖c 1‖ : ℂ)) =
        2 * ((c 0).re : ℂ) * (c 1 * starRingEnd ℂ (c 1)) -
          2 * (‖c 1‖ : ℂ) * (c 1 * starRingEnd ℂ (c 1)) +
          2 * ((c 0).re : ℂ) * (‖c 1‖ : ℂ) ^ 2 := by ring
    rw [h1, hconj]; push_cast; ring
  rw [hq, RCLike.re_eq_complex_re, ofReal_re] at h0
  nlinarith [sq_pos_of_pos hc1_pos]

/-- Disjunctive `N = 1` obstruction: if `(c 0).re < 0` or `2 * (c 0).re < ‖c 1‖`, then
`caratheodoryToeplitzMatrix c 1` is not positive semidefinite. -/
theorem not_posSemidef_caratheodoryToeplitzMatrix_one_of_re_lt_zero_or_lt_norm {c : ℕ → ℂ}
    (hc : (c 0).re < 0 ∨ 2 * (c 0).re < ‖c 1‖) :
    ¬ (caratheodoryToeplitzMatrix c 1).PosSemidef :=
  hc.elim not_posSemidef_caratheodoryToeplitzMatrix_one_of_re_lt_zero
    not_posSemidef_caratheodoryToeplitzMatrix_one_of_two_mul_re_lt_norm

/-- If `(c 0).re < 0` or `2 * (c 0).re < ‖c 1‖`, no function in `IsCaratheodoryOnDisc` has Taylor
coefficient sequence `c`. -/
theorem not_exists_isCaratheodoryOnDisc_of_re_lt_zero_or_lt_norm {c : ℕ → ℂ}
    (hc : (c 0).re < 0 ∨ 2 * (c 0).re < ‖c 1‖) :
    ¬ ∃ F : ℂ → ℂ, IsCaratheodoryOnDisc F ∧
      ∀ k : ℕ, iteratedDeriv k F 0 / (k.factorial : ℂ) = c k := by
  rintro ⟨F, hF, hcoeff⟩
  have hpsd := hF.posSemidef_caratheodoryToeplitzMatrix 1
  rw [funext hcoeff] at hpsd
  exact not_posSemidef_caratheodoryToeplitzMatrix_one_of_re_lt_zero_or_lt_norm hc hpsd

/-- Concrete negative witness: `z ↦ 1 + 3 * z` does not belong to `IsCaratheodoryOnDisc`. -/
theorem not_isCaratheodoryOnDisc_one_add_three_mul :
    ¬ IsCaratheodoryOnDisc (fun z : ℂ ↦ 1 + 3 * z) := by
  intro hF
  have hre := hF.2 (-1 / 2 : ℂ) (by rw [mem_ball_zero_iff]; norm_num)
  norm_num at hre

/-- Concrete negative witness: `z ↦ 1 + 3 * z` does not belong to `IsNormalizedCaratheodory`. -/
theorem not_isNormalizedCaratheodory_one_add_three_mul :
    ¬ IsNormalizedCaratheodory (fun z : ℂ ↦ 1 + 3 * z) :=
  fun h ↦ not_isCaratheodoryOnDisc_one_add_three_mul h.1

/-- Concrete negative matrix witness: `caratheodoryToeplitzMatrix` for `![1, 3]` at `N = 1`
is not positive semidefinite. -/
theorem not_posSemidef_caratheodoryToeplitzMatrix_one_three :
    ¬ (caratheodoryToeplitzMatrix (fun n ↦ (![1, 3] : Fin 2 → ℂ) (Fin.ofNat 2 n)) 1).PosSemidef :=
  not_posSemidef_caratheodoryToeplitzMatrix_one_of_two_mul_re_lt_norm (by norm_num)

end ToeplitzPositivity

end Complex
