/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.Variational.MoreauDecomposition
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

/-!
# Two-Sided Curvature-Bounded Smoothness and Smooth Hypoconvex Interpolation

Coordinate-free two-sided curvature bounds `Optimization.HasCurvatureBounds μ L f g`
(`f ∈ F_{μ, L}`, allowing negative lower curvature `μ < 0 < L` for weakly convex smooth
potentials) on arbitrary real inner product spaces, gradient Lipschitz bounds across all curvature
regimes, and the smooth hypoconvex interpolation theorem
(`Optimization.hasCurvatureBounds_iff_exists_interpolant`) on real Hilbert spaces characterizing
exactly when finite or indexed first-order data `(x_i, g_i, v_i)` admits an interpolant in
`F_{μ, L}` under standard Lean axioms.

## Main declarations

* `Optimization.HasCurvatureBounds`, `Optimization.hasCurvatureBounds_def`,
  `Optimization.hasCurvatureBounds_iff`: two-sided quadratic curvature bounds `0 < L`, `μ < L`,
  `HasFDerivAt f (innerSL ℝ (g x)) x`, convexity of `x ↦ f x - μ / 2 * ‖x‖ ^ 2`, and convexity of
  `x ↦ L / 2 * ‖x‖ ^ 2 - f x`.
* `Optimization.HasCurvatureBounds.pos_upper`, `Optimization.HasCurvatureBounds.lt`,
  `Optimization.HasCurvatureBounds.hasFDerivAt`,
  `Optimization.HasCurvatureBounds.convexOn_sub_lower`,
  `Optimization.HasCurvatureBounds.convexOn_upper_sub`,
  `Optimization.HasCurvatureBounds.strongConvexOn`, `Optimization.HasCurvatureBounds.mono`:
  structural accessors, strong convexity bridge, and parameter monotonicity.
* `Optimization.HasCurvatureBounds.apply_le_add_inner_add_div_norm_sq`,
  `Optimization.HasCurvatureBounds.add_inner_add_div_norm_sq_le`,
  `Optimization.HasCurvatureBounds.hasLipschitzGrad_of_neg_le`,
  `Optimization.HasCurvatureBounds.hasLipschitzGrad`,
  `Optimization.HasCurvatureBounds.hasLipschitzGrad_add_abs`,
  `Optimization.HasCurvatureBounds.of_strongConvexOn_of_hasLipschitzGrad`: two-sided tangent
  paraboloid bounds, Lipschitz gradient bounds across arbitrary `μ < L`, and equivalence with
  strong convexity plus `L`-smoothness.
* `Optimization.SatisfiesCurvatureInterpolation`,
  `Optimization.satisfiesCurvatureInterpolation_def`,
  `Optimization.satisfiesCurvatureInterpolation_iff`,
  `Optimization.HasCurvatureBounds.satisfiesCurvatureInterpolation`,
  `Optimization.hasCurvatureBounds_iff_exists_interpolant`: pairwise interpolation inequalities and
  exact smooth hypoconvex interpolation theorem on real Hilbert spaces via Moreau–Yosida
  regularization of the maximal affine minorant.
* `Optimization.exists_nontrivial_hasCurvatureBounds_negative_lower`,
  `Optimization.not_satisfiesCurvatureInterpolation_witness`: non-vacuity and sharpness witnesses
  on nontrivial real inner product spaces.

## References

* Hadi Abbaszadehpeivasti, Etienne de Klerk, Moslem Zamani, *Conditions for linear convergence
  of the gradient method for non-convex optimization*, arXiv:2204.00647 (2022) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Optimization

/-! ### Two-sided curvature bounds and gradient Lipschitz estimates -/

section CurvatureBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two-sided `(μ, L)`-curvature bounds (`f ∈ F_{μ, L}`) on a real inner product space `E`:
`0 < L`, `μ < L`, `f` has Fréchet derivative `innerSL ℝ (g x)` at every `x : E`,
`x ↦ f x - μ / 2 * ‖x‖ ^ 2` is convex on `Set.univ`, and `x ↦ L / 2 * ‖x‖ ^ 2 - f x` is convex
on `Set.univ`. -/
def HasCurvatureBounds (μ L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  0 < L ∧ μ < L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ConvexOn ℝ Set.univ (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) ∧
    ConvexOn ℝ Set.univ (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x)

/-- Defining condition for `Optimization.HasCurvatureBounds`. -/
theorem hasCurvatureBounds_def (μ L : ℝ) (f : E → ℝ) (g : E → E) :
    HasCurvatureBounds μ L f g =
      (0 < L ∧ μ < L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ConvexOn ℝ Set.univ (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) ∧
        ConvexOn ℝ Set.univ (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x)) :=
  propext Iff.rfl

/-- Characterization of `Optimization.HasCurvatureBounds`. -/
@[simp, grind =]
theorem hasCurvatureBounds_iff {μ L : ℝ} {f : E → ℝ} {g : E → E} :
    HasCurvatureBounds μ L f g ↔
      0 < L ∧ μ < L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ConvexOn ℝ Set.univ (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) ∧
        ConvexOn ℝ Set.univ (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x) :=
  Iff.rfl

private lemma convexOn_norm_sq_univ : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  have h := strongConvexOn_zero.1
    ((TauCeti.strongConvexOn_half_mul_norm_sq (E := E) 2).mono zero_le_two)
  convert h using 1
  ext x
  ring

private lemma norm_sq_expand_sub (u v : E) :
    ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
  simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)

private lemma norm_convex_combo_sq (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
  ring

namespace HasCurvatureBounds

/-- The upper curvature bound `L` is strictly positive. -/
theorem pos_upper {μ L : ℝ} {f : E → ℝ} {g : E → E} (h : HasCurvatureBounds μ L f g) : 0 < L :=
  h.1

/-- The lower curvature bound `μ` is strictly less than the upper bound `L`. -/
theorem lt {μ L : ℝ} {f : E → ℝ} {g : E → E} (h : HasCurvatureBounds μ L f g) : μ < L :=
  h.2.1

/-- The Fréchet derivative of `f` at `x` is given by the inner product with `g x`. -/
theorem hasFDerivAt {μ L : ℝ} {f : E → ℝ} {g : E → E} (h : HasCurvatureBounds μ L f g) (x : E) :
    HasFDerivAt f (innerSL ℝ (g x)) x :=
  h.2.2.1 x

/-- Subtracting `(μ / 2) * ‖x‖ ^ 2` from `f` yields a convex function on `Set.univ`. -/
theorem convexOn_sub_lower {μ L : ℝ} {f : E → ℝ} {g : E → E} (h : HasCurvatureBounds μ L f g) :
    ConvexOn ℝ Set.univ (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) :=
  h.2.2.2.1

/-- Subtracting `f` from `(L / 2) * ‖x‖ ^ 2` yields a convex function on `Set.univ`. -/
theorem convexOn_upper_sub {μ L : ℝ} {f : E → ℝ} {g : E → E} (h : HasCurvatureBounds μ L f g) :
    ConvexOn ℝ Set.univ (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x) :=
  h.2.2.2.2

/-- Any function satisfying `(μ, L)`-curvature bounds is `μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn {μ L : ℝ} {f : E → ℝ} {g : E → E} (h : HasCurvatureBounds μ L f g) :
    StrongConvexOn Set.univ μ f :=
  strongConvexOn_iff_convex.2 h.convexOn_sub_lower

/-- Monotonicity of `HasCurvatureBounds` under widening `μ' ≤ μ < L ≤ L'` with `μ' < L'`. -/
theorem mono {μ μ' L L' : ℝ} {f : E → ℝ} {g : E → E} (h : HasCurvatureBounds μ L f g)
    (hμμ' : μ' ≤ μ) (hLL' : L ≤ L') (hμ'L' : μ' < L') : HasCurvatureBounds μ' L' f g := by
  refine ⟨lt_of_lt_of_le h.pos_upper hLL', hμ'L', h.hasFDerivAt, ?_, ?_⟩
  · have hadd : (fun x : E ↦ f x - μ' / 2 * ‖x‖ ^ 2) =
        (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) + ((μ - μ') / 2) • (fun x : E ↦ ‖x‖ ^ 2) := by
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hadd]
    exact h.convexOn_sub_lower.add (convexOn_norm_sq_univ.smul (by linarith))
  · have hadd : (fun x : E ↦ L' / 2 * ‖x‖ ^ 2 - f x) =
        (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x) + ((L' - L) / 2) • (fun x : E ↦ ‖x‖ ^ 2) := by
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hadd]
    exact h.convexOn_upper_sub.add (convexOn_norm_sq_univ.smul (by linarith))

/-- Quadratic upper tangent paraboloid bound:
`f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem apply_le_add_inner_add_div_norm_sq {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasCurvatureBounds μ L f g) (x y : E) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  have hd : HasFDerivAt (fun z ↦ L / 2 * ‖z‖ ^ 2 - f z) (innerSL ℝ (L • x - g x)) x := by
    have hsub := (TauCeti.hasFDerivAt_sub_half_mul_norm_sq (m := L) (h.hasFDerivAt x)).neg
    convert hsub using 1
    · ext z
      simp only [Pi.neg_apply]
      ring
    · ext v
      simp only [neg_apply, innerSL_apply_apply, inner_sub_left]
      ring
  have hconv := h.convexOn_upper_sub.add_inner_le_of_hasFDerivAt (g := fun z ↦ L • z - g z) hd y
  have hnsq := norm_sq_expand_sub x y
  have hin : ⟪L • x - g x, y - x⟫_ℝ = L * ⟪x, y - x⟫_ℝ - ⟪g x, y - x⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left]
  rw [hnsq, hin] at hconv
  linarith

/-- Quadratic lower tangent paraboloid bound:
`f x + ⟪g x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem add_inner_add_div_norm_sq_le {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasCurvatureBounds μ L f g) (x y : E) :
    f x + ⟪g x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  h.strongConvexOn.add_inner_add_half_le_of_hasFDerivAt (h.hasFDerivAt x) y

/-- When `-L ≤ μ`, two-sided `(μ, L)`-curvature bounds imply global `L`-Lipschitz continuity of
the gradient field `g`. -/
theorem hasLipschitzGrad_of_neg_le {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasCurvatureBounds μ L f g) (hμL : -L ≤ μ) : TauCeti.HasLipschitzGrad L f g := by
  refine ⟨h.pos_upper.le, h.hasFDerivAt, fun x y ↦ ?_⟩
  let φ : E → ℝ := fun z ↦ f z - μ / 2 * ‖z‖ ^ 2
  let g' : E → E := fun z ↦ g z - μ • z
  have hφ_deriv : ∀ z : E, HasFDerivAt φ (innerSL ℝ (g' z)) z := fun z ↦
    TauCeti.hasFDerivAt_sub_half_mul_norm_sq (h.hasFDerivAt z)
  have hφ_ub : ∀ u v : E, φ v ≤ φ u + ⟪g' u, v - u⟫_ℝ + (L - μ) / 2 * ‖v - u‖ ^ 2 := by
    intro u v
    have hfu := h.apply_le_add_inner_add_div_norm_sq u v
    have hnsq := norm_sq_expand_sub u v
    have hgu : ⟪g' u, v - u⟫_ℝ = ⟪g u, v - u⟫_ℝ - μ * ⟪u, v - u⟫_ℝ := by
      dsimp only [g']
      rw [inner_sub_left, real_inner_smul_left]
    dsimp only [φ]
    rw [hnsq, hgu]
    linarith
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound (sub_pos.2 h.lt)
    h.convexOn_sub_lower hφ_deriv hφ_ub x y
  have hLμ_nn : 0 ≤ L - μ := (sub_pos.2 h.lt).le
  have hlip' : ‖g' x - g' y‖ ≤ (L - μ) * ‖x - y‖ := by
    by_cases h0 : ‖g' x - g' y‖ = 0
    · rw [h0]
      exact mul_nonneg hLμ_nn (norm_nonneg _)
    · have hpos : 0 < ‖g' x - g' y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hcs : ‖g' x - g' y‖ ^ 2 ≤ ((L - μ) * ‖x - y‖) * ‖g' x - g' y‖ :=
        hbh.trans (by
          have hin := mul_le_mul_of_nonneg_left (real_inner_le_norm (g' x - g' y) (x - y)) hLμ_nn
          linarith [show (L - μ) * (‖g' x - g' y‖ * ‖x - y‖) =
            (L - μ) * ‖x - y‖ * ‖g' x - g' y‖ by ring])
      exact le_of_mul_le_mul_right (by simpa [sq] using hcs) hpos
  have hin_ub : ⟪g' x - g' y, x - y⟫_ℝ ≤ (L - μ) * ‖x - y‖ ^ 2 := by
    have h1 := (real_inner_le_norm (g' x - g' y) (x - y)).trans
      (mul_le_mul_of_nonneg_right hlip' (norm_nonneg _))
    linarith [show (L - μ) * ‖x - y‖ * ‖x - y‖ = (L - μ) * ‖x - y‖ ^ 2 by ring]
  have hg_split : g x - g y = (g' x - g' y) + μ • (x - y) := by
    dsimp only [g']
    rw [smul_sub]
    abel
  have hsq : ‖g x - g y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    rw [hg_split, norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      mul_pow, sq_abs, mul_pow]
    have hsum : 0 ≤ L + μ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hin_ub hsum
    nlinarith [show (L + μ) * ((L - μ) * ‖x - y‖ ^ 2) + μ ^ 2 * ‖x - y‖ ^ 2 =
      L ^ 2 * ‖x - y‖ ^ 2 by ring]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.pos_upper.le (norm_nonneg _))).1 hsq

/-- For any `(μ, L)`-curvature bounds (including `μ < -L`), the gradient field `g` is globally
`max L |μ|`-Lipschitz. -/
theorem hasLipschitzGrad {μ L : ℝ} {f : E → ℝ} {g : E → E} (h : HasCurvatureBounds μ L f g) :
    TauCeti.HasLipschitzGrad (max L |μ|) f g := by
  have hLM : L ≤ max L |μ| := le_max_left L |μ|
  have hμM : μ < max L |μ| := lt_of_lt_of_le h.lt hLM
  have hnegM : -max L |μ| ≤ μ := by
    have habs : -|μ| ≤ μ := neg_abs_le μ
    have hmax : |μ| ≤ max L |μ| := le_max_right L |μ|
    linarith
  exact (h.mono le_rfl hLM hμM).hasLipschitzGrad_of_neg_le hnegM

/-- For any `(μ, L)`-curvature bounds, the gradient field `g` is globally
`(L - μ + |μ|)`-Lipschitz. -/
theorem hasLipschitzGrad_add_abs {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasCurvatureBounds μ L f g) : TauCeti.HasLipschitzGrad (L - μ + |μ|) f g := by
  refine h.hasLipschitzGrad.mono (max_le ?_ ?_)
  · linarith [le_abs_self μ]
  · linarith [h.lt]

/-- Equivalence with strong convexity and `L`-Lipschitz gradient when `0 < L` and `μ < L`. -/
theorem of_strongConvexOn_of_hasLipschitzGrad {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hμL : μ < L) (hconv : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) : HasCurvatureBounds μ L f g := by
  refine ⟨hL, hμL, hsmooth.hasFDerivAt, strongConvexOn_iff_convex.1 hconv,
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  simp only [smul_eq_mul]
  set z : E := a • x + b • y
  have hux := hsmooth.apply_le_add_inner_add_div_norm_sq z x
  have huy := hsmooth.apply_le_add_inner_add_div_norm_sq z y
  have hxz : x - z = b • (x - y) := by
    have hb' : b = 1 - a := by linarith
    simp only [z, hb']
    module
  have hyz : y - z = (-a) • (x - y) := by
    have hb' : b = 1 - a := by linarith
    simp only [z, hb']
    module
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    rw [hxz, hyz, smul_smul, smul_smul, ← add_smul]
    have : a * b + b * -a = 0 := by ring
    rw [this, zero_smul]
  have hinner : a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hnxz : ‖x - z‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hxz, norm_smul, Real.norm_of_nonneg hb, mul_pow]
  have hnyz : ‖y - z‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hyz, norm_smul, norm_neg, Real.norm_of_nonneg ha, mul_pow]
  have hnsq := norm_convex_combo_sq x y ha hb hab
  have hf_combo : a * f x + b * f y ≤ f z + (L / 2) * a * b * ‖x - y‖ ^ 2 := by
    have hmul := add_le_add (mul_le_mul_of_nonneg_left hux ha) (mul_le_mul_of_nonneg_left huy hb)
    rw [hnxz, hnyz] at hmul
    have hfz : a * f z + b * f z = f z := by
      rw [← add_mul, hab, one_mul]
    have hquad : a * (L / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) + b * (L / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) =
        (L / 2) * a * b * ‖x - y‖ ^ 2 := by
      calc a * (L / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) + b * (L / 2 * (a ^ 2 * ‖x - y‖ ^ 2))
          = (L / 2) * a * b * (a + b) * ‖x - y‖ ^ 2 := by ring
        _ = (L / 2) * a * b * ‖x - y‖ ^ 2 := by rw [hab, mul_one]
    linarith
  change L / 2 * ‖z‖ ^ 2 - f z ≤ a * (L / 2 * ‖x‖ ^ 2 - f x) + b * (L / 2 * ‖y‖ ^ 2 - f y)
  rw [hnsq]
  linarith

end HasCurvatureBounds

end CurvatureBounds

/-! ### Smooth hypoconvex interpolation theorem -/

section CurvatureInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairwise `(μ, L)`-curvature interpolation conditions (Taylor–Hendrickx–Glineur /
Rotaru–Glineur–Patrinos) for indexed points `x : ι → E`, gradients `g : ι → E`, and values
`v : ι → ℝ`. -/
def SatisfiesCurvatureInterpolation (μ L : ℝ) {ι : Type*} (x g : ι → E) (v : ι → ℝ) : Prop :=
  ∀ i j : ι,
    (1 / (2 * (1 - μ / L))) *
      ((1 / L) * ‖g i - g j‖ ^ 2 + μ * ‖x i - x j‖ ^ 2 -
        (2 * μ / L) * ⟪g j - g i, x j - x i⟫_ℝ) ≤
      v i - v j - ⟪g j, x i - x j⟫_ℝ

/-- Defining condition for `Optimization.SatisfiesCurvatureInterpolation`. -/
theorem satisfiesCurvatureInterpolation_def (μ L : ℝ) {ι : Type*} (x g : ι → E) (v : ι → ℝ) :
    SatisfiesCurvatureInterpolation μ L x g v =
      ∀ i j : ι,
        (1 / (2 * (1 - μ / L))) *
          ((1 / L) * ‖g i - g j‖ ^ 2 + μ * ‖x i - x j‖ ^ 2 -
            (2 * μ / L) * ⟪g j - g i, x j - x i⟫_ℝ) ≤
          v i - v j - ⟪g j, x i - x j⟫_ℝ :=
  propext Iff.rfl

/-- Characterization of `Optimization.SatisfiesCurvatureInterpolation`. -/
@[simp, grind =]
theorem satisfiesCurvatureInterpolation_iff {μ L : ℝ} {ι : Type*} {x g : ι → E} {v : ι → ℝ} :
    SatisfiesCurvatureInterpolation μ L x g v ↔
      ∀ i j : ι,
        (1 / (2 * (1 - μ / L))) *
          ((1 / L) * ‖g i - g j‖ ^ 2 + μ * ‖x i - x j‖ ^ 2 -
            (2 * μ / L) * ⟪g j - g i, x j - x i⟫_ℝ) ≤
          v i - v j - ⟪g j, x i - x j⟫_ℝ :=
  Iff.rfl

private lemma interp_ineq_iff_shifted {μ L : ℝ} (hL : 0 < L) (hμL : μ < L)
    (xi xj gi gj : E) (vi vj : ℝ) :
    (1 / (2 * (1 - μ / L))) *
        ((1 / L) * ‖gi - gj‖ ^ 2 + μ * ‖xi - xj‖ ^ 2 - (2 * μ / L) * ⟪gj - gi, xj - xi⟫_ℝ) ≤
      vi - vj - ⟪gj, xi - xj⟫_ℝ ↔
    1 / (2 * (L - μ)) * ‖(gi - μ • xi) - (gj - μ • xj)‖ ^ 2 ≤
      (vi - μ / 2 * ‖xi‖ ^ 2) - (vj - μ / 2 * ‖xj‖ ^ 2) - ⟪gj - μ • xj, xi - xj⟫_ℝ := by
  have hL0 : L ≠ 0 := hL.ne'
  have hLμ0 : L - μ ≠ 0 := (sub_pos.2 hμL).ne'
  have h1μL0 : 1 - μ / L ≠ 0 := by
    intro h0
    have : L - μ = 0 := by
      have := congrArg (L * ·) h0
      field_simp at this
      linarith
    exact hLμ0 this
  have hdiff_g : (gi - μ • xi) - (gj - μ • xj) = (gi - gj) - μ • (xi - xj) := by
    rw [smul_sub]
    abel
  have hnorm_g : ‖(gi - μ • xi) - (gj - μ • xj)‖ ^ 2 =
      ‖gi - gj‖ ^ 2 - 2 * μ * ⟪gj - gi, xj - xi⟫_ℝ + μ ^ 2 * ‖xi - xj‖ ^ 2 := by
    rw [hdiff_g, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      mul_pow, sq_abs]
    have hin_rev : ⟪gi - gj, xi - xj⟫_ℝ = ⟪gj - gi, xj - xi⟫_ℝ := by
      rw [show gi - gj = -(gj - gi) by abel, show xi - xj = -(xj - xi) by abel,
        inner_neg_left, inner_neg_right, neg_neg]
    rw [hin_rev]
    ring
  have hnorm_x : ‖xi‖ ^ 2 = ‖xj‖ ^ 2 + 2 * ⟪xj, xi - xj⟫_ℝ + ‖xi - xj‖ ^ 2 :=
    norm_sq_expand_sub xj xi
  have hin_x : ⟪gj - μ • xj, xi - xj⟫_ℝ = ⟪gj, xi - xj⟫_ℝ - μ * ⟪xj, xi - xj⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left]
  rw [hnorm_g, hnorm_x, hin_x]
  have hid :
      1 / (2 * (L - μ)) *
        (‖gi - gj‖ ^ 2 - 2 * μ * ⟪gj - gi, xj - xi⟫_ℝ + μ ^ 2 * ‖xi - xj‖ ^ 2) +
        μ / 2 * ‖xi - xj‖ ^ 2 =
      (1 / (2 * (1 - μ / L))) *
        ((1 / L) * ‖gi - gj‖ ^ 2 + μ * ‖xi - xj‖ ^ 2 - (2 * μ / L) * ⟪gj - gi, xj - xi⟫_ℝ) := by
    field_simp
    ring
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Necessity of `SatisfiesCurvatureInterpolation`: any function `f` with `(μ, L)`-curvature
bounds and gradient `g` satisfies the pairwise interpolation inequalities along every family
`x : ι → E`. -/
theorem HasCurvatureBounds.satisfiesCurvatureInterpolation {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasCurvatureBounds μ L f g) {ι : Type*} (x : ι → E) :
    SatisfiesCurvatureInterpolation μ L x (g ∘ x) (f ∘ x) := by
  intro i j
  simp only [Function.comp_apply]
  rw [interp_ineq_iff_shifted h.pos_upper h.lt]
  let φ : E → ℝ := fun z ↦ f z - μ / 2 * ‖z‖ ^ 2
  let g' : E → E := fun z ↦ g z - μ • z
  have hφ_deriv : ∀ z : E, HasFDerivAt φ (innerSL ℝ (g' z)) z := fun z ↦
    TauCeti.hasFDerivAt_sub_half_mul_norm_sq (h.hasFDerivAt z)
  have hφ_ub : ∀ u v : E, φ v ≤ φ u + ⟪g' u, v - u⟫_ℝ + (L - μ) / 2 * ‖v - u‖ ^ 2 := by
    intro u v
    have hfu := h.apply_le_add_inner_add_div_norm_sq u v
    have hnsq := norm_sq_expand_sub u v
    have hgu : ⟪g' u, v - u⟫_ℝ = ⟪g u, v - u⟫_ℝ - μ * ⟪u, v - u⟫_ℝ := by
      dsimp only [g']
      rw [inner_sub_left, real_inner_smul_left]
    dsimp only [φ]
    rw [hnsq, hgu]
    linarith
  exact TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman (sub_pos.2 h.lt)
    h.convexOn_sub_lower hφ_deriv hφ_ub (x j) (x i)

private lemma hasFDerivAt_half_mul_norm_sq (c : ℝ) (x : E) :
    HasFDerivAt (fun z : E ↦ c / 2 * ‖z‖ ^ 2) (innerSL ℝ (c • x)) x := by
  have hq : HasFDerivAt (fun z : E ↦ c / 2 * ‖z‖ ^ 2) ((c / 2) • (2 • innerSL ℝ x)) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (c / 2) using 1
  refine hq.congr_fderiv ?_
  ext v
  simp only [smul_apply, nsmul_eq_mul, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private lemma hasGradientAt_of_hasFDerivAt_innerSL [CompleteSpace E] {f : E → ℝ} {y x : E}
    (hf : HasFDerivAt f (innerSL ℝ y) x) : HasGradientAt f y x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-- **Smooth hypoconvex interpolation theorem (Taylor–Hendrickx–Glineur /
Rotaru–Glineur–Patrinos):** on a real Hilbert space `E` with `0 < L` and `μ < L`, an indexed
family `(x_i, g_i, v_i)_{i ∈ ι}` admits a global interpolant `f : E → ℝ` satisfying
`HasCurvatureBounds μ L f (gradient f)` if and only if `SatisfiesCurvatureInterpolation μ L x g v`.
-/
theorem hasCurvatureBounds_iff_exists_interpolant [CompleteSpace E] {μ L : ℝ}
    (hL : 0 < L) (hμL : μ < L) {ι : Type*} (x g : ι → E) (v : ι → ℝ) :
    SatisfiesCurvatureInterpolation μ L x g v ↔
      ∃ f : E → ℝ, HasCurvatureBounds μ L f (gradient f) ∧
        ∀ i : ι, f (x i) = v i ∧ gradient f (x i) = g i := by
  constructor
  · intro hint
    by_cases hemp : IsEmpty ι
    · let c : ℝ := (μ + L) / 2
      refine ⟨fun z ↦ c / 2 * ‖z‖ ^ 2, ?_, fun i ↦ IsEmpty.elim hemp i⟩
      have hgrad : ∀ z : E, gradient (fun w : E ↦ c / 2 * ‖w‖ ^ 2) z = c • z := fun z ↦
        (hasGradientAt_of_hasFDerivAt_innerSL (hasFDerivAt_half_mul_norm_sq c z)).gradient
      refine ⟨hL, hμL, fun z ↦ by rw [hgrad z]; exact hasFDerivAt_half_mul_norm_sq c z, ?_, ?_⟩
      · have hadd : (fun z : E ↦ c / 2 * ‖z‖ ^ 2 - μ / 2 * ‖z‖ ^ 2) =
            ((c - μ) / 2) • (fun z : E ↦ ‖z‖ ^ 2) := by
          ext z
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hadd]
        exact convexOn_norm_sq_univ.smul (by dsimp only [c]; linarith)
      · have hadd : (fun z : E ↦ L / 2 * ‖z‖ ^ 2 - c / 2 * ‖z‖ ^ 2) =
            ((L - c) / 2) • (fun z : E ↦ ‖z‖ ^ 2) := by
          ext z
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hadd]
        exact convexOn_norm_sq_univ.smul (by dsimp only [c]; linarith)
    · rw [not_isEmpty_iff] at hemp
      obtain ⟨i₀⟩ := hemp
      let L' : ℝ := L - μ
      have hL' : 0 < L' := sub_pos.2 hμL
      have hL'0 : L' ≠ 0 := hL'.ne'
      let v' : ι → ℝ := fun i ↦ v i - μ / 2 * ‖x i‖ ^ 2
      let g' : ι → E := fun i ↦ g i - μ • x i
      let w : ι → E := fun i ↦ x i - (1 / L') • g' i
      let u : ι → ℝ := fun i ↦ v' i - (1 / (2 * L')) * ‖g' i‖ ^ 2
      have hu_affine : ∀ i j : ι, u j + ⟪g' j, w i - w j⟫_ℝ ≤ u i := by
        intro i j
        have hshift := (interp_ineq_iff_shifted hL hμL (x i) (x j) (g i) (g j) (v i) (v j)).1
          (hint i j)
        have hwij : w i - w j = (x i - x j) - (1 / L') • (g' i - g' j) := by
          dsimp only [w]
          module
        have hgin : ⟪g' j, w i - w j⟫_ℝ =
            ⟪g' j, x i - x j⟫_ℝ - (1 / L') * ⟪g' j, g' i - g' j⟫_ℝ := by
          rw [hwij, inner_sub_right, real_inner_smul_right]
        have hgnorm : ‖g' i‖ ^ 2 =
            ‖g' j‖ ^ 2 + 2 * ⟪g' j, g' i - g' j⟫_ℝ + ‖g' i - g' j‖ ^ 2 :=
          norm_sq_expand_sub (g' j) (g' i)
        dsimp only [u, v', g', L'] at hgin hgnorm ⊢
        rw [hgin, hgnorm]
        have halg : -(1 / (2 * (L - μ))) * ‖g j - μ • x j‖ ^ 2 -
            (1 / (L - μ)) * ⟪g j - μ • x j, (g i - μ • x i) - (g j - μ • x j)⟫_ℝ =
            -(1 / (2 * (L - μ))) *
              (‖g j - μ • x j‖ ^ 2 +
                2 * ⟪g j - μ • x j, (g i - μ • x i) - (g j - μ • x j)⟫_ℝ +
                ‖(g i - μ • x i) - (g j - μ • x j)‖ ^ 2) +
            1 / (2 * (L - μ)) * ‖(g i - μ • x i) - (g j - μ • x j)‖ ^ 2 := by
          field_simp
          ring
        linarith
      let ψ : E → EReal := fun z ↦ ⨆ j : ι, ((u j + ⟪g' j, z - w j⟫_ℝ : ℝ) : EReal)
      have hψ_wi : ∀ i : ι, ψ (w i) = (u i : EReal) := fun i ↦
        le_antisymm (iSup_le fun j ↦ EReal.coe_le_coe_iff.2 (hu_affine i j))
          (le_iSup_of_le i (by simp))
      have hψ_prop : TauCeti.IsProper ψ :=
        TauCeti.isProper_iff.2
          ⟨fun z ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
              (le_iSup (fun j : ι ↦ ((u j + ⟪g' j, z - w j⟫_ℝ : ℝ) : EReal)) i₀),
            ⟨w i₀, by rw [hψ_wi i₀]; exact EReal.coe_ne_top _⟩⟩
      have hψ_lsc : LowerSemicontinuous ψ :=
        lowerSemicontinuous_iSup fun j ↦
          (continuous_coe_real_ereal.comp
            (continuous_const.add
              (continuous_const.inner (continuous_id.sub continuous_const)))).lowerSemicontinuous
      have hψ_conv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2} := by
        intro p₁ hp₁ p₂ hp₂ a b ha hb hab
        simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul] at hp₁ hp₂ ⊢
        refine iSup_le fun j ↦ EReal.coe_le_coe_iff.2 ?_
        have h1 : u j + ⟪g' j, p₁.1 - w j⟫_ℝ ≤ p₁.2 :=
          EReal.coe_le_coe_iff.1
            ((le_iSup (fun k : ι ↦ ((u k + ⟪g' k, p₁.1 - w k⟫_ℝ : ℝ) : EReal)) j).trans hp₁)
        have h2 : u j + ⟪g' j, p₂.1 - w j⟫_ℝ ≤ p₂.2 :=
          EReal.coe_le_coe_iff.1
            ((le_iSup (fun k : ι ↦ ((u k + ⟪g' k, p₂.1 - w k⟫_ℝ : ℝ) : EReal)) j).trans hp₂)
        have hcomb : (a • p₁.1 + b • p₂.1) - w j = a • (p₁.1 - w j) + b • (p₂.1 - w j) := by
          calc (a • p₁.1 + b • p₂.1) - w j
              = (a • p₁.1 + b • p₂.1) - (a + b) • w j := by rw [hab, one_smul]
            _ = a • (p₁.1 - w j) + b • (p₂.1 - w j) := by module
        rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hu_split : u j = a * u j + b * u j := by
          rw [← add_mul, hab, one_mul]
        nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
      let γ : ℝ≥0 := ⟨1 / L', one_div_nonneg.2 hL'.le⟩
      have hγ : 0 < γ := NNReal.coe_pos.1 (one_div_pos.2 hL')
      have hγ_coe : (γ : ℝ) = 1 / L' := rfl
      have hγ_inv : (γ : ℝ)⁻¹ = L' := by simp only [hγ_coe, one_div, inv_inv]
      let h : E → ℝ := TauCeti.moreauEnvelope ψ γ
      let f : E → ℝ := fun z ↦ h z + μ / 2 * ‖z‖ ^ 2
      have hprox : ∀ i : ι, TauCeti.proximalMap ψ γ (x i) = w i := by
        intro i
        symm
        rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hψ_prop hψ_conv hψ_lsc hγ,
          TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
        intro z
        rw [hψ_wi i, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
          TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm, dist_eq_norm,
          ← EReal.coe_add]
        have hψz : ((u i + ⟪g' i, z - w i⟫_ℝ : ℝ) : EReal) ≤ ψ z :=
          le_iSup (fun j : ι ↦ ((u j + ⟪g' j, z - w j⟫_ℝ : ℝ) : EReal)) i
        refine (EReal.coe_le_coe_iff.2 ?_).trans
          (add_le_add_left hψz ((‖x i - z‖ ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal))
        have hxiw : x i - w i = (γ : ℝ) • g' i := by
          dsimp only [w]
          rw [hγ_coe]
          abel
        have hxiz : x i - z = (x i - w i) - (z - w i) := by abel
        have hnsq : ‖x i - z‖ ^ 2 =
            ‖x i - w i‖ ^ 2 - 2 * ⟪x i - w i, z - w i⟫_ℝ + ‖z - w i‖ ^ 2 := by
          rw [hxiz, norm_sub_sq_real]
        have hin_xw : ⟪x i - w i, z - w i⟫_ℝ = (γ : ℝ) * ⟪g' i, z - w i⟫_ℝ := by
          rw [hxiw, real_inner_smul_left]
        rw [hnsq, hin_xw]
        have hγ0 : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
        have halg :
            (‖x i - w i‖ ^ 2 - 2 * ((γ : ℝ) * ⟪g' i, z - w i⟫_ℝ) + ‖z - w i‖ ^ 2) /
              (2 * (γ : ℝ)) =
            ‖x i - w i‖ ^ 2 / (2 * (γ : ℝ)) - ⟪g' i, z - w i⟫_ℝ +
              ‖z - w i‖ ^ 2 / (2 * (γ : ℝ)) := by
          field_simp
        rw [halg]
        have hnn : 0 ≤ ‖z - w i‖ ^ 2 / (2 * (γ : ℝ)) := by positivity
        linarith
      have hgrad_h : ∀ z : E,
          HasFDerivAt h (innerSL ℝ (L' • (z - TauCeti.proximalMap ψ γ z))) z := fun z ↦ by
        have hg := (TauCeti.hasGradientAt_moreauEnvelope hψ_prop hψ_conv hψ_lsc hγ z).hasFDerivAt
        rwa [hγ_inv] at hg
      have hgrad_f : ∀ z : E,
          HasFDerivAt f (innerSL ℝ (L' • (z - TauCeti.proximalMap ψ γ z) + μ • z)) z := by
        intro z
        have hsum := (hgrad_h z).add (hasFDerivAt_half_mul_norm_sq μ z)
        refine hsum.congr_fderiv ?_
        ext d
        simp only [add_apply, innerSL_apply_apply, inner_add_left]
      have hgrad_f_eq : ∀ z : E,
          gradient f z = L' • (z - TauCeti.proximalMap ψ γ z) + μ • z := fun z ↦
        (hasGradientAt_of_hasFDerivAt_innerSL (hgrad_f z)).gradient
      have hgrad_h_eq : ∀ z : E, gradient h z = L' • (z - TauCeti.proximalMap ψ γ z) := fun z ↦
        (hasGradientAt_of_hasFDerivAt_innerSL (hgrad_h z)).gradient
      have hsmooth_h : TauCeti.HasLipschitzGrad L' h (gradient h) := by
        refine ⟨hL'.le, fun z ↦ by rw [hgrad_h_eq z]; exact hgrad_h z, fun y z ↦ ?_⟩
        have hlip := TauCeti.lipschitzWith_gradient_moreauEnvelope hψ_prop hψ_conv hψ_lsc hγ
        have hdist := hlip.dist_le_mul y z
        rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, hγ_inv] at hdist
      have hcurv_h : HasCurvatureBounds 0 L' h (gradient h) :=
        HasCurvatureBounds.of_strongConvexOn_of_hasLipschitzGrad hL' hL'
          (strongConvexOn_zero.2 (TauCeti.convexOn_moreauEnvelope hψ_prop hψ_conv hψ_lsc hγ))
          hsmooth_h
      refine ⟨f, ?_, fun i ↦ ⟨?_, ?_⟩⟩
      · refine ⟨hL, hμL, fun z ↦ by rw [hgrad_f_eq z]; exact hgrad_f z, ?_, ?_⟩
        · have heq : (fun z : E ↦ f z - μ / 2 * ‖z‖ ^ 2) = h := by
            ext z
            dsimp only [f]
            ring
          rw [heq]
          exact TauCeti.convexOn_moreauEnvelope hψ_prop hψ_conv hψ_lsc hγ
        · have heq : (fun z : E ↦ L / 2 * ‖z‖ ^ 2 - f z) =
              fun z : E ↦ L' / 2 * ‖z‖ ^ 2 - h z := by
            ext z
            dsimp only [f, L']
            ring
          rw [heq]
          exact hcurv_h.convexOn_upper_sub
      · dsimp only [f, h]
        rw [TauCeti.moreauEnvelope_eq_toReal_add_div hψ_prop hψ_conv hψ_lsc hγ (x i),
          hprox i, hψ_wi i, EReal.toReal_coe]
        have hxiw : x i - w i = (1 / L') • g' i := by
          dsimp only [w]
          abel
        rw [hxiw, hγ_coe, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        dsimp only [u, v']
        have halg : ((1 / L') ^ 2 * ‖g' i‖ ^ 2) / (2 * (1 / L')) =
            (1 / (2 * L')) * ‖g' i‖ ^ 2 := by
          field_simp
        rw [halg]
        ring
      · rw [hgrad_f_eq (x i), hprox i]
        have hxiw : x i - w i = (1 / L') • g' i := by
          dsimp only [w]
          abel
        rw [hxiw, smul_smul, mul_one_div_cancel hL'0, one_smul]
        dsimp only [g']
        abel
  · rintro ⟨f, hf, hinterp⟩
    intro i j
    have hsat := hf.satisfiesCurvatureInterpolation x i j
    simp only [Function.comp_apply, (hinterp i).1, (hinterp i).2, (hinterp j).1,
      (hinterp j).2] at hsat
    exact hsat

end CurvatureInterpolation

/-! ### Non-vacuity and sharpness witnesses -/

section CurvatureWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Non-vacuity witness on any nontrivial real Hilbert space: `f x = -(1 / 2) * ‖x‖ ^ 2`
belongs to `F_{-1, 1}` (`HasCurvatureBounds (-1) 1 f (gradient f)`) while failing to be convex on
`Set.univ`. -/
theorem exists_nontrivial_hasCurvatureBounds_negative_lower [Nontrivial E] :
    ∃ f : E → ℝ, HasCurvatureBounds (-1) 1 f (gradient f) ∧ ¬ ConvexOn ℝ Set.univ f := by
  let f : E → ℝ := fun x ↦ -(1 / 2) * ‖x‖ ^ 2
  have hderiv : ∀ x : E, HasFDerivAt f (innerSL ℝ ((-1 : ℝ) • x)) x := fun x ↦ by
    convert hasFDerivAt_half_mul_norm_sq (-1 : ℝ) x using 2
    ring
  have hgrad : ∀ x : E, gradient f x = (-1 : ℝ) • x := fun x ↦
    (hasGradientAt_of_hasFDerivAt_innerSL (hderiv x)).gradient
  refine ⟨f, ⟨by norm_num, by norm_num, fun x ↦ by rw [hgrad x]; exact hderiv x, ?_, ?_⟩, ?_⟩
  · have heq : (fun x : E ↦ f x - (-1 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext x
      dsimp only [f]
      ring
    rw [heq]
    exact convexOn_const (0 : ℝ) convex_univ
  · have heq : (fun x : E ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 - f x) = fun x : E ↦ ‖x‖ ^ 2 := by
      ext x
      dsimp only [f]
      ring
    rw [heq]
    exact convexOn_norm_sq_univ
  · intro hconv
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hmid := hconv.2 (mem_univ v) (mem_univ (-v))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by
      rw [smul_neg, add_neg_cancel]
    rw [hzero] at hmid
    simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      norm_neg, smul_eq_mul] at hmid
    have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
    linarith

/-- Sharpness witness on any nontrivial real Hilbert space: explicit 2-point data
`((0, 0, 0), (v, 0, -‖v‖ ^ 2))` (`v ≠ 0`) violates `SatisfiesCurvatureInterpolation (-1) 1` and
therefore admits no interpolant in `F_{-1, 1}`. -/
theorem not_satisfiesCurvatureInterpolation_witness [Nontrivial E] :
    ∃ (x g : Fin 2 → E) (v : Fin 2 → ℝ),
      ¬ SatisfiesCurvatureInterpolation (-1) 1 x g v ∧
        ∀ f : E → ℝ, HasCurvatureBounds (-1) 1 f (gradient f) →
          ¬ ∀ i : Fin 2, f (x i) = v i ∧ gradient f (x i) = g i := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : Fin 2 → E := ![0, v]
  let g : Fin 2 → E := ![0, 0]
  let val : Fin 2 → ℝ := ![0, -‖v‖ ^ 2]
  have hnot : ¬ SatisfiesCurvatureInterpolation (-1) 1 x g val := by
    intro hsat
    have h10 := hsat 1 0
    simp only [x, g, val, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, inner_zero_left,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add] at h10
    have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
    linarith
  refine ⟨x, g, val, hnot, fun f hf hinterp ↦ hnot fun i j ↦ ?_⟩
  have hsat := hf.satisfiesCurvatureInterpolation x i j
  simp only [Function.comp_apply, (hinterp i).1, (hinterp i).2, (hinterp j).1,
    (hinterp j).2] at hsat
  exact hsat

end CurvatureWitnesses

end Optimization
