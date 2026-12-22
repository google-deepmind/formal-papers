/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.GeneralizedMonotonicity

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth Pseudo-Convex Optimization and Karamardian Equivalences

Domain-agnostic theory of Mangasarian pseudo-convex differentiable potentials `(f, g)` on real
inner product spaces, bridging `ConvexOn`, `GameTheory.IsPseudoMonotoneOperatorOn`, and
`TauCeti.HasLipschitzGrad`:

1. **Pseudo-convexity predicates and algebraic API** (`Optimization.IsPseudoConvexOn`,
   `Optimization.IsPseudoConvex`): subset and global pseudo-convexity with explicit Fréchet
   gradient `g : E → E`, `_def` and `@[simp, grind =] _iff` unfolding lemmas, subset
   monotonicity (`.mono`), positive scalar-weight transfer (`.smul_pos`), and monotone value
   composition (`.comp_monotone`).
2. **Karamardian equivalences and convexity bridges**: every convex function with Fréchet gradient
   `g` on a convex set `K` is pseudo-convex on `K`
   (`ConvexOn.isPseudoConvexOn_of_hasFDerivWithinAt`, `ConvexOn.isPseudoConvex_of_hasFDerivAt`),
   every operator-pseudo-monotone gradient on convex `K` yields pseudo-convexity
   (`isPseudoConvexOn_of_isPseudoMonotoneOperatorOn`), and on `Set.univ`
   global pseudo-convexity is equivalent to global pseudo-monotonicity of the gradient
   (`isPseudoConvex_iff_isPseudoMonotoneOperatorOn`).
3. **Stationarity and anchored Baillon–Haddad bound**: stationary points equal global minimizers
   (`IsPseudoConvexOn.isMinOn_of_eq_zero`, `IsPseudoConvex.isMinOn_iff_eq_zero`), Minty
   monotonicity holds at minimizers, and any globally `L`-smooth pseudo-convex pair `(f, g)` with
   `0 < L` and stationary anchor `g xStar = 0` satisfies the unit-constant anchored Baillon–Haddad
   bound `‖g x‖ ^ 2 ≤ L * ⟪g x, x - xStar⟫_ℝ` (`IsPseudoConvex.norm_sq_le_mul_inner`).
4. **Nontrivial positive and separation witnesses**: on any nontrivial real inner product space `E`,
   `x ↦ 1 - Real.exp (-‖x‖ ^ 2 / 2)` is `1`-smooth, globally pseudo-convex, and has a
   pseudo-monotone gradient yet is neither convex nor monotone-gradient, whereas
   `x ↦ -‖x‖ ^ 2 / 2` is `1`-smooth yet fails both pseudo-convexity and pseudo-monotonicity.

## Main declarations

- `Optimization.IsPseudoConvexOn`, `Optimization.isPseudoConvexOn_def`,
  `Optimization.isPseudoConvexOn_iff`, `Optimization.IsPseudoConvexOn.mono`,
  `Optimization.IsPseudoConvexOn.comp_monotone`, `Optimization.IsPseudoConvexOn.smul_pos`:
  subset pseudo-convexity and algebraic closure properties.
- `Optimization.IsPseudoConvex`, `Optimization.isPseudoConvex_def`,
  `Optimization.isPseudoConvex_iff`, `Optimization.isPseudoConvex_iff_isPseudoConvexOn_univ`,
  `Optimization.IsPseudoConvex.isPseudoConvexOn`: global pseudo-convexity on `Set.univ`.
- `ConvexOn.isPseudoConvexOn_of_hasFDerivWithinAt`, `ConvexOn.isPseudoConvex_of_hasFDerivAt`,
  `Optimization.isPseudoConvexOn_of_isPseudoMonotoneOperatorOn`,
  `Optimization.isPseudoConvex_of_isPseudoMonotoneOperatorOn`,
  `Optimization.isPseudoConvex_iff_isPseudoMonotoneOperatorOn`:
  convex-to-pseudo-convex and Karamardian equivalences.
- `Optimization.IsPseudoConvexOn.isMinOn_of_eq_zero`,
  `Optimization.IsPseudoConvex.isMinOn_iff_eq_zero`,
  `Optimization.IsPseudoConvex.norm_sq_le_mul_inner`,
  `GameTheory.IsPseudoMonotoneOperatorOn.norm_sq_le_mul_inner`:
  stationarity-optimality equivalence and the anchored smooth pseudo-convex Baillon–Haddad bound.
- `Optimization.hasLipschitzGrad_one_sub_exp`, `Optimization.isPseudoConvex_one_sub_exp`,
  `Optimization.isPseudoMonotoneOperatorOn_exp_smul`,
  `Optimization.not_convexOn_one_sub_exp`,
  `Optimization.not_isMonotoneOperatorOn_exp_smul`,
  `Optimization.not_isPseudoConvex_neg_half_norm_sq`,
  `Optimization.not_isPseudoMonotoneOperatorOn_neg`:
  non-convex smooth pseudo-convex and non-pseudo-convex separation witnesses.

## References

* Ting Li, Deren Han, Tanxing Wang, Xingju Cai, *Research on the descent direction of prediction
  correction algorithms for pseudo-convex/convex optimization problems*, arXiv:2512.04575 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization

section PseudoConvexDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mangasarian pseudo-convexity on a subset `K : Set E`: a pair `(f, g)` of an objective
`f : E → ℝ` and gradient field `g : E → E` is pseudo-convex on `K` if for all `x, y ∈ K`,
`0 ≤ ⟪g x, y - x⟫_ℝ` implies `f x ≤ f y`. -/
def IsPseudoConvexOn (K : Set E) (f : E → ℝ) (g : E → E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪g x, y - x⟫_ℝ → f x ≤ f y

/-- Definitional equality for `Optimization.IsPseudoConvexOn`. -/
lemma isPseudoConvexOn_def (K : Set E) (f : E → ℝ) (g : E → E) :
    IsPseudoConvexOn K f g = (∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪g x, y - x⟫_ℝ → f x ≤ f y) :=
  rfl

/-- Characterization of `Optimization.IsPseudoConvexOn`. -/
@[simp, grind =]
lemma isPseudoConvexOn_iff {K : Set E} {f : E → ℝ} {g : E → E} :
    IsPseudoConvexOn K f g ↔ ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪g x, y - x⟫_ℝ → f x ≤ f y :=
  Iff.rfl

/-- Subset antitonicity of `Optimization.IsPseudoConvexOn` in the domain `K`. -/
theorem IsPseudoConvexOn.mono {K₁ K₂ : Set E} {f : E → ℝ} {g : E → E}
    (h : IsPseudoConvexOn K₂ f g) (hsub : K₁ ⊆ K₂) : IsPseudoConvexOn K₁ f g :=
  fun x hx y hy hxy ↦ h x (hsub hx) y (hsub hy) hxy

/-- Monotone post-composition preserves `Optimization.IsPseudoConvexOn`. -/
theorem IsPseudoConvexOn.comp_monotone {K : Set E} {f : E → ℝ} {g : E → E} {ψ : ℝ → ℝ}
    (h : IsPseudoConvexOn K f g) (hψ : Monotone ψ) : IsPseudoConvexOn K (ψ ∘ f) g :=
  fun x hx y hy hxy ↦ hψ (h x hx y hy hxy)

/-- Positive pointwise weight rescaling of `g` preserves `Optimization.IsPseudoConvexOn`. -/
theorem IsPseudoConvexOn.smul_pos {K : Set E} {f : E → ℝ} {g : E → E} {w : E → ℝ}
    (h : IsPseudoConvexOn K f g) (hw : ∀ x ∈ K, 0 < w x) :
    IsPseudoConvexOn K f (fun x ↦ w x • g x) := by
  intro x hx y hy hxy
  rw [real_inner_smul_left] at hxy
  exact h x hx y hy ((mul_nonneg_iff_of_pos_left (hw x hx)).mp hxy)

/-- Global Mangasarian pseudo-convexity of `(f, g)` on `E`: for all `x, y : E`,
`0 ≤ ⟪g x, y - x⟫_ℝ` implies `f x ≤ f y`. -/
def IsPseudoConvex (f : E → ℝ) (g : E → E) : Prop :=
  ∀ x y : E, 0 ≤ ⟪g x, y - x⟫_ℝ → f x ≤ f y

/-- Definitional equality for `Optimization.IsPseudoConvex`. -/
lemma isPseudoConvex_def (f : E → ℝ) (g : E → E) :
    IsPseudoConvex f g = (∀ x y : E, 0 ≤ ⟪g x, y - x⟫_ℝ → f x ≤ f y) :=
  rfl

/-- Characterization of `Optimization.IsPseudoConvex`. -/
@[simp, grind =]
lemma isPseudoConvex_iff {f : E → ℝ} {g : E → E} :
    IsPseudoConvex f g ↔ ∀ x y : E, 0 ≤ ⟪g x, y - x⟫_ℝ → f x ≤ f y :=
  Iff.rfl

/-- Equivalence between `Optimization.IsPseudoConvex` and
`Optimization.IsPseudoConvexOn Set.univ`. -/
theorem isPseudoConvex_iff_isPseudoConvexOn_univ {f : E → ℝ} {g : E → E} :
    IsPseudoConvex f g ↔ IsPseudoConvexOn Set.univ f g := by
  simp [isPseudoConvex_iff, isPseudoConvexOn_iff]

/-- Restriction of global pseudo-convexity to any subset `K : Set E`. -/
theorem IsPseudoConvex.isPseudoConvexOn {f : E → ℝ} {g : E → E}
    (h : IsPseudoConvex f g) (K : Set E) : IsPseudoConvexOn K f g :=
  fun x _ y _ hxy ↦ h x y hxy

/-- Monotone post-composition preserves `Optimization.IsPseudoConvex`. -/
theorem IsPseudoConvex.comp_monotone {f : E → ℝ} {g : E → E} {ψ : ℝ → ℝ}
    (h : IsPseudoConvex f g) (hψ : Monotone ψ) : IsPseudoConvex (ψ ∘ f) g :=
  fun x y hxy ↦ hψ (h x y hxy)

/-- Positive pointwise weight rescaling of `g` preserves `Optimization.IsPseudoConvex`. -/
theorem IsPseudoConvex.smul_pos {f : E → ℝ} {g : E → E} {w : E → ℝ}
    (h : IsPseudoConvex f g) (hw : ∀ x : E, 0 < w x) :
    IsPseudoConvex f (fun x ↦ w x • g x) :=
  isPseudoConvex_iff_isPseudoConvexOn_univ.mpr
    ((h.isPseudoConvexOn Set.univ).smul_pos fun x _ ↦ hw x)

end PseudoConvexDefs

section KaramardianAndConvexBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every convex function `f` with Fréchet gradient `g x` within a convex set `K` at every point of
`K` is pseudo-convex on `K`. -/
theorem _root_.ConvexOn.isPseudoConvexOn_of_hasFDerivWithinAt {K : Set E} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ K f) (hd : ∀ x ∈ K, HasFDerivWithinAt f (innerSL ℝ (g x)) K x) :
    IsPseudoConvexOn K f g := by
  intro x hx y hy hxy
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt hf.1 hd).mp hf y hy x hx
  simp only [innerSL_apply_apply] at htan
  linarith

/-- Every globally convex function `f` with Fréchet gradient `g` everywhere is globally
pseudo-convex. -/
theorem _root_.ConvexOn.isPseudoConvex_of_hasFDerivAt {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    IsPseudoConvex f g :=
  isPseudoConvex_iff_isPseudoConvexOn_univ.mpr
    (hf.isPseudoConvexOn_of_hasFDerivWithinAt fun x _ ↦ (hd x).hasFDerivWithinAt)

/-- If `K : Set E` is convex, `f` has Fréchet gradient `g` at every point of `K`, and `g` is
pseudo-monotone on `K`, then `(f, g)` is pseudo-convex on `K`. -/
theorem isPseudoConvexOn_of_isPseudoMonotoneOperatorOn {K : Set E} (hK : Convex ℝ K)
    {f : E → ℝ} {g : E → E} (hd : ∀ x ∈ K, HasFDerivWithinAt f (innerSL ℝ (g x)) K x)
    (hpm : GameTheory.IsPseudoMonotoneOperatorOn K g) :
    IsPseudoConvexOn K f g := by
  intro x hx y hy hxy
  by_contra! hlt
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ K := fun t ht ↦ by
    have hcomb : γ t = (1 - t) • x + t • y := by dsimp only [γ]; module
    rw [hcomb]
    exact hK hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) K := fun t ht ↦ hγ_mem t ht
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ γ) ⟪g (γ t), y - x⟫_ℝ (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have hline : HasDerivWithinAt γ (y - x) (Set.Icc (0 : ℝ) 1) t := by
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ s • (y - x)) (y - x) (Set.Icc (0 : ℝ) 1) t := by
        simpa using ((hasDerivWithinAt_id t (Set.Icc (0 : ℝ) 1)).smul_const (y - x))
      simpa [γ] using h1.const_add x
    have hf_comp := (hd (γ t) (hγ_mem t ht)).comp_hasDerivWithinAt t hline hγ_maps
    simpa [Function.comp_def, innerSL_apply_apply] using hf_comp
  have hcont : ContinuousOn (f ∘ γ) (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (f ∘ γ) ⟪g (γ t), y - x⟫_ℝ t := fun t ht ↦
    (hφ_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨c, hc_mem, hc_slope⟩ :=
    exists_hasDerivAt_eq_slope (f ∘ γ) (fun t ↦ ⟪g (γ t), y - x⟫_ℝ) zero_lt_one hcont hdiff
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  rw [Function.comp_apply, Function.comp_apply, hγ0, hγ1, sub_zero, div_one] at hc_slope
  have hgw_neg : ⟪g (γ c), y - x⟫_ℝ < 0 := by linarith
  have hc_pos : 0 < c := hc_mem.1
  have hwx : γ c - x = c • (y - x) := by dsimp only [γ]; abel
  have hgxw : 0 ≤ ⟪g x, γ c - x⟫_ℝ := by
    rw [hwx, real_inner_smul_right]
    exact mul_nonneg hc_pos.le hxy
  have hgww := hpm x hx (γ c) (hγ_mem c (Set.Ioo_subset_Icc_self hc_mem)) hgxw
  rw [hwx, real_inner_smul_right] at hgww
  have hc_nonneg : 0 ≤ ⟪g (γ c), y - x⟫_ℝ :=
    (mul_nonneg_iff_of_pos_left hc_pos).mp hgww
  linarith

/-- If `f` is Fréchet differentiable everywhere with gradient `g` and `g` is globally
pseudo-monotone on `Set.univ`, then `(f, g)` is globally pseudo-convex. -/
theorem isPseudoConvex_of_isPseudoMonotoneOperatorOn {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hpm : GameTheory.IsPseudoMonotoneOperatorOn Set.univ g) :
    IsPseudoConvex f g :=
  isPseudoConvex_iff_isPseudoConvexOn_univ.mpr <|
    isPseudoConvexOn_of_isPseudoMonotoneOperatorOn convex_univ
      (fun x _ ↦ (hd x).hasFDerivWithinAt) hpm

/-- **Karamardian's equivalence** for globally differentiable potentials: if `f : E → ℝ` has
Fréchet gradient `g x` at every `x : E`, then `(f, g)` is globally pseudo-convex if and only if `g`
is pseudo-monotone on `Set.univ`. -/
theorem isPseudoConvex_iff_isPseudoMonotoneOperatorOn {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    IsPseudoConvex f g ↔ GameTheory.IsPseudoMonotoneOperatorOn Set.univ g := by
  refine ⟨fun hpc x _ y _ hxy ↦ ?_, isPseudoConvex_of_isPseudoMonotoneOperatorOn hd⟩
  by_contra! hy_neg
  have hyx_pos : 0 < ⟪g y, x - y⟫_ℝ := by
    rw [show x - y = -(y - x) by abel, inner_neg_right]
    linarith
  have hxy_le : f x ≤ f y := hpc x y hxy
  have hyx_le : f y ≤ f x := hpc y x hyx_pos.le
  have hf_eq : f x = f y := le_antisymm hxy_le hyx_le
  let φ : ℝ → ℝ := fun s ↦ f (y + s • (y - x))
  have hline : HasDerivAt (fun s : ℝ ↦ y + s • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add y
  have hfd_y : HasFDerivAt f (innerSL ℝ (g y)) (y + (0 : ℝ) • (y - x)) := by
    simpa only [zero_smul, add_zero] using hd y
  have hφ0 : HasDerivAt φ ⟪g y, y - x⟫_ℝ 0 := by
    simpa [φ, Function.comp_def, innerSL_apply_apply] using hfd_y.comp_hasDerivAt (0 : ℝ) hline
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hφ0).mono_left
    (nhdsWithin_mono _ fun s (hs : s ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hs)
  have hlt_slope : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope φ 0 s < 0 :=
    hslope.eventually (Iio_mem_nhds hy_neg)
  obtain ⟨s, hs_lt, hs_pos⟩ := (hlt_slope.and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := Set.mem_Ioi.mp hs_pos
  rw [slope_def_field, sub_zero] at hs_lt
  have hφ_lt : φ s < φ 0 := by
    have hnum : φ s - φ 0 < 0 := (div_neg_iff.mp hs_lt).elim
      (fun h ↦ absurd h.2 (not_lt.mpr hs0.le)) (fun h ↦ h.1)
    linarith
  have hφ0_val : φ 0 = f y := by simp [φ]
  have hf_lt : f (y + s • (y - x)) < f x := by linarith [hφ_lt, hφ0_val, hf_eq]
  have hdiff_s : (y + s • (y - x)) - x = (1 + s) • (y - x) := by module
  have hinner_s : 0 ≤ ⟪g x, (y + s • (y - x)) - x⟫_ℝ := by
    rw [hdiff_s, real_inner_smul_right]
    exact mul_nonneg (by linarith) hxy
  have hle_s : f x ≤ f (y + s • (y - x)) := hpc x (y + s • (y - x)) hinner_s
  linarith

end KaramardianAndConvexBridges

section StationarityAndBaillonHaddad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any stationary point `g xStar = 0` in `K` of a pseudo-convex pair `(f, g)` on `K` is a global
minimizer of `f` on `K`. -/
theorem IsPseudoConvexOn.isMinOn_of_eq_zero {K : Set E} {f : E → ℝ} {g : E → E}
    (h : IsPseudoConvexOn K f g) {xStar : E} (hxStar : xStar ∈ K) (hg : g xStar = 0) :
    IsMinOn f K xStar :=
  fun y hy ↦ h xStar hxStar y hy (by simp [hg])

/-- On `Set.univ`, a point `xStar` is a global minimizer of a differentiable globally pseudo-convex
pair `(f, g)` if and only if `g xStar = 0`. -/
theorem IsPseudoConvex.isMinOn_iff_eq_zero {f : E → ℝ} {g : E → E}
    (h : IsPseudoConvex f g) (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (xStar : E) :
    IsMinOn f Set.univ xStar ↔ g xStar = 0 := by
  refine ⟨fun hmin ↦ ?_, fun hg ↦
    (h.isPseudoConvexOn Set.univ).isMinOn_of_eq_zero (Set.mem_univ xStar) hg⟩
  have hloc : IsLocalMin f xStar := Eventually.of_forall fun y ↦ hmin (Set.mem_univ y)
  have hf0 := hloc.hasFDerivAt_eq_zero (hd xStar)
  exact innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)

/-- **Anchored Baillon–Haddad bound for smooth pseudo-convex functions**: if `0 < L`, `f : E → ℝ`
has `L`-Lipschitz Fréchet gradient `g`, `(f, g)` is globally pseudo-convex, and `g xStar = 0`, then
`‖g x‖ ^ 2 ≤ L * ⟪g x, x - xStar⟫_ℝ` for every `x : E`. -/
theorem IsPseudoConvex.norm_sq_le_mul_inner {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hpc : IsPseudoConvex f g)
    {xStar : E} (hgxStar : g xStar = 0) (x : E) :
    ‖g x‖ ^ 2 ≤ L * ⟪g x, x - xStar⟫_ℝ := by
  by_cases hg0 : g x = 0
  · simp [hg0]
  · have hg_pos : 0 < ‖g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
    have hpm : GameTheory.IsPseudoMonotoneOperatorOn Set.univ g :=
      (isPseudoConvex_iff_isPseudoMonotoneOperatorOn hsmooth.hasFDerivAt).mp hpc
    have hinner_nn : 0 ≤ ⟪g x, x - xStar⟫_ℝ :=
      hpm xStar (Set.mem_univ xStar) x (Set.mem_univ x) (by simp [hgxStar])
    have hmin : IsMinOn f Set.univ xStar :=
      (hpc.isMinOn_iff_eq_zero hsmooth.hasFDerivAt xStar).mpr hgxStar
    have hdesc : f xStar ≤ f x - ‖g x‖ ^ 2 / (2 * L) := by
      have h1 : f xStar ≤ f (x - L⁻¹ • g x) := hmin (Set.mem_univ _)
      have h2 := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - L⁻¹ • g x)
      have hdiff : (x - L⁻¹ • g x) - x = -(L⁻¹ • g x) := by abel
      rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow] at h2
      have hquad : -(L⁻¹ * ‖g x‖ ^ 2) + L / 2 * ((L⁻¹) ^ 2 * ‖g x‖ ^ 2) =
          -(‖g x‖ ^ 2 / (2 * L)) := by
        have hL0 : L ≠ 0 := hL.ne'
        field_simp
        ring
      linarith
    let t : ℝ := ⟪g x, x - xStar⟫_ℝ / ‖g x‖ ^ 2
    let yProj : E := xStar + t • g x
    have hproj_inner : 0 ≤ ⟪g x, yProj - x⟫_ℝ := by
      have hsplit : yProj - x = -(x - xStar) + t • g x := by dsimp only [yProj]; abel
      rw [hsplit, inner_add_right, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      dsimp only [t]
      rw [div_mul_cancel₀ _ hg_pos.ne']
      linarith
    have hfx_le_proj : f x ≤ f yProj := hpc x yProj hproj_inner
    have hproj_upp : f yProj ≤ f xStar + L / 2 * (⟪g x, x - xStar⟫_ℝ ^ 2 / ‖g x‖ ^ 2) := by
      have h2 := hsmooth.apply_le_add_inner_add_div_norm_sq xStar yProj
      have hdiff : yProj - xStar = t • g x := by dsimp only [yProj]; abel
      rw [hgxStar, inner_zero_left, add_zero, hdiff, norm_smul, mul_pow] at h2
      have hsq_eq : L / 2 * (‖t‖ ^ 2 * ‖g x‖ ^ 2) =
          L / 2 * (⟪g x, x - xStar⟫_ℝ ^ 2 / ‖g x‖ ^ 2) := by
        dsimp only [t]
        rw [Real.norm_eq_abs, sq_abs, div_pow]
        have hg_ne : ‖g x‖ ^ 2 ≠ 0 := hg_pos.ne'
        field_simp
      linarith
    have hchain : ‖g x‖ ^ 2 / (2 * L) ≤ L / 2 * (⟪g x, x - xStar⟫_ℝ ^ 2 / ‖g x‖ ^ 2) := by
      linarith
    have hmul : (‖g x‖ ^ 2) ^ 2 ≤ (L * ⟪g x, x - xStar⟫_ℝ) ^ 2 := by
      have hden : 0 < 2 * L * ‖g x‖ ^ 2 := mul_pos (mul_pos zero_lt_two hL) hg_pos
      have hscaled := mul_le_mul_of_nonneg_left hchain hden.le
      have hl : 2 * L * ‖g x‖ ^ 2 * (‖g x‖ ^ 2 / (2 * L)) = (‖g x‖ ^ 2) ^ 2 := by
        have hL0 : L ≠ 0 := hL.ne'
        field_simp
      have hr : 2 * L * ‖g x‖ ^ 2 * (L / 2 * (⟪g x, x - xStar⟫_ℝ ^ 2 / ‖g x‖ ^ 2)) =
          (L * ⟪g x, x - xStar⟫_ℝ) ^ 2 := by
        have hg_ne : ‖g x‖ ^ 2 ≠ 0 := hg_pos.ne'
        field_simp
      linarith
    exact (sq_le_sq₀ (sq_nonneg _) (mul_nonneg hL.le hinner_nn)).mp hmul

/-- **Anchored Baillon–Haddad bound** stated directly for pseudo-monotone `L`-Lipschitz gradients
`g` of smooth functions `f : E → ℝ` (`0 < L`, `g xStar = 0`). -/
theorem _root_.GameTheory.IsPseudoMonotoneOperatorOn.norm_sq_le_mul_inner {L : ℝ} (hL : 0 < L)
    {f : E → ℝ} {g : E → E} (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hpm : GameTheory.IsPseudoMonotoneOperatorOn Set.univ g)
    {xStar : E} (hgxStar : g xStar = 0) (x : E) :
    ‖g x‖ ^ 2 ≤ L * ⟪g x, x - xStar⟫_ℝ :=
  (isPseudoConvex_of_isPseudoMonotoneOperatorOn hsmooth.hasFDerivAt hpm).norm_sq_le_mul_inner
    hL hsmooth hgxStar x

end StationarityAndBaillonHaddad

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exp_half_norm_sq_deriv (z : E) :
    HasFDerivAt (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2))
      ((-Real.exp (-‖z‖ ^ 2 / 2)) • innerSL ℝ z) z := by
  have hnorm : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have harg : HasFDerivAt (fun x : E ↦ (-1 / 2 : ℝ) * ‖x‖ ^ 2)
      ((-1 / 2 : ℝ) • (2 • innerSL ℝ z)) z :=
    hnorm.const_mul (-1 / 2 : ℝ)
  have harg' : HasFDerivAt (fun x : E ↦ -‖x‖ ^ 2 / 2) (-innerSL ℝ z) z := by
    convert harg using 1
    · ext x; ring
    · ext v; simp [nsmul_eq_mul]; ring
  have hexp := (Real.hasDerivAt_exp (-‖z‖ ^ 2 / 2)).comp_hasFDerivAt z harg'
  refine hexp.congr_fderiv ?_
  ext v
  simp

/-- The bounded smooth potential `x ↦ 1 - Real.exp (-‖x‖ ^ 2 / 2)` with gradient
`x ↦ Real.exp (-‖x‖ ^ 2 / 2) • x` has `1`-Lipschitz gradient on every real inner product
space `E`. -/
theorem hasLipschitzGrad_one_sub_exp :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ 1 - Real.exp (-‖x‖ ^ 2 / 2))
      (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2) • x) := by
  let φ : E → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2 / 2)
  let g : E → E := fun x ↦ φ x • x
  have hd_f : ∀ x : E, HasFDerivAt (fun y : E ↦ 1 - φ y) (innerSL ℝ (g x)) x := fun x ↦ by
    have hd := (exp_half_norm_sq_deriv x).const_sub (1 : ℝ)
    refine hd.congr_fderiv ?_
    ext v
    simp [φ, g]
  have hd_g : ∀ z : E, HasFDerivAt g
      (φ z • ContinuousLinearMap.id ℝ E - (innerSL ℝ z).smulRight (φ z • z)) z := fun z ↦ by
    have h1 := (exp_half_norm_sq_deriv z).smul (hasFDerivAt_id z)
    refine h1.congr_fderiv ?_
    ext v
    simp only [φ, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, neg_smul, neg_apply, innerSL_apply_apply, add_apply,
      id_eq, smul_eq_mul]
    rw [sub_eq_add_neg, add_comm]
    simp only [smul_smul]
    module
  have hbound : ∀ z : E,
      ‖φ z • ContinuousLinearMap.id ℝ E - (innerSL ℝ z).smulRight (φ z • z)‖ ≤ 1 := fun z ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    have hexp_pos : 0 < φ z := Real.exp_pos _
    have hvec : (φ z • ContinuousLinearMap.id ℝ E - (innerSL ℝ z).smulRight (φ z • z)) v =
        φ z • (v - ⟪z, v⟫_ℝ • z) := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      module
    rw [hvec, norm_smul, Real.norm_of_nonneg hexp_pos.le]
    have hsq_norm : ‖v - ⟪z, v⟫_ℝ • z‖ ^ 2 =
        ‖v‖ ^ 2 + (‖z‖ ^ 2 - 2) * ⟪z, v⟫_ℝ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm v z]
      ring
    let u : ℝ := ‖z‖ ^ 2
    have hu_nonneg : 0 ≤ u := sq_nonneg _
    have hsq_le : ‖v - ⟪z, v⟫_ℝ • z‖ ^ 2 ≤ (max 1 (u - 1)) ^ 2 * ‖v‖ ^ 2 := by
      by_cases hu2 : u ≤ 2
      · have hterm : (u - 2) * ⟪z, v⟫_ℝ ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
        have h1 : ‖v - ⟪z, v⟫_ℝ • z‖ ^ 2 ≤ 1 ^ 2 * ‖v‖ ^ 2 := by linarith
        have hmax : (1 : ℝ) ^ 2 ≤ (max 1 (u - 1)) ^ 2 :=
          sq_le_sq₀ zero_le_one (le_trans zero_le_one (le_max_left _ _)) |>.mpr (le_max_left _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right hmax (sq_nonneg _))
      · push Not at hu2
        have hcs : ⟪z, v⟫_ℝ ^ 2 ≤ u * ‖v‖ ^ 2 := by
          have h0 := (sq_le_sq₀ (abs_nonneg ⟪z, v⟫_ℝ)
            (mul_nonneg (norm_nonneg z) (norm_nonneg v))).mpr (abs_real_inner_le_norm z v)
          rw [sq_abs, mul_pow] at h0
          simpa [u] using h0
        have hpos_coeff : 0 ≤ u - 2 := by linarith
        have h1 : ‖v - ⟪z, v⟫_ℝ • z‖ ^ 2 ≤ (u - 1) ^ 2 * ‖v‖ ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hcs hpos_coeff
          linarith
        have hmax : (u - 1) ^ 2 ≤ (max 1 (u - 1)) ^ 2 :=
          sq_le_sq₀ (by linarith) (le_trans zero_le_one (le_max_left _ _)) |>.mpr
            (le_max_right _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right hmax (sq_nonneg _))
    have hnorm_le : ‖v - ⟪z, v⟫_ℝ • z‖ ≤ max 1 (u - 1) * ‖v‖ := by
      have hm : 0 ≤ max 1 (u - 1) * ‖v‖ :=
        mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (norm_nonneg _)
      rw [← mul_pow] at hsq_le
      exact (sq_le_sq₀ (norm_nonneg _) hm).mp hsq_le
    have hexp_bound : max 1 (u - 1) ≤ Real.exp (u / 2) := by
      have htaylor := Real.sum_le_exp_of_nonneg (x := u / 2) (by positivity) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add] at htaylor
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at htaylor
      have hu1 : 1 ≤ Real.exp (u / 2) := Real.one_le_exp (by positivity)
      have hu2 : u - 1 ≤ 1 + u / 2 + (u / 2) ^ 2 / 2 := by
        nlinarith [sq_nonneg (u - 2)]
      exact max_le hu1 (hu2.trans htaylor)
    calc φ z * ‖v - ⟪z, v⟫_ℝ • z‖
        ≤ φ z * (max 1 (u - 1) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hnorm_le hexp_pos.le
      _ ≤ φ z * (Real.exp (u / 2) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_bound (norm_nonneg _))
            hexp_pos.le
      _ = (Real.exp (-u / 2) * Real.exp (u / 2)) * ‖v‖ := by simp only [φ, u]; ring
      _ = ‖v‖ := by
          rw [← Real.exp_add, show -u / 2 + u / 2 = 0 by ring, Real.exp_zero, one_mul]
  have hlip : LipschitzWith 1 g := by
    refine lipschitzWith_of_nnNorm_fderiv_le (fun z ↦ (hd_g z).differentiableAt) fun z ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hd_g z).fderiv]
    exact hbound z
  exact ⟨zero_le_one, hd_f, fun x y ↦ by simpa [dist_eq_norm] using hlip.dist_le_mul x y⟩

/-- The gradient `x ↦ Real.exp (-‖x‖ ^ 2 / 2) • x` is globally pseudo-monotone on every real
inner product space `E`. -/
theorem isPseudoMonotoneOperatorOn_exp_smul :
    GameTheory.IsPseudoMonotoneOperatorOn (Set.univ : Set E)
      (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2) • x) := by
  intro x _ y _ hxy
  rw [real_inner_smul_left] at hxy ⊢
  have hex : 0 ≤ ⟪x, y - x⟫_ℝ := (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp hxy
  have hyn : 0 ≤ ⟪y, y - x⟫_ℝ := by
    have hsplit : ⟪y, y - x⟫_ℝ = ⟪y - x, y - x⟫_ℝ + ⟪x, y - x⟫_ℝ := by
      rw [← inner_add_left, sub_add_cancel]
    rw [hsplit, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖y - x‖]
  exact mul_nonneg (Real.exp_pos _).le hyn

/-- The bounded smooth potential `x ↦ 1 - Real.exp (-‖x‖ ^ 2 / 2)` is globally pseudo-convex on
every real inner product space `E`. -/
theorem isPseudoConvex_one_sub_exp :
    IsPseudoConvex (fun x : E ↦ 1 - Real.exp (-‖x‖ ^ 2 / 2))
      (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2) • x) :=
  isPseudoConvex_of_isPseudoMonotoneOperatorOn hasLipschitzGrad_one_sub_exp.hasFDerivAt
    isPseudoMonotoneOperatorOn_exp_smul

/-- On any nontrivial real inner product space `E`, `x ↦ 1 - Real.exp (-‖x‖ ^ 2 / 2)` is not
convex, separating smooth pseudo-convexity from convexity. -/
theorem not_convexOn_one_sub_exp [Nontrivial E] :
    ¬ ConvexOn ℝ (Set.univ : Set E) (fun x : E ↦ 1 - Real.exp (-‖x‖ ^ 2 / 2)) := by
  intro hconv
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let p : E := (4 / ‖v‖) • v
  have hp_norm : ‖p‖ = 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  have hmid := hconv.2 (Set.mem_univ (0 : E)) (Set.mem_univ p) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hp2_norm : ‖(1 / 2 : ℝ) • (0 : E) + (1 / 2 : ℝ) • p‖ = 2 := by
    rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (by norm_num), hp_norm]
    norm_num
  have hval_mid : 1 - Real.exp (-‖(1 / 2 : ℝ) • (0 : E) + (1 / 2 : ℝ) • p‖ ^ 2 / 2) =
      1 - Real.exp (-2) := by
    rw [hp2_norm]; norm_num
  have hval_p : 1 - Real.exp (-‖p‖ ^ 2 / 2) = 1 - Real.exp (-8) := by
    rw [hp_norm]; norm_num
  have hval_0 : (1 : ℝ) - Real.exp (-‖(0 : E)‖ ^ 2 / 2) = 0 := by simp
  dsimp only [smul_eq_mul] at hmid
  rw [hval_mid, hval_p, hval_0] at hmid
  have hexp2 : Real.exp (-2) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    calc (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
      _ < 2 * 2 := by norm_num
      _ < Real.exp 1 * Real.exp 1 := mul_lt_mul hexp1 hexp1.le (by norm_num) (Real.exp_pos 1).le
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hexp8 : 0 < Real.exp (-8) := Real.exp_pos (-8)
  linarith

/-- On any nontrivial real inner product space `E`, `x ↦ Real.exp (-‖x‖ ^ 2 / 2) • x` is not
monotone, separating pseudo-monotone gradients from monotone gradients. -/
theorem not_isMonotoneOperatorOn_exp_smul [Nontrivial E] :
    ¬ GameTheory.IsMonotoneOperatorOn (Set.univ : Set E)
      (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2) • x) := by
  intro hmono
  exact not_convexOn_one_sub_exp <|
    (convexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
      (fun x _ ↦ hasLipschitzGrad_one_sub_exp.hasFDerivAt x |>.hasFDerivWithinAt)).mpr
      fun x hx y hy ↦ by
        have hm := (GameTheory.isMonotoneOperatorOn_iff.mp hmono) x hx y hy
        simpa only [sub_apply, innerSL_apply_apply,
          ← inner_sub_left] using hm

/-- Negative witness: on any nontrivial real inner product space `E`, the `1`-smooth negative
quadratic potential `x ↦ -‖x‖ ^ 2 / 2` with gradient `-id` is not globally pseudo-convex. -/
theorem not_isPseudoConvex_neg_half_norm_sq [Nontrivial E] :
    ¬ IsPseudoConvex (fun x : E ↦ -‖x‖ ^ 2 / 2) (fun x : E ↦ -x) := by
  intro hpc
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hle := hpc 0 v (by simp)
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div] at hle
  linarith

/-- Negative witness: on any nontrivial real inner product space `E`, the negative identity map
`x ↦ -x` is not pseudo-monotone on `Set.univ`. -/
theorem not_isPseudoMonotoneOperatorOn_neg [Nontrivial E] :
    ¬ GameTheory.IsPseudoMonotoneOperatorOn (Set.univ : Set E) (fun x : E ↦ -x) := by
  intro hpm
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hle := hpm 0 (Set.mem_univ 0) v (Set.mem_univ v) (by simp)
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  simp only [sub_zero, inner_neg_left, real_inner_self_eq_norm_sq] at hle
  linarith

end Witnesses

end Optimization
