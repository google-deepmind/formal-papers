/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.WeaklyConvex

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Strong

/-!
# Strongly Concave Variational Optimality and Parametric Danskin Envelope Differentiability

First-order calculus, variational optimality, existence-uniqueness, and pairwise perturbation
stability for strongly concave functions on real normed and inner product spaces, together with
parametric Danskin envelope differentiability for value functions `x ↦ sSup ((φ x) '' C)`
admitting a continuous maximizer selection near `x₀`.

## Main declarations

* `Optimization.hasGradientAt_iff_hasFDerivAt_innerSL`: bridge between Mathlib `HasGradientAt`
  (via `InnerProductSpace.toDual`) and `HasFDerivAt` via `innerSL ℝ`.
* `Optimization.strongConcaveOn_iff_strongConvexOn_neg`: sign duality
  `StrongConcaveOn C μ f ↔ StrongConvexOn C μ (-f)` on any real normed space.
* `Optimization.le_add_inner_sub_half_of_strongConcaveOn`: first-order quadratic upper bound
  `f y ≤ f x + ⟪gx, y - x⟫_ℝ - (μ / 2) * ‖y - x‖ ^ 2` for strongly concave `f`.
* `Optimization.mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn`: strong antimonotonicity
  `μ * ‖y - x‖ ^ 2 ≤ -⟪gy - gx, y - x⟫_ℝ` of gradients of strongly concave functions.
* `Optimization.inner_sub_nonpos_of_isMaxOn`,
  `Optimization.isMaxOn_iff_variational_of_concaveOn`,
  `Optimization.isMaxOn_univ_iff_grad_eq_zero_of_concaveOn`: first-order variational inequality
  characterization of maximizers over convex sets (and stationarity on `Set.univ`).
* `Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn`: derivative-free quadratic
  growth `(μ / 2) * ‖v - u‖ ^ 2 ≤ f u - f v` at any maximizer of a strongly concave function.
* `Optimization.bddAbove_image_of_strongConcaveOn`,
  `Optimization.existsUnique_isMaxOn_of_strongConcaveOn`: upper boundedness and unique maximizer
  existence on nonempty closed convex subsets of complete real normed spaces for `0 < μ`.
* `Optimization.strongConcaveOn_sub_half_mul_norm_sub_sq_of_isLipschitzGradOn`,
  `Optimization.strongConcaveOn_sub_half_mul_norm_sub_sq_of_hasLipschitzGrad`: proximal quadratic
  regularization turns an `L`-smooth function into a `(p - L)`-strongly concave function.
* `Optimization.mul_norm_sub_le_of_variational_strongConcaveOn`,
  `Optimization.norm_sub_le_of_variational_strongConcaveOn`,
  `Optimization.norm_sub_le_of_isMaxOn_strongConcaveOn`,
  `Optimization.continuousAt_argmax_of_strongConcaveOn`: pairwise perturbation stability and
  argmax continuity for strongly concave parametric problems.
* `Optimization.sSup_image_eq_of_isMaxOn`,
  `Optimization.hasFDerivAt_eval_of_isMaxOn`,
  `Optimization.hasFDerivAt_sSup_of_isMaxOn`,
  `Optimization.hasFDerivAt_eval_innerSL_of_isMaxOn`,
  `Optimization.hasFDerivAt_sSup_innerSL_of_isMaxOn`,
  `Optimization.hasGradientAt_eval_of_isMaxOn`,
  `Optimization.hasGradientAt_sSup_of_isMaxOn`: parametric Danskin envelope differentiability
  (Fréchet derivative, `innerSL` gradient, and Hilbert-space `HasGradientAt`).
* `Optimization.strongConcaveOn_neg_half_norm_sq`,
  `Optimization.existsUnique_isMaxOn_neg_half_norm_sq_witness`,
  `Optimization.not_existsUnique_isMaxOn_zero_witness`,
  `Optimization.danskin_quadratic_envelope_witness`,
  `Optimization.danskin_quadratic_envelope_gradient_witness`: nontrivial positive, sharpness, and
  concrete Danskin envelope witnesses.

## References

* Zhongruo Wang, Krishnakumar Balasubramanian, Shiqian Ma, Meisam Razaviyayn, *Zeroth-Order
  Algorithms for Nonconvex Minimax Problems with Improved Complexities*, arXiv:2001.07819 (2020)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Gradient and Fréchet derivative bridge -/

section GradientBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a complete real inner product space, `HasGradientAt f g x` is equivalent to
`HasFDerivAt f (innerSL ℝ g) x`. -/
theorem hasGradientAt_iff_hasFDerivAt_innerSL {f : E → ℝ} {g x : E} :
    HasGradientAt f g x ↔ HasFDerivAt f (innerSL ℝ g) x := by
  have hdual : InnerProductSpace.toDual ℝ E g = innerSL ℝ g := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hasGradientAt_iff_hasFDerivAt, hdual]

end GradientBridge

/-! ### Strong concavity duality, growth, and existence-uniqueness on normed spaces -/

section NormedStrongConcave

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : Set E} {μ : ℝ} {f : E → ℝ}

/-- Sign duality between `StrongConcaveOn` and `StrongConvexOn` on any real normed space:
`StrongConcaveOn C μ f ↔ StrongConvexOn C μ (-f)`. -/
theorem strongConcaveOn_iff_strongConvexOn_neg :
    StrongConcaveOn C μ f ↔ StrongConvexOn C μ (-f) :=
  ⟨fun h ↦ UniformConcaveOn.neg h, fun h ↦ by
    have h' : StrongConcaveOn C μ (-(-f)) := UniformConvexOn.neg h
    rwa [neg_neg] at h'⟩

/-- Derivative-free quadratic growth at a maximizer of a `μ`-strongly concave function on a real
normed space: if `StrongConcaveOn C μ f`, `u ∈ C`, `v ∈ C`, and `IsMaxOn f C u`, then
`(μ / 2) * ‖v - u‖ ^ 2 ≤ f u - f v`. -/
theorem half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
    (hf : StrongConcaveOn C μ f) {u v : E} (hmax : IsMaxOn f C u) (hu : u ∈ C) (hv : v ∈ C) :
    (μ / 2) * ‖v - u‖ ^ 2 ≤ f u - f v := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) * ((μ / 2) * ‖v - u‖ ^ 2) ≤ f u - f v := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconc := hf.2 hu hv (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmem : (1 - t) • u + t • v ∈ C :=
      hf.1 hu hv (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hle : f ((1 - t) • u + t • v) ≤ f u := hmax hmem
    simp only [smul_eq_mul, norm_sub_rev u v] at hconc
    have hmul : t * ((1 - t) * ((μ / 2) * ‖v - u‖ ^ 2)) ≤ t * (f u - f v) := by linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * ((μ / 2) * ‖v - u‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * ((μ / 2) * ‖v - u‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

/-- Every continuous strongly concave function with `0 < μ` on a convex set `C` is bounded above
on `C`. -/
theorem bddAbove_image_of_strongConcaveOn (hcont : ContinuousOn f C)
    (hf : StrongConcaveOn C μ f) (hμ : 0 < μ) : BddAbove (f '' C) := by
  by_cases hne : C.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hcont x₀ hx₀) 1 zero_lt_one
    set r : ℝ := δ / 2
    have hrpos : 0 < r := half_pos hδpos
    set b : ℝ := 1 / r + μ * r / 2
    refine ⟨max (f x₀ + 1) (f x₀ + b ^ 2 / (2 * μ)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxr : ‖x - x₀‖ ≤ r
    · have hdist : dist x x₀ < δ := by
        rw [dist_eq_norm]
        exact hxr.trans_lt (half_lt_self hδpos)
      have hfx : |f x - f x₀| < 1 := by simpa [Real.dist_eq] using hδ hx hdist
      exact le_max_of_le_left (by linarith [(abs_lt.1 hfx).2])
    · have hgt : r < ‖x - x₀‖ := not_le.1 hxr
      set d : ℝ := ‖x - x₀‖
      have hdpos : 0 < d := hrpos.trans hgt
      set t : ℝ := r / d
      have htpos : 0 < t := div_pos hrpos hdpos
      have htlt : t < 1 := (div_lt_one hdpos).2 hgt
      set z : E := (1 - t) • x₀ + t • x
      have hzC : z ∈ C := hf.1 hx₀ hx (sub_nonneg.2 htlt.le) htpos.le (sub_add_cancel 1 t)
      have hzsub : z - x₀ = t • (x - x₀) := by
        simp only [z, sub_smul, one_smul, smul_sub]
        abel
      have hzdist : dist z x₀ < δ := by
        rw [dist_eq_norm, hzsub, norm_smul, Real.norm_of_nonneg htpos.le]
        have htd : t * d = r := div_mul_cancel₀ r hdpos.ne'
        calc
          t * ‖x - x₀‖ = t * d := rfl
          _ = r := htd
          _ < δ := half_lt_self hδpos
      have hfz : f z < f x₀ + 1 := by
        have hlt : |f z - f x₀| < 1 := by simpa [Real.dist_eq] using hδ hzC hzdist
        linarith [(abs_lt.1 hlt).2]
      have hconc := hf.2 hx₀ hx (sub_nonneg.2 htlt.le) htpos.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul, norm_sub_rev x₀ x] at hconc
      have hdiv : f x - f x₀ + (1 - t) * (μ / 2 * d ^ 2) ≤ 1 / t := by
        have hmul : t * (f x - f x₀ + (1 - t) * (μ / 2 * d ^ 2)) ≤ 1 := by
          have : (1 - t) * f x₀ + t * f x + (1 - t) * t * (μ / 2 * d ^ 2) ≤ f x₀ + 1 :=
            hconc.trans hfz.le
          linarith
        exact (le_div_iff₀' htpos).2 hmul
      have hinv : 1 / t = d / r := by simp [t]
      have hquad : (1 - t) * d ^ 2 = d ^ 2 - r * d := by
        have htd : t * d = r := div_mul_cancel₀ r hdpos.ne'
        calc
          (1 - t) * d ^ 2 = d ^ 2 - (t * d) * d := by ring
          _ = d ^ 2 - r * d := by rw [htd]
      have hbd : f x - f x₀ ≤ b * d - (μ / 2) * d ^ 2 := by
        have hmul : (1 - t) * (μ / 2 * d ^ 2) = (μ / 2) * (d ^ 2 - r * d) := by
          rw [← hquad]; ring
        have hsub : d / r - (μ / 2) * (d ^ 2 - r * d) = b * d - (μ / 2) * d ^ 2 := by
          simp only [b]; ring
        linarith
      have hsq : b * d - (μ / 2) * d ^ 2 ≤ b ^ 2 / (2 * μ) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * μ)]
        nlinarith [sq_nonneg (b - μ * d)]
      exact le_max_of_le_right (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.image_empty]
    exact bddAbove_empty

/-- **Existence and uniqueness of a maximizer** for a continuous strongly concave function
(`0 < μ`) on a nonempty closed convex subset `C` of a complete real normed space. -/
theorem existsUnique_isMaxOn_of_strongConcaveOn [CompleteSpace E]
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hcont : ContinuousOn f C)
    (hf : StrongConcaveOn C μ f) (hμ : 0 < μ) :
    ∃! u, u ∈ C ∧ IsMaxOn f C u := by
  have hbdd : BddAbove (f '' C) := bddAbove_image_of_strongConcaveOn hcont hf hμ
  set M : ℝ := sSup (f '' C)
  have himg_ne : (f '' C).Nonempty := hCne.image f
  have hstep : ∀ n : ℕ, ∃ x ∈ C, M - 1 / ((n : ℝ) + 1) < f x := by
    intro n
    have hlt : M - 1 / ((n : ℝ) + 1) < M := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := exists_lt_of_lt_csSup himg_ne hlt
    exact ⟨x, hx, hy⟩
  choose u huC huM using hstep
  have hu_le : ∀ n : ℕ, f (u n) ≤ M := fun n ↦ le_csSup hbdd ⟨u n, huC n, rfl⟩
  have hmid : ∀ m n : ℕ, (μ / 8) * ‖u m - u n‖ ^ 2 ≤ M - (f (u m) + f (u n)) / 2 := by
    intro m n
    have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hconc := hf.2 (huC m) (huC n) (by norm_num) (by norm_num) hhalf
    have hmem : (1 / 2 : ℝ) • u m + (1 / 2 : ℝ) • u n ∈ C :=
      hf.1 (huC m) (huC n) (by norm_num) (by norm_num) hhalf
    have hleM : f ((1 / 2 : ℝ) • u m + (1 / 2 : ℝ) • u n) ≤ M :=
      le_csSup hbdd ⟨_, hmem, rfl⟩
    simp only [smul_eq_mul] at hconc
    linarith
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < (μ / 8) * ε ^ 2)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hsq : (μ / 8) * ‖u m - u n‖ ^ 2 < (μ / 8) * ε ^ 2 := by
      have h1 := hmid m n
      have h2 := huM m
      have h3 := huM n
      linarith
    have hlt_sq : ‖u m - u n‖ ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left hsq (by positivity : (0 : ℝ) ≤ μ / 8)
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (u m - u n)]
  obtain ⟨uStar, htend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have huStar : uStar ∈ C := hCclosed.mem_of_tendsto htend (Eventually.of_forall huC)
  have hf_tend : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f uStar)) :=
    (hcont uStar huStar).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u htend (Eventually.of_forall huC))
  have hlow_tend : Tendsto (fun n : ℕ ↦ M - 1 / ((n : ℝ) + 1)) atTop (𝓝 M) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := M)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hf_tendM : Tendsto (fun n ↦ f (u n)) atTop (𝓝 M) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend tendsto_const_nhds
      (fun n ↦ (huM n).le) hu_le
  have hfuStar : f uStar = M := tendsto_nhds_unique hf_tend hf_tendM
  have hmax : IsMaxOn f C uStar := fun v hv ↦ by
    rw [hfuStar]
    exact le_csSup hbdd ⟨v, hv, rfl⟩
  refine ⟨uStar, ⟨huStar, hmax⟩, fun v ⟨hvC, hvmax⟩ ↦ ?_⟩
  have hgrow := half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn hf hmax huStar hvC
  have hle : f uStar ≤ f v := hvmax huStar
  have hsq : ‖v - uStar‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm : ‖v - uStar‖ = 0 := by nlinarith [norm_nonneg (v - uStar)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)

end NormedStrongConcave

/-! ### First-order strong concavity, variational optimality, and stability on Hilbert spaces -/

section InnerProductStrongConcave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C : Set E} {μ L : ℝ} {f f₁ f₂ : E → ℝ} {g : E → E}

/-- **First-order quadratic upper bound** for strongly concave functions: if
`StrongConcaveOn C μ f`, `x, y ∈ C`, and `HasFDerivAt f (innerSL ℝ gx) x`, then
`f y ≤ f x + ⟪gx, y - x⟫_ℝ - (μ / 2) * ‖y - x‖ ^ 2`. -/
theorem le_add_inner_sub_half_of_strongConcaveOn
    (hf : StrongConcaveOn C μ f) {x y gx : E} (hx : x ∈ C) (hy : y ∈ C)
    (hd : HasFDerivAt f (innerSL ℝ gx) x) :
    f y ≤ f x + ⟪gx, y - x⟫_ℝ - (μ / 2) * ‖y - x‖ ^ 2 := by
  have hneg : StrongConvexOn C μ (-f) := strongConcaveOn_iff_strongConvexOn_neg.1 hf
  have hle := hneg.add_add_le_of_hasFDerivWithinAt hx hy hd.neg.hasFDerivWithinAt
  simp only [Pi.neg_apply, neg_apply, innerSL_apply_apply] at hle
  linarith

/-- **Strong antimonotonicity** of gradients of a `μ`-strongly concave function:
`μ * ‖y - x‖ ^ 2 ≤ -⟪gy - gx, y - x⟫_ℝ`. -/
theorem mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn
    (hf : StrongConcaveOn C μ f) {x y gx gy : E} (hx : x ∈ C) (hy : y ∈ C)
    (hdx : HasFDerivAt f (innerSL ℝ gx) x) (hdy : HasFDerivAt f (innerSL ℝ gy) y) :
    μ * ‖y - x‖ ^ 2 ≤ -⟪gy - gx, y - x⟫_ℝ := by
  have h1 := le_add_inner_sub_half_of_strongConcaveOn hf hx hy hdx
  have h2 := le_add_inner_sub_half_of_strongConcaveOn hf hy hx hdy
  have hrev : x - y = -(y - x) := by abel
  rw [hrev, inner_neg_right, norm_neg] at h2
  rw [inner_sub_left]
  linarith

/-- **First-order necessary variational inequality**: if `C` is convex, `u ∈ C` maximizes `f`
on `C`, and `HasFDerivAt f (innerSL ℝ gu) u`, then `⟪gu, v - u⟫_ℝ ≤ 0` for all `v ∈ C`. -/
theorem inner_sub_nonpos_of_isMaxOn (hC : Convex ℝ C) {u gu : E}
    (hmax : IsMaxOn f C u) (hu : u ∈ C) (hd : HasFDerivAt f (innerSL ℝ gu) u) :
    ∀ v ∈ C, ⟪gu, v - u⟫_ℝ ≤ 0 := by
  intro v hv
  set φ : ℝ → ℝ := fun t ↦ f (u + t • (v - u))
  have hpath : HasDerivAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v - u)).const_add u
  have hφ : HasDerivAt φ ⟪gu, v - u⟫_ℝ 0 := by
    have hd0 : HasFDerivAt f (innerSL ℝ gu) (u + (0 : ℝ) • (v - u)) := by
      simpa only [zero_smul, add_zero] using hd
    simpa [φ, Function.comp_def] using hd0.comp_hasDerivAt (0 : ℝ) hpath
  have hslope_tend : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪gu, v - u⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hφ.hasDerivWithinAt
  have hnonpos : ∀ᶠ t : ℝ in 𝓝[>] 0, slope φ 0 t ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : u + t • (v - u) ∈ C := hC.add_smul_sub_mem hu hv (Ioo_subset_Icc_self ht)
    have hle : f (u + t • (v - u)) ≤ f u := hmax hmem
    simp only [slope_def_field, φ, sub_zero, zero_smul, add_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) ht.1.le
  exact le_of_tendsto hslope_tend hnonpos

/-- **First-order variational characterization** of maximizers of a concave function on a convex
set `C`: `IsMaxOn f C u ↔ ∀ v ∈ C, ⟪gu, v - u⟫_ℝ ≤ 0`. -/
theorem isMaxOn_iff_variational_of_concaveOn
    (hf : ConcaveOn ℝ C f) {u gu : E} (hu : u ∈ C) (hd : HasFDerivAt f (innerSL ℝ gu) u) :
    IsMaxOn f C u ↔ ∀ v ∈ C, ⟪gu, v - u⟫_ℝ ≤ 0 := by
  refine ⟨fun hmax ↦ inner_sub_nonpos_of_isMaxOn hf.1 hmax hu hd, fun hvi v hv ↦ ?_⟩
  have hsc : StrongConcaveOn C 0 f := strongConcaveOn_zero.2 hf
  have hle := le_add_inner_sub_half_of_strongConcaveOn hsc hu hv hd
  simp only [zero_div, zero_mul, sub_zero] at hle
  change f v ≤ f u
  linarith [hvi v hv]

/-- Unconstrained first-order characterization for concave functions on `Set.univ`:
`IsMaxOn f Set.univ u ↔ gu = 0`. -/
theorem isMaxOn_univ_iff_grad_eq_zero_of_concaveOn
    (hf : ConcaveOn ℝ univ f) {u gu : E} (hd : HasFDerivAt f (innerSL ℝ gu) u) :
    IsMaxOn f univ u ↔ gu = 0 := by
  rw [isMaxOn_iff_variational_of_concaveOn hf (mem_univ u) hd]
  refine ⟨fun h ↦ ?_, fun h v _ ↦ by simp [h]⟩
  have hle := h (u + gu) (mem_univ _)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hle
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg gu])

/-- Proximal quadratic regularization of a domain-restricted `L`-smooth function `f` on convex `C`:
for any `p : ℝ` and center `y : E`, `v ↦ f v - (p / 2) * ‖v - y‖ ^ 2` is `(p - L)`-strongly concave
on `C`. -/
theorem strongConcaveOn_sub_half_mul_norm_sub_sq_of_isLipschitzGradOn
    (h : PaperLib.Optimization.IsLipschitzGradOn L f g C) (hC : Convex ℝ C) (p : ℝ) (y : E) :
    StrongConcaveOn C (p - L) (fun v ↦ f v - (p / 2) * ‖v - y‖ ^ 2) := by
  have hsc := (h.isWeaklyConvexOn_neg hC).strongConvexOn_add_mul_norm_sub_sq (μ := p / 2) y
  rw [show 2 * (p / 2) - L = p - L by ring] at hsc
  refine strongConcaveOn_iff_strongConvexOn_neg.2 ?_
  have heq : (fun v ↦ (-f) v + p / 2 * ‖v - y‖ ^ 2) = -(fun v ↦ f v - (p / 2) * ‖v - y‖ ^ 2) := by
    funext v
    simp only [Pi.neg_apply]
    ring
  rwa [← heq]

/-- Global `HasLipschitzGrad` specialization of proximal quadratic strong concavity on `Set.univ`:
for any `p : ℝ` and center `y : E`, `v ↦ f v - (p / 2) * ‖v - y‖ ^ 2` is `(p - L)`-strongly concave
on `Set.univ`. -/
theorem strongConcaveOn_sub_half_mul_norm_sub_sq_of_hasLipschitzGrad
    (h : TauCeti.HasLipschitzGrad L f g) (p : ℝ) (y : E) :
    StrongConcaveOn univ (p - L) (fun v ↦ f v - (p / 2) * ‖v - y‖ ^ 2) :=
  strongConcaveOn_sub_half_mul_norm_sub_sq_of_isLipschitzGradOn
    (PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2 h) convex_univ p y

/-- **Pairwise variational stability (multiplicative form)**: if `f₁` is `μ`-strongly concave on `C`
with gradients `g₁u₁`, `g₁u₂` at `u₁, u₂ ∈ C` satisfying the variational inequalities
`∀ v ∈ C, ⟪g₁u₁, v - u₁⟫_ℝ ≤ 0` and `∀ v ∈ C, ⟪g₂u₂, v - u₂⟫_ℝ ≤ 0`, then
`μ * ‖u₁ - u₂‖ ≤ ‖g₁u₂ - g₂u₂‖`. -/
theorem mul_norm_sub_le_of_variational_strongConcaveOn
    (hf₁ : StrongConcaveOn C μ f₁) {u₁ u₂ g₁u₁ g₁u₂ g₂u₂ : E}
    (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C)
    (hd₁ : HasFDerivAt f₁ (innerSL ℝ g₁u₁) u₁) (hd₂ : HasFDerivAt f₁ (innerSL ℝ g₁u₂) u₂)
    (hvi₁ : ∀ v ∈ C, ⟪g₁u₁, v - u₁⟫_ℝ ≤ 0) (hvi₂ : ∀ v ∈ C, ⟪g₂u₂, v - u₂⟫_ℝ ≤ 0) :
    μ * ‖u₁ - u₂‖ ≤ ‖g₁u₂ - g₂u₂‖ := by
  by_cases heq : u₁ = u₂
  · simp [heq]
  · have hpos : 0 < ‖u₁ - u₂‖ := norm_pos_iff.2 (sub_ne_zero.2 heq)
    have ham := mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn hf₁ hu₁ hu₂ hd₁ hd₂
    rw [norm_sub_rev u₂ u₁] at ham
    have h1 : ⟪g₁u₁, u₂ - u₁⟫_ℝ ≤ 0 := hvi₁ u₂ hu₂
    have h2 : ⟪g₂u₂, u₁ - u₂⟫_ℝ ≤ 0 := hvi₂ u₁ hu₁
    have hneg : -⟪g₁u₂ - g₁u₁, u₂ - u₁⟫_ℝ =
        ⟪g₁u₁, u₂ - u₁⟫_ℝ + ⟪g₁u₂ - g₂u₂, u₁ - u₂⟫_ℝ + ⟪g₂u₂, u₁ - u₂⟫_ℝ := by
      have hrev : u₂ - u₁ = -(u₁ - u₂) := by abel
      rw [inner_sub_left, inner_sub_left, hrev, inner_neg_right, inner_neg_right]
      ring
    have hcs : ⟪g₁u₂ - g₂u₂, u₁ - u₂⟫_ℝ ≤ ‖g₁u₂ - g₂u₂‖ * ‖u₁ - u₂‖ :=
      real_inner_le_norm (g₁u₂ - g₂u₂) (u₁ - u₂)
    have hsq : μ * ‖u₁ - u₂‖ * ‖u₁ - u₂‖ ≤ ‖g₁u₂ - g₂u₂‖ * ‖u₁ - u₂‖ := by
      have : μ * ‖u₁ - u₂‖ ^ 2 ≤ ‖g₁u₂ - g₂u₂‖ * ‖u₁ - u₂‖ := by linarith
      simpa only [sq, mul_assoc] using this
    exact le_of_mul_le_mul_right hsq hpos

/-- **Pairwise variational stability (divided form)**: under `0 < μ`,
`‖u₁ - u₂‖ ≤ ‖g₁u₂ - g₂u₂‖ / μ`. -/
theorem norm_sub_le_of_variational_strongConcaveOn
    (hμ : 0 < μ) (hf₁ : StrongConcaveOn C μ f₁) {u₁ u₂ g₁u₁ g₁u₂ g₂u₂ : E}
    (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C)
    (hd₁ : HasFDerivAt f₁ (innerSL ℝ g₁u₁) u₁) (hd₂ : HasFDerivAt f₁ (innerSL ℝ g₁u₂) u₂)
    (hvi₁ : ∀ v ∈ C, ⟪g₁u₁, v - u₁⟫_ℝ ≤ 0) (hvi₂ : ∀ v ∈ C, ⟪g₂u₂, v - u₂⟫_ℝ ≤ 0) :
    ‖u₁ - u₂‖ ≤ ‖g₁u₂ - g₂u₂‖ / μ := by
  rw [le_div_iff₀' hμ]
  exact mul_norm_sub_le_of_variational_strongConcaveOn hf₁ hu₁ hu₂ hd₁ hd₂ hvi₁ hvi₂

/-- **Pairwise maximizer stability**: if `f₁` is `μ`-strongly concave (`0 < μ`) on `C`, `u₁`
maximizes `f₁` on `C`, and `u₂` maximizes `f₂` on `C`, then `‖u₁ - u₂‖ ≤ ‖g₁u₂ - g₂u₂‖ / μ`. -/
theorem norm_sub_le_of_isMaxOn_strongConcaveOn
    (hμ : 0 < μ) (hf₁ : StrongConcaveOn C μ f₁) {u₁ u₂ g₁u₁ g₁u₂ g₂u₂ : E}
    (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C)
    (hmax₁ : IsMaxOn f₁ C u₁) (hmax₂ : IsMaxOn f₂ C u₂)
    (hd₁ : HasFDerivAt f₁ (innerSL ℝ g₁u₁) u₁) (hd₂ : HasFDerivAt f₁ (innerSL ℝ g₁u₂) u₂)
    (hd₂' : HasFDerivAt f₂ (innerSL ℝ g₂u₂) u₂) :
    ‖u₁ - u₂‖ ≤ ‖g₁u₂ - g₂u₂‖ / μ :=
  norm_sub_le_of_variational_strongConcaveOn hμ hf₁ hu₁ hu₂ hd₁ hd₂
    (inner_sub_nonpos_of_isMaxOn hf₁.1 hmax₁ hu₁ hd₁)
    (inner_sub_nonpos_of_isMaxOn hf₁.1 hmax₂ hu₂ hd₂')

/-- **Continuity of the argmax selection**: for a parametric family `φ : X → E → ℝ` that is
uniformly `μ`-strongly concave (`0 < μ`) on `C` near `x₀`, if `u x` maximizes `φ x` on `C` near `x₀`
and the partial gradient `x ↦ gy x (u x₀)` at the fixed maximizer `u x₀` is continuous at `x₀`,
then `ContinuousAt u x₀`. -/
theorem continuousAt_argmax_of_strongConcaveOn {X : Type*} [TopologicalSpace X]
    {φ : X → E → ℝ} {gy : X → E → E} {u : X → E} {x₀ : X}
    (hμ : 0 < μ)
    (hu_max : ∀ᶠ x in 𝓝 x₀, u x ∈ C ∧ IsMaxOn (φ x) C (u x))
    (hconc : ∀ᶠ x in 𝓝 x₀, StrongConcaveOn C μ (φ x))
    (hdy : ∀ᶠ x in 𝓝 x₀,
      HasFDerivAt (φ x) (innerSL ℝ (gy x (u x))) (u x) ∧
      HasFDerivAt (φ x) (innerSL ℝ (gy x (u x₀))) (u x₀))
    (hgy_cont : ContinuousAt (fun x ↦ gy x (u x₀)) x₀) :
    ContinuousAt u x₀ := by
  have hu₀ := hu_max.self_of_nhds
  have hdy₀ := hdy.self_of_nhds
  have hbound : ∀ᶠ x in 𝓝 x₀, ‖u x - u x₀‖ ≤ ‖gy x (u x₀) - gy x₀ (u x₀)‖ / μ := by
    filter_upwards [hu_max, hconc, hdy] with x hx hc hd
    exact norm_sub_le_of_isMaxOn_strongConcaveOn hμ hc hx.1 hu₀.1 hx.2 hu₀.2 hd.1 hd.2 hdy₀.1
  have hrhs : Tendsto (fun x ↦ ‖gy x (u x₀) - gy x₀ (u x₀)‖ / μ) (𝓝 x₀) (𝓝 0) := by
    have hsub : Tendsto (fun x ↦ gy x (u x₀) - gy x₀ (u x₀)) (𝓝 x₀) (𝓝 0) := by
      simpa only [sub_self] using hgy_cont.tendsto.sub (tendsto_const_nhds (x := gy x₀ (u x₀)))
    simpa only [norm_zero, zero_div] using hsub.norm.div_const μ
  have hnorm : Tendsto (fun x ↦ ‖u x - u x₀‖) (𝓝 x₀) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hrhs
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm

end InnerProductStrongConcave

/-! ### Parametric Danskin envelope differentiability -/

section DanskinEnvelope

/-- At any maximizer `u ∈ C` of `f : Y → ℝ` over `C`, `sSup (f '' C) = f u`. -/
theorem sSup_image_eq_of_isMaxOn {Y : Type*} {C : Set Y} {f : Y → ℝ} {u : Y}
    (hu : u ∈ C) (hmax : IsMaxOn f C u) : sSup (f '' C) = f u :=
  IsGreatest.csSup_eq ⟨⟨u, hu, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmax hv⟩

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y]

/-- **Parametric Danskin envelope theorem (evaluation form)**: if `u` selects maximizers of
`φ x` on `C` near `x₀`, `u` is continuous at `x₀`, and `x ↦ φ x y` has Fréchet derivative `dx x y`
near `(x₀, u x₀)` with `(x, y) ↦ dx x y` continuous at `(x₀, u x₀)`, then
`HasFDerivAt (fun x ↦ φ x (u x)) (dx x₀ (u x₀)) x₀`. -/
theorem hasFDerivAt_eval_of_isMaxOn {C : Set Y} {φ : X → Y → ℝ} {dx : X → Y → (X →L[ℝ] ℝ)}
    {u : X → Y} {x₀ : X}
    (hu_max : ∀ᶠ x in 𝓝 x₀, u x ∈ C ∧ IsMaxOn (φ x) C (u x))
    (hu_cont : ContinuousAt u x₀)
    (hφ : ∀ᶠ p in 𝓝 (x₀, u x₀), HasFDerivAt (fun x ↦ φ x p.2) (dx p.1 p.2) p.1)
    (hdx_cont : ContinuousAt (fun p : X × Y ↦ dx p.1 p.2) (x₀, u x₀)) :
    HasFDerivAt (fun x ↦ φ x (u x)) (dx x₀ (u x₀)) x₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hu₀ : u x₀ ∈ C ∧ IsMaxOn (φ x₀) C (u x₀) := hu_max.self_of_nhds
  have hφ₀ : HasFDerivAt (fun x ↦ φ x (u x₀)) (dx x₀ (u x₀)) x₀ := hφ.self_of_nhds
  have hlow_ev : ∀ᶠ x in 𝓝 x₀,
      ‖φ x (u x₀) - φ x₀ (u x₀) - dx x₀ (u x₀) (x - x₀)‖ ≤ ε * ‖x - x₀‖ :=
    (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hφ₀)) hε
  have hdx_ev : ∀ᶠ p in 𝓝 (x₀, u x₀), ‖dx p.1 p.2 - dx x₀ (u x₀)‖ < ε := by
    have hball : Metric.ball (dx x₀ (u x₀)) ε ∈ 𝓝 (dx x₀ (u x₀)) := Metric.ball_mem_nhds _ hε
    filter_upwards [hdx_cont.preimage_mem_nhds hball] with p hp
    simpa [Metric.mem_ball, dist_eq_norm] using hp
  have hprod : ∀ᶠ p in 𝓝 x₀ ×ˢ 𝓝 (u x₀),
      HasFDerivAt (fun w ↦ φ w p.2) (dx p.1 p.2) p.1 ∧ ‖dx p.1 p.2 - dx x₀ (u x₀)‖ < ε := by
    rw [← nhds_prod_eq]
    exact hφ.and hdx_ev
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 hprod
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.1 hU
  have hball_mem : Metric.ball x₀ δ ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hδpos
  have huV : ∀ᶠ x in 𝓝 x₀, u x ∈ V := hu_cont.preimage_mem_nhds hV
  filter_upwards [hu_max, hlow_ev, hball_mem, huV] with x hxmax hlow hxball huxV
  have hlower : -(ε * ‖x - x₀‖) ≤ φ x (u x) - φ x₀ (u x₀) - dx x₀ (u x₀) (x - x₀) := by
    have hle : φ x (u x₀) ≤ φ x (u x) := hxmax.2 hu₀.1
    rw [Real.norm_eq_abs] at hlow
    linarith [(abs_le.1 hlow).1]
  have hupper : φ x (u x) - φ x₀ (u x₀) - dx x₀ (u x₀) (x - x₀) ≤ ε * ‖x - x₀‖ := by
    let ψ : X → ℝ := fun w ↦ φ w (u x) - dx x₀ (u x₀) w
    have hψ_deriv : ∀ z ∈ Metric.ball x₀ δ,
        HasFDerivWithinAt ψ (dx z (u x) - dx x₀ (u x₀)) (Metric.ball x₀ δ) z := by
      intro z hz
      have hp := hUV (Set.mk_mem_prod (hδsub hz) huxV)
      exact (hp.1.sub (dx x₀ (u x₀)).hasFDerivAt).hasFDerivWithinAt
    have hψ_bound : ∀ z ∈ Metric.ball x₀ δ, ‖dx z (u x) - dx x₀ (u x₀)‖ ≤ ε := fun z hz ↦
      (hUV (Set.mk_mem_prod (hδsub hz) huxV)).2.le
    have hmvt := (convex_ball x₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hψ_deriv hψ_bound (Metric.mem_ball_self hδpos) hxball
    have hψdiff : ψ x - ψ x₀ = φ x (u x) - φ x₀ (u x) - dx x₀ (u x₀) (x - x₀) := by
      simp only [ψ, map_sub]
      ring
    rw [hψdiff, Real.norm_eq_abs] at hmvt
    have hmax0 : φ x₀ (u x) ≤ φ x₀ (u x₀) := hu₀.2 hxmax.1
    linarith [(abs_le.1 hmvt).2]
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨hlower, hupper⟩

/-- **Parametric Danskin envelope theorem (`sSup` form)**: under the hypotheses of
`hasFDerivAt_eval_of_isMaxOn`, the supremum value function `x ↦ sSup ((φ x) '' C)` is Fréchet
differentiable at `x₀` with derivative `dx x₀ (u x₀)`. -/
theorem hasFDerivAt_sSup_of_isMaxOn {C : Set Y} {φ : X → Y → ℝ} {dx : X → Y → (X →L[ℝ] ℝ)}
    {u : X → Y} {x₀ : X}
    (hu_max : ∀ᶠ x in 𝓝 x₀, u x ∈ C ∧ IsMaxOn (φ x) C (u x))
    (hu_cont : ContinuousAt u x₀)
    (hφ : ∀ᶠ p in 𝓝 (x₀, u x₀), HasFDerivAt (fun x ↦ φ x p.2) (dx p.1 p.2) p.1)
    (hdx_cont : ContinuousAt (fun p : X × Y ↦ dx p.1 p.2) (x₀, u x₀)) :
    HasFDerivAt (fun x ↦ sSup ((φ x) '' C)) (dx x₀ (u x₀)) x₀ := by
  have heq : (fun x ↦ sSup ((φ x) '' C)) =ᶠ[𝓝 x₀] (fun x ↦ φ x (u x)) := by
    filter_upwards [hu_max] with x hx
    exact sSup_image_eq_of_isMaxOn hx.1 hx.2
  exact (hasFDerivAt_eval_of_isMaxOn hu_max hu_cont hφ hdx_cont).congr_of_eventuallyEq heq

end DanskinEnvelope

section DanskinInnerProduct

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [TopologicalSpace Y]

/-- Inner-product-space Danskin theorem (evaluation form, without `[CompleteSpace X]`):
`HasFDerivAt (fun x ↦ φ x (u x)) (innerSL ℝ (gx x₀ (u x₀))) x₀`. -/
theorem hasFDerivAt_eval_innerSL_of_isMaxOn {C : Set Y} {φ : X → Y → ℝ} {gx : X → Y → X}
    {u : X → Y} {x₀ : X}
    (hu_max : ∀ᶠ x in 𝓝 x₀, u x ∈ C ∧ IsMaxOn (φ x) C (u x))
    (hu_cont : ContinuousAt u x₀)
    (hφ : ∀ᶠ p in 𝓝 (x₀, u x₀), HasFDerivAt (fun x ↦ φ x p.2) (innerSL ℝ (gx p.1 p.2)) p.1)
    (hgx_cont : ContinuousAt (fun p : X × Y ↦ gx p.1 p.2) (x₀, u x₀)) :
    HasFDerivAt (fun x ↦ φ x (u x)) (innerSL ℝ (gx x₀ (u x₀))) x₀ :=
  hasFDerivAt_eval_of_isMaxOn (dx := fun x y ↦ innerSL ℝ (gx x y)) hu_max hu_cont hφ
    ((innerSL ℝ).continuous.continuousAt.comp hgx_cont)

/-- Inner-product-space Danskin theorem (`sSup` form, without `[CompleteSpace X]`):
`HasFDerivAt (fun x ↦ sSup ((φ x) '' C)) (innerSL ℝ (gx x₀ (u x₀))) x₀`. -/
theorem hasFDerivAt_sSup_innerSL_of_isMaxOn {C : Set Y} {φ : X → Y → ℝ} {gx : X → Y → X}
    {u : X → Y} {x₀ : X}
    (hu_max : ∀ᶠ x in 𝓝 x₀, u x ∈ C ∧ IsMaxOn (φ x) C (u x))
    (hu_cont : ContinuousAt u x₀)
    (hφ : ∀ᶠ p in 𝓝 (x₀, u x₀), HasFDerivAt (fun x ↦ φ x p.2) (innerSL ℝ (gx p.1 p.2)) p.1)
    (hgx_cont : ContinuousAt (fun p : X × Y ↦ gx p.1 p.2) (x₀, u x₀)) :
    HasFDerivAt (fun x ↦ sSup ((φ x) '' C)) (innerSL ℝ (gx x₀ (u x₀))) x₀ :=
  hasFDerivAt_sSup_of_isMaxOn (dx := fun x y ↦ innerSL ℝ (gx x y)) hu_max hu_cont hφ
    ((innerSL ℝ).continuous.continuousAt.comp hgx_cont)

/-- Hilbert-space Danskin theorem (evaluation form via `HasGradientAt`):
`HasGradientAt (fun x ↦ φ x (u x)) (gx x₀ (u x₀)) x₀`. -/
theorem hasGradientAt_eval_of_isMaxOn [CompleteSpace X] {C : Set Y} {φ : X → Y → ℝ}
    {gx : X → Y → X} {u : X → Y} {x₀ : X}
    (hu_max : ∀ᶠ x in 𝓝 x₀, u x ∈ C ∧ IsMaxOn (φ x) C (u x))
    (hu_cont : ContinuousAt u x₀)
    (hφ : ∀ᶠ p in 𝓝 (x₀, u x₀), HasGradientAt (fun x ↦ φ x p.2) (gx p.1 p.2) p.1)
    (hgx_cont : ContinuousAt (fun p : X × Y ↦ gx p.1 p.2) (x₀, u x₀)) :
    HasGradientAt (fun x ↦ φ x (u x)) (gx x₀ (u x₀)) x₀ := by
  refine hasGradientAt_iff_hasFDerivAt_innerSL.2 ?_
  exact hasFDerivAt_eval_innerSL_of_isMaxOn hu_max hu_cont
    (hφ.mono fun _ hp ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1 hp) hgx_cont

/-- Hilbert-space Danskin theorem (`sSup` form via `HasGradientAt`):
`HasGradientAt (fun x ↦ sSup ((φ x) '' C)) (gx x₀ (u x₀)) x₀`. -/
theorem hasGradientAt_sSup_of_isMaxOn [CompleteSpace X] {C : Set Y} {φ : X → Y → ℝ}
    {gx : X → Y → X} {u : X → Y} {x₀ : X}
    (hu_max : ∀ᶠ x in 𝓝 x₀, u x ∈ C ∧ IsMaxOn (φ x) C (u x))
    (hu_cont : ContinuousAt u x₀)
    (hφ : ∀ᶠ p in 𝓝 (x₀, u x₀), HasGradientAt (fun x ↦ φ x p.2) (gx p.1 p.2) p.1)
    (hgx_cont : ContinuousAt (fun p : X × Y ↦ gx p.1 p.2) (x₀, u x₀)) :
    HasGradientAt (fun x ↦ sSup ((φ x) '' C)) (gx x₀ (u x₀)) x₀ := by
  refine hasGradientAt_iff_hasFDerivAt_innerSL.2 ?_
  exact hasFDerivAt_sSup_innerSL_of_isMaxOn hu_max hu_cont
    (hφ.mono fun _ hp ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1 hp) hgx_cont

end DanskinInnerProduct

/-! ### Non-vacuity, sharpness, and concrete Danskin envelope witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any real inner product space, `v ↦ -(1 / 2) * ‖v‖ ^ 2` is `1`-strongly concave on
`Set.univ`. -/
theorem strongConcaveOn_neg_half_norm_sq :
    StrongConcaveOn univ (1 : ℝ) (fun v : E ↦ -(1 / 2 : ℝ) * ‖v‖ ^ 2) := by
  rw [strongConcaveOn_iff_convex]
  have hconst : (fun v : E ↦ -(1 / 2 : ℝ) * ‖v‖ ^ 2 + 1 / 2 * ‖v‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    funext v
    ring
  rw [hconst]
  exact concaveOn_const (0 : ℝ) convex_univ

/-- Positive witness for `existsUnique_isMaxOn_of_strongConcaveOn` on a nontrivial complete real
inner product space: `v ↦ -(1 / 2) * ‖v‖ ^ 2` on `Set.univ` has a unique maximizer (`0`), and
strictly dominates some nonzero point. -/
theorem existsUnique_isMaxOn_neg_half_norm_sq_witness [CompleteSpace E] [Nontrivial E] :
    (∃! u : E, u ∈ univ ∧ IsMaxOn (fun v : E ↦ -(1 / 2 : ℝ) * ‖v‖ ^ 2) univ u) ∧
    (∃ v : E, v ≠ 0 ∧ -(1 / 2 : ℝ) * ‖v‖ ^ 2 < -(1 / 2 : ℝ) * ‖(0 : E)‖ ^ 2) := by
  have hcont : ContinuousOn (fun v : E ↦ -(1 / 2 : ℝ) * ‖v‖ ^ 2) univ := by fun_prop
  have hex := existsUnique_isMaxOn_of_strongConcaveOn (univ_nonempty (α := E)) isClosed_univ
    hcont strongConcaveOn_neg_half_norm_sq zero_lt_one
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨hex, v, hv, ?_⟩
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  linarith

/-- Negative sharpness witness for `0 < μ`: on any nontrivial real inner product space, the constant
zero function satisfies `StrongConcaveOn univ 0` and `ContinuousOn`, yet uniqueness of maximizers
fails. -/
theorem not_existsUnique_isMaxOn_zero_witness [Nontrivial E] :
    StrongConcaveOn univ (0 : ℝ) (fun _ : E ↦ (0 : ℝ)) ∧
    ContinuousOn (fun _ : E ↦ (0 : ℝ)) univ ∧
    ¬ ∃! u : E, u ∈ univ ∧ IsMaxOn (fun _ : E ↦ (0 : ℝ)) univ u := by
  refine ⟨strongConcaveOn_zero.2 (concaveOn_const (0 : ℝ) convex_univ), continuousOn_const, ?_⟩
  rintro ⟨u, _, huniq⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have hx : x = u := huniq x ⟨mem_univ x, fun _ _ ↦ le_rfl⟩
  have hy : y = u := huniq y ⟨mem_univ y, fun _ _ ↦ le_rfl⟩
  exact hxy (hx.trans hy.symm)

/-- Concrete Danskin envelope witness (`innerSL` form on any real inner product space): for
`φ x u = ⟪x, u⟫_ℝ - (1 / 2) * ‖u‖ ^ 2` on `Set.univ`, the unique maximizer is `u x = x`,
`sSup ((φ x) '' univ) = (1 / 2) * ‖x‖ ^ 2`, and its Fréchet derivative at `x₀` is `innerSL ℝ x₀`. -/
theorem danskin_quadratic_envelope_witness (x₀ : E) :
    (∀ x : E, sSup ((fun u : E ↦ ⟪x, u⟫_ℝ - (1 / 2 : ℝ) * ‖u‖ ^ 2) '' univ) =
      (1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
    HasFDerivAt
      (fun x : E ↦ sSup ((fun u : E ↦ ⟪x, u⟫_ℝ - (1 / 2 : ℝ) * ‖u‖ ^ 2) '' univ))
      (innerSL ℝ x₀) x₀ := by
  let φ : E → E → ℝ := fun x u ↦ ⟪x, u⟫_ℝ - (1 / 2 : ℝ) * ‖u‖ ^ 2
  have hmax : ∀ x : E, IsMaxOn (φ x) univ x := by
    intro x u _
    have hsq : 0 ≤ ‖u - x‖ ^ 2 := sq_nonneg _
    have hexp : ‖u - x‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪x, u⟫_ℝ + ‖x‖ ^ 2 := by
      simpa only [real_inner_comm u x] using norm_sub_sq_real u x
    change φ x u ≤ φ x x
    simp only [φ, real_inner_self_eq_norm_sq]
    linarith
  have hsup : ∀ x : E, sSup ((φ x) '' univ) = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    intro x
    rw [sSup_image_eq_of_isMaxOn (mem_univ x) (hmax x)]
    simp only [φ, real_inner_self_eq_norm_sq]
    ring
  refine ⟨hsup, ?_⟩
  have hφ : ∀ p : E × E,
      HasFDerivAt (fun x : E ↦ φ x p.2) (innerSL ℝ p.2) p.1 := by
    intro p
    have hlin : HasFDerivAt (fun x : E ↦ ⟪p.2, x⟫_ℝ) (innerSL ℝ p.2) p.1 :=
      (innerSL ℝ p.2).hasFDerivAt
    have hfun : (fun x : E ↦ ⟪p.2, x⟫_ℝ) = (fun x : E ↦ ⟪x, p.2⟫_ℝ) :=
      funext fun x ↦ real_inner_comm x p.2
    rw [hfun] at hlin
    simpa only [φ, sub_zero] using hlin.sub_const ((1 / 2 : ℝ) * ‖p.2‖ ^ 2)
  exact hasFDerivAt_sSup_innerSL_of_isMaxOn (u := id) (gx := fun _ y ↦ y)
    (Eventually.of_forall fun x ↦ ⟨mem_univ x, hmax x⟩)
    continuous_id.continuousAt
    (Eventually.of_forall hφ)
    continuous_snd.continuousAt

/-- Hilbert-space `HasGradientAt` witness for the quadratic Danskin envelope
`φ x u = ⟪x, u⟫_ℝ - (1 / 2) * ‖u‖ ^ 2` on `Set.univ`. -/
theorem danskin_quadratic_envelope_gradient_witness [CompleteSpace E] (x₀ : E) :
    HasGradientAt
      (fun x : E ↦ sSup ((fun u : E ↦ ⟪x, u⟫_ℝ - (1 / 2 : ℝ) * ‖u‖ ^ 2) '' univ))
      x₀ x₀ :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 (danskin_quadratic_envelope_witness x₀).2

end Witnesses

end Optimization

end
