module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Second Differences and the Variational Derivative Ratio Principle

This module develops the second-difference (Jensen-gap) calculus and the variational
second-derivative ratio principle of Evans and Schulman on real intervals.

## Main declarations

* `Variational.secondDiff`, `Variational.secondDiff_def`: second difference
  `f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y` and its definitional unfolding.
* `Variational.secondDiff_self`, `Variational.secondDiff_zero`,
  `Variational.secondDiff_one`, `Variational.secondDiff_comm`,
  `Variational.secondDiff_add`, `Variational.secondDiff_sub`,
  `Variational.secondDiff_const_mul`, `Variational.secondDiff_comp_affine`,
  `Variational.ConcaveOn.secondDiff_nonneg`,
  `Variational.ConvexOn.secondDiff_nonpos`, `Variational.secondDiff_sq`:
  vanishing, symmetry, linearity, affine invariance, concavity/convexity sign laws, and
  quadratic evaluation.
* `Variational.secondDiff_cauchy_mvt`,
  `Variational.secondDiff_neg_of_deriv2_pos`,
  `Variational.secondDiff_pos_of_deriv2_neg`,
  `Variational.secondDiff_ne_zero_of_deriv2_pos`,
  `Variational.secondDiff_ne_zero_of_deriv2_neg`,
  `Variational.tendsto_secondDiff_div_midpoint`: second-order Cauchy mean-value principle,
  strict sign laws under definite second derivative, and symmetric midpoint ratio limit.
* `Variational.secondDiff_div_le_of_deriv2_div_le`,
  `Variational.sSup_secondDiff_div_eq_ereal`,
  `Variational.sSup_secondDiff_div_eq_real`,
  `Variational.exists_strictConvexOn_secondDiff_div_unbounded`: pointwise ratio bound,
  extended-real and real supremum identities on `[0, 1]`, and an unbounded smooth strictly convex
  witness on `[0, 1]`.

## References

* Chenyang Sun, *Noise Quantification and Control in Circuits via Strong Data-Processing
  Inequalities*, arXiv:2507.15108 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Variational

/-! ### Second differences and elementary algebraic and convexity laws -/

section Basic

/-- The second difference (or Jensen gap) of `f : ℝ → ℝ` at `(x, y; t)`, defined by
`f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y`. -/
@[expose] noncomputable def secondDiff (f : ℝ → ℝ) (x y t : ℝ) : ℝ :=
  f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y

/-- Definitional unfolding of `secondDiff`. -/
theorem secondDiff_def (f : ℝ → ℝ) (x y t : ℝ) :
    secondDiff f x y t = f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y := rfl

/-- Diagonal vanishing of the second difference: `secondDiff f x x t = 0`. -/
@[simp, grind =] theorem secondDiff_self (f : ℝ → ℝ) (x t : ℝ) :
    secondDiff f x x t = 0 := by
  rw [secondDiff_def, show t * x + (1 - t) * x = x by ring]
  ring

/-- Endpoint vanishing of the second difference at `t = 0`: `secondDiff f x y 0 = 0`. -/
@[simp, grind =] theorem secondDiff_zero (f : ℝ → ℝ) (x y : ℝ) :
    secondDiff f x y 0 = 0 := by
  simp [secondDiff_def]

/-- Endpoint vanishing of the second difference at `t = 1`: `secondDiff f x y 1 = 0`. -/
@[simp, grind =] theorem secondDiff_one (f : ℝ → ℝ) (x y : ℝ) :
    secondDiff f x y 1 = 0 := by
  simp [secondDiff_def]

/-- Symmetry of the second difference under swapping endpoints and complementing the weight. -/
theorem secondDiff_comm (f : ℝ → ℝ) (x y t : ℝ) :
    secondDiff f x y t = secondDiff f y x (1 - t) := by
  rw [secondDiff_def, secondDiff_def,
    show (1 - t) * y + (1 - (1 - t)) * x = t * x + (1 - t) * y by ring]
  ring

/-- Additivity of the second difference in the function argument. -/
@[simp, grind =] theorem secondDiff_add (f g : ℝ → ℝ) (x y t : ℝ) :
    secondDiff (f + g) x y t = secondDiff f x y t + secondDiff g x y t := by
  simp only [secondDiff_def, Pi.add_apply]
  ring

/-- Subtractivity of the second difference in the function argument. -/
@[simp, grind =] theorem secondDiff_sub (f g : ℝ → ℝ) (x y t : ℝ) :
    secondDiff (f - g) x y t = secondDiff f x y t - secondDiff g x y t := by
  simp only [secondDiff_def, Pi.sub_apply]
  ring

/-- Homogeneity of the second difference under scalar multiplication of the function. -/
@[simp, grind =_] theorem secondDiff_const_mul (c : ℝ) (f : ℝ → ℝ) (x y t : ℝ) :
    secondDiff (fun s ↦ c * f s) x y t = c * secondDiff f x y t := by
  simp only [secondDiff_def]
  ring

/-- Affine invariance of the second difference under precomposition with `s ↦ u * s + v`. -/
theorem secondDiff_comp_affine (f : ℝ → ℝ) (u v x y t : ℝ) :
    secondDiff (fun s ↦ f (u * s + v)) x y t = secondDiff f (u * x + v) (u * y + v) t := by
  rw [secondDiff_def, secondDiff_def,
    show u * (t * x + (1 - t) * y) + v = t * (u * x + v) + (1 - t) * (u * y + v) by ring]

/-- Nonnegativity of the second difference of a concave function on a convex set. -/
theorem ConcaveOn.secondDiff_nonneg {S : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ S f)
    {x y t : ℝ} (hx : x ∈ S) (hy : y ∈ S) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ secondDiff f x y t := by
  rw [secondDiff_def]
  have hconc := hf.2 hx hy ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  simp only [smul_eq_mul] at hconc
  linarith

/-- Nonpositivity of the second difference of a convex function on a convex set. -/
theorem ConvexOn.secondDiff_nonpos {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f)
    {x y t : ℝ} (hx : x ∈ S) (hy : y ∈ S) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    secondDiff f x y t ≤ 0 := by
  rw [secondDiff_def]
  have hconv := hf.2 hx hy ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  simp only [smul_eq_mul] at hconv
  linarith

/-- Closed-form evaluation of the second difference for `s ↦ s ^ 2`. -/
theorem secondDiff_sq (x y t : ℝ) :
    secondDiff (fun s : ℝ ↦ s ^ 2) x y t = -t * (1 - t) * (x - y) ^ 2 := by
  rw [secondDiff_def]
  ring

end Basic

/-! ### Second-order Cauchy mean-value principle and midpoint ratio limit -/

section CauchyMeanValue

private lemma secondDiff_cauchy_mvt_of_lt {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hg_cont : ContinuousOn g (Set.Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b)) (hg_diff : DifferentiableOn ℝ g (Set.Ioo a b))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo a b))
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x < y)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∃ s ∈ Set.Ioo x y,
      secondDiff f x y t * deriv (deriv g) s = secondDiff g x y t * deriv (deriv f) s := by
  rw [← Set.uIcc_of_le hab.le] at hf_cont hg_cont
  set df : ℝ := secondDiff f x y t
  set dg : ℝ := secondDiff g x y t
  let φ : ℝ → ℝ := fun u ↦ dg * f u - df * g u
  set m : ℝ := t * x + (1 - t) * y
  have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hxm : x < m := by
    have : 0 < m - x := by
      have hm_eq : m - x = (1 - t) * (y - x) := by ring
      rw [hm_eq]
      exact mul_pos h1mt hyx
    linarith
  have hmy : m < y := by
    have : 0 < y - m := by
      have hm_eq : y - m = t * (y - x) := by ring
      rw [hm_eq]
      exact mul_pos ht.1 hyx
    linarith
  have hφ_sd : secondDiff φ x y t = 0 := by
    change secondDiff ((fun u ↦ dg * f u) - (fun u ↦ df * g u)) x y t = 0
    rw [secondDiff_sub, secondDiff_const_mul, secondDiff_const_mul]
    ring
  have hφ_m : φ m = t * φ x + (1 - t) * φ y := by
    rw [secondDiff_def] at hφ_sd
    linarith
  have hslope_left : (φ m - φ x) / (m - x) = (φ y - φ x) / (y - x) := by
    have hnum : φ m - φ x = (1 - t) * (φ y - φ x) := by linarith
    have hden : m - x = (1 - t) * (y - x) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ h1mt.ne']
  have hslope_right : (φ y - φ m) / (y - m) = (φ y - φ x) / (y - x) := by
    have hnum : φ y - φ m = t * (φ y - φ x) := by linarith
    have hden : y - m = t * (y - x) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ ht.1.ne']
  have hφ_cont : ContinuousOn φ (Set.uIcc a b) :=
    (hf_cont.const_mul dg).sub (hg_cont.const_mul df)
  have hφ_diff : DifferentiableOn ℝ φ (Set.Ioo a b) :=
    (hf_diff.const_mul dg).sub (hg_diff.const_mul df)
  have hx_u : x ∈ Set.uIcc a b := Set.Icc_subset_uIcc hx
  have hy_u : y ∈ Set.uIcc a b := Set.Icc_subset_uIcc hy
  have hm_u : m ∈ Set.uIcc a b :=
    convex_uIcc a b hx_u hy_u ht.1.le h1mt.le (add_sub_cancel t 1)
  obtain ⟨c₁, hc₁, hderiv_c₁⟩ := exists_deriv_eq_slope φ hxm
    (hφ_cont.mono (Set.Icc_subset_uIcc.trans (uIcc_subset_uIcc hx_u hm_u)))
    (hφ_diff.mono (Set.Ioo_subset_Ioo hx.1 (hmy.le.trans hy.2)))
  obtain ⟨c₂, hc₂, hderiv_c₂⟩ := exists_deriv_eq_slope φ hmy
    (hφ_cont.mono (Set.Icc_subset_uIcc.trans (uIcc_subset_uIcc hm_u hy_u)))
    (hφ_diff.mono (Set.Ioo_subset_Ioo (hx.1.trans hxm.le) hy.2))
  have hc₁₂_eq : deriv φ c₁ = deriv φ c₂ := by
    rw [hderiv_c₁, hderiv_c₂, hslope_left, hslope_right]
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  let ψ : ℝ → ℝ := fun v ↦ dg * deriv f v - df * deriv g v
  have h_hasDeriv : ∀ u ∈ Set.Ioo a b,
      HasDerivAt (deriv φ) (dg * deriv (deriv f) u - df * deriv (deriv g) u) u := by
    intro u hu
    have hev : deriv φ =ᶠ[𝓝 u] ψ := by
      refine Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) fun v hv ↦ ?_
      have hfv := (hf_diff.hasDerivAt (isOpen_Ioo.mem_nhds hv)).const_mul dg
      have hgv := (hg_diff.hasDerivAt (isOpen_Ioo.mem_nhds hv)).const_mul df
      exact (hfv.sub hgv).deriv
    have hfu2 := (hf_diff2.hasDerivAt (isOpen_Ioo.mem_nhds hu)).const_mul dg
    have hgu2 := (hg_diff2.hasDerivAt (isOpen_Ioo.mem_nhds hu)).const_mul df
    exact (hfu2.sub hgu2).congr_of_eventuallyEq hev
  have hc_sub : Set.Icc c₁ c₂ ⊆ Set.Ioo a b := fun u hu ↦
    ⟨lt_of_le_of_lt hx.1 (lt_of_lt_of_le hc₁.1 hu.1),
      lt_of_le_of_lt hu.2 (lt_of_lt_of_le hc₂.2 hy.2)⟩
  have hcont_dφ : ContinuousOn (deriv φ) (Set.Icc c₁ c₂) := fun u hu ↦
    (h_hasDeriv u (hc_sub hu)).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hderiv2_s⟩ := exists_deriv_eq_zero hc₁₂ hcont_dφ hc₁₂_eq
  have hs_xy : s ∈ Set.Ioo x y := ⟨hc₁.1.trans hs.1, hs.2.trans hc₂.2⟩
  have hs_ab : s ∈ Set.Ioo a b := hc_sub (Set.Ioo_subset_Icc_self hs)
  refine ⟨s, hs_xy, ?_⟩
  have h_eq : dg * deriv (deriv f) s - df * deriv (deriv g) s = 0 := by
    rw [← (h_hasDeriv s hs_ab).deriv]
    exact hderiv2_s
  linarith

/-- **Second-order Cauchy mean-value principle**: for `a < b`, functions `f, g : ℝ → ℝ`
continuous on `[a, b]` and twice differentiable on `(a, b)`, distinct points `x, y ∈ [a, b]`,
and weight `t ∈ (0, 1)`, there exists `s ∈ (min x y, max x y)` such that
`secondDiff f x y t * deriv (deriv g) s = secondDiff g x y t * deriv (deriv f) s`. -/
theorem secondDiff_cauchy_mvt {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hg_cont : ContinuousOn g (Set.Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b)) (hg_diff : DifferentiableOn ℝ g (Set.Ioo a b))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo a b))
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≠ y)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∃ s ∈ Set.Ioo (min x y) (max x y),
      secondDiff f x y t * deriv (deriv g) s = secondDiff g x y t * deriv (deriv f) s := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact secondDiff_cauchy_mvt_of_lt hab hf_cont hg_cont hf_diff hg_diff hf_diff2 hg_diff2
      hx hy hlt ht
  · rw [min_eq_right hgt.le, max_eq_left hgt.le, secondDiff_comm f x y t, secondDiff_comm g x y t]
    exact secondDiff_cauchy_mvt_of_lt hab hf_cont hg_cont hf_diff hg_diff hf_diff2 hg_diff2
      hy hx hgt ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩

private lemma deriv2_sq_eq_two (s : ℝ) :
    deriv (deriv (fun u : ℝ ↦ u ^ 2)) s = 2 := by
  have h1 : deriv (fun u : ℝ ↦ u ^ 2) = fun u : ℝ ↦ 2 * u := by
    ext u
    simp
  rw [h1]
  simp

/-- Strict negativity of `secondDiff g x y t` for distinct `x, y ∈ [a, b]` and `t ∈ (0, 1)` when
`0 < deriv (deriv g)` throughout `(a, b)`. -/
theorem secondDiff_neg_of_deriv2_pos {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_diff : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo a b))
    (hg2_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv (deriv g) s)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≠ y)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    secondDiff g x y t < 0 := by
  let f : ℝ → ℝ := fun u ↦ u ^ 2
  have hf_cont : ContinuousOn f (Set.Icc a b) := (continuous_pow 2).continuousOn
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo a b) := (differentiable_pow 2).differentiableOn
  have hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b) := by
    have h1 : deriv f = fun u : ℝ ↦ 2 * u := by
      ext u
      simp [f]
    rw [h1]
    exact ((differentiable_id).const_mul 2).differentiableOn
  obtain ⟨s, hs, hcmvt⟩ := secondDiff_cauchy_mvt hab hf_cont hg_cont hf_diff hg_diff
    hf_diff2 hg_diff2 hx hy hxy ht
  have hs_ab : s ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_lt (le_min hx.1 hy.1) hs.1, lt_of_lt_of_le hs.2 (max_le hx.2 hy.2)⟩
  have hdg_pos : 0 < deriv (deriv g) s := hg2_pos s hs_ab
  have hdf_neg : secondDiff f x y t < 0 := by
    change secondDiff (fun u : ℝ ↦ u ^ 2) x y t < 0
    rw [secondDiff_sq, show -t * (1 - t) * (x - y) ^ 2 = -(t * (1 - t) * (x - y) ^ 2) by ring,
      neg_lt_zero]
    have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    positivity [ht.1, h1mt, hsq]
  have h2 : secondDiff g x y t * 2 < 0 := by
    have h2_eq : secondDiff g x y t * 2 = secondDiff f x y t * deriv (deriv g) s := by
      rw [← deriv2_sq_eq_two s]
      exact hcmvt.symm
    rw [h2_eq]
    exact mul_neg_of_neg_of_pos hdf_neg hdg_pos
  linarith

/-- Strict positivity of `secondDiff g x y t` for distinct `x, y ∈ [a, b]` and `t ∈ (0, 1)` when
`deriv (deriv g) < 0` throughout `(a, b)`. -/
theorem secondDiff_pos_of_deriv2_neg {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_diff : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo a b))
    (hg2_neg : ∀ s ∈ Set.Ioo a b, deriv (deriv g) s < 0)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≠ y)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    0 < secondDiff g x y t := by
  have h_neg_cont : ContinuousOn (-g) (Set.Icc a b) := hg_cont.neg
  have h_neg_diff : DifferentiableOn ℝ (-g) (Set.Ioo a b) := hg_diff.neg
  have h_neg_diff2 : DifferentiableOn ℝ (deriv (-g)) (Set.Ioo a b) := by
    have h1 : deriv (-g) = -deriv g := by
      ext u
      exact deriv.neg
    rw [h1]
    exact hg_diff2.neg
  have h_neg_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv (deriv (-g)) s := by
    intro s hs
    have h1 : deriv (-g) = -deriv g := by
      ext u
      exact deriv.neg
    rw [h1, deriv.neg]
    exact neg_pos.mpr (hg2_neg s hs)
  have hlt := secondDiff_neg_of_deriv2_pos hab h_neg_cont h_neg_diff h_neg_diff2 h_neg_pos
    hx hy hxy ht
  have hsd : secondDiff (-g) x y t = -secondDiff g x y t := by
    simp only [secondDiff_def, Pi.neg_apply]
    ring
  rw [hsd] at hlt
  linarith

/-- Nonvanishing of `secondDiff g x y t` for distinct `x, y ∈ [a, b]` and `t ∈ (0, 1)` when
`0 < deriv (deriv g)` throughout `(a, b)`. -/
theorem secondDiff_ne_zero_of_deriv2_pos {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_diff : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo a b))
    (hg2_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv (deriv g) s)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≠ y)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    secondDiff g x y t ≠ 0 :=
  (secondDiff_neg_of_deriv2_pos hab hg_cont hg_diff hg_diff2 hg2_pos hx hy hxy ht).ne

/-- Nonvanishing of `secondDiff g x y t` for distinct `x, y ∈ [a, b]` and `t ∈ (0, 1)` when
`deriv (deriv g) < 0` throughout `(a, b)`. -/
theorem secondDiff_ne_zero_of_deriv2_neg {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_diff : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo a b))
    (hg2_neg : ∀ s ∈ Set.Ioo a b, deriv (deriv g) s < 0)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≠ y)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    secondDiff g x y t ≠ 0 :=
  (secondDiff_pos_of_deriv2_neg hab hg_cont hg_diff hg_diff2 hg2_neg hx hy hxy ht).ne'

private lemma tendsto_secondDiff_midpoint_div_sq {a b : ℝ} {ψ : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b) (hψ_diff : DifferentiableOn ℝ ψ (Set.Ioo a b))
    (hψ_diff2 : DifferentiableAt ℝ (deriv ψ) t₀) :
    Tendsto (fun δ : ℝ ↦ secondDiff ψ (t₀ - δ) (t₀ + δ) (1 / 2) / (-δ ^ 2 / 2))
      (𝓝[>] 0) (𝓝 (deriv (deriv ψ) t₀)) := by
  set L : ℝ := deriv (deriv ψ) t₀
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hψ_diff2.hasDerivAt) (ε / 3) (by positivity)
  have hderiv_err : ∀ u : ℝ, |u - t₀| < δ₁ →
      |deriv ψ u - deriv ψ t₀ - L * (u - t₀)| ≤ (ε / 3) * |u - t₀| := by
    intro u hu
    rcases eq_or_ne u t₀ with rfl | hut₀
    · simp
    · have hdist := hslope hut₀ (by simpa [Real.dist_eq] using hu)
      rw [slope_def_field, Real.dist_eq] at hdist
      have hut₀_pos : 0 < |u - t₀| := abs_pos.mpr (sub_ne_zero.mpr hut₀)
      have hmul := mul_le_mul_of_nonneg_right hdist.le hut₀_pos.le
      have hid : ((deriv ψ u - deriv ψ t₀) / (u - t₀) - L) * (u - t₀) =
          deriv ψ u - deriv ψ t₀ - L * (u - t₀) := by
        field_simp [sub_ne_zero.mpr hut₀]
      rw [← abs_mul, hid] at hmul
      exact hmul
  refine ⟨min δ₁ (min (t₀ - a) (b - t₀)),
    lt_min hδ₁ (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)), fun δ hδ0 hδ_lt ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ0
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_lt
  have hδ_lt1 : δ < δ₁ := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_lta : δ < t₀ - a := lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_ltb : δ < b - t₀ := lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_right _ _))
  let η : ℝ → ℝ := fun u ↦ ψ u - ψ t₀ - deriv ψ t₀ * (u - t₀) - (1 / 2) * L * (u - t₀) ^ 2
  have hη_t₀ : η t₀ = 0 := by simp [η]
  have hη_deriv : ∀ u ∈ Set.Ioo a b, deriv η u = deriv ψ u - deriv ψ t₀ - L * (u - t₀) := by
    intro u hu
    have h1 := hψ_diff.hasDerivAt (isOpen_Ioo.mem_nhds hu)
    have h2 : HasDerivAt (fun w : ℝ ↦ ψ t₀ + deriv ψ t₀ * (w - t₀) + (1 / 2) * L * (w - t₀) ^ 2)
        (deriv ψ t₀ + L * (u - t₀)) u := by
      have hsub : HasDerivAt (fun w : ℝ ↦ w - t₀) 1 u := by
        simpa using (hasDerivAt_id u).sub_const t₀
      have hlin : HasDerivAt (fun w : ℝ ↦ ψ t₀ + deriv ψ t₀ * (w - t₀)) (deriv ψ t₀) u := by
        simpa using (hsub.const_mul (deriv ψ t₀)).const_add (ψ t₀)
      have hquad : HasDerivAt (fun w : ℝ ↦ (1 / 2) * L * (w - t₀) ^ 2) (L * (u - t₀)) u := by
        have hp : HasDerivAt (fun w : ℝ ↦ (w - t₀) ^ 2) (2 * (u - t₀) ^ 1 * 1) u :=
          hsub.pow 2
        convert hp.const_mul ((1 / 2) * L) using 1
        ring
      exact hlin.add hquad
    have hη_eq : η = fun w : ℝ ↦
        ψ w - (ψ t₀ + deriv ψ t₀ * (w - t₀) + (1 / 2) * L * (w - t₀) ^ 2) := by
      ext w
      simp only [η]
      ring
    rw [hη_eq]
    convert (h1.sub h2).deriv using 1
    ring
  have hη_cont : ContinuousOn η (Set.Icc (t₀ - δ) (t₀ + δ)) := by
    intro u hu
    have hu_ab : u ∈ Set.Ioo a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hψ_cont : ContinuousAt ψ u := (hψ_diff.hasDerivAt (isOpen_Ioo.mem_nhds hu_ab)).continuousAt
    exact ((((hψ_cont.sub continuousAt_const).sub
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).sub
      (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2)))).continuousWithinAt
  have hη_diff : DifferentiableOn ℝ η (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
    intro u hu
    have hu_ab : u ∈ Set.Ioo a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h1 := hψ_diff.hasDerivAt (isOpen_Ioo.mem_nhds hu_ab)
    have hsub : HasDerivAt (fun w : ℝ ↦ w - t₀) 1 u := by
      simpa using (hasDerivAt_id u).sub_const t₀
    exact (((h1.sub_const (ψ t₀)).sub (hsub.const_mul (deriv ψ t₀))).sub
      ((hsub.pow 2).const_mul ((1 / 2) * L))).differentiableAt.differentiableWithinAt
  obtain ⟨xiPos, hxiPos, hslopePos⟩ := exists_deriv_eq_slope η (lt_add_of_pos_right t₀ hδ_pos)
    (hη_cont.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
    (hη_diff.mono (Set.Ioo_subset_Ioo (by linarith) le_rfl))
  obtain ⟨xiNeg, hxiNeg, hslopeNeg⟩ := exists_deriv_eq_slope η (sub_lt_self t₀ hδ_pos)
    (hη_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
    (hη_diff.mono (Set.Ioo_subset_Ioo le_rfl (by linarith)))
  have hxiPos_ab : xiPos ∈ Set.Ioo a b := ⟨by linarith [hxiPos.1], by linarith [hxiPos.2]⟩
  have hxiNeg_ab : xiNeg ∈ Set.Ioo a b := ⟨by linarith [hxiNeg.1], by linarith [hxiNeg.2]⟩
  have hxiPos_abs : |xiPos - t₀| < δ := abs_lt.mpr ⟨by linarith [hxiPos.1], by linarith [hxiPos.2]⟩
  have hxiNeg_abs : |xiNeg - t₀| < δ := abs_lt.mpr ⟨by linarith [hxiNeg.1], by linarith [hxiNeg.2]⟩
  have hηPos_eq : η (t₀ + δ) = δ * deriv η xiPos := by
    rw [hη_t₀, sub_zero, add_sub_cancel_left] at hslopePos
    exact ((div_eq_iff hδ_pos.ne').mp hslopePos.symm).trans (mul_comm _ _)
  have hηNeg_eq : η (t₀ - δ) = -δ * deriv η xiNeg := by
    rw [hη_t₀, zero_sub, sub_sub_cancel] at hslopeNeg
    have h1 : -η (t₀ - δ) = deriv η xiNeg * δ := (div_eq_iff hδ_pos.ne').mp hslopeNeg.symm
    linarith
  have hηPos_bound : |η (t₀ + δ)| ≤ (ε / 3) * δ ^ 2 := by
    rw [hηPos_eq, abs_mul, abs_of_pos hδ_pos, hη_deriv xiPos hxiPos_ab]
    have herr := hderiv_err xiPos (hxiPos_abs.trans hδ_lt1)
    calc δ * |deriv ψ xiPos - deriv ψ t₀ - L * (xiPos - t₀)|
        ≤ δ * ((ε / 3) * |xiPos - t₀|) := mul_le_mul_of_nonneg_left herr hδ_pos.le
      _ ≤ δ * ((ε / 3) * δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxiPos_abs.le (by positivity))
            hδ_pos.le
      _ = (ε / 3) * δ ^ 2 := by ring
  have hηNeg_bound : |η (t₀ - δ)| ≤ (ε / 3) * δ ^ 2 := by
    rw [hηNeg_eq, abs_mul, abs_neg, abs_of_pos hδ_pos, hη_deriv xiNeg hxiNeg_ab]
    have herr := hderiv_err xiNeg (hxiNeg_abs.trans hδ_lt1)
    calc δ * |deriv ψ xiNeg - deriv ψ t₀ - L * (xiNeg - t₀)|
        ≤ δ * ((ε / 3) * |xiNeg - t₀|) := mul_le_mul_of_nonneg_left herr hδ_pos.le
      _ ≤ δ * ((ε / 3) * δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxiNeg_abs.le (by positivity))
            hδ_pos.le
      _ = (ε / 3) * δ ^ 2 := by ring
  have hdiv_eq : secondDiff ψ (t₀ - δ) (t₀ + δ) (1 / 2) / (-δ ^ 2 / 2) - L =
      (η (t₀ + δ) + η (t₀ - δ)) / δ ^ 2 := by
    rw [secondDiff_def, show (1 / 2 : ℝ) * (t₀ - δ) + (1 - 1 / 2) * (t₀ + δ) = t₀ by ring]
    simp only [η]
    have hδ2_ne : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ_pos.ne'
    field_simp [hδ2_ne]
    ring
  rw [Real.dist_eq, hdiv_eq, abs_div, abs_of_pos (sq_pos_of_pos hδ_pos)]
  have htri : |η (t₀ + δ) + η (t₀ - δ)| ≤ (2 * (ε / 3)) * δ ^ 2 := by
    calc |η (t₀ + δ) + η (t₀ - δ)|
        ≤ |η (t₀ + δ)| + |η (t₀ - δ)| := abs_add_le _ _
      _ ≤ (ε / 3) * δ ^ 2 + (ε / 3) * δ ^ 2 := add_le_add hηPos_bound hηNeg_bound
      _ = (2 * (ε / 3)) * δ ^ 2 := by ring
  rw [div_lt_iff₀ (sq_pos_of_pos hδ_pos)]
  nlinarith [sq_pos_of_pos hδ_pos]

/-- **Local symmetric midpoint limit**: for `t₀ ∈ (a, b)` with `f, g` differentiable on `(a, b)`,
`deriv f` and `deriv g` differentiable at `t₀`, and `deriv (deriv g) t₀ ≠ 0`, the ratio
`secondDiff f (t₀ - δ) (t₀ + δ) (1 / 2) / secondDiff g (t₀ - δ) (t₀ + δ) (1 / 2)` converges to
`deriv (deriv f) t₀ / deriv (deriv g) t₀` as `δ → 0⁺`. -/
theorem tendsto_secondDiff_div_midpoint {a b : ℝ} {f g : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hg_diff : DifferentiableOn ℝ g (Set.Ioo a b))
    (hf_diff2 : DifferentiableAt ℝ (deriv f) t₀)
    (hg_diff2 : DifferentiableAt ℝ (deriv g) t₀)
    (hg2_ne : deriv (deriv g) t₀ ≠ 0) :
    Tendsto (fun δ : ℝ ↦
      secondDiff f (t₀ - δ) (t₀ + δ) (1 / 2) / secondDiff g (t₀ - δ) (t₀ + δ) (1 / 2))
      (𝓝[>] 0) (𝓝 (deriv (deriv f) t₀ / deriv (deriv g) t₀)) := by
  have hf_lim := tendsto_secondDiff_midpoint_div_sq ht₀ hf_diff hf_diff2
  have hg_lim := tendsto_secondDiff_midpoint_div_sq ht₀ hg_diff hg_diff2
  have hdiv : (fun δ : ℝ ↦
      (secondDiff f (t₀ - δ) (t₀ + δ) (1 / 2) / (-δ ^ 2 / 2)) /
      (secondDiff g (t₀ - δ) (t₀ + δ) (1 / 2) / (-δ ^ 2 / 2))) =ᶠ[𝓝[>] 0]
      (fun δ : ℝ ↦
        secondDiff f (t₀ - δ) (t₀ + δ) (1 / 2) / secondDiff g (t₀ - δ) (t₀ + δ) (1 / 2)) := by
    refine eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ ?_
    have hden_ne : -δ ^ 2 / 2 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hδ.ne')) two_ne_zero
    exact div_div_div_cancel_right₀ hden_ne _ _
  exact (hf_lim.div hg_lim hg2_ne).congr' hdiv

end CauchyMeanValue

/-! ### Variational second-derivative supremum principle -/

section VariationalSupremum

private lemma exists_deriv2_div_eq_secondDiff_div {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hg_cont : ContinuousOn g (Set.Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b)) (hg_diff : DifferentiableOn ℝ g (Set.Ioo a b))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo a b))
    (hg_sign : (∀ s ∈ Set.Ioo a b, 0 < deriv (deriv g) s) ∨
      (∀ s ∈ Set.Ioo a b, deriv (deriv g) s < 0))
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≠ y)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∃ s ∈ Set.Ioo a b,
      secondDiff f x y t / secondDiff g x y t = deriv (deriv f) s / deriv (deriv g) s := by
  obtain ⟨s, hs, hcmvt⟩ := secondDiff_cauchy_mvt hab hf_cont hg_cont hf_diff hg_diff
    hf_diff2 hg_diff2 hx hy hxy ht
  have hs_ab : s ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_lt (le_min hx.1 hy.1) hs.1, lt_of_lt_of_le hs.2 (max_le hx.2 hy.2)⟩
  have hsd_ne : secondDiff g x y t ≠ 0 := by
    rcases hg_sign with hpos | hneg
    · exact secondDiff_ne_zero_of_deriv2_pos hab hg_cont hg_diff hg_diff2 hpos hx hy hxy ht
    · exact secondDiff_ne_zero_of_deriv2_neg hab hg_cont hg_diff hg_diff2 hneg hx hy hxy ht
  have hd2_ne : deriv (deriv g) s ≠ 0 := by
    rcases hg_sign with hpos | hneg
    · exact (hpos s hs_ab).ne'
    · exact (hneg s hs_ab).ne
  exact ⟨s, hs_ab, (div_eq_div_iff hsd_ne hd2_ne).mpr (hcmvt.trans (mul_comm _ _))⟩

/-- **Pointwise second-difference ratio bound**: if `g''` has constant nonzero sign on `(a, b)`
and `f''(s) / g''(s) ≤ C` for all `s ∈ (a, b)`, then
`secondDiff f x y t / secondDiff g x y t ≤ C` for all distinct `x, y ∈ [a, b]` and `t ∈ (0, 1)`. -/
theorem secondDiff_div_le_of_deriv2_div_le {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hg_cont : ContinuousOn g (Set.Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b)) (hg_diff : DifferentiableOn ℝ g (Set.Ioo a b))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo a b))
    (hg_sign : (∀ s ∈ Set.Ioo a b, 0 < deriv (deriv g) s) ∨
      (∀ s ∈ Set.Ioo a b, deriv (deriv g) s < 0))
    {C : ℝ} (hC : ∀ s ∈ Set.Ioo a b, deriv (deriv f) s / deriv (deriv g) s ≤ C)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≠ y)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    secondDiff f x y t / secondDiff g x y t ≤ C := by
  obtain ⟨s, hs, heq⟩ := exists_deriv2_div_eq_secondDiff_div hab hf_cont hg_cont hf_diff hg_diff
    hf_diff2 hg_diff2 hg_sign hx hy hxy ht
  rw [heq]
  exact hC s hs

private lemma eventually_mem_secondDiff_div_set (f g : ℝ → ℝ) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      secondDiff f (s₀ - δ) (s₀ + δ) (1 / 2) / secondDiff g (s₀ - δ) (s₀ + δ) (1 / 2) ∈
        { r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, x ≠ y ∧
          ∃ t ∈ Set.Ioo (0 : ℝ) 1, r = secondDiff f x y t / secondDiff g x y t } := by
  have hr : 0 < min s₀ (1 - s₀) := lt_min hs₀.1 (sub_pos.mpr hs₀.2)
  refine eventually_of_mem (Ioo_mem_nhdsGT hr) fun δ hδ ↦ ?_
  have hδ1 : δ < s₀ := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδ2 : δ < 1 - s₀ := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  refine ⟨s₀ - δ, ⟨by linarith, by linarith [hδ.1]⟩,
    s₀ + δ, ⟨by linarith [hδ.1], by linarith⟩, by linarith [hδ.1],
    1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- **Extended-real variational second-derivative supremum identity**: for `f, g : ℝ → ℝ`
continuous on `[0, 1]` and twice differentiable on `(0, 1)` with `g''` of constant nonzero sign
on `(0, 1)`, the supremum in `EReal` of `secondDiff f x y t / secondDiff g x y t` over distinct
`x, y ∈ [0, 1]` and `t ∈ (0, 1)` equals the supremum of `deriv (deriv f) s / deriv (deriv g) s`
over `s ∈ (0, 1)`. -/
theorem sSup_secondDiff_div_eq_ereal {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 1)) (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 1)) (hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 1))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo 0 1))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo 0 1))
    (hg_sign : (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv g) s) ∨
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv g) s < 0)) :
    sSup { r : EReal | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, x ≠ y ∧
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, r = ((secondDiff f x y t / secondDiff g x y t : ℝ) : EReal) } =
      sSup { r : EReal | ∃ s ∈ Set.Ioo (0 : ℝ) 1,
        r = ((deriv (deriv f) s / deriv (deriv g) s : ℝ) : EReal) } := by
  apply le_antisymm
  · refine sSup_le fun r hr ↦ ?_
    rcases hr with ⟨x, hx, y, hy, hxy, t, ht, rfl⟩
    obtain ⟨s, hs, heq⟩ := exists_deriv2_div_eq_secondDiff_div zero_lt_one
      hf_cont hg_cont hf_diff hg_diff hf_diff2 hg_diff2 hg_sign hx hy hxy ht
    rw [heq]
    exact le_sSup ⟨s, hs, rfl⟩
  · refine sSup_le fun r hr ↦ ?_
    rcases hr with ⟨s₀, hs₀, rfl⟩
    have hg2_ne : deriv (deriv g) s₀ ≠ 0 := by
      rcases hg_sign with hpos | hneg
      · exact (hpos s₀ hs₀).ne'
      · exact (hneg s₀ hs₀).ne
    have htend := EReal.tendsto_coe.mpr (tendsto_secondDiff_div_midpoint hs₀ hf_diff hg_diff
      (hf_diff2.differentiableAt (isOpen_Ioo.mem_nhds hs₀))
      (hg_diff2.differentiableAt (isOpen_Ioo.mem_nhds hs₀)) hg2_ne)
    refine le_of_tendsto htend ((eventually_mem_secondDiff_div_set f g hs₀).mono fun δ hδ ↦ ?_)
    rcases hδ with ⟨x, hx, y, hy, hxy, t, ht, heq⟩
    exact le_sSup ⟨x, hx, y, hy, hxy, t, ht, by rw [← heq]⟩

/-- **Real-valued variational second-derivative supremum identity**: under the hypotheses of
`sSup_secondDiff_div_eq_ereal`, if `{ deriv (deriv f) s / deriv (deriv g) s | s ∈ (0, 1) }` is
bounded above in `ℝ`, then the corresponding real suprema coincide. -/
theorem sSup_secondDiff_div_eq_real {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 1)) (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 1)) (hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 1))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo 0 1))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo 0 1))
    (hg_sign : (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv g) s) ∨
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv g) s < 0))
    (hbdd : BddAbove { r : ℝ | ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      r = deriv (deriv f) s / deriv (deriv g) s }) :
    sSup { r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, x ≠ y ∧
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, r = secondDiff f x y t / secondDiff g x y t } =
      sSup { r : ℝ | ∃ s ∈ Set.Ioo (0 : ℝ) 1, r = deriv (deriv f) s / deriv (deriv g) s } := by
  let S₁ : Set ℝ := { r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, x ≠ y ∧
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, r = secondDiff f x y t / secondDiff g x y t }
  let S₂ : Set ℝ := { r : ℝ | ∃ s ∈ Set.Ioo (0 : ℝ) 1, r = deriv (deriv f) s / deriv (deriv g) s }
  have hsub : S₁ ⊆ S₂ := by
    intro r hr
    rcases hr with ⟨x, hx, y, hy, hxy, t, ht, rfl⟩
    obtain ⟨s, hs, heq⟩ := exists_deriv2_div_eq_secondDiff_div zero_lt_one
      hf_cont hg_cont hf_diff hg_diff hf_diff2 hg_diff2 hg_sign hx hy hxy ht
    exact ⟨s, hs, heq⟩
  have hS₁_ne : S₁.Nonempty :=
    ⟨_, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one,
      1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hS₂_ne : S₂.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hS₁_bdd : BddAbove S₁ := hbdd.mono hsub
  apply le_antisymm
  · exact csSup_le hS₁_ne fun r hr ↦ le_csSup hbdd (hsub hr)
  · refine csSup_le hS₂_ne fun r hr ↦ ?_
    rcases hr with ⟨s₀, hs₀, rfl⟩
    have hg2_ne : deriv (deriv g) s₀ ≠ 0 := by
      rcases hg_sign with hpos | hneg
      · exact (hpos s₀ hs₀).ne'
      · exact (hneg s₀ hs₀).ne
    have htend := tendsto_secondDiff_div_midpoint hs₀ hf_diff hg_diff
      (hf_diff2.differentiableAt (isOpen_Ioo.mem_nhds hs₀))
      (hg_diff2.differentiableAt (isOpen_Ioo.mem_nhds hs₀)) hg2_ne
    exact le_of_tendsto htend ((eventually_mem_secondDiff_div_set f g hs₀).mono
      fun δ hδ ↦ le_csSup hS₁_bdd hδ)

/-- **Non-vacuity and necessity witness**: for the smooth strictly convex functions
`f(t) = t ^ 2` and `g(t) = t ^ 4` on `[0, 1]`, `g''(s) = 12 * s ^ 2 > 0` on `(0, 1)`, yet both
the second-derivative ratio and the second-difference ratio are unbounded above. -/
theorem exists_strictConvexOn_secondDiff_div_unbounded :
    ∃ f g : ℝ → ℝ,
      StrictConvexOn ℝ (Set.Icc 0 1) f ∧ StrictConvexOn ℝ (Set.Icc 0 1) g ∧
      ContinuousOn f (Set.Icc 0 1) ∧ ContinuousOn g (Set.Icc 0 1) ∧
      DifferentiableOn ℝ f (Set.Ioo 0 1) ∧ DifferentiableOn ℝ g (Set.Ioo 0 1) ∧
      DifferentiableOn ℝ (deriv f) (Set.Ioo 0 1) ∧
      DifferentiableOn ℝ (deriv g) (Set.Ioo 0 1) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv g) s) ∧
      ¬ BddAbove { r : ℝ | ∃ s ∈ Set.Ioo (0 : ℝ) 1,
        r = deriv (deriv f) s / deriv (deriv g) s } ∧
      ¬ BddAbove { r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, x ≠ y ∧
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, r = secondDiff f x y t / secondDiff g x y t } := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2
  let g : ℝ → ℝ := fun t ↦ t ^ 4
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := (continuous_pow 2).continuousOn
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := (continuous_pow 4).continuousOn
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 1) := (differentiable_pow 2).differentiableOn
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 1) := (differentiable_pow 4).differentiableOn
  have hdf_eq : deriv f = fun s : ℝ ↦ 2 * s := by
    ext s
    simp [f]
  have hdg_eq : deriv g = fun s : ℝ ↦ 4 * s ^ 3 := by
    ext s
    simp [g]
  have hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo 0 1) := by
    rw [hdf_eq]
    exact ((differentiable_id).const_mul 2).differentiableOn
  have hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo 0 1) := by
    rw [hdg_eq]
    exact ((differentiable_pow 3).const_mul 4).differentiableOn
  have hd2f_eq : ∀ s : ℝ, deriv (deriv f) s = 2 := deriv2_sq_eq_two
  have hd2g_eq : ∀ s : ℝ, deriv (deriv g) s = 12 * s ^ 2 := by
    intro s
    rw [hdg_eq]
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * s ^ 2) s := by
      simpa using hasDerivAt_pow 3 s
    convert (hp.const_mul 4).deriv using 1
    ring
  have hg2_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv g) s := by
    intro s hs
    rw [hd2g_eq s]
    positivity [hs.1]
  have hf2_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv f) s := by
    intro s _
    rw [hd2f_eq s]
    norm_num
  have hf_sc : StrictConvexOn ℝ (Set.Icc 0 1) f :=
    strictConvexOn_of_deriv2_pos (convex_Icc 0 1) hf_cont (by simpa [interior_Icc] using hf2_pos)
  have hg_sc : StrictConvexOn ℝ (Set.Icc 0 1) g :=
    strictConvexOn_of_deriv2_pos (convex_Icc 0 1) hg_cont (by simpa [interior_Icc] using hg2_pos)
  have hunb_deriv : ¬ BddAbove { r : ℝ | ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      r = deriv (deriv f) s / deriv (deriv g) s } := by
    rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max M 6)
    have hn_pos : (0 : ℝ) < n := by linarith [le_max_right M 6]
    have hs_mem : (1 / (n : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨one_div_pos.mpr hn_pos, ?_⟩
      rw [div_lt_one hn_pos]
      linarith [le_max_right M 6]
    have hle := hM ⟨1 / (n : ℝ), hs_mem, rfl⟩
    rw [hd2f_eq, hd2g_eq] at hle
    have hval : (2 : ℝ) / (12 * (1 / (n : ℝ)) ^ 2) = (n : ℝ) ^ 2 / 6 := by
      field_simp [hn_pos.ne']
      ring
    rw [hval] at hle
    have hn_ge : (6 : ℝ) < n := lt_of_le_of_lt (le_max_right M 6) hn
    have hsq : (n : ℝ) < (n : ℝ) ^ 2 / 6 := by
      nlinarith
    linarith [le_max_left M 6]
  have hunb_diff : ¬ BddAbove { r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, x ≠ y ∧
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, r = secondDiff f x y t / secondDiff g x y t } := by
    intro hbdd
    have hereal := sSup_secondDiff_div_eq_ereal hf_cont hg_cont hf_diff hg_diff
      hf_diff2 hg_diff2 (Or.inl hg2_pos)
    obtain ⟨M, hM⟩ := hbdd
    have htop_le : sSup { r : EReal | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
        x ≠ y ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        r = ((secondDiff f x y t / secondDiff g x y t : ℝ) : EReal) } ≤ (M : EReal) := by
      refine sSup_le fun r hr ↦ ?_
      rcases hr with ⟨x, hx, y, hy, hxy, t, ht, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hM ⟨x, hx, y, hy, hxy, t, ht, rfl⟩)
    rw [hereal] at htop_le
    have hbdd_deriv : BddAbove { r : ℝ | ∃ s ∈ Set.Ioo (0 : ℝ) 1,
        r = deriv (deriv f) s / deriv (deriv g) s } := by
      refine ⟨M, fun r hr ↦ ?_⟩
      rcases hr with ⟨s, hs, rfl⟩
      have hmem : ((deriv (deriv f) s / deriv (deriv g) s : ℝ) : EReal) ∈
          { r : EReal | ∃ u ∈ Set.Ioo (0 : ℝ) 1,
            r = ((deriv (deriv f) u / deriv (deriv g) u : ℝ) : EReal) } :=
        ⟨s, hs, rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_sSup hmem).trans htop_le)
    exact hunb_deriv hbdd_deriv
  exact ⟨f, g, hf_sc, hg_sc, hf_cont, hg_cont, hf_diff, hg_diff, hf_diff2, hg_diff2,
    hg2_pos, hunb_deriv, hunb_diff⟩

end VariationalSupremum

end Variational
