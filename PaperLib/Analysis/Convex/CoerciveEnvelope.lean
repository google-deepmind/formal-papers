/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Mul
import TauCeti.Analysis.Convex.Subdifferential.Nonempty
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Coercive Global Convex Envelopes and Subgradient Attainment

Whole-space (`Set.univ`) convex minorants and envelopes, symmetries, Griewank–Rabier Theorem 2.1
for superlinear lower semicontinuous functions on finite-dimensional real normed spaces (including
dimension zero), and subgradient hull optimality criteria on arbitrary real Hilbert spaces:

1. **Global `Set.univ` envelope API**: identification of `IsConvexEnvelopeOn Set.univ` with
   `IsConvexEnvelopeOf Set.univ`, `isGLB_convexEnvelopeOf_univ_convexComb`, the sandwich criterion
   `isConvexEnvelopeOn_univ_of_convexComb_le`, right-translation and linear-equivalence invariance,
   and `Convex.monotoneOn_Ici_of_even`.
2. **Griewank–Rabier theorem & subgradient optimality**: global lower boundedness, localization to
   `Metric.closedBall 0 R`, Carathéodory attainment (`Module.finrank ℝ E + 1` points), continuity,
   nonempty dual and inner-product subdifferentials, subgradient propagation to active points, and
   the Hilbert-space subgradient hull criteria (`convexEnvelopeOf_eq_of_subgradientCondition`,
   `convexEnvelopeOf_eq_taylor_of_subgradientCondition`).
3. **Non-vacuity and sharpness witnesses**: explicit 1D double-well `x ↦ (x ^ 2 - 1) ^ 2`
   envelope via both sandwich and two-point subgradient criteria, and failure of finite
   convex-combination attainment for `x ↦ (1 + x ^ 2)⁻¹`.

## Main declarations

* `Convex.isConvexEnvelopeOn_univ_iff_isConvexEnvelopeOf`,
  `Convex.IsConvexEnvelopeOn.eq_convexEnvelopeOf_univ`,
  `Convex.isConvexEnvelopeOn_univ_convexEnvelopeOf`,
  `Convex.isGLB_convexEnvelopeOf_univ_convexComb`,
  `Convex.isConvexEnvelopeOn_univ_of_convexComb_le`, `Convex.IsConvexEnvelopeOn.comp_add_right`,
  `Convex.IsConvexEnvelopeOn.comp_sub_right`, `Convex.convexEnvelopeOf_univ_comp_add`,
  `Convex.convexEnvelopeOf_univ_comp_sub`, `Convex.convexEnvelopeOf_univ_comp_linearEquiv`,
  `Convex.monotoneOn_Ici_of_even`.
* `Convex.bddBelow_range_of_lowerSemicontinuous_superlinear`,
  `Convex.convexEnvelopeOf_univ_eq_closedBall`, `Convex.exists_caratheodory_convexEnvelopeOf_univ`,
  `Convex.continuous_convexEnvelopeOf_univ`,
  `Convex.subdifferential_convexEnvelopeOf_univ_nonempty`,
  `Convex.inner_subdifferential_convexEnvelopeOf_univ_nonempty`,
  `Convex.eq_sub_linear_of_caratheodory_mem_subdifferential`,
  `Convex.mem_subdifferential_of_caratheodory_mem_subdifferential`,
  `Convex.eq_sub_inner_of_caratheodory_mem_subdifferential`,
  `Convex.mem_inner_subdifferential_of_caratheodory_mem_subdifferential`,
  `Convex.convexEnvelopeOf_eq_of_subgradientCondition`,
  `Convex.convexEnvelopeOf_eq_taylor_of_subgradientCondition`.
* `Convex.isConvexEnvelopeOn_doubleWell`, `Convex.convexEnvelopeOf_doubleWell`,
  `Convex.convexEnvelopeOf_doubleWell_Icc`, `Convex.convexEnvelopeOf_inv_one_add_sq`,
  `Convex.not_exists_convexComb_convexEnvelopeOf_inv_one_add_sq_zero`.

## References

* Florian Behr, Georg Dolzmann, Klaus Hackl, Ghina Jezdan, *Analytical and numerical relaxation
  results for models in soil mechanics*, arXiv:2212.11783 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Convex

/-! ### 1. Global `Set.univ` Convex Envelopes, Sandwich Criterion, and Symmetries -/

section GlobalEnvelopeAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ℝ}

/-- On `Set.univ`, `IsConvexEnvelopeOn Set.univ f g` coincides with
`IsConvexEnvelopeOf Set.univ f g`. -/
theorem isConvexEnvelopeOn_univ_iff_isConvexEnvelopeOf :
    IsConvexEnvelopeOn Set.univ f g ↔ IsConvexEnvelopeOf Set.univ f g :=
  (isConvexEnvelopeOf_of_convex convex_univ).symm

/-- Any global convex envelope `g` of `f` on `Set.univ` equals `convexEnvelopeOf Set.univ f`. -/
theorem IsConvexEnvelopeOn.eq_convexEnvelopeOf_univ (hg : IsConvexEnvelopeOn Set.univ f g) :
    g = convexEnvelopeOf Set.univ f :=
  funext fun x ↦ (isConvexEnvelopeOn_univ_iff_isConvexEnvelopeOf.mp hg).eqOn_convexEnvelopeOf
    (by simp)

/-- Whenever `f` is bounded below globally, `convexEnvelopeOf Set.univ f` is the global convex
envelope of `f` on `Set.univ`. -/
theorem isConvexEnvelopeOn_univ_convexEnvelopeOf (hb : BddBelow (Set.range f)) :
    IsConvexEnvelopeOn Set.univ f (convexEnvelopeOf Set.univ f) :=
  isConvexEnvelopeOn_univ_iff_isConvexEnvelopeOf.mpr <|
    isConvexEnvelopeOf_convexEnvelopeOf (by simpa only [image_univ] using hb)

private def globalConvexCombValues (f : E → ℝ) (x : E) : Set ℝ :=
  {r : ℝ | ∃ (n : ℕ) (w : Fin n → ℝ) (p : Fin n → E),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • p i = x) ∧ ∑ i, w i * f (p i) = r}

private lemma mem_globalConvexCombValues_self (f : E → ℝ) (x : E) :
    f x ∈ globalConvexCombValues f x :=
  ⟨1, fun _ ↦ 1, fun _ ↦ x, fun _ ↦ zero_le_one, by simp, by simp, by simp⟩

private lemma bddBelow_globalConvexCombValues (hb : BddBelow (Set.range f)) (x : E) :
    BddBelow (globalConvexCombValues f x) := by
  obtain ⟨m₀, hm₀⟩ := hb
  refine ⟨m₀, ?_⟩
  rintro _ ⟨n, w, p, hw0, hw1, -, rfl⟩
  calc m₀ = ∑ i : Fin n, w i * m₀ := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i : Fin n, w i * f (p i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm₀ ⟨p i, rfl⟩) (hw0 i)

private lemma sInf_globalConvexCombValues_le (hb : BddBelow (Set.range f)) {x₁ x₂ : E}
    {a b : ℝ} (ha : 0 ≤ a) (hb_nn : 0 ≤ b) (hab : a + b = 1)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ globalConvexCombValues f x₁)
    (hr₂ : r₂ ∈ globalConvexCombValues f x₂) :
    sInf (globalConvexCombValues f (a • x₁ + b • x₂)) ≤ a * r₁ + b * r₂ := by
  obtain ⟨n₁, w₁, p₁, hw₁0, hw₁1, hxp₁, rfl⟩ := hr₁
  obtain ⟨n₂, w₂, p₂, hw₂0, hw₂1, hxp₂, rfl⟩ := hr₂
  let w : Fin (n₁ + n₂) → ℝ := Fin.append (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j)
  let p : Fin (n₁ + n₂) → E := Fin.append p₁ p₂
  refine csInf_le (bddBelow_globalConvexCombValues hb _) ⟨n₁ + n₂, w, p, ?_, ?_, ?_, ?_⟩
  · exact Fin.addCases (fun i₁ ↦ by simpa [w] using mul_nonneg ha (hw₁0 i₁))
      fun i₂ ↦ by simpa [w] using mul_nonneg hb_nn (hw₂0 i₂)
  · rw [Fin.sum_univ_add]
    simp only [w, Fin.append_left, Fin.append_right, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab]
  · rw [Fin.sum_univ_add]
    simp only [w, p, Fin.append_left, Fin.append_right, mul_smul, ← Finset.smul_sum, hxp₁, hxp₂]
  · rw [Fin.sum_univ_add]
    simp only [w, p, Fin.append_left, Fin.append_right, mul_assoc, ← Finset.mul_sum]

private lemma convexOn_sInf_globalConvexCombValues (hb : BddBelow (Set.range f)) :
    ConvexOn ℝ Set.univ (fun z ↦ sInf (globalConvexCombValues f z)) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb_nn hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : ∀ r₁ ∈ globalConvexCombValues f x₁,
      sInf (globalConvexCombValues f (a • x₁ + b • x₂)) - a * r₁ ≤
        b * sInf (globalConvexCombValues f x₂) := fun r₁ hr₁ ↦ by
    rcases eq_or_lt_of_le hb_nn with rfl | hb_pos
    · linarith [sInf_globalConvexCombValues_le hb ha le_rfl hab hr₁
        (mem_globalConvexCombValues_self f x₂)]
    · have hdiv : (sInf (globalConvexCombValues f (a • x₁ + b • x₂)) - a * r₁) / b ≤
          sInf (globalConvexCombValues f x₂) :=
        le_csInf ⟨f x₂, mem_globalConvexCombValues_self f x₂⟩ fun r₂ hr₂ ↦ (div_le_iff₀ hb_pos).2
          (by linarith [sInf_globalConvexCombValues_le hb ha hb_pos.le hab hr₁ hr₂])
      have hmul := mul_le_mul_of_nonneg_left hdiv hb_pos.le
      rw [mul_div_cancel₀ _ hb_pos.ne'] at hmul; linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · linarith [h1 (f x₁) (mem_globalConvexCombValues_self f x₁)]
  · have hdiv : (sInf (globalConvexCombValues f (a • x₁ + b • x₂)) -
        b * sInf (globalConvexCombValues f x₂)) / a ≤ sInf (globalConvexCombValues f x₁) :=
      le_csInf ⟨f x₁, mem_globalConvexCombValues_self f x₁⟩ fun r₁ hr₁ ↦
        (div_le_iff₀ ha_pos).2 (by linarith [h1 r₁ hr₁])
    have hmul := mul_le_mul_of_nonneg_left hdiv ha_pos.le
    rw [mul_div_cancel₀ _ ha_pos.ne'] at hmul; linarith

/-- Whenever `f` is bounded below globally, `convexEnvelopeOf Set.univ f x` is the greatest lower
bound of all finite convex-combination averages `∑ i, w i * f (p i)` with `∑ i, w i • p i = x`. -/
theorem isGLB_convexEnvelopeOf_univ_convexComb (hb : BddBelow (Set.range f)) (x : E) :
    IsGLB {r : ℝ | ∃ (n : ℕ) (w : Fin n → ℝ) (p : Fin n → E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • p i = x) ∧ ∑ i, w i * f (p i) = r}
      (convexEnvelopeOf Set.univ f x) := by
  have hbdd : BddBelow (f '' Set.univ) := by simpa only [image_univ] using hb
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, w, p, hw0, hw1, rfl, rfl⟩
    exact convexEnvelopeOf_le_sum_of_convexComb hbdd (fun i _ ↦ hw0 i) hw1 (fun _ _ ↦ mem_univ _)
  · intro m hm
    let h : E → ℝ := fun z ↦ sInf (globalConvexCombValues f z)
    have hmin : IsConvexMinorantOf Set.univ f h := (isConvexMinorantOf_of_convex convex_univ).mpr
      ⟨convexOn_sInf_globalConvexCombValues hb, fun z _ ↦
        csInf_le (bddBelow_globalConvexCombValues hb z) (mem_globalConvexCombValues_self f z)⟩
    have hm_le_h : m ≤ h x := le_csInf ⟨f x, mem_globalConvexCombValues_self f x⟩ fun r hr ↦ hm hr
    exact hm_le_h.trans
      (le_convexEnvelopeOf_of_mem hmin (subset_convexHull ℝ Set.univ (mem_univ x)))

/-- **Convex-combination sandwich criterion**: if `g` is globally convex on `Set.univ`, satisfies
`g ≤ f` everywhere, and every `x` is a finite convex combination `∑ i, w i • p i` with
`∑ i, w i * f (p i) ≤ g x`, then `g` is the global convex envelope of `f` on `Set.univ`. -/
theorem isConvexEnvelopeOn_univ_of_convexComb_le (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_le : ∀ x : E, g x ≤ f x)
    (hcomb : ∀ x : E, ∃ (n : ℕ) (w : Fin n → ℝ) (p : Fin n → E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • p i = x) ∧
        ∑ i, w i * f (p i) ≤ g x) :
    IsConvexEnvelopeOn Set.univ f g := by
  refine ⟨⟨hg_conv, fun x _ ↦ hg_le x⟩, fun h hh x _ ↦ ?_⟩
  obtain ⟨n, w, p, hw0, hw1, hpx, hle⟩ := hcomb x
  calc h x = h (∑ i, w i • p i) := by rw [hpx]
    _ ≤ ∑ i, w i * f (p i) :=
        hh.le_sum_of_convexComb (s := Finset.univ) (fun i _ ↦ hw0 i) hw1 (fun _ _ ↦ mem_univ _)
    _ ≤ g x := hle

private lemma isConvexMinorantOn_comp_add_right {C : Set E} (h : IsConvexMinorantOn C f g) (a : E) :
    IsConvexMinorantOn ((· + a) ⁻¹' C) (fun x ↦ f (x + a)) (fun x ↦ g (x + a)) := by
  have hpt (x y : E) (b c : ℝ) (hbc : b + c = 1) :
      b • x + c • y + a = b • (x + a) + c • (y + a) := by
    calc b • x + c • y + a = b • x + c • y + (b + c) • a := by rw [hbc, one_smul]
      _ = b • (x + a) + c • (y + a) := by module
  refine ⟨⟨fun x hx y hy b c hb hc hbc ↦ ?_, fun x hx y hy b c hb hc hbc ↦ ?_⟩,
    fun x hx ↦ h.2 (x + a) hx⟩
  · change (b • x + c • y) + a ∈ C; rw [hpt x y b c hbc]; exact h.1.1 hx hy hb hc hbc
  · dsimp only; rw [hpt x y b c hbc]; exact h.1.2 hx hy hb hc hbc

/-- Right-translation invariance of `IsConvexEnvelopeOn` under `x ↦ x + a`. -/
theorem IsConvexEnvelopeOn.comp_add_right {C : Set E} (h : IsConvexEnvelopeOn C f g) (a : E) :
    IsConvexEnvelopeOn ((· + a) ⁻¹' C) (fun x ↦ f (x + a)) (fun x ↦ g (x + a)) := by
  refine ⟨isConvexMinorantOn_comp_add_right h.1 a, fun k hk x hx ↦ ?_⟩
  have hk' := isConvexMinorantOn_comp_add_right hk (-a)
  have hpre : (· + -a) ⁻¹' ((· + a) ⁻¹' C) = C := by ext z; simp
  rw [hpre] at hk'
  have hk'' : IsConvexMinorantOn C f (fun z ↦ k (z + -a)) :=
    hk'.congr (fun z _ ↦ by simp) (Set.eqOn_refl _ C)
  simpa using h.2 _ hk'' (x + a) hx

/-- Right-translation invariance of `IsConvexEnvelopeOn` under `x ↦ x - a`. -/
theorem IsConvexEnvelopeOn.comp_sub_right {C : Set E} (h : IsConvexEnvelopeOn C f g) (a : E) :
    IsConvexEnvelopeOn ((· - a) ⁻¹' C) (fun x ↦ f (x - a)) (fun x ↦ g (x - a)) := by
  simpa only [sub_eq_add_neg] using h.comp_add_right (-a)

/-- Right-translation invariance of the canonical global convex envelope under `z ↦ z + a`. -/
theorem convexEnvelopeOf_univ_comp_add (f : E → ℝ) (a x : E) :
    convexEnvelopeOf Set.univ (fun z ↦ f (z + a)) x = convexEnvelopeOf Set.univ f (x + a) := by
  simp only [convexEnvelopeOf_def]; congr 1; ext y; constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun z ↦ g (z - a), ?_, by simp⟩
    have htr := isConvexMinorantOn_comp_add_right
      ((isConvexMinorantOf_of_convex convex_univ).mp hg) (-a)
    rw [show (· + -a) ⁻¹' Set.univ = Set.univ from rfl] at htr
    exact (isConvexMinorantOf_of_convex convex_univ).mpr <|
      htr.congr (fun z _ ↦ by simp) fun z _ ↦ by simp [sub_eq_add_neg]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun z ↦ g (z + a), ?_, rfl⟩
    have htr := isConvexMinorantOn_comp_add_right
      ((isConvexMinorantOf_of_convex convex_univ).mp hg) a
    rw [show (· + a) ⁻¹' Set.univ = Set.univ from rfl] at htr
    exact (isConvexMinorantOf_of_convex convex_univ).mpr htr

/-- Right-translation invariance of the canonical global convex envelope under `z ↦ z - a`. -/
theorem convexEnvelopeOf_univ_comp_sub (f : E → ℝ) (a x : E) :
    convexEnvelopeOf Set.univ (fun z ↦ f (z - a)) x = convexEnvelopeOf Set.univ f (x - a) := by
  simpa only [sub_eq_add_neg] using convexEnvelopeOf_univ_comp_add f (-a) x

/-- Linear-equivalence invariance of the canonical global convex envelope on `Set.univ`. -/
theorem convexEnvelopeOf_univ_comp_linearEquiv {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    (e : E' ≃ₗ[ℝ] E) (f : E → ℝ) (x : E') :
    convexEnvelopeOf Set.univ (f ∘ e) x = convexEnvelopeOf Set.univ f (e x) := by
  simp only [convexEnvelopeOf_def]; congr 1; ext y; constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g ∘ e.symm, ?_, by simp⟩
    have htr := ((isConvexMinorantOf_of_convex convex_univ).mp hg).comp_linearEquiv e.symm
    rw [show e.symm ⁻¹' Set.univ = Set.univ from rfl] at htr
    exact (isConvexMinorantOf_of_convex convex_univ).mpr <|
      htr.congr (fun z _ ↦ by simp) (Set.eqOn_refl _ _)
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g ∘ e, ?_, rfl⟩
    have htr := ((isConvexMinorantOf_of_convex convex_univ).mp hg).comp_linearEquiv e
    rw [show e ⁻¹' Set.univ = Set.univ from rfl] at htr
    exact (isConvexMinorantOf_of_convex convex_univ).mpr htr

/-- Every globally convex even function `f : ℝ → ℝ` is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_Ici_of_even {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (heven : Function.Even f) : MonotoneOn f (Set.Ici 0) := by
  have hzero : ∀ y : ℝ, f 0 ≤ f y := fun y ↦ by
    have hmid := hf.2 (mem_univ (-y)) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, heven y] at hmid
    rw [show (1 / 2 : ℝ) * (-y) + (1 / 2 : ℝ) * y = 0 by ring] at hmid; linarith
  intro x hx y _ hxy
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · exact hzero y
  · have hy_pos : 0 < y := hx_pos.trans_le hxy
    let t : ℝ := x / y
    have ht0 : 0 ≤ t := div_nonneg hx_pos.le hy_pos.le
    have ht1 : t ≤ 1 := (div_le_one hy_pos).mpr hxy
    have hconv := hf.2 (mem_univ (0 : ℝ)) (mem_univ y) (sub_nonneg.mpr ht1) ht0
      (sub_add_cancel 1 t)
    have hcomb : (1 - t) • (0 : ℝ) + t • y = x := by
      simp only [smul_eq_mul, mul_zero, zero_add, t]; exact div_mul_cancel₀ x hy_pos.ne'
    rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv
    have hstep := mul_le_mul_of_nonneg_left (hzero y) (sub_nonneg.mpr ht1)
    linarith

end GlobalEnvelopeAPI

/-! ### 2. Griewank–Rabier Theorem 2.1 and Subgradient Hull Optimality -/

section CoerciveGriewankRabier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Any lower semicontinuous superlinear function `f : E → ℝ` on a proper real normed space is
globally bounded below (in fact attains a global minimum). -/
theorem bddBelow_range_of_lowerSemicontinuous_superlinear [ProperSpace E] {f : E → ℝ}
    (hf_lsc : LowerSemicontinuous f)
    (hf_sup : Tendsto (fun x ↦ f x / ‖x‖) (cocompact E) atTop) :
    BddBelow (Set.range f) := by
  have hf_top : Tendsto f (cocompact E) atTop :=
    (hf_sup.atTop_mul_atTop₀ tendsto_norm_cocompact_atTop).congr' <| by
      filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
      exact div_mul_cancel₀ _ hx.ne'
  obtain ⟨K, hK, hK_ge⟩ := mem_cocompact.mp (tendsto_atTop.1 hf_top (f 0))
  obtain ⟨x₀, -, hx₀⟩ := (hf_lsc.lowerSemicontinuousOn (insert (0 : E) K)).exists_isMinOn
    (⟨0, mem_insert 0 K⟩ : (insert (0 : E) K).Nonempty) (hK.insert 0)
  refine ⟨f x₀, ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ insert (0 : E) K
  · exact hx₀ hy
  · exact (hx₀ (mem_insert 0 K)).trans (hK_ge fun h ↦ hy (mem_insert_of_mem 0 h))

private lemma le_convexEnvelopeOf_closedBall_step {f : E → ℝ}
    (hb : BddBelow (Set.range f)) {x z₀ : E} {R₀ MN m₀ F₀ K α : ℝ} {n : ℕ}
    {I₀ I₁ : Finset (Fin n)} {w : Fin n → ℝ} {p : Fin n → E}
    (hI_disj : Disjoint I₀ I₁) (hI_union : I₀ ∪ I₁ = Finset.univ)
    (hw0 : ∀ i, 0 ≤ w i) (hcomb : ∑ i, w i • p i = x) (hα_def : α = ∑ i ∈ I₁, w i)
    (h1α_ge : 1 / 2 ≤ 1 - α) (h1α_pos : 0 < 1 - α) (hK_nn : 0 ≤ K) (hK_ge : MN - m₀ ≤ K)
    (hN_le : ‖x‖ + 2 ≤ R₀) (hz₀_def : z₀ = ∑ i ∈ I₀, (w i / (1 - α)) • p i)
    (hz₀_mem : z₀ ∈ Metric.closedBall (0 : E) R₀)
    (hF₀_eq : (1 - α) * F₀ = ∑ i ∈ I₀, w i * f (p i)) (hm₀_le_F₀ : m₀ ≤ F₀)
    (hgR₀_z₀ : convexEnvelopeOf (Metric.closedBall (0 : E) R₀) f z₀ ≤ F₀)
    (hMN : ∀ y ∈ Metric.closedBall x 1,
      convexEnvelopeOf (Metric.closedBall (0 : E) (‖x‖ + 2)) f y ≤ MN)
    (hgrowth₂ : ∀ i ∈ I₁, F₀ + 2 * K * (‖p i‖ + ‖x‖) ≤ f (p i))
    (hzx : z₀ ≠ x) :
    convexEnvelopeOf (Metric.closedBall (0 : E) R₀) f x ≤ ∑ i, w i * f (p i) := by
  have hbddR₀ : BddBelow (f '' Metric.closedBall (0 : E) R₀) :=
    BddBelow.mono (image_subset_range f _) hb
  set gR₀ := convexEnvelopeOf (Metric.closedBall (0 : E) R₀) f
  let t : ℝ := ‖x - z₀‖
  have ht_pos : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzx))
  have h1t_pos : 0 < 1 + t := by linarith
  let u : E := ∑ i ∈ I₁, w i • (p i - x)
  have h1α_z₀ : (1 - α) • z₀ = ∑ i ∈ I₀, w i • p i := by
    rw [hz₀_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ h1α_pos.ne']
  have hu_eq : (1 - α) • (x - z₀) = u := by
    rw [smul_sub, h1α_z₀, sub_smul, one_smul, show α • x = ∑ i ∈ I₁, w i • x by
      rw [hα_def, Finset.sum_smul]]
    have hx_split : x = ∑ i ∈ I₀, w i • p i + ∑ i ∈ I₁, w i • p i := by
      rw [← Finset.sum_union hI_disj, hI_union, hcomb]
    nth_rw 1 [hx_split]
    rw [show (∑ i ∈ I₀, w i • p i + ∑ i ∈ I₁, w i • p i - ∑ i ∈ I₁, w i • x) -
        ∑ i ∈ I₀, w i • p i = ∑ i ∈ I₁, w i • p i - ∑ i ∈ I₁, w i • x by abel,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  have ht_bd : t ≤ 2 * ∑ i ∈ I₁, w i * (‖p i‖ + ‖x‖) := by
    have hnorm : (1 - α) * t = ‖u‖ := by
      simpa [t, norm_smul, Real.norm_of_nonneg h1α_pos.le] using congrArg norm hu_eq
    have hu_le : ‖u‖ ≤ ∑ i ∈ I₁, w i * (‖p i‖ + ‖x‖) :=
      (norm_sum_le _ _).trans <| (Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hw0 i)]).trans_le <|
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw0 i)
    nlinarith
  let q : E := x + (1 / t) • (x - z₀)
  have hq_ball1 : q ∈ Metric.closedBall x 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, show q - x = (1 / t) • (x - z₀) by simp [q],
      norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr ht_pos.le)]
    simp [t, ht_pos.ne']
  have hq_ballN : q ∈ Metric.closedBall (0 : E) (‖x‖ + 2) := by
    have hq1 := hq_ball1; rw [Metric.mem_closedBall, dist_eq_norm] at hq1
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((norm_add_le (q - x) x).trans' (by rw [sub_add_cancel])).trans (by linarith)
  have hconv_gR₀ : ConvexOn ℝ (Metric.closedBall (0 : E) R₀) gR₀ := by
    simpa only [(convex_closedBall (0 : E) R₀).convexHull_eq] using
      convexOn_convexEnvelopeOf hbddR₀
  have hx_comb : (1 / (1 + t)) • z₀ + (t / (1 + t)) • q = x := by
    dsimp only [q]
    rw [smul_add, smul_smul, show (t / (1 + t)) * (1 / t) = 1 / (1 + t) by
      field_simp [ht_pos.ne'], smul_sub]
    calc (1 / (1 + t)) • z₀ + ((t / (1 + t)) • x + ((1 / (1 + t)) • x - (1 / (1 + t)) • z₀))
        = (t / (1 + t) + 1 / (1 + t)) • x := by rw [add_smul]; abel
      _ = x := by rw [show t / (1 + t) + 1 / (1 + t) = 1 by field_simp [h1t_pos.ne']; ring,
          one_smul]
  have hgR₀_x : gR₀ x ≤ (1 / (1 + t)) * gR₀ z₀ + (t / (1 + t)) * gR₀ q := by
    have h2 := hconv_gR₀.2 hz₀_mem (Metric.closedBall_subset_closedBall hN_le hq_ballN)
      (div_nonneg zero_le_one h1t_pos.le) (div_nonneg ht_pos.le h1t_pos.le)
      (by field_simp [h1t_pos.ne'])
    rw [hx_comb] at h2; simpa only [smul_eq_mul] using h2
  have hgR₀_q : gR₀ q ≤ MN :=
    (convexEnvelopeOf_mono_set (Metric.closedBall_subset_closedBall hN_le) hbddR₀
      (subset_convexHull ℝ _ hq_ballN)).trans (hMN q hq_ball1)
  have hsum_split : ∑ i, w i * f (p i) = ∑ i ∈ I₀, w i * f (p i) + ∑ i ∈ I₁, w i * f (p i) := by
    rw [← hI_union, Finset.sum_union hI_disj]
  have hnew_le_old : (1 / (1 + t)) * F₀ + (t / (1 + t)) * MN ≤ ∑ i, w i * f (p i) := by
    have h1t : 1 / (1 + t) - (1 - α) = α - t / (1 + t) := by field_simp [h1t_pos.ne']; ring
    have hsum_F₀ : ∑ i ∈ I₁, w i * (f (p i) - F₀) = ∑ i ∈ I₁, w i * f (p i) - α * F₀ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα_def]
    have hdiff : (1 / (1 + t)) * F₀ + (t / (1 + t)) * MN -
        ((1 - α) * F₀ + ∑ i ∈ I₁, w i * f (p i)) =
        (t / (1 + t)) * (MN - F₀) - ∑ i ∈ I₁, w i * (f (p i) - F₀) := by
      linear_combination F₀ * h1t + hsum_F₀
    have hleft : (t / (1 + t)) * (MN - F₀) ≤ t * K :=
      (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg ht_pos.le h1t_pos.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_self ht_pos.le (by linarith)) hK_nn)
    have hright : t * K ≤ ∑ i ∈ I₁, w i * (f (p i) - F₀) := by
      calc t * K ≤ (2 * ∑ i ∈ I₁, w i * (‖p i‖ + ‖x‖)) * K := mul_le_mul_of_nonneg_right ht_bd hK_nn
        _ = ∑ i ∈ I₁, w i * (2 * K * (‖p i‖ + ‖x‖)) := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i ∈ I₁, w i * (f (p i) - F₀) := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (by linarith [hgrowth₂ i hi]) (hw0 i)
    rw [hsum_split, ← hF₀_eq]; linarith
  calc gR₀ x ≤ (1 / (1 + t)) * gR₀ z₀ + (t / (1 + t)) * gR₀ q := hgR₀_x
    _ ≤ (1 / (1 + t)) * F₀ + (t / (1 + t)) * MN :=
        add_le_add (mul_le_mul_of_nonneg_left hgR₀_z₀ (div_nonneg zero_le_one h1t_pos.le))
          (mul_le_mul_of_nonneg_left hgR₀_q (div_nonneg ht_pos.le h1t_pos.le))
    _ ≤ ∑ i, w i * f (p i) := hnew_le_old

private lemma le_convexEnvelopeOf_closedBall_of_comb {f : E → ℝ}
    (hb : BddBelow (Set.range f)) {x : E} {R₀ MN m₀ A F_max K : ℝ}
    (hm₀ : ∀ y : E, m₀ ≤ f y) (hA : A = f x + 1 - m₀) (hA_pos : 0 < A)
    (hF_max : F_max = m₀ + 2 * A) (hK_nn : 0 ≤ K) (hK_ge : MN - m₀ ≤ K) (hN_le : ‖x‖ + 2 ≤ R₀)
    (hMN : ∀ y ∈ Metric.closedBall x 1,
      convexEnvelopeOf (Metric.closedBall (0 : E) (‖x‖ + 2)) f y ≤ MN)
    (hgrowth₁ : ∀ y : E, R₀ < ‖y‖ → m₀ + 2 * A ≤ f y)
    (hgrowth₂ : ∀ y : E, R₀ < ‖y‖ → F_max + 2 * K * (‖y‖ + ‖x‖) ≤ f y)
    {n : ℕ} {w : Fin n → ℝ} {p : Fin n → E} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hcomb : ∑ i, w i • p i = x) :
    convexEnvelopeOf (Metric.closedBall (0 : E) R₀) f x ≤ ∑ i, w i * f (p i) := by
  classical
  have hx_mem : x ∈ Metric.closedBall (0 : E) R₀ := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg x]
  have hbddR₀ : BddBelow (f '' Metric.closedBall (0 : E) R₀) :=
    BddBelow.mono (image_subset_range f _) hb
  by_cases hbig : f x + 1 < ∑ i, w i * f (p i)
  · exact (convexEnvelopeOf_le_of_mem hbddR₀ hx_mem).trans (by linarith)
  · push Not at hbig
    let I₀ := Finset.univ.filter fun i : Fin n ↦ ‖p i‖ ≤ R₀
    let I₁ := Finset.univ.filter fun i : Fin n ↦ R₀ < ‖p i‖
    have hI_disj : Disjoint I₀ I₁ :=
      Finset.disjoint_filter.mpr fun i _ hi0 hi1 ↦ not_le_of_gt hi1 hi0
    have hI_union : I₀ ∪ I₁ = Finset.univ := by
      ext i; simp only [I₀, I₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (le_or_gt ‖p i‖ R₀)
    let α : ℝ := ∑ i ∈ I₁, w i
    have hsum_I₀ : ∑ i ∈ I₀, w i = 1 - α := by
      have hsplit := Finset.sum_union hI_disj (f := w); rw [hI_union, hw1] at hsplit; linarith
    have hsum_split : ∑ i, w i * f (p i) = ∑ i ∈ I₀, w i * f (p i) + ∑ i ∈ I₁, w i * f (p i) := by
      rw [← hI_union, Finset.sum_union hI_disj]
    have hsum_I₀_lb : (1 - α) * m₀ ≤ ∑ i ∈ I₀, w i * f (p i) := by
      rw [← hsum_I₀, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm₀ (p i)) (hw0 i)
    have hsum_I₁_lb : α * (m₀ + 2 * A) ≤ ∑ i ∈ I₁, w i * f (p i) := by
      dsimp only [α]; rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (hgrowth₁ (p i) (Finset.mem_filter.mp hi).2) (hw0 i)
    have hα_le : α ≤ 1 / 2 := by
      have h2' : 2 * α ≤ 1 := le_of_mul_le_mul_right (by linarith) hA_pos; linarith
    have h1α_ge : 1 / 2 ≤ 1 - α := by linarith
    have h1α_pos : 0 < 1 - α := by linarith
    by_cases hα0 : α = 0
    · have hw_I₁_0 : ∀ i ∈ I₁, w i = 0 := fun i hi ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw0 j).mp hα0 i hi
      have hz₁ : ∑ i ∈ I₁, w i • p i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw_I₁_0 i hi, zero_smul]
      have hz₂ : ∑ i ∈ I₁, w i * f (p i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw_I₁_0 i hi, zero_mul]
      have hcomb₀ : ∑ i ∈ I₀, w i • p i = x := by
        rw [← hcomb, ← hI_union, Finset.sum_union hI_disj, hz₁, add_zero]
      rw [hsum_split, hz₂, add_zero, ← hcomb₀]
      exact convexEnvelopeOf_le_sum_of_convexComb hbddR₀ (fun i _ ↦ hw0 i) (by linarith) fun i hi ↦
        by rw [Metric.mem_closedBall, dist_zero_right]; exact (Finset.mem_filter.mp hi).2
    · let z₀ : E := ∑ i ∈ I₀, (w i / (1 - α)) • p i
      let F₀ : ℝ := ∑ i ∈ I₀, (w i / (1 - α)) * f (p i)
      have hz₀_w_nn : ∀ i ∈ I₀, 0 ≤ w i / (1 - α) := fun i _ ↦ div_nonneg (hw0 i) h1α_pos.le
      have hz₀_w_sum : ∑ i ∈ I₀, w i / (1 - α) = 1 := by
        rw [← Finset.sum_div, hsum_I₀, div_self h1α_pos.ne']
      have hz₀_mem : z₀ ∈ Metric.closedBall (0 : E) R₀ := by
        rw [← (convex_closedBall (0 : E) R₀).convexHull_eq]
        exact (convex_convexHull ℝ _).sum_mem hz₀_w_nn hz₀_w_sum fun i hi ↦
          subset_convexHull ℝ _ <| by
            rw [Metric.mem_closedBall, dist_zero_right]; exact (Finset.mem_filter.mp hi).2
      have hgR₀_z₀ : convexEnvelopeOf (Metric.closedBall (0 : E) R₀) f z₀ ≤ F₀ :=
        convexEnvelopeOf_le_sum_of_convexComb hbddR₀ hz₀_w_nn hz₀_w_sum fun i hi ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact (Finset.mem_filter.mp hi).2
      have hF₀_eq : (1 - α) * F₀ = ∑ i ∈ I₀, w i * f (p i) := by
        dsimp only [F₀]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ h1α_pos.ne']
      have hm₀_le_F₀ : m₀ ≤ F₀ :=
        (show m₀ = ∑ i ∈ I₀, (w i / (1 - α)) * m₀ by rw [← Finset.sum_mul, hz₀_w_sum, one_mul]) ▸
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hm₀ (p i)) (hz₀_w_nn i hi)
      have hF₀_le_max : F₀ ≤ F_max := by
        have hI₁_m₀ : α * m₀ ≤ ∑ i ∈ I₁, w i * f (p i) := by
          dsimp only [α]; rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hm₀ (p i)) (hw0 i)
        have h2 := mul_le_mul_of_nonneg_right h1α_ge (sub_nonneg.mpr hm₀_le_F₀); linarith
      by_cases hzx : z₀ = x
      · calc convexEnvelopeOf (Metric.closedBall (0 : E) R₀) f x
            = convexEnvelopeOf (Metric.closedBall (0 : E) R₀) f z₀ := by rw [hzx]
          _ ≤ F₀ := hgR₀_z₀
          _ ≤ ∑ i ∈ I₀, w i * f (p i) + ∑ i ∈ I₁, w i * f (p i) := by
              rw [show F₀ = (1 - α) * F₀ + α * F₀ by ring, hF₀_eq]; refine add_le_add_right ?_ _
              dsimp only [α]; rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (by
                have hgt := hgrowth₂ (p i) (Finset.mem_filter.mp hi).2
                have hnn : 0 ≤ 2 * K * (‖p i‖ + ‖x‖) := by positivity
                linarith) (hw0 i)
          _ = ∑ i, w i * f (p i) := hsum_split.symm
      · exact le_convexEnvelopeOf_closedBall_step hb hI_disj hI_union hw0 hcomb rfl h1α_ge
          h1α_pos hK_nn hK_ge hN_le rfl hz₀_mem hF₀_eq hm₀_le_F₀ hgR₀_z₀ hMN
          (fun i hi ↦ by linarith [hgrowth₂ (p i) (Finset.mem_filter.mp hi).2]) hzx

/-- **Griewank–Rabier localization to a closed ball**: for a lower semicontinuous superlinear
function `f : E → ℝ` on a finite-dimensional real normed space and any `x : E`, there exists
`R₀ > ‖x‖` such that
`convexEnvelopeOf (Metric.closedBall 0 R) f x = convexEnvelopeOf Set.univ f x` for all `R ≥ R₀`.
-/
theorem convexEnvelopeOf_univ_eq_closedBall [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf_lsc : LowerSemicontinuous f)
    (hf_sup : Tendsto (fun x ↦ f x / ‖x‖) (cocompact E) atTop) (x : E) :
    ∃ R₀ : ℝ, ‖x‖ < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      convexEnvelopeOf (Metric.closedBall (0 : E) R) f x = convexEnvelopeOf Set.univ f x := by
  have hb : BddBelow (Set.range f) :=
    bddBelow_range_of_lowerSemicontinuous_superlinear hf_lsc hf_sup
  have ⟨m₀, hm₀⟩ := hb
  have hm₀' : ∀ y : E, m₀ ≤ f y := fun y ↦ hm₀ ⟨y, rfl⟩
  let N : ℝ := ‖x‖ + 2
  have hgN_conv : ConvexOn ℝ (Metric.ball (0 : E) N)
      (convexEnvelopeOf (Metric.closedBall (0 : E) N) f) := by
    have hbddN : BddBelow (f '' Metric.closedBall (0 : E) N) :=
      BddBelow.mono (image_subset_range f _) hb
    have h1 := convexOn_convexEnvelopeOf hbddN
    rw [(convex_closedBall (0 : E) N).convexHull_eq] at h1
    exact h1.subset Metric.ball_subset_closedBall (convex_ball 0 N)
  have hgN_cont : ContinuousOn (convexEnvelopeOf (Metric.closedBall (0 : E) N) f)
      (Metric.closedBall x 1) :=
    (hgN_conv.continuousOn Metric.isOpen_ball).mono fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy; rw [Metric.mem_ball, dist_zero_right]
      exact ((norm_add_le (y - x) x).trans' (by rw [sub_add_cancel])).trans_lt (by linarith)
  obtain ⟨y₀, -, hy₀_max⟩ := (isCompact_closedBall x 1).exists_isMaxOn
    ⟨x, Metric.mem_closedBall_self zero_le_one⟩ hgN_cont
  let MN : ℝ := convexEnvelopeOf (Metric.closedBall (0 : E) N) f y₀
  let A : ℝ := f x + 1 - m₀; have hA_pos : 0 < A := by linarith [hm₀' x]
  let F_max : ℝ := m₀ + 2 * A; let K : ℝ := max (MN - m₀) 0; have hK_nn : 0 ≤ K := le_max_right _ _
  let L : ℝ := 2 * K + 2 * A + |m₀| + |F_max| + 2 * K * ‖x‖ + 1
  obtain ⟨S_cpt, hS_cpt, hS_mem⟩ := mem_cocompact.mp
    ((hf_sup.eventually_ge_atTop L).and (tendsto_norm_cocompact_atTop.eventually_ge_atTop 1))
  obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hS_cpt.isBounded
  let R₀ : ℝ := max R₁ N; have hN_le : N ≤ R₀ := le_max_right R₁ N
  have hgrowth : ∀ y : E, R₀ < ‖y‖ → L ≤ f y / ‖y‖ ∧ 1 ≤ ‖y‖ := fun y hy ↦
    hS_mem fun hyS ↦ by
      have hy_ball := hR₁ hyS; rw [Metric.mem_closedBall, dist_zero_right] at hy_ball
      linarith [le_max_left R₁ N]
  have hgrowth₁ : ∀ y : E, R₀ < ‖y‖ → m₀ + 2 * A ≤ f y := fun y hy ↦ by
    obtain ⟨hL, hn⟩ := hgrowth y hy
    have hLy : L * ‖y‖ ≤ f y := (le_div_iff₀ (zero_lt_one.trans_le hn)).mp hL
    have hrest : 0 ≤ (2 * K + |F_max| + 2 * K * ‖x‖ + 1) * ‖y‖ := by positivity
    nlinarith [le_abs_self m₀, le_mul_of_one_le_right (abs_nonneg m₀) hn,
      le_mul_of_one_le_right (by positivity : 0 ≤ 2 * A) hn]
  have hgrowth₂ : ∀ y : E, R₀ < ‖y‖ → F_max + 2 * K * (‖y‖ + ‖x‖) ≤ f y := fun y hy ↦ by
    obtain ⟨hL, hn⟩ := hgrowth y hy
    have hLy : L * ‖y‖ ≤ f y := (le_div_iff₀ (zero_lt_one.trans_le hn)).mp hL
    have hrest : 0 ≤ (2 * A + |m₀| + 1) * ‖y‖ := by positivity
    nlinarith [le_abs_self F_max, le_mul_of_one_le_right (abs_nonneg F_max) hn,
      le_mul_of_one_le_right (by positivity : 0 ≤ 2 * K * ‖x‖) hn]
  have hb_univ : BddBelow (f '' Set.univ) := by simpa only [image_univ] using hb
  have hR₀_eq : convexEnvelopeOf (Metric.closedBall (0 : E) R₀) f x =
      convexEnvelopeOf Set.univ f x := by
    refine le_antisymm ?_ ?_
    · refine (isGLB_convexEnvelopeOf_univ_convexComb hb x).2 ?_
      rintro _ ⟨n, w, p, hw0, hw1, hcomb, rfl⟩
      exact le_convexEnvelopeOf_closedBall_of_comb hb hm₀' rfl hA_pos rfl hK_nn
        (le_max_left _ _) hN_le (fun y hy ↦ hy₀_max hy) hgrowth₁ hgrowth₂ hw0 hw1 hcomb
    · exact convexEnvelopeOf_mono_set (subset_univ _) hb_univ
        (subset_convexHull ℝ _ <| by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
  refine ⟨R₀, by linarith, fun R hR ↦ le_antisymm ?_ ?_⟩
  · calc convexEnvelopeOf (Metric.closedBall (0 : E) R) f x
        ≤ convexEnvelopeOf (Metric.closedBall (0 : E) R₀) f x :=
          convexEnvelopeOf_mono_set (Metric.closedBall_subset_closedBall hR)
            (BddBelow.mono (image_subset_range f _) hb)
            (subset_convexHull ℝ _ <| by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      _ = convexEnvelopeOf Set.univ f x := hR₀_eq
  · exact convexEnvelopeOf_mono_set (subset_univ _) hb_univ
      (subset_convexHull ℝ _ <| by rw [Metric.mem_closedBall, dist_zero_right]; linarith)

/-- **Griewank–Rabier Carathéodory attainment**: for a lower semicontinuous superlinear function
`f : E → ℝ` on a finite-dimensional real normed space, `convexEnvelopeOf Set.univ f x` is attained
by a convex combination of at most `Module.finrank ℝ E + 1` points of `E`. -/
theorem exists_caratheodory_convexEnvelopeOf_univ [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf_lsc : LowerSemicontinuous f)
    (hf_sup : Tendsto (fun x ↦ f x / ‖x‖) (cocompact E) atTop) (x : E) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (p : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        (∑ i, w i • p i = x) ∧ (∑ i, w i * f (p i) = convexEnvelopeOf Set.univ f x) := by
  obtain ⟨R₀, hR₀_gt, hR₀_eq⟩ := convexEnvelopeOf_univ_eq_closedBall hf_lsc hf_sup x
  have hx_mem : x ∈ convexHull ℝ (Metric.closedBall (0 : E) R₀) :=
    subset_convexHull ℝ _ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hR₀_gt.le)
  obtain ⟨w, p, hw0, hw1, -, hcomb, hatt⟩ := exists_caratheodory_convexEnvelopeOf
    (isCompact_closedBall 0 R₀) (hf_lsc.lowerSemicontinuousOn (Metric.closedBall 0 R₀)) hx_mem
  exact ⟨w, p, hw0, hw1, hcomb, hatt.trans (hR₀_eq R₀ le_rfl)⟩

/-- **Griewank–Rabier continuity**: for a lower semicontinuous superlinear function `f : E → ℝ` on
a finite-dimensional real normed space, `convexEnvelopeOf Set.univ f` is globally continuous. -/
theorem continuous_convexEnvelopeOf_univ [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf_lsc : LowerSemicontinuous f)
    (hf_sup : Tendsto (fun x ↦ f x / ‖x‖) (cocompact E) atTop) :
    Continuous (convexEnvelopeOf Set.univ f) :=
  continuousOn_univ.mp <|
    (isConvexEnvelopeOn_univ_convexEnvelopeOf
      (bddBelow_range_of_lowerSemicontinuous_superlinear hf_lsc hf_sup)).convexOn.continuousOn
      isOpen_univ

/-- **Griewank–Rabier subdifferential nonemptiness (dual form)**: for a lower semicontinuous
superlinear function `f : E → ℝ` on a finite-dimensional real normed space, the continuous dual
subdifferential of `convexEnvelopeOf Set.univ f` is nonempty at every `x : E`. -/
theorem subdifferential_convexEnvelopeOf_univ_nonempty [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf_lsc : LowerSemicontinuous f)
    (hf_sup : Tendsto (fun x ↦ f x / ‖x‖) (cocompact E) atTop) (x : E) :
    (TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun z ↦ (convexEnvelopeOf Set.univ f z : EReal)) x).Nonempty := by
  have hconv := (isConvexEnvelopeOn_univ_convexEnvelopeOf
    (bddBelow_range_of_lowerSemicontinuous_superlinear hf_lsc hf_sup)).convexOn
  obtain ⟨ℓ, hℓ⟩ := hconv.exists_continuousLinearMap_add_le Filter.univ_mem
    (continuous_convexEnvelopeOf_univ hf_lsc hf_sup).continuousAt
  exact ⟨ℓ, (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ E).flip _).2 fun z ↦
    hℓ z (mem_univ z)⟩

/-- **Griewank–Rabier subdifferential nonemptiness (inner-product form)**: on a finite-dimensional
real inner product space, the inner-product subdifferential of `convexEnvelopeOf Set.univ f` is
nonempty at every `x : H`. -/
theorem inner_subdifferential_convexEnvelopeOf_univ_nonempty
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → ℝ} (hf_lsc : LowerSemicontinuous f)
    (hf_sup : Tendsto (fun x ↦ f x / ‖x‖) (cocompact H) atTop) (x : H) :
    (TauCeti.subdifferential (innerₗ H)
      (fun z ↦ (convexEnvelopeOf Set.univ f z : EReal)) x).Nonempty := by
  have hconv := (isConvexEnvelopeOn_univ_convexEnvelopeOf
    (bddBelow_range_of_lowerSemicontinuous_superlinear hf_lsc hf_sup)).convexOn
  obtain ⟨v, hv⟩ := hconv.exists_forall_add_inner_le isOpen_univ (mem_univ x)
  exact ⟨v, (TauCeti.mem_subdifferential_coe_iff (innerₗ H) _).2 fun y ↦ by
    rw [innerₗ_apply_apply]; exact hv y (mem_univ y)⟩

private lemma eq_sub_apply_of_attaining {G : Type*} [AddCommGroup G] [Module ℝ G]
    {f : G → ℝ} (hb : BddBelow (Set.range f))
    {ι : Type*} {s : Finset ι} {w : ι → ℝ} {p : ι → G} {x : G} (ℓ : G →ₗ[ℝ] ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hcomb : ∑ i ∈ s, w i • p i = x)
    (hatt : ∑ i ∈ s, w i * f (p i) = convexEnvelopeOf Set.univ f x)
    (hsub : ∀ z : G, convexEnvelopeOf Set.univ f x + ℓ (z - x) ≤ convexEnvelopeOf Set.univ f z)
    {i : ι} (hi : i ∈ s) (hwi : 0 < w i) :
    f (p i) - ℓ (p i) = convexEnvelopeOf Set.univ f x - ℓ x := by
  have hbdd : BddBelow (f '' Set.univ) := by simpa only [image_univ] using hb
  have hterm_nn : ∀ j ∈ s,
      0 ≤ w j * (f (p j) - (convexEnvelopeOf Set.univ f x + ℓ (p j - x))) := fun j hj ↦
    mul_nonneg (hw j hj) <| by
      linarith [hsub (p j), convexEnvelopeOf_le_of_mem hbdd (mem_univ (p j))]
  have hsum_zero :
      ∑ j ∈ s, w j * (f (p j) - (convexEnvelopeOf Set.univ f x + ℓ (p j - x))) = 0 := by
    have hexpand :
        ∑ j ∈ s, w j * (f (p j) - (convexEnvelopeOf Set.univ f x + ℓ (p j - x))) =
          (∑ j ∈ s, w j * f (p j)) - (∑ j ∈ s, w j) * convexEnvelopeOf Set.univ f x -
            ℓ (∑ j ∈ s, w j • p j - (∑ j ∈ s, w j) • x) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, map_sub,
        map_sum, map_smul, smul_eq_mul, ← Finset.sum_mul]; ring
    rw [hexpand, hatt, hsum, one_mul, hcomb, one_smul, sub_self, sub_self, map_zero, sub_zero]
  have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero i hi
  rcases mul_eq_zero.mp hi_zero with hwi0 | hdiff0
  · exact absurd hwi0 hwi.ne'
  · rw [map_sub] at hdiff0; linarith

/-- **Griewank–Rabier affine-intercept alignment (dual form)**: if `∑ i ∈ s, w i • p i = x`
attains `convexEnvelopeOf Set.univ f x`, and `ℓ` is a continuous dual subgradient of
`convexEnvelopeOf Set.univ f` at `x`, then every active point `p i` (`0 < w i`) satisfies
`f (p i) - ℓ (p i) = convexEnvelopeOf Set.univ f x - ℓ x`. -/
theorem eq_sub_linear_of_caratheodory_mem_subdifferential {f : E → ℝ} (hb : BddBelow (Set.range f))
    {ι : Type*} {s : Finset ι} {w : ι → ℝ} {p : ι → E} {x : E} {ℓ : StrongDual ℝ E}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hcomb : ∑ i ∈ s, w i • p i = x)
    (hatt : ∑ i ∈ s, w i * f (p i) = convexEnvelopeOf Set.univ f x)
    (hℓ : ℓ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun z ↦ (convexEnvelopeOf Set.univ f z : EReal)) x)
    {i : ι} (hi : i ∈ s) (hwi : 0 < w i) :
    f (p i) - ℓ (p i) = convexEnvelopeOf Set.univ f x - ℓ x := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hℓ
  exact eq_sub_apply_of_attaining hb ℓ.toLinearMap hw hsum hcomb hatt hℓ hi hwi

/-- **Griewank–Rabier subgradient propagation (dual form)**: if `∑ i ∈ s, w i • p i = x` attains
`convexEnvelopeOf Set.univ f x`, and `ℓ` is a continuous dual subgradient of
`convexEnvelopeOf Set.univ f` at `x`, then `ℓ` is a global subgradient of `f` at every active
point `p i` (`0 < w i`). -/
theorem mem_subdifferential_of_caratheodory_mem_subdifferential {f : E → ℝ}
    (hb : BddBelow (Set.range f)) {ι : Type*} {s : Finset ι} {w : ι → ℝ} {p : ι → E} {x : E}
    {ℓ : StrongDual ℝ E} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hcomb : ∑ i ∈ s, w i • p i = x) (hatt : ∑ i ∈ s, w i * f (p i) = convexEnvelopeOf Set.univ f x)
    (hℓ : ℓ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun z ↦ (convexEnvelopeOf Set.univ f z : EReal)) x)
    {i : ι} (hi : i ∈ s) (hwi : 0 < w i) :
    ℓ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f z : EReal)) (p i) := by
  have heq := eq_sub_linear_of_caratheodory_mem_subdifferential hb hw hsum hcomb hatt hℓ hi hwi
  rw [TauCeti.mem_subdifferential_coe_iff] at hℓ ⊢
  intro z
  have hbdd : BddBelow (f '' Set.univ) := by simpa only [image_univ] using hb
  have h1 : convexEnvelopeOf Set.univ f x + ℓ (z - x) ≤ convexEnvelopeOf Set.univ f z := hℓ z
  have h2 : convexEnvelopeOf Set.univ f z ≤ f z := convexEnvelopeOf_le_of_mem hbdd (mem_univ z)
  change f (p i) + ℓ (z - p i) ≤ f z
  rw [map_sub] at h1 ⊢; linarith

/-- **Griewank–Rabier affine-intercept alignment (inner-product form)**: inner-product analogue of
`eq_sub_linear_of_caratheodory_mem_subdifferential`. -/
theorem eq_sub_inner_of_caratheodory_mem_subdifferential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} (hb : BddBelow (Set.range f))
    {ι : Type*} {s : Finset ι} {w : ι → ℝ} {p : ι → H} {x v : H}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hcomb : ∑ i ∈ s, w i • p i = x)
    (hatt : ∑ i ∈ s, w i * f (p i) = convexEnvelopeOf Set.univ f x)
    (hv : v ∈ TauCeti.subdifferential (innerₗ H)
      (fun z ↦ (convexEnvelopeOf Set.univ f z : EReal)) x)
    {i : ι} (hi : i ∈ s) (hwi : 0 < w i) :
    f (p i) - ⟪v, p i⟫ = convexEnvelopeOf Set.univ f x - ⟪v, x⟫ := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hv
  let ℓ : H →ₗ[ℝ] ℝ := innerₗ H v
  have hsub : ∀ z : H, convexEnvelopeOf Set.univ f x + ℓ (z - x) ≤ convexEnvelopeOf Set.univ f z :=
    fun z ↦ by
      have hz := hv z
      rw [innerₗ_apply_apply, real_inner_comm] at hz
      rw [innerₗ_apply_apply]; exact hz
  simpa [ℓ] using
    eq_sub_apply_of_attaining hb ℓ hw hsum hcomb hatt hsub hi hwi

/-- **Griewank–Rabier subgradient propagation (inner-product form)**: inner-product analogue of
`mem_subdifferential_of_caratheodory_mem_subdifferential`. -/
theorem mem_inner_subdifferential_of_caratheodory_mem_subdifferential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} (hb : BddBelow (Set.range f))
    {ι : Type*} {s : Finset ι} {w : ι → ℝ} {p : ι → H} {x v : H}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hcomb : ∑ i ∈ s, w i • p i = x)
    (hatt : ∑ i ∈ s, w i * f (p i) = convexEnvelopeOf Set.univ f x)
    (hv : v ∈ TauCeti.subdifferential (innerₗ H)
      (fun z ↦ (convexEnvelopeOf Set.univ f z : EReal)) x)
    {i : ι} (hi : i ∈ s) (hwi : 0 < w i) :
    v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) (p i) := by
  have heq := eq_sub_inner_of_caratheodory_mem_subdifferential hb hw hsum hcomb hatt hv hi hwi
  rw [TauCeti.mem_subdifferential_coe_iff] at hv ⊢
  intro z
  have hbdd : BddBelow (f '' Set.univ) := by simpa only [image_univ] using hb
  have h1 := hv z
  have h2 : convexEnvelopeOf Set.univ f z ≤ f z := convexEnvelopeOf_le_of_mem hbdd (mem_univ z)
  rw [innerₗ_apply_apply, real_inner_comm, inner_sub_right] at h1
  rw [innerₗ_apply_apply, real_inner_comm, inner_sub_right]
  linarith

/-- **Subgradient hull optimality criterion**: on any real Hilbert space (without finite
dimensionality), if `(p i)_{i ∈ s}` and `v` satisfy `f (p i) + ⟪v, z - p i⟫ ≤ f z` for all
`i ∈ s`, `z : H` with equal affine intercepts `f (p i) - ⟪v, p i⟫ = f (p j) - ⟪v, p j⟫`, then
`convexEnvelopeOf Set.univ f y = ∑ i ∈ s, w i * f (p i)` at every convex combination
`y = ∑ i ∈ s, w i • p i`. -/
theorem convexEnvelopeOf_eq_of_subgradientCondition
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} {s : Finset ι} {f : H → ℝ} {p : ι → H} {v : H}
    (hsub : ∀ i ∈ s, ∀ z : H, f (p i) + ⟪v, z - p i⟫ ≤ f z)
    (heq : ∀ i ∈ s, ∀ j ∈ s, f (p i) - ⟪v, p i⟫ = f (p j) - ⟪v, p j⟫)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    convexEnvelopeOf Set.univ f (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i * f (p i) := by
  obtain ⟨i₀, hi₀⟩ : s.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hsum
  let c : ℝ := f (p i₀) - ⟪v, p i₀⟫
  have hminor : IsConvexMinorantOf Set.univ f (fun z ↦ ⟪v, z⟫ + c) :=
    (isConvexMinorantOf_of_convex convex_univ).mpr
      ⟨((innerₗ H v).convexOn convex_univ).add_const c, fun z _ ↦ by
        have h1 := hsub i₀ hi₀ z; rw [inner_sub_right] at h1; linarith⟩
  have hle_comb : convexEnvelopeOf Set.univ f (∑ i ∈ s, w i • p i) ≤ ∑ i ∈ s, w i * f (p i) := by
    rw [convexEnvelopeOf_def]
    refine csSup_le ⟨⟪v, ∑ i ∈ s, w i • p i⟫ + c, _, hminor, rfl⟩ ?_
    rintro _ ⟨h, hh, rfl⟩
    exact hh.le_sum_of_convexComb hw hsum (fun _ _ ↦ mem_univ _)
  have haff_eq : ⟪v, ∑ i ∈ s, w i • p i⟫ + c = ∑ i ∈ s, w i * f (p i) := by
    rw [inner_sum]
    have hc_sum : c = ∑ i ∈ s, w i * c := by rw [← Finset.sum_mul, hsum, one_mul]
    rw [hc_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [real_inner_smul_right, ← mul_add]
    congr 1; linarith [heq i hi i₀ hi₀]
  exact le_antisymm hle_comb (haff_eq ▸ le_convexEnvelopeOf_of_mem hminor (by simp))

/-- **Differentiable subgradient hull optimality**: under the hypotheses of
`convexEnvelopeOf_eq_of_subgradientCondition`, if `f` admits Fréchet gradient `g` at `p i₀` for some
`i₀ ∈ s`, then `v = g` and `convexEnvelopeOf Set.univ f y = f (p i₀) + ⟪g, y - p i₀⟫` for every
convex combination `y = ∑ i ∈ s, w i • p i`. -/
theorem convexEnvelopeOf_eq_taylor_of_subgradientCondition
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} {s : Finset ι} {f : H → ℝ} {p : ι → H} {v g : H}
    (hsub : ∀ i ∈ s, ∀ z : H, f (p i) + ⟪v, z - p i⟫ ≤ f z)
    (heq : ∀ i ∈ s, ∀ j ∈ s, f (p i) - ⟪v, p i⟫ = f (p j) - ⟪v, p j⟫)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hg : HasGradientAt f g (p i₀))
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    v = g ∧
      convexEnvelopeOf Set.univ f (∑ i ∈ s, w i • p i) =
        f (p i₀) + ⟪g, (∑ i ∈ s, w i • p i) - p i₀⟫ := by
  have hvg : v = g := by
    let u : H := g - v
    have hline : HasDerivAt (fun t : ℝ ↦ f (p i₀ + t • u) - t * ⟪v, u⟫)
        (⟪g, u⟫ - ⟪v, u⟫) 0 := by
      have hγ : HasDerivAt (fun t : ℝ ↦ p i₀ + t • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (p i₀)
      have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ H g) (p i₀ + (0 : ℝ) • u) := by
        simpa using (hasGradientAt_iff_hasFDerivAt.mp hg)
      have h1 := hf0.comp_hasDerivAt (0 : ℝ) hγ
      rw [InnerProductSpace.toDual_apply_apply] at h1
      have h2 : HasDerivAt (fun t : ℝ ↦ t * ⟪v, u⟫) ⟪v, u⟫ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const ⟪v, u⟫
      convert h1.fun_sub h2; rfl
    have hmin : IsLocalMin (fun t : ℝ ↦ f (p i₀ + t • u) - t * ⟪v, u⟫) 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        have hle := hsub i₀ hi₀ (p i₀ + t • u)
        rw [add_sub_cancel_left, real_inner_smul_right] at hle
        simp only [zero_smul, add_zero, zero_mul, sub_zero]; linarith
    have hzero : ⟪g, u⟫ - ⟪v, u⟫ = 0 := hmin.hasDerivAt_eq_zero hline
    have hnorm : ⟪u, u⟫ = 0 := by dsimp only [u]; rw [inner_sub_left]; exact hzero
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hnorm)).symm
  refine ⟨hvg, ?_⟩
  rw [convexEnvelopeOf_eq_of_subgradientCondition hsub heq hw hsum]
  subst hvg
  have hsum_val : ∑ i ∈ s, w i * f (p i) = ∑ i ∈ s, w i * (f (p i₀) + ⟪v, p i - p i₀⟫) :=
    Finset.sum_congr rfl fun i hi ↦ by
      congr 1; rw [inner_sub_right]; linarith [heq i hi i₀ hi₀]
  have hcomb_inner : ∑ i ∈ s, w i * (f (p i₀) + ⟪v, p i - p i₀⟫) =
      (∑ i ∈ s, w i) * f (p i₀) + ⟪v, (∑ i ∈ s, w i • p i) - (∑ i ∈ s, w i) • p i₀⟫ := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, inner_sub_right,
      mul_sub, Finset.sum_sub_distrib, ← real_inner_smul_right, ← inner_sum]
    rw [Finset.sum_smul]
  rw [hsum_val, hcomb_inner, hsum, one_mul, one_smul]

end CoerciveGriewankRabier

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness (1D double-well)**: the global convex envelope of `x ↦ (x ^ 2 - 1) ^ 2` on
`ℝ` is `0` on `[-1, 1]` and `(x ^ 2 - 1) ^ 2` outside `[-1, 1]`. -/
theorem isConvexEnvelopeOn_doubleWell :
    IsConvexEnvelopeOn Set.univ (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2)
      (fun x : ℝ ↦ if |x| ≤ 1 then 0 else (x ^ 2 - 1) ^ 2) := by
  have heq : (fun x : ℝ ↦ if |x| ≤ 1 then 0 else (x ^ 2 - 1) ^ 2) =
      fun x : ℝ ↦ (max (x ^ 2 - 1) 0) ^ 2 := by
    ext x
    by_cases hx : |x| ≤ 1
    · have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      simp [hx, hx2]
    · have hx2 : 1 < x ^ 2 := by
        have hlt : 1 < |x| := lt_of_not_ge hx; rw [← sq_abs]; nlinarith
      simp [hx, hx2.le]
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ if |x| ≤ 1 then 0 else (x ^ 2 - 1) ^ 2) := by
    rw [heq]
    exact (((even_two.convexOn_pow).add_const (-1)).sup (convexOn_const 0 convex_univ)).pow
      (fun _ _ ↦ le_max_right _ _) 2
  refine isConvexEnvelopeOn_univ_of_convexComb_le hconv
    (fun x ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) (fun x ↦ ?_)
  by_cases hx : |x| ≤ 1
  · obtain ⟨hx1, hx2⟩ := abs_le.mp hx
    refine ⟨2, ![(1 - x) / 2, (1 + x) / 2], ![(-1 : ℝ), 1], fun i ↦ ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> dsimp <;> linarith
    · simp [Fin.sum_univ_two]; ring
    · simp [Fin.sum_univ_two, smul_eq_mul]; ring
    · simp [Fin.sum_univ_two, hx]
  · refine ⟨1, ![1], ![x], fun _ ↦ by simp, by simp, by simp, by simp [hx]⟩

/-- Explicit evaluation of `convexEnvelopeOf Set.univ (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2)`. -/
theorem convexEnvelopeOf_doubleWell (x : ℝ) :
    convexEnvelopeOf Set.univ (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) x =
      if |x| ≤ 1 then 0 else (x ^ 2 - 1) ^ 2 :=
  (congrFun isConvexEnvelopeOn_doubleWell.eq_convexEnvelopeOf_univ x).symm

/-- **Two-point subgradient witness**: applying `convexEnvelopeOf_eq_taylor_of_subgradientCondition`
to `x ↦ (x ^ 2 - 1) ^ 2` on `{-1, 1}` recovers `convexEnvelopeOf = 0` on `[-1, 1]` with strict
separation `0 < 1` at `0`. -/
theorem convexEnvelopeOf_doubleWell_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    convexEnvelopeOf Set.univ (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) x = 0 ∧
      convexEnvelopeOf Set.univ (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) 0 < ((0 : ℝ) ^ 2 - 1) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ (t ^ 2 - 1) ^ 2
  let p : Fin 2 → ℝ := ![(-1 : ℝ), 1]
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ z : ℝ, f (p i) + ⟪(0 : ℝ), z - p i⟫ ≤ f z :=
    fun i _ z ↦ by
      have hp : f (p i) = 0 := by fin_cases i <;> simp [f, p]
      rw [hp, inner_zero_left, zero_add]; exact sq_nonneg _
  have heq : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      f (p i) - ⟪(0 : ℝ), p i⟫ = f (p j) - ⟪(0 : ℝ), p j⟫ := fun i _ j _ ↦ by
    have hpi : f (p i) = 0 := by fin_cases i <;> simp [f, p]
    have hpj : f (p j) = 0 := by fin_cases j <;> simp [f, p]
    simp [hpi, hpj]
  have hg : HasGradientAt f (0 : ℝ) (p 1) := by
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_hasDerivAt]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * p 1 ^ (2 - 1)) (p 1) := by
      simpa using (hasDerivAt_pow 2 (p 1)).sub_const 1
    simpa [f, p] using h1.fun_pow 2
  have hcomb_eval : ∀ y ∈ Set.Icc (-1 : ℝ) 1, convexEnvelopeOf Set.univ f y = 0 := fun y hy ↦ by
    let w : Fin 2 → ℝ := ![(1 - y) / 2, (1 + y) / 2]
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1 := by simp [w, Fin.sum_univ_two]; ring
    have hcomb : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i • p i = y := by
      simp [w, p, Fin.sum_univ_two, smul_eq_mul]; ring
    have hres := convexEnvelopeOf_eq_taylor_of_subgradientCondition hsub heq (Finset.mem_univ 1) hg
      (fun i _ ↦ by fin_cases i <;> dsimp [w] <;> linarith [hy.1, hy.2]) hsum
    rw [hcomb] at hres; simpa [f, p] using hres.2
  refine ⟨hcomb_eval x hx, ?_⟩
  rw [hcomb_eval 0 ⟨by norm_num, by norm_num⟩]; norm_num

/-- **Global envelope of a non-superlinear bounded-below function**: on `ℝ`,
`x ↦ (1 + x ^ 2)⁻¹` has global convex envelope identically `0`. -/
theorem convexEnvelopeOf_inv_one_add_sq (x : ℝ) :
    convexEnvelopeOf Set.univ (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) x = 0 := by
  let f : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
  have hb : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨t, rfl⟩; positivity⟩
  have hge : 0 ≤ convexEnvelopeOf Set.univ f x :=
    le_convexEnvelopeOf_of_mem ((isConvexMinorantOf_of_convex convex_univ).mpr
      ⟨convexOn_const 0 convex_univ, fun t _ ↦ by positivity⟩) (by simp)
  have hle : convexEnvelopeOf Set.univ f x ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let R : ℝ := |x| + ε⁻¹ + 1
    have hR_pos : 0 < R := by positivity
    have hx_le_R : |x| ≤ R := by linarith [inv_pos.mpr hε]
    have hx_comb : ((R - x) / (2 * R)) • (-R) + ((R + x) / (2 * R)) • R = x := by
      simp only [smul_eq_mul]; field_simp [hR_pos.ne']; ring
    have hcomb_le := convexEnvelopeOf_le_sum_of_convexComb (S := Set.univ) (f := f)
      (by simpa only [image_univ] using hb) (s := (Finset.univ : Finset (Fin 2)))
      (w := ![(R - x) / (2 * R), (R + x) / (2 * R)]) (p := ![-R, R])
      (fun i _ ↦ by
        fin_cases i
        · exact div_nonneg (by linarith [(abs_le.mp hx_le_R).2]) (by positivity)
        · exact div_nonneg (by linarith [(abs_le.mp hx_le_R).1]) (by positivity))
      (by simp [Fin.sum_univ_two]; field_simp [hR_pos.ne']; ring) (fun _ _ ↦ mem_univ _)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hcomb_le
    rw [hx_comb, show ((R - x) / (2 * R)) * f (-R) + ((R + x) / (2 * R)) * f R = (1 + R ^ 2)⁻¹ by
      simp only [f, neg_sq]; field_simp [hR_pos.ne']; ring] at hcomb_le
    have hR2 : ε⁻¹ < 1 + R ^ 2 := by
      have : 1 ≤ R := by linarith [abs_nonneg x, inv_pos.mpr hε]
      nlinarith [show ε⁻¹ < R by linarith [abs_nonneg x]]
    exact hcomb_le.trans (inv_lt_of_inv_lt₀ hε hR2).le
  exact le_antisymm hle hge

/-- **Sharpness witness (superlinearity cannot be dropped)**: `x ↦ (1 + x ^ 2)⁻¹` is continuous,
globally bounded below, fails superlinearity, and has `convexEnvelopeOf Set.univ ... 0 = 0`, yet no
finite convex combination attains `0`. -/
theorem not_exists_convexComb_convexEnvelopeOf_inv_one_add_sq_zero :
    Continuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) ∧
      BddBelow (Set.range (fun t : ℝ ↦ (1 + t ^ 2)⁻¹)) ∧
      ¬ Tendsto (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ / ‖t‖) (cocompact ℝ) atTop ∧
      convexEnvelopeOf Set.univ (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) 0 = 0 ∧
      ¬ ∃ (n : ℕ) (w : Fin n → ℝ) (p : Fin n → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • p i = 0) ∧
          ∑ i, w i * (1 + (p i) ^ 2)⁻¹ =
            convexEnvelopeOf Set.univ (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) 0 := by
  have hnot_sup : ¬ Tendsto (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ / ‖t‖) (cocompact ℝ) atTop := by
    intro hsup
    obtain ⟨K, hK, hK_ge⟩ := mem_cocompact.mp (hsup.eventually_ge_atTop 2)
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hK.isBounded
    let t : ℝ := max R 1 + 1
    have ht_not : t ∉ K := fun htK ↦ by
      have := hR htK; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      linarith [le_abs_self t, le_max_left R 1]
    have hge2 : 2 ≤ (1 + t ^ 2)⁻¹ / ‖t‖ := hK_ge ht_not
    have ht1 : 1 ≤ ‖t‖ := by
      have ht_pos : 0 < t := by dsimp [t]; linarith [le_max_right R 1]
      rw [Real.norm_eq_abs, abs_of_pos ht_pos]; dsimp [t]; linarith [le_max_right R 1]
    have hle1 : (1 + t ^ 2)⁻¹ / ‖t‖ ≤ 1 :=
      div_le_one_of_le₀ ((inv_le_one_of_one_le₀ (by nlinarith)).trans ht1) (norm_nonneg t)
    linarith
  refine ⟨Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity,
    ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩, hnot_sup, convexEnvelopeOf_inv_one_add_sq 0, ?_⟩
  rintro ⟨n, w, p, hw0, hw1, -, hatt⟩
  rw [convexEnvelopeOf_inv_one_add_sq 0] at hatt
  obtain ⟨i₀, -, hwi₀⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), 0 < w i := by
    by_contra hall; push Not at hall
    linarith [Fintype.sum_eq_zero w fun i ↦ le_antisymm (hall i (Finset.mem_univ i)) (hw0 i)]
  have hpos_i₀ : 0 < w i₀ * (1 + (p i₀) ^ 2)⁻¹ := mul_pos hwi₀ (inv_pos.mpr (by positivity))
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i * (1 + (p i) ^ 2)⁻¹ := fun i _ ↦
    mul_nonneg (hw0 i) (inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg (p i))))
  linarith [Finset.single_le_sum hnn (Finset.mem_univ i₀)]

end Witnesses

end Convex
