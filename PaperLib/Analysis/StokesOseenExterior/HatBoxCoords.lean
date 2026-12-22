/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.DomainGeometry

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Archimedes Hat-Box Coordinates, Householder Rotation, and 1D Dirichlet Integral

This module supplies the coordinate and 1D calculus primitives used by the elementary Bogovskii
Fourier multiplier bound and the singularity-free star-shaped Bogovskii operator:

1. **Product-coordinate Fubini** on boxes in $\mathbb{R}^3$.
2. **Archimedes hat-box coordinates** on $B(0, D) \subset \mathbb{R}^3$:
   $\Phi(\rho, z, \alpha) = \rho (\sqrt{1 - z^2} \cos\alpha, \sqrt{1 - z^2} \sin\alpha, z)$
   with exact Jacobian $|\det D\Phi| = \rho^2$ and Lebesgue-null complement in $B(0, D)$.
3. **Householder rotation**: for every $v \in \mathbb{R}^3 \setminus \{0\}$, an orthogonal linear
   isometry $Q \in O(3)$ mapping $e_2$ to $v / \|v\|$.
4. **Uniform 1D Dirichlet integral bound**:
   $\left|\int_0^M \frac{\sin t}{t}\, dt\right| \le 4$ for all $M \ge 0$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function _root_.MeasureTheory Metric Set Real
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Part 1: Product-Coordinate Fubini and Archimedes Hat-Box Map -/

section HatBoxCoordinates

/-- Measure-preserving identification `Euclid3 ≃ᵐ ℝ × (ℝ × ℝ)` sending `x` to
`(x 0, (x 1, x 2))`. -/
def euclid3ToProd : Euclid3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

/-- `euclid3ToProd` preserves Lebesgue measure. -/
theorem volume_preserving_euclid3ToProd :
    MeasurePreserving euclid3ToProd volume volume :=
  ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))

/-- Explicit formula for `euclid3ToProd`. -/
theorem euclid3ToProd_apply (x : Euclid3) :
    euclid3ToProd x = (x 0, (x 1, x 2)) := by
  rfl

/-- Explicit formula for `euclid3ToProd.symm`. -/
theorem euclid3ToProd_symm_apply (a b c : ℝ) :
    euclid3ToProd.symm (a, (b, c)) = WithLp.toLp 2 ![a, b, c] := by
  apply euclid3ToProd.injective
  rw [MeasurableEquiv.apply_symm_apply, euclid3ToProd_apply]
  simp

/-- Open box `(0, D) × (-1, 1) × (-π, π)` viewed inside `Euclid3`. -/
def hatBoxDomain (D : ℝ) : Set Euclid3 :=
  {p : Euclid3 | p 0 ∈ Ioo 0 D ∧ p 1 ∈ Ioo (-1 : ℝ) 1 ∧ p 2 ∈ Ioo (-π) π}

/-- Defining equality of `hatBoxDomain D`. -/
theorem hatBoxDomain_eq (D : ℝ) :
    hatBoxDomain D = {p : Euclid3 | p 0 ∈ Ioo 0 D ∧ p 1 ∈ Ioo (-1 : ℝ) 1 ∧ p 2 ∈ Ioo (-π) π} := by
  rfl

/-- Membership characterization for `hatBoxDomain D`. -/
theorem mem_hatBoxDomain {D : ℝ} {p : Euclid3} :
    p ∈ hatBoxDomain D ↔ p 0 ∈ Ioo 0 D ∧ p 1 ∈ Ioo (-1 : ℝ) 1 ∧ p 2 ∈ Ioo (-π) π := by
  exact Iff.rfl

/-- `hatBoxDomain D` is open (hence measurable). -/
theorem isOpen_hatBoxDomain (D : ℝ) : IsOpen (hatBoxDomain D) := by
  have h0 : IsOpen {p : Euclid3 | p 0 ∈ Ioo 0 D} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)
  have h1 : IsOpen {p : Euclid3 | p 1 ∈ Ioo (-1 : ℝ) 1} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)
  have h2 : IsOpen {p : Euclid3 | p 2 ∈ Ioo (-π) π} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
  exact h0.inter (h1.inter h2)

/-- Iterated-integral identity on a coordinate box `s₀ × s₁ × s₂` in `Euclid3`. -/
theorem integral_euclid3_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s₀ s₁ s₂ : Set ℝ} (hs₀ : MeasurableSet s₀) (hs₁ : MeasurableSet s₁)
    (hs₂ : MeasurableSet s₂) {F : Euclid3 → E}
    (hF : IntegrableOn F {p : Euclid3 | p 0 ∈ s₀ ∧ p 1 ∈ s₁ ∧ p 2 ∈ s₂} volume) :
    ∫ p in {p : Euclid3 | p 0 ∈ s₀ ∧ p 1 ∈ s₁ ∧ p 2 ∈ s₂}, F p =
      ∫ a in s₀, ∫ b in s₁, ∫ c in s₂, F (WithLp.toLp 2 ![a, b, c]) := by
  let S : Set (ℝ × (ℝ × ℝ)) := s₀ ×ˢ (s₁ ×ˢ s₂)
  have hpre : euclid3ToProd ⁻¹' S = {p : Euclid3 | p 0 ∈ s₀ ∧ p 1 ∈ s₁ ∧ p 2 ∈ s₂} := by
    ext p; simp [S, euclid3ToProd_apply]
  have hS : MeasurableSet S := hs₀.prod (hs₁.prod hs₂)
  have hmp : MeasurePreserving euclid3ToProd
      (volume.restrict (euclid3ToProd ⁻¹' S)) (volume.restrict S) :=
    volume_preserving_euclid3ToProd.restrict_preimage hS
  have hcomp : ∫ p in euclid3ToProd ⁻¹' S, F p =
      ∫ q in S, F (euclid3ToProd.symm q) := by
    have h1 := hmp.integral_comp' (g := fun q ↦ F (euclid3ToProd.symm q))
    simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using h1
  rw [← hpre, hcomp]
  have hF_S : Integrable (fun q ↦ F (euclid3ToProd.symm q)) (volume.restrict S) := by
    rw [← hpre] at hF
    have h3 : Integrable ((fun q ↦ F (euclid3ToProd.symm q)) ∘ euclid3ToProd)
        (volume.restrict (euclid3ToProd ⁻¹' S)) := by
      have : (fun q ↦ F (euclid3ToProd.symm q)) ∘ euclid3ToProd = F := by
        ext p; simp
      rw [this]
      exact hF
    exact (hmp.integrable_comp_emb euclid3ToProd.measurableEmbedding).mp h3
  have hprod1 : volume.restrict S =
      (volume.restrict s₀).prod (volume.restrict (s₁ ×ˢ s₂)) := by
    change (volume.prod volume).restrict (s₀ ×ˢ (s₁ ×ˢ s₂)) = _
    exact (Measure.prod_restrict s₀ (s₁ ×ˢ s₂)).symm
  have hprod2 : volume.restrict (s₁ ×ˢ s₂) =
      (volume.restrict s₁).prod (volume.restrict s₂) := by
    change (volume.prod volume).restrict (s₁ ×ˢ s₂) = _
    exact (Measure.prod_restrict s₁ s₂).symm
  rw [hprod1] at hF_S ⊢
  rw [integral_prod _ hF_S]
  refine integral_congr_ae ?_
  filter_upwards [hF_S.prod_right_ae] with a ha
  rw [hprod2] at ha ⊢
  rw [integral_prod _ ha]
  simp_rw [euclid3ToProd_symm_apply]

/-- Unit sphere parametrization `θ(z, α) = (√(1 - z²) cos α, √(1 - z²) sin α, z)`. -/
def hatBoxUnit (z α : ℝ) : Euclid3 :=
  WithLp.toLp 2 ![Real.sqrt (1 - z ^ 2) * Real.cos α, Real.sqrt (1 - z ^ 2) * Real.sin α, z]

/-- Third coordinate of `hatBoxUnit z α` is `z`. -/
@[simp]
theorem hatBoxUnit_apply_two (z α : ℝ) : hatBoxUnit z α 2 = z := by
  simp [hatBoxUnit]

/-- Archimedes hat-box map `Φ(ρ, z, α) = ρ • θ(z, α)` on `Euclid3`. -/
def hatBoxMap (p : Euclid3) : Euclid3 :=
  p 0 • hatBoxUnit (p 1) (p 2)

/-- Defining formula for `hatBoxMap`. -/
theorem hatBoxMap_eq (p : Euclid3) : hatBoxMap p = p 0 • hatBoxUnit (p 1) (p 2) := by
  rfl

/-- Third coordinate of `hatBoxMap p` is `p 0 * p 1`. -/
@[simp]
theorem hatBoxMap_apply_two (p : Euclid3) : hatBoxMap p 2 = p 0 * p 1 := by
  simp [hatBoxMap, hatBoxUnit]

/-- `hatBoxUnit` is globally continuous on `ℝ × ℝ`. -/
theorem continuous_hatBoxUnit : Continuous (fun q : ℝ × ℝ ↦ hatBoxUnit q.1 q.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
  refine continuous_pi fun k ↦ ?_
  fin_cases k
  · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
      (Real.continuous_cos.comp continuous_snd)
  · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
      (Real.continuous_sin.comp continuous_snd)
  · exact continuous_fst

/-- `hatBoxMap` is globally continuous on `Euclid3`. -/
theorem continuous_hatBoxMap : Continuous hatBoxMap := by
  have hdef : hatBoxMap = fun p : Euclid3 ↦ p 0 • hatBoxUnit (p 1) (p 2) := by
    ext p; rw [hatBoxMap_eq]
  rw [hdef]
  exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).smul
    (continuous_hatBoxUnit.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)))

/-- `hatBoxUnit z α` has unit Euclidean norm for every `z ∈ [-1, 1]`. -/
theorem norm_hatBoxUnit {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (α : ℝ) :
    ‖hatBoxUnit z α‖ = 1 := by
  have hz2 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hsq : ‖hatBoxUnit z α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, hatBoxUnit]
    have hsc := Real.sin_sq_add_cos_sq α
    have hsr : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hz2
    nlinarith [hsc, hsr]
  nlinarith [norm_nonneg (hatBoxUnit z α)]

/-- Uniform Lipschitz bound `‖θ(z, α) - θ(0, α)‖ ≤ √2 * |z|` for all `z ∈ [-1, 1]`. -/
theorem norm_hatBoxUnit_sub_zero_le {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (α : ℝ) :
    ‖hatBoxUnit z α - hatBoxUnit 0 α‖ ≤ Real.sqrt 2 * |z| := by
  have hz2 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hs0 : 0 ≤ Real.sqrt (1 - z ^ 2) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - z ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith
  have hsq : ‖hatBoxUnit z α - hatBoxUnit 0 α‖ ^ 2 ≤ (Real.sqrt 2 * |z|) ^ 2 := by
    have hsum : ‖hatBoxUnit z α - hatBoxUnit 0 α‖ ^ 2 =
        (Real.sqrt (1 - z ^ 2) * Real.cos α - Real.cos α) ^ 2 +
        (Real.sqrt (1 - z ^ 2) * Real.sin α - Real.sin α) ^ 2 + z ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, hatBoxUnit]
    have h2 : (Real.sqrt 2 * |z|) ^ 2 = 2 * z ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    rw [hsum, h2]
    have hsc := Real.sin_sq_add_cos_sq α
    have hsr : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hz2
    have hfact : (Real.sqrt (1 - z ^ 2) * Real.cos α - Real.cos α) ^ 2 +
        (Real.sqrt (1 - z ^ 2) * Real.sin α - Real.sin α) ^ 2 + z ^ 2 =
        2 - 2 * Real.sqrt (1 - z ^ 2) := by
      calc _ = (Real.sqrt (1 - z ^ 2) - 1) ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) + z ^ 2 := by
            ring
        _ = (Real.sqrt (1 - z ^ 2) - 1) ^ 2 * 1 + z ^ 2 := by rw [hsc]
        _ = Real.sqrt (1 - z ^ 2) ^ 2 - 2 * Real.sqrt (1 - z ^ 2) + 1 + z ^ 2 := by ring
        _ = (1 - z ^ 2) - 2 * Real.sqrt (1 - z ^ 2) + 1 + z ^ 2 := by rw [hsr]
        _ = 2 - 2 * Real.sqrt (1 - z ^ 2) := by ring
    rw [hfact]
    have hle : 1 - z ^ 2 ≤ Real.sqrt (1 - z ^ 2) := by nlinarith [hsr, hs0, hs1]
    linarith
  have hrhs : 0 ≤ Real.sqrt 2 * |z| := by positivity
  nlinarith [norm_nonneg (hatBoxUnit z α - hatBoxUnit 0 α)]

/-- Norm of `hatBoxMap p` equals `p 0` on `hatBoxDomain D`. -/
theorem norm_hatBoxMap {D : ℝ} {p : Euclid3} (hp : p ∈ hatBoxDomain D) :
    ‖hatBoxMap p‖ = p 0 := by
  rw [hatBoxMap, norm_smul, Real.norm_of_nonneg hp.1.1.le,
    norm_hatBoxUnit ⟨hp.2.1.1.le, hp.2.1.2.le⟩, mul_one]

/-- `hatBoxMap` maps `hatBoxDomain D` into `ball 0 D`. -/
theorem hatBoxMap_image_subset_ball (D : ℝ) :
    hatBoxMap '' hatBoxDomain D ⊆ ball 0 D := by
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_ball_zero_iff, norm_hatBoxMap hp]
  exact hp.1.2

/-- `hatBoxMap` is injective on `hatBoxDomain D`. -/
theorem hatBoxMap_injOn (D : ℝ) : InjOn hatBoxMap (hatBoxDomain D) := by
  intro p hp q hq heq
  have hp0 : p 0 = q 0 := by
    rw [← norm_hatBoxMap hp, ← norm_hatBoxMap hq, heq]
  have hp0_pos : 0 < p 0 := hp.1.1
  have hunit : hatBoxUnit (p 1) (p 2) = hatBoxUnit (q 1) (q 2) := by
    have h1 : p 0 • hatBoxUnit (p 1) (p 2) = p 0 • hatBoxUnit (q 1) (q 2) := by
      simpa only [hatBoxMap, hp0] using heq
    exact smul_right_injective Euclid3 hp0_pos.ne' h1
  have hp1 : p 1 = q 1 := by
    have h2 := congrArg (fun v : Euclid3 ↦ v 2) hunit
    simpa [hatBoxUnit] using h2
  have hs_pos : 0 < Real.sqrt (1 - p 1 ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hp.2.1.1, hp.2.1.2])
  have hcos : Real.cos (p 2) = Real.cos (q 2) := by
    have h0 := congrArg (fun v : Euclid3 ↦ v 0) hunit
    simp only [hatBoxUnit, Matrix.cons_val_zero, hp1] at h0
    exact mul_left_cancel₀ hs_pos.ne' (by simpa [hp1] using h0)
  have hsin : Real.sin (p 2) = Real.sin (q 2) := by
    have h1 := congrArg (fun v : Euclid3 ↦ v 1) hunit
    simp only [hatBoxUnit, Matrix.cons_val_one, hp1] at h1
    exact mul_left_cancel₀ hs_pos.ne' (by simpa [hp1] using h1)
  have hp2 : p 2 = q 2 := by
    have hexp : Complex.exp ((p 2 : ℂ) * Complex.I) = Complex.exp ((q 2 : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      congr 1
      · exact_mod_cast hcos
      · congr 1; exact_mod_cast hsin
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨n, hn⟩ := hexp
    have hre : p 2 = q 2 + (n : ℝ) * (2 * π) := by
      have him := congrArg Complex.im hn
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
        Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_im,
        Complex.intCast_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
      linarith
    have hpi : 0 < π := Real.pi_pos
    have hn0 : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [hp.2.2.1, hq.2.2.2]
      · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
        nlinarith [hp.2.2.2, hq.2.2.1]
    rw [hn0] at hre
    simpa using hre
  ext i
  fin_cases i
  · exact hp0
  · exact hp1
  · exact hp2

/-- The points of `ball 0 D` outside the Archimedes hat-box image lie in `{x | x 1 = 0}`, hence
form a Lebesgue null set. -/
theorem volume_ball_diff_hatBoxMap_eq_zero (D : ℝ) :
    volume (ball (0 : Euclid3) D \ hatBoxMap '' hatBoxDomain D) = 0 := by
  let H : Submodule ℝ Euclid3 :=
    LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap
  have hne_top : H ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ H := by
      rw [htop]; exact Submodule.mem_top
    have h0 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : Euclid3) 1 = 0 := hmem
    simp at h0
  have hsub : ball (0 : Euclid3) D \ hatBoxMap '' hatBoxDomain D ⊆ (H : Set Euclid3) := by
    intro x ⟨hxb, hxnot⟩
    change x 1 = 0
    by_contra hx1
    have hsq_x : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    have hx_pos : 0 < ‖x‖ := by
      have hpos2 : 0 < ‖x‖ ^ 2 := by nlinarith [sq_pos_of_ne_zero hx1]
      nlinarith [norm_nonneg x]
    let ρ : ℝ := ‖x‖
    let z : ℝ := x 2 / ρ
    let rperp : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    have hrperp_pos : 0 < rperp := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hx1])
    have hz_in : z ∈ Ioo (-1 : ℝ) 1 := by
      have hz2_lt : x 2 ^ 2 < ρ ^ 2 := by nlinarith [sq_pos_of_ne_zero hx1, hsq_x]
      have habs : |x 2| < ρ := by nlinarith [sq_abs (x 2), abs_nonneg (x 2), hx_pos]
      rw [mem_Ioo]
      constructor
      · rw [lt_div_iff₀ hx_pos]; linarith [(abs_lt.mp habs).1]
      · rw [div_lt_iff₀ hx_pos]; linarith [(abs_lt.mp habs).2]
    let w : ℂ := ⟨x 0, x 1⟩
    have hw_ne : w ≠ 0 := by
      intro h0
      exact hx1 (congrArg Complex.im h0)
    have hw_norm : ‖w‖ = rperp := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [w, rperp, sq]
    let α : ℝ := w.arg
    have hα_in : α ∈ Ioo (-π) π := by
      refine ⟨Complex.neg_pi_lt_arg w, lt_of_le_of_ne (Complex.arg_le_pi w) ?_⟩
      intro hpi
      have him0 : w.im = 0 := (Complex.arg_eq_pi_iff.mp hpi).2
      exact hx1 him0
    have hsr : ρ * Real.sqrt (1 - z ^ 2) = rperp := by
      have h1 : 1 - z ^ 2 = (x 0 ^ 2 + x 1 ^ 2) / ρ ^ 2 := by
        dsimp only [z, ρ]
        field_simp [hx_pos.ne']
        linarith [hsq_x]
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hx_pos.le,
        mul_div_cancel₀ _ hx_pos.ne']
    have hcos : Real.cos α = x 0 / rperp := by
      rw [← hw_norm]; exact Complex.cos_arg hw_ne
    have hsin : Real.sin α = x 1 / rperp := by
      rw [← hw_norm]; exact Complex.sin_arg w
    let p : Euclid3 := WithLp.toLp 2 ![ρ, z, α]
    have hp_mem : p ∈ hatBoxDomain D := by
      refine ⟨⟨hx_pos, mem_ball_zero_iff.mp hxb⟩, hz_in, hα_in⟩
    have hp_eq : hatBoxMap p = x := by
      ext i
      fin_cases i
      · change ρ * (Real.sqrt (1 - z ^ 2) * Real.cos α) = x 0
        rw [← mul_assoc, hsr, hcos, mul_div_cancel₀ _ hrperp_pos.ne']
      · change ρ * (Real.sqrt (1 - z ^ 2) * Real.sin α) = x 1
        rw [← mul_assoc, hsr, hsin, mul_div_cancel₀ _ hrperp_pos.ne']
      · change ρ * z = x 2
        dsimp only [z]
        exact mul_div_cancel₀ _ hx_pos.ne'
    exact hxnot ⟨p, hp_mem, hp_eq⟩
  exact measure_mono_null hsub (Measure.addHaar_submodule volume H hne_top)

/-- Explicit Jacobian derivative of `hatBoxMap` on `hatBoxDomain D`. -/
private def hatBoxDeriv (p : Euclid3) : Euclid3 →L[ℝ] Euclid3 :=
  let ρ := p 0
  let z := p 1
  let α := p 2
  let s := Real.sqrt (1 - z ^ 2)
  let c := Real.cos α
  let t := Real.sin α
  let e0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let e1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let e2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let row0 : Euclid3 →L[ℝ] ℝ := (s * c) • e0 + (-(ρ * z / s * c)) • e1 + (-(ρ * s * t)) • e2
  let row1 : Euclid3 →L[ℝ] ℝ := (s * t) • e0 + (-(ρ * z / s * t)) • e1 + (ρ * s * c) • e2
  let row2 : Euclid3 →L[ℝ] ℝ := z • e0 + ρ • e1
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![row0, row1, row2])

private lemma hasFDerivAt_hatBoxMap {D : ℝ} {p : Euclid3} (hp : p ∈ hatBoxDomain D) :
    HasFDerivAt hatBoxMap (hatBoxDeriv p) p := by
  have h1z : 1 - p 1 ^ 2 ≠ 0 := by nlinarith [hp.2.1.1, hp.2.1.2]
  have hs_pos : 0 < Real.sqrt (1 - p 1 ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hp.2.1.1, hp.2.1.2])
  have hp0 : HasFDerivAt (fun q : Euclid3 ↦ q 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have hp1 : HasFDerivAt (fun q : Euclid3 ↦ q 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have hp2 : HasFDerivAt (fun q : Euclid3 ↦ q 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hinner : HasFDerivAt (fun q : Euclid3 ↦ 1 - q 1 ^ 2)
      ((-2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
    have hsub := (hasFDerivAt_const (1 : ℝ) p).sub (hp1.pow 2)
    refine hsub.congr_fderiv ?_
    ext v; simp [mul_assoc]
  have hsqrt : HasFDerivAt (fun q : Euclid3 ↦ Real.sqrt (1 - q 1 ^ 2))
      ((-(p 1 / Real.sqrt (1 - p 1 ^ 2))) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
    have h : HasFDerivAt (fun q : Euclid3 ↦ Real.sqrt (1 - q 1 ^ 2))
        ((1 / (2 * Real.sqrt (1 - p 1 ^ 2))) •
          ((-2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) p :=
      (Real.hasDerivAt_sqrt h1z).comp_hasFDerivAt p hinner
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    field_simp [hs_pos.ne']
  have hcos : HasFDerivAt (fun q : Euclid3 ↦ Real.cos (q 2))
      ((-Real.sin (p 2)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
    ((Real.hasDerivAt_cos (p 2)).comp_hasFDerivAt p hp2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hsin : HasFDerivAt (fun q : Euclid3 ↦ Real.sin (q 2))
      ((Real.cos (p 2)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
    ((Real.hasDerivAt_sin (p 2)).comp_hasFDerivAt p hp2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hrow0 : HasFDerivAt
      (fun q : Euclid3 ↦ q 0 * (Real.sqrt (1 - q 1 ^ 2) * Real.cos (q 2)))
      ((Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (-(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2))) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
        (-(p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2))) •
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
    have h := hp0.mul (hsqrt.mul hcos)
    refine h.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hrow1 : HasFDerivAt
      (fun q : Euclid3 ↦ q 0 * (Real.sqrt (1 - q 1 ^ 2) * Real.sin (q 2)))
      ((Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (-(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2))) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
        (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2)) •
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
    have h := hp0.mul (hsqrt.mul hsin)
    refine h.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hrow2 : HasFDerivAt (fun q : Euclid3 ↦ q 0 * q 1)
      ((p 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (p 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
    have h := hp0.mul hp1
    refine h.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hpi : HasFDerivAt
      (fun q : Euclid3 ↦ fun i : Fin 3 ↦ hatBoxMap q i)
      (ContinuousLinearMap.pi
        ![(Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
            (-(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2))) •
              EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
            (-(p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2))) •
              EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3),
          (Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
            (-(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2))) •
              EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
            (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2)) •
              EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3),
          (p 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
            (p 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)]) p := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa [hatBoxMap, hatBoxUnit] using hrow0
    · simpa [hatBoxMap, hatBoxUnit] using hrow1
    · simpa [hatBoxMap, hatBoxUnit] using hrow2
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp p hpi

private lemma det_hatBoxDeriv {D : ℝ} {p : Euclid3} (hp : p ∈ hatBoxDomain D) :
    (hatBoxDeriv p).det = -(p 0 ^ 2) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change LinearMap.det (hatBoxDeriv p).toLinearMap = -(p 0 ^ 2)
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have hmat : ∀ i j : Fin 3,
      LinearMap.toMatrix b b (hatBoxDeriv p).toLinearMap i j =
        hatBoxDeriv p (EuclideanSpace.single j 1) i := fun i j ↦ by
    rw [LinearMap.toMatrix_apply]
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  simp only [hmat]
  have h00 : hatBoxDeriv p (EuclideanSpace.single 0 1) 0 =
      Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2) := by simp [hatBoxDeriv]
  have h01 : hatBoxDeriv p (EuclideanSpace.single 1 1) 0 =
      -(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2)) := by simp [hatBoxDeriv]
  have h02 : hatBoxDeriv p (EuclideanSpace.single 2 1) 0 =
      -(p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2)) := by simp [hatBoxDeriv]
  have h10 : hatBoxDeriv p (EuclideanSpace.single 0 1) 1 =
      Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2) := by simp [hatBoxDeriv]
  have h11 : hatBoxDeriv p (EuclideanSpace.single 1 1) 1 =
      -(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2)) := by simp [hatBoxDeriv]
  have h12 : hatBoxDeriv p (EuclideanSpace.single 2 1) 1 =
      p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2) := by simp [hatBoxDeriv]
  have h20 : hatBoxDeriv p (EuclideanSpace.single 0 1) 2 = p 1 := by simp [hatBoxDeriv]
  have h21 : hatBoxDeriv p (EuclideanSpace.single 1 1) 2 = p 0 := by simp [hatBoxDeriv]
  have h22 : hatBoxDeriv p (EuclideanSpace.single 2 1) 2 = 0 := by simp [hatBoxDeriv]
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  have hs_pos : 0 < Real.sqrt (1 - p 1 ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hp.2.1.1, hp.2.1.2])
  have hsr : Real.sqrt (1 - p 1 ^ 2) ^ 2 = 1 - p 1 ^ 2 :=
    Real.sq_sqrt (by nlinarith [hp.2.1.1, hp.2.1.2])
  have hsc : Real.sin (p 2) ^ 2 + Real.cos (p 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (p 2)
  field_simp [hs_pos.ne']
  calc _ = -(p 0 ^ 2) * (Real.sqrt (1 - p 1 ^ 2) ^ 2 + p 1 ^ 2) *
          (Real.sin (p 2) ^ 2 + Real.cos (p 2) ^ 2) := by ring
    _ = -(p 0 ^ 2) * ((1 - p 1 ^ 2) + p 1 ^ 2) * 1 := by rw [hsr, hsc]
    _ = -(p 0 ^ 2) := by ring

/-- **Archimedes hat-box change-of-variables formula** on $B(0, D) \subset \mathbb{R}^3$. -/
theorem integral_ball_eq_hatBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} {F : Euclid3 → E} (_hF : IntegrableOn F (ball 0 D) volume) :
    ∫ h in ball 0 D, F h =
      ∫ p in hatBoxDomain D, (p 0 ^ 2) • F (hatBoxMap p) := by
  have hsub : hatBoxMap '' hatBoxDomain D ⊆ ball 0 D := hatBoxMap_image_subset_ball D
  have hnull : volume (ball (0 : Euclid3) D \ hatBoxMap '' hatBoxDomain D) = 0 :=
    volume_ball_diff_hatBoxMap_eq_zero D
  have hae : (ball (0 : Euclid3) D : Set Euclid3) =ᵐ[volume] hatBoxMap '' hatBoxDomain D :=
    ae_eq_set.mpr ⟨hnull, measure_mono_null (sdiff_eq_empty.mpr hsub).subset measure_empty⟩
  rw [setIntegral_congr_set hae]
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
    (isOpen_hatBoxDomain D).measurableSet
    (fun p hp ↦ (hasFDerivAt_hatBoxMap hp).hasFDerivWithinAt)
    (hatBoxMap_injOn D) F
  rw [hcov]
  refine setIntegral_congr_fun (isOpen_hatBoxDomain D).measurableSet fun p hp ↦ ?_
  rw [det_hatBoxDeriv hp, abs_neg, abs_of_nonneg (sq_nonneg _)]

/-- Integrability transfer between `ball 0 D` and `hatBoxDomain D`. -/
theorem integrableOn_ball_iff_hatBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} {F : Euclid3 → E} :
    IntegrableOn F (ball 0 D) volume ↔
      IntegrableOn (fun p ↦ (p 0 ^ 2) • F (hatBoxMap p)) (hatBoxDomain D) volume := by
  have hsub : hatBoxMap '' hatBoxDomain D ⊆ ball 0 D := hatBoxMap_image_subset_ball D
  have hnull : volume (ball (0 : Euclid3) D \ hatBoxMap '' hatBoxDomain D) = 0 :=
    volume_ball_diff_hatBoxMap_eq_zero D
  have hae : (ball (0 : Euclid3) D : Set Euclid3) =ᵐ[volume] hatBoxMap '' hatBoxDomain D :=
    ae_eq_set.mpr ⟨hnull, measure_mono_null (sdiff_eq_empty.mpr hsub).subset measure_empty⟩
  rw [integrableOn_congr_set_ae hae]
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (isOpen_hatBoxDomain D).measurableSet
    (fun p hp ↦ (hasFDerivAt_hatBoxMap hp).hasFDerivWithinAt)
    (hatBoxMap_injOn D) (g := F)
  rw [hiff]
  refine integrableOn_congr_fun (fun p hp ↦ ?_) (isOpen_hatBoxDomain D).measurableSet
  rw [det_hatBoxDeriv hp, abs_neg, abs_of_nonneg (sq_nonneg _)]

end HatBoxCoordinates

/-! ### Part 2: Householder Rotation and 1D Dirichlet Integral Bound -/

section HouseholderAndDirichlet

/-- For every nonzero `v : Euclid3`, there exists an orthogonal linear isometry
`Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3` sending `e₂` to `‖v‖⁻¹ • v`. -/
theorem exists_ortho_e2_eq (v : Euclid3) (hv : v ≠ 0) :
    ∃ Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3,
      Q (EuclideanSpace.single 2 1) = ‖v‖⁻¹ • v := by
  let u : Euclid3 := ‖v‖⁻¹ • v
  let e2 : Euclid3 := EuclideanSpace.single 2 1
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he2 : ‖e2‖ = 1 := by simp [e2]
  by_cases hue : u = e2
  · exact ⟨LinearIsometryEquiv.refl ℝ Euclid3, by simpa [u, e2] using hue.symm⟩
  · let d : Euclid3 := u - e2
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hue
    let w : Euclid3 := ‖d‖⁻¹ • d
    have hw : ‖w‖ = 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd_ne)]
    let ref : Euclid3 →ₗ[ℝ] Euclid3 :=
      LinearMap.id - (2 : ℝ) • ((innerSL ℝ w).toLinearMap.smulRight w)
    have href_apply : ∀ x, ref x = x - (2 * ⟪w, x⟫) • w := fun x ↦ by
      simp [ref, mul_smul]
    have href_norm : ∀ x, ‖ref x‖ = ‖x‖ := fun x ↦ by
      have hsq : ‖ref x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [href_apply, norm_sub_sq_real, norm_smul, real_inner_smul_right,
          Real.norm_eq_abs, mul_pow, sq_abs, hw, one_pow, mul_one, real_inner_comm x w]
        ring
      nlinarith [norm_nonneg (ref x), norm_nonneg x]
    have href_inv : ∀ x, ref (ref x) = x := fun x ↦ by
      rw [href_apply, href_apply, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hw]
      module
    let Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3 :=
      { toLinearEquiv := LinearEquiv.ofLinearMap ref ref (LinearMap.ext href_inv)
          (LinearMap.ext href_inv)
        norm_map' := href_norm }
    refine ⟨Q, ?_⟩
    change ref e2 = u
    rw [href_apply]
    have hd_sq : ‖d‖ ^ 2 = -2 * ⟪d, e2⟫ := by
      have h1 : ‖d‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, e2⟫ + ‖e2‖ ^ 2 := norm_sub_sq_real u e2
      have h2 : ⟪d, e2⟫ = ⟪u, e2⟫ - ‖e2‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]
      rw [hu, he2] at h1
      rw [he2] at h2
      linarith
    have hcoeff : 2 * ⟪w, e2⟫ = -‖d‖ := by
      rw [show w = ‖d‖⁻¹ • d from rfl, real_inner_smul_left]
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      field_simp [hd_pos.ne']
      linarith [hd_sq]
    rw [hcoeff]
    have hsm : (-‖d‖) • w = -d := by
      simp only [w, smul_smul, neg_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hd_ne), neg_smul,
        one_smul]
    rw [hsm]
    simp [d]

private lemma abs_sin_le_abs_self (t : ℝ) : |Real.sin t| ≤ |t| := by
  simpa using Real.abs_sin_sub_sin_le t 0

/-- Elementary uniform bound on the Dirichlet sine integral:
$\left|\int_0^M \frac{\sin t}{t}\, dt\right| \le 4$ for all $M \ge 0$. -/
theorem abs_integral_sin_div_le {M : ℝ} (hM : 0 ≤ M) :
    |∫ t in (0 : ℝ)..M, Real.sin t / t| ≤ 4 := by
  have hpt : ∀ t : ℝ, ‖Real.sin t / t‖ ≤ 1 := fun t ↦ by
    rw [Real.norm_eq_abs, abs_div]
    by_cases ht : t = 0
    · simp [ht]
    · exact (div_le_one (abs_pos.mpr ht)).mpr (abs_sin_le_abs_self t)
  have hint_all : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun t ↦ Real.sin t / t) volume a b := by
    intro a b _ _
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    have hmeas : AEStronglyMeasurable (fun t ↦ Real.sin t / t) (volume.restrict (uIcc a b)) :=
      (Real.continuous_sin.measurable.div measurable_id).aestronglyMeasurable
    have hdom : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (uIcc a b) volume :=
      integrableOn_const (by simp)
    exact hdom.mono' hmeas (Eventually.of_forall hpt)
  by_cases hM1 : M ≤ 1
  · have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := M)
      (f := fun t ↦ Real.sin t / t) (C := 1) (fun t _ ↦ hpt t)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hM, one_mul] at hbd
    linarith
  · push Not at hM1
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hint_all 0 1 le_rfl zero_le_one) (hint_all 1 M zero_le_one hM1.le)).symm
    rw [hsplit]
    have h1 : |∫ t in (0 : ℝ)..1, Real.sin t / t| ≤ 1 := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun t ↦ Real.sin t / t) (C := 1) (fun t _ ↦ hpt t)
      simpa using hbd
    have h2 : |∫ t in (1 : ℝ)..M, Real.sin t / t| ≤ 3 := by
      have hne0 : ∀ t ∈ uIcc (1 : ℝ) M, t ≠ 0 := fun t ht ↦ by
        rw [uIcc_of_le hM1.le] at ht; linarith [ht.1]
      have hu : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc 1 M) :=
        continuousOn_inv₀.mono fun t ht ↦ hne0 t ht
      have hv : ContinuousOn (fun t : ℝ ↦ -Real.cos t) (uIcc 1 M) :=
        Real.continuous_cos.neg.continuousOn
      have huu' : ∀ t ∈ Ioo (min 1 M) (max 1 M),
          HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := fun t ht ↦ by
        rw [min_eq_left hM1.le] at ht
        exact hasDerivAt_inv (by linarith [ht.1])
      have hvv' : ∀ t ∈ Ioo (min 1 M) (max 1 M),
          HasDerivAt (fun s : ℝ ↦ -Real.cos s) (Real.sin t) t := fun t _ ↦ by
        have h := ((Real.hasDerivAt_cos t).neg).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
        rwa [neg_neg] at h
      have hsq_cont : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (uIcc 1 M) :=
        ContinuousOn.inv₀ (continuous_pow 2).continuousOn fun t ht ↦ pow_ne_zero 2 (hne0 t ht)
      have hu'_int : IntervalIntegrable (fun t : ℝ ↦ -(t ^ 2)⁻¹) volume 1 M :=
        hsq_cont.neg.intervalIntegrable
      have hv'_int : IntervalIntegrable Real.sin volume 1 M :=
        Real.continuous_sin.intervalIntegrable 1 M
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hu hv huu' hvv' hu'_int hv'_int
      have hrew : (∫ t in (1 : ℝ)..M, Real.sin t / t) =
          ∫ t in (1 : ℝ)..M, t⁻¹ * Real.sin t := by
        refine intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hrew, hibp]
      have hrem_bd : |∫ t in (1 : ℝ)..M, (-(t ^ 2)⁻¹) * (-Real.cos t)| ≤ 1 := by
        have hle : ‖∫ t in (1 : ℝ)..M, (-(t ^ 2)⁻¹) * (-Real.cos t)‖ ≤
            ∫ t in (1 : ℝ)..M, (t ^ 2)⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le hM1.le
            (Eventually.of_forall fun t _ ↦ ?_) hsq_cont.intervalIntegrable
          rw [Real.norm_eq_abs, neg_mul_neg, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one t)
        have hcalc : ∫ t in (1 : ℝ)..M, (t ^ 2)⁻¹ = 1 - M⁻¹ := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t : ℝ ↦ -t⁻¹) (f' := fun t : ℝ ↦ (t ^ 2)⁻¹) (a := 1) (b := M)
            (fun t ht ↦ by
              have h := ((hasDerivAt_inv (hne0 t ht)).neg).congr_of_eventuallyEq
                (Eventually.of_forall fun _ ↦ rfl)
              rwa [neg_neg] at h)
            hsq_cont.intervalIntegrable
          simpa [sub_eq_add_neg, add_comm] using hftc
        rw [Real.norm_eq_abs, hcalc] at hle
        have hMinv : 0 ≤ M⁻¹ := by positivity
        linarith
      have hbd1 : |M⁻¹ * (-Real.cos M)| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        have hMi : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1.le
        nlinarith [Real.abs_cos_le_one M, abs_nonneg (Real.cos M)]
      have hbd2 : |(1 : ℝ)⁻¹ * (-Real.cos 1)| ≤ 1 := by
        simpa using Real.abs_cos_le_one 1
      calc |M⁻¹ * -Real.cos M - 1⁻¹ * -Real.cos 1 -
              ∫ t in (1 : ℝ)..M, -(t ^ 2)⁻¹ * -Real.cos t|
          ≤ |M⁻¹ * -Real.cos M - 1⁻¹ * -Real.cos 1| +
              |∫ t in (1 : ℝ)..M, -(t ^ 2)⁻¹ * -Real.cos t| := abs_sub _ _
        _ ≤ |M⁻¹ * -Real.cos M| + |1⁻¹ * -Real.cos 1| +
              |∫ t in (1 : ℝ)..M, -(t ^ 2)⁻¹ * -Real.cos t| := by
            linarith [abs_sub (M⁻¹ * -Real.cos M) (1⁻¹ * -Real.cos 1)]
        _ ≤ 3 := by linarith
    calc |(∫ t in (0 : ℝ)..1, Real.sin t / t) + ∫ t in (1 : ℝ)..M, Real.sin t / t|
        ≤ |∫ t in (0 : ℝ)..1, Real.sin t / t| + |∫ t in (1 : ℝ)..M, Real.sin t / t| :=
          abs_add_le _ _
      _ ≤ 4 := by linarith

end HouseholderAndDirichlet

end TauCeti.PDE
