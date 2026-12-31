/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import PaperLib.MeasureTheory.Integral.HolderEquality
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.CompactSlice
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.FiniteFold
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.LogStrip
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.StripComparison
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.CompactExhaustion

/-!
# Classical strip-energy estimate

The compact-slice identities, sharp finite anti-periodic bound and monotone exhaustion give
the whole-line estimate.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter MeasureTheory Complex Metric
open scoped Interval Topology

namespace PaperLib.EuclideanSpace.KovalevLine

/-- A literal smooth cutoff equal to one on [-1,1], with support well inside
[-2,2] and bounded derivative. Choosing outer radius 3/2 avoids differentiating
at an ambiguous cutoff endpoint. -/
private lemma exists_strip_cutoff :
    ∃ (χ χ' : ℝ → ℝ) (K : ℝ), 0 ≤ K ∧
      (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
      (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      (∀ t, |t| ≤ 1 → χ t = 1) ∧
      (∀ t, 2 ≤ |t| → χ t = 0 ∧ χ' t = 0) ∧
      (∀ t, |χ' t| ≤ K) := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  have hfC : ContDiff ℝ 2 f := f.contDiff
  have hD (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (hfC.differentiable (by norm_num) t).hasDerivAt
  have hdC : Continuous (deriv f) := hfC.continuous_deriv (by norm_num)
  have hOne (t : ℝ) (ht : |t| ≤ 1) : f t = 1 := by
    apply f.one_of_mem_closedBall
    simpa [f, Real.dist_eq] using ht
  have hlocal (t : ℝ) (ht : 2 ≤ |t|) : f =ᶠ[𝓝 t] (fun _ ↦ 0) := by
    have hev : ∀ᶠ x in 𝓝 t, 3 / 2 < |x| :=
      continuous_abs.continuousAt (x := t) |>.tendsto.eventually
        (lt_mem_nhds (show (3 / 2 : ℝ) < |t| by linarith))
    filter_upwards [hev] with x hx
    apply f.zero_of_le_dist
    simpa [f, Real.dist_eq] using hx.le
  have hZero (t : ℝ) (ht : 2 ≤ |t|) : f t = 0 ∧ deriv f t = 0 := by
    have h := hlocal t ht
    exact ⟨h.eq_of_nhds, by simpa using h.deriv_eq⟩
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hdC.continuousOn
  let K := max M 0
  refine ⟨f, deriv f, K, le_max_right _ _, hD, hdC, fun t ↦ ⟨f.nonneg, f.le_one⟩, hOne, hZero, ?_⟩
  intro t
  by_cases ht : |t| ≤ 2
  · have hnorm : |deriv f t| ≤ M := by simpa [Real.norm_eq_abs] using hM t (abs_le.mp ht)
    exact hnorm.trans (le_max_left _ _)
  · rw [(hZero t (le_of_not_ge ht)).2, abs_zero]
    exact le_max_right _ _

private lemma continuous_vertical_slice {c x : ℝ} {h : ℝ → ℝ → ℝ}
    (hc : c < x) (hh : ContinuousOn (Function.uncurry h) (Ioi c ×ˢ univ)) :
    Continuous (h x) :=
  hh.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hc, trivial⟩

private lemma scaled_cutoff_properties {K : ℝ} {R : ℕ → ℝ} {χ χ' : ℝ → ℝ}
    (hR : ∀ n, 0 < R n)
    (hχD : ∀ y, HasDerivAt χ (χ' y) y) (hχ'C : Continuous χ')
    (hχB : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    (hχOne : ∀ y, |y| ≤ 1 → χ y = 1)
    (hχZero : ∀ y, 2 ≤ |y| → χ y = 0 ∧ χ' y = 0)
    (hχ'B : ∀ y, |χ' y| ≤ K) :
    let k : ℕ → ℝ → ℝ := fun n y ↦ χ (y / R n)
    let k' : ℕ → ℝ → ℝ := fun n y ↦ χ' (y / R n) / R n
    (∀ n y, HasDerivAt (k n) (k' n y) y) ∧
      (∀ n, Continuous (k n)) ∧ (∀ n, Continuous (k' n)) ∧
      (∀ n y, 2 * R n ≤ |y| → k n y = 0 ∧ k' n y = 0) ∧
      (∀ n y, |y| ≤ R n → k n y = 1) ∧
      (∀ n y, 0 ≤ k n y ∧ k n y ≤ 1) ∧ (∀ n y, |k' n y| ≤ K / R n) := by
  let k : ℕ → ℝ → ℝ := fun n y ↦ χ (y / R n)
  let k' : ℕ → ℝ → ℝ := fun n y ↦ χ' (y / R n) / R n
  have hkD (n : ℕ) (y : ℝ) : HasDerivAt (k n) (k' n y) y := by
    simpa [Function.comp_def, k, k', div_eq_mul_inv, mul_comm] using
      (hχD (y / R n)).comp y ((hasDerivAt_id y).div_const (R n))
  have hkC (n : ℕ) : Continuous (k n) := continuous_iff_continuousAt.mpr
    fun y ↦ (hkD n y).continuousAt
  have hk'C (n : ℕ) : Continuous (k' n) :=
    (hχ'C.comp (continuous_id.div_const (R n))).div_const (R n)
  have hkZero (n : ℕ) (y : ℝ) (habs : 2 * R n ≤ |y|) : k n y = 0 ∧ k' n y = 0 := by
    have hh : 2 ≤ |y / R n| := by
      rw [abs_div, abs_of_pos (hR n)]
      exact (le_div_iff₀ (hR n)).2 habs
    obtain ⟨h0, h0'⟩ := hχZero _ hh
    simp [k, k', h0, h0']
  have hkOne (n : ℕ) (y : ℝ) (habs : |y| ≤ R n) : k n y = 1 := by
    apply hχOne
    rw [abs_div, abs_of_pos (hR n)]
    exact (div_le_iff₀ (hR n)).2 (by simpa using habs)
  have hkB (n : ℕ) (y : ℝ) : 0 ≤ k n y ∧ k n y ≤ 1 := hχB _
  have hk'B (n : ℕ) (y : ℝ) : |k' n y| ≤ K / R n := by
    dsimp [k']
    rw [abs_div, abs_of_pos (hR n)]
    exact div_le_div_of_nonneg_right (hχ'B _) (hR n).le
  exact ⟨hkD, hkC, hk'C, hkZero, hkOne, hkB, hk'B⟩

private lemma cutoff_product_regularity {c : ℝ} {h hx hy hxx : ℝ → ℝ → ℝ}
    {k k' : ℕ → ℝ → ℝ}
    (hC : ContinuousOn (Function.uncurry h) (Ioi c ×ˢ univ))
    (hxC : ContinuousOn (Function.uncurry hx) (Ioi c ×ˢ univ))
    (hyC : ContinuousOn (Function.uncurry hy) (Ioi c ×ˢ univ))
    (hxxC : ContinuousOn (Function.uncurry hxx) (Ioi c ×ˢ univ))
    (hDx : ∀ x > c, ∀ y, HasDerivAt (fun t ↦ h t y) (hx x y) x)
    (hDxx : ∀ x > c, ∀ y, HasDerivAt (fun t ↦ hx t y) (hxx x y) x)
    (hDy : ∀ x > c, ∀ y, HasDerivAt (h x) (hy x y) y)
    (hkD : ∀ n y, HasDerivAt (k n) (k' n y) y)
    (hkC : ∀ n, Continuous (k n)) (hk'C : ∀ n, Continuous (k' n)) :
    let V : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * h x y
    let VX : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * hx x y
    let VXX : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * hxx x y
    let VY : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y + k n y * hy x y
    let W : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y
    let S : Set (ℝ × ℝ) := Ioi c ×ˢ univ
    (∀ n, ContinuousOn (Function.uncurry (V n)) S) ∧
      (∀ n, ContinuousOn (Function.uncurry (VX n)) S) ∧
      (∀ n, ContinuousOn (Function.uncurry (VXX n)) S) ∧
      (∀ n, ContinuousOn (Function.uncurry (VY n)) S) ∧
      (∀ n, ContinuousOn (Function.uncurry (W n)) S) ∧
      (∀ n x, c < x → ∀ y, HasDerivAt (fun t ↦ V n t y) (VX n x y) x) ∧
      (∀ n x, c < x → ∀ y, HasDerivAt (fun t ↦ VX n t y) (VXX n x y) x) ∧
      (∀ n x, c < x → ∀ y, HasDerivAt (V n x) (VY n x y) y) := by
  let V : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * h x y
  let VX : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * hx x y
  let VXX : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * hxx x y
  let VY : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y + k n y * hy x y
  let W : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y
  let S : Set (ℝ × ℝ) := Ioi c ×ˢ univ
  have hvC (n : ℕ) : ContinuousOn (Function.uncurry (V n)) S :=
    ((hkC n).comp continuous_snd).continuousOn.mul hC
  have hvxC (n : ℕ) : ContinuousOn (Function.uncurry (VX n)) S :=
    ((hkC n).comp continuous_snd).continuousOn.mul hxC
  have hvxxC (n : ℕ) : ContinuousOn (Function.uncurry (VXX n)) S :=
    ((hkC n).comp continuous_snd).continuousOn.mul hxxC
  have hvyC (n : ℕ) : ContinuousOn (Function.uncurry (VY n)) S :=
    (((hk'C n).comp continuous_snd).continuousOn.mul hC).add
      (((hkC n).comp continuous_snd).continuousOn.mul hyC)
  have hwC (n : ℕ) : ContinuousOn (Function.uncurry (W n)) S :=
    ((hk'C n).comp continuous_snd).continuousOn.mul hC
  have hvDx (n : ℕ) (x : ℝ) (hx' : c < x) (y : ℝ) :
      HasDerivAt (fun t ↦ V n t y) (VX n x y) x :=
    (hDx x hx' y).const_mul (k n y)
  have hvxxDx (n : ℕ) (x : ℝ) (hx' : c < x) (y : ℝ) :
      HasDerivAt (fun t ↦ VX n t y) (VXX n x y) x :=
    (hDxx x hx' y).const_mul (k n y)
  have hvDy (n : ℕ) (x : ℝ) (hx' : c < x) (y : ℝ) :
      HasDerivAt (V n x) (VY n x y) y :=
    (hkD n y).mul (hDy x hx' y)
  exact ⟨hvC, hvxC, hvxxC, hvyC, hwC, hvDx, hvxxDx, hvDy⟩

private lemma cutoff_product_support {c : ℝ} {G : Set ℂ}
    {h hy : ℝ → ℝ → ℝ} {k k' : ℕ → ℝ → ℝ}
    (hSupp : ∀ x > c, ∀ y, (h x y ≠ 0 ∨ hy x y ≠ 0) →
      (x : ℂ) + (y : ℂ) * I ∈ G) :
    let V : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * h x y
    let VY : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y + k n y * hy x y
    let W : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y
    (∀ n x, c < x → ∀ y, V n x y ≠ 0 → (x : ℂ) + (y : ℂ) * I ∈ G) ∧
      (∀ n x, c < x → ∀ y, VY n x y ≠ 0 → (x : ℂ) + (y : ℂ) * I ∈ G) ∧
      (∀ n x, c < x → ∀ y, W n x y ≠ 0 → (x : ℂ) + (y : ℂ) * I ∈ G) := by
  let V : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * h x y
  let VY : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y + k n y * hy x y
  let W : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y
  have hvSupp (n : ℕ) (x : ℝ) (hx' : c < x) (y : ℝ)
      (hv : V n x y ≠ 0) : (x : ℂ) + (y : ℂ) * I ∈ G := by
    apply hSupp x hx' y
    exact Or.inl (right_ne_zero_of_mul hv)
  have hvySupp (n : ℕ) (x : ℝ) (hx' : c < x) (y : ℝ)
      (hv : VY n x y ≠ 0) : (x : ℂ) + (y : ℂ) * I ∈ G := by
    apply hSupp x hx' y
    by_contra! hzero
    exact hv (by simp [VY, hzero.1, hzero.2])
  have hwSupp (n : ℕ) (x : ℝ) (hx' : c < x) (y : ℝ)
      (hv : W n x y ≠ 0) : (x : ℂ) + (y : ℂ) * I ∈ G := by
    apply hSupp x hx' y
    exact Or.inl (right_ne_zero_of_mul hv)
  exact ⟨hvSupp, hvySupp, hwSupp⟩

private lemma cutoff_fold_endpoints {T : ℝ} {R a e : ℕ → ℝ} {N : ℕ → ℕ}
    {h hy : ℝ → ℝ → ℝ} {k k' : ℕ → ℝ → ℝ}
    (hT : 0 < T) (hR : ∀ n, 0 < R n)
    (ha : ∀ n, a n = -2 * R n - T)
    (he : ∀ n, e n = 2 * R n + T)
    (hen : ∀ n, e n = a n + (N n : ℝ) * T)
    (hkZero : ∀ n y, 2 * R n ≤ |y| → k n y = 0 ∧ k' n y = 0) :
    let V : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * h x y
    let VY : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y + k n y * hy x y
    (∀ n x t, t ∈ Icc 0 T → V n x (t + a n) = 0 ∧ VY n x (t + a n) = 0) ∧
      (∀ n x t, t ∈ Icc 0 T →
        V n x (t + a n + (N n : ℝ) * T) = 0 ∧
          VY n x (t + a n + (N n : ℝ) * T) = 0) := by
  let V : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * h x y
  let VY : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y + k n y * hy x y
  have hStart (n : ℕ) (x : ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      V n x (t + a n) = 0 ∧ VY n x (t + a n) = 0 := by
    have hy0 : t + a n ≤ -2 * R n := by rw [ha]; linarith [ht.2]
    obtain ⟨h0, h0'⟩ := hkZero n (t + a n) (by
      rw [abs_of_nonpos (by linarith [hR n])]
      linarith)
    simp [V, VY, h0, h0']
  have hEnd (n : ℕ) (x : ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      V n x (t + a n + (N n : ℝ) * T) = 0 ∧ VY n x (t + a n + (N n : ℝ) * T) = 0 := by
    have heq : t + a n + (N n : ℝ) * T = t + e n := by rw [hen]; ring
    rw [heq]
    have hy0 : 2 * R n ≤ t + e n := by rw [he]; linarith [ht.1, hT.le]
    obtain ⟨h0, h0'⟩ := hkZero n (t + e n) (by
      rw [abs_of_nonneg (by linarith [hR n])]
      exact hy0)
    simp [V, VY, h0, h0']
  exact ⟨hStart, hEnd⟩

private lemma hasDerivAt_compact_intervalIntegral
    {a b x : ℝ} {u : Set ℝ} {f g : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hu : IsOpen u) (hx : x ∈ u)
    (hf : ContinuousOn (Function.uncurry f) (u ×ˢ uIcc a b))
    (hg : ContinuousOn (Function.uncurry g) (u ×ˢ uIcc a b))
    (hd : ∀ s ∈ u, ∀ t ∈ uIcc a b, HasDerivAt (fun q ↦ f q t) (g s t) s) :
    HasDerivAt (fun q ↦ ∫ t in a..b, f q t) (∫ t in a..b, g x t) x := by
  let L := ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ
  have hpoint (p : ℝ × ℝ) (hp : p ∈ u ×ˢ uIcc a b) :
      fderiv ℝ (fun q ↦ f q p.2) p.1 = L (g p.1 p.2) := by
    simpa only [L, ContinuousLinearMap.toSpanSingletonLIE_apply] using
      (hd p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv
  have hderivC : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (fun q ↦ f q p.2) p.1) (u ×ˢ uIcc a b) := by
    have hh : ContinuousOn (fun p : ℝ × ℝ ↦ L (g p.1 p.2)) (u ×ˢ uIcc a b) :=
      L.continuous.comp_continuousOn hg
    exact hh.congr fun p hp ↦ hpoint p hp
  have hF := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℝ) (μ := volume) (a := a) (b := b) (hu.mem_nhds hx) hf
    (fun t ht s hs ↦ (hd s hs t ht).differentiableAt.differentiableWithinAt) hderivC
  have heq :
      (∫ t in a..b, fderiv ℝ (fun q ↦ f q t) x) = L (∫ t in a..b, g x t) := by
    rw [intervalIntegral.integral_congr (show EqOn
      (fun t ↦ fderiv ℝ (fun q ↦ f q t) x) (fun t ↦ L (g x t)) (uIcc a b) from
      fun t ht ↦ hpoint (x, t) ⟨hx, ht⟩)]
    simp only [intervalIntegral.integral_of_le hab]
    exact L.toContinuousLinearEquiv.integral_comp_comm (fun t ↦ g x t)
  rw [heq] at hF
  simpa only [L, ContinuousLinearMap.toSpanSingletonLIE_apply,
    ContinuousLinearMap.toSpanSingleton_apply_one] using hF.hasDerivAt

private lemma compact_slice_calculus {c : ℝ} {a e : ℕ → ℝ}
    {V VX VXX : ℕ → ℝ → ℝ → ℝ}
    (hae : ∀ n, a n ≤ e n)
    (hvC : ∀ n, ContinuousOn (Function.uncurry (V n)) (Ioi c ×ˢ univ))
    (hvxC : ∀ n, ContinuousOn (Function.uncurry (VX n)) (Ioi c ×ˢ univ))
    (hvxxC : ∀ n, ContinuousOn (Function.uncurry (VXX n)) (Ioi c ×ˢ univ))
    (hvDx : ∀ n x, c < x → ∀ y, HasDerivAt (fun t ↦ V n t y) (VX n x y) x)
    (hvxxDx : ∀ n x, c < x → ∀ y, HasDerivAt (fun t ↦ VX n t y) (VXX n x y) x) :
    let J : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, V n x y ^ 2
    let J₁ : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, 2 * (V n x y * VX n x y)
    let J₂ : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n,
      2 * ((VX n x y) ^ 2 + V n x y * VXX n x y)
    let A : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, (VX n x y) ^ 2
    (∀ n x, c < x → HasDerivAt (J n) (J₁ n x) x) ∧
      (∀ n x, c < x → HasDerivAt (J₁ n) (J₂ n x) x) ∧
      (∀ n x, 0 ≤ A n x) ∧
      (∀ n x, c < x → J₁ n x ^ 2 ≤ 4 * J n x * A n x) := by
  let J : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, V n x y ^ 2
  let J₁ : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, 2 * (V n x y * VX n x y)
  let J₂ : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n,
    2 * ((VX n x y) ^ 2 + V n x y * VXX n x y)
  let A : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, (VX n x y) ^ 2
  have hJ₁ (n : ℕ) (x : ℝ) (hx' : c < x) : HasDerivAt (J n) (J₁ n x) x := by
    apply hasDerivAt_compact_intervalIntegral (hae n) isOpen_Ioi hx'
    · exact ((hvC n).pow 2).mono (fun p hp ↦ ⟨hp.1, trivial⟩)
    · exact (continuousOn_const.mul ((hvC n).mul (hvxC n))).mono
        (fun p hp ↦ ⟨hp.1, trivial⟩)
    · intro t ht y _
      exact ((hvDx n t ht y).pow 2).congr_deriv (by simp; ring)
  have hJ₂ (n : ℕ) (x : ℝ) (hx' : c < x) : HasDerivAt (J₁ n) (J₂ n x) x := by
    apply hasDerivAt_compact_intervalIntegral (hae n) isOpen_Ioi hx'
    · exact (continuousOn_const.mul ((hvC n).mul (hvxC n))).mono
        (fun p hp ↦ ⟨hp.1, trivial⟩)
    · exact (continuousOn_const.mul (((hvxC n).pow 2).add ((hvC n).mul (hvxxC n)))).mono
        (fun p hp ↦ ⟨hp.1, trivial⟩)
    · intro t ht y _
      exact (((hvDx n t ht y).mul (hvxxDx n t ht y)).const_mul 2).congr_deriv (by ring)
  have hA (n : ℕ) (x : ℝ) : 0 ≤ A n x :=
    intervalIntegral.integral_nonneg_of_forall (hae n) (fun _ ↦ sq_nonneg _)
  have hCS (n : ℕ) (x : ℝ) (hx' : c < x) : J₁ n x ^ 2 ≤ 4 * J n x * A n x := by
    let f := V n x
    let g := VX n x
    have hf : Continuous f := continuous_vertical_slice hx' (hvC n)
    have hg : Continuous g := continuous_vertical_slice hx' (hvxC n)
    have hf2 : Continuous (fun y : ℝ ↦ f y ^ 2) := (continuous_pow 2).comp hf
    have hg2 : Continuous (fun y : ℝ ↦ g y ^ 2) := (continuous_pow 2).comp hg
    have hfp : IntervalIntegrable (fun y ↦ |f y| ^ (2 : ℝ)) volume (a n) (e n) := by
      simpa only [Real.rpow_two, sq_abs] using hf2.intervalIntegrable (a n) (e n)
    have hgq : IntervalIntegrable (fun y ↦ |g y| ^ (2 : ℝ)) volume (a n) (e n) := by
      simpa only [Real.rpow_two, sq_abs] using hg2.intervalIntegrable (a n) (e n)
    have hI : 0 ≤ ∫ y in a n..e n, f y ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall (hae n) (fun _ ↦ sq_nonneg _)
    have hJ : 0 ≤ ∫ y in a n..e n, g y ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall (hae n) (fun _ ↦ sq_nonneg _)
    have hh := intervalIntegral.abs_integral_mul_le_rpow_mul_rpow
      (f := f) (g := g) (μ := volume) (hae n) Real.HolderConjugate.two_two
      hf.stronglyMeasurable.aestronglyMeasurable hg.stronglyMeasurable.aestronglyMeasurable hfp hgq
    simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hh
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hI, Real.sq_sqrt hJ] at hh'
    dsimp [f, g] at hh'
    dsimp [J₁, J, A]
    rw [intervalIntegral.integral_const_mul]
    nlinarith [hh']
  exact ⟨hJ₁, hJ₂, hA, hCS⟩

private lemma cutoff_fold_estimates {c : ℝ} {G : Set ℂ}
    {a e M : ℕ → ℝ} {N : ℕ → ℕ}
    {V VY W : ℕ → ℝ → ℝ → ℝ}
    (hExp : InjOn Complex.exp G) (hM : ∀ n, 0 ≤ M n)
    (hen : ∀ n, e n = a n + (N n : ℝ) * (2 * Real.pi))
    (hvC : ∀ n, ContinuousOn (Function.uncurry (V n)) (Ioi c ×ˢ univ))
    (hvyC : ∀ n, ContinuousOn (Function.uncurry (VY n)) (Ioi c ×ˢ univ))
    (hwC : ∀ n, ContinuousOn (Function.uncurry (W n)) (Ioi c ×ˢ univ))
    (hvDy : ∀ n x, c < x → ∀ y, HasDerivAt (V n x) (VY n x y) y)
    (hvSupp : ∀ n x, c < x → ∀ y, V n x y ≠ 0 → (x : ℂ) + (y : ℂ) * I ∈ G)
    (hvySupp : ∀ n x, c < x → ∀ y, VY n x y ≠ 0 → (x : ℂ) + (y : ℂ) * I ∈ G)
    (hwSupp : ∀ n x, c < x → ∀ y, W n x y ≠ 0 → (x : ℂ) + (y : ℂ) * I ∈ G)
    (hStart : ∀ n x t, t ∈ Icc 0 (2 * Real.pi) → V n x (t + a n) = 0 ∧ VY n x (t + a n) = 0)
    (hEnd : ∀ n x t, t ∈ Icc 0 (2 * Real.pi) → V n x (t + a n + (N n : ℝ) * (2 * Real.pi)) = 0 ∧
      VY n x (t + a n + (N n : ℝ) * (2 * Real.pi)) = 0)
    (hvBounds : ∀ n x, c < x → ∀ y, |V n x y| ≤ 1)
    (hwBound : ∀ n x, c < x → ∀ y, |W n x y| ≤ M n) :
    let J : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, V n x y ^ 2
    let B : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, (VY n x y) ^ 2
    (∀ n x, c < x → 0 ≤ J n x ∧ J n x ≤ 2 * Real.pi) ∧
      (∀ n x, c < x → J n x / 4 ≤ B n x) ∧
      (∀ n x, c < x → (∫ y in a n..e n, W n x y ^ 2) ≤ (2 * Real.pi) * (M n) ^ 2) := by
  let T := 2 * Real.pi
  have hT : 0 < T := Real.two_pi_pos
  let J : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, V n x y ^ 2
  let B : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, (VY n x y) ^ 2
  have hae (n : ℕ) : a n ≤ e n := by
    rw [hen]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hT.le)
  have hJ (n : ℕ) (x : ℝ) (hx' : c < x) : 0 ≤ J n x ∧ J n x ≤ T := by
    constructor
    · exact intervalIntegral.integral_nonneg_of_forall (hae n) (fun _ ↦ sq_nonneg _)
    · have hfold := finite_fold_bounded_integral (a := a n) (N := N n) hT zero_le_one
        (continuous_vertical_slice hx' (hvC n)) (hvBounds n x hx')
        (fun t _ i _ j _ hij ↦ vertical_periodic_mul_eq_zero hExp (hvSupp n x hx') hij)
      simpa [J, hen, T] using hfold
  have hP (n : ℕ) (x : ℝ) (hx' : c < x) : J n x / 4 ≤ B n x := by
    have hh := finite_fold_poincare (a := a n) (N := N n) (hvDy n x hx')
      (continuous_vertical_slice hx' (hvyC n))
      (fun t ht ↦ (hStart n x t ht).1) (fun t ht ↦ (hEnd n x t ht).1)
      (fun t ht ↦ (hStart n x t ht).2) (fun t ht ↦ (hEnd n x t ht).2)
      (fun t _ i _ j _ hij ↦ vertical_periodic_mul_eq_zero hExp (hvSupp n x hx') hij)
      (fun t _ i _ j _ hij ↦ vertical_periodic_mul_eq_zero hExp (hvySupp n x hx') hij)
    -- Use the interval endpoint e to match the compact slice energy.
    have hh' : J n x ≤ 4 * B n x := by simpa [J, B, hen] using hh
    linarith [hh']
  have hError (n : ℕ) (x : ℝ) (hx' : c < x) :
      (∫ y in a n..e n, W n x y ^ 2) ≤ T * (M n) ^ 2 := by
    rw [hen]
    exact finite_fold_bounded_integral (a := a n) (N := N n) hT (hM n)
      (continuous_vertical_slice hx' (hwC n)) (hwBound n x hx')
      (fun t _ i _ j _ hij ↦ vertical_periodic_mul_eq_zero hExp (hwSupp n x hx') hij)
  exact ⟨hJ, hP, hError⟩

private lemma cutoff_weighted_energy {c T K : ℝ} {R a e : ℕ → ℝ}
    {h hx hy hxx hyy : ℝ → ℝ → ℝ} {k k' : ℕ → ℝ → ℝ}
    (hT : 0 < T) (hR : ∀ n, 0 < R n)
    (ha : ∀ n, a n = -2 * R n - T) (he : ∀ n, e n = 2 * R n + T)
    (hae : ∀ n, a n ≤ e n)
    (hyyC : ContinuousOn (Function.uncurry hyy) (Ioi c ×ˢ univ))
    (hxxC : ContinuousOn (Function.uncurry hxx) (Ioi c ×ˢ univ))
    (hDy : ∀ x > c, ∀ y, HasDerivAt (h x) (hy x y) y)
    (hDyy : ∀ x > c, ∀ y, HasDerivAt (hy x) (hyy x y) y)
    (hH : ∀ x > c, ∀ y, 0 ≤ h x y ∧ h x y ≤ 1)
    (hLap : ∀ x > c, ∀ y, 0 ≤ hxx x y + hyy x y)
    (hkD : ∀ n y, HasDerivAt (k n) (k' n y) y) (hk'C : ∀ n, Continuous (k' n))
    (hkZero : ∀ n y, 2 * R n ≤ |y| → k n y = 0 ∧ k' n y = 0)
    (hvC : ∀ n, ContinuousOn (Function.uncurry (fun x y ↦ k n y * h x y)) (Ioi c ×ˢ univ))
    (hvxC : ∀ n, ContinuousOn (Function.uncurry (fun x y ↦ k n y * hx x y))
      (Ioi c ×ˢ univ))
    (hvxxC : ∀ n, ContinuousOn (Function.uncurry (fun x y ↦ k n y * hxx x y))
      (Ioi c ×ˢ univ))
    (hError : ∀ n x, c < x →
      (∫ y in a n..e n, (k' n y * h x y) ^ 2) ≤ T * (K / R n) ^ 2) :
    let V : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * h x y
    let VX : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * hx x y
    let VXX : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * hxx x y
    let VY : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y + k n y * hy x y
    let J₂ : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n,
      2 * ((VX n x y) ^ 2 + V n x y * VXX n x y)
    let A : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, (VX n x y) ^ 2
    let B : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, (VY n x y) ^ 2
    ∀ n x, c < x → 2 * (A n x + B n x) - 2 * T * (K / R n) ^ 2 ≤ J₂ n x := by
  let V : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * h x y
  let VX : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * hx x y
  let VXX : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * hxx x y
  let VY : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y + k n y * hy x y
  let W : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y
  let J₂ : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n,
    2 * ((VX n x y) ^ 2 + V n x y * VXX n x y)
  let A : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, (VX n x y) ^ 2
  let B : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, (VY n x y) ^ 2
  dsimp only
  intro n x hx'
  have hka := hkZero n (a n) (by
    rw [abs_of_nonpos (by rw [ha]; linarith [hR n, hT])]
    rw [ha]; linarith)
  have hke := hkZero n (e n) (by
    rw [he, abs_of_nonneg (by linarith [hR n, hT])]
    linarith [hT])
  have hvert := weighted_laplacian_slice (hae n) (hDy x hx') (hDyy x hx')
    (hkD n) (hk'C n) (continuous_vertical_slice hx' hyyC)
    (continuous_vertical_slice hx' hxxC) hka.1 hke.1
    (fun y _ ↦ (hH x hx' y).1) (fun y _ ↦ hLap x hx' y)
  -- Rewrite weighted integration by parts in the named slice energies.
  change B n x - (∫ y in a n..e n, W n x y ^ 2) ≤
    ∫ y in a n..e n, k n y ^ 2 * h x y * hxx x y at hvert
  have hJ₂eq : J₂ n x = 2 * (A n x +
      ∫ y in a n..e n, k n y ^ 2 * h x y * hxx x y) := by
    dsimp [J₂, A]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
    · congr 2
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [V, VXX]
      ring
    · exact ((continuous_vertical_slice hx' (hvxC n)).pow 2).intervalIntegrable _ _
    · exact ((continuous_vertical_slice hx' (hvC n)).mul
        (continuous_vertical_slice hx' (hvxxC n))).intervalIntegrable _ _
  change 2 * (A n x + B n x) - 2 * T * (K / R n) ^ 2 ≤ J₂ n x
  rw [hJ₂eq]
  have he := hError n x hx'
  linarith

private lemma cutoff_compact_exhaustion {c b T : ℝ}
    {R a e : ℕ → ℝ} {h : ℝ → ℝ} {k : ℕ → ℝ → ℝ}
    {J J₁ J₂ A B : ℕ → ℝ → ℝ} {C : ℕ → ℝ}
    (hb : c < b) (hT : 0 < T)
    (hRlim : Tendsto R atTop atTop)
    (ha : ∀ n, a n = -2 * R n - T) (he : ∀ n, e n = 2 * R n + T)
    (hkOne : ∀ n y, |y| ≤ R n → k n y = 1)
    (hvC : ∀ n, Continuous (fun y ↦ k n y * h y))
    (hJb : ∀ n, J n b = (∫ y in a n..e n, (k n y * h y) ^ 2))
    (hCnonneg : ∀ n, 0 ≤ C n) (hClim : Tendsto C atTop (𝓝 0))
    (hJ : ∀ n x, c < x → 0 ≤ J n x ∧ J n x ≤ T)
    (hJ₁ : ∀ n x, c < x → HasDerivAt (J n) (J₁ n x) x)
    (hJ₂ : ∀ n x, c < x → HasDerivAt (J₁ n) (J₂ n x) x)
    (hA : ∀ n x, c < x → 0 ≤ A n x)
    (hCS : ∀ n x, c < x → J₁ n x ^ 2 ≤ 4 * J n x * A n x)
    (hP : ∀ n x, c < x → J n x / 4 ≤ B n x)
    (hEnergy : ∀ n x, c < x → 2 * (A n x + B n x) - C n ≤ J₂ n x)
    (m : ℕ) : (∫ y in -(m : ℝ)..(m : ℝ), h y ^ 2) ≤ T * Real.exp (-(b - c)) := by
  let q := ∫ y in -(m : ℝ)..(m : ℝ), h y ^ 2
  have hm : -(m : ℝ) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hq : 0 ≤ q := intervalIntegral.integral_nonneg_of_forall hm (fun _ ↦ sq_nonneg _)
  have hdom : ∀ᶠ n in atTop, q ≤ J n b := by
    filter_upwards [hRlim.eventually_ge_atTop (m : ℝ)] with n hn
    have hleft : a n ≤ -(m : ℝ) := by rw [ha]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hright : (m : ℝ) ≤ e n := by rw [he]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hSame : q = ∫ y in -(m : ℝ)..(m : ℝ), (k n y * h y) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro y hy'
      have hyI : y ∈ Icc (-(m : ℝ)) (m : ℝ) := by simpa [uIcc_of_le hm] using hy'
      have hyabs : |y| ≤ R n := (abs_le.mpr hyI).trans hn
      simp [hkOne n y hyabs]
    rw [hSame, hJb n]
    exact intervalIntegral.integral_mono_interval hleft hm hright
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((hvC n).pow 2).intervalIntegrable _ _)
  exact compact_slice_bound_of_energy_family hb hT.le hq hCnonneg hClim
    hJ hJ₁ hJ₂ hA hCS hP hEnergy hdom

private lemma linear_radius_tendsto_atTop {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * T) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨n, hn⟩ := exists_nat_ge (M / T)
  refine eventually_atTop.2 ⟨n, fun m hm ↦ ?_⟩
  have hnm : (n : ℝ) ≤ (m : ℝ) + 1 := by
    have h' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  exact (div_le_iff₀ hT).mp (hn.trans hnm)

private lemma cutoff_product_bounds {c K : ℝ} {R : ℕ → ℝ}
    {h : ℝ → ℝ → ℝ} {k k' : ℕ → ℝ → ℝ}
    (hR : ∀ n, 0 < R n) (hK : 0 ≤ K)
    (hH : ∀ x > c, ∀ y, 0 ≤ h x y ∧ h x y ≤ 1)
    (hkB : ∀ n y, 0 ≤ k n y ∧ k n y ≤ 1)
    (hk'B : ∀ n y, |k' n y| ≤ K / R n) :
    (∀ n x, c < x → ∀ y, |k n y * h x y| ≤ 1) ∧
      (∀ n x, c < x → ∀ y, |k' n y * h x y| ≤ K / R n) := by
  let V : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k n y * h x y
  let W : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ k' n y * h x y
  have hvBounds (n : ℕ) (x : ℝ) (hx' : c < x) (y : ℝ) : |V n x y| ≤ 1 := by
    obtain ⟨h0, h1⟩ := hkB n y
    obtain ⟨h2, h3⟩ := hH x hx' y
    rw [abs_of_nonneg (mul_nonneg h0 h2)]
    exact (mul_le_mul h1 h3 h2 zero_le_one).trans_eq (one_mul 1)
  have hwBound (n : ℕ) (x : ℝ) (hx' : c < x) (y : ℝ) : |W n x y| ≤ K / R n := by
    obtain ⟨hh0, hh1⟩ := hH x hx' y
    change |k' n y * h x y| ≤ K / R n
    rw [abs_mul, abs_of_nonneg hh0]
    exact (mul_le_mul (hk'B n y) hh1 hh0 (div_nonneg hK (hR n).le)).trans_eq (mul_one _)
  exact ⟨hvBounds, hwBound⟩

/-- Sharp log-strip squared slice estimate. The derivatives and common support
are those of the smooth convex truncation of the pulled-back harmonic measure.
T is exactly 2π: no additional regularity or geometric assumptions are hidden. -/
theorem log_strip_sq_decay
    {c : ℝ} {G : Set ℂ} {h hx hy hxx hyy : ℝ → ℝ → ℝ}
    (hExp : InjOn Complex.exp G)
    (hC : ContinuousOn (Function.uncurry h) (Ioi c ×ˢ univ))
    (hxC : ContinuousOn (Function.uncurry hx) (Ioi c ×ˢ univ))
    (hyC : ContinuousOn (Function.uncurry hy) (Ioi c ×ˢ univ))
    (hxxC : ContinuousOn (Function.uncurry hxx) (Ioi c ×ˢ univ))
    (hyyC : ContinuousOn (Function.uncurry hyy) (Ioi c ×ˢ univ))
    (hDx : ∀ x > c, ∀ y, HasDerivAt (fun t ↦ h t y) (hx x y) x)
    (hDxx : ∀ x > c, ∀ y, HasDerivAt (fun t ↦ hx t y) (hxx x y) x)
    (hDy : ∀ x > c, ∀ y, HasDerivAt (h x) (hy x y) y)
    (hDyy : ∀ x > c, ∀ y, HasDerivAt (hy x) (hyy x y) y)
    (hH : ∀ x > c, ∀ y, 0 ≤ h x y ∧ h x y ≤ 1)
    (hLap : ∀ x > c, ∀ y, 0 ≤ hxx x y + hyy x y)
    (hSupp : ∀ x > c, ∀ y, (h x y ≠ 0 ∨ hy x y ≠ 0) →
      (x : ℂ) + (y : ℂ) * I ∈ G)
    {b : ℝ} (hb : c < b) :
    Integrable (fun y ↦ h b y ^ 2) ∧
      (∫ y : ℝ, h b y ^ 2) ≤ (2 * Real.pi) * Real.exp (-(b - c)) := by
  obtain ⟨χ, χ', K, hK, hχD, hχ'C, hχB, hχOne, hχZero, hχ'B⟩ := exists_strip_cutoff
  let T := 2 * Real.pi
  have hT : 0 < T := by unfold T; positivity
  let R : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * T
  let a : ℕ → ℝ := fun n ↦ -2 * R n - T
  let N : ℕ → ℕ := fun n ↦ 4 * (n + 1) + 2
  let e : ℕ → ℝ := fun n ↦ a n + (N n : ℝ) * T
  have hR (n : ℕ) : 0 < R n := mul_pos (by positivity) hT
  have he (n : ℕ) : e n = 2 * R n + T := by simp [e, a, N, R]; ring
  have hae (n : ℕ) : a n ≤ e n := by
    change a n ≤ a n + (N n : ℝ) * T
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hT.le)
  let k : ℕ → ℝ → ℝ := fun n y ↦ χ (y / R n)
  let k' : ℕ → ℝ → ℝ := fun n y ↦ χ' (y / R n) / R n
  obtain ⟨hkD, hkC, hk'C, hkZero, hkOne, hkB, hk'B⟩ :=
    scaled_cutoff_properties hR hχD hχ'C hχB hχOne hχZero hχ'B
  let C : ℕ → ℝ := fun n ↦ 2 * T * (K / R n) ^ 2
  obtain ⟨hvC, hvxC, hvxxC, hvyC, hwC, hvDx, hvxxDx, hvDy⟩ :=
    cutoff_product_regularity hC hxC hyC hxxC hDx hDxx hDy hkD hkC hk'C
  obtain ⟨hvSupp, hvySupp, hwSupp⟩ := cutoff_product_support (k := k) (k' := k') hSupp
  obtain ⟨hStart, hEnd⟩ := cutoff_fold_endpoints (h := h) (hy := hy)
    (a := a) (e := e) (N := N) hT hR (fun _ ↦ rfl) he (fun _ ↦ rfl) hkZero
  obtain ⟨hJ₁, hJ₂, hA, hCS⟩ := compact_slice_calculus hae hvC hvxC hvxxC hvDx hvxxDx
  obtain ⟨hvBounds, hwBound⟩ := cutoff_product_bounds hR hK hH hkB hk'B
  obtain ⟨hJ, hP, hError⟩ :=
    cutoff_fold_estimates (a := a) (e := e) (N := N) (M := fun n ↦ K / R n)
      hExp (fun n ↦ div_nonneg hK (hR n).le) (fun _ ↦ rfl)
      hvC hvyC hwC hvDy hvSupp hvySupp hwSupp hStart hEnd hvBounds hwBound
  have hEnergy := cutoff_weighted_energy (a := a) hT hR (fun _ ↦ rfl) he hae
    hyyC hxxC hDy hDyy hH hLap hkD hk'C hkZero hvC hvxC hvxxC hError
  have hRlim := linear_radius_tendsto_atTop hT
  have hCnonneg (n : ℕ) : 0 ≤ C n := by dsimp [C]; positivity
  have hClim : Tendsto C atTop (𝓝 0) := by
    have hh : Tendsto (fun n ↦ K / R n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hRlim
    simpa [C] using (hh.pow 2).const_mul (2 * T)
  let J : ℕ → ℝ → ℝ := fun n x ↦ ∫ y in a n..e n, (k n y * h x y) ^ 2
  have hCompact := cutoff_compact_exhaustion (h := h b) (a := a) (e := e)
    (J := J) hb hT hRlim
    (fun _ ↦ rfl) he hkOne (fun n ↦ continuous_vertical_slice hb (hvC n))
    (fun _ ↦ rfl) hCnonneg hClim hJ hJ₁ hJ₂ (fun n x _ ↦ hA n x) hCS hP hEnergy
  exact integrable_and_integral_sq_le_of_forall_intervals
    (continuous_vertical_slice hb hC) (by positivity) hCompact

end PaperLib.EuclideanSpace.KovalevLine
