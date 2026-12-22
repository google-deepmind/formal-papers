/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import PaperLib.Geometry.Integral.GeodesicXRayTransform.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
import TauCeti.Geometry.Manifold.RegularValue.Level.CylindricalGraph
import TauCeti.Geometry.Manifold.RegularValue.Level.Graph
import TauCeti.Geometry.Manifold.RegularValue.Level.Open
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Killing.Flow
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Hessian Rigidity and Curvature-Free Isometric Splitting

Formalizes endpoint-slope rigidity for convex functions and the curvature-free global isometric
splitting theorem for Riemannian manifolds admitting a vanishing-Hessian function:

1. **Endpoint-slope affine and quadratic rigidity on $[0, 1]$**: unconditional `EReal` versions
   and `Filter.IsBoundedUnder`-guarded `ℝ` versions for convex and $c$-convex functions.
2. **Curvature-free isometric splitting from a vanishing Hessian**: on a complete, connected,
   Hausdorff, smooth, boundaryless $(n + 1)$-manifold $(M, g)$ (with **no curvature assumption**),
   any smooth non-constant $\varphi : M \to \mathbb{R}$ with $\mathrm{Hess}\,\varphi \equiv 0$
   yields a smooth Riemannian isometry $\Phi : \mathbb{R} \times N \xrightarrow{\sim} M$ with $N$
   complete and connected and $\varphi(\Phi(t, y)) = a t + b$ ($a \neq 0$), together with the
   `List.TFAE` equivalence between product splitting, vanishing Hessian, and geodesic affinity.
3. **Concrete witnesses**: nontrivial positive, negative, and sharpness witnesses on $\mathbb{R}$
   and $\mathbb{R}^2$, including $a \mapsto -\sqrt{a}$ for the `IsBoundedUnder` guard.

Weighted Bakry–Émery Riemannian measure splitting built on top of this theorem lives in
`PaperLib.Geometry.Riemannian.WeightedSplitting`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open PaperLib.Geometry.Integral.GeodesicXRayTransform
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

universe u

/-! ### 1. Convex and $c$-convex endpoint-slope rigidity on $[0, 1]$ -/

section ConvexEndpointSlope

/-- For a convex function $f$ on $[0, 1]$ and $h \in (0, 1)$,
$(f(h) - f(0)) / h \le f(1) - f(0)$. -/
theorem slope_zero_le_endpoint_diff_of_convexOn {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    (f h - f 0) / h ≤ f 1 - f 0 := by
  simpa only [sub_zero, div_one] using hf.secant_mono_aux2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) hh.1 hh.2

/-- For a convex function $f$ on $[0, 1]$ and $h \in (0, 1)$,
$f(1) - f(0) \le (f(1) - f(1 - h)) / h$. -/
theorem endpoint_diff_le_slope_one_of_convexOn {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    f 1 - f 0 ≤ (f 1 - f (1 - h)) / h := by
  have hsub : (1 : ℝ) - (1 - h) = h := by ring
  simpa only [sub_zero, div_one, hsub] using hf.secant_mono_aux3 (y := 1 - h)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (by linarith [hh.2]) (by linarith [hh.1])

private theorem slope_zero_le_of_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    {h a : ℝ} (hh : 0 < h) (ha : h ≤ a) (ha1 : a ≤ 1) :
    (f h - f 0) / h ≤ (f a - f 0) / a := by
  simpa only [sub_zero] using hf.secant_mono (left_mem_Icc.mpr zero_le_one)
    ⟨hh.le, ha.trans ha1⟩ ⟨hh.le.trans ha, ha1⟩ hh.ne' (hh.trans_le ha).ne' ha

private theorem slope_one_le_of_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    {h a : ℝ} (ha0 : 0 ≤ a) (hh : 0 < h) (hle : h ≤ 1 - a) :
    (f 1 - f a) / (1 - a) ≤ (f 1 - f (1 - h)) / h := by
  have hsec := hf.secant_mono (a := 1) (x := a) (y := 1 - h) (right_mem_Icc.mpr zero_le_one)
    ⟨ha0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)
  have e1 : (f a - f 1) / (a - 1) = (f 1 - f a) / (1 - a) := by rw [← neg_div_neg_eq]; ring_nf
  have e2 : (f (1 - h) - f 1) / (1 - h - 1) = (f 1 - f (1 - h)) / h := by
    rw [← neg_div_neg_eq]; ring_nf
  rwa [e1, e2] at hsec

/-- **Direct endpoint-slope affine rigidity**: if $f$ is convex on $[0, 1]$ and $d \in \mathbb{R}$
sandwiches $(f(h) - f(0)) / h$ from below and $(f(1) - f(1 - h)) / h$ from above on $(0, 1)$,
then $f$ is affine on $[0, 1]$ with $d = f(1) - f(0)$. -/
theorem isAffine_on_Icc_of_convexOn_of_slope_le {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f) {d : ℝ}
    (hd₀ : ∀ h ∈ Ioo (0 : ℝ) 1, d ≤ (f h - f 0) / h)
    (hd₁ : ∀ h ∈ Ioo (0 : ℝ) 1, (f 1 - f (1 - h)) / h ≤ d) :
    (∀ a ∈ Icc (0 : ℝ) 1, f a = (1 - a) * f 0 + a * f 1) ∧ d = f 1 - f 0 := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hdeq : d = f 1 - f 0 := le_antisymm
    ((hd₀ _ hhalf).trans (slope_zero_le_endpoint_diff_of_convexOn hf hhalf))
    ((endpoint_diff_le_slope_one_of_convexOn hf hhalf).trans (hd₁ _ hhalf))
  refine ⟨fun a ha ↦ ?_, hdeq⟩
  rcases eq_or_lt_of_le ha.1 with rfl | ha0; · ring
  rcases eq_or_lt_of_le ha.2 with rfl | ha1; · ring
  have heq : (f a - f 0) / a = f 1 - f 0 := le_antisymm
    (slope_zero_le_endpoint_diff_of_convexOn hf ⟨ha0, ha1⟩) (hdeq ▸ hd₀ a ⟨ha0, ha1⟩)
  linarith [(div_eq_iff ha0.ne').mp heq]

private theorem affine_of_eventually_slope_bounds {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f) {d₀ d₁ : ℝ} (hd : d₁ ≤ d₀)
    (h₀ : ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), d₀ - ε ≤ (f h - f 0) / h)
    (h₁ : ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), (f 1 - f (1 - h)) / h ≤ d₁ + ε) :
    (∀ a ∈ Icc (0 : ℝ) 1, f a = (1 - a) * f 0 + a * f 1) ∧
      d₀ = f 1 - f 0 ∧ d₁ = f 1 - f 0 := by
  have hlow : ∀ a ∈ Ioo (0 : ℝ) 1, d₀ ≤ (f a - f 0) / a := fun a ha ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨h, hh₀, hp, hl⟩ := ((h₀ ε hε).and (Ioo_mem_nhdsGT ha.1)).exists
      linarith [slope_zero_le_of_le hf hp hl.le ha.2.le]
  have hhigh : ∀ a ∈ Ioo (0 : ℝ) 1, (f 1 - f (1 - a)) / a ≤ d₁ := fun a ha ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨h, hh₁, hp, hl⟩ := ((h₁ ε hε).and (Ioo_mem_nhdsGT ha.1)).exists
      have hm := slope_one_le_of_le hf (a := 1 - a) (by linarith [ha.2]) hp (by linarith)
      rw [show (1 : ℝ) - (1 - a) = a by ring] at hm; linarith
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h1 := (hlow _ hhalf).trans (slope_zero_le_endpoint_diff_of_convexOn hf hhalf)
  have h2 := (endpoint_diff_le_slope_one_of_convexOn hf hhalf).trans (hhigh _ hhalf)
  exact ⟨(isAffine_on_Icc_of_convexOn_of_slope_le hf hlow (fun h hh ↦ (hhigh h hh).trans hd)).1,
    le_antisymm h1 (h2.trans hd), le_antisymm (hd.trans h1) h2⟩

private theorem eventually_ge_of_coe_le_liminf_ereal {u : ℝ → ℝ} {l : Filter ℝ} {d : ℝ}
    (hd : (d : EReal) ≤ liminf (fun h ↦ ((u h : ℝ) : EReal)) l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in l, d - ε ≤ u h :=
  have hlt : ((d - ε : ℝ) : EReal) < (d : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  (eventually_lt_of_lt_liminf (hlt.trans_le hd)).mono fun _ hh ↦ (EReal.coe_lt_coe_iff.mp hh).le

private theorem eventually_le_of_limsup_le_coe_ereal {u : ℝ → ℝ} {l : Filter ℝ} {d : ℝ}
    (hd : limsup (fun h ↦ ((u h : ℝ) : EReal)) l ≤ (d : EReal)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in l, u h ≤ d + ε :=
  have hlt : (d : EReal) < ((d + ε : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  (eventually_lt_of_limsup_lt (hd.trans_lt hlt)).mono fun _ hh ↦ (EReal.coe_lt_coe_iff.mp hh).le

/-- **Extended-real endpoint-slope affine rigidity**: if $f$ is convex on $[0, 1]$ and
$\limsup_{h \searrow 0} (f(1) - f(1 - h))/h \le \liminf_{h \searrow 0} (f(h) - f(0))/h$ in
$\overline{\mathbb{R}}$, then $f$ is affine on $[0, 1]$. -/
theorem isAffine_on_Icc_of_convexOn_of_limsup_le_liminf_ereal {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hslope : limsup (fun h : ℝ ↦ (((f 1 - f (1 - h)) / h : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      liminf (fun h : ℝ ↦ (((f h - f 0) / h : ℝ) : EReal)) (𝓝[>] (0 : ℝ))) :
    ∀ a ∈ Icc (0 : ℝ) 1, f a = (1 - a) * f 0 + a * f 1 := by
  set d : ℝ := f 1 - f 0
  have h1 : (d : EReal) ≤
      limsup (fun h : ℝ ↦ (((f 1 - f (1 - h)) / h : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) :=
    le_limsup_of_frequently_le (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun h hh ↦
      EReal.coe_le_coe_iff.mpr (endpoint_diff_le_slope_one_of_convexOn hf hh)).frequently
  have h2 : liminf (fun h : ℝ ↦ (((f h - f 0) / h : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤ (d : EReal) :=
    liminf_le_of_frequently_le' (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun h hh ↦
      EReal.coe_le_coe_iff.mpr (slope_zero_le_endpoint_diff_of_convexOn hf hh)).frequently
  exact (affine_of_eventually_slope_bounds hf le_rfl
    (fun _ hε ↦ eventually_ge_of_coe_le_liminf_ereal (h1.trans hslope) hε)
    (fun _ hε ↦ eventually_le_of_limsup_le_coe_ereal (hslope.trans h2) hε)).1

/-- **Real-valued endpoint-slope affine rigidity**: guarded by `Filter.IsBoundedUnder` against
Mathlib's totalized `sSup ∅ = 0` / `sInf ∅ = 0` defaults on `ℝ`. -/
theorem isAffine_on_Icc_of_convexOn_of_limsup_le_liminf {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hb₀ : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (fun h ↦ (f h - f 0) / h))
    (hb₁ : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun h ↦ (f 1 - f (1 - h)) / h))
    (hslope : limsup (fun h : ℝ ↦ (f 1 - f (1 - h)) / h) (𝓝[>] (0 : ℝ)) ≤
      liminf (fun h : ℝ ↦ (f h - f 0) / h) (𝓝[>] (0 : ℝ))) :
    ∀ a ∈ Icc (0 : ℝ) 1, f a = (1 - a) * f 0 + a * f 1 :=
  (affine_of_eventually_slope_bounds hf hslope
    (fun ε hε ↦ (eventually_lt_of_lt_liminf (by linarith) hb₀).mono fun _ h ↦ h.le)
    (fun ε hε ↦ (eventually_lt_of_limsup_lt (by linarith) hb₁).mono fun _ h ↦ h.le)).1

private theorem eventually_abs_half_mul_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), |(c / 2) * h| ≤ ε / 2 := by
  have ht : Tendsto (fun h : ℝ ↦ (c / 2) * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (c / 2)).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with h hh
  rw [Real.dist_eq, sub_zero] at hh; exact hh.le

private theorem quadratic_of_eventually_slope_bounds {E : ℝ → ℝ} {c d₀ d₁ : ℝ}
    (hE : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a ↦ E a - (c / 2) * a ^ 2)) (hd : d₁ - d₀ ≤ c)
    (h₀ : ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), d₀ - ε ≤ (E h - E 0) / h)
    (h₁ : ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), (E 1 - E (1 - h)) / h ≤ d₁ + ε) :
    (∀ a ∈ Icc (0 : ℝ) 1, E a = E 0 + (E 1 - E 0 - c / 2) * a + (c / 2) * a ^ 2) ∧
      d₀ = E 1 - E 0 - c / 2 ∧ d₁ = E 1 - E 0 + c / 2 ∧ d₁ - d₀ = c := by
  let g : ℝ → ℝ := fun a ↦ E a - (c / 2) * a ^ 2
  have hg₀ : ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), d₀ - ε ≤ (g h - g 0) / h := fun ε hε ↦ by
    filter_upwards [h₀ (ε / 2) (half_pos hε), eventually_abs_half_mul_le c hε,
      Ioo_mem_nhdsGT zero_lt_one] with h hh₀ hhs hi
    have hrew : (g h - g 0) / h = (E h - E 0) / h - (c / 2) * h := by
      dsimp only [g]; field_simp [hi.1.ne']; ring
    rw [hrew]; linarith [(abs_le.mp hhs).2]
  have hg₁ : ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), (g 1 - g (1 - h)) / h ≤ (d₁ - c) + ε := fun ε hε ↦ by
    filter_upwards [h₁ (ε / 2) (half_pos hε), eventually_abs_half_mul_le c hε,
      Ioo_mem_nhdsGT zero_lt_one] with h hh₁ hhs hi
    have hrew : (g 1 - g (1 - h)) / h = (E 1 - E (1 - h)) / h - c + (c / 2) * h := by
      dsimp only [g]; field_simp [hi.1.ne']; ring
    rw [hrew]; linarith [(abs_le.mp hhs).2]
  obtain ⟨haff, hd₀_eq, hd₁_eq⟩ := affine_of_eventually_slope_bounds hE (by linarith) hg₀ hg₁
  have hg0 : g 0 = E 0 := by simp [g]
  have hg1 : g 1 = E 1 - c / 2 := by simp [g]
  refine ⟨fun a ha ↦ ?_, by linarith, by linarith, by linarith⟩
  have hga := haff a ha
  simp only [zero_pow two_ne_zero, mul_zero, sub_zero, one_pow, mul_one] at hga; linarith

/-- **Extended-real quadratic rigidity for $c$-convex functions on $[0, 1]$**. -/
theorem quadratic_on_Icc_of_kConvex_of_endpoint_slopes_ereal {E : ℝ → ℝ} {c d₀ d₁ : ℝ}
    (hE : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a ↦ E a - (c / 2) * a ^ 2)) (hd : d₁ - d₀ ≤ c)
    (hd₀ : (d₀ : EReal) ≤
      liminf (fun h : ℝ ↦ (((E h - E 0) / h : ℝ) : EReal)) (𝓝[>] (0 : ℝ)))
    (hd₁ : limsup (fun h : ℝ ↦ (((E 1 - E (1 - h)) / h : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      (d₁ : EReal)) :
    (∀ a ∈ Icc (0 : ℝ) 1, E a = E 0 + (E 1 - E 0 - c / 2) * a + (c / 2) * a ^ 2) ∧
      d₀ = E 1 - E 0 - c / 2 ∧ d₁ = E 1 - E 0 + c / 2 ∧ d₁ - d₀ = c :=
  quadratic_of_eventually_slope_bounds hE hd
    (fun _ hε ↦ eventually_ge_of_coe_le_liminf_ereal hd₀ hε)
    (fun _ hε ↦ eventually_le_of_limsup_le_coe_ereal hd₁ hε)

/-- **Real-valued quadratic rigidity for $c$-convex functions on $[0, 1]$**, guarded by
`Filter.IsBoundedUnder`. -/
theorem quadratic_on_Icc_of_kConvex_of_endpoint_slopes {E : ℝ → ℝ} {c d₀ d₁ : ℝ}
    (hE : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a ↦ E a - (c / 2) * a ^ 2))
    (hb₀ : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (fun h ↦ (E h - E 0) / h))
    (hb₁ : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun h ↦ (E 1 - E (1 - h)) / h))
    (hd : d₁ - d₀ ≤ c)
    (hd₀ : d₀ ≤ liminf (fun h : ℝ ↦ (E h - E 0) / h) (𝓝[>] (0 : ℝ)))
    (hd₁ : limsup (fun h : ℝ ↦ (E 1 - E (1 - h)) / h) (𝓝[>] (0 : ℝ)) ≤ d₁) :
    (∀ a ∈ Icc (0 : ℝ) 1, E a = E 0 + (E 1 - E 0 - c / 2) * a + (c / 2) * a ^ 2) ∧
      d₀ = E 1 - E 0 - c / 2 ∧ d₁ = E 1 - E 0 + c / 2 ∧ d₁ - d₀ = c :=
  quadratic_of_eventually_slope_bounds hE hd
    (fun ε hε ↦ (eventually_lt_of_lt_liminf (by linarith) hb₀).mono fun _ h ↦ h.le)
    (fun ε hε ↦ (eventually_lt_of_limsup_lt (by linarith) hb₁).mono fun _ h ↦ h.le)

end ConvexEndpointSlope

/-! ### 2. Parallel gradient and curvature-free isometric splitting from vanishing Hessian -/

section ParallelGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- On a preconnected $C^2$ Riemannian manifold, a $C^2$ function with vanishing Hessian has
constant gradient norm. -/
theorem norm_mgradient_eq_of_hessian_eq_zero [PreconnectedSpace M] {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = 0) (x y : M) :
    ‖mgradient I φ x‖ = ‖mgradient I φ y‖ := by
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hGd : ∀ z : M, MDiffAt (T% (mgradient I φ)) z := fun z ↦
    (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two]) z).mdifferentiableAt one_ne_zero
  let g : M → ℝ := fun z ↦ ‖mgradient I φ z‖ ^ 2
  have hg_eq : g = fun z ↦ inner ℝ (mgradient I φ z) (mgradient I φ z) :=
    funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
  have hg_diff : MDifferentiable I 𝓘(ℝ) g := hg_eq ▸
    (contMDiff_inner_mgradient (n := 1) (by rwa [one_add_one_eq_two])
      (by rwa [one_add_one_eq_two])).mdifferentiable one_ne_zero
  have hpar : ∀ (z : M) (v : TangentSpace I z),
      (leviCivitaConnection I M) (mgradient I φ) z v = 0 := fun z v ↦
    leviCivitaConnection_mgradient_eq_zero_of_hessian_eq_zero z v (hH z v)
  have hmf : ∀ z : M, mfderiv I 𝓘(ℝ) g z = 0 := fun z ↦ by
    ext v
    have h0 := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
      (FiberBundle.extend E v) (hGd z) (hGd z)
    simp only [FiberBundle.extend_apply_self] at h0
    rw [hpar z v, inner_zero_left, inner_zero_right, add_zero] at h0
    change mvfderiv I g z v = 0; rwa [hg_eq]
  have hsq := hg_diff.apply_eq_of_mfderiv_eq_zero hmf x y
  nlinarith [norm_nonneg (mgradient I φ x), norm_nonneg (mgradient I φ y)]

/-- On a connected $C^2$ Riemannian manifold, a $C^2$ function with vanishing Hessian has constant
nonnegative gradient norm $c \ge 0$. -/
theorem norm_mgradient_const_of_hessian_eq_zero [ConnectedSpace M] {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = 0) :
    ∃ c ≥ 0, ∀ x : M, ‖mgradient I φ x‖ = c := by
  obtain ⟨x₀⟩ := (inferInstance : ConnectedSpace M).toNonempty
  exact ⟨‖mgradient I φ x₀‖, norm_nonneg _,
    fun x ↦ norm_mgradient_eq_of_hessian_eq_zero hφ hH x x₀⟩

/-- On a connected $C^2$ Riemannian manifold, a non-constant $C^2$ function with vanishing Hessian
has strictly positive constant gradient norm $c > 0$. -/
theorem exists_pos_norm_mgradient_of_hessian_eq_zero [ConnectedSpace M] {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hnc : ∃ x y : M, φ x ≠ φ y)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = 0) :
    ∃ c > 0, ∀ x : M, ‖mgradient I φ x‖ = c := by
  obtain ⟨c, hc_nonneg, hc⟩ := norm_mgradient_const_of_hessian_eq_zero hφ hH
  refine ⟨c, lt_of_le_of_ne hc_nonneg (fun h0 ↦ ?_), hc⟩
  obtain ⟨x, y, hxy⟩ := hnc
  have hmf : ∀ z : M, mfderiv I 𝓘(ℝ) φ z = 0 := fun z ↦ by
    have hmv := mgradient_eq_zero_iff.mp (norm_eq_zero.mp ((hc z).trans h0.symm))
    ext v; simpa [mvfderiv] using congrArg (fun L ↦ L v) hmv
  exact hxy ((hφ.mdifferentiable two_ne_zero).apply_eq_of_mfderiv_eq_zero hmf x y)

end ParallelGradient

section ProductSliceHelpers

private structure ZeroLevelSlice {M : Type u} (b : M → ℝ) : Type u where
  toSubtype : {x : M // b x = 0}

private instance instTopologicalSpaceZeroLevelSlice {M : Type u} [TopologicalSpace M]
    {b : M → ℝ} : TopologicalSpace (ZeroLevelSlice b) :=
  TopologicalSpace.induced ZeroLevelSlice.toSubtype inferInstance

private def zeroLevelSliceHomeomorph {M : Type u} [TopologicalSpace M] (b : M → ℝ) :
    ZeroLevelSlice b ≃ₜ {x : M // b x = 0} where
  toFun := ZeroLevelSlice.toSubtype
  invFun := ZeroLevelSlice.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private theorem riemannianEDist_prod_zero_mk
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)] (y₁ y₂ : N) :
    riemannianEDist (𝓘(ℝ, ℝ).prod J) ((0 : ℝ), y₁) ((0 : ℝ), y₂) = riemannianEDist J y₁ y₂ := by
  apply le_antisymm
  · refine le_riemannianEDist_of_forall_le_pathELength fun c h0 h1 hc ↦ ?_
    let cLift : ℝ → ℝ × N := fun u ↦ ((0 : ℝ), c u)
    have hcLift : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) 1 cLift (Icc 0 1) :=
      contMDiffOn_const.prodMk hc
    refine (riemannianEDist_le_pathELength (I := 𝓘(ℝ, ℝ).prod J) (x := ((0 : ℝ), y₁))
      (y := ((0 : ℝ), y₂)) hcLift (by simp [cLift, h0]) (by simp [cLift, h1])
      zero_le_one).trans_eq ?_
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hcu := (hc.contMDiffAt (Icc_mem_nhds hu.1 hu.2)).mdifferentiableAt one_ne_zero
    have hprod := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) u).prodMk
      hcu.hasMFDerivAt
    have hpair : tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (cLift u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) cLift u (1 : TangentSpace 𝓘(ℝ, ℝ) u)) =
        ((0 : TangentSpace 𝓘(ℝ, ℝ) (cLift u).1),
          mfderiv 𝓘(ℝ, ℝ) J c u (1 : TangentSpace 𝓘(ℝ, ℝ) u)) := by
      rw [tangentSpaceProdEquiv_apply, hprod.mfderiv]; rfl
    change ‖mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) cLift u (1 : TangentSpace 𝓘(ℝ, ℝ) u)‖ₑ =
      ‖mfderiv 𝓘(ℝ, ℝ) J c u (1 : TangentSpace 𝓘(ℝ, ℝ) u)‖ₑ
    rw [← ofReal_norm, ← ofReal_norm, norm_eq_sqrt_real_inner, inner_tangentSpace_prod, hpair,
      inner_zero_left, zero_add, ← norm_eq_sqrt_real_inner]
  · refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
    have hdist_le : riemannianEDist J y₁ y₂ ≤ pathELength J (Prod.snd ∘ γ) 0 1 :=
      riemannianEDist_le_pathELength (I := J) (x := y₁) (y := y₂)
        (contMDiff_snd.comp_contMDiffOn hγ) (by simp [h0]) (by simp [h1]) zero_le_one
    refine hdist_le.trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
    refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
    have hγu := (hγ.contMDiffAt (Icc_mem_nhds hu.1 hu.2)).mdifferentiableAt one_ne_zero
    have hsnd :=
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := J) (n := ∞)).mdifferentiable (by simp) (γ u)
    have hchain : mfderiv 𝓘(ℝ, ℝ) J (Prod.snd ∘ γ) u (1 : TangentSpace 𝓘(ℝ, ℝ) u) =
        (tangentSpaceProdEquiv (γ u)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) γ u (1 : TangentSpace 𝓘(ℝ, ℝ) u))).2 := by
      rw [mfderiv_comp_apply u hsnd hγu, mfderiv_snd, tangentSpaceProdEquiv_apply]; rfl
    set v := mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) γ u (1 : TangentSpace 𝓘(ℝ, ℝ) u)
    change ‖mfderiv 𝓘(ℝ, ℝ) J (Prod.snd ∘ γ) u (1 : TangentSpace 𝓘(ℝ, ℝ) u)‖ₑ ≤ ‖v‖ₑ
    rw [hchain, ← ofReal_norm (x := (tangentSpaceProdEquiv (γ u) v).2), ← ofReal_norm (x := v)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : ‖(tangentSpaceProdEquiv (γ u) v).2‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_tangentSpace_prod,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖(tangentSpaceProdEquiv (γ u) v).1‖]
    nlinarith [norm_nonneg (tangentSpaceProdEquiv (γ u) v).2, norm_nonneg v]

private theorem tendsto_of_cauchy_riemannianEDist_of_prod_complete
    {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [T2Space N] [ConnectedSpace N] [IsManifold (𝓡 n) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : N ↦ TangentSpace (𝓡 n) y)]
    (hcomp : ∀ p : ℝ × N, IsGeodesicallyCompleteAt (𝓘(ℝ, ℝ).prod (𝓡 n)) (ℝ × N) p)
    (u : ℕ → N) (hu : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m ≥ K, ∀ k ≥ K,
      riemannianEDist (𝓡 n) (u m) (u k) < ENNReal.ofReal ε) :
    ∃ y : N, Tendsto u atTop (𝓝 y) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡 n) (n := ∞) (F := EuclideanSpace ℝ (Fin n)) (V := fun y : N ↦ TangentSpace (𝓡 n) y)
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, ℝ).prod (𝓡 n)) (n := ∞) (F := ℝ × EuclideanSpace ℝ (Fin n))
    (V := fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p)
  let _ : LocallyCompactSpace (ℝ × N) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓘(ℝ, ℝ).prod (𝓡 n))
  let _ : MetricSpace (ℝ × N) := MetricSpace.ofRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 n)) (ℝ × N)
  obtain ⟨y₀⟩ := (inferInstance : ConnectedSpace N).toNonempty
  have hComplete : CompleteSpace (ℝ × N) :=
    (completeSpace_iff_isGeodesicallyCompleteAt (I := 𝓘(ℝ, ℝ).prod (𝓡 n))
      ((0 : ℝ), y₀)).mpr (hcomp ((0 : ℝ), y₀))
  have hCauchy : CauchySeq (fun k : ℕ ↦ ((0 : ℝ), u k)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨K, hK⟩ := hu ε hε
    refine ⟨K, fun m hm k hk ↦ ?_⟩
    have hed : edist ((0 : ℝ), u m) ((0 : ℝ), u k) < ENNReal.ofReal ε := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ).prod (𝓡 n)), riemannianEDist_prod_zero_mk]
      exact hK m hm k hk
    rw [edist_dist] at hed; exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hed
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨p.2, continuous_snd.continuousAt.tendsto.comp hp⟩

private theorem forall_isGeodesicallyCompleteAt_of_prod_complete
    {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [T2Space N] [ConnectedSpace N] [IsManifold (𝓡 n) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : N ↦ TangentSpace (𝓡 n) y)]
    (hcomp : ∀ p : ℝ × N, IsGeodesicallyCompleteAt (𝓘(ℝ, ℝ).prod (𝓡 n)) (ℝ × N) p) :
    ∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡 n) (n := ∞) (F := EuclideanSpace ℝ (Fin n)) (V := fun y : N ↦ TangentSpace (𝓡 n) y)
  let _ : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  let _ : MetricSpace N := MetricSpace.ofRiemannianMetric (𝓡 n) N
  have hCompleteN : CompleteSpace N := Metric.complete_of_cauchySeq_tendsto fun u hu ↦
    tendsto_of_cauchy_riemannianEDist_of_prod_complete hcomp u fun ε hε ↦ by
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨K, fun m hm k hk ↦ ?_⟩
      rw [← IsRiemannianManifold.out (I := 𝓡 n), edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (hK m hm k hk)
  exact fun y ↦ isGeodesicallyCompleteAt_of_completeSpace y

private theorem isCompleteVectorField_of_parallel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {X : (x : M) → TangentSpace I x}
    (hX_sm : CMDiff ∞ (T% X))
    (hX_par : ∀ (x : M) (v : TangentSpace I x), (leviCivitaConnection I M) X x v = 0) :
    IsCompleteVectorField X := by
  refine isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦ ?_
  let η : ℝ → M := maximalGeodesic I M x (X x)
  have hdom : geodesicInterval I M x (X x) = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.2 (hcomp x), preimage_univ]
  have hgeo_from := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) x (X x)
  have hgeo : IsGeodesicCurve I η := isGeodesicCurveOn_univ.mp (hdom ▸ hgeo_from.isGeodesicCurveOn)
  have hη_sm := hgeo.contMDiff_infty
  have hη_diff : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I η t := fun t ↦
    (hη_sm.mdifferentiable (by simp)) t
  have hη0 : η 0 = x := maximalGeodesic_zero x (X x)
  have hvel0 : curveVelocity I η 0 = X (η 0) := by
    have hcv : curveVelocity I η 0 = curveVelocityWithin I η (geodesicInterval I M x (X x)) 0 :=
      (curveVelocityWithin_of_mem_nhds
        (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).symm
    exact eq_of_heq ((hcv ▸ hgeo_from.velocity_heq).trans (by rw [hη0] : HEq (X (η 0)) (X x)).symm)
  have hvel_eq : ∀ t : ℝ, curveVelocity I η t = X (η t) := fun t ↦
    (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).eq_of_alongCurve_eq_zero
      isPreconnected_univ (fun r _ ↦ hη_diff r)
      (fun r _ ↦ differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := η)
        (hη_sm.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ r))
      (fun r _ ↦ differentiableAt_sectionCoord η (fun s ↦ X (η s))
        ((hX_sm.mdifferentiable (by simp) (η r)).comp r (hη_diff r))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (η r)))
      (fun r _ ↦ by rw [← acceleration_def]; exact (isGeodesicCurve_iff.mp hgeo).2 r)
      (fun r _ ↦ by
        rw [alongCurve_pullback (leviCivitaConnection I M) η X
          (hasMFDerivAt_curveVelocity (hη_diff r)) (hX_sm.mdifferentiable (by simp) (η r))]
        exact hX_par (η r) (curveVelocity I η r))
      (mem_univ 0) (mem_univ t) hvel0
  exact ⟨η, hη0, fun t ↦ by rw [← hvel_eq t]; exact hasMFDerivAt_curveVelocity (hη_diff t)⟩

private theorem exists_zeroLevelSlice_structure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {b : M → ℝ} (hb_sm : ContMDiff I 𝓘(ℝ) ∞ b) (hreg : IsRegularValue I 𝓘(ℝ) b 0) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (ι : N → M) (e0 : {x : M // b x = 0} ≃ N),
      (∀ y : N, ι y = (e0.symm y).val) ∧ ContMDiff (𝓡 n) I ∞ ι ∧
      (∀ y : N, (mfderiv (𝓡 n) I ι y).range = (mfderiv I 𝓘(ℝ) b (ι y)).ker) ∧
      (∀ (y : N) (w₁ w₂ : TangentSpace (𝓡 n) y),
        inner ℝ w₁ w₂ = inner ℝ (mfderiv (𝓡 n) I ι y w₁) (mfderiv (𝓡 n) I ι y w₂)) ∧
      (∀ f : M → N, ContMDiff I I ∞ (ι ∘ f) → ContMDiff I (𝓡 n) ∞ f) := by
  have hn : Module.finrank ℝ E - Module.finrank ℝ ℝ = n := by rw [hdim, Module.finrank_self]; omega
  let N₀ := {x : M // b x = 0}
  let cs₀ : ChartedSpace (Fin n → ℝ) N₀ :=
    regularLevelChartedSpace (fun x _ ↦ (hb_sm x).of_le (by simp)) hreg hn
  have him₀ : @IsManifold ℝ _ (Fin n → ℝ) _ _ (Fin n → ℝ) _ 𝓘(ℝ, Fin n → ℝ) ∞ N₀ _ cs₀ :=
    isManifold_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
  let L_euc : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let Φ_euc : (Fin n → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℝ), 𝓡 n⟯ EuclideanSpace ℝ (Fin n) := L_euc.toDiffeomorph
  let eWrap : ZeroLevelSlice b ≃ₜ N₀ := zeroLevelSliceHomeomorph b
  let csN₀ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N₀ :=
    let _ := cs₀
    Φ_euc.toHomeomorph.chartedSpaceComp N₀
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ZeroLevelSlice b) :=
    let _ := csN₀
    eWrap.pullbackChartedSpace
  have hManN : IsManifold (𝓡 n) ∞ (ZeroLevelSlice b) := by
    let _ := cs₀; have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    let _ := csN₀
    have _ : IsManifold (𝓡 n) ∞ N₀ := Φ_euc.isManifold_chartedSpaceComp N₀
    exact eWrap.pullback_isManifold (𝓡 n) ∞
  have hchart_lin : ∀ p : N₀, ∀ᶠ q in 𝓝 p,
      chartAt (EuclideanSpace ℝ (Fin n)) (eWrap.symm p) (eWrap.symm q) =
        L_euc (@chartAt (Fin n → ℝ) _ N₀ _ cs₀ p q) := fun p ↦ Eventually.of_forall fun q ↦ by
    let _ := cs₀
    let _ := csN₀
    rw [Homeomorph.pullbackChartedSpace_chartAt]
    simp only [Homeomorph.transOpenPartialHomeomorph_apply, eWrap.apply_symm_apply, csN₀,
      Homeomorph.chartAt_chartedSpaceComp]
    rfl
  let toSlice := let _ := cs₀; Homeomorph.toDiffeomorphOfChartAt eWrap.symm L_euc hchart_lin ∞
  let ι : ZeroLevelSlice b → M := fun y ↦ y.toSubtype.val
  have hι_eq : ι = (Subtype.val : N₀ → M) ∘ toSlice.symm := funext fun y ↦ by
    have hto : toSlice.toHomeomorph = eWrap.symm := by
      let _ := cs₀; exact eWrap.symm.toHomeomorph_toDiffeomorphOfChartAt L_euc hchart_lin ∞
    change y.toSubtype.val = (toSlice.toHomeomorph.symm y).val; rw [hto]; rfl
  have hι_sm : ContMDiff (𝓡 n) I ∞ ι := by
    let _ := cs₀; rw [hι_eq]
    exact (isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x)
      hreg hn).isImmersion.contMDiff.comp toSlice.symm.contMDiff
  have hι_inj : ∀ y : ZeroLevelSlice b, Function.Injective (mfderiv (𝓡 n) I ι y) := fun y ↦ by
    let _ := cs₀; have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    have hval := isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
    rw [hι_eq, mfderiv_comp y (hval.isImmersion.contMDiff.mdifferentiable (by simp) _)
      (toSlice.symm.contMDiff.mdifferentiable (by simp) y)]
    have heq := Diffeomorph.mfderivToContinuousLinearEquiv_coe (toSlice.symm) (by simp) (x := y)
    exact (hval.isImmersion.mfderiv_injective (by simp) _).comp
      (heq ▸ (toSlice.symm.mfderivToContinuousLinearEquiv (by simp) y).injective)
  have hι_range : ∀ y : ZeroLevelSlice b,
      (mfderiv (𝓡 n) I ι y).range = (mfderiv I 𝓘(ℝ) b (ι y)).ker := fun y ↦ by
    let _ := cs₀; have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    have hval := isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
    have hsurj : Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) toSlice.symm y) := by
      have heq := Diffeomorph.mfderivToContinuousLinearEquiv_coe (toSlice.symm) (by simp) (x := y)
      exact heq ▸ (toSlice.symm.mfderivToContinuousLinearEquiv (by simp) y).surjective
    rw [hι_eq]
    have hcd := mfderiv_comp y (hval.isImmersion.contMDiff.mdifferentiable (by simp) _)
      (toSlice.symm.contMDiff.mdifferentiable (by simp) y)
    have hrng : (mfderiv (𝓡 n) I ((Subtype.val : N₀ → M) ∘ toSlice.symm) y).range =
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (Subtype.val : N₀ → M) (toSlice.symm y)).range := by
      ext v; rw [LinearMap.mem_range, LinearMap.mem_range, hcd]
      refine ⟨fun ⟨w, hw⟩ ↦ ⟨_, hw⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      obtain ⟨w, rfl⟩ := hsurj u; exact ⟨w, hu⟩
    rw [hrng]
    exact range_mfderiv_coe_regularLevel (fun x _ ↦ (hb_sm x).of_le (by simp)) hreg hn _
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let gN := gM.pullback ι (by simpa using hι_sm) hι_inj
  let _ : RiemannianBundle (fun y : ZeroLevelSlice b ↦ TangentSpace (𝓡 n) y) :=
    ⟨gN.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : ZeroLevelSlice b ↦ TangentSpace (𝓡 n) y) :=
    Bundle.instIsContMDiffRiemannianBundle gN
  have hinner_N : ∀ (y : ZeroLevelSlice b) (w₁ w₂ : TangentSpace (𝓡 n) y),
      inner ℝ w₁ w₂ = inner ℝ (mfderiv (𝓡 n) I ι y w₁) (mfderiv (𝓡 n) I ι y w₂) := fun y w₁ w₂ ↦ by
    rw [ContMDiffRiemannianMetric.inner_riemannianBundle gN,
      ContMDiffRiemannianMetric.pullback_inner,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl
  have hlift : ∀ f : M → ZeroLevelSlice b, ContMDiff I I ∞ (ι ∘ f) → ContMDiff I (𝓡 n) ∞ f := by
    intro f hf; let _ := cs₀; have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    have hval := isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
    have hf0 : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ (toSlice.symm ∘ f) := by
      rw [hval.contMDiff_iff_comp]; exact (show (Subtype.val : N₀ → M) ∘ (toSlice.symm ∘ f) =
        ι ∘ f by rw [hι_eq]; rfl) ▸ hf
    exact (funext fun x ↦ by simp : f = toSlice ∘ (toSlice.symm ∘ f)) ▸ toSlice.contMDiff.comp hf0
  exact ⟨ZeroLevelSlice b, inferInstance, inferInstance, eWrap.isEmbedding.t2Space, hManN,
    inferInstance, inferInstance, ι, eWrap.symm.toEquiv, fun _ ↦ rfl, hι_sm, hι_range, hinner_N,
    hlift⟩

end ProductSliceHelpers

section IsometricSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem isometric_splitting_of_parallel_unit_gradient_no_ricci
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {b : M → ℝ} (hb_sm : ContMDiff I 𝓘(ℝ) ∞ b)
    (hb_norm : ∀ x : M, ‖mgradient I b x‖ = 1)
    (hb_par : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M) (mgradient I b) x v = 0) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M),
      (∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y) ∧
      ∀ (t : ℝ) (y : N), b (Φ (t, y)) = -t := by
  classical
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsContMDiffRiemannianBundle I ((∞ : ℕ∞ω) + 1) E (fun x : M ↦ TangentSpace I x) := by
    simpa using (inferInstance : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
  let X : (x : M) → TangentSpace I x := fun x ↦ -mgradient I b x
  have hX_sm : CMDiff ∞ (T% X) := contMDiff_neg_mgradient (n := ∞) (by simpa using hb_sm)
  have hX_c1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    hX_sm.of_le (by simp)
  have hX_par : ∀ (x : M) (v : TangentSpace I x), (leviCivitaConnection I M) X x v = 0 := by
    intro x v
    have hgrad_sm : CMDiff ∞ (T% (mgradient I b)) :=
      contMDiff_mgradient (n := ∞) (by simpa using hb_sm)
    have hneg : (leviCivitaConnection I M) X x = -((leviCivitaConnection I M) (mgradient I b) x) :=
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := univ)).neg
        (hgrad_sm.mdifferentiable (by simp) x) (mem_univ x)
    rw [hneg, neg_apply, hb_par x v, neg_zero]
  have hX_norm : ∀ x : M, ‖X x‖ = 1 := fun x ↦ by simp only [X, norm_neg, hb_norm x]
  have hX_db : ∀ x : M, mvfderiv I b x (X x) = -1 := fun x ↦ by
    rw [← inner_mgradient (I := I) (f := b) (X x)]
    simp only [X, inner_neg_right, real_inner_self_eq_norm_sq, hb_norm x, one_pow]
  have hX_kill : IsKillingField I X := by
    rw [(isMetricCompatible_leviCivitaConnection (I := I) (M := M)).isKillingField_iff
      (torsion_leviCivitaConnection_eq_zero I)]
    exact ⟨hX_sm, fun x u v ↦ by
      rw [hX_par x u, hX_par x v, inner_zero_left, inner_zero_right, neg_zero]⟩
  have hX_comp : IsCompleteVectorField X := isCompleteVectorField_of_parallel hcomp hX_sm hX_par
  let ψ : Flow ℝ M := globalFlow X hX_c1 hX_comp
  have hψ_b : ∀ (t : ℝ) (x : M), b (ψ t x) = b x - t := by
    have hnn : ∀ (t : ℝ), 0 ≤ t → ∀ x : M, b (ψ t x) = b x - t := fun t ht x ↦
      apply_globalFlow_eq_sub hX_c1 hX_comp hb_sm.continuous isOpen_univ
        (fun y _ ↦ hX_db y) (fun _ _ _ ↦ mem_univ _) ht (le_refl _) (le_refl _)
    intro t x; rcases le_total 0 t with ht | ht
    · exact hnn t ht x
    · have h1 := hnn (-t) (neg_nonneg.mpr ht) (ψ t x)
      rw [← ψ.map_add, neg_add_cancel, Flow.map_zero_apply] at h1; linarith
  have hreg : IsRegularValue I 𝓘(ℝ) b 0 := by
    rw [isRegularValue_iff]; intro x _; rw [isRegularPoint_iff_mvfderiv_ne_zero]; intro h0
    have h1 := hX_db x; rw [h0, zero_apply] at h1; norm_num at h1
  obtain ⟨N, _, _, hT2N, hManN, _, _, ι, e0, hι_val, hι_sm, hι_range, hinner_N, hlift⟩ :=
    exists_zeroLevelSlice_structure hdim hb_sm hreg
  have hι_e0 : ∀ p : {x : M // b x = 0}, ι (e0 p) = p.val := fun p ↦ by
    rw [hι_val, Equiv.symm_apply_apply]
  have hb_ι : ∀ y : N, b (ι y) = 0 := fun y ↦ by rw [hι_val]; exact (e0.symm y).property
  have hι_inj_val : ∀ {y₁ y₂ : N}, ι y₁ = ι y₂ → y₁ = y₂ := fun h ↦
    e0.symm.injective (Subtype.ext (by rwa [← hι_val, ← hι_val]))
  let proj : M → N := fun x ↦ e0 ⟨ψ (b x) x, by rw [hψ_b, sub_self]⟩
  have hproj_sm : ContMDiff I (𝓡 n) ∞ proj := hlift proj <| by
    rw [show ι ∘ proj = fun x ↦ ψ (b x) x from funext fun x ↦ hι_e0 _]
    exact (contMDiff_globalFlow_uncurry (n := (⊤ : ℕ∞)) hX_comp le_top hX_sm).comp
      (hb_sm.prodMk contMDiff_id)
  have hConnN : ConnectedSpace N := by
    have hsurj : Function.Surjective proj := fun y ↦ ⟨ι y, hι_inj_val <| by
      rw [hι_e0]; change ψ (b (ι y)) (ι y) = ι y; rw [hb_ι y, Flow.map_zero_apply]⟩
    exact { toPreconnectedSpace := ⟨by
              rw [← hsurj.range_eq, ← image_univ]
              exact isPreconnected_univ.image proj hproj_sm.continuous.continuousOn⟩
            toNonempty := ⟨proj (Classical.arbitrary M)⟩ }
  let Φ_toFun : ℝ × N → M := fun p ↦ ψ p.1 (ι p.2)
  let Φ_invFun : M → ℝ × N := fun x ↦ (-b x, proj x)
  have hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) I ∞ Φ_toFun :=
    (contMDiff_globalFlow_uncurry (n := (⊤ : ℕ∞)) hX_comp le_top hX_sm).comp
      (contMDiff_fst.prodMk (hι_sm.comp contMDiff_snd))
  have hΦ_d_fst : ∀ (t : ℝ) (y : N) (s : TangentSpace 𝓘(ℝ, ℝ) t),
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ_toFun (t, y)
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (t, y)).symm (s, 0)) =
        (NormedSpace.fromTangentSpace t s) • X (ψ t (ι y)) := fun t y s ↦ by
    let f₁ : ℝ → ℝ × N := fun r ↦ (r, y)
    have hf₁ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) f₁ t
        ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] TangentSpace (𝓡 n) y)) :=
      (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const y t)
    have hf₁_eq : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) f₁ t s =
        (tangentSpaceProdEquiv (t, y)).symm (s, 0) := by
      rw [hf₁.mfderiv, tangentSpaceProdEquiv_symm_apply]; rfl
    rw [← hf₁_eq, ← mfderiv_comp_apply t (hΦ_sm.mdifferentiable (by simp) (t, y))
      hf₁.mdifferentiableAt]
    change mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ ψ r (ι y)) t s = _
    rw [(isMIntegralCurve_globalFlow hX_c1 hX_comp (ι y) t).mfderiv]; rfl
  have hΦ_d_snd : ∀ (t : ℝ) (y : N) (w : TangentSpace (𝓡 n) y),
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ_toFun (t, y)
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (t, y)).symm (0, w)) =
        mfderiv I I (ψ t) (ι y) (mfderiv (𝓡 n) I ι y w) := fun t y w ↦ by
    let f₂ : N → ℝ × N := fun z ↦ (t, z)
    have hf₂ : HasMFDerivAt (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) f₂ y
        ((0 : TangentSpace (𝓡 n) y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t).prod
          (ContinuousLinearMap.id ℝ _)) := (hasMFDerivAt_const t y).prodMk (hasMFDerivAt_id y)
    have hf₂_eq : mfderiv (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) f₂ y w =
        (tangentSpaceProdEquiv (t, y)).symm (0, w) := by
      rw [hf₂.mfderiv, tangentSpaceProdEquiv_symm_apply]; rfl
    rw [← hf₂_eq, ← mfderiv_comp_apply y (hΦ_sm.mdifferentiable (by simp) (t, y))
      hf₂.mdifferentiableAt]
    exact mfderiv_comp_apply y ((contMDiff_globalFlow_apply (n := (⊤ : ℕ∞)) hX_comp le_top
      hX_sm t).mdifferentiable (by simp) (ι y)) (hι_sm.mdifferentiable (by simp) y) w
  have hflow_inner : ∀ (t : ℝ) (p : M) (v₁ v₂ : TangentSpace I p),
      inner ℝ (mfderiv I I (ψ t) p v₁) (mfderiv I I (ψ t) p v₂) = inner ℝ v₁ v₂ :=
    fun t p v₁ v₂ ↦ by
      rw [show ψ t = flowOf X t from (congrFun (flowOf_eq_globalFlow hX_c1 hX_comp) t).symm]
      exact hX_kill.inner_mfderiv_flowOf (hX_comp.mem_flowDomain t p) v₁ v₂
  have horth : ∀ (t : ℝ) (y : N) (w : TangentSpace (𝓡 n) y),
      inner ℝ (X (ψ t (ι y))) (mfderiv I I (ψ t) (ι y) (mfderiv (𝓡 n) I ι y w)) = 0 :=
    fun t y w ↦ by
      rw [← mfderiv_globalFlow_apply_self hX_c1 hX_comp t (ι y),
        hflow_inner t (ι y) (X (ι y)) (mfderiv (𝓡 n) I ι y w)]
      simp only [X, inner_neg_left, inner_mgradient]
      have hmem : mfderiv (𝓡 n) I ι y w ∈ (mfderiv I 𝓘(ℝ) b (ι y)).ker := by
        rw [← hι_range y]; exact ⟨w, rfl⟩
      have hker : mfderiv I 𝓘(ℝ) b (ι y) (mfderiv (𝓡 n) I ι y w) = 0 := LinearMap.mem_ker.mp hmem
      change -mfderiv I 𝓘(ℝ) b (ι y) (mfderiv (𝓡 n) I ι y w) = 0; rw [hker, neg_zero]
  let Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M :=
    { toFun := Φ_toFun
      invFun := Φ_invFun
      left_inv := fun ⟨t, y⟩ ↦ Prod.ext
        (by change -b (ψ t (ι y)) = t; rw [hψ_b, hb_ι y, zero_sub, neg_neg])
        (hι_inj_val <| by
          change ι (proj (ψ t (ι y))) = ι y; rw [hι_e0]
          change ψ (b (ψ t (ι y))) (ψ t (ι y)) = ι y
          rw [hψ_b, hb_ι y, zero_sub, ← ψ.map_add, neg_add_cancel, Flow.map_zero_apply])
      right_inv := fun x ↦ by
        change ψ (-b x) (ι (proj x)) = x; rw [hι_e0]
        change ψ (-b x) (ψ (b x) x) = x; rw [← ψ.map_add, neg_add_cancel, Flow.map_zero_apply]
      contMDiff_toFun := hΦ_sm
      contMDiff_invFun := hb_sm.neg.prodMk hproj_sm
      inner_mfderiv' := fun ⟨t, y⟩ v₁ v₂ ↦ by
        set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (t, y)
        have hv₁ : v₁ = e.symm ((e v₁).1, 0) + e.symm (0, (e v₁).2) := by
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, ContinuousLinearEquiv.symm_apply_apply]
        have hv₂ : v₂ = e.symm ((e v₂).1, 0) + e.symm (0, (e v₂).2) := by
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, ContinuousLinearEquiv.symm_apply_apply]
        change inner ℝ (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ_toFun (t, y) v₁)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ_toFun (t, y) v₂) = inner ℝ v₁ v₂
        rw [hv₁, hv₂, map_add, map_add, hΦ_d_fst, hΦ_d_snd, hΦ_d_fst, hΦ_d_snd,
          inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hX_norm, one_pow, mul_one,
          real_inner_smul_left, horth t y, mul_zero, real_inner_smul_right,
          real_inner_comm (X (ψ t (ι y))), horth t y, mul_zero, hflow_inner t (ι y), ← hinner_N y,
          add_zero, zero_add, ← hv₁, ← hv₂, inner_tangentSpace_prod]
        congr 1; simp only [inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial,
          mul_comm]; rfl }
  exact ⟨N, inferInstance, inferInstance, hT2N, hConnN, hManN, inferInstance, inferInstance, Φ,
    forall_isGeodesicallyCompleteAt_of_prod_complete
      (Φ.forall_isGeodesicallyCompleteAt_iff.mpr hcomp),
    fun t y ↦ by change b (ψ t (ι y)) = -t; rw [hψ_b, hb_ι y, zero_sub]⟩

/-- **Curvature-free isometric splitting from a vanishing Hessian**:
on a complete, connected, Hausdorff, smooth, boundaryless $(n + 1)$-dimensional Riemannian
manifold $(M, g)$ (with **no curvature assumption**), if $\varphi : M \to \mathbb{R}$ is smooth,
non-constant, and satisfies $\mathrm{Hess}\,\varphi \equiv 0$, then $(M, g)$ splits smoothly and
isometrically as $\mathbb{R} \times N$ for a complete, connected, smooth $n$-dimensional
Riemannian manifold $N$, such that $\varphi(\Phi(t, y)) = a t + b$ for some $a \neq 0$ and
$b \in \mathbb{R}$. -/
theorem isometric_splitting_of_hessian_eq_zero
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {φ : M → ℝ} (hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_nc : ∃ x y : M, φ x ≠ φ y)
    (hφ_hess : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = 0) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M),
      (∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y) ∧
      ∃ a b : ℝ, a ≠ 0 ∧ ∀ (t : ℝ) (y : N), φ (Φ (t, y)) = a * t + b := by
  obtain ⟨x₀⟩ := (inferInstance : ConnectedSpace M).toNonempty
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_norm_mgradient_of_hessian_eq_zero
    (hφ_sm.of_le (by simp)) hφ_nc hφ_hess
  let b : M → ℝ := (-c⁻¹) • (φ + fun _ ↦ -φ x₀)
  have hshift_sm : ContMDiff I 𝓘(ℝ) ∞ (φ + fun _ ↦ -φ x₀) := hφ_sm.add contMDiff_const
  have hb_sm : ContMDiff I 𝓘(ℝ) ∞ b := contMDiff_const.mul hshift_sm
  have hb_norm : ∀ x : M, ‖mgradient I b x‖ = 1 := fun x ↦ by
    have hgrad : mgradient I b x = (-c⁻¹) • mgradient I φ x := by
      dsimp only [b]
      rw [mgradient_smul, Pi.smul_apply,
        mgradient_add (hφ_sm.mdifferentiable (by simp)) mdifferentiable_const,
        Pi.add_apply, mgradient_const, Pi.zero_apply, add_zero]
    rw [hgrad, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hc_pos), hc x,
      inv_mul_cancel₀ hc_pos.ne']
  have hb_hess : ∀ (x : M) (u v : TangentSpace I x), hessian I b x u v = 0 := fun x u v ↦ by
    dsimp only [b]
    rw [hessian_smul I (-c⁻¹) (hshift_sm.of_le (by simp)),
      hessian_add I (hφ_sm.of_le (by simp)) contMDiff_const, hφ_hess, hessian_const, add_zero,
      mul_zero]
  have hb_par : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M) (mgradient I b) x v = 0 := fun x v ↦
    leviCivitaConnection_mgradient_eq_zero_of_hessian_eq_zero x v (hb_hess x v)
  obtain ⟨N, _, _, hT2N, hConnN, hManN, _, _, Φ, hcomp_N, hb_Φ⟩ :=
    isometric_splitting_of_parallel_unit_gradient_no_ricci hdim hcomp hb_sm hb_norm hb_par
  refine ⟨N, inferInstance, inferInstance, hT2N, hConnN, hManN, inferInstance, inferInstance,
    Φ, hcomp_N, c, φ x₀, hc_pos.ne', fun t y ↦ ?_⟩
  have hbt : (-c⁻¹) * (φ (Φ (t, y)) + -φ x₀) = -t := hb_Φ t y
  have hmul := congrArg (fun r : ℝ ↦ (-c) * r) hbt
  field_simp [hc_pos.ne'] at hmul; linarith

end IsometricSplitting

section ReverseAndEquivalence

private def constRealField (a : ℝ) (r : ℝ) : TangentSpace 𝓘(ℝ, ℝ) r :=
  (tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm a

private theorem mdifferentiableAt_constRealField (a r : ℝ) :
    MDiffAt (T% (constRealField a)) r :=
  mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const a)

private theorem leviCivitaConnection_constRealField (a r : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) r) :
    (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) (constRealField a) r v = 0 := by
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) r).injective
  have hv : v = (tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm (tangentSpaceCastModel 𝓘(ℝ, ℝ) r v) :=
    ((tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm_apply_apply v).symm
  have hV : (constRealField a : ∀ t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t) = fun _ ↦ a := rfl
  rw [hv, hV, leviCivitaConnection_eq_fderiv_model_space (V := fun _ : ℝ ↦ (a : ℝ))
    (differentiableAt_const a), fderiv_const_apply, zero_apply, map_zero]

private theorem leviCivitaConnection_prod_constRealField_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    (a : ℝ) (p : ℝ × N) (v : TangentSpace (𝓘(ℝ, ℝ).prod J) p) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × N))
      (prodVectorField (constRealField a) (0 : (y : N) → TangentSpace J y)) p v = 0 := by
  have hZ : MDiffAt (T% (0 : (y : N) → TangentSpace J y)) p.2 :=
    (contMDiff_zeroSection ℝ (TangentSpace J) (n := 1)).mdifferentiable one_ne_zero p.2
  apply (tangentSpaceProdEquiv p).injective
  rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      (mdifferentiableAt_constRealField a p.1) hZ v, leviCivitaConnection_constRealField, map_zero]
  have hzero := ((leviCivitaConnection J N).isCovariantDerivativeOn (s := univ)).zero (mem_univ p.2)
  change (0, (leviCivitaConnection J N) 0 p.2 (tangentSpaceProdEquiv p v).2) = (0, 0)
  rw [hzero, zero_apply]

private theorem mgradient_affine_fst
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (a b : ℝ) (p : ℝ × N) :
    mgradient (𝓘(ℝ, ℝ).prod J) (fun q : ℝ × N ↦ a * q.1 + b) p =
      prodVectorField (constRealField a) (0 : (y : N) → TangentSpace J y) p := by
  apply ext_inner_right ℝ; intro v
  rw [inner_mgradient, inner_tangentSpace_prod, tangentSpaceProdEquiv_prodVectorField,
    Pi.zero_apply, inner_zero_left, add_zero]
  have hd_lin : HasDerivAt (fun r : ℝ ↦ a * r + b) a p.1 := by
    simpa [mul_one] using ((hasDerivAt_id p.1).const_mul a).add_const b
  have hfst : mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) Prod.fst p v =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) p v).1 := by
    rw [mfderiv_fst, tangentSpaceProdEquiv_apply]; rfl
  change mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ((fun r : ℝ ↦ a * r + b) ∘ Prod.fst) p v = _
  rw [mfderiv_comp_apply p hd_lin.differentiableAt.mdifferentiableAt
    ((contMDiff_fst (n := ∞)).mdifferentiable (by simp) p), hfst]
  change mvfderiv 𝓘(ℝ, ℝ) (fun r : ℝ ↦ a * r + b) p.1 (tangentSpaceProdEquiv p v).1 = _
  rw [mvfderiv_eq_fderiv, hd_lin.hasFDerivAt.fderiv]
  simp only [constRealField, inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial]
  change (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1 (tangentSpaceProdEquiv p v).1) * a =
    (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1 (tangentSpaceProdEquiv p v).1) *
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1 ((tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1).symm a))
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- **Reverse direction $(1) \Rightarrow (2)$**: if a smooth Riemannian isometry
$\Phi : \mathbb{R} \times N \xrightarrow{\sim} M$ satisfies $\varphi(\Phi(t, y)) = a t + b$, then
$\mathrm{Hess}\,\varphi \equiv 0$ everywhere on $M$. -/
theorem hessian_eq_zero_of_prod_isometry_affine
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod J) I (ℝ × N) M)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) {a b : ℝ}
    (haff : ∀ (t : ℝ) (y : N), φ (Φ (t, y)) = a * t + b)
    (x : M) (u v : TangentSpace I x) :
    hessian I φ x u v = 0 := by
  have hcomp : φ ∘ Φ = fun q : ℝ × N ↦ a * q.1 + b := funext fun ⟨t, y⟩ ↦ haff t y
  suffices h : ∀ (p : ℝ × N) (u' v' : TangentSpace I (Φ p)), hessian I φ (Φ p) u' v' = 0 by
    have hx := Φ.apply_symm_apply x; generalize hp : Φ.symm x = p at hx; subst hx; exact h p u v
  intro p u' v'
  obtain ⟨u₀, rfl⟩ := Φ.isLocalRiemannianIsometry.mfderiv_surjective p u'
  obtain ⟨v₀, rfl⟩ := Φ.isLocalRiemannianIsometry.mfderiv_surjective p v'
  rw [← Φ.isLocalRiemannianIsometry.hessian_comp (hφ (Φ p)) u₀ v₀,
    ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, hcomp,
    show mgradient (𝓘(ℝ, ℝ).prod J) (fun q : ℝ × N ↦ a * q.1 + b) =
      prodVectorField (constRealField a) (0 : (y : N) → TangentSpace J y)
      from funext (mgradient_affine_fst a b),
    leviCivitaConnection_prod_constRealField_zero, inner_zero_left]

/-- **Implication $(2) \Rightarrow (3)$**: if a $C^2$ function $\varphi$ has vanishing Hessian
everywhere on $(M, g)$, then $\varphi$ is affine along every all-time geodesic
$\gamma : \mathbb{R} \to M$. -/
theorem affine_along_geodesic_of_hessian_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = 0)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    φ (γ t) = φ (γ 0) + t * (φ (γ 1) - φ (γ 0)) := by
  have hcomp_sm : ContDiff ℝ (1 + 1 : ℕ∞ω) (φ ∘ γ) := by
    rw [one_add_one_eq_two, ← contMDiff_iff_contDiff]
    exact hφ.comp (contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn)
  have hd2 : ∀ s : ℝ, deriv (deriv (φ ∘ γ)) s = 0 := fun s ↦ by
    rw [deriv_deriv_comp_geodesic hγ (fun r ↦ hφ (γ r)) s, hH]
  have hd_diff : Differentiable ℝ (deriv (φ ∘ γ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hcomp_sm).2.2.differentiable one_ne_zero
  have hd_const : ∀ s : ℝ, deriv (φ ∘ γ) s = deriv (φ ∘ γ) 0 := fun s ↦
    is_const_of_deriv_eq_zero hd_diff hd2 s 0
  set m := deriv (φ ∘ γ) 0
  have hcomp_diff : Differentiable ℝ (φ ∘ γ) :=
    hcomp_sm.differentiable (by rw [one_add_one_eq_two]; norm_num)
  have hlin : ∀ s : ℝ, φ (γ s) = φ (γ 0) + m * s := fun s ↦ by
    have hder : ∀ r : ℝ, deriv (fun u : ℝ ↦ φ (γ u) - m * u) r = 0 := fun r ↦ by
      have h2 : HasDerivAt (fun u : ℝ ↦ m * u) m r := by
        simpa [mul_one] using (hasDerivAt_id r).const_mul m
      exact ((hcomp_diff r).hasDerivAt.sub h2).deriv.trans (by rw [hd_const r, sub_self])
    have heq := is_const_of_deriv_eq_zero (hcomp_diff.sub (differentiable_id.const_mul m)) hder s 0
    change φ (γ s) - m * s = φ (γ 0) - m * 0 at heq; linarith
  have hm : m = φ (γ 1) - φ (γ 0) := by linarith [hlin 1]
  rw [hlin t, hm]; ring

private theorem hessian_eq_of_eq_heq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {φ : M → ℝ} {x y : M} (hxy : x = y) {u : TangentSpace I x} {v : TangentSpace I y}
    (huv : HEq u v) : hessian I φ x u u = hessian I φ y v v := by subst hxy; cases huv; rfl

/-- **Implication $(3) \Rightarrow (2)$** for $C^2$ functions on a geodesically complete manifold:
if $\varphi$ is affine along every all-time geodesic, then $\mathrm{Hess}\,\varphi \equiv 0$.
(In the informal theory, the Alexandrov–Weyl bootstrap removes the $C^2$ assumption.) -/
theorem hessian_eq_zero_of_affine_along_geodesics
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (haff : ∀ {γ : ℝ → M}, IsGeodesicCurve I γ →
      ∀ t : ℝ, φ (γ t) = φ (γ 0) + t * (φ (γ 1) - φ (γ 0)))
    (x : M) (u v : TangentSpace I x) :
    hessian I φ x u v = 0 := by
  have hdiag : ∀ w : TangentSpace I x, hessian I φ x w w = 0 := fun w ↦ by
    let γ : ℝ → M := maximalGeodesic I M x w
    have hdom : geodesicInterval I M x w = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.2 (hcomp x), preimage_univ]
    have hgeo_from := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) x w
    have hgeo : IsGeodesicCurve I γ :=
      isGeodesicCurveOn_univ.mp (hdom ▸ hgeo_from.isGeodesicCurveOn)
    have hcv : curveVelocity I γ 0 = curveVelocityWithin I γ (geodesicInterval I M x w) 0 :=
      (curveVelocityWithin_of_mem_nhds
        (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).symm
    have hvel0 : HEq (curveVelocity I γ 0) w := hcv ▸ hgeo_from.velocity_heq
    have hfun : φ ∘ γ = fun t : ℝ ↦ φ (γ 0) + t * (φ (γ 1) - φ (γ 0)) := funext (haff hgeo)
    have hd1 : deriv (φ ∘ γ) = fun _ : ℝ ↦ φ (γ 1) - φ (γ 0) := funext fun t ↦ by
      rw [hfun]; simp
    have hsec := deriv_deriv_comp_geodesic hgeo (fun r ↦ hφ (γ r)) 0
    rw [hd1, deriv_const, hessian_eq_of_eq_heq (maximalGeodesic_zero x w) hvel0] at hsec
    exact hsec.symm
  have hsum := hdiag (u + v)
  rw [hessian_add_left, hessian_add_right, hessian_add_right, hdiag u, hdiag v,
    hessian_symm x (hφ x) v u] at hsum
  linarith

/-- **Automatic smoothness of geodesically affine functions**: on a geodesically complete,
Hausdorff, smooth, boundaryless Riemannian manifold `(M, g)`, any function `φ : M → ℝ` (with no
prior continuity or regularity assumption) that is affine along every all-time geodesic is `C^∞`.

The proof constructs an iterated geodesic simplex `Ψ : (Fin d → ℝ) → M` near any basepoint `x` via
the smooth local inverse of `(p, v) ↦ (p, exp_p v)` at `0_x`: `Ψ` is a `C^∞` local diffeomorphism
at `0`, while repeated geodesic affinity makes `φ ∘ Ψ` a multilinear polynomial near `0`. -/
theorem contMDiff_of_affine_along_geodesics
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {φ : M → ℝ}
    (haff : ∀ {γ : ℝ → M}, IsGeodesicCurve I γ →
      ∀ t : ℝ, φ (γ t) = φ (γ 0) + t * (φ (γ 1) - φ (γ 0))) :
    ContMDiff I 𝓘(ℝ) ∞ φ := by
  intro x
  let d : ℕ := Module.finrank ℝ E
  let F : TangentBundle I M → M × M := fun z ↦ (z.proj, riemannianExp I M z.proj z.snd)
  have hF : IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ F (zeroSection E (TangentSpace I) x) :=
    isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection (I := I) (M := M) x
  let invF := hF.localInverse
  have hFx : F (zeroSection E (TangentSpace I) x) = (x, x) := by
    simp [F, zeroSection, riemannianExp_zero]
  have hxx_src : (x, x) ∈ invF.source := by
    simpa only [hFx] using hF.localInverse_mem_source
  have hsrc_nhds : invF.source ∈ 𝓝 (x, x) := invF.open_source.mem_nhds hxx_src
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hsrc_nhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := hsrc_nhds
  obtain ⟨V₁, hV₁U, hV₁_open, hxV₁⟩ := mem_nhds_iff.1 hU₁
  obtain ⟨V₂, hV₂U, hV₂_open, hxV₂⟩ := mem_nhds_iff.1 hU₂
  let U : Set M := V₁ ∩ V₂
  have hU_open : IsOpen U := hV₁_open.inter hV₂_open
  have hxU : x ∈ U := ⟨hxV₁, hxV₂⟩
  have hUU : U ×ˢ U ⊆ invF.source := fun ⟨p, q⟩ ⟨hp, hq⟩ ↦ hU₁₂ ⟨hV₁U hp.1, hV₂U hq.2⟩
  have hexp_sm : ContMDiff I.tangent I ∞
      (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd) := by
    have huniv : {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj} = Set.univ :=
      Set.eq_univ_iff_forall.2 fun z ↦ by
        change z.snd ∈ expDomain I M z.proj
        rw [expDomain_eq_univ_iff.2 (hcomp z.proj)]; trivial
    exact contMDiffOn_univ.1 (huniv ▸ contMDiffOn_riemannianExp_tangentBundle)
  let G : M → M → ℝ → M :=
    fun p q s ↦ riemannianExp I M (invF (p, q)).proj (s • (invF (p, q)).snd)
  have hG_sm (q : M) (hq : q ∈ U) :
      ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ (fun ps : M × ℝ ↦ G ps.1 q ps.2) (U ×ˢ Set.univ) := by
    have hpair : ContMDiffOn (I.prod 𝓘(ℝ)) (I.prod I) ∞
        (fun ps : M × ℝ ↦ (ps.1, q)) (U ×ˢ Set.univ) :=
      contMDiffOn_fst.prodMk contMDiffOn_const
    have hinv_comp : ContMDiffOn (I.prod 𝓘(ℝ)) I.tangent ∞
        (fun ps : M × ℝ ↦ invF (ps.1, q)) (U ×ˢ Set.univ) :=
      invF.contMDiffOn_toFun.comp hpair fun ps hps ↦ hUU ⟨hps.1, hq⟩
    exact hexp_sm.comp_contMDiffOn (contMDiffOn_snd.smul_totalSpace hinv_comp)
  have hG_zero {p q : M} (hp : p ∈ U) (hq : q ∈ U) : G p q 0 = p := by
    have hright : F (invF (p, q)) = (p, q) := hF.localInverse_right_inv (hUU ⟨hp, hq⟩)
    have hproj : (invF (p, q)).proj = p := congrArg Prod.fst hright
    simp only [G, zero_smul, riemannianExp_zero, hproj]
  have hG_aff {p q : M} (hp : p ∈ U) (hq : q ∈ U) (s : ℝ) :
      φ (G p q s) = (1 - s) * φ p + s * φ q := by
    have hright : F (invF (p, q)) = (p, q) := hF.localInverse_right_inv (hUU ⟨hp, hq⟩)
    have hexp1 : riemannianExp I M (invF (p, q)).proj (invF (p, q)).snd = q :=
      congrArg Prod.snd hright
    let z := invF (p, q)
    let γ : ℝ → M := maximalGeodesic I M z.proj z.snd
    have hdom : geodesicInterval I M z.proj z.snd = Set.univ := by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.2 (hcomp z.proj),
        Set.preimage_univ]
    have hgeo : IsGeodesicCurve I γ :=
      isGeodesicCurveOn_univ.mp (hdom ▸
          (isGeodesicCurveOnFrom_maximalGeodesic z.proj z.snd).isGeodesicCurveOn)
    have hγ_eq (r : ℝ) : G p q r = γ r := by
      dsimp only [G, γ, z]
      have h1_mem : (1 : ℝ) ∈ geodesicInterval I M z.proj (r • z.snd) := by
        rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.2 (hcomp z.proj)]
        trivial
      rw [riemannianExp_def, maximalGeodesic_smul h1_mem, mul_one]
    have hγ0 : γ 0 = p := by rw [← hγ_eq 0, hG_zero hp hq]
    have hγ1 : γ 1 = q := by
      rw [← hγ_eq 1]; dsimp only [G, z]; rw [one_smul]; exact hexp1
    have hlin := haff hgeo s
    rw [← hγ_eq s, hγ0, hγ1] at hlin
    linarith
  have hfin_Tx : Module.finrank ℝ (TangentSpace I x) = d := rfl
  let b : Module.Basis (Fin d) ℝ (TangentSpace I x) :=
    (Module.finBasis ℝ (TangentSpace I x)).reindex (finCongr hfin_Tx)
  have hcont_line (j : Fin d) :
      Continuous (fun s : ℝ ↦ (⟨x, s • b j⟩ : TangentBundle I M)) :=
    (contMDiff_id.smul_totalSpace (contMDiff_const (c := (⟨x, b j⟩ : TangentBundle I M))) :
      ContMDiff 𝓘(ℝ) I.tangent 1 _).continuous
  have hcont_exp (j : Fin d) : Continuous (fun s : ℝ ↦ riemannianExp I M x (s • b j)) :=
    hexp_sm.continuous.comp (hcont_line j)
  have hnhds_j (j : Fin d) :
      ∀ᶠ s in 𝓝 (0 : ℝ), (⟨x, s • b j⟩ : TangentBundle I M) ∈ invF.target ∧
        riemannianExp I M x (s • b j) ∈ U := by
    have h1 : (⟨x, (0 : ℝ) • b j⟩ : TangentBundle I M) ∈ invF.target := by
      rw [zero_smul]; exact hF.localInverse_mem_target
    have h2 : riemannianExp I M x ((0 : ℝ) • b j) ∈ U := by
      simpa only [zero_smul, riemannianExp_zero] using hxU
    exact Filter.Eventually.and
      ((hcont_line j).continuousAt.preimage_mem_nhds (invF.open_target.mem_nhds h1))
      ((hcont_exp j).continuousAt.preimage_mem_nhds (hU_open.mem_nhds h2))
  have hall_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j : Fin d,
      (⟨x, s • b j⟩ : TangentBundle I M) ∈ invF.target ∧
        riemannianExp I M x (s • b j) ∈ U :=
    Filter.eventually_all.2 hnhds_j
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1 hall_nhds
  have hδ2 : ∀ j : Fin d,
      (⟨x, (δ / 2) • b j⟩ : TangentBundle I M) ∈ invF.target ∧
        riemannianExp I M x ((δ / 2) • b j) ∈ U :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]; linarith)
  let δ₀ : ℝ := δ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hδpos
  let p : Fin d → M := fun j ↦ riemannianExp I M x (δ₀ • b j)
  have hpU (j : Fin d) : p j ∈ U := (hδ2 j).2
  have hG_x (j : Fin d) (s : ℝ) : G x (p j) s = riemannianExp I M x (s • (δ₀ • b j)) := by
    have hleft : invF (x, p j) = ⟨x, δ₀ • b j⟩ := by
      have h1 : F ⟨x, δ₀ • b j⟩ = (x, p j) := rfl
      rw [← h1]
      exact hF.localInverse_left_inv (hδ2 j).1
    dsimp only [G]
    rw [hleft]
  let Ψ : ℕ → (Fin d → ℝ) → M :=
    Nat.rec (fun _ ↦ x)
      (fun k prev t ↦ if hk : k < d then G (prev t) (p ⟨k, hk⟩) (t ⟨k, hk⟩) else prev t)
  let P : ℕ → (Fin d → ℝ) → ℝ :=
    Nat.rec (fun _ ↦ φ x)
      (fun k prev t ↦
        if hk : k < d then (1 - t ⟨k, hk⟩) * prev t + t ⟨k, hk⟩ * φ (p ⟨k, hk⟩) else prev t)
  have hΨ0 : ∀ k : ℕ, Ψ k 0 = x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (if hk : k < d then G (Ψ k 0) (p ⟨k, hk⟩) 0 else Ψ k 0) = x
      split_ifs with hk
      · rw [ih, hG_zero hxU (hpU ⟨k, hk⟩)]
      · exact ih
  have hP_sm : ∀ k : ℕ, ContDiff ℝ ∞ (P k) := by
    intro k
    induction k with
    | zero => exact contDiff_const
    | succ k ih =>
      by_cases hk : k < d
      · have heq : P (k + 1) = fun t : Fin d → ℝ ↦
            (1 - t ⟨k, hk⟩) * P k t + t ⟨k, hk⟩ * φ (p ⟨k, hk⟩) :=
          funext fun t ↦ by simp only [P, hk, ↓reduceDIte]
        rw [heq]
        have hcoord : ContDiff ℝ ∞ (fun t : Fin d → ℝ ↦ t ⟨k, hk⟩) :=
          contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) (⟨k, hk⟩ : Fin d)
        exact ((contDiff_const.sub hcoord).mul ih).add (hcoord.mul contDiff_const)
      · have heq : P (k + 1) = P k := funext fun t ↦ by simp only [P, hk, ↓reduceDIte]
        rw [heq]; exact ih
  have hΨ_ind : ∀ k : ℕ, ∃ S : Set (Fin d → ℝ),
      IsOpen S ∧ (0 : Fin d → ℝ) ∈ S ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I ∞ (Ψ k) S ∧
      (∀ t ∈ S, Ψ k t ∈ U) ∧
      (∀ t ∈ S, φ (Ψ k t) = P k t) := by
    intro k
    induction k with
    | zero =>
      exact ⟨Set.univ, isOpen_univ, trivial, contMDiffOn_const, fun _ _ ↦ hxU, fun _ _ ↦ rfl⟩
    | succ k ih =>
      obtain ⟨S, hS_open, h0S, hS_sm, hS_U, hS_aff⟩ := ih
      by_cases hk : k < d
      · have hΨ_eq : Ψ (k + 1) = fun t ↦ G (Ψ k t) (p ⟨k, hk⟩) (t ⟨k, hk⟩) :=
          funext fun t ↦ by simp only [Ψ, hk, ↓reduceDIte]
        have hP_eq : P (k + 1) = fun t ↦
            (1 - t ⟨k, hk⟩) * P k t + t ⟨k, hk⟩ * φ (p ⟨k, hk⟩) :=
          funext fun t ↦ by simp only [P, hk, ↓reduceDIte]
        have hcoord : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) ∞ (fun t : Fin d → ℝ ↦ t ⟨k, hk⟩) S :=
          (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) (⟨k, hk⟩ : Fin d)).contMDiff.contMDiffOn
        have hsm_next : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I ∞ (Ψ (k + 1)) S := by
          rw [hΨ_eq]
          exact (hG_sm (p ⟨k, hk⟩) (hpU ⟨k, hk⟩)).comp (hS_sm.prodMk hcoord) fun t ht ↦
            ⟨hS_U t ht, trivial⟩
        let S' : Set (Fin d → ℝ) := S ∩ Ψ (k + 1) ⁻¹' U
        refine ⟨S', hsm_next.continuousOn.isOpen_inter_preimage hS_open hU_open,
          ⟨h0S, by simpa [hΨ0 (k + 1)] using hxU⟩,
          hsm_next.mono Set.inter_subset_left, fun _ ht ↦ ht.2, fun t ht ↦ ?_⟩
        rw [hΨ_eq, hP_eq, hG_aff (hS_U t ht.1) (hpU ⟨k, hk⟩), hS_aff t ht.1]
      · have hΨ_eq : Ψ (k + 1) = Ψ k := funext fun t ↦ by simp only [Ψ, hk, ↓reduceDIte]
        have hP_eq : P (k + 1) = P k := funext fun t ↦ by simp only [P, hk, ↓reduceDIte]
        rw [hΨ_eq, hP_eq]
        exact ⟨S, hS_open, h0S, hS_sm, hS_U, hS_aff⟩
  obtain ⟨S, hS_open, h0S, hS_sm, -, hS_aff⟩ := hΨ_ind d
  have hΨ_coord (j : Fin d) (s : ℝ) (hs : riemannianExp I M x (s • (δ₀ • b j)) ∈ U) :
      ∀ k : ℕ, k ≤ d →
        Ψ k (s • Pi.single j (1 : ℝ)) =
          if k ≤ j.val then x else riemannianExp I M x (s • (δ₀ • b j)) := by
    intro k
    induction k with
    | zero => intro _; simp [Ψ]
    | succ k ih =>
      intro hk
      have hklt : k < d := hk
      have hprev := ih (Nat.le_of_succ_le hk)
      change (if hk' : k < d then G (Ψ k (s • Pi.single j (1 : ℝ))) (p ⟨k, hk'⟩)
          ((s • Pi.single j (1 : ℝ)) ⟨k, hk'⟩) else Ψ k (s • Pi.single j (1 : ℝ))) = _
      simp only [hklt, ↓reduceDIte, hprev]
      by_cases hkj : k + 1 ≤ j.val
      · have hlt : k ≤ j.val := by omega
        have hne : (⟨k, hklt⟩ : Fin d) ≠ j := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp only [hlt, hkj, ↓reduceIte, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero,
          hG_zero hxU (hpU ⟨k, hklt⟩)]
      · by_cases heq : k = j.val
        · have hfin : (⟨k, hklt⟩ : Fin d) = j := Fin.ext heq
          have hle : k ≤ j.val := heq.le
          simp only [hle, hkj, ↓reduceIte, hfin, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one, hG_x j s]
        · have hgt : ¬ k ≤ j.val := by omega
          have hne : (⟨k, hklt⟩ : Fin d) ≠ j := fun h ↦ heq (congrArg Fin.val h)
          simp only [hgt, hkj, ↓reduceIte, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero,
            hG_zero hs (hpU ⟨k, hklt⟩)]
  have hΨ_mdiff : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I (Ψ d) 0 :=
    (hS_sm.contMDiffAt (hS_open.mem_nhds h0S)).mdifferentiableAt (by simp)
  have hΨ0_eq : Ψ d 0 = x := hΨ0 d
  have hmf_single (j : Fin d) :
      tangentSpaceCast I (Ψ d 0) x (mfderiv 𝓘(ℝ, Fin d → ℝ) I (Ψ d) 0
          ((NormedSpace.fromTangentSpace (0 : Fin d → ℝ)).symm (Pi.single j (1 : ℝ)))) =
        δ₀ • b j := by
    let e_j : Fin d → ℝ := Pi.single j (1 : ℝ)
    let line : ℝ → Fin d → ℝ := fun s ↦ s • e_j
    have hline_mdiff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, Fin d → ℝ) line 0 :=
      ((contDiff_id.smul contDiff_const : ContDiff ℝ ∞ line).contMDiff.mdifferentiable (by simp)) 0
    have hline0 : line 0 = 0 := by simp [line]
    have hline_deriv : mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin d → ℝ) line 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm (1 : ℝ)) =
        (NormedSpace.fromTangentSpace (line 0)).symm e_j := by
      have hfd : HasFDerivAt line (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          e_j) (0 : ℝ) := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const e_j
      rw [mfderiv_eq_fderiv, hfd.fderiv]
      simp [ContinuousLinearMap.comp_apply]
    have hcomp : tangentSpaceCast I (Ψ d 0) x
          (mfderiv 𝓘(ℝ, Fin d → ℝ) I (Ψ d) 0
            ((NormedSpace.fromTangentSpace (0 : Fin d → ℝ)).symm e_j)) =
        tangentSpaceCast I ((Ψ d ∘ line) 0) x
          (mfderiv 𝓘(ℝ) I (Ψ d ∘ line) 0
            ((NormedSpace.fromTangentSpace (0 : ℝ)).symm (1 : ℝ))) := by
      have h1 := mfderiv_comp_apply_of_eq (0 : ℝ) (f := line) (g := Ψ d) hΨ_mdiff hline_mdiff hline0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm (1 : ℝ))
      rw [hline_deriv] at h1
      change (mfderiv 𝓘(ℝ, Fin d → ℝ) I (Ψ d) 0
          ((NormedSpace.fromTangentSpace (0 : Fin d → ℝ)).symm e_j) : E) =
        (mfderiv 𝓘(ℝ) I (Ψ d ∘ line) 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm (1 : ℝ)) : E)
      exact h1.symm
    have hev : (Ψ d ∘ line) =ᶠ[𝓝 (0 : ℝ)]
        (fun s : ℝ ↦ riemannianExp I M x (s • (δ₀ • b j))) := by
      have hcont_j : ContinuousAt (fun s : ℝ ↦ riemannianExp I M x (s • (δ₀ • b j))) 0 := by
        have h1 : (fun s : ℝ ↦ riemannianExp I M x (s • (δ₀ • b j))) =
            fun s : ℝ ↦ riemannianExp I M x ((s * δ₀) • b j) := funext fun s ↦ by rw [smul_smul]
        rw [h1]; exact ((hcont_exp j).comp (continuous_id.mul continuous_const)).continuousAt
      have h0U : riemannianExp I M x ((0 : ℝ) • (δ₀ • b j)) ∈ U := by
        simpa only [zero_smul, riemannianExp_zero] using hxU
      filter_upwards [hcont_j.preimage_mem_nhds (hU_open.mem_nhds h0U)] with s hs
      simpa only [Function.comp_apply, line, e_j, Nat.not_le.2 j.isLt, ↓reduceIte] using
        hΨ_coord j s hs d le_rfl
    have hcv := curveVelocity_riemannianExp_smul_zero (I := I) (M := M) x (δ₀ • b j)
    rw [← curveVelocityWithin_univ, curveVelocityWithin_apply, mfderivWithin_univ] at hcv
    rw [hcomp, hev.mfderiv_eq]
    have h1_eq : (NormedSpace.fromTangentSpace (0 : ℝ)).symm (1 : ℝ) =
        (1 : TangentSpace 𝓘(ℝ) (0 : ℝ)) := rfl
    change (mfderiv 𝓘(ℝ) I (fun s : ℝ ↦ riemannianExp I M x (s • (δ₀ • b j))) 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm (1 : ℝ)) : E) = (δ₀ • b j : E)
    rw [h1_eq]; exact hcv
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I (Ψ d) (0 : Fin d → ℝ)) := by
    have haux : ∀ (y : M) (L : TangentSpace 𝓘(ℝ, Fin d → ℝ) (0 : Fin d → ℝ) →L[ℝ] TangentSpace I y),
        (∀ j : Fin d, tangentSpaceCast I y x (L ((NormedSpace.fromTangentSpace (0 : Fin d → ℝ)).symm
          (Pi.single j (1 : ℝ)))) = δ₀ • b j) → Function.Injective L := by
      intro y L hL v₁ v₂ hEq
      let v' : Fin d → ℝ := NormedSpace.fromTangentSpace (0 : Fin d → ℝ) (v₁ - v₂)
      have hv_eq : v₁ - v₂ = ∑ j : Fin d, v' j •
          (NormedSpace.fromTangentSpace (0 : Fin d → ℝ)).symm (Pi.single j (1 : ℝ)) := by
        apply (NormedSpace.fromTangentSpace (0 : Fin d → ℝ)).injective
        rw [map_sum]; ext i; simp [v', Pi.single_apply]
      have hsum : ∑ j : Fin d, (v' j * δ₀) • b j = 0 := by
        have h0 : tangentSpaceCast I y x (L (v₁ - v₂)) = 0 := by
          rw [map_sub, hEq, sub_self, map_zero]
        rw [← h0, hv_eq, map_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, hL j, smul_smul]
      have hcoord0 := Fintype.linearIndependent_iff.1 b.linearIndependent (fun j ↦ v' j * δ₀) hsum
      exact sub_eq_zero.mp <| (NormedSpace.fromTangentSpace (0 : Fin d → ℝ)).injective <| by
        rw [map_zero]; exact funext fun j ↦ (mul_eq_zero.1 (hcoord0 j)).resolve_right hδ₀_pos.ne'
    exact haux (Ψ d (0 : Fin d → ℝ)) (mfderiv 𝓘(ℝ, Fin d → ℝ) I (Ψ d) (0 : Fin d → ℝ)) hmf_single
  have hΨ_loc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℝ) I ∞ (Ψ d) 0 :=
    isLocalDiffeomorphAt_of_injective_mfderiv hS_sm hS_open h0S
      BoundarylessManifold.isInteriorPoint (by simp) hinj (by simp [d])
  let invΨ := hΨ_loc.localInverse
  have hinvΨ_sm : ContMDiffAt I 𝓘(ℝ, Fin d → ℝ) ∞ invΨ x := by
    simpa only [hΨ0_eq] using hΨ_loc.localInverse_isLocalDiffeomorphAt.contMDiffAt
  have hinvΨ_x : invΨ x = 0 := by
    simpa only [hΨ0_eq] using hΨ_loc.localInverse_left_inv hΨ_loc.localInverse_mem_target
  refine (((hP_sm d).contMDiff.contMDiffAt).comp x hinvΨ_sm).congr_of_eventuallyEq ?_
  have hsrc := invΨ.open_source.mem_nhds hΨ_loc.localInverse_mem_source
  filter_upwards [by simpa only [hΨ0_eq] using hsrc,
    hinvΨ_sm.continuousAt.preimage_mem_nhds (by simpa only [hinvΨ_x] using hS_open.mem_nhds h0S)]
    with y hy_src hyS
  exact (congrArg φ (hΨ_loc.localInverse_right_inv hy_src)).symm.trans (hS_aff (invΨ y) hyS)

/-- **Three-way characterization of vanishing Hessian without prior smoothness**:
on a complete, connected, Hausdorff, smooth, boundaryless $(n + 1)$-dimensional Riemannian
manifold $(M, g)$ (with no curvature assumption), for any non-constant function
$\varphi : M \to \mathbb{R}$ (with no prior continuity or regularity assumption), the following
are equivalent:
1. $(M, g)$ splits smoothly and isometrically as $\mathbb{R} \times N$ ($N$ complete, connected,
   smooth $n$-manifold) with $\varphi(\Phi(t, y)) = a t + b$ ($a \neq 0$);
2. $\varphi$ is smooth ($C^\infty$) and $\mathrm{Hess}\,\varphi \equiv 0$ everywhere on $M$;
3. $\varphi$ is affine along every all-time geodesic $\gamma : \mathbb{R} \to M$. -/
theorem vanishingHessian_tfae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {φ : M → ℝ} (hφ_nc : ∃ x y : M, φ x ≠ φ y) :
    List.TFAE [
      ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
        (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
        (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
        (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun y : N ↦ TangentSpace (𝓡 n) y))
        (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M),
        (∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y) ∧
        ∃ a b : ℝ, a ≠ 0 ∧ ∀ (t : ℝ) (y : N), φ (Φ (t, y)) = a * t + b,
      ContMDiff I 𝓘(ℝ) ∞ φ ∧ ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = 0,
      ∀ {γ : ℝ → M}, IsGeodesicCurve I γ →
        ∀ t : ℝ, φ (γ t) = φ (γ 0) + t * (φ (γ 1) - φ (γ 0))
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨N, _, _, _, _, _, _, _, Φ, -, a, b, -, haff⟩
    let _ : IsManifold (𝓡 n) 2 N := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hφ_eq : φ = (fun q : ℝ × N ↦ a * q.1 + b) ∘ Φ.symm := funext fun x ↦ by
      have h := haff (Φ.symm x).1 (Φ.symm x).2
      simpa only [Function.comp_apply, Prod.mk.eta, Φ.apply_symm_apply] using h
    have hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ := by
      rw [hφ_eq]
      exact ((contMDiff_const.mul contMDiff_fst).add contMDiff_const).comp Φ.symm.contMDiff
    exact ⟨hφ_sm, fun x u v ↦
      hessian_eq_zero_of_prod_isometry_affine Φ (hφ_sm.of_le (by simp)) haff x u v⟩
  tfae_have 2 → 1 := fun ⟨hφ_sm, hH⟩ ↦
    isometric_splitting_of_hessian_eq_zero hdim hcomp hφ_sm hφ_nc hH
  tfae_have 2 → 3 := fun ⟨hφ_sm, hH⟩ _ hγ t ↦
    affine_along_geodesic_of_hessian_eq_zero (hφ_sm.of_le (by simp)) hH hγ t
  tfae_have 3 → 2 := fun haff ↦ by
    have hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ := contMDiff_of_affine_along_geodesics hcomp haff
    exact ⟨hφ_sm, fun x u v ↦
      hessian_eq_zero_of_affine_along_geodesics hcomp (hφ_sm.of_le (by simp)) haff x u v⟩
  tfae_finish

end ReverseAndEquivalence

/-! ### 3. Concrete positive, negative, and sharpness witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: `id : ℝ → ℝ` is smooth, non-constant, and has vanishing Hessian. -/
theorem hessian_id_real_eq_zero :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) ∧
    (∃ x y : ℝ, id x ≠ id y) ∧
    (∀ (x : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) x), hessian 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x u v = 0) := by
  refine ⟨contMDiff_id, ⟨0, 1, by norm_num⟩, fun x u v ↦ ?_⟩
  have hgrad : mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) = constRealField 1 := funext fun r ↦ by
    apply ext_inner_right ℝ; intro w
    rw [inner_mgradient, mvfderiv_eq_fderiv, fderiv_id]
    simp [constRealField, inner_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace]
  rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, hgrad,
    leviCivitaConnection_constRealField, inner_zero_left]

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the first coordinate projection is smooth,
non-constant, and has vanishing Riemannian Hessian everywhere. -/
theorem hessian_euclidean_coord_zero_eq_zero :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ∧
    (∃ x y : EuclideanSpace ℝ (Fin 2), x 0 ≠ y 0) ∧
    (∀ (x : EuclideanSpace ℝ (Fin 2)) (u v : TangentSpace (𝓡 2) x),
      hessian (𝓡 2) (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) x u v = 0) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hsm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    contMDiff_iff_contDiff.mpr (L.contDiff : ContDiff ℝ ∞ L)
  refine ⟨hsm, ⟨0, EuclideanSpace.single 0 1, by simp⟩, fun x u v ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hgrad : mgradient (𝓡 2) (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) =
      fun _ ↦ e₀ := funext fun p ↦ by
    apply ext_inner_right ℝ; intro w
    rw [inner_mgradient]; change mvfderiv (𝓡 2) L p w = _
    rw [mvfderiv_eq_fderiv, L.fderiv]
    change (NormedSpace.fromTangentSpace p w : EuclideanSpace ℝ (Fin 2)) 0 =
      inner ℝ (e₀ : EuclideanSpace ℝ (Fin 2)) (tangentSpaceCastModel (𝓡 2) p w)
    rw [real_inner_comm, EuclideanSpace.inner_single_right]; simp [NormedSpace.fromTangentSpace]
  rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, hgrad]
  have hcov : (leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ e₀) x u = 0 := by
    apply (tangentSpaceCastModel (𝓡 2) x).injective
    have hu : u = (tangentSpaceCastModel (𝓡 2) x).symm (tangentSpaceCastModel (𝓡 2) x u) :=
      ((tangentSpaceCastModel (𝓡 2) x).symm_apply_apply u).symm
    rw [hu, leviCivitaConnection_eq_fderiv_model_space (differentiableAt_const e₀),
      fderiv_const_apply, zero_apply, map_zero]
  rw [hcov, inner_zero_left]

/-- Negative witness on `ℝ`: `x ↦ x ^ 2` fails vanishing Hessian (`hessian = 2 ≠ 0` at `0`). -/
theorem not_hessian_sq_real_eq_zero :
    ¬ (∀ (x : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) x),
      hessian 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t ^ 2) x u v = 0) := by
  intro h
  have h0 := h 0 (constRealField 1 0) (constRealField 1 0)
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 2 (fun t : ℝ ↦ t ^ 2) :=
    contMDiff_iff_contDiff.mpr ((contDiff_id.pow 2).of_le le_top)
  have hsub := hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, ℝ)) (0 : ℝ) (hsm 0)
    (constRealField 1) (constRealField 1) (mdifferentiableAt_constRealField 1 0)
  rw [leviCivitaConnection_constRealField, map_zero, sub_zero, h0] at hsub
  have hfun : (fun y : ℝ ↦ mvfderiv 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t ^ 2) y (constRealField 1 y)) =
      fun y : ℝ ↦ 2 * y := funext fun y ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    rw [mvfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    simp [constRealField, NormedSpace.fromTangentSpace]
  have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 0 := by
    simpa [mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have hval : mvfderiv 𝓘(ℝ, ℝ) (fun y : ℝ ↦ 2 * y) 0 (constRealField 1 0) = 2 := by
    rw [mvfderiv_eq_fderiv, hd2.hasFDerivAt.fderiv]
    simp [constRealField, NormedSpace.fromTangentSpace]
  rw [hfun, hval] at hsub; norm_num at hsub

/-- Negative witness for endpoint-slope affine rigidity: `a ↦ a ^ 2` is convex on `[0, 1]`, is not
affine on `[0, 1]`, and satisfies `liminf = 0 < 2 = limsup`. -/
theorem not_affine_sq_on_Icc :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a : ℝ ↦ a ^ 2) ∧
    ¬ (∀ a ∈ Icc (0 : ℝ) 1, a ^ 2 = (1 - a) * (0 : ℝ) ^ 2 + a * (1 : ℝ) ^ 2) ∧
    liminf (fun h : ℝ ↦ ((h ^ 2 - (0 : ℝ) ^ 2) / h : ℝ)) (𝓝[>] (0 : ℝ)) <
      limsup (fun h : ℝ ↦ (((1 : ℝ) ^ 2 - (1 - h) ^ 2) / h : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have ht0 : Tendsto (fun h : ℝ ↦ (h ^ 2 - (0 : ℝ) ^ 2) / h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun h (hh : 0 < h) ↦ by
        simp only [id_eq]; field_simp [hh.ne']; ring)
  have ht1 : Tendsto (fun h : ℝ ↦ ((1 : ℝ) ^ 2 - (1 - h) ^ 2) / h) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have hlim : Tendsto (fun h : ℝ ↦ (2 : ℝ) - h) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_sub (2 : ℝ)
    exact hlim.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun h (hh : 0 < h) ↦ by
      field_simp [hh.ne']; ring)
  refine ⟨(convexOn_pow 2).subset (fun _ ha ↦ ha.1) (convex_Icc 0 1),
    fun h ↦ by have hhalf := h (1 / 2) (by norm_num); norm_num at hhalf, ?_⟩
  rw [ht0.liminf_eq, ht1.limsup_eq]; norm_num

/-- Sharpness witness for the `IsBoundedUnder` guard in
`isAffine_on_Icc_of_convexOn_of_limsup_le_liminf`: `a ↦ -√a` is convex on `[0, 1]`, is not affine
on `[0, 1]`, and its right difference quotient at `0` is not eventually bounded below. -/
theorem not_isBoundedUnder_slope_neg_sqrt_on_Icc :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a : ℝ ↦ -Real.sqrt a) ∧
    ¬ (∀ a ∈ Icc (0 : ℝ) 1, -Real.sqrt a =
        (1 - a) * (-Real.sqrt 0) + a * (-Real.sqrt 1)) ∧
    ¬ IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ))
        (fun h : ℝ ↦ (-Real.sqrt h - (-Real.sqrt 0)) / h) := by
  refine ⟨Real.strictConcaveOn_sqrt.concaveOn.neg.subset (fun _ ha ↦ ha.1) (convex_Icc 0 1),
    fun h ↦ ?_, ?_⟩
  · have hq := h (1 / 4) (by norm_num)
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [Real.sqrt_zero, Real.sqrt_one, hsqrt] at hq; norm_num at hq
  · rintro ⟨M, hM⟩; rw [eventually_map] at hM
    set k : ℝ := max (-M) 0 + 1; have hk : 0 < k := by positivity
    obtain ⟨h, hhM, hh_pos, hh_lt⟩ :=
      (hM.and (Ioo_mem_nhdsGT (by positivity : 0 < (1 / k) ^ 2))).exists
    have hsqrt_lt : Real.sqrt h < 1 / k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / k)]
      exact Real.sqrt_lt_sqrt hh_pos.le hh_lt
    have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
    have hq : (-Real.sqrt h - (-Real.sqrt 0)) / h = -(1 / Real.sqrt h) := by
      rw [Real.sqrt_zero, neg_zero, sub_zero, neg_div]
      have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh_pos.le
      field_simp [hs.ne', hh_pos.ne']; linarith
    rw [hq] at hhM
    have hinv : k < 1 / Real.sqrt h := by
      rw [lt_div_iff₀ hs]
      have hmul := mul_lt_mul_of_pos_left hsqrt_lt hk
      field_simp [hk.ne'] at hmul; linarith
    linarith [le_max_left (-M) 0]

end Witnesses

end TauCeti.Manifold

end
