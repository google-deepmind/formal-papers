module

public import PaperLib.Analysis.Complex.ThreeCircles
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Complex.ConformalRadius
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Complex.Conformal.SimplyConnected

/-!
# Noshiro–Warschawski Univalence and Warschawski's Near-Circle Riemann Map Estimate

This module establishes the Noshiro–Warschawski convex univalence theorem, a Cauchy-integral
near-identity univalence criterion on closed discs, and Warschawski's quantitative approximation
estimates for normalized conformal maps from `Metric.ball (0 : ℂ) 1` onto simply connected
near-circle domains `G` with `frontier G ⊆ openAnnulusAt 0 (1 / (1 + ε)) (1 + ε)` together with
their holomorphic inverses, all proved in Lean with standard axioms.

## Main declarations

* `Complex.injOn_of_re_deriv_pos_convex`, `Complex.injOn_of_re_mul_deriv_pos_convex`:
  Noshiro–Warschawski univalence criterion on open convex planar domains.
* `Complex.norm_deriv_sub_one_le_of_norm_sub_affine_le`,
  `Complex.injOn_closedBall_of_norm_sub_affine_le`,
  `Complex.injOn_closedBall_of_norm_sub_affine_lt`,
  `Complex.injOn_closedBall_of_norm_sub_affine_lt_half`: Cauchy derivative bound and
  near-identity univalence on closed discs.
* `Complex.ball_subset_of_frontier_disjoint`, `Complex.subset_ball_of_frontier_subset_ball`,
  `Complex.ball_subset_and_subset_ball_of_frontier_subset_annulus`: topological enclosure of simply
  connected proper domains whose frontier lies in a concentric annulus.
* `Complex.norm_exp_sub_one_le_norm_mul_exp`, `Complex.abs_im_le_of_abs_re_lt`: elementary
  complex exponential increment bound and strip-to-half-plane Schwarz bound.
* `Complex.norm_sub_id_le_of_frontier_subset_annulus`,
  `Complex.norm_sub_unit_mul_id_le_of_frontier_subset_annulus`: Warschawski's near-circle Riemann
  map approximation estimate and its rotated counterpart.
* `Complex.norm_invFun_sub_id_lt_of_frontier_subset_annulus`,
  `Complex.norm_invFun_sub_id_le_of_frontier_subset_annulus`,
  `Complex.norm_invFun_sub_unit_mul_id_lt_of_frontier_subset_annulus`: quantitative inverse
  near-circle Riemann map estimate (for both positively real-normalized and general conformal maps).
* `Complex.warschawski_id_witness`, `Complex.warschawski_scaled_disc_witness`,
  `Complex.warschawski_arg_pos_counterexample`: joint non-vacuity witnesses and sharpness
  counterexample showing `0 < Complex.arg (deriv h 0)` cannot replace `(deriv h 0).im = 0` and
  `0 < (deriv h 0).re`.

## References

* Adi Glücksam, Leticia Pardo-Simón, *Simply Connected Wandering Domains of Small Order Entire
  Functions*, arXiv:2511.23343 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Complex

/-! ### 1. Noshiro–Warschawski Convex Univalence and Near-Identity Cauchy Criterion -/

section NoshiroWarschawski

/-- **Noshiro–Warschawski univalence theorem on convex domains:** if `Ω ⊆ ℂ` is open and convex,
`f` is complex differentiable on `Ω`, and `0 < (deriv f z).re` for every `z ∈ Ω`, then `f` is
injective on `Ω`. -/
theorem injOn_of_re_deriv_pos_convex {Ω : Set ℂ} {f : ℂ → ℂ} (hΩ : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hf : DifferentiableOn ℂ f Ω)
    (hre : ∀ z ∈ Ω, 0 < (deriv f z).re) : Set.InjOn f Ω := by
  intro z₁ hz₁ z₂ hz₂ hfeq
  by_contra hne
  set v : ℂ := z₂ - z₁
  have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let γ : ℝ → ℂ := fun t ↦ z₁ + (t : ℂ) * v
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ by
    have hseg : γ t ∈ segment ℝ z₁ z₂ := by
      refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
      simp only [γ, v, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    exact hconv.segment_subset hz₁ hz₂ hseg
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using (((hasDerivAt_id t).ofReal_comp.mul_const v).const_add z₁).congr_deriv
      (by simp)
  let ψ : ℝ → ℝ := fun t ↦ ((f (γ t) - f z₁) / v).re
  have hψ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (deriv f (γ t)).re t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hft : HasDerivAt f (deriv f (γ t)) (γ t) :=
      (hf.differentiableAt (hΩ.mem_nhds (hγ_mem t ht))).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ (f (γ s) - f z₁) / v) (deriv f (γ t) * v / v) t :=
      (((hft.comp t (hγ_deriv t)).sub_const (f z₁)).div_const v)
    rw [mul_div_cancel_right₀ _ hv] at hcomp
    change HasDerivAt (⇑reCLM ∘ fun s : ℝ ↦ (f (γ s) - f z₁) / v) (reCLM (deriv f (γ t))) t
    exact reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  have hψ_cont : ContinuousOn (fun t : ℝ ↦ (deriv f (γ t)).re) (Set.Icc (0 : ℝ) 1) := by
    have hf'_cont : ContinuousOn (deriv f) Ω :=
      (hf.analyticOnNhd hΩ).deriv.continuousOn
    have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by fun_prop
    exact Complex.continuous_re.comp_continuousOn (hf'_cont.comp hγ_cont hγ_mem)
  have hint_eq : (∫ t in (0 : ℝ)..1, (deriv f (γ t)).re) = ψ 1 - ψ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv
      (hψ_cont.intervalIntegrable_of_Icc zero_le_one)
  have hψ0 : ψ 0 = 0 := by simp [ψ, γ]
  have hψ1 : ψ 1 = 0 := by
    have hγ1 : γ 1 = z₂ := by simp [γ, v]
    simp [ψ, hγ1, hfeq]
  have hint_zero : (∫ t in (0 : ℝ)..1, (deriv f (γ t)).re) = 0 := by
    rw [hint_eq, hψ1, hψ0, sub_zero]
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, (deriv f (γ t)).re :=
    intervalIntegral.integral_pos zero_lt_one hψ_cont
      (fun t ht ↦ (hre (γ t) (hγ_mem t (Set.Ioc_subset_Icc_self ht))).le)
      ⟨0, ⟨le_rfl, zero_le_one⟩, hre (γ 0) (hγ_mem 0 ⟨le_rfl, zero_le_one⟩)⟩
  exact hint_pos.ne' hint_zero

/-- Rotated Noshiro–Warschawski univalence theorem: if `Ω ⊆ ℂ` is open and convex, `f` is complex
differentiable on `Ω`, and `0 < (u * deriv f z).re` for some `u : ℂ` and all `z ∈ Ω`, then `f`
is injective on `Ω`. -/
theorem injOn_of_re_mul_deriv_pos_convex {Ω : Set ℂ} {f : ℂ → ℂ} {u : ℂ} (hΩ : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hf : DifferentiableOn ℂ f Ω)
    (hre : ∀ z ∈ Ω, 0 < (u * deriv f z).re) : Set.InjOn f Ω := by
  by_cases hu : u = 0
  · subst hu
    intro z₁ hz₁ _ _ _
    exfalso
    have h0 := hre z₁ hz₁
    simp at h0
  · have huf_diff : DifferentiableOn ℂ (fun z ↦ u * f z) Ω := hf.const_mul u
    have huf_re : ∀ z ∈ Ω, 0 < (deriv (fun w ↦ u * f w) z).re := fun z hz ↦ by
      have hd : HasDerivAt (fun w ↦ u * f w) (u * deriv f z) z :=
        ((hf.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt).const_mul u
      rw [hd.deriv]
      exact hre z hz
    have hinj := injOn_of_re_deriv_pos_convex hΩ hconv huf_diff huf_re
    intro z₁ hz₁ z₂ hz₂ heq
    exact hinj hz₁ hz₂ (congrArg (u * ·) heq)

/-- **Cauchy derivative estimate for near-affine holomorphic maps:** if `0 ≤ r < R`, `f` is
holomorphic on `Metric.ball 0 R`, and `‖f w - (w + c)‖ ≤ M` on `Metric.ball 0 R`, then for every
`z ∈ Metric.closedBall 0 r`, `‖deriv f z - 1‖ ≤ M / (R - r)`. -/
theorem norm_deriv_sub_one_le_of_norm_sub_affine_le {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) R, ‖f w - (w + c)‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖deriv f z - 1‖ ≤ M / (R - r) := by
  have hz_norm : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
  have hR_pos : 0 < R := hr0.trans_lt hrR
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hbound 0 (mem_ball_self hR_pos))
  have hdiff_g : DifferentiableOn ℂ (fun w ↦ f w - (w + c)) (Metric.ball 0 R) :=
    hf.sub (differentiableOn_id.add (differentiableOn_const c))
  have hsub_one : deriv (fun w ↦ f w - (w + c)) z = deriv f z - 1 := by
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R := closedBall_subset_ball hrR hz
    have hf_d := (hf.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt
    have hid_d : HasDerivAt (fun w : ℂ ↦ w + c) 1 z := (hasDerivAt_id z).add_const c
    exact (hf_d.sub hid_d).deriv
  have hρ_bound : ∀ ρ ∈ Set.Ioo (0 : ℝ) (R - r), ‖deriv f z - 1‖ ≤ M / ρ := by
    intro ρ ⟨hρ0, hρR⟩
    have hcb : Metric.closedBall z ρ ⊆ Metric.ball (0 : ℂ) R := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ρ + r := add_le_add (mem_closedBall_iff_norm.mp hw) hz_norm
        _ < R := by linarith
    have hcif := (hdiff_g.mono hcb).deriv_eq_smul_circleIntegral hρ0
    rw [hsub_one] at hcif
    have hnorm_int :
        ‖∮ w in C(z, ρ), (1 / (w - z) ^ 2) • (f w - (w + c))‖ ≤
          2 * Real.pi * ρ * (M / ρ ^ 2) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hρ0.le fun w hw ↦ ?_
      have hw_dist : ‖w - z‖ = ρ := mem_sphere_iff_norm.mp hw
      have hw_ball : w ∈ Metric.ball (0 : ℂ) R := hcb (sphere_subset_closedBall hw)
      rw [smul_eq_mul, norm_mul, one_div, norm_inv, norm_pow, hw_dist, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (hbound w hw_ball) (sq_nonneg ρ)
    have h2pi_eq : ‖(2 * Real.pi * I : ℂ) • (deriv f z - 1)‖ =
        2 * Real.pi * ‖deriv f z - 1‖ := by
      rw [smul_eq_mul, norm_mul, norm_mul, norm_I, mul_one, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [hcif, h2pi_eq] at hnorm_int
    have hmul : 2 * Real.pi * ‖deriv f z - 1‖ ≤ 2 * Real.pi * (M / ρ) := by
      calc 2 * Real.pi * ‖deriv f z - 1‖
          ≤ 2 * Real.pi * ρ * (M / ρ ^ 2) := hnorm_int
        _ = 2 * Real.pi * (M / ρ) := by field_simp [hρ0.ne']
    exact le_of_mul_le_mul_left hmul Real.two_pi_pos
  have hRr_pos : 0 < R - r := sub_pos.mpr hrR
  have hlim : Tendsto (fun ρ : ℝ ↦ M / ρ) (𝓝[<] (R - r)) (𝓝 (M / (R - r))) :=
    (tendsto_const_nhds.div tendsto_id hRr_pos.ne').mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT hRr_pos] with ρ hρ
    exact hρ_bound ρ hρ)

/-- **Near-identity Cauchy univalence criterion (closed bound):** if `0 ≤ r < R`, `M < R - r`,
`f` is holomorphic on `Metric.ball 0 R`, and `‖f z - (z + c)‖ ≤ M` on `Metric.ball 0 R`, then
`f` is injective on `Metric.closedBall 0 r`. -/
theorem injOn_closedBall_of_norm_sub_affine_le {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hMR : M < R - r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z - (z + c)‖ ≤ M) :
    Set.InjOn f (Metric.closedBall 0 r) := by
  have hR_pos : 0 < R := hr0.trans_lt hrR
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hbound 0 (mem_ball_self hR_pos))
  set r' : ℝ := (r + R - M) / 2
  have hr_lt_r' : r < r' := by dsimp [r']; linarith
  have hr'_lt_R : r' < R := by dsimp [r']; linarith
  have hr'0 : 0 ≤ r' := hr0.trans hr_lt_r'.le
  have hM_lt_Rr' : M < R - r' := by dsimp [r']; linarith
  have hre_pos : ∀ z ∈ Metric.ball (0 : ℂ) r', 0 < (deriv f z).re := fun z hz ↦ by
    have hcb : z ∈ Metric.closedBall (0 : ℂ) r' := ball_subset_closedBall hz
    have hbd := norm_deriv_sub_one_le_of_norm_sub_affine_le hr'0 hr'_lt_R hf hbound hcb
    have hlt1 : ‖deriv f z - 1‖ < 1 :=
      hbd.trans_lt ((div_lt_one (sub_pos.mpr hr'_lt_R)).mpr hM_lt_Rr')
    have hre_le : 1 - (deriv f z).re ≤ ‖1 - deriv f z‖ := by
      simpa using Complex.re_le_norm (1 - deriv f z)
    rw [norm_sub_rev] at hre_le
    linarith
  have hinj := injOn_of_re_deriv_pos_convex isOpen_ball (convex_ball (0 : ℂ) r')
    (hf.mono (Metric.ball_subset_ball hr'_lt_R.le)) hre_pos
  exact hinj.mono (Metric.closedBall_subset_ball hr_lt_r')

/-- **Near-identity Cauchy univalence criterion (strict bound):** if `0 < r < R`, `M < R - r`,
`f` is holomorphic on `Metric.ball 0 R`, and `‖f z - (z + c)‖ < M` on `Metric.ball 0 R`, then
`f` is injective on `Metric.closedBall 0 r`. -/
theorem injOn_closedBall_of_norm_sub_affine_lt {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ}
    (hr0 : 0 < r) (hrR : r < R) (hMR : M < R - r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z - (z + c)‖ < M) :
    Set.InjOn f (Metric.closedBall 0 r) :=
  injOn_closedBall_of_norm_sub_affine_le hr0.le hrR hMR hf fun z hz ↦ (hbound z hz).le

/-- **Near-identity Cauchy univalence criterion (half-gap bound):** if `0 < r < R`, `f` is
holomorphic on `Metric.ball 0 R`, and `‖f z - (z + c)‖ < (R - r) / 2` on `Metric.ball 0 R`, then
`f` is injective on `Metric.closedBall 0 r`. -/
theorem injOn_closedBall_of_norm_sub_affine_lt_half {f : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hr0 : 0 < r) (hrR : r < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z - (z + c)‖ < (R - r) / 2) :
    Set.InjOn f (Metric.closedBall 0 r) :=
  injOn_closedBall_of_norm_sub_affine_lt hr0 hrR (by linarith) hf hbound

end NoshiroWarschawski

/-! ### 2. Topological Enclosure and Elementary Exponential / Schwarz Bounds -/

section EnclosureAndBounds

/-- If `G ⊆ ℂ` is open, `0 ∈ G`, `0 < r₁`, and `frontier G` is disjoint from `Metric.ball 0 r₁`,
then `Metric.ball 0 r₁ ⊆ G`. -/
theorem ball_subset_of_frontier_disjoint {G : Set ℂ} (hGo : IsOpen G) (h0G : (0 : ℂ) ∈ G)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hdisj : Disjoint (frontier G) (Metric.ball 0 r₁)) :
    Metric.ball (0 : ℂ) r₁ ⊆ G := by
  have hcl : closure G ∩ Metric.ball (0 : ℂ) r₁ ⊆ G := fun z ⟨hzcl, hzb⟩ ↦ by
    by_contra hzG
    have hzf : z ∈ frontier G := ⟨hzcl, by rwa [hGo.interior_eq]⟩
    exact Set.disjoint_left.mp hdisj hzf hzb
  exact (convex_ball (0 : ℂ) r₁).isPreconnected.subset_of_closure_inter_subset hGo
    ⟨0, mem_ball_self hr₁, h0G⟩ hcl

private lemma isPathConnected_compl_ball {R : ℝ} (hR : 0 ≤ R) :
    IsPathConnected (Metric.ball (0 : ℂ) R)ᶜ := by
  refine ⟨(R : ℂ), by simp [Complex.norm_real, Real.norm_of_nonneg hR], ?_⟩
  intro z hz
  have hzR : R ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
  let θ : ℝ := Complex.arg z
  let γ₁ : Path z (‖z‖ : ℂ) :=
    { toFun := fun t ↦ (‖z‖ : ℂ) * Complex.exp (((1 - (t : ℝ)) * θ : ℝ) * Complex.I)
      continuous_toFun := by fun_prop
      source' := by simp [θ]
      target' := by simp }
  let γ₂ : Path (‖z‖ : ℂ) (R : ℂ) :=
    { toFun := fun t ↦ (((1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * R : ℝ) : ℂ)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hγ₁ : JoinedIn (Metric.ball (0 : ℂ) R)ᶜ z (‖z‖ : ℂ) :=
    ⟨γ₁, fun t ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      change R ≤ ‖(‖z‖ : ℂ) * Complex.exp (((1 - (t : ℝ)) * θ : ℝ) * Complex.I)‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hzR⟩
  have hγ₂ : JoinedIn (Metric.ball (0 : ℂ) R)ᶜ (‖z‖ : ℂ) (R : ℂ) :=
    ⟨γ₂, fun t ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      change R ≤ ‖(((1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * R : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      have hval : R ≤ (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * R := by nlinarith
      exact hval.trans (le_abs_self _)⟩
  exact (hγ₁.trans hγ₂).symm

/-- If `G ⊆ ℂ` is open, simply connected, and proper (`G ≠ Set.univ`), and
`frontier G ⊆ Metric.ball 0 r₂` for some `0 < r₂`, then `G ⊆ Metric.ball 0 r₂`. -/
theorem subset_ball_of_frontier_subset_ball {G : Set ℂ} (hGo : IsOpen G)
    (hGsc : IsSimplyConnected G) (hGne : G ≠ Set.univ) {r₂ : ℝ} (hr₂ : 0 < r₂)
    (hfr : frontier G ⊆ Metric.ball 0 r₂) : G ⊆ Metric.ball (0 : ℂ) r₂ := by
  set S : Set ℂ := (Metric.ball (0 : ℂ) r₂)ᶜ
  have hS_conn : IsPreconnected S :=
    (IsPathConnected.isConnected (isPathConnected_compl_ball hr₂.le)).isPreconnected
  have hS_sub : S ⊆ G ∪ interior Gᶜ := by
    intro z hzS
    have hz_nfr : z ∈ (frontier G)ᶜ := fun hzf ↦ hzS (hfr hzf)
    rw [compl_frontier_eq_union_interior, hGo.interior_eq] at hz_nfr
    exact hz_nfr
  have hdisj : Disjoint G (interior Gᶜ) := disjoint_compl_right.mono_right interior_subset
  rcases hS_conn.subset_or_subset hGo isOpen_interior hdisj hS_sub with hSG | hSGc
  · exfalso
    have hGc_sub : Gᶜ ⊆ Metric.ball (0 : ℂ) r₂ := by
      simpa [S] using compl_subset_compl.mpr hSG
    have hGc_bdd : Bornology.IsBounded Gᶜ := Metric.isBounded_ball.subset hGc_sub
    obtain ⟨a, ha⟩ : Gᶜ.Nonempty := Set.nonempty_compl.mpr hGne
    have ha_fh : a ∈ TauCeti.filledHull G := by
      rw [TauCeti.mem_filledHull_iff]
      exact hGc_bdd.subset (connectedComponentIn_subset Gᶜ a)
    exact ha (hGsc.filledHull_subset hGo ha_fh)
  · intro z hzG
    by_contra hz_not
    exact (interior_subset (hSGc hz_not)) hzG

/-- Topological enclosure for a simply connected proper domain `G` containing `0` whose frontier
lies in `Complex.openAnnulusAt 0 r₁ r₂` (`0 < r₁`, `0 < r₂`):
`Metric.ball 0 r₁ ⊆ G ∧ G ⊆ Metric.ball 0 r₂`. -/
theorem ball_subset_and_subset_ball_of_frontier_subset_annulus {G : Set ℂ} (hGo : IsOpen G)
    (hGsc : IsSimplyConnected G) (hGne : G ≠ Set.univ) (h0G : (0 : ℂ) ∈ G)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hfr : frontier G ⊆ openAnnulusAt 0 r₁ r₂) :
    Metric.ball (0 : ℂ) r₁ ⊆ G ∧ G ⊆ Metric.ball (0 : ℂ) r₂ := by
  refine ⟨ball_subset_of_frontier_disjoint hGo h0G hr₁ ?_,
    subset_ball_of_frontier_subset_ball hGo hGsc hGne hr₂ fun z hz ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro z hzf hzb
    have hmem := (mem_openAnnulusAt.mp (hfr hzf)).1
    rw [sub_zero] at hmem
    rw [mem_ball_zero_iff] at hzb
    linarith
  · rw [mem_ball_zero_iff]
    simpa [sub_zero] using (mem_openAnnulusAt.mp (hfr hz)).2

/-- Elementary complex exponential increment bound:
`‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp (max 0 w.re)` for all `w : ℂ`. -/
theorem norm_exp_sub_one_le_norm_mul_exp (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp (max 0 w.re) := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * w)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt f (w * Complex.exp ((t : ℂ) * w)) (Set.Icc 0 1) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const w
    have hexp := (Complex.hasDerivAt_exp ((t : ℂ) * w)).comp t hlin
    simpa [f, mul_comm, Function.comp_def] using hexp.hasDerivWithinAt
  have hf_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖w * Complex.exp ((t : ℂ) * w)‖ ≤ ‖w‖ * Real.exp (max 0 w.re) := fun t ht ↦ by
    rw [norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg w)
    rcases le_total 0 w.re with hw | hw
    · rw [max_eq_right hw]
      nlinarith [ht.1, ht.2]
    · rw [max_eq_left hw]
      nlinarith [ht.1]
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hf_deriv hf_bound (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
  simpa [f] using hmvt

/-- **Strip-to-half-plane Schwarz bound:** if `g : ℂ → ℂ` is holomorphic on `Metric.ball 0 1`
with `|(g z).re| < ε` (`ε > 0`) for all `z ∈ Metric.ball 0 1` and `(g 0).im = 0`, then for every
`z ∈ Metric.ball 0 1`,
`|(g z).im| ≤ (2 * ε / Real.pi) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))`. -/
theorem abs_im_le_of_abs_re_lt {g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, |(g z).re| < ε) (him0 : (g 0).im = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    |(g z).im| ≤ (2 * ε / Real.pi) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  let α : ℝ := Real.pi / (2 * ε)
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  let ζ : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * (α : ℂ) * g w)
  have hζ_diff : DifferentiableOn ℂ ζ (Metric.ball 0 1) := by
    refine DifferentiableOn.cexp ?_
    exact ((differentiableOn_const (Complex.I * (α : ℂ))).mul hg).congr fun _ _ ↦ rfl
  have hζ_re_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (ζ w).re := fun w hw ↦ by
    have him_eq : (Complex.I * (α : ℂ) * g w).im = α * (g w).re := by
      simp [mul_assoc, Complex.I_im, Complex.I_re]
    have him_lt : |α * (g w).re| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hα_pos]
      calc α * |(g w).re| < α * ε := mul_lt_mul_of_pos_left (hre w hw) hα_pos
        _ = Real.pi / 2 := by dsimp [α]; field_simp [hε.ne']
    have hcos_pos : 0 < Real.cos (Complex.I * (α : ℂ) * g w).im := by
      rw [him_eq]
      exact Real.cos_pos_of_mem_Ioo (abs_lt.mp him_lt)
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) hcos_pos
  have hζ0_norm : ‖ζ 0‖ = 1 := by
    have hre0 : (Complex.I * (α : ℂ) * g 0).re = 0 := by
      simp [mul_assoc, Complex.I_re, Complex.I_im, him0]
    simp [ζ, Complex.norm_exp, hre0]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hζ0_re : 0 < (ζ 0).re := hζ_re_pos 0 h0_mem
  let ξ : ℂ → ℂ := fun w ↦ (ζ w - ζ 0) / (ζ w + starRingEnd ℂ (ζ 0))
  have hden_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, ζ w + starRingEnd ℂ (ζ 0) ≠ 0 := fun w hw h0 ↦ by
    have hre_sum : (ζ w + starRingEnd ℂ (ζ 0)).re = (ζ w).re + (ζ 0).re := by simp
    have := congrArg Complex.re h0
    rw [hre_sum, zero_re] at this
    linarith [hζ_re_pos w hw]
  have hξ_diff : DifferentiableOn ℂ ξ (Metric.ball 0 1) :=
    (hζ_diff.sub_const _).div (hζ_diff.add_const _) hden_ne
  have hξ0 : ξ 0 = 0 := by simp [ξ]
  have hξ_lt_one : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ξ w‖ < 1 := fun w hw ↦ by
    dsimp [ξ]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hden_ne w hw)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hdiff : ‖ζ w + starRingEnd ℂ (ζ 0)‖ ^ 2 - ‖ζ w - ζ 0‖ ^ 2 =
        4 * (ζ w).re * (ζ 0).re := by
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im,
        conj_re, conj_im]
      ring
    nlinarith [hζ_re_pos w hw]
  have hξ_maps : Set.MapsTo ξ (Metric.ball 0 1) (Metric.closedBall 0 1) :=
    fun w hw ↦ mem_closedBall_zero_iff.mpr (hξ_lt_one w hw).le
  have hξ_le : ‖ξ z‖ ≤ ‖z‖ :=
    Complex.norm_le_norm_of_mapsTo_ball hξ_diff hξ_maps hξ0 (mem_ball_zero_iff.mp hz)
  have h1mξ : 1 - ξ z ≠ 0 := fun h ↦ by
    have h1 : ξ z = 1 := (sub_eq_zero.mp h).symm
    have hlt := hξ_lt_one z hz
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hζ_id : ζ z = (ζ 0 + starRingEnd ℂ (ζ 0) * ξ z) / (1 - ξ z) := by
    have hden := hden_ne z hz
    rw [eq_div_iff h1mξ]
    dsimp [ξ]
    field_simp [hden]
    ring
  have hnorm_conj0 : ‖starRingEnd ℂ (ζ 0)‖ = 1 := by simpa using hζ0_norm
  have h1mξ_pos : 0 < 1 - ‖ξ z‖ := sub_pos.mpr (hξ_lt_one z hz)
  have h1pξ_pos : 0 < 1 + ‖ξ z‖ := by linarith [norm_nonneg (ξ z)]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mz_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have h1pz_pos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hζ_up : ‖ζ z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
    rw [hζ_id, norm_div]
    have hnum : ‖ζ 0 + starRingEnd ℂ (ζ 0) * ξ z‖ ≤ 1 + ‖ξ z‖ := by
      calc ‖ζ 0 + starRingEnd ℂ (ζ 0) * ξ z‖
          ≤ ‖ζ 0‖ + ‖starRingEnd ℂ (ζ 0) * ξ z‖ := norm_add_le _ _
        _ = 1 + ‖ξ z‖ := by rw [norm_mul, hζ0_norm, hnorm_conj0, one_mul]
    have hden : 1 - ‖ξ z‖ ≤ ‖1 - ξ z‖ := by simpa using norm_sub_norm_le (1 : ℂ) (ξ z)
    calc ‖ζ 0 + starRingEnd ℂ (ζ 0) * ξ z‖ / ‖1 - ξ z‖
        ≤ (1 + ‖ξ z‖) / (1 - ‖ξ z‖) := div_le_div₀ (by positivity) hnum h1mξ_pos hden
      _ ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
          rw [div_le_div_iff₀ h1mξ_pos h1mz_pos]
          nlinarith [norm_nonneg (ξ z), norm_nonneg z]
  have hζ_low : (1 - ‖z‖) / (1 + ‖z‖) ≤ ‖ζ z‖ := by
    rw [hζ_id, norm_div]
    have hnum : 1 - ‖ξ z‖ ≤ ‖ζ 0 + starRingEnd ℂ (ζ 0) * ξ z‖ := by
      have htri := norm_sub_norm_le (ζ 0) (-(starRingEnd ℂ (ζ 0) * ξ z))
      simpa [sub_neg_eq_add, norm_mul, hζ0_norm, hnorm_conj0] using htri
    have hden : ‖1 - ξ z‖ ≤ 1 + ‖ξ z‖ := by
      simpa using norm_sub_le (1 : ℂ) (ξ z)
    have hden_pos : 0 < ‖1 - ξ z‖ := norm_pos_iff.mpr h1mξ
    calc (1 - ‖z‖) / (1 + ‖z‖)
        ≤ (1 - ‖ξ z‖) / (1 + ‖ξ z‖) := by
          rw [div_le_div_iff₀ h1pz_pos h1pξ_pos]
          nlinarith [norm_nonneg (ξ z), norm_nonneg z]
      _ ≤ ‖ζ 0 + starRingEnd ℂ (ζ 0) * ξ z‖ / ‖1 - ξ z‖ :=
          div_le_div₀ (norm_nonneg _) hnum hden_pos hden
  have hζ_norm : ‖ζ z‖ = Real.exp (-(α * (g z).im)) := by
    have hre_w : (Complex.I * (α : ℂ) * g z).re = -(α * (g z).im) := by
      simp [mul_assoc, Complex.I_re, Complex.I_im]
    simp [ζ, Complex.norm_exp, hre_w]
  rw [hζ_norm] at hζ_up hζ_low
  have hlog_up : -(α * (g z).im) ≤ Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos _) hζ_up
  have hlog_low : -Real.log ((1 + ‖z‖) / (1 - ‖z‖)) ≤ -(α * (g z).im) := by
    have hinv : ((1 + ‖z‖) / (1 - ‖z‖))⁻¹ = (1 - ‖z‖) / (1 + ‖z‖) := by rw [inv_div]
    rw [← Real.log_inv, hinv]
    simpa [Real.log_exp] using Real.log_le_log (div_pos h1mz_pos h1pz_pos) hζ_low
  have habs_mul : α * |(g z).im| ≤ Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
    rw [← abs_of_pos hα_pos, ← abs_mul, abs_le]
    constructor <;> linarith
  calc |(g z).im| = α⁻¹ * (α * |(g z).im|) := by field_simp [hα_pos.ne']
    _ ≤ α⁻¹ * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) :=
        mul_le_mul_of_nonneg_left habs_mul (inv_nonneg.mpr hα_pos.le)
    _ = (2 * ε / Real.pi) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
        dsimp [α]; rw [inv_div]

end EnclosureAndBounds

/-! ### 3. Warschawski's Near-Circle Riemann Mapping Approximation -/

section WarschawskiForward

private lemma isSimplyConnected_unitBall : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  exact SimplyConnectedSpace.ofContractible _

/-- **Warschawski's near-circle Riemann map estimate:** let `ε > 0`, let `G ⊆ ℂ` be an open
simply connected set containing `0` with
`frontier G ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε)`,
and let `h : ℂ → ℂ` be holomorphic on `Metric.ball 0 1` and bijective onto `G` with `h 0 = 0`,
`(deriv h 0).im = 0`, and `0 < (deriv h 0).re`. Then for every `r ∈ Set.Ico (0 : ℝ) 1` and
`z ∈ Metric.closedBall 0 r`,
`‖h z - z‖ ≤ r * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r) / (1 - r)))`. -/
theorem norm_sub_id_le_of_frontier_subset_annulus {G : Set ℂ} {h : ℂ → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hGo : IsOpen G) (hGsc : IsSimplyConnected G) (h0G : (0 : ℂ) ∈ G)
    (hfr : frontier G ⊆ openAnnulusAt 0 (1 / (1 + ε)) (1 + ε))
    (hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_bij : Set.BijOn h (Metric.ball 0 1) G) (hh0 : h 0 = 0)
    (hhd_im : (deriv h 0).im = 0) (hhd_re : 0 < (deriv h 0).re)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖h z - z‖ ≤ r * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r) / (1 - r))) := by
  have h1pε_pos : 0 < 1 + ε := by linarith
  have hconf : HasConformalMap h G 0 := ⟨hh0, hh_diff, hh_bij⟩
  have hGne : G ≠ Set.univ := hconf.ne_univ
  obtain ⟨hball_sub, hsub_ball⟩ :=
    ball_subset_and_subset_ball_of_frontier_subset_annulus hGo hGsc hGne h0G
      (one_div_pos.mpr h1pε_pos) h1pε_pos hfr
  have h_upper : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖h w‖ ≤ (1 + ε) * ‖w‖ := fun w hw ↦ by
    have hmaps : Set.MapsTo h (Metric.ball 0 1) (Metric.closedBall (h 0) (1 + ε)) := fun u hu ↦ by
      rw [hh0]
      exact ball_subset_closedBall (hsub_ball (hh_bij.mapsTo hu))
    have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hh_diff hmaps hw
    simpa [hh0, dist_zero_right] using hsch
  let hinv : ℂ → ℂ := Function.invFunOn h (Metric.ball 0 1)
  have hhinv_diff : DifferentiableOn ℂ hinv (Metric.ball 0 (1 / (1 + ε))) := by
    have hd := DifferentiableOn.invFunOn hh_diff isOpen_ball hh_bij.injOn
    rw [hh_bij.image_eq] at hd
    exact hd.mono hball_sub
  have hhinv0 : hinv 0 = 0 := by
    simpa [hinv, hh0] using hh_bij.injOn.leftInvOn_invFunOn (mem_ball_self one_pos)
  have hhinv_bound : ∀ u ∈ Metric.ball (0 : ℂ) (1 / (1 + ε)), ‖hinv u‖ ≤ (1 + ε) * ‖u‖ :=
    fun u hu ↦ by
      have hmaps : Set.MapsTo hinv (Metric.ball 0 (1 / (1 + ε))) (Metric.closedBall (hinv 0) 1) :=
        fun v hv ↦ by
          rw [hhinv0]
          exact ball_subset_closedBall (hh_bij.surjOn.mapsTo_invFunOn (hball_sub hv))
      have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hhinv_diff hmaps hu
      simpa [hhinv0, dist_zero_right, one_div_one_div] using hsch
  have h_lower : ∀ w ∈ Metric.ball (0 : ℂ) 1, (1 / (1 + ε)) * ‖w‖ ≤ ‖h w‖ := fun w hw ↦ by
    rcases lt_or_ge ‖h w‖ (1 / (1 + ε)) with hlt | hge
    · have hw_inv : hinv (h w) = w := hh_bij.injOn.leftInvOn_invFunOn hw
      have hbd := hhinv_bound (h w) (mem_ball_zero_iff.mpr hlt)
      rw [hw_inv] at hbd
      rwa [one_div, inv_mul_le_iff₀ h1pε_pos]
    · have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have h1 : (1 / (1 + ε)) * ‖w‖ ≤ 1 / (1 + ε) :=
        mul_le_of_le_one_right (one_div_pos.mpr h1pε_pos).le hw_lt.le
      exact h1.trans hge
  have hderiv_upper : ‖deriv h 0‖ ≤ 1 + ε := by
    have hmaps : Set.MapsTo h (Metric.ball 0 1) (Metric.closedBall (h 0) (1 + ε)) := fun u hu ↦ by
      rw [hh0]
      exact ball_subset_closedBall (hsub_ball (hh_bij.mapsTo hu))
    simpa using Complex.norm_deriv_le_div_of_mapsTo_ball hh_diff hmaps one_pos
  have hderiv_lower : 1 / (1 + ε) ≤ ‖deriv h 0‖ := by
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hinv_d := TauCeti.hasDerivAt_invFunOn hh_diff isOpen_ball hh_bij.injOn h0_mem
    rw [hh0] at hinv_d
    have hmaps : Set.MapsTo hinv (Metric.ball 0 (1 / (1 + ε))) (Metric.closedBall (hinv 0) 1) :=
      fun v hv ↦ by
        rw [hhinv0]
        exact ball_subset_closedBall (hh_bij.surjOn.mapsTo_invFunOn (hball_sub hv))
    have hsch :=
      Complex.norm_deriv_le_div_of_mapsTo_ball hhinv_diff hmaps (one_div_pos.mpr h1pε_pos)
    rw [show deriv hinv 0 = (deriv h 0)⁻¹ from hinv_d.deriv, norm_inv, one_div_one_div] at hsch
    have hd0_pos : 0 < ‖deriv h 0‖ :=
      norm_pos_iff.mpr (TauCeti.deriv_ne_zero_of_injOn hh_diff isOpen_ball hh_bij.injOn h0_mem)
    rw [inv_eq_one_div, div_le_iff₀ hd0_pos] at hsch
    rw [div_le_iff₀ h1pε_pos]
    linarith
  let q : ℂ → ℂ := dslope h 0
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hh_diff
  have hq_bounds : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 / (1 + ε) ≤ ‖q w‖ ∧ ‖q w‖ ≤ 1 + ε := fun w hw ↦ by
    rcases eq_or_ne w 0 with rfl | hw0
    · dsimp [q]
      rw [dslope_same]
      exact ⟨hderiv_lower, hderiv_upper⟩
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hqw : q w = h w / w := by
        simp [q, dslope_of_ne _ hw0, slope_def_field, hh0, sub_zero]
      rw [hqw, norm_div, le_div_iff₀ hw_pos, div_le_iff₀ hw_pos]
      exact ⟨h_lower w hw, h_upper w hw⟩
  have hq_ne_zero : (0 : ℂ) ∉ q '' Metric.ball 0 1 := by
    rintro ⟨w, hw, hqw⟩
    have hlow := (hq_bounds w hw).1
    rw [hqw, norm_zero] at hlow
    linarith [one_div_pos.mpr h1pε_pos]
  obtain ⟨L, hL_diff, hL_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    isSimplyConnected_unitBall isOpen_ball hq_diff hq_ne_zero
  let g : ℂ → ℂ := fun w ↦ L w - ((L 0).im : ℂ) * Complex.I
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hL_diff.sub_const _
  have him_factor : Complex.exp (((L 0).im : ℂ) * Complex.I) = 1 := by
    have hL0 : Complex.exp (L 0) = deriv h 0 := by
      simpa [q, dslope_same] using hL_exp h0_mem
    have hL0_im : (Complex.exp (L 0)).im = 0 := by rw [hL0, hhd_im]
    have hL0_re : 0 < (Complex.exp (L 0)).re := by rw [hL0]; exact hhd_re
    rw [Complex.exp_im] at hL0_im
    rw [Complex.exp_re] at hL0_re
    have hsin : Real.sin (L 0).im = 0 := (mul_eq_zero.mp hL0_im).resolve_left (Real.exp_pos _).ne'
    have hcos_pos : 0 < Real.cos (L 0).im := pos_of_mul_pos_right hL0_re (Real.exp_pos _).le
    have hcos_sq : Real.cos (L 0).im ^ 2 = 1 := by
      have hid := Real.sin_sq_add_cos_sq (L 0).im
      rw [hsin] at hid
      linarith
    have hcos : Real.cos (L 0).im = 1 := by nlinarith
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    simp
  have hg_exp : ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (g w) = q w := fun w hw ↦ by
    dsimp [g]
    rw [Complex.exp_sub, him_factor, div_one]
    exact hL_exp hw
  have hg_re : ∀ w ∈ Metric.ball (0 : ℂ) 1, |(g w).re| < ε := fun w hw ↦ by
    have hnorm_exp : ‖q w‖ = Real.exp (g w).re := by
      rw [← hg_exp w hw, Complex.norm_exp]
    have hre_eq : (g w).re = Real.log ‖q w‖ := by
      rw [hnorm_exp, Real.log_exp]
    have hlog_lt : Real.log (1 + ε) < ε := by
      have hexp : 1 + ε < Real.exp ε := by
        simpa [add_comm] using Real.add_one_lt_exp hε.ne'
      rw [Real.log_lt_iff_lt_exp h1pε_pos]
      exact hexp
    obtain ⟨hlow, hup⟩ := hq_bounds w hw
    have hq_pos : 0 < ‖q w‖ := (one_div_pos.mpr h1pε_pos).trans_le hlow
    have hlog_up : (g w).re ≤ Real.log (1 + ε) := by
      rw [hre_eq]
      exact Real.log_le_log hq_pos hup
    have hlog_low : -Real.log (1 + ε) ≤ (g w).re := by
      rw [hre_eq, ← Real.log_inv, ← one_div]
      exact Real.log_le_log (one_div_pos.mpr h1pε_pos) hlow
    rw [abs_lt]
    constructor <;> linarith
  have hg_im0 : (g 0).im = 0 := by simp [g]
  have hr_ge : 0 ≤ r := hr.1
  have hr_lt : r < 1 := hr.2
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have h1pr_pos : 0 < 1 + r := by linarith
  have hlog_r_nn : 0 ≤ Real.log ((1 + r) / (1 - r)) :=
    Real.log_nonneg ((one_le_div h1mr_pos).mpr (by linarith))
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [hh0, sub_zero, norm_zero]
    positivity
  have hz_le_r : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz_le_r.trans_lt hr_lt)
  have h1mz_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (hz_le_r.trans_lt hr_lt)
  have hlog_mono : Real.log ((1 + ‖z‖) / (1 - ‖z‖)) ≤ Real.log ((1 + r) / (1 - r)) := by
    refine Real.log_le_log (div_pos (by linarith [norm_nonneg z]) h1mz_pos) ?_
    rw [div_le_div_iff₀ h1mz_pos h1mr_pos]
    nlinarith [norm_nonneg z]
  have hw_norm : ‖g z‖ ≤ ε * (1 + 2 / Real.pi * Real.log ((1 + r) / (1 - r))) := by
    have htri : ‖g z‖ ≤ |(g z).re| + |(g z).im| := by
      calc ‖g z‖ = ‖((g z).re : ℂ) + ((g z).im : ℂ) * Complex.I‖ := by
            rw [Complex.re_add_im]
        _ ≤ ‖((g z).re : ℂ)‖ + ‖((g z).im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |(g z).re| + |(g z).im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have hre_le : |(g z).re| ≤ ε := (hg_re z hz_ball).le
    have him_le : |(g z).im| ≤ 2 * ε / Real.pi * Real.log ((1 + r) / (1 - r)) :=
      (abs_im_le_of_abs_re_lt hε hg_diff hg_re hg_im0 hz_ball).trans
        (mul_le_mul_of_nonneg_left hlog_mono (by positivity))
    calc ‖g z‖ ≤ ε + 2 * ε / Real.pi * Real.log ((1 + r) / (1 - r)) := by linarith
      _ = ε * (1 + 2 / Real.pi * Real.log ((1 + r) / (1 - r))) := by ring
  have hexp_bound : ‖Complex.exp (g z) - 1‖ ≤ ‖g z‖ * Real.exp ε := by
    refine (norm_exp_sub_one_le_norm_mul_exp (g z)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    exact max_le hε.le (le_trans (le_abs_self _) (hg_re z hz_ball).le)
  have hhz_eq : h z - z = z * (Complex.exp (g z) - 1) := by
    have hqz : q z = h z / z := by simp [q, dslope_of_ne _ hz0, slope_def_field, hh0, sub_zero]
    rw [hg_exp z hz_ball, hqz]
    field_simp [hz0]
  rw [hhz_eq, norm_mul]
  calc ‖z‖ * ‖Complex.exp (g z) - 1‖
      ≤ ‖z‖ * (‖g z‖ * Real.exp ε) :=
        mul_le_mul_of_nonneg_left hexp_bound (norm_nonneg z)
    _ ≤ r * (ε * (1 + 2 / Real.pi * Real.log ((1 + r) / (1 - r))) * Real.exp ε) :=
        mul_le_mul hz_le_r (mul_le_mul_of_nonneg_right hw_norm (Real.exp_pos ε).le)
          (by positivity) hr_ge
    _ = r * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r) / (1 - r))) := by ring

/-- **Rotated Warschawski near-circle Riemann map estimate:** without assuming `(deriv h 0).im = 0`,
with `u := deriv h 0 / (‖deriv h 0‖ : ℂ)`, every `r ∈ Set.Ico 0 1` and `z ∈ Metric.closedBall 0 r`
satisfies `‖h z - u * z‖ ≤ r * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r) / (1 - r)))`.
-/
theorem norm_sub_unit_mul_id_le_of_frontier_subset_annulus {G : Set ℂ} {h : ℂ → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hGo : IsOpen G) (hGsc : IsSimplyConnected G) (h0G : (0 : ℂ) ∈ G)
    (hfr : frontier G ⊆ openAnnulusAt 0 (1 / (1 + ε)) (1 + ε))
    (hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_bij : Set.BijOn h (Metric.ball 0 1) G) (hh0 : h 0 = 0)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖h z - (deriv h 0 / (‖deriv h 0‖ : ℂ)) * z‖ ≤
      r * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r) / (1 - r))) := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv h 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hh_diff isOpen_ball hh_bij.injOn h0_mem
  have hd0_norm : 0 < ‖deriv h 0‖ := norm_pos_iff.mpr hd0
  let v : ℂ := (deriv h 0)⁻¹ * (‖deriv h 0‖ : ℂ)
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd0_norm.le,
      inv_mul_cancel₀ hd0_norm.ne']
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
  let htilde : ℂ → ℂ := fun w ↦ h (v * w)
  have hrot_bij : Set.BijOn (fun w : ℂ ↦ v * w) (Metric.ball 0 1) (Metric.ball 0 1) := by
    refine ⟨fun w hw ↦ ?_, fun w₁ _ w₂ _ heq ↦ ?_, fun w hw ↦ ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, hv_norm, one_mul]
      exact mem_ball_zero_iff.mp hw
    · exact mul_left_cancel₀ hv_ne heq
    · refine ⟨v⁻¹ * w, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, norm_inv, hv_norm, inv_one, one_mul]
        exact mem_ball_zero_iff.mp hw
      · dsimp only
        rw [← mul_assoc, mul_inv_cancel₀ hv_ne, one_mul]
  have hht_diff : DifferentiableOn ℂ htilde (Metric.ball 0 1) :=
    hh_diff.comp ((differentiableOn_const v).mul differentiableOn_id) hrot_bij.mapsTo
  have hht_bij : Set.BijOn htilde (Metric.ball 0 1) G := hh_bij.comp hrot_bij
  have hht0 : htilde 0 = 0 := by simp [htilde, hh0]
  have hht_deriv : deriv htilde 0 = (‖deriv h 0‖ : ℂ) := by
    have hdh : HasDerivAt h (deriv h 0) (v * 0) := by
      simpa using (hh_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hdrot : HasDerivAt (fun w : ℂ ↦ v * w) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul v
    have hcomp := hdh.comp 0 hdrot
    have hcomp_eq : htilde = h ∘ fun w : ℂ ↦ v * w := rfl
    rw [hcomp_eq, hcomp.deriv]
    dsimp [v]
    field_simp [hd0]
  have hht_im : (deriv htilde 0).im = 0 := by rw [hht_deriv]; simp
  have hht_re : 0 < (deriv htilde 0).re := by rw [hht_deriv]; simpa using hd0_norm
  let w : ℂ := v⁻¹ * z
  have hw_mem : w ∈ Metric.closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, hv_norm, inv_one, one_mul]
    exact mem_closedBall_zero_iff.mp hz
  have hvw : v * w = z := by
    dsimp [w]
    rw [← mul_assoc, mul_inv_cancel₀ hv_ne, one_mul]
  have hw_eq : (deriv h 0 / (‖deriv h 0‖ : ℂ)) * z = w := by
    dsimp [w, v]
    have hnorm_c : (‖deriv h 0‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd0_norm.ne'
    field_simp [hd0, hnorm_c]
  have hbound := norm_sub_id_le_of_frontier_subset_annulus hε hGo hGsc h0G hfr hht_diff hht_bij
    hht0 hht_im hht_re hr hw_mem
  simpa [htilde, hvw, hw_eq] using hbound

end WarschawskiForward

/-! ### 4. Inverse Near-Circle Riemann Mapping Approximation -/

section WarschawskiInverse

private lemma exp_neg_two_lt_one_seventh : Real.exp (-2) < 1 / 7 := by
  have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp2 : (7 : ℝ) < Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [h2]
    nlinarith
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by norm_num) hexp2

private lemma warschawski_key_ineq {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.exp (-2))) :
    let r₀ : ℝ := 1 - 2 * ε
    let L : ℝ := Real.log (1 / ε)
    0 < r₀ ∧ r₀ < 1 ∧ 2 < L ∧
      r₀ * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀))) <
        ε * (3 * L - 2) := by
  intro r₀ L
  have hε0 : 0 < ε := hε.1
  have hε_exp : ε < Real.exp (-2) := hε.2
  have hε_lt : ε < 1 / 7 := hε_exp.trans exp_neg_two_lt_one_seventh
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hL_gt : 2 < L := by
    have hlt : Real.exp 2 < 1 / ε := by
      rw [lt_div_iff₀ hε0]
      calc Real.exp 2 * ε < Real.exp 2 * Real.exp (-2) :=
            mul_lt_mul_of_pos_left hε_exp (Real.exp_pos 2)
        _ = 1 := by rw [← Real.exp_add]; simp
    have hlog := Real.log_lt_log (Real.exp_pos 2) hlt
    simpa [L, Real.log_exp] using hlog
  have hexp_ε : Real.exp ε < 7 / 6 := by
    have hadd : -ε + 1 < Real.exp (-ε) := Real.add_one_lt_exp (neg_ne_zero.mpr hε0.ne')
    rw [Real.exp_neg] at hadd
    have h1mε : 0 < 1 - ε := by linarith
    have hinv : Real.exp ε < (1 - ε)⁻¹ := by
      rw [lt_inv_comm₀ (Real.exp_pos ε) h1mε]
      linarith
    have hinv2 : (1 - ε)⁻¹ < 7 / 6 := by
      have h67 : (6 / 7 : ℝ) < 1 - ε := by linarith
      calc (1 - ε)⁻¹ < (6 / 7 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h67
        _ = 7 / 6 := by norm_num
    exact hinv.trans hinv2
  have hlog_cmp : Real.log ((1 + r₀) / (1 - r₀)) < L := by
    have h1mε : 0 < 1 - ε := by linarith
    have hratio : (1 + r₀) / (1 - r₀) = (1 - ε) / ε := by
      dsimp [r₀]
      field_simp [hε0.ne']
      ring
    rw [hratio]
    refine Real.log_lt_log (div_pos h1mε hε0) ?_
    exact div_lt_div_of_pos_right (by linarith) hε0
  have hlog_nn : 0 ≤ Real.log ((1 + r₀) / (1 - r₀)) := by
    refine Real.log_nonneg ((one_le_div (sub_pos.mpr hr₀_lt)).mpr ?_)
    dsimp [r₀]
    linarith
  have h2pi_lt : 2 / Real.pi < 2 / 3 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_three
  have hbracket_lt :
      1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀)) < 1 + 2 / 3 * L := by
    have h1 : 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀)) ≤ 2 / Real.pi * L :=
      mul_le_mul_of_nonneg_left hlog_cmp.le (by positivity)
    have h2 : 2 / Real.pi * L < 2 / 3 * L :=
      mul_lt_mul_of_pos_right h2pi_lt (by linarith)
    linarith
  have hbracket_pos : 0 < 1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀)) := by positivity
  have hmain_factor :
      r₀ * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀))) < 3 * L - 2 := by
    have h1 : r₀ * Real.exp ε < 1 * (7 / 6) :=
      mul_lt_mul' hr₀_lt.le hexp_ε (Real.exp_pos ε).le (by norm_num)
    have h2 :
        r₀ * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀))) <
          (7 / 6) * (1 + 2 / 3 * L) := by
      calc r₀ * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀)))
          < (7 / 6) * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀))) :=
            mul_lt_mul_of_pos_right (by linarith) hbracket_pos
        _ < (7 / 6) * (1 + 2 / 3 * L) :=
            mul_lt_mul_of_pos_left hbracket_lt (by norm_num)
    linarith
  refine ⟨hr₀_pos, hr₀_lt, hL_gt, ?_⟩
  calc r₀ * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀)))
      = ε * (r₀ * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀)))) := by ring
    _ < ε * (3 * L - 2) := mul_lt_mul_of_pos_left hmain_factor hε0

/-- **Inverse near-circle Riemann map estimate (strict):** under the hypotheses of
`Complex.norm_sub_id_le_of_frontier_subset_annulus` with `ε ∈ Set.Ioo 0 (Real.exp (-2))`,
for every `z : ℂ` with `‖z‖ < 1 - 3 * ε * Real.log (1 / ε)`, we have `z ∈ G` and
`‖Function.invFunOn h (Metric.ball 0 1) z - z‖ < 3 * ε * Real.log (1 / ε)`. -/
theorem norm_invFun_sub_id_lt_of_frontier_subset_annulus {G : Set ℂ} {h : ℂ → ℂ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-2)))
    (hGo : IsOpen G) (hGsc : IsSimplyConnected G) (h0G : (0 : ℂ) ∈ G)
    (hfr : frontier G ⊆ openAnnulusAt 0 (1 / (1 + ε)) (1 + ε))
    (hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_bij : Set.BijOn h (Metric.ball 0 1) G) (hh0 : h 0 = 0)
    (hhd_im : (deriv h 0).im = 0) (hhd_re : 0 < (deriv h 0).re)
    {z : ℂ} (hz : ‖z‖ < 1 - 3 * ε * Real.log (1 / ε)) :
    z ∈ G ∧ ‖Function.invFunOn h (Metric.ball 0 1) z - z‖ < 3 * ε * Real.log (1 / ε) := by
  set r₀ : ℝ := 1 - 2 * ε
  set L : ℝ := Real.log (1 / ε)
  obtain ⟨hr₀_pos, hr₀_lt, hL_gt, hkey⟩ := warschawski_key_ineq hε
  have hε0 : 0 < ε := hε.1
  have hr₀_mem : r₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨hr₀_pos.le, hr₀_lt⟩
  have hz_r₀ : ‖z‖ < r₀ := by
    have : 2 * ε < 3 * ε * L := by nlinarith
    dsimp [r₀]
    linarith
  have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) r₀, ‖(w - z) - (h w - z)‖ < ‖w - z‖ := by
    intro w hw
    have hw_norm : ‖w‖ = r₀ := mem_sphere_zero_iff_norm.mp hw
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) r₀ := sphere_subset_closedBall hw
    have hwar := norm_sub_id_le_of_frontier_subset_annulus hε0 hGo hGsc h0G hfr hh_diff hh_bij
      hh0 hhd_im hhd_re hr₀_mem hw_cb
    have hlt_gap : r₀ * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀))) <
        r₀ - ‖z‖ := by
      have hr₀_eq : r₀ - (1 - 3 * ε * L) = ε * (3 * L - 2) := by
        dsimp [r₀]; ring
      linarith
    have htri : r₀ - ‖z‖ ≤ ‖w - z‖ := by
      rw [← hw_norm]
      exact norm_sub_norm_le w z
    calc ‖(w - z) - (h w - z)‖ = ‖h w - w‖ := by
          rw [show (w - z) - (h w - z) = -(h w - w) by ring, norm_neg]
      _ ≤ r₀ * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀))) := hwar
      _ < r₀ - ‖z‖ := hlt_gap
      _ ≤ ‖w - z‖ := htri
  have hana_sub : AnalyticOnNhd ℂ (fun w : ℂ ↦ w - z) (Metric.closedBall 0 r₀) :=
    analyticOnNhd_id.sub analyticOnNhd_const
  have hana_h : AnalyticOnNhd ℂ (fun w : ℂ ↦ h w - z) (Metric.closedBall 0 r₀) := by
    have hana := (hh_diff.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hr₀_lt)
    exact hana.sub analyticOnNhd_const
  have hex_lin : ∃ w ∈ Metric.ball (0 : ℂ) r₀, w - z = 0 :=
    ⟨z, mem_ball_zero_iff.mpr hz_r₀, sub_self z⟩
  obtain ⟨w, hw_ball, hw_zero⟩ :=
    (TauCeti.rouche_exists_eq_zero_iff hana_sub hana_h hsphere).mp hex_lin
  have hw_eq : h w = z := sub_eq_zero.mp hw_zero
  have hw_unit : w ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr₀_lt.le hw_ball
  have hzG : z ∈ G := hw_eq ▸ hh_bij.mapsTo hw_unit
  have hinv_eq : Function.invFunOn h (Metric.ball 0 1) z = w := by
    rw [← hw_eq]
    exact hh_bij.injOn.leftInvOn_invFunOn hw_unit
  refine ⟨hzG, ?_⟩
  rw [hinv_eq, ← hw_eq, norm_sub_rev]
  have hwar_w := norm_sub_id_le_of_frontier_subset_annulus hε0 hGo hGsc h0G hfr hh_diff hh_bij
    hh0 hhd_im hhd_re hr₀_mem (ball_subset_closedBall hw_ball)
  have hlt_3 : ε * (3 * L - 2) < 3 * ε * L := by linarith
  have hlt_main :
      r₀ * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀))) < 3 * ε * L :=
    hkey.trans hlt_3
  exact hwar_w.trans_lt hlt_main

/-- **Inverse near-circle Riemann map estimate (non-strict):** under the hypotheses of
`Complex.norm_invFun_sub_id_lt_of_frontier_subset_annulus`, for every `z : ℂ` with
`‖z‖ < 1 - 3 * ε * Real.log (1 / ε)`, we have `z ∈ G` and
`‖Function.invFunOn h (Metric.ball 0 1) z - z‖ ≤ 3 * ε * Real.log (1 / ε)`. -/
theorem norm_invFun_sub_id_le_of_frontier_subset_annulus {G : Set ℂ} {h : ℂ → ℂ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-2)))
    (hGo : IsOpen G) (hGsc : IsSimplyConnected G) (h0G : (0 : ℂ) ∈ G)
    (hfr : frontier G ⊆ openAnnulusAt 0 (1 / (1 + ε)) (1 + ε))
    (hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_bij : Set.BijOn h (Metric.ball 0 1) G) (hh0 : h 0 = 0)
    (hhd_im : (deriv h 0).im = 0) (hhd_re : 0 < (deriv h 0).re)
    {z : ℂ} (hz : ‖z‖ < 1 - 3 * ε * Real.log (1 / ε)) :
    z ∈ G ∧ ‖Function.invFunOn h (Metric.ball 0 1) z - z‖ ≤ 3 * ε * Real.log (1 / ε) :=
  let ⟨hzG, hlt⟩ := norm_invFun_sub_id_lt_of_frontier_subset_annulus hε hGo hGsc h0G hfr
    hh_diff hh_bij hh0 hhd_im hhd_re hz
  ⟨hzG, hlt.le⟩

/-- **Rotated inverse near-circle Riemann map estimate:** without assuming `(deriv h 0).im = 0`,
for `ε ∈ Set.Ioo 0 (Real.exp (-2))` and `‖z‖ < 1 - 3 * ε * Real.log (1 / ε)`, we have `z ∈ G` and
`‖Function.invFunOn h (Metric.ball 0 1) z - ((deriv h 0)⁻¹ * (‖deriv h 0‖ : ℂ)) * z‖ <
  3 * ε * Real.log (1 / ε)`. -/
theorem norm_invFun_sub_unit_mul_id_lt_of_frontier_subset_annulus {G : Set ℂ} {h : ℂ → ℂ}
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.exp (-2)))
    (hGo : IsOpen G) (hGsc : IsSimplyConnected G) (h0G : (0 : ℂ) ∈ G)
    (hfr : frontier G ⊆ openAnnulusAt 0 (1 / (1 + ε)) (1 + ε))
    (hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_bij : Set.BijOn h (Metric.ball 0 1) G) (hh0 : h 0 = 0)
    {z : ℂ} (hz : ‖z‖ < 1 - 3 * ε * Real.log (1 / ε)) :
    z ∈ G ∧
      ‖Function.invFunOn h (Metric.ball 0 1) z -
        ((deriv h 0)⁻¹ * (‖deriv h 0‖ : ℂ)) * z‖ < 3 * ε * Real.log (1 / ε) := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv h 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hh_diff isOpen_ball hh_bij.injOn h0_mem
  have hd0_norm : 0 < ‖deriv h 0‖ := norm_pos_iff.mpr hd0
  let u : ℂ := (deriv h 0)⁻¹ * (‖deriv h 0‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd0_norm.le,
      inv_mul_cancel₀ hd0_norm.ne']
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  let htilde : ℂ → ℂ := fun w ↦ h (u * w)
  have hrot_bij : Set.BijOn (fun w : ℂ ↦ u * w) (Metric.ball 0 1) (Metric.ball 0 1) := by
    refine ⟨fun w hw ↦ ?_, fun w₁ _ w₂ _ heq ↦ ?_, fun w hw ↦ ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
      exact mem_ball_zero_iff.mp hw
    · exact mul_left_cancel₀ hu_ne heq
    · refine ⟨u⁻¹ * w, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, norm_inv, hu_norm, inv_one, one_mul]
        exact mem_ball_zero_iff.mp hw
      · dsimp only
        rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
  have hht_diff : DifferentiableOn ℂ htilde (Metric.ball 0 1) :=
    hh_diff.comp ((differentiableOn_const u).mul differentiableOn_id) hrot_bij.mapsTo
  have hht_bij : Set.BijOn htilde (Metric.ball 0 1) G := hh_bij.comp hrot_bij
  have hht0 : htilde 0 = 0 := by simp [htilde, hh0]
  have hht_deriv : deriv htilde 0 = (‖deriv h 0‖ : ℂ) := by
    have hdh : HasDerivAt h (deriv h 0) (u * 0) := by
      simpa using (hh_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hdrot : HasDerivAt (fun w : ℂ ↦ u * w) u 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
    have hcomp := hdh.comp 0 hdrot
    have hcomp_eq : htilde = h ∘ fun w : ℂ ↦ u * w := rfl
    rw [hcomp_eq, hcomp.deriv]
    dsimp [u]
    field_simp [hd0]
  have hht_im : (deriv htilde 0).im = 0 := by rw [hht_deriv]; simp
  have hht_re : 0 < (deriv htilde 0).re := by rw [hht_deriv]; simpa using hd0_norm
  obtain ⟨hzG, hinv_lt⟩ := norm_invFun_sub_id_lt_of_frontier_subset_annulus hε hGo hGsc h0G hfr
    hht_diff hht_bij hht0 hht_im hht_re hz
  refine ⟨hzG, ?_⟩
  let wtilde : ℂ := Function.invFunOn htilde (Metric.ball 0 1) z
  have hw_mem : wtilde ∈ Metric.ball (0 : ℂ) 1 := hht_bij.surjOn.mapsTo_invFunOn hzG
  have hz_img : z ∈ htilde '' Metric.ball 0 1 := hht_bij.image_eq.symm ▸ hzG
  have hht_w : htilde wtilde = z := Function.invFunOn_eq hz_img
  have huw_mem : u * wtilde ∈ Metric.ball (0 : ℂ) 1 := hrot_bij.mapsTo hw_mem
  have hh_uw : h (u * wtilde) = z := hht_w
  have hinv_eq : Function.invFunOn h (Metric.ball 0 1) z = u * wtilde := by
    rw [← hh_uw]
    exact hh_bij.injOn.leftInvOn_invFunOn huw_mem
  rw [hinv_eq, show u * wtilde - u * z = u * (wtilde - z) by ring, norm_mul, hu_norm, one_mul]
  exact hinv_lt

end WarschawskiInverse

/-! ### 5. Non-Vacuity and Normalization-Sharpness Witnesses -/

section Witnesses

private lemma frontier_ball_subset_annulus_one {ε : ℝ} (hε : 0 < ε) :
    frontier (Metric.ball (0 : ℂ) 1) ⊆ openAnnulusAt 0 (1 / (1 + ε)) (1 + ε) := by
  intro z hz
  rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hz
  rw [mem_openAnnulusAt, sub_zero, hz]
  have h1pε : 1 < 1 + ε := by linarith
  exact ⟨(div_lt_one (by linarith)).mpr h1pε, h1pε⟩

/-- **Joint non-vacuity witness (`h = id` on `Metric.ball 0 1`):** for every `ε > 0`, the
identity map on `Metric.ball 0 1` satisfies all hypotheses of
`Complex.norm_sub_id_le_of_frontier_subset_annulus`, and when `ε ∈ Set.Ioo 0 (Real.exp (-2))` it
satisfies all hypotheses of `Complex.norm_invFun_sub_id_lt_of_frontier_subset_annulus` with
`Function.invFunOn id (Metric.ball 0 1) z = z`. -/
theorem warschawski_id_witness {ε : ℝ} (hε : 0 < ε) :
    IsOpen (Metric.ball (0 : ℂ) 1) ∧ IsSimplyConnected (Metric.ball (0 : ℂ) 1) ∧
      (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
      frontier (Metric.ball (0 : ℂ) 1) ⊆ openAnnulusAt 0 (1 / (1 + ε)) (1 + ε) ∧
      DifferentiableOn ℂ (id : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) ∧
      Set.BijOn (id : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
      (id : ℂ → ℂ) 0 = 0 ∧ (deriv (id : ℂ → ℂ) 0).im = 0 ∧ 0 < (deriv (id : ℂ → ℂ) 0).re ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        Function.invFunOn (id : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) z = z) := by
  refine ⟨isOpen_ball, isSimplyConnected_unitBall, mem_ball_self one_pos,
    frontier_ball_subset_annulus_one hε, differentiableOn_id, Set.bijOn_id _, rfl, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro z hz
    exact (Set.bijOn_id (Metric.ball (0 : ℂ) 1)).injOn.leftInvOn_invFunOn hz

/-- **Non-identity positive witness (`h(z) = (1 + ε / 2) * z`):** for
`ε ∈ Set.Ioo 0 (Real.exp (-2))`,
the scaled disc `G = Metric.ball 0 (1 + ε / 2)` and map `h(z) = (1 + ε / 2) * z` satisfy all
hypotheses of `Complex.norm_sub_id_le_of_frontier_subset_annulus` and
`Complex.norm_invFun_sub_id_lt_of_frontier_subset_annulus`, with explicit nonvanishing approximation
error `(ε / 2) * ‖z‖`. -/
theorem warschawski_scaled_disc_witness {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.exp (-2))) :
    let R : ℝ := 1 + ε / 2
    let G : Set ℂ := Metric.ball 0 R
    let h : ℂ → ℂ := fun z ↦ (R : ℂ) * z
    IsOpen G ∧ IsSimplyConnected G ∧ (0 : ℂ) ∈ G ∧
      frontier G ⊆ openAnnulusAt 0 (1 / (1 + ε)) (1 + ε) ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ Set.BijOn h (Metric.ball 0 1) G ∧
      h 0 = 0 ∧ (deriv h 0).im = 0 ∧ 0 < (deriv h 0).re ∧
      ∀ z : ℂ, ‖h z - z‖ = (ε / 2) * ‖z‖ := by
  intro R G h
  have hε0 : 0 < ε := hε.1
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR_gt : 1 < R := by dsimp [R]; linarith
  have hR_lt : R < 1 + ε := by dsimp [R]; linarith
  have hGsc : IsSimplyConnected G := by
    have : ContractibleSpace G :=
      (convex_ball (0 : ℂ) R).contractibleSpace ⟨0, mem_ball_self hR_pos⟩
    exact SimplyConnectedSpace.ofContractible _
  have hfr : frontier G ⊆ openAnnulusAt 0 (1 / (1 + ε)) (1 + ε) := by
    intro z hz
    rw [frontier_ball (0 : ℂ) hR_pos.ne', mem_sphere_zero_iff_norm] at hz
    rw [mem_openAnnulusAt, sub_zero, hz]
    have hlow : 1 / (1 + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact ⟨hlow.trans hR_gt, hR_lt⟩
  have hbij : Set.BijOn h (Metric.ball 0 1) G := by
    refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ heq ↦ ?_, fun w hw ↦ ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      have hz1 := mem_ball_zero_iff.mp hz
      simpa using mul_lt_mul_of_pos_left hz1 hR_pos
    · exact mul_left_cancel₀ (ofReal_ne_zero.mpr hR_pos.ne') heq
    · refine ⟨w / (R : ℂ), ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
          div_lt_one hR_pos]
        exact mem_ball_zero_iff.mp hw
      · simp [h, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hR_pos.ne')]
  have hderiv : deriv h 0 = (R : ℂ) := by
    have hd : HasDerivAt h (R : ℂ) 0 := by
      simpa [h] using (hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)
    exact hd.deriv
  refine ⟨isOpen_ball, hGsc, mem_ball_self hR_pos, hfr,
    (differentiableOn_const (R : ℂ)).mul differentiableOn_id, hbij, by simp [h],
    by rw [hderiv]; simp, by rw [hderiv]; simpa using hR_pos, fun z ↦ ?_⟩
  have hsub : h z - z = ((ε / 2 : ℝ) : ℂ) * z := by
    dsimp [h, R]
    push_cast
    ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Normalization-sharpness counterexample (`h(z) = Complex.I * z`):** the rotation
`h(z) = Complex.I * z` on `G = Metric.ball 0 1` satisfies `0 < Complex.arg (deriv h 0)` (namely
`Complex.arg (deriv h 0) = Real.pi / 2 > 0`) and
`frontier G ⊆ openAnnulusAt 0 (1 / (1 + ε)) (1 + ε)`
for every `ε > 0`, yet at `z = 1 / 2 ∈ closedBall 0 (1 / 2)` we have
`‖h (1 / 2) - 1 / 2‖ = Real.sqrt 2 / 2`, strictly exceeding Warschawski's bound
`(1 / 2) * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + 1 / 2) / (1 - 1 / 2)))` for all
`ε ∈ Set.Ioc 0 (1 / 10)`. -/
theorem warschawski_arg_pos_counterexample :
    let h : ℂ → ℂ := fun z ↦ Complex.I * z
    let G : Set ℂ := Metric.ball 0 1
    IsOpen G ∧ IsSimplyConnected G ∧ (0 : ℂ) ∈ G ∧
      (∀ ε > 0, frontier G ⊆ openAnnulusAt 0 (1 / (1 + ε)) (1 + ε)) ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ Set.BijOn h (Metric.ball 0 1) G ∧
      h 0 = 0 ∧ 0 < Complex.arg (deriv h 0) ∧
      ‖h (1 / 2) - 1 / 2‖ = Real.sqrt 2 / 2 ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 10),
        (1 / 2 : ℝ) * ε * Real.exp ε *
          (1 + 2 / Real.pi * Real.log ((1 + 1 / 2) / (1 - 1 / 2))) < ‖h (1 / 2) - 1 / 2‖ := by
  intro h G
  have hbij : Set.BijOn h (Metric.ball 0 1) G := by
    refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ heq ↦ ?_, fun w hw ↦ ?_⟩
    · simpa [h, G, mem_ball_zero_iff] using mem_ball_zero_iff.mp hz
    · exact mul_left_cancel₀ Complex.I_ne_zero heq
    · refine ⟨-Complex.I * w, ?_, ?_⟩
      · simpa [G, mem_ball_zero_iff] using mem_ball_zero_iff.mp hw
      · simp [h, ← mul_assoc]
  have hderiv : deriv h 0 = Complex.I := by
    have hd : HasDerivAt h Complex.I 0 := by
      simpa [h] using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I
    exact hd.deriv
  have hnorm_half : ‖h (1 / 2) - 1 / 2‖ = Real.sqrt 2 / 2 := by
    have hval : h (1 / 2) - 1 / 2 = ((-1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp [h]
      apply Complex.ext <;> simp
      norm_num
    rw [hval, Complex.norm_def, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero,
      add_im, zero_add, mul_one, mul_im]
    rw [show (-1 / 2 : ℝ) * (-1 / 2) + 1 / 2 * (1 / 2) = 2 / 4 by norm_num,
      Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine ⟨isOpen_ball, isSimplyConnected_unitBall, mem_ball_self one_pos,
    fun _ hε ↦ frontier_ball_subset_annulus_one hε,
    (differentiableOn_const Complex.I).mul differentiableOn_id, hbij, by simp [h],
    by rw [hderiv, Complex.arg_I]; exact half_pos Real.pi_pos, hnorm_half, fun ε ⟨hε0, hε10⟩ ↦ ?_⟩
  rw [hnorm_half]
  have hratio : ((1 + 1 / 2 : ℝ) / (1 - 1 / 2)) = 3 := by norm_num
  rw [hratio]
  have hlog3 : Real.log 3 < 1.1 := Real.log_three_lt_d9.trans (by norm_num)
  have h2pi : 2 / Real.pi < 2 / 3 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_three
  have hbracket : 1 + 2 / Real.pi * Real.log 3 < 2 := by
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h1 : 2 / Real.pi * Real.log 3 < 2 / 3 * 1.1 :=
      mul_lt_mul'' h2pi hlog3 (by positivity) hlog3_pos.le
    linarith
  have hexp_ε : Real.exp ε < 10 / 9 := by
    have hadd : -ε + 1 < Real.exp (-ε) := Real.add_one_lt_exp (neg_ne_zero.mpr hε0.ne')
    rw [Real.exp_neg] at hadd
    have h1mε : 0 < 1 - ε := by linarith
    have hinv : Real.exp ε < (1 - ε)⁻¹ := by
      rw [lt_inv_comm₀ (Real.exp_pos ε) h1mε]
      linarith
    have hinv2 : (1 - ε)⁻¹ ≤ 10 / 9 := by
      have h910 : (9 / 10 : ℝ) ≤ 1 - ε := by linarith
      calc (1 - ε)⁻¹ ≤ (9 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h910
        _ = 10 / 9 := by norm_num
    exact hinv.trans_le hinv2
  have hbound : (1 / 2 : ℝ) * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log 3) < 1 / 5 := by
    have h1 : (1 / 2 : ℝ) * ε * Real.exp ε < (1 / 2) * (1 / 10) * (10 / 9) := by
      have h1a : (1 / 2 : ℝ) * ε ≤ 1 / 2 * (1 / 10) := by linarith
      exact mul_lt_mul' h1a hexp_ε (Real.exp_pos ε).le (by positivity)
    have h2 : (1 / 2 : ℝ) * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log 3) <
        ((1 / 2) * (1 / 10) * (10 / 9)) * 2 :=
      mul_lt_mul'' h1 hbracket (by positivity) (by positivity)
    linarith
  have hsqrt : (1 / 5 : ℝ) < Real.sqrt 2 / 2 := by
    rw [lt_div_iff₀ (by norm_num), show (1 / 5 : ℝ) * 2 = 2 / 5 by norm_num,
      Real.lt_sqrt (by norm_num)]
    norm_num
  exact hbound.trans hsqrt

end Witnesses

end Complex
