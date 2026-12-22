module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.MvPolynomial

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Multivariate Hurwitz Zero-Free Theorem and Polynomial Limits

This module lifts the one-variable Hurwitz zero-free theorem (`TauCeti.hurwitz`) from `ℂ` to
arbitrary complex normed spaces via complex-line slicing, and derives the identity,
compact-uniform convergence, and Hurwitz zero-free theorems for multivariate polynomials in
`MvPolynomial ι ℂ`. Layer 1 (`Mathlib.Topology.Algebra.MvPolynomial`) already provides
`MvPolynomial.continuous_eval`, which is re-exported via `public import`.

## Main declarations

* `Complex.forall_eq_of_eventuallyEq_nhds_of_tendstoLocallyUniformlyOn`,
  `Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn`: identity principles on open
  preconnected subsets of arbitrary complex normed spaces (without completeness or
  finite-dimensionality).
* `Complex.hurwitz_forall_ne_or_forall_eq`, `Complex.hurwitz_forall_ne_or_forall_eq_zero`,
  `Complex.hurwitz_forall_ne`: multivariate Hurwitz theorem for an omitted value `v : ℂ` (and
  `v = 0`) on arbitrary complex normed spaces.
* `Complex.hurwitz_eventually_exists_eq`, `Complex.hurwitz_eventually_exists_eq_zero`:
  approximation of values and zeros of a non-constant locally uniform limit.
* `Complex.hurwitz_forall_ne_or_forall_eq_of_tendstoUniformlyOn_isCompact`,
  `Complex.hurwitz_of_tendstoUniformlyOn_isCompact`: compact-uniform convergence wrappers on
  locally compact complex normed spaces.
* `MvPolynomial.differentiable_eval`: Fréchet differentiability of `fun z ↦ MvPolynomial.eval z f`
  for `f : MvPolynomial ι 𝕜` with `[Finite ι]` and `[NontriviallyNormedField 𝕜]`.
* `MvPolynomial.eq_of_eval_eq_on_nonempty_open`,
  `MvPolynomial.eq_zero_of_eval_eq_zero_on_nonempty_open`,
  `MvPolynomial.eq_C_of_eval_eq_const_on_nonempty_open`: polynomial identity theorems on nonempty
  open sets for arbitrary index type `ι` and `[NontriviallyNormedField 𝕜]`.
* `MvPolynomial.totalDegree_le_of_tendsto_coeff`,
  `MvPolynomial.tendstoUniformlyOn_eval_of_support_subset`,
  `MvPolynomial.tendstoUniformlyOn_eval_of_totalDegree_le`: closedness of total-degree bounds and
  compact-uniform convergence of polynomial evaluations.
* `MvPolynomial.hurwitz_eval_of_tendstoLocallyUniformlyOn`,
  `MvPolynomial.hurwitz_eval_eq_C_or_forall_ne`, `MvPolynomial.hurwitz_eval`,
  `MvPolynomial.eq_C_or_forall_eval_ne_of_totalDegree_le`,
  `MvPolynomial.eq_zero_or_forall_eval_ne_zero_of_totalDegree_le`,
  `MvPolynomial.eq_zero_or_forall_eval_ne_zero_of_support_subset`,
  `MvPolynomial.hurwitz_eval_eventually_exists_eq_zero`: Hurwitz theorems for `MvPolynomial ι ℂ`.
* `Complex.not_hurwitz_real_univariate`, `MvPolynomial.not_hurwitz_real_univariate`,
  `Complex.not_hurwitz_real_differentiable_on_complex`, `Complex.not_hurwitz_disconnected`,
  `Complex.exists_hurwitz_nonvanishing_and_zero_on_polydisc`: sharpness counterexamples (including
  $x^2 + 1 / (k + 1)$ over $\mathbb{R}$) and non-vacuity witnesses on the unit polydisc in
  $\mathbb{C}^2$.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Complex

/-! ### Identity principle and Hurwitz's theorem on complex normed spaces -/

section Helpers

private lemma neBot_of_frequently {α : Type*} {l : Filter α} {p : α → Prop}
    (h : ∃ᶠ x in l, p x) : l.NeBot :=
  neBot_iff.mpr fun hl ↦ by simp [hl] at h

private lemma complexLine_radius_gt_one {E : Type*} [NormedAddCommGroup E] {z₁ w u : E} {ρ : ℝ}
    (hsum : ‖w - z₁‖ + ‖u - w‖ < ρ) (hne : u ≠ w) :
    1 < (ρ - ‖w - z₁‖) / ‖u - w‖ := by
  have hpos : 0 < ‖u - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [one_lt_div hpos]
  linarith

end Helpers

section NormedSpace

variable {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {l : Filter κ} {Ω : Set E} {F : κ → E → ℂ} {g : E → ℂ}

private lemma complexLine_differentiable (w v : E) :
    Differentiable ℂ (fun t : ℂ ↦ w + t • v) :=
  (differentiable_id.smul_const v).const_add w

private lemma complexLine_mapsTo_ball {z₁ w u : E} {ρ : ℝ} (hne : u ≠ w) :
    MapsTo (fun t : ℂ ↦ w + t • (u - w))
      (ball 0 ((ρ - ‖w - z₁‖) / ‖u - w‖)) (ball z₁ ρ) := by
  have hpos : 0 < ‖u - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  intro t ht
  rw [mem_ball_zero_iff, lt_div_iff₀ hpos] at ht
  rw [mem_ball, dist_eq_norm]
  calc
    ‖w + t • (u - w) - z₁‖ = ‖(w - z₁) + t • (u - w)‖ := by congr 1; abel
    _ ≤ ‖w - z₁‖ + ‖t • (u - w)‖ := norm_add_le _ _
    _ = ‖w - z₁‖ + ‖t‖ * ‖u - w‖ := by rw [norm_smul]
    _ < ρ := by linarith

/-- **Identity principle for locally uniform limits of scalar holomorphic functions.**
If `F i : E → ℂ` are complex differentiable on an open preconnected set `Ω` of an arbitrary complex
normed space `E` for eventually all `i` along a nontrivial filter `l`, and `F i → g` locally
uniformly on `Ω`, then if `g` is constantly `v` on a neighborhood of some `z₀ ∈ Ω`, `g` equals `v`
everywhere on `Ω`. -/
theorem forall_eq_of_eventuallyEq_nhds_of_tendstoLocallyUniformlyOn [l.NeBot]
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    {z₀ : E} {v : ℂ} (hz₀ : z₀ ∈ Ω) (hg : g =ᶠ[𝓝 z₀] fun _ ↦ v) :
    ∀ z ∈ Ω, g z = v := by
  let W : Set E := interior {z ∈ Ω | g z = v}
  have hz₀_W : z₀ ∈ W := mem_interior_iff_mem_nhds.mpr <| by
    filter_upwards [hΩ.mem_nhds hz₀, hg] with z hzΩ hgz using ⟨hzΩ, hgz⟩
  have hcl : closure W ∩ Ω ⊆ W := by
    intro z₁ ⟨hz₁_cl, hz₁_Ω⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ z₁ hz₁_Ω
    have hρ3 : 0 < ρ / 3 := by positivity
    obtain ⟨w, hw_ball, hw_W⟩ := mem_closure_iff_nhds.mp hz₁_cl _
      (isOpen_ball.mem_nhds (mem_ball_self hρ3))
    have hw_ev : g =ᶠ[𝓝 w] fun _ ↦ v := by
      filter_upwards [isOpen_interior.mem_nhds hw_W] with y hy using (interior_subset hy).2
    refine mem_interior_iff_mem_nhds.mpr <|
      mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hρ3)) fun u hu ↦
        ⟨hball (ball_subset_ball (by linarith) hu), ?_⟩
    by_cases huw : u = w
    · exact huw ▸ (interior_subset hw_W).2
    · have hw_norm : ‖w - z₁‖ < ρ / 3 := by simpa [mem_ball, dist_eq_norm] using hw_ball
      have hu_norm : ‖u - z₁‖ < ρ / 3 := by simpa [mem_ball, dist_eq_norm] using hu
      have huw_norm : ‖u - w‖ < 2 * ρ / 3 := by
        calc
          ‖u - w‖ = ‖(u - z₁) - (w - z₁)‖ := by congr 1; abel
          _ ≤ ‖u - z₁‖ + ‖w - z₁‖ := norm_sub_le _ _
          _ < 2 * ρ / 3 := by linarith
      set R : ℝ := (ρ - ‖w - z₁‖) / ‖u - w‖
      have hR : 1 < R := complexLine_radius_gt_one (by linarith) huw
      let φ : ℂ → E := fun t ↦ w + t • (u - w)
      have hφ_diff : Differentiable ℂ φ := complexLine_differentiable w (u - w)
      have hmaps : MapsTo φ (ball 0 R) Ω := (complexLine_mapsTo_ball huw).mono_right hball
      have hFφ : ∀ᶠ i in l, DifferentiableOn ℂ (F i ∘ φ) (ball 0 R) :=
        hF.mono fun i hi ↦ hi.comp hφ_diff.differentiableOn hmaps
      have hconvφ := hconv.comp φ hmaps hφ_diff.continuous.continuousOn
      have hgφ_ana : AnalyticOnNhd ℂ (g ∘ φ) (ball 0 R) :=
        (hconvφ.differentiableOn hFφ isOpen_ball).analyticOnNhd isOpen_ball
      have hφ_nhds : Tendsto φ (𝓝 (0 : ℂ)) (𝓝 w) := by
        simpa [φ] using hφ_diff.continuous.tendsto 0
      have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), (g ∘ φ) t = v :=
        ((hφ_nhds.eventually hw_ev).filter_mono nhdsWithin_le_nhds).frequently
      have h1 : (1 : ℂ) ∈ ball 0 R := by simpa [mem_ball_zero_iff] using hR
      simpa [φ] using hgφ_ana.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self (by linarith)) hfreq h1
  have hsub_union : Ω ⊆ W ∪ (closure W)ᶜ := fun z hz ↦ by
    by_cases hclz : z ∈ closure W
    · exact Or.inl (hcl ⟨hclz, hz⟩)
    · exact Or.inr hclz
  intro z hz
  have hz_not_compl : z ∉ (closure W)ᶜ := fun hzc ↦ by
    obtain ⟨y, _, hyW, hync⟩ := hconn W (closure W)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl hsub_union ⟨z₀, hz₀, hz₀_W⟩ ⟨z, hz, hzc⟩
    exact hync (subset_closure hyW)
  exact (interior_subset (hcl ⟨not_not.mp hz_not_compl, hz⟩)).2

/-- **Identity principle for scalar complex-differentiable maps on arbitrary complex normed
spaces.** On an open preconnected subset `Ω` of any complex normed space `E`, a
complex-differentiable map `g : E → ℂ` equal to `v` on a neighborhood of some `z₀ ∈ Ω` equals `v`
everywhere on `Ω`. -/
theorem forall_eq_of_eventuallyEq_nhds_of_differentiableOn
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hg_diff : DifferentiableOn ℂ g Ω)
    {z₀ : E} {v : ℂ} (hz₀ : z₀ ∈ Ω) (hg : g =ᶠ[𝓝 z₀] fun _ ↦ v) :
    ∀ z ∈ Ω, g z = v :=
  forall_eq_of_eventuallyEq_nhds_of_tendstoLocallyUniformlyOn (l := pure ())
    (F := fun _ ↦ g) hΩ hconn (Eventually.of_forall fun _ ↦ hg_diff)
    (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
      eventually_pure.mpr fun _ _ ↦ by simpa using hε).tendstoLocallyUniformlyOn
    hz₀ hg

/-- **Multivariate Hurwitz theorem for an omitted value, dichotomy form.**
Let `Ω` be an open preconnected subset of an arbitrary complex normed space `E`. If `F i : E → ℂ`
are complex differentiable on `Ω` for eventually all `i` along `l`, `F i → g` locally uniformly on
`Ω`, and `F i` avoids `v : ℂ` on `Ω` frequently along `l`, then either `g` avoids `v` everywhere
on `Ω` or `g` is constantly `v` on `Ω`. -/
theorem hurwitz_forall_ne_or_forall_eq (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω) {v : ℂ}
    (hne : ∃ᶠ i in l, ∀ z ∈ Ω, F i z ≠ v) :
    (∀ z ∈ Ω, g z ≠ v) ∨ (∀ z ∈ Ω, g z = v) := by
  have : l.NeBot := neBot_of_frequently hne
  have hg_cont : ContinuousOn g Ω :=
    hconv.continuousOn (hF.mono fun i hi ↦ hi.continuousOn).frequently
  let Z : Set E := {z ∈ Ω | g z = v}
  let U : Set E := {z ∈ Ω | g z ≠ v}
  have hU_open : IsOpen U := by
    have hEq : U = Ω ∩ g ⁻¹' {v}ᶜ := by ext z; simp [U]
    rw [hEq]
    exact hg_cont.isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl
  have hZ_open : IsOpen Z := by
    rw [Metric.isOpen_iff]
    intro z₀ ⟨hz₀_Ω, hgz₀⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀_Ω
    refine ⟨r, hr, fun w hw ↦ ⟨hball hw, ?_⟩⟩
    by_cases hwz : w = z₀
    · exact hwz ▸ hgz₀
    · have hsum : ‖z₀ - z₀‖ + ‖w - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
      set R : ℝ := (r - ‖z₀ - z₀‖) / ‖w - z₀‖
      have hR : 1 < R := complexLine_radius_gt_one hsum hwz
      let φ : ℂ → E := fun t ↦ z₀ + t • (w - z₀)
      have hφ_diff : Differentiable ℂ φ := complexLine_differentiable z₀ (w - z₀)
      have hmaps : MapsTo φ (ball 0 R) Ω := (complexLine_mapsTo_ball hwz).mono_right hball
      rcases TauCeti.hurwitz_forall_ne_or_forall_eq isOpen_ball
        (convex_ball (0 : ℂ) R).isPreconnected
        (hF.mono fun i hi ↦ hi.comp hφ_diff.differentiableOn hmaps)
        (hconv.comp φ hmaps hφ_diff.continuous.continuousOn)
        (hne.mono fun i hi t ht ↦ hi (φ t) (hmaps ht)) with havoid | hconst
      · exact (havoid 0 (mem_ball_self (by linarith)) (by simpa [φ] using hgz₀)).elim
      · simpa [φ] using hconst 1 (by simpa [mem_ball_zero_iff] using hR)
  by_cases hU_ne : (Ω ∩ U).Nonempty
  · by_cases hZ_ne : (Ω ∩ Z).Nonempty
    · have hsub : Ω ⊆ Z ∪ U := fun z hz ↦
        if hgz : g z = v then Or.inl ⟨hz, hgz⟩ else Or.inr ⟨hz, hgz⟩
      obtain ⟨_, _, hzZ, hzU⟩ := hconn Z U hZ_open hU_open hsub hZ_ne hU_ne
      exact (hzU.2 hzZ.2).elim
    · exact Or.inl fun z hz hgz ↦ hZ_ne ⟨z, hz, hz, hgz⟩
  · exact Or.inr fun z hz ↦ by_contra fun hgz ↦ hU_ne ⟨z, hz, hz, hgz⟩

/-- **Multivariate Hurwitz zero-free theorem, dichotomy form.**
Specialization of `Complex.hurwitz_forall_ne_or_forall_eq` to `v = 0`. -/
theorem hurwitz_forall_ne_or_forall_eq_zero (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    (hne : ∃ᶠ i in l, ∀ z ∈ Ω, F i z ≠ 0) :
    (∀ z ∈ Ω, g z ≠ 0) ∨ (∀ z ∈ Ω, g z = 0) :=
  hurwitz_forall_ne_or_forall_eq hΩ hconn hF hconv hne

/-- **Multivariate Hurwitz theorem for an omitted value.**
If `F i` are eventually complex differentiable on an open preconnected set `Ω`, converge locally
uniformly to `g`, frequently omit `v : ℂ` on `Ω`, and `g` is not constantly `v` on `Ω`, then `g`
omits `v` everywhere on `Ω`. -/
theorem hurwitz_forall_ne (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω) {v : ℂ}
    (hne : ∃ᶠ i in l, ∀ z ∈ Ω, F i z ≠ v) (hnc : ¬ ∀ z ∈ Ω, g z = v) :
    ∀ z ∈ Ω, g z ≠ v :=
  (hurwitz_forall_ne_or_forall_eq hΩ hconn hF hconv hne).resolve_right hnc

/-- **Multivariate Hurwitz theorem: values of the limit are limits of values.**
If `F i` are eventually complex differentiable on an open preconnected subset `Ω` of an arbitrary
complex normed space `E` and converge locally uniformly to `g`, `g` is not constantly `v` on `Ω`,
and `g z₀ = v` at some `z₀ ∈ Ω`, then for every `ε > 0`, eventually `F i` takes the value `v` in
`Ω ∩ Metric.ball z₀ ε`. -/
theorem hurwitz_eventually_exists_eq (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    {v : ℂ} {z₀ : E} (hz₀ : z₀ ∈ Ω) (hgz₀ : g z₀ = v) (hnc : ¬ ∀ z ∈ Ω, g z = v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ z ∈ Ω ∩ ball z₀ ε, F i z = v := by
  by_contra hnot
  have hfreq : ∃ᶠ i in l, ∀ z ∈ Ω ∩ ball z₀ ε, F i z ≠ v := by
    rw [not_eventually] at hnot
    exact hnot.mono fun i hi z hz hFz ↦ hi ⟨z, hz, hFz⟩
  have : l.NeBot := neBot_of_frequently hfreq
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hΩ.inter isOpen_ball) z₀ ⟨hz₀, mem_ball_self hε⟩
  have hsubΩ : ball z₀ r ⊆ Ω := hsub.trans inter_subset_left
  have hball_const : ∀ z ∈ ball z₀ r, g z = v :=
    (hurwitz_forall_ne_or_forall_eq isOpen_ball (convex_ball z₀ r).isPreconnected
      (hF.mono fun i hi ↦ hi.mono hsubΩ) (hconv.mono hsubΩ)
      (hfreq.mono fun i hi z hz ↦ hi z (hsub hz))).resolve_left
      fun havoid ↦ havoid z₀ (mem_ball_self hr) hgz₀
  exact hnc (forall_eq_of_eventuallyEq_nhds_of_tendstoLocallyUniformlyOn hΩ hconn hF hconv hz₀
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr)) hball_const))

/-- **Multivariate Hurwitz theorem: zeros of the limit are limits of zeros.**
Specialization of `Complex.hurwitz_eventually_exists_eq` to `v = 0`. -/
theorem hurwitz_eventually_exists_eq_zero (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    {z₀ : E} (hz₀ : z₀ ∈ Ω) (hgz₀ : g z₀ = 0) (hnc : ¬ ∀ z ∈ Ω, g z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ z ∈ Ω ∩ ball z₀ ε, F i z = 0 :=
  hurwitz_eventually_exists_eq hΩ hconn hF hconv hz₀ hgz₀ hnc hε

/-- **Multivariate Hurwitz theorem for compact-uniform convergence (omitted value `v`).**
On a locally compact complex normed space `E`, uniform convergence on every compact `K ⊆ Ω`
is equivalent to locally uniform convergence on the open set `Ω`. -/
theorem hurwitz_forall_ne_or_forall_eq_of_tendstoUniformlyOn_isCompact [LocallyCompactSpace E]
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn F g l K) {v : ℂ}
    (hne : ∃ᶠ i in l, ∀ z ∈ Ω, F i z ≠ v) :
    (∀ z ∈ Ω, g z ≠ v) ∨ (∀ z ∈ Ω, g z = v) :=
  hurwitz_forall_ne_or_forall_eq hΩ hconn hF
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mpr hconv) hne

/-- **Multivariate Hurwitz zero-free theorem for compact-uniform convergence.**
Specialization of `Complex.hurwitz_forall_ne_or_forall_eq_of_tendstoUniformlyOn_isCompact` to
`v = 0`. -/
theorem hurwitz_of_tendstoUniformlyOn_isCompact [LocallyCompactSpace E]
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn F g l K)
    (hne : ∃ᶠ i in l, ∀ z ∈ Ω, F i z ≠ 0) :
    (∀ z ∈ Ω, g z ≠ 0) ∨ (∀ z ∈ Ω, g z = 0) :=
  hurwitz_forall_ne_or_forall_eq_of_tendstoUniformlyOn_isCompact hΩ hconn hF hconv hne

end NormedSpace

end Complex

namespace MvPolynomial

/-! ### Differentiability, identity theorem, and compact-uniform limits for `MvPolynomial` -/

section Basic

/-- Evaluation of a multivariate polynomial `f : MvPolynomial ι 𝕜` over any nontrivially normed
field `𝕜` and finite index type `ι` is everywhere Fréchet differentiable. -/
theorem differentiable_eval {ι 𝕜 : Type*} [Finite ι] [NontriviallyNormedField 𝕜]
    (f : MvPolynomial ι 𝕜) :
    Differentiable 𝕜 (fun z : ι → 𝕜 ↦ eval z f) := by
  cases nonempty_fintype ι with
  | intro _ =>
    induction f using MvPolynomial.induction_on with
    | C a =>
      simpa only [eval_C] using differentiable_const a
    | add p q hp hq =>
      simpa only [map_add] using Differentiable.fun_add hp hq
    | mul_X p i hp =>
      simpa only [map_mul, eval_X] using Differentiable.fun_mul hp (differentiable_apply i)

private lemma infinite_of_isOpen_nonempty {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {U : Set 𝕜} (hU : IsOpen U) (hne : U.Nonempty) : U.Infinite := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have ha_pos : 0 < ‖c⁻¹‖ := by rw [norm_inv]; exact inv_pos.mpr (lt_trans zero_lt_one hc)
  have ha_lt : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr ha_lt
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ x₀ + c⁻¹ ^ (n + N)) ?_ ?_
  · intro m n hmn
    have hnorm : ‖c⁻¹‖ ^ (m + N) = ‖c⁻¹‖ ^ (n + N) := by
      simpa only [norm_pow] using congrArg norm (add_left_cancel hmn)
    by_contra hne_mn
    rcases lt_or_gt_of_ne hne_mn with hlt | hgt
    · exact (pow_lt_pow_right_of_lt_one₀ ha_pos ha_lt (Nat.add_lt_add_right hlt N)).ne' hnorm
    · exact (pow_lt_pow_right_of_lt_one₀ ha_pos ha_lt (Nat.add_lt_add_right hgt N)).ne hnorm
  · intro n
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pow]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one ha_pos.le ha_lt.le (Nat.le_add_left N n)) hN

/-- **Multivariate polynomial identity theorem.**
Over any nontrivially normed field `𝕜` and arbitrary index type `ι` (not necessarily finite), two
multivariate polynomials that agree on a nonempty open subset `Ω ⊆ ι → 𝕜` are equal. -/
theorem eq_of_eval_eq_on_nonempty_open {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Ω : Set (ι → 𝕜)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {f g : MvPolynomial ι 𝕜} (hfg : ∀ z ∈ Ω, eval z f = eval z g) :
    f = g := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hΩ z₀ hz₀
  let s : ι → Set 𝕜 := fun i ↦ if i ∈ I then u i else Set.univ
  have hs_inf : ∀ i, (s i).Infinite := fun i ↦ by
    by_cases hi : i ∈ I
    · simpa [s, hi] using infinite_of_isOpen_nonempty (hu i hi).1 ⟨z₀ i, (hu i hi).2⟩
    · simpa [s, hi] using infinite_of_isOpen_nonempty isOpen_univ ⟨(0 : 𝕜), trivial⟩
  refine MvPolynomial.funext_set s hs_inf fun z hz ↦ hfg z (hsub fun i hi ↦ ?_)
  exact (by simpa [s] using hz i (mem_univ i) : i ∈ I → z i ∈ u i) hi

/-- Over any nontrivially normed field `𝕜` and arbitrary index type `ι`, a multivariate polynomial
vanishing on a nonempty open subset `Ω ⊆ ι → 𝕜` is identically zero. -/
theorem eq_zero_of_eval_eq_zero_on_nonempty_open {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Ω : Set (ι → 𝕜)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {f : MvPolynomial ι 𝕜} (hf : ∀ z ∈ Ω, eval z f = 0) :
    f = 0 :=
  eq_of_eval_eq_on_nonempty_open hΩ hne fun z hz ↦ by simpa using hf z hz

/-- Over any nontrivially normed field `𝕜` and arbitrary index type `ι`, a multivariate polynomial
taking a constant value `v` on a nonempty open subset `Ω ⊆ ι → 𝕜` equals `MvPolynomial.C v`. -/
theorem eq_C_of_eval_eq_const_on_nonempty_open {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Ω : Set (ι → 𝕜)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {f : MvPolynomial ι 𝕜} {v : 𝕜} (hf : ∀ z ∈ Ω, eval z f = v) :
    f = C v :=
  eq_of_eval_eq_on_nonempty_open hΩ hne fun z hz ↦ by simpa using hf z hz

end Basic

section Convergence

private lemma eval_eq_sum_of_support_subset {ι R : Type*} [CommSemiring R]
    {f : MvPolynomial ι R} {S : Finset (ι →₀ ℕ)} (hS : f.support ⊆ S) (z : ι → R) :
    eval z f = ∑ m ∈ S, f.coeff m * (m.prod fun i e ↦ z i ^ e) := by
  rw [eval_eq]
  exact Finset.sum_subset hS fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

/-- **Uniform convergence on compact sets under fixed finite monomial support.**
If `p k` and `q` are multivariate polynomials over a normed commutative ring `R` whose supports
are contained in a common finite set `S : Finset (ι →₀ ℕ)` (eventually for `p k`), and each
coefficient `(p k).coeff m` tends to `q.coeff m` for `m ∈ S`, then `eval · (p k)` converges
uniformly to `eval · q` on every compact subset `K ⊆ ι → R`. Works for arbitrary `ι`. -/
theorem tendstoUniformlyOn_eval_of_support_subset {κ ι R : Type*} [NormedCommRing R]
    {l : Filter κ} {p : κ → MvPolynomial ι R} {q : MvPolynomial ι R}
    {S : Finset (ι →₀ ℕ)}
    (hSp : ∀ᶠ k in l, (p k).support ⊆ S) (hSq : q.support ⊆ S)
    (hcoeff : ∀ m ∈ S, Tendsto (fun k ↦ (p k).coeff m) l (𝓝 (q.coeff m)))
    {K : Set (ι → R)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun k z ↦ eval z (p k)) (fun z ↦ eval z q) l K := by
  have hbound : ∀ m : ι →₀ ℕ, ∃ C : ℝ, ∀ z ∈ K, ‖m.prod fun i e ↦ z i ^ e‖ ≤ C := fun m ↦ by
    have hcont : Continuous (fun z : ι → R ↦ m.prod fun i e ↦ z i ^ e) := by
      simpa only [eval_monomial, one_mul] using MvPolynomial.continuous_eval (monomial m (1 : R))
    exact hK.exists_bound_of_continuousOn hcont.continuousOn
  choose C hCle using hbound
  have hsum_tendsto :
      Tendsto (fun k ↦ ∑ m ∈ S, ‖(p k).coeff m - q.coeff m‖ * max (C m) 0) l (𝓝 0) := by
    have hterm : ∀ m ∈ S,
        Tendsto (fun k ↦ ‖(p k).coeff m - q.coeff m‖ * max (C m) 0) l (𝓝 (0 : ℝ)) := fun m hm ↦ by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hcoeff m hm)).mul_const (max (C m) 0)
    simpa using tendsto_finsetSum S hterm
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hSp, hsum_tendsto.eventually (gt_mem_nhds hε)] with k hkS hkε z hzK
  rw [dist_comm, dist_eq_norm, eval_eq_sum_of_support_subset hkS z,
    eval_eq_sum_of_support_subset hSq z, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ?_ hkε
  calc
    ‖∑ m ∈ S, ((p k).coeff m * (m.prod fun i e ↦ z i ^ e) -
        q.coeff m * (m.prod fun i e ↦ z i ^ e))‖
      ≤ ∑ m ∈ S, ‖((p k).coeff m - q.coeff m) * (m.prod fun i e ↦ z i ^ e)‖ := by
        simpa only [sub_mul] using norm_sum_le S _
    _ ≤ ∑ m ∈ S, ‖(p k).coeff m - q.coeff m‖ * ‖m.prod fun i e ↦ z i ^ e‖ :=
        Finset.sum_le_sum fun m _ ↦ norm_mul_le _ _
    _ ≤ ∑ m ∈ S, ‖(p k).coeff m - q.coeff m‖ * max (C m) 0 :=
        Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_left ((hCle m z hzK).trans (le_max_left _ _)) (norm_nonneg _)

/-- **Closedness of total-degree bounds under coefficientwise limits.**
Over any Hausdorff commutative semiring `R` and arbitrary index type `ι`, if `p k` eventually has
`totalDegree ≤ d` along a nontrivial filter `l` and `(p k).coeff m → q.coeff m` for every
monomial `m`, then `q.totalDegree ≤ d`. -/
theorem totalDegree_le_of_tendsto_coeff {κ ι R : Type*} [CommSemiring R]
    [TopologicalSpace R] [T2Space R] {l : Filter κ} [l.NeBot]
    {p : κ → MvPolynomial ι R} {q : MvPolynomial ι R} {d : ℕ}
    (hdeg : ∀ᶠ k in l, (p k).totalDegree ≤ d)
    (hcoeff : ∀ m, Tendsto (fun k ↦ (p k).coeff m) l (𝓝 (q.coeff m))) :
    q.totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  by_contra hgt
  push Not at hgt
  have hev : ∀ᶠ k in l, (p k).coeff m = 0 :=
    hdeg.mono fun k hk ↦ coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hk hgt)
  have hzero : Tendsto (fun k ↦ (p k).coeff m) l (𝓝 (0 : R)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ hk ↦ hk.symm)
  exact MvPolynomial.mem_support_iff.mp hm (tendsto_nhds_unique (hcoeff m) hzero)

private lemma exists_finset_support_of_totalDegree_le {ι : Type*} [Finite ι] (d : ℕ) :
    ∃ S : Finset (ι →₀ ℕ), ∀ {R : Type*} [CommSemiring R] (f : MvPolynomial ι R),
      f.totalDegree ≤ d → f.support ⊆ S := by
  classical
  cases nonempty_fintype ι with
  | intro _ =>
    let S : Finset (ι →₀ ℕ) := Finset.univ.image
      (fun e : ι → Fin (d + 1) ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (e i : ℕ)))
    refine ⟨S, fun f hf m hm ↦ ?_⟩
    have hsum : m.sum (fun _ n ↦ n) ≤ d := (le_totalDegree hm).trans hf
    have hle : ∀ i : ι, m i ≤ d := fun i ↦ by
      by_cases hi : i ∈ m.support
      · exact (Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) hi).trans hsum
      · rw [Finsupp.notMem_support_iff.mp hi]
        exact Nat.zero_le d
    refine Finset.mem_image.mpr ⟨fun i ↦ ⟨m i, Nat.lt_succ_of_le (hle i)⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp

/-- **Uniform convergence on compact sets under bounded total degree.**
For a finite index type `ι` and normed commutative ring `R`, if `p k` eventually has total degree
at most `d` and converges coefficientwise to `q`, then `eval · (p k)` converges uniformly to
`eval · q` on every compact subset `K ⊆ ι → R`. -/
theorem tendstoUniformlyOn_eval_of_totalDegree_le {κ ι R : Type*} [Finite ι] [NormedCommRing R]
    {l : Filter κ} {p : κ → MvPolynomial ι R} {q : MvPolynomial ι R} {d : ℕ}
    (hdeg : ∀ᶠ k in l, (p k).totalDegree ≤ d)
    (hcoeff : ∀ m, Tendsto (fun k ↦ (p k).coeff m) l (𝓝 (q.coeff m)))
    {K : Set (ι → R)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun k z ↦ eval z (p k)) (fun z ↦ eval z q) l K := by
  rcases eq_or_neBot l with rfl | _
  · exact Metric.tendstoUniformlyOn_iff.mpr fun _ _ ↦ eventually_bot
  · obtain ⟨S, hS⟩ := exists_finset_support_of_totalDegree_le (ι := ι) d
    have hq_deg : q.totalDegree ≤ d := totalDegree_le_of_tendsto_coeff hdeg hcoeff
    exact tendstoUniformlyOn_eval_of_support_subset
      (hdeg.mono fun k hk ↦ hS (p k) hk) (hS q hq_deg) (fun m _ ↦ hcoeff m) hK

end Convergence

/-! ### Hurwitz zero-free theorems for multivariate complex polynomials -/

section Hurwitz

/-- **Hurwitz zero-free theorem for multivariate complex polynomials (locally uniform limit).**
If `Ω ⊆ ι → ℂ` is open and preconnected (`ι` finite), `eval · (p k) → eval · q` locally uniformly
on `Ω`, and frequently `eval · (p k)` avoids `0` on `Ω`, then either `q = 0` or `eval · q` avoids
`0` everywhere on `Ω`. -/
theorem hurwitz_eval_of_tendstoLocallyUniformlyOn {κ ι : Type*} [Finite ι] {l : Filter κ}
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {p : κ → MvPolynomial ι ℂ} {q : MvPolynomial ι ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun k z ↦ eval z (p k)) (fun z ↦ eval z q) l Ω)
    (hne : ∃ᶠ k in l, ∀ z ∈ Ω, eval z (p k) ≠ 0) :
    q = 0 ∨ ∀ z ∈ Ω, eval z q ≠ 0 := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩne
  · exact Or.inr fun _ hz ↦ False.elim hz
  · cases nonempty_fintype ι with
    | intro _ =>
      have hdiff : ∀ᶠ k in l, DifferentiableOn ℂ (fun z : ι → ℂ ↦ eval z (p k)) Ω :=
        Eventually.of_forall fun k ↦ (differentiable_eval (p k)).differentiableOn
      rcases Complex.hurwitz_forall_ne_or_forall_eq_zero hΩ hconn hdiff hconv hne with h | h
      · exact Or.inr h
      · exact Or.inl (eq_zero_of_eval_eq_zero_on_nonempty_open hΩ hΩne h)

/-- **Hurwitz omitted-value theorem for multivariate complex polynomials (compact-uniform limit).**
If `Ω ⊆ ι → ℂ` is open and preconnected (`ι` finite), `eval · (p k) → eval · q` uniformly on every
compact `K ⊆ Ω`, and frequently `eval · (p k)` omits `v : ℂ` on `Ω`, then either `q = C v` or
`eval · q` omits `v` everywhere on `Ω`. -/
theorem hurwitz_eval_eq_C_or_forall_ne {κ ι : Type*} [Finite ι] {l : Filter κ}
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {p : κ → MvPolynomial ι ℂ} {q : MvPolynomial ι ℂ} {v : ℂ}
    (hconv : ∀ K ⊆ Ω, IsCompact K →
      TendstoUniformlyOn (fun k z ↦ eval z (p k)) (fun z ↦ eval z q) l K)
    (hne : ∃ᶠ k in l, ∀ z ∈ Ω, eval z (p k) ≠ v) :
    q = C v ∨ ∀ z ∈ Ω, eval z q ≠ v := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩne
  · exact Or.inr fun _ hz ↦ False.elim hz
  · cases nonempty_fintype ι with
    | intro _ =>
      have hdiff : ∀ᶠ k in l, DifferentiableOn ℂ (fun z : ι → ℂ ↦ eval z (p k)) Ω :=
        Eventually.of_forall fun k ↦ (differentiable_eval (p k)).differentiableOn
      rcases Complex.hurwitz_forall_ne_or_forall_eq_of_tendstoUniformlyOn_isCompact
        hΩ hconn hdiff hconv hne with h | h
      · exact Or.inr h
      · exact Or.inl (eq_C_of_eval_eq_const_on_nonempty_open hΩ hΩne h)

/-- **Hurwitz zero-free theorem for multivariate complex polynomials (compact-uniform limit).**
Specialization of `MvPolynomial.hurwitz_eval_eq_C_or_forall_ne` to `v = 0`. -/
theorem hurwitz_eval {κ ι : Type*} [Finite ι] {l : Filter κ}
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {p : κ → MvPolynomial ι ℂ} {q : MvPolynomial ι ℂ}
    (hconv : ∀ K ⊆ Ω, IsCompact K →
      TendstoUniformlyOn (fun k z ↦ eval z (p k)) (fun z ↦ eval z q) l K)
    (hne : ∃ᶠ k in l, ∀ z ∈ Ω, eval z (p k) ≠ 0) :
    q = 0 ∨ ∀ z ∈ Ω, eval z q ≠ 0 := by
  simpa only [map_zero] using hurwitz_eval_eq_C_or_forall_ne (v := 0) hΩ hconn hconv hne

/-- **Bounded-degree coefficientwise Hurwitz theorem (omitted value `v`).**
For finite `ι`, if `p k` eventually has total degree at most `d`, converges coefficientwise to `q`,
and frequently omits `v : ℂ` on an open preconnected `Ω ⊆ ι → ℂ`, then either `q = C v` or
`eval · q` omits `v` everywhere on `Ω`. -/
theorem eq_C_or_forall_eval_ne_of_totalDegree_le {κ ι : Type*} [Finite ι] {l : Filter κ}
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {p : κ → MvPolynomial ι ℂ} {q : MvPolynomial ι ℂ} {d : ℕ} {v : ℂ}
    (hdeg : ∀ᶠ k in l, (p k).totalDegree ≤ d)
    (hcoeff : ∀ m, Tendsto (fun k ↦ (p k).coeff m) l (𝓝 (q.coeff m)))
    (hne : ∃ᶠ k in l, ∀ z ∈ Ω, eval z (p k) ≠ v) :
    q = C v ∨ ∀ z ∈ Ω, eval z q ≠ v :=
  hurwitz_eval_eq_C_or_forall_ne hΩ hconn
    (fun _ _ hK ↦ tendstoUniformlyOn_eval_of_totalDegree_le hdeg hcoeff hK) hne

/-- **Bounded-degree coefficientwise Hurwitz zero-free theorem.**
Specialization of `MvPolynomial.eq_C_or_forall_eval_ne_of_totalDegree_le` to `v = 0`. -/
theorem eq_zero_or_forall_eval_ne_zero_of_totalDegree_le {κ ι : Type*} [Finite ι] {l : Filter κ}
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {p : κ → MvPolynomial ι ℂ} {q : MvPolynomial ι ℂ} {d : ℕ}
    (hdeg : ∀ᶠ k in l, (p k).totalDegree ≤ d)
    (hcoeff : ∀ m, Tendsto (fun k ↦ (p k).coeff m) l (𝓝 (q.coeff m)))
    (hne : ∃ᶠ k in l, ∀ z ∈ Ω, eval z (p k) ≠ 0) :
    q = 0 ∨ ∀ z ∈ Ω, eval z q ≠ 0 := by
  simpa only [map_zero] using
    eq_C_or_forall_eval_ne_of_totalDegree_le (v := 0) hΩ hconn hdeg hcoeff hne

/-- **Fixed-support coefficientwise Hurwitz zero-free theorem.**
For finite `ι`, if `p k` and `q` have supports inside a fixed finite `S` (eventually for `p k`),
`(p k).coeff m → q.coeff m` for all `m ∈ S`, and frequently `p k` is zero-free on an open
preconnected `Ω ⊆ ι → ℂ`, then either `q = 0` or `eval · q` is zero-free on `Ω`. -/
theorem eq_zero_or_forall_eval_ne_zero_of_support_subset {κ ι : Type*} [Finite ι] {l : Filter κ}
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {p : κ → MvPolynomial ι ℂ} {q : MvPolynomial ι ℂ} {S : Finset (ι →₀ ℕ)}
    (hSp : ∀ᶠ k in l, (p k).support ⊆ S) (hSq : q.support ⊆ S)
    (hcoeff : ∀ m ∈ S, Tendsto (fun k ↦ (p k).coeff m) l (𝓝 (q.coeff m)))
    (hne : ∃ᶠ k in l, ∀ z ∈ Ω, eval z (p k) ≠ 0) :
    q = 0 ∨ ∀ z ∈ Ω, eval z q ≠ 0 :=
  hurwitz_eval hΩ hconn
    (fun _ _ hK ↦ tendstoUniformlyOn_eval_of_support_subset hSp hSq hcoeff hK) hne

/-- **Approximation of zeros of a nonzero multivariate polynomial limit.**
If `q ≠ 0` vanishes at `z₀ ∈ Ω` (`Ω ⊆ ι → ℂ` open and preconnected, `ι` finite), and
`eval · (p k) → eval · q` locally uniformly on `Ω`, then every `Ω ∩ Metric.ball z₀ ε` (`ε > 0`)
eventually contains a zero of `p k`. -/
theorem hurwitz_eval_eventually_exists_eq_zero {κ ι : Type*} [Fintype ι] {l : Filter κ}
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {p : κ → MvPolynomial ι ℂ} {q : MvPolynomial ι ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun k z ↦ eval z (p k)) (fun z ↦ eval z q) l Ω)
    (hq : q ≠ 0) {z₀ : ι → ℂ} (hz₀ : z₀ ∈ Ω) (hqz₀ : eval z₀ q = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∃ z ∈ Ω ∩ ball z₀ ε, eval z (p k) = 0 :=
  Complex.hurwitz_eventually_exists_eq_zero hΩ hconn
    (Eventually.of_forall fun k ↦ (differentiable_eval (p k)).differentiableOn) hconv hz₀ hqz₀
    (fun hzero ↦ hq (eq_zero_of_eval_eq_zero_on_nonempty_open hΩ ⟨z₀, hz₀⟩ hzero)) hε

end Hurwitz

end MvPolynomial

/-! ### Sharpness counterexamples and non-vacuity witnesses -/

section Counterexamples

private lemma norm_ofReal_one_div_add_one (k : ℕ) :
    ‖((1 / ((k : ℝ) + 1) : ℝ) : ℂ)‖ = 1 / ((k : ℝ) + 1) := by
  have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]

private lemma eventually_one_div_add_one_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ε :=
  tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)

/-- **Failure of Hurwitz's theorem over `ℝ`.**
The univariate polynomial functions `F k x = x ^ 2 + 1 / (k + 1)` on `ℝ` (`Set.univ` is open and
connected) are everywhere real-differentiable and strictly positive (hence nonvanishing) for all
`k : ℕ`, and converge uniformly on all of `ℝ` to `g x = x ^ 2`, which is neither identically zero
nor nowhere vanishing. -/
theorem Complex.not_hurwitz_real_univariate :
    ∃ (F : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
      (∀ k, Differentiable ℝ (F k)) ∧
      (∀ k x, F k x ≠ 0) ∧
      TendstoUniformly F g atTop ∧
      ¬ ((∀ x, g x ≠ 0) ∨ (∀ x, g x = 0)) := by
  refine ⟨fun k x ↦ x ^ 2 + 1 / ((k : ℝ) + 1), fun x ↦ x ^ 2,
    fun k ↦ (differentiable_id.pow 2).add (differentiable_const _),
    fun k x ↦ (by positivity : (0 : ℝ) < x ^ 2 + 1 / ((k : ℝ) + 1)).ne', ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [eventually_one_div_add_one_lt hε] with k hk x
    have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    rw [Real.dist_eq, show x ^ 2 - (x ^ 2 + 1 / ((k : ℝ) + 1)) = -(1 / ((k : ℝ) + 1)) by ring,
      abs_neg, abs_of_nonneg hpos]
    exact hk
  · rintro (havoid | hzero)
    · exact havoid 0 (by norm_num)
    · have := hzero 1; norm_num at this

/-- **Failure of bounded-degree polynomial Hurwitz over `ℝ`.**
Even for real polynomials of total degree `≤ 2` in one variable (`p k = X 0 ^ 2 + C (1 / (k + 1))`)
converging coefficientwise to `q = X 0 ^ 2`, every `p k` is nonvanishing on `Fin 1 → ℝ`, yet
`q ≠ 0` and `q` vanishes at `0`. -/
theorem MvPolynomial.not_hurwitz_real_univariate :
    ∃ (p : ℕ → MvPolynomial (Fin 1) ℝ) (q : MvPolynomial (Fin 1) ℝ),
      (∀ k, (p k).totalDegree ≤ 2) ∧
      (∀ m, Tendsto (fun k ↦ (p k).coeff m) atTop (𝓝 (q.coeff m))) ∧
      (∀ k x, MvPolynomial.eval x (p k) ≠ 0) ∧
      q ≠ 0 ∧ ∃ x, MvPolynomial.eval x q = 0 := by
  let p : ℕ → MvPolynomial (Fin 1) ℝ :=
    fun k ↦ MvPolynomial.X 0 ^ 2 + MvPolynomial.C (1 / ((k : ℝ) + 1))
  let q : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 ^ 2
  refine ⟨p, q, ?_, ?_, ?_, ?_, ⟨0, by simp [q]⟩⟩
  · intro k
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, max_eq_left (Nat.zero_le _), MvPolynomial.totalDegree_X_pow]
  · intro m
    by_cases hm : m = 0
    · subst hm
      have hterm : ∀ k, (p k).coeff 0 = q.coeff 0 + 1 / ((k : ℝ) + 1) := fun k ↦ by simp [p, q]
      simp_rw [hterm]
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add h0
    · have hterm : ∀ k, (p k).coeff m = q.coeff m := fun k ↦ by
        simp [p, q, MvPolynomial.coeff_C, hm]
      simp_rw [hterm]
      exact tendsto_const_nhds
  · intro k x
    simp only [p, map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact (by positivity : (0 : ℝ) < x 0 ^ 2 + 1 / ((k : ℝ) + 1)).ne'
  · intro hq0
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℝ))) hq0
    simp [q] at h1

/-- **Sharpness of complex differentiability on `ℂ`.**
Even on `ℂ` itself, weakening `DifferentiableOn ℂ` to real differentiability (`Differentiable ℝ`)
breaks Hurwitz's theorem: `F k z = ((z.re ^ 2 + z.im ^ 2 + 1 / (k + 1) : ℝ) : ℂ)` is everywhere
`ℝ`-differentiable and nowhere zero, converges uniformly on `ℂ` to `g z = ((z.re ^ 2 + z.im ^ 2 :
ℝ) : ℂ)`, yet `g` vanishes at `0` and equals `1` at `1`. -/
theorem Complex.not_hurwitz_real_differentiable_on_complex :
    ∃ (F : ℕ → ℂ → ℂ) (g : ℂ → ℂ),
      (∀ k, Differentiable ℝ (F k)) ∧
      (∀ k z, F k z ≠ 0) ∧
      TendstoUniformly F g atTop ∧
      ¬ ((∀ z, g z ≠ 0) ∨ (∀ z, g z = 0)) := by
  let g : ℂ → ℂ := fun z ↦ ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ)
  let F : ℕ → ℂ → ℂ := fun k z ↦ ((z.re ^ 2 + z.im ^ 2 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)
  refine ⟨F, g, ?_, ?_, ?_, ?_⟩
  · intro k
    have hreal : Differentiable ℝ (fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 + 1 / ((k : ℝ) + 1)) :=
      ((Complex.reCLM.differentiable.pow 2).add (Complex.imCLM.differentiable.pow 2)).add
        (differentiable_const _)
    exact Complex.ofRealCLM.differentiable.comp hreal
  · intro k z hFz
    exact (by positivity : (0 : ℝ) < z.re ^ 2 + z.im ^ 2 + 1 / ((k : ℝ) + 1)).ne'
      (Complex.ofReal_eq_zero.mp hFz)
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [eventually_one_div_add_one_lt hε] with k hk z
    have hsub : g z - F k z = -((1 / ((k : ℝ) + 1) : ℝ) : ℂ) := by
      simp only [F, g]; push_cast; ring
    rw [dist_eq_norm, hsub, norm_neg, norm_ofReal_one_div_add_one]
    exact hk
  · rintro (havoid | hzero)
    · exact havoid 0 (by simp [g])
    · have := hzero 1; simp [g] at this

/-- **Sharpness of connectedness (`IsPreconnected Ω`) in `ℂ²`.**
On the disconnected open set `Ω = ball 0 (1/2) ∪ ball (fun _ ↦ 2) (1/2)` in `Fin 2 → ℂ`, the
locally constant holomorphic maps `F k` equal to `1 / (k + 1)` on the first ball and `1` on the
second are everywhere zero-free on `Ω` and converge uniformly on `Ω` to `g` (`0` on the first
ball, `1` on the second), which is neither identically zero nor zero-free on `Ω`. -/
theorem Complex.not_hurwitz_disconnected :
    ∃ (Ω : Set (Fin 2 → ℂ)) (F : ℕ → (Fin 2 → ℂ) → ℂ) (g : (Fin 2 → ℂ) → ℂ),
      IsOpen Ω ∧ ¬ IsPreconnected Ω ∧
      (∀ k, DifferentiableOn ℂ (F k) Ω) ∧
      (∀ k, ∀ z ∈ Ω, F k z ≠ 0) ∧
      TendstoUniformlyOn F g atTop Ω ∧
      ¬ ((∀ z ∈ Ω, g z ≠ 0) ∨ (∀ z ∈ Ω, g z = 0)) := by
  classical
  let c₁ : Fin 2 → ℂ := 0
  let c₂ : Fin 2 → ℂ := fun _ ↦ 2
  let B₁ : Set (Fin 2 → ℂ) := ball c₁ (1 / 2)
  let B₂ : Set (Fin 2 → ℂ) := ball c₂ (1 / 2)
  have hdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    have h1 : dist c₁ z < 1 / 2 := by simpa [B₁, mem_ball, dist_comm] using hz₁
    have h2 : dist z c₂ < 1 / 2 := by simpa [B₂, mem_ball] using hz₂
    have hc : (2 : ℝ) ≤ dist c₁ c₂ := by
      have h0 : dist (c₁ 0) (c₂ 0) ≤ dist c₁ c₂ := dist_le_pi_dist c₁ c₂ 0
      have h0' : dist (c₁ 0) (c₂ 0) = 2 := by simp [c₁, c₂]
      linarith
    linarith [dist_triangle c₁ z c₂]
  let F : ℕ → (Fin 2 → ℂ) → ℂ :=
    fun k z ↦ if z ∈ B₁ then ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) else 1
  let g : (Fin 2 → ℂ) → ℂ := fun z ↦ if z ∈ B₁ then 0 else 1
  have h0_mem : c₁ ∈ B₁ := mem_ball_self (by norm_num)
  have h2_mem : c₂ ∈ B₂ := mem_ball_self (by norm_num)
  refine ⟨B₁ ∪ B₂, F, g, isOpen_ball.union isOpen_ball, ?_, ?_, ?_, ?_, ?_⟩
  · intro hconn
    obtain ⟨z, _, hz₁, hz₂⟩ := hconn B₁ B₂ isOpen_ball isOpen_ball Subset.rfl
      ⟨c₁, Or.inl h0_mem, h0_mem⟩ ⟨c₂, Or.inr h2_mem, h2_mem⟩
    exact Set.disjoint_left.mp hdisj hz₁ hz₂
  · intro k z hz
    rcases hz with hz₁ | hz₂
    · have hev : F k =ᶠ[𝓝 z] fun _ ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) :=
        eventually_of_mem (isOpen_ball.mem_nhds hz₁) fun y hy ↦ by
          have hy' : y ∈ B₁ := hy
          simp [F, hy']
      exact ((differentiableAt_const _).congr_of_eventuallyEq hev).differentiableWithinAt
    · have hev : F k =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
        eventually_of_mem (isOpen_ball.mem_nhds hz₂) fun y hy ↦ by
          simp [F, disjoint_right.mp hdisj hy]
      exact ((differentiableAt_const _).congr_of_eventuallyEq hev).differentiableWithinAt
  · intro k z _
    by_cases hz₁ : z ∈ B₁
    · simp only [F, hz₁, ↓reduceIte, ne_eq, Complex.ofReal_eq_zero]
      exact (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).ne'
    · simp [F, hz₁]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_one_div_add_one_lt hε] with k hk z _
    by_cases hz₁ : z ∈ B₁
    · simp only [F, g, hz₁, ↓reduceIte, dist_eq_norm, zero_sub, norm_neg,
        norm_ofReal_one_div_add_one]
      exact hk
    · simpa [F, g, hz₁] using hε
  · rintro (havoid | hzero)
    · exact havoid c₁ (Or.inl h0_mem) (by simp [g, h0_mem])
    · have := hzero c₂ (Or.inr h2_mem)
      simp [g, disjoint_right.mp hdisj h2_mem] at this

/-- **Non-vacuity witnesses for both dichotomy branches on the unit polydisc in `ℂ²`.**
On `Ω = ball (0 : Fin 2 → ℂ) 1` (open, connected, nonempty):
1. `F₁ k z = z 0 - 2 - 1 / (k + 1)` is holomorphic and zero-free on `Ω`, converging uniformly to
   the nonconstant zero-free limit `g₁ z = z 0 - 2`.
2. `F₂ k z = (1 / (k + 1)) * (z 0 - 2)` is holomorphic and zero-free on `Ω`, converging uniformly
   to `0`. -/
theorem Complex.exists_hurwitz_nonvanishing_and_zero_on_polydisc :
    let Ω : Set (Fin 2 → ℂ) := ball 0 1
    (∃ (F₁ : ℕ → (Fin 2 → ℂ) → ℂ) (g₁ : (Fin 2 → ℂ) → ℂ),
      (∀ k, DifferentiableOn ℂ (F₁ k) Ω) ∧
      (∀ k, ∀ z ∈ Ω, F₁ k z ≠ 0) ∧
      TendstoUniformlyOn F₁ g₁ atTop Ω ∧
      (∀ z ∈ Ω, g₁ z ≠ 0) ∧
      (∃ a ∈ Ω, ∃ b ∈ Ω, g₁ a ≠ g₁ b)) ∧
    (∃ (F₂ : ℕ → (Fin 2 → ℂ) → ℂ),
      (∀ k, DifferentiableOn ℂ (F₂ k) Ω) ∧
      (∀ k, ∀ z ∈ Ω, F₂ k z ≠ 0) ∧
      TendstoUniformlyOn F₂ (fun _ ↦ 0) atTop Ω) := by
  intro Ω
  have hnorm_lt : ∀ z ∈ Ω, ‖z 0‖ < 1 := fun z hz ↦
    lt_of_le_of_lt (norm_le_pi_norm z 0) (by simpa [Ω, mem_ball_zero_iff] using hz)
  have hre_lt : ∀ z ∈ Ω, (z 0).re < 1 := fun z hz ↦
    lt_of_le_of_lt (Complex.re_le_norm (z 0)) (hnorm_lt z hz)
  have hzsub_ne : ∀ z ∈ Ω, z 0 - 2 ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [hre_lt z hz]
  have hproj : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 0) := differentiable_apply (0 : Fin 2)
  constructor
  · refine ⟨fun k z ↦ z 0 - 2 - ((1 / ((k : ℝ) + 1) : ℝ) : ℂ), fun z ↦ z 0 - 2,
      fun k ↦ ((hproj.sub_const (2 : ℂ)).sub_const _).differentiableOn, ?_, ?_, hzsub_ne, ?_⟩
    · intro k z hz h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
      have htwo : ((2 : ℂ).re) = 2 := rfl
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith [hre_lt z hz]
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [eventually_one_div_add_one_lt hε] with k hk z _
      rw [dist_eq_norm, show (z 0 - 2) - (z 0 - 2 - ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) =
        ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) by ring, norm_ofReal_one_div_add_one]
      exact hk
    · refine ⟨0, mem_ball_self zero_lt_one, fun _ ↦ (1 / 2 : ℂ), ?_, by norm_num⟩
      rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
      intro _; norm_num
  · refine ⟨fun k z ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * (z 0 - 2),
      fun k ↦ ((differentiable_const _).mul (hproj.sub_const (2 : ℂ))).differentiableOn,
      fun k z hz ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (hzsub_ne z hz), ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hscaled : Tendsto (fun k : ℕ ↦ 3 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)
    filter_upwards [hscaled.eventually (gt_mem_nhds hε)] with k hk z hz
    rw [dist_eq_norm, zero_sub, norm_neg, norm_mul, norm_ofReal_one_div_add_one]
    have hz2 : ‖z 0 - 2‖ ≤ 3 := by
      have : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith [norm_sub_le (z 0) (2 : ℂ), hnorm_lt z hz]
    calc
      1 / ((k : ℝ) + 1) * ‖z 0 - 2‖ ≤ 1 / ((k : ℝ) + 1) * 3 :=
        mul_le_mul_of_nonneg_left hz2 (by positivity)
      _ = 3 * (1 / ((k : ℝ) + 1)) := mul_comm _ _
      _ < ε := hk

end Counterexamples
