module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Dynamics.Complex.KoenigsLinearization
import PaperLib.Dynamics.LocalHolomorphicDynamics.Boettcher
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Real-Analytic Local Normal Forms and Parabolic Obstructions

Near a fixed point $x_0 \in \mathbb{R}$ of a one-dimensional real-analytic germ
$f \colon \mathbb{R} \to \mathbb{R}$, complexification and Schwarz reflection descend the complex
hyperbolic Koenigs linearization and superattracting Böttcher monomialization normal forms to the
real line. At a parabolic fixed point $f(0) = 0$, $f'(0) = 1$, the cubic jet invariant
$I_3(g) := g'''(0) / 6 - (g''(0) / 2)^2$ transforms by $(\alpha'(0))^2$ under local $C^3$ conjugacy
and vanishes on every fractional-linear transformation regular at the origin, obstructing local
$C^3$-conjugacy of parabolic polynomial germs such as $x \mapsto x - x^2$ and
$x \mapsto x - x^3$ (and their iterates) to real Möbius maps.

## Main declarations

- **Complexification**: `Dynamics.eventuallyEq_of_eventually_real_univariate`,
  `Dynamics.exists_complexification_real`, `Dynamics.deriv_complexification_eq`,
  `Dynamics.analyticOrderAt_eq_of_eventuallyEq_ofReal`,
  `Dynamics.analyticOrderAt_complexification_eq`, `Dynamics.analyticAt_re_ofReal_of_analyticAt`.
- **Real Koenigs linearization**: `Dynamics.IsRealKoenigsLinearizer`,
  `Dynamics.IsRealKoenigsLinearizer.eventuallyEq`, `Dynamics.exists_isRealKoenigsLinearizer`,
  `Dynamics.exists_realAnalytic_linear_conj_of_abs_deriv_ne`,
  `Dynamics.not_isRealKoenigsLinearizer_of_deriv_eq_zero`.
- **Real Böttcher coordinates**: `Dynamics.IsRealBoettcherCoord`,
  `Dynamics.IsRealBoettcherCoord.deriv_eq_zero`,
  `Dynamics.IsRealBoettcherCoord.eventuallyEq_iff_deriv_eq`,
  `Dynamics.exists_isRealBoettcherCoord_of_cofactor`, `Dynamics.exists_isRealBoettcherCoord`,
  `Dynamics.exists_realAnalytic_monomial_conj_of_deriv_eq_zero`.
- **Parabolic cubic invariant & obstruction**: `Dynamics.fracLinear1D`,
  `Dynamics.parabolicCubicInvariant`, `Dynamics.parabolicCubicInvariant_div_one_add_mul`,
  `Dynamics.parabolicCubicInvariant_conj`,
  `Dynamics.parabolicCubicInvariant_eq_zero_of_conj_fracLinear`,
  `Dynamics.parabolicCubicInvariant_eq_zero_of_conj_fracLinear_general`.
- **Concrete witnesses**: `Dynamics.exists_isRealKoenigsLinearizer_half_mul_add_sq`,
  `Dynamics.isRealKoenigsLinearizer_neg_two_mul`, `Dynamics.not_exists_isRealKoenigsLinearizer_sq`,
  `Dynamics.isRealBoettcherCoord_id_sq`, `Dynamics.exists_isRealBoettcherCoord_neg_sq_add_cube`,
  `Dynamics.not_exists_isRealBoettcherCoord_half_mul`,
  `Dynamics.parabolicCubicInvariant_sub_sq_iterate_two`,
  `Dynamics.not_exists_conj_fracLinear_sub_sq_iterate_two`,
  `Dynamics.parabolicCubicInvariant_sub_cube_iterate`,
  `Dynamics.parabolicCubicInvariant_sub_cube_iterate_two`,
  `Dynamics.not_exists_conj_fracLinear_sub_cube_iterate`,
  `Dynamics.not_exists_conj_fracLinear_sub_cube_iterate_two`,
  `Dynamics.parabolicCubicInvariant_div_one_add`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped Topology

namespace Dynamics

/-! ### Univariate complexification and Schwarz reflection -/

section ComplexificationAndReflection

private lemma star_tendsto_star (z₀ : ℂ) : Tendsto star (𝓝 (star z₀)) (𝓝 z₀) := by
  simpa using continuous_star.tendsto (star z₀)

/-- Univariate identity theorem on the real axis: two complex-analytic germs at $(x_0 : \mathbb{C})$
that agree on a real neighborhood of $x_0$ agree on a complex neighborhood of $(x_0 : \mathbb{C})$.
-/
theorem eventuallyEq_of_eventually_real_univariate {F G : ℂ → ℂ} {x₀ : ℝ}
    (hF : AnalyticAt ℂ F (x₀ : ℂ)) (hG : AnalyticAt ℂ G (x₀ : ℂ))
    (h : ∀ᶠ x : ℝ in 𝓝 x₀, F (x : ℂ) = G (x : ℂ)) :
    F =ᶠ[𝓝 (x₀ : ℂ)] G := by
  have hT : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto x₀).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx ↦ by simpa using hx)
  exact (hF.frequently_eq_iff_eventually_eq hG).mp
    (hT.frequently (h.filter_mono nhdsWithin_le_nhds).frequently)

/-- Complexification of a univariate real-analytic germ: every $f \colon \mathbb{R} \to \mathbb{R}$
analytic at $x_0$ extends to a holomorphic function $F \colon \mathbb{C} \to \mathbb{C}$ analytic
on a ball $B((x_0 : \mathbb{C}), r)$ ($r > 0$) that agrees with $f$ on real points with
$\lvert x - x_0 \rvert < r$ and commutes globally with complex conjugation. -/
theorem exists_complexification_real {f : ℝ → ℝ} {x₀ : ℝ} (hf : AnalyticAt ℝ f x₀) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (Metric.ball (x₀ : ℂ) r) ∧
      (∀ x : ℝ, |x - x₀| < r → F (x : ℂ) = (f x : ℂ)) ∧
      ∀ z : ℂ, F (star z) = star (F z) := by
  let projR : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  have hfUnit : AnalyticAt ℝ (f ∘ projR) (fun _ : Unit ↦ x₀) :=
    hf.comp_of_eq (projR.analyticAt _) rfl
  obtain ⟨r, hr, G, hG_an, hG_real, hG_star⟩ := hfUnit.exists_complexification
  let embedC : ℂ →L[ℂ] (Unit → ℂ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
  let F : ℂ → ℂ := fun z ↦ G (embedC z)
  refine ⟨r, hr, F, ?_, ?_, ?_⟩
  · intro z hz
    have hz_ball : embedC z ∈ Metric.ball (fun _ : Unit ↦ (x₀ : ℂ)) r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro _; simpa [embedC, Metric.mem_ball] using hz
    exact (hG_an _ hz_ball).comp (embedC.analyticAt z)
  · intro x hx
    have hx_ball : (fun _ : Unit ↦ x) ∈ Metric.ball (fun _ : Unit ↦ x₀) r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro _; simpa [Real.dist_eq] using hx
    simpa [F, embedC, projR] using hG_real (fun _ : Unit ↦ x) hx_ball
  · intro z
    have hst : embedC (star z) = star (embedC z) := by ext _; simp [embedC]
    simp only [F, hst, hG_star]

/-- Complexification preserves the first derivative at a real base point $x_0$: if $f$ is real
analytic at $x_0$, $F$ is complex analytic at $(x_0 : \mathbb{C})$, and $F(x) = f(x)$ on real
points near $x_0$, then $F'(x_0) = (f'(x_0) : \mathbb{C})$. -/
theorem deriv_complexification_eq {f : ℝ → ℝ} {F : ℂ → ℂ} {x₀ : ℝ}
    (hf : AnalyticAt ℝ f x₀) (hF : AnalyticAt ℂ F (x₀ : ℂ))
    (heq : (fun x : ℝ ↦ F (x : ℂ)) =ᶠ[𝓝 x₀] fun x : ℝ ↦ (f x : ℂ)) :
    deriv F (x₀ : ℂ) = ((deriv f x₀ : ℝ) : ℂ) :=
  ((hF.differentiableAt.hasDerivAt.comp_ofReal).congr_of_eventuallyEq heq.symm).unique
    hf.differentiableAt.hasDerivAt.ofReal_comp

private lemma exists_complexification_germ {f : ℝ → ℝ} {x₀ : ℝ} (hf : AnalyticAt ℝ f x₀) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x₀ : ℂ) ∧
      ((fun x : ℝ ↦ F (x : ℂ)) =ᶠ[𝓝 x₀] fun x : ℝ ↦ (f x : ℂ)) ∧
      (∀ z : ℂ, F (star z) = star (F z)) ∧ F (x₀ : ℂ) = (f x₀ : ℂ) ∧
      deriv F (x₀ : ℂ) = ((deriv f x₀ : ℝ) : ℂ) := by
  obtain ⟨r, hr, F, hF_ball, hF_real, hF_star⟩ := exists_complexification_real hf
  have hF_an : AnalyticAt ℂ F (x₀ : ℂ) := hF_ball _ (Metric.mem_ball_self hr)
  have hF_ev : (fun x : ℝ ↦ F (x : ℂ)) =ᶠ[𝓝 x₀] fun x : ℝ ↦ (f x : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
    exact hF_real x (by simpa [Metric.mem_ball, Real.dist_eq] using hx)
  exact ⟨F, hF_an, hF_ev, hF_star, hF_ev.self_of_nhds, deriv_complexification_eq hf hF_an hF_ev⟩

/-- Complexification preserves analytic order of vanishing at a real base point $x_0$. -/
theorem analyticOrderAt_eq_of_eventuallyEq_ofReal {h : ℝ → ℝ} {H : ℂ → ℂ} {x₀ : ℝ}
    (hh : AnalyticAt ℝ h x₀) (hH : AnalyticAt ℂ H (x₀ : ℂ))
    (heq : (fun x : ℝ ↦ H (x : ℂ)) =ᶠ[𝓝 x₀] fun x : ℝ ↦ (h x : ℂ)) :
    analyticOrderAt H (x₀ : ℂ) = analyticOrderAt h x₀ := by
  cases hk : analyticOrderAt h x₀ with
  | top =>
    have hzero : h =ᶠ[𝓝 x₀] 0 := analyticOrderAt_eq_top.mp hk
    exact analyticOrderAt_eq_top.mpr (eventuallyEq_of_eventually_real_univariate hH analyticAt_const
      (by filter_upwards [heq, hzero] with x hx1 hx2; simp [hx1, hx2]))
  | coe n =>
    obtain ⟨g, hg_an, hg0, hhg⟩ := hh.analyticOrderAt_eq_natCast.mp hk
    obtain ⟨G, hG_an, hG_ev, _, hG0, _⟩ := exists_complexification_germ hg_an
    have hG0_ne : G (x₀ : ℂ) ≠ 0 := by rw [hG0]; exact Complex.ofReal_ne_zero.mpr hg0
    have hHG : H =ᶠ[𝓝 (x₀ : ℂ)] fun z ↦ (z - (x₀ : ℂ)) ^ n • G z := by
      refine eventuallyEq_of_eventually_real_univariate hH
        (((analyticAt_id.sub analyticAt_const).pow n).smul hG_an) ?_
      filter_upwards [heq, hG_ev, hhg] with x hxe hxg hx
      rw [hxe, hxg]
      have hcast := congrArg ((↑) : ℝ → ℂ) hx
      simpa [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul] using hcast
    exact hH.analyticOrderAt_eq_natCast.mpr ⟨G, hG_an, hG0_ne, hHG⟩

/-- Complexification preserves the shifted analytic order of vanishing
$\mathrm{ord}_{x_0}(F - F(x_0)) = \mathrm{ord}_{x_0}(f - f(x_0))$. -/
theorem analyticOrderAt_complexification_eq {f : ℝ → ℝ} {F : ℂ → ℂ} {x₀ : ℝ}
    (hf : AnalyticAt ℝ f x₀) (hF : AnalyticAt ℂ F (x₀ : ℂ))
    (heq : (fun x : ℝ ↦ F (x : ℂ)) =ᶠ[𝓝 x₀] fun x : ℝ ↦ (f x : ℂ)) :
    analyticOrderAt (fun z : ℂ ↦ F z - F (x₀ : ℂ)) (x₀ : ℂ) =
      analyticOrderAt (fun x : ℝ ↦ f x - f x₀) x₀ := by
  have h0 : F (x₀ : ℂ) = (f x₀ : ℂ) := heq.self_of_nhds
  refine analyticOrderAt_eq_of_eventuallyEq_ofReal (hf.sub analyticAt_const)
    (hF.sub analyticAt_const) ?_
  filter_upwards [heq] with x hx
  simp [hx, h0]

/-- Real restriction of a conjugation-symmetric holomorphic germ: if $\varphi \colon \mathbb{C} \to
\mathbb{C}$ is analytic at $(x_0 : \mathbb{C})$ and commutes with complex conjugation near
$(x_0 : \mathbb{C})$, then $\psi(x) := \mathrm{Re}(\varphi(x))$ is real analytic at $x_0$,
satisfies $(\psi(x) : \mathbb{C}) = \varphi(x)$ near $x_0$, and has derivative
$\psi'(x_0) = \mathrm{Re}(\varphi'(x_0))$. -/
theorem analyticAt_re_ofReal_of_analyticAt {φ : ℂ → ℂ} {x₀ : ℝ}
    (hφ : AnalyticAt ℂ φ (x₀ : ℂ))
    (hstar : ∀ᶠ z in 𝓝 (x₀ : ℂ), φ (star z) = star (φ z)) :
    AnalyticAt ℝ (fun x : ℝ ↦ (φ (x : ℂ)).re) x₀ ∧
      ((fun x : ℝ ↦ ((φ (x : ℂ)).re : ℂ)) =ᶠ[𝓝 x₀] fun x : ℝ ↦ φ (x : ℂ)) ∧
      deriv (fun x : ℝ ↦ (φ (x : ℂ)).re) x₀ = (deriv φ (x₀ : ℂ)).re := by
  have hψ_an : AnalyticAt ℝ (fun x : ℝ ↦ (φ (x : ℂ)).re) x₀ :=
    (Complex.reCLM.analyticAt _).comp
      ((hφ.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x₀))
  have hψ_eq : (fun x : ℝ ↦ ((φ (x : ℂ)).re : ℂ)) =ᶠ[𝓝 x₀] fun x : ℝ ↦ φ (x : ℂ) :=
    TauCeti.eventually_ofReal_re_eq Complex.continuous_ofReal.continuousAt
      (fun _ : ℝ ↦ by simp) hstar
  have hψ_hd : HasDerivAt (fun x : ℝ ↦ (φ (x : ℂ)).re) (deriv φ (x₀ : ℂ)).re x₀ := by
    simpa [Function.comp_def] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₀ hφ.differentiableAt.hasDerivAt.comp_ofReal
  exact ⟨hψ_an, hψ_eq, hψ_hd.deriv⟩

private lemma exists_analytic_inv_nhds {φ : ℝ → ℝ} {s : Set ℝ}
    (hφ : AnalyticAt ℝ φ 0) (hφ0 : φ 0 = 0) (hd : deriv φ 0 ≠ 0) (hs : s ∈ 𝓝 (0 : ℝ)) :
    ∃ (U V : Set ℝ) (αInv : ℝ → ℝ),
      IsOpen U ∧ IsOpen V ∧ (0 : ℝ) ∈ U ∧ (0 : ℝ) ∈ V ∧ U ⊆ s ∧
      MapsTo φ U V ∧ MapsTo αInv V U ∧
      AnalyticOnNhd ℝ φ U ∧ AnalyticOnNhd ℝ αInv V ∧
      LeftInvOn αInv φ U ∧ RightInvOn αInv φ V ∧ αInv 0 = 0 := by
  obtain ⟨Θ, hΘ_coe, h0_src, hsrc_sub, hφ_src, hψ_tgt⟩ :=
    hφ.exists_openPartialHomeomorph
      (hφ.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).hasFDerivAt.fderiv hs
  have hΘ0 : Θ 0 = 0 := by rw [hΘ_coe, hφ0]
  have h0_tgt : (0 : ℝ) ∈ Θ.target := hΘ0 ▸ Θ.map_source h0_src
  have hinv0 : Θ.symm 0 = 0 := (congrArg Θ.symm hΘ0.symm).trans (Θ.left_inv h0_src)
  refine ⟨Θ.source, Θ.target, Θ.symm, Θ.open_source, Θ.open_target, h0_src, h0_tgt, hsrc_sub,
    fun x hx ↦ hΘ_coe ▸ Θ.map_source hx, fun y hy ↦ Θ.map_target hy, hφ_src, hψ_tgt,
    fun x hx ↦ by simpa [hΘ_coe] using Θ.left_inv hx,
    fun y hy ↦ by simpa [hΘ_coe] using Θ.right_inv hy, hinv0⟩

end ComplexificationAndReflection

/-! ### Real Koenigs linearization (hyperbolic fixed points) -/

section RealKoenigs

/-- A map $\varphi \colon \mathbb{R} \to \mathbb{R}$ is a normalized real Koenigs linearizer of $f$
at $x_0$ if $\varphi$ is real analytic at $x_0$, vanishes at $x_0$ with derivative $1$, and
satisfies Schröder's equation $\varphi(f(x)) = f'(x_0) \varphi(x)$ on a neighborhood of $x_0$. -/
def IsRealKoenigsLinearizer (f φ : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  AnalyticAt ℝ φ x₀ ∧ φ x₀ = 0 ∧ deriv φ x₀ = 1 ∧
    (fun x ↦ φ (f x)) =ᶠ[𝓝 x₀] fun x ↦ deriv f x₀ * φ x

/-- Definitional unfolding of `Dynamics.IsRealKoenigsLinearizer`. -/
theorem isRealKoenigsLinearizer_def (f φ : ℝ → ℝ) (x₀ : ℝ) :
    IsRealKoenigsLinearizer f φ x₀ =
      (AnalyticAt ℝ φ x₀ ∧ φ x₀ = 0 ∧ deriv φ x₀ = 1 ∧
        (fun x ↦ φ (f x)) =ᶠ[𝓝 x₀] fun x ↦ deriv f x₀ * φ x) := rfl

/-- Simp characterization of `Dynamics.IsRealKoenigsLinearizer`. -/
@[simp, grind =]
theorem isRealKoenigsLinearizer_iff {f φ : ℝ → ℝ} {x₀ : ℝ} :
    IsRealKoenigsLinearizer f φ x₀ ↔
      AnalyticAt ℝ φ x₀ ∧ φ x₀ = 0 ∧ deriv φ x₀ = 1 ∧
        (fun x ↦ φ (f x)) =ᶠ[𝓝 x₀] fun x ↦ deriv f x₀ * φ x := Iff.rfl

namespace IsRealKoenigsLinearizer

/-- A normalized real Koenigs linearizer $\varphi$ at $x_0$ is real analytic at $x_0$. -/
theorem analyticAt {f φ : ℝ → ℝ} {x₀ : ℝ} (h : IsRealKoenigsLinearizer f φ x₀) :
    AnalyticAt ℝ φ x₀ := h.1

/-- A normalized real Koenigs linearizer $\varphi$ at $x_0$ is differentiable at $x_0$. -/
theorem differentiableAt {f φ : ℝ → ℝ} {x₀ : ℝ} (h : IsRealKoenigsLinearizer f φ x₀) :
    DifferentiableAt ℝ φ x₀ := h.analyticAt.differentiableAt

/-- A normalized real Koenigs linearizer $\varphi$ at $x_0$ is continuous at $x_0$. -/
theorem continuousAt {f φ : ℝ → ℝ} {x₀ : ℝ} (h : IsRealKoenigsLinearizer f φ x₀) :
    ContinuousAt φ x₀ := h.analyticAt.continuousAt

/-- A normalized real Koenigs linearizer $\varphi$ at $x_0$ vanishes at $x_0$. -/
theorem map_eq_zero {f φ : ℝ → ℝ} {x₀ : ℝ} (h : IsRealKoenigsLinearizer f φ x₀) : φ x₀ = 0 := h.2.1

/-- A normalized real Koenigs linearizer $\varphi$ at $x_0$ has unit derivative at $x_0$. -/
theorem deriv_eq_one {f φ : ℝ → ℝ} {x₀ : ℝ} (h : IsRealKoenigsLinearizer f φ x₀) :
    deriv φ x₀ = 1 := h.2.2.1

/-- A normalized real Koenigs linearizer $\varphi$ at $x_0$ has nonzero derivative at $x_0$. -/
theorem deriv_ne_zero {f φ : ℝ → ℝ} {x₀ : ℝ} (h : IsRealKoenigsLinearizer f φ x₀) :
    deriv φ x₀ ≠ 0 := by rw [h.deriv_eq_one]; exact one_ne_zero

/-- A normalized real Koenigs linearizer satisfies Schröder's equation near $x_0$. -/
theorem comp_eventuallyEq {f φ : ℝ → ℝ} {x₀ : ℝ} (h : IsRealKoenigsLinearizer f φ x₀) :
    (fun x ↦ φ (f x)) =ᶠ[𝓝 x₀] fun x ↦ deriv f x₀ * φ x := h.2.2.2

/-- Iterated Schröder equation $\varphi(f^{[n]}(x)) = f'(x_0)^n \varphi(x)$ near a continuous fixed
point $x_0$. -/
theorem comp_iterate_eventuallyEq {f φ : ℝ → ℝ} {x₀ : ℝ}
    (h : IsRealKoenigsLinearizer f φ x₀) (hf : ContinuousAt f x₀) (hfix : f x₀ = x₀) (n : ℕ) :
    (fun x ↦ φ (f^[n] x)) =ᶠ[𝓝 x₀] fun x ↦ deriv f x₀ ^ n * φ x := by
  have hft : Tendsto f (𝓝 x₀) (𝓝 x₀) := by simpa [hfix] using hf.tendsto
  induction n with
  | zero => filter_upwards with x; simp
  | succ n ih =>
    filter_upwards [hft.eventually ih, h.comp_eventuallyEq] with x hx₁ hx₂
    rw [iterate_succ_apply, hx₁, hx₂, pow_succ]; ring

/-- Germ congruence in the linearizer argument at a continuous fixed point. -/
theorem congr_right {f φ₁ φ₂ : ℝ → ℝ} {x₀ : ℝ}
    (h : IsRealKoenigsLinearizer f φ₁ x₀) (hφ : φ₁ =ᶠ[𝓝 x₀] φ₂)
    (hf : ContinuousAt f x₀) (hfix : f x₀ = x₀) :
    IsRealKoenigsLinearizer f φ₂ x₀ := by
  have hft : Tendsto f (𝓝 x₀) (𝓝 x₀) := by simpa [hfix] using hf.tendsto
  refine ⟨h.analyticAt.congr hφ, hφ.symm.eq_of_nhds.trans h.map_eq_zero,
    hφ.symm.deriv_eq.trans h.deriv_eq_one, ?_⟩
  filter_upwards [h.comp_eventuallyEq, hφ, hft.eventually hφ] with x hx h₁ h₂
  rw [← h₂, hx, h₁]

/-- Full germ congruence in both $f$ and $\varphi$ at a continuous fixed point. -/
theorem congr {f₁ f₂ φ₁ φ₂ : ℝ → ℝ} {x₀ : ℝ}
    (hf_eq : f₁ =ᶠ[𝓝 x₀] f₂) (hφ_eq : φ₁ =ᶠ[𝓝 x₀] φ₂)
    (hf₁ : ContinuousAt f₁ x₀) (hfix₁ : f₁ x₀ = x₀) :
    IsRealKoenigsLinearizer f₁ φ₁ x₀ ↔ IsRealKoenigsLinearizer f₂ φ₂ x₀ := by
  have hf₂ : ContinuousAt f₂ x₀ := hf₁.congr hf_eq
  have hfix₂ : f₂ x₀ = x₀ := (hf_eq.self_of_nhds).symm.trans hfix₁
  constructor <;> intro h
  · have h' := h.congr_right hφ_eq hf₁ hfix₁
    refine ⟨h'.analyticAt, h'.map_eq_zero, h'.deriv_eq_one, ?_⟩
    filter_upwards [h'.comp_eventuallyEq, hf_eq] with x hx hfx
    rw [← hfx, hx, hf_eq.deriv_eq]
  · have h' := h.congr_right hφ_eq.symm hf₂ hfix₂
    refine ⟨h'.analyticAt, h'.map_eq_zero, h'.deriv_eq_one, ?_⟩
    filter_upwards [h'.comp_eventuallyEq, hf_eq] with x hx hfx
    rw [hfx, hx, hf_eq.deriv_eq]

end IsRealKoenigsLinearizer

private lemma isKoenigsLinearizer_star_comp_star {F Φ : ℂ → ℂ} {x₀ : ℝ}
    (hF_star : ∀ z : ℂ, F (star z) = star (F z))
    (hF_deriv_real : star (deriv F (x₀ : ℂ)) = deriv F (x₀ : ℂ))
    (hΦ : IsKoenigsLinearizer F Φ (x₀ : ℂ)) :
    IsKoenigsLinearizer F (fun z : ℂ ↦ star (Φ (star z))) (x₀ : ℂ) := by
  have hx₀ : star (x₀ : ℂ) = (x₀ : ℂ) := by simp
  have hΨ_an : AnalyticAt ℂ (fun z : ℂ ↦ star (Φ (star z))) (x₀ : ℂ) := by
    simpa [hx₀, Function.comp_def] using hΦ.analyticAt.star_star
  have hΨ_d : deriv (fun z : ℂ ↦ star (Φ (star z))) (x₀ : ℂ) = star (deriv Φ (x₀ : ℂ)) := by
    simpa [Function.comp_def, Complex.star_def] using congrFun (deriv_star_conj (f := Φ)) (x₀ : ℂ)
  refine ⟨hΨ_an, by simp [hx₀, hΦ.map_eq_zero], by rw [hΨ_d, hΦ.deriv_eq_one, star_one], ?_⟩
  have hst : Tendsto star (𝓝 (x₀ : ℂ)) (𝓝 (x₀ : ℂ)) := by
    simpa [hx₀] using star_tendsto_star (x₀ : ℂ)
  filter_upwards [hst.eventually hΦ.comp_eventuallyEq] with z hz
  simp only [Function.comp_apply] at hz ⊢
  calc
    star (Φ (star (F z))) = star (Φ (F (star z))) := by rw [← hF_star z]
    _ = star (deriv F (x₀ : ℂ) * Φ (star z)) := congrArg star hz
    _ = deriv F (x₀ : ℂ) * star (Φ (star z)) := by rw [star_mul', hF_deriv_real]

/-- **Uniqueness of normalized real Koenigs linearizers**: any two normalized real Koenigs
linearizers of $f$ at a hyperbolic fixed point $x_0$ ($f'(x_0) \ne 0$ and
$\lvert f'(x_0) \rvert \ne 1$) agree on a neighborhood of $x_0$. -/
theorem IsRealKoenigsLinearizer.eventuallyEq {f φ₁ φ₂ : ℝ → ℝ} {x₀ : ℝ}
    (hφ₁ : IsRealKoenigsLinearizer f φ₁ x₀) (hφ₂ : IsRealKoenigsLinearizer f φ₂ x₀)
    (hf : AnalyticAt ℝ f x₀) (hfix : f x₀ = x₀)
    (hd0 : deriv f x₀ ≠ 0) (hd1 : |deriv f x₀| ≠ 1) :
    φ₁ =ᶠ[𝓝 x₀] φ₂ := by
  obtain ⟨F, hF_an, hF_ev, _, hF0, hF_deriv⟩ := exists_complexification_germ hf
  obtain ⟨Φ₁, hΦ₁_an, hΦ₁_ev, _, hΦ₁0, hΦ₁_d⟩ := exists_complexification_germ hφ₁.analyticAt
  obtain ⟨Φ₂, hΦ₂_an, hΦ₂_ev, _, hΦ₂0, hΦ₂_d⟩ := exists_complexification_germ hφ₂.analyticAt
  have hF_fix : IsFixedPt F (x₀ : ℂ) := by rw [IsFixedPt, hF0, hfix]
  have hnorm_eq : ‖deriv F (x₀ : ℂ)‖ = |deriv f x₀| := by
    rw [hF_deriv, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 < ‖deriv F (x₀ : ℂ)‖ := hnorm_eq ▸ abs_pos.mpr hd0
  have h1 : ‖deriv F (x₀ : ℂ)‖ ≠ 1 := hnorm_eq ▸ hd1
  have hft : Tendsto f (𝓝 x₀) (𝓝 x₀) := by simpa [hfix] using hf.continuousAt.tendsto
  have mk_c : ∀ {φ : ℝ → ℝ} {Φ : ℂ → ℂ}, IsRealKoenigsLinearizer f φ x₀ →
      AnalyticAt ℂ Φ (x₀ : ℂ) → ((fun x : ℝ ↦ Φ (x : ℂ)) =ᶠ[𝓝 x₀] fun x : ℝ ↦ (φ x : ℂ)) →
      Φ (x₀ : ℂ) = (φ x₀ : ℂ) → deriv Φ (x₀ : ℂ) = ((deriv φ x₀ : ℝ) : ℂ) →
      IsKoenigsLinearizer F Φ (x₀ : ℂ) := by
    intro φ Φ hφ hΦ_an hΦ_ev hΦ0 hΦ_d
    refine ⟨hΦ_an, by rw [hΦ0, hφ.map_eq_zero, Complex.ofReal_zero],
      by rw [hΦ_d, hφ.deriv_eq_one, Complex.ofReal_one], ?_⟩
    refine eventuallyEq_of_eventually_real_univariate (hΦ_an.comp_of_eq hF_an hF_fix.eq)
      (analyticAt_const.mul hΦ_an) ?_
    filter_upwards [hF_ev, hΦ_ev, hft.eventually hΦ_ev, hφ.comp_eventuallyEq] with x hxf hxr hfxr hs
    simp only [Function.comp_apply]
    rw [hxf, hfxr, hxr, hF_deriv, hs, Complex.ofReal_mul]
  have hC₁ := mk_c hφ₁ hΦ₁_an hΦ₁_ev hΦ₁0 hΦ₁_d
  have hC₂ := mk_c hφ₂ hΦ₂_an hΦ₂_ev hΦ₂0 hΦ₂_d
  have hreal_eq : ∀ᶠ x : ℝ in 𝓝 x₀, Φ₁ (x : ℂ) = Φ₂ (x : ℂ) :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually
      (hC₁.eventuallyEq hC₂ hF_an hF_fix h0 h1)
  filter_upwards [hΦ₁_ev, hΦ₂_ev, hreal_eq] with x hx₁ hx₂ hxe
  exact Complex.ofReal_injective (by rw [← hx₁, hxe, hx₂])

/-- **Real Koenigs linearization (hyperbolic fixed points)**: if $f \colon \mathbb{R} \to
\mathbb{R}$ is real analytic at a fixed point $x_0$ with $f'(x_0) \ne 0$ and
$\lvert f'(x_0) \rvert \ne 1$, then $f$ admits a normalized real Koenigs linearizer
$\varphi \colon \mathbb{R} \to \mathbb{R}$ at $x_0$. -/
theorem exists_isRealKoenigsLinearizer {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : AnalyticAt ℝ f x₀) (hfix : f x₀ = x₀)
    (hd0 : deriv f x₀ ≠ 0) (hd1 : |deriv f x₀| ≠ 1) :
    ∃ φ : ℝ → ℝ, IsRealKoenigsLinearizer f φ x₀ := by
  obtain ⟨F, hF_an, hF_ev, hF_star, hF0, hF_deriv⟩ := exists_complexification_germ hf
  have hF_fix : IsFixedPt F (x₀ : ℂ) := by rw [IsFixedPt, hF0, hfix]
  have hnorm_eq : ‖deriv F (x₀ : ℂ)‖ = |deriv f x₀| := by
    rw [hF_deriv, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 < ‖deriv F (x₀ : ℂ)‖ := hnorm_eq ▸ abs_pos.mpr hd0
  have h1 : ‖deriv F (x₀ : ℂ)‖ ≠ 1 := hnorm_eq ▸ hd1
  obtain ⟨Φ, hΦ⟩ := exists_isKoenigsLinearizer_of_norm_deriv_ne_one hF_an hF_fix h0 h1
  have hΨ := isKoenigsLinearizer_star_comp_star hF_star (by rw [hF_deriv]; simp) hΦ
  have hΦ_star : ∀ᶠ z in 𝓝 (x₀ : ℂ), Φ (star z) = star (Φ z) := by
    filter_upwards [hΨ.eventuallyEq hΦ hF_an hF_fix h0 h1] with z hz
    simpa [star_star] using congrArg star hz
  obtain ⟨hφ_an, hφ_eq, hφ_d⟩ := analyticAt_re_ofReal_of_analyticAt hΦ.analyticAt hΦ_star
  refine ⟨fun x ↦ (Φ (x : ℂ)).re, hφ_an, by simp [hΦ.map_eq_zero],
    by rw [hφ_d, hΦ.deriv_eq_one]; simp, ?_⟩
  have hft : Tendsto f (𝓝 x₀) (𝓝 x₀) := by simpa [hfix] using hf.continuousAt.tendsto
  have hΦ_ev_real : ∀ᶠ x : ℝ in 𝓝 x₀, Φ (F (x : ℂ)) = deriv F (x₀ : ℂ) * Φ (x : ℂ) :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually hΦ.comp_eventuallyEq
  filter_upwards [hF_ev, hφ_eq, hft.eventually hφ_eq, hΦ_ev_real] with x hxf h1x h2x h3x
  apply Complex.ofReal_injective
  calc
    ((Φ (f x : ℂ)).re : ℂ) = Φ (f x : ℂ) := h2x
    _ = Φ (F (x : ℂ)) := by rw [hxf]
    _ = deriv F (x₀ : ℂ) * Φ (x : ℂ) := h3x
    _ = ((deriv f x₀ : ℝ) : ℂ) * ((Φ (x : ℂ)).re : ℂ) := by rw [hF_deriv, h1x]
    _ = ((deriv f x₀ * (Φ (x : ℂ)).re : ℝ) : ℂ) := by rw [Complex.ofReal_mul]

/-- **Local real-analytic linear conjugacy at $0$**: if $f \colon \mathbb{R} \to \mathbb{R}$ is real
analytic at $0$ with $f(0) = 0$, $f'(0) \ne 0$, and $\lvert f'(0) \rvert \ne 1$, then there exist
open neighborhoods $U, V$ of $0$ and mutually inverse real-analytic maps $\alpha \colon U \to V$
and $\alpha^{-1} \colon V \to U$ fixing $0$ with $\alpha'(0) = 1$ such that
$\alpha(f(\alpha^{-1}(x))) = f'(0) x$ and $\alpha(f^{[2]}(\alpha^{-1}(x))) = f'(0)^2 x$ for all
$x \in V$, with $0 < f'(0)^2$. -/
theorem exists_realAnalytic_linear_conj_of_abs_deriv_ne {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 0) (hd0 : deriv f 0 ≠ 0) (hd1 : |deriv f 0| ≠ 1) :
    ∃ (U V : Set ℝ) (α αInv : ℝ → ℝ),
      IsOpen U ∧ IsOpen V ∧ (0 : ℝ) ∈ U ∧ (0 : ℝ) ∈ V ∧
      MapsTo α U V ∧ MapsTo αInv V U ∧
      AnalyticOnNhd ℝ α U ∧ AnalyticOnNhd ℝ αInv V ∧
      LeftInvOn αInv α U ∧ RightInvOn αInv α V ∧
      α 0 = 0 ∧ αInv 0 = 0 ∧ deriv α 0 = 1 ∧
      (∀ x ∈ V, α (f (αInv x)) = deriv f 0 * x) ∧
      (∀ x ∈ V, α (f^[2] (αInv x)) = deriv f 0 ^ 2 * x) ∧
      0 < deriv f 0 ^ 2 := by
  obtain ⟨α, hα⟩ := exists_isRealKoenigsLinearizer hf hf0 hd0 hd1
  have hs : {z : ℝ | α (f z) = deriv f 0 * α z ∧ α (f^[2] z) = deriv f 0 ^ 2 * α z} ∈
      𝓝 (0 : ℝ) := hα.comp_eventuallyEq.and (hα.comp_iterate_eventuallyEq hf.continuousAt hf0 2)
  obtain ⟨U, V, αInv, hUo, hVo, h0U, h0V, hUs, hm1, hm2, han1, han2, hli, hri, hinv0⟩ :=
    exists_analytic_inv_nhds hα.analyticAt hα.map_eq_zero hα.deriv_ne_zero hs
  refine ⟨U, V, α, αInv, hUo, hVo, h0U, h0V, hm1, hm2, han1, han2, hli, hri,
    hα.map_eq_zero, hinv0, hα.deriv_eq_one, ?_, ?_, sq_pos_of_ne_zero hd0⟩
  · intro x hx; have h1 := (hUs (hm2 hx)).1; rwa [hri hx] at h1
  · intro x hx; have h2 := (hUs (hm2 hx)).2; rwa [hri hx] at h2

/-- **Superattracting obstruction**: at a continuous fixed point $x_0$ with $f'(x_0) = 0$, if $f$
is not locally constant near $x_0$, then no normalized real Koenigs linearizer of $f$ exists at
$x_0$. -/
theorem not_isRealKoenigsLinearizer_of_deriv_eq_zero {f φ : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousAt f x₀) (hfix : f x₀ = x₀) (hd0 : deriv f x₀ = 0)
    (hne : ¬ (f =ᶠ[𝓝 x₀] fun _ ↦ x₀)) :
    ¬ IsRealKoenigsLinearizer f φ x₀ := by
  intro hφ
  apply hne
  have hdslope_ne : ∀ᶠ w in 𝓝 x₀, dslope φ x₀ w ≠ 0 :=
    (hφ.analyticAt.dslope x₀).continuousAt.eventually_ne
      (by rw [dslope_same]; exact hφ.deriv_ne_zero)
  have hφ_inj0 : ∀ᶠ w in 𝓝 x₀, φ w = 0 → w = x₀ := by
    filter_upwards [hdslope_ne] with w hw hφw
    have hsub : (w - x₀) * dslope φ x₀ w = 0 := by
      simpa [hφ.map_eq_zero, hφw] using sub_smul_dslope φ x₀ w
    exact (mul_eq_zero.mp hsub).elim sub_eq_zero.mp fun hds ↦ False.elim (hw hds)
  have hft : Tendsto f (𝓝 x₀) (𝓝 x₀) := by simpa [hfix] using hf.tendsto
  filter_upwards [hft.eventually hφ_inj0, hφ.comp_eventuallyEq] with x hx₁ hx₂
  simp only [hd0, zero_mul] at hx₂
  exact hx₁ hx₂

end RealKoenigs

/-! ### Real Böttcher coordinates (superattracting fixed points) -/

section RealBoettcher

/-- A map $\varphi \colon \mathbb{R} \to \mathbb{R}$ is a real Böttcher coordinate of sign
$\sigma \in \{1, -1\}$ and degree $d \ge 2$ for $f$ at $x_0$ if $\varphi$ is real analytic at
$x_0$, $\varphi(x_0) = 0$, $\varphi'(x_0) \ne 0$, $2 \le d$, $\sigma \in \{1, -1\}$, and
$\varphi(f(x)) = \sigma \varphi(x)^d$ on a neighborhood of $x_0$. -/
def IsRealBoettcherCoord (f φ : ℝ → ℝ) (x₀ : ℝ) (σ : ℝ) (d : ℕ) : Prop :=
  AnalyticAt ℝ φ x₀ ∧ φ x₀ = 0 ∧ deriv φ x₀ ≠ 0 ∧ 2 ≤ d ∧ (σ = 1 ∨ σ = -1) ∧
    (fun x ↦ φ (f x)) =ᶠ[𝓝 x₀] fun x ↦ σ * φ x ^ d

/-- Definitional unfolding of `Dynamics.IsRealBoettcherCoord`. -/
theorem isRealBoettcherCoord_def (f φ : ℝ → ℝ) (x₀ : ℝ) (σ : ℝ) (d : ℕ) :
    IsRealBoettcherCoord f φ x₀ σ d =
      (AnalyticAt ℝ φ x₀ ∧ φ x₀ = 0 ∧ deriv φ x₀ ≠ 0 ∧ 2 ≤ d ∧ (σ = 1 ∨ σ = -1) ∧
        (fun x ↦ φ (f x)) =ᶠ[𝓝 x₀] fun x ↦ σ * φ x ^ d) := rfl

/-- Simp characterization of `Dynamics.IsRealBoettcherCoord`. -/
@[simp, grind =]
theorem isRealBoettcherCoord_iff {f φ : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ} :
    IsRealBoettcherCoord f φ x₀ σ d ↔
      AnalyticAt ℝ φ x₀ ∧ φ x₀ = 0 ∧ deriv φ x₀ ≠ 0 ∧ 2 ≤ d ∧ (σ = 1 ∨ σ = -1) ∧
        (fun x ↦ φ (f x)) =ᶠ[𝓝 x₀] fun x ↦ σ * φ x ^ d := Iff.rfl

namespace IsRealBoettcherCoord

/-- A real Böttcher coordinate is real analytic at $x_0$. -/
theorem analyticAt {f φ : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ} (h : IsRealBoettcherCoord f φ x₀ σ d) :
    AnalyticAt ℝ φ x₀ := h.1

/-- A real Böttcher coordinate is differentiable at $x_0$. -/
theorem differentiableAt {f φ : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ} (h : IsRealBoettcherCoord f φ x₀ σ d) :
    DifferentiableAt ℝ φ x₀ := h.analyticAt.differentiableAt

/-- A real Böttcher coordinate is continuous at $x_0$. -/
theorem continuousAt {f φ : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ} (h : IsRealBoettcherCoord f φ x₀ σ d) :
    ContinuousAt φ x₀ := h.analyticAt.continuousAt

/-- A real Böttcher coordinate vanishes at $x_0$. -/
theorem map_eq_zero {f φ : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ} (h : IsRealBoettcherCoord f φ x₀ σ d) :
    φ x₀ = 0 := h.2.1

/-- A real Böttcher coordinate has nonzero derivative at $x_0$. -/
theorem deriv_ne_zero {f φ : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ} (h : IsRealBoettcherCoord f φ x₀ σ d) :
    deriv φ x₀ ≠ 0 := h.2.2.1

/-- The degree of a real Böttcher coordinate satisfies $2 \le d$. -/
theorem two_le {f φ : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ} (h : IsRealBoettcherCoord f φ x₀ σ d) :
    2 ≤ d := h.2.2.2.1

/-- The sign parameter $\sigma$ lies in $\{1, -1\}$. -/
theorem sign_eq {f φ : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ} (h : IsRealBoettcherCoord f φ x₀ σ d) :
    σ = 1 ∨ σ = -1 := h.2.2.2.2.1

/-- A real Böttcher coordinate satisfies $\varphi(f(x)) = \sigma \varphi(x)^d$ near $x_0$. -/
theorem comp_eventuallyEq {f φ : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ} (h : IsRealBoettcherCoord f φ x₀ σ d) :
    (fun x ↦ φ (f x)) =ᶠ[𝓝 x₀] fun x ↦ σ * φ x ^ d := h.2.2.2.2.2

/-- Germ congruence in the Böttcher coordinate at a continuous fixed point. -/
theorem congr_right {f φ₁ φ₂ : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ}
    (h : IsRealBoettcherCoord f φ₁ x₀ σ d) (hφ : φ₁ =ᶠ[𝓝 x₀] φ₂)
    (hf : ContinuousAt f x₀) (hfix : f x₀ = x₀) :
    IsRealBoettcherCoord f φ₂ x₀ σ d := by
  have hft : Tendsto f (𝓝 x₀) (𝓝 x₀) := by simpa [hfix] using hf.tendsto
  refine ⟨h.analyticAt.congr hφ, hφ.symm.eq_of_nhds.trans h.map_eq_zero,
    hφ.symm.deriv_eq ▸ h.deriv_ne_zero, h.two_le, h.sign_eq, ?_⟩
  filter_upwards [h.comp_eventuallyEq, hφ, hft.eventually hφ] with x hx h₁ h₂
  rw [← h₂, hx, h₁]

/-- Full germ congruence in both $f$ and $\varphi$ at a continuous fixed point. -/
theorem congr {f₁ f₂ φ₁ φ₂ : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ}
    (hf_eq : f₁ =ᶠ[𝓝 x₀] f₂) (hφ_eq : φ₁ =ᶠ[𝓝 x₀] φ₂)
    (hf₁ : ContinuousAt f₁ x₀) (hfix₁ : f₁ x₀ = x₀) :
    IsRealBoettcherCoord f₁ φ₁ x₀ σ d ↔ IsRealBoettcherCoord f₂ φ₂ x₀ σ d := by
  have hf₂ : ContinuousAt f₂ x₀ := hf₁.congr hf_eq
  have hfix₂ : f₂ x₀ = x₀ := (hf_eq.self_of_nhds).symm.trans hfix₁
  constructor <;> intro h
  · have h' := h.congr_right hφ_eq hf₁ hfix₁
    refine ⟨h'.analyticAt, h'.map_eq_zero, h'.deriv_ne_zero, h'.two_le, h'.sign_eq, ?_⟩
    filter_upwards [h'.comp_eventuallyEq, hf_eq] with x hx hfx
    rw [← hfx, hx]
  · have h' := h.congr_right hφ_eq.symm hf₂ hfix₂
    refine ⟨h'.analyticAt, h'.map_eq_zero, h'.deriv_ne_zero, h'.two_le, h'.sign_eq, ?_⟩
    filter_upwards [h'.comp_eventuallyEq, hf_eq] with x hx hfx
    rw [hfx, hx]

/-- Any differentiable fixed point admitting a real Böttcher coordinate has vanishing first
derivative $f'(x_0) = 0$. -/
theorem deriv_eq_zero {f φ : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ}
    (h : IsRealBoettcherCoord f φ x₀ σ d) (hf : DifferentiableAt ℝ f x₀) (hfix : f x₀ = x₀) :
    deriv f x₀ = 0 := by
  have hd_lhs : HasDerivAt (φ ∘ f) (deriv φ x₀ * deriv f x₀) x₀ := by
    have hφ' : HasDerivAt φ (deriv φ x₀) (f x₀) := by
      rw [hfix]; exact h.differentiableAt.hasDerivAt
    exact hφ'.comp x₀ hf.hasDerivAt
  have hd_rhs : HasDerivAt (fun x ↦ σ * φ x ^ d) 0 x₀ := by
    have hpow := (h.differentiableAt.hasDerivAt.pow d).const_mul σ
    have hval : σ * (↑d * φ x₀ ^ (d - 1) * deriv φ x₀) = 0 := by
      rw [h.map_eq_zero, zero_pow (by have := h.two_le; omega)]; ring
    rwa [hval] at hpow
  exact (mul_eq_zero.mp
    ((hd_lhs.congr_of_eventuallyEq h.comp_eventuallyEq.symm).unique hd_rhs)).resolve_left
    h.deriv_ne_zero

end IsRealBoettcherCoord

private noncomputable def signTwistRoot (σ : ℝ) (d : ℕ) : ℂ :=
  if σ = 1 then 1 else Complex.exp (Real.pi * Complex.I / ((d - 1 : ℕ) : ℂ))

private lemma signTwistRoot_ne_zero (σ : ℝ) (d : ℕ) : signTwistRoot σ d ≠ 0 := by
  unfold signTwistRoot; split_ifs <;> simp [Complex.exp_ne_zero]

private lemma signTwistRoot_pow_sub_one {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {d : ℕ} (hd : 2 ≤ d) :
    signTwistRoot σ d ^ (d - 1) = (σ : ℂ) := by
  rcases hσ with rfl | rfl
  · simp [signTwistRoot]
  · have hne : ((d - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hneg : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [signTwistRoot, hneg, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one]
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hne, Complex.exp_pi_mul_I]

private lemma signTwistRoot_pow {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {d : ℕ} (hd : 2 ≤ d) :
    signTwistRoot σ d ^ d = (σ : ℂ) * signTwistRoot σ d := by
  calc
    signTwistRoot σ d ^ d = signTwistRoot σ d ^ ((d - 1) + 1) := by congr 1; omega
    _ = signTwistRoot σ d ^ (d - 1) * signTwistRoot σ d := pow_succ _ _
    _ = (σ : ℂ) * signTwistRoot σ d := by rw [signTwistRoot_pow_sub_one hσ hd]

private lemma rpow_inv_nat_pow {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : m ≠ 0) :
    (c ^ ((m : ℝ)⁻¹)) ^ m = c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm), Real.rpow_one]

/-- **Real Böttcher monomialization for a given cofactor**: if $f \colon \mathbb{R} \to \mathbb{R}$
is real analytic at $x_0$ with $f(x) - x_0 = (x - x_0)^d g(x)$ near $x_0$ ($d \ge 2$, $g$ real
analytic at $x_0$), $\sigma \in \{1, -1\}$, and $0 < \sigma g(x_0)$, then $f$ admits a real
Böttcher coordinate $\varphi$ of sign $\sigma$ and degree $d$ at $x_0$ with $\varphi'(x_0) > 0$
and $(\varphi'(x_0))^{d - 1} = \sigma g(x_0)$. Works uniformly for all $d \ge 2$ without any
parity split. -/
theorem exists_isRealBoettcherCoord_of_cofactor {f g : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hσ : σ = 1 ∨ σ = -1) (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀)
    (hσg : 0 < σ * g x₀) (hfg : (fun x ↦ f x - x₀) =ᶠ[𝓝 x₀] fun x ↦ (x - x₀) ^ d * g x) :
    ∃ φ : ℝ → ℝ, IsRealBoettcherCoord f φ x₀ σ d ∧ 0 < deriv φ x₀ ∧
      deriv φ x₀ ^ (d - 1) = σ * g x₀ := by
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hg0 : g x₀ ≠ 0 := by intro h0; rw [h0, mul_zero] at hσg; exact lt_irrefl 0 hσg
  obtain ⟨F, hF_an, hF_ev, hF_star, _, _⟩ := exists_complexification_germ hf
  obtain ⟨G, hG_an, hG_ev, _, hG0, _⟩ := exists_complexification_germ hg
  have hFG : (fun z : ℂ ↦ F z - (x₀ : ℂ)) =ᶠ[𝓝 (x₀ : ℂ)]
      fun z : ℂ ↦ (z - (x₀ : ℂ)) ^ d * G z := by
    refine eventuallyEq_of_eventually_real_univariate (hF_an.sub analyticAt_const)
      (((analyticAt_id.sub analyticAt_const).pow d).mul hG_an) ?_
    filter_upwards [hF_ev, hG_ev, hfg] with x hxf hxg hx
    rw [hxf, hxg]
    have hcast := congrArg ((↑) : ℝ → ℂ) hx
    simpa [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow] using hcast
  have hG0_ne : G (x₀ : ℂ) ≠ 0 := by rw [hG0]; exact Complex.ofReal_ne_zero.mpr hg0
  have hdeg : HasSuperattractingDegree F (x₀ : ℂ) d :=
    hasSuperattractingDegree_iff_exists_eventuallyEq_pow_mul.mpr ⟨hd, G, hG_an, hG0_ne, hFG⟩
  let r : ℝ := (σ * g x₀) ^ (((d - 1 : ℕ) : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hσg _
  have hr_pow : r ^ (d - 1) = σ * g x₀ := rpow_inv_nat_pow hσg (by omega)
  let ω : ℂ := signTwistRoot σ d
  have hω_ne : ω ≠ 0 := signTwistRoot_ne_zero σ d
  have hω_pow : ω ^ d = (σ : ℂ) * ω := signTwistRoot_pow hσ hd
  have hpow : ((r : ℂ) * ω) ^ (d - 1) = G (x₀ : ℂ) := by
    rw [mul_pow, ← Complex.ofReal_pow, hr_pow, signTwistRoot_pow_sub_one hσ hd, hG0,
      ← Complex.ofReal_mul]
    exact congrArg ((↑) : ℝ → ℂ) (by linear_combination g x₀ * hσ_sq)
  obtain ⟨_, Φ, _, _, _, _, _, _, hΦ_d, _, hΦ⟩ :=
    hdeg.exists_boettcher_ball hG_an hG0_ne hFG hpow
  let Φt : ℂ → ℂ := fun z ↦ ω⁻¹ * Φ z
  have hΦt_an : AnalyticAt ℂ Φt (x₀ : ℂ) := analyticAt_const.mul hΦ.analyticAt
  have hΦt_0 : Φt (x₀ : ℂ) = 0 := by simp [Φt, hΦ.map_eq_zero]
  have hΦt_d : deriv Φt (x₀ : ℂ) = (r : ℂ) := by
    have hd1 : HasDerivAt Φt (ω⁻¹ * ((r : ℂ) * ω)) (x₀ : ℂ) :=
      (hΦ_d ▸ hΦ.differentiableAt.hasDerivAt).const_mul ω⁻¹
    rw [hd1.deriv, mul_comm (r : ℂ) ω, ← mul_assoc, inv_mul_cancel₀ hω_ne, one_mul]
  have hΦt_conj : (Φt ∘ F) =ᶠ[𝓝 (x₀ : ℂ)] fun z ↦ (σ : ℂ) * Φt z ^ d := by
    filter_upwards [hΦ.comp_eventuallyEq] with z hz
    simp only [Function.comp_apply] at hz ⊢
    have hΦ_eq : Φ z = ω * Φt z := by simp only [Φt, ← mul_assoc, mul_inv_cancel₀ hω_ne, one_mul]
    calc
      Φt (F z) = ω⁻¹ * Φ z ^ d := by simp only [Φt, hz]
      _ = ω⁻¹ * (ω * Φt z) ^ d := by rw [hΦ_eq]
      _ = (σ : ℂ) * (ω⁻¹ * ω) * Φt z ^ d := by rw [mul_pow, hω_pow]; ring
      _ = (σ : ℂ) * Φt z ^ d := by rw [inv_mul_cancel₀ hω_ne, mul_one]
  let Ψ : ℂ → ℂ := fun z ↦ ω * star (Φt (star z))
  have hΦt_conj_an : AnalyticAt ℂ (fun z : ℂ ↦ star (Φt (star z))) (x₀ : ℂ) := by
    simpa [Function.comp_def] using hΦt_an.star_star
  have hΦt_conj_d :
      deriv (fun z : ℂ ↦ star (Φt (star z))) (x₀ : ℂ) = star (deriv Φt (x₀ : ℂ)) := by
    simpa [Function.comp_def, Complex.star_def] using congrFun (deriv_star_conj (f := Φt)) (x₀ : ℂ)
  have hΨ_an : AnalyticAt ℂ Ψ (x₀ : ℂ) := analyticAt_const.mul hΦt_conj_an
  have hΨ_d : deriv Ψ (x₀ : ℂ) = (r : ℂ) * ω := by
    have h1 := (hΦt_conj_an.differentiableAt.hasDerivAt.const_mul ω).deriv
    rw [hΦt_conj_d, hΦt_d, Complex.star_def, Complex.conj_ofReal, mul_comm] at h1
    exact h1
  have hΨ_b : IsBoettcherCoord F Ψ (x₀ : ℂ) d := by
    refine ⟨hd, hΨ_an, by simp [Ψ, hΦt_0],
      by rw [hΨ_d]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') hω_ne, ?_⟩
    have hst : Tendsto star (𝓝 (x₀ : ℂ)) (𝓝 (x₀ : ℂ)) := by
      simpa using star_tendsto_star (x₀ : ℂ)
    filter_upwards [hst.eventually hΦt_conj] with z hz
    simp only [Ψ, Function.comp_apply] at hz ⊢
    calc
      ω * star (Φt (star (F z))) = ω * star (Φt (F (star z))) := by rw [← hF_star z]
      _ = ω * star ((σ : ℂ) * Φt (star z) ^ d) := congrArg (ω * star ·) hz
      _ = ((σ : ℂ) * ω) * star (Φt (star z)) ^ d := by
          rw [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]; ring
      _ = (ω * star (Φt (star z))) ^ d := by rw [← hω_pow, mul_pow]
  have hΦt_star : ∀ᶠ z in 𝓝 (x₀ : ℂ), Φt (star z) = star (Φt z) := by
    filter_upwards [(hΨ_b.eventuallyEq_iff_deriv_eq hΦ hF_an hdeg.isFixedPt).mpr
      (by rw [hΨ_d, hΦ_d])] with z hz
    have h1 : star (Φt (star z)) = Φt z := by
      have hm := congrArg (ω⁻¹ * ·) hz
      simp only [Ψ, Φt, ← mul_assoc, inv_mul_cancel₀ hω_ne, one_mul] at hm
      exact hm
    simpa [star_star] using congrArg star h1
  obtain ⟨hφ_an, hφ_eq, hφ_d⟩ := analyticAt_re_ofReal_of_analyticAt hΦt_an hΦt_star
  have hfix : f x₀ = x₀ := by
    have h0 : f x₀ - x₀ = (x₀ - x₀) ^ d * g x₀ := hfg.self_of_nhds
    rw [sub_self, zero_pow (by omega), zero_mul] at h0
    exact sub_eq_zero.mp h0
  have hft : Tendsto f (𝓝 x₀) (𝓝 x₀) := by simpa [hfix] using hf.continuousAt.tendsto
  have hΦt_ev_real : ∀ᶠ x : ℝ in 𝓝 x₀, Φt (F (x : ℂ)) = (σ : ℂ) * Φt (x : ℂ) ^ d :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually hΦt_conj
  have hderiv_val : deriv (fun x : ℝ ↦ (Φt (x : ℂ)).re) x₀ = r := by
    rw [hφ_d, hΦt_d, Complex.ofReal_re]
  refine ⟨fun x ↦ (Φt (x : ℂ)).re, ⟨hφ_an, by simp [hΦt_0], hderiv_val ▸ hr_pos.ne', hd, hσ, ?_⟩,
    hderiv_val ▸ hr_pos, hderiv_val ▸ hr_pow⟩
  filter_upwards [hF_ev, hφ_eq, hft.eventually hφ_eq, hΦt_ev_real] with x hxf h1x h2x h3x
  apply Complex.ofReal_injective
  calc
    ((Φt (f x : ℂ)).re : ℂ) = Φt (f x : ℂ) := h2x
    _ = Φt (F (x : ℂ)) := by rw [hxf]
    _ = (σ : ℂ) * Φt (x : ℂ) ^ d := h3x
    _ = (σ : ℂ) * ((Φt (x : ℂ)).re : ℂ) ^ d := by rw [h1x]
    _ = ((σ * (Φt (x : ℂ)).re ^ d : ℝ) : ℂ) := by rw [Complex.ofReal_mul, Complex.ofReal_pow]

/-- **Real Böttcher monomialization (superattracting fixed points)**: if $f \colon \mathbb{R} \to
\mathbb{R}$ is real analytic at a fixed point $x_0$ with $f'(x_0) = 0$ and $f$ is not locally
constant near $x_0$, then there exist $d \ge 2$, $\sigma \in \{1, -1\}$, and a real-analytic
coordinate $\varphi \colon \mathbb{R} \to \mathbb{R}$ satisfying
`Dynamics.IsRealBoettcherCoord f φ x₀ σ d` and $0 < \varphi'(x_0)$. -/
theorem exists_isRealBoettcherCoord {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : AnalyticAt ℝ f x₀) (hfix : f x₀ = x₀) (hd0 : deriv f x₀ = 0)
    (hne : ¬ (f =ᶠ[𝓝 x₀] fun _ ↦ x₀)) :
    ∃ (d : ℕ) (σ : ℝ) (φ : ℝ → ℝ), IsRealBoettcherCoord f φ x₀ σ d ∧ 0 < deriv φ x₀ := by
  have hne_sub : ¬ ((fun x ↦ f x - x₀) =ᶠ[𝓝 x₀] 0) := fun h0 ↦
    hne (h0.mono fun x hx ↦ sub_eq_zero.mp hx)
  obtain ⟨d, g, hg_an, hg0, hfg⟩ :=
    (hf.sub analyticAt_const).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne_sub
  have hfg' : (fun x ↦ f x - x₀) =ᶠ[𝓝 x₀] fun x ↦ (x - x₀) ^ d * g x :=
    hfg.mono fun _ hx ↦ by simpa [smul_eq_mul] using hx
  have hd_ne0 : d ≠ 0 := by
    rintro rfl
    have h0 : f x₀ - x₀ = (x₀ - x₀) ^ 0 * g x₀ := hfg'.self_of_nhds
    simp [hfix] at h0; exact hg0 h0.symm
  have hd_ne1 : d ≠ 1 := by
    rintro rfl
    have h1 : (fun x ↦ f x - x₀) =ᶠ[𝓝 x₀] fun x ↦ (x - x₀) * g x :=
      hfg'.mono fun _ hx ↦ by simpa using hx
    have hlhs : deriv (fun x ↦ f x - x₀) x₀ = 0 := by
      rw [← hd0]; exact (hf.differentiableAt.hasDerivAt.sub_const x₀).deriv
    have hrhs : deriv (fun x ↦ (x - x₀) * g x) x₀ = g x₀ := by
      have hd := ((hasDerivAt_id x₀).sub_const x₀).fun_mul hg_an.differentiableAt.hasDerivAt
      simpa using hd.deriv
    exact hg0 (hrhs.symm.trans (h1.deriv_eq.symm.trans hlhs))
  have hd_two : 2 ≤ d := by omega
  rcases lt_or_gt_of_ne hg0 with hneg | hpos
  · obtain ⟨φ, hφ, hpos', _⟩ := exists_isRealBoettcherCoord_of_cofactor hd_two (Or.inr rfl)
      hf hg_an (by linarith) hfg'
    exact ⟨d, -1, φ, hφ, hpos'⟩
  · obtain ⟨φ, hφ, hpos', _⟩ := exists_isRealBoettcherCoord_of_cofactor hd_two (Or.inl rfl)
      hf hg_an (by linarith) hfg'
    exact ⟨d, 1, φ, hφ, hpos'⟩

/-- **Germ uniqueness of real Böttcher coordinates**: for fixed sign $\sigma$ and degree $d$, two
real Böttcher coordinates $\varphi_1, \varphi_2$ of $f$ at a real-analytic fixed point $x_0$
define the same germ near $x_0$ if and only if $\varphi_1'(x_0) = \varphi_2'(x_0)$. -/
theorem IsRealBoettcherCoord.eventuallyEq_iff_deriv_eq {f φ₁ φ₂ : ℝ → ℝ} {x₀ σ : ℝ} {d : ℕ}
    (h₁ : IsRealBoettcherCoord f φ₁ x₀ σ d) (h₂ : IsRealBoettcherCoord f φ₂ x₀ σ d)
    (hf : AnalyticAt ℝ f x₀) (hfix : f x₀ = x₀) :
    φ₁ =ᶠ[𝓝 x₀] φ₂ ↔ deriv φ₁ x₀ = deriv φ₂ x₀ := by
  refine ⟨fun heq ↦ heq.deriv_eq, fun hderiv ↦ ?_⟩
  obtain ⟨F, hF_an, hF_ev, _, hF0, _⟩ := exists_complexification_germ hf
  obtain ⟨Φ₁, hΦ₁_an, hΦ₁_ev, _, hΦ₁0, hΦ₁_d⟩ := exists_complexification_germ h₁.analyticAt
  obtain ⟨Φ₂, hΦ₂_an, hΦ₂_ev, _, hΦ₂0, hΦ₂_d⟩ := exists_complexification_germ h₂.analyticAt
  have hF_fix : IsFixedPt F (x₀ : ℂ) := by rw [IsFixedPt, hF0, hfix]
  have hft : Tendsto f (𝓝 x₀) (𝓝 x₀) := by simpa [hfix] using hf.continuousAt.tendsto
  let ω : ℂ := signTwistRoot σ d
  have hω_ne : ω ≠ 0 := signTwistRoot_ne_zero σ d
  have hω_pow : ω ^ d = (σ : ℂ) * ω := signTwistRoot_pow h₁.sign_eq h₁.two_le
  have mk_b : ∀ {φ : ℝ → ℝ} {Φ : ℂ → ℂ}, IsRealBoettcherCoord f φ x₀ σ d →
      AnalyticAt ℂ Φ (x₀ : ℂ) → ((fun x : ℝ ↦ Φ (x : ℂ)) =ᶠ[𝓝 x₀] fun x : ℝ ↦ (φ x : ℂ)) →
      Φ (x₀ : ℂ) = (φ x₀ : ℂ) → deriv Φ (x₀ : ℂ) = ((deriv φ x₀ : ℝ) : ℂ) →
      IsBoettcherCoord F (fun z ↦ ω * Φ z) (x₀ : ℂ) d ∧
        deriv (fun z ↦ ω * Φ z) (x₀ : ℂ) = ω * ((deriv φ x₀ : ℝ) : ℂ) := by
    intro φ Φ hφ hΦ_an hΦ_ev hΦ0 hΦ_d
    have hd_mul : deriv (fun z ↦ ω * Φ z) (x₀ : ℂ) = ω * ((deriv φ x₀ : ℝ) : ℂ) := by
      rw [(hΦ_an.differentiableAt.hasDerivAt.const_mul ω).deriv, hΦ_d]
    have hconj : (Φ ∘ F) =ᶠ[𝓝 (x₀ : ℂ)] fun z ↦ (σ : ℂ) * Φ z ^ d := by
      refine eventuallyEq_of_eventually_real_univariate (hΦ_an.comp_of_eq hF_an hF_fix.eq)
        (analyticAt_const.mul (hΦ_an.pow d)) ?_
      filter_upwards [hF_ev, hΦ_ev, hft.eventually hΦ_ev, hφ.comp_eventuallyEq] with
        x hxf hxr hfxr hc
      simp only [Function.comp_apply]
      rw [hxf, hfxr, hxr, hc, Complex.ofReal_mul, Complex.ofReal_pow]
    refine ⟨⟨h₁.two_le, analyticAt_const.mul hΦ_an, by simp [hΦ0, hφ.map_eq_zero],
      by rw [hd_mul]; exact mul_ne_zero hω_ne (Complex.ofReal_ne_zero.mpr hφ.deriv_ne_zero), ?_⟩,
      hd_mul⟩
    filter_upwards [hconj] with z hz
    simp only [Function.comp_apply] at hz ⊢
    rw [hz, mul_pow, hω_pow]; ring
  obtain ⟨hB₁, hd₁⟩ := mk_b h₁ hΦ₁_an hΦ₁_ev hΦ₁0 hΦ₁_d
  obtain ⟨hB₂, hd₂⟩ := mk_b h₂ hΦ₂_an hΦ₂_ev hΦ₂0 hΦ₂_d
  have hmul_eq : (fun z ↦ ω * Φ₁ z) =ᶠ[𝓝 (x₀ : ℂ)] fun z ↦ ω * Φ₂ z :=
    (hB₁.eventuallyEq_iff_deriv_eq hB₂ hF_an hF_fix).mpr (by rw [hd₁, hd₂, hderiv])
  have hreal_eq : ∀ᶠ x : ℝ in 𝓝 x₀, Φ₁ (x : ℂ) = Φ₂ (x : ℂ) :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually
      (hmul_eq.mono fun _ hz ↦ mul_left_cancel₀ hω_ne hz)
  filter_upwards [hΦ₁_ev, hΦ₂_ev, hreal_eq] with x hx₁ hx₂ hxe
  exact Complex.ofReal_injective (by rw [← hx₁, hxe, hx₂])

/-- **Local real-analytic monomial conjugacy at $0$**: if $f \colon \mathbb{R} \to \mathbb{R}$ is
real analytic at $0$ with $f(0) = 0$, $f'(0) = 0$, and $f \ne^{\mathrm{ev}}_0 0$, then there exist
open neighborhoods $U, V$ of $0$, mutually inverse real-analytic maps $\alpha \colon U \to V$ and
$\alpha^{-1} \colon V \to U$ fixing $0$ with $\alpha'(0) > 0$, $d \ge 2$, and $\sigma \in \{1, -1\}$
such that $\alpha(f(\alpha^{-1}(x))) = \sigma x^d$ for all $x \in V$. -/
theorem exists_realAnalytic_monomial_conj_of_deriv_eq_zero {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 0) (hd0 : deriv f 0 = 0)
    (hne : ¬ (f =ᶠ[𝓝 (0 : ℝ)] 0)) :
    ∃ (U V : Set ℝ) (α αInv : ℝ → ℝ) (d : ℕ) (σ : ℝ),
      2 ≤ d ∧ (σ = 1 ∨ σ = -1) ∧
      IsOpen U ∧ IsOpen V ∧ (0 : ℝ) ∈ U ∧ (0 : ℝ) ∈ V ∧
      MapsTo α U V ∧ MapsTo αInv V U ∧
      AnalyticOnNhd ℝ α U ∧ AnalyticOnNhd ℝ αInv V ∧
      LeftInvOn αInv α U ∧ RightInvOn αInv α V ∧
      α 0 = 0 ∧ αInv 0 = 0 ∧ 0 < deriv α 0 ∧
      ∀ x ∈ V, α (f (αInv x)) = σ * x ^ d := by
  obtain ⟨d, σ, α, hα, hα_pos⟩ := exists_isRealBoettcherCoord hf hf0 hd0 hne
  obtain ⟨U, V, αInv, hUo, hVo, h0U, h0V, hUs, hm1, hm2, han1, han2, hli, hri, hinv0⟩ :=
    exists_analytic_inv_nhds hα.analyticAt hα.map_eq_zero hα.deriv_ne_zero hα.comp_eventuallyEq
  refine ⟨U, V, α, αInv, d, σ, hα.two_le, hα.sign_eq, hUo, hVo, h0U, h0V, hm1, hm2, han1, han2,
    hli, hri, hα.map_eq_zero, hinv0, hα_pos, fun x hx ↦ ?_⟩
  have h1 : α (f (αInv x)) = σ * α (αInv x) ^ d := hUs (hm2 hx)
  rwa [hri hx] at h1

end RealBoettcher

/-! ### Parabolic cubic invariant and fractional-linear conjugacy obstruction -/

section ParabolicObstruction

/-- One-dimensional real fractional-linear (Möbius) transformation
$x \mapsto (a x + b) / (c x + d)$. Totalized at poles via division in $\mathbb{R}$; callers guard
denominators with $c x + d \ne 0$. -/
noncomputable def fracLinear1D (a b c d : ℝ) (x : ℝ) : ℝ := (a * x + b) / (c * x + d)

/-- Function-level definitional unfolding of `Dynamics.fracLinear1D`. -/
theorem fracLinear1D_def (a b c d : ℝ) :
    fracLinear1D a b c d = fun x ↦ (a * x + b) / (c * x + d) := rfl

/-- Evaluation lemma for `Dynamics.fracLinear1D`. -/
@[simp, grind =]
theorem fracLinear1D_apply (a b c d x : ℝ) :
    fracLinear1D a b c d x = (a * x + b) / (c * x + d) := rfl

/-- Translating coordinates in `Dynamics.fracLinear1D` by $y_0$ yields another fractional-linear
map. -/
theorem fracLinear1D_sub_const_eq (a b c d y₀ y : ℝ) (hden : c * y + d ≠ 0) :
    fracLinear1D a b c d y - y₀ =
      fracLinear1D (a - c * y₀) (a * y₀ + b - y₀ * (c * y₀ + d)) c (c * y₀ + d) (y - y₀) := by
  simp only [fracLinear1D_apply]
  have hden' : c * (y - y₀) + (c * y₀ + d) = c * y + d := by ring
  rw [hden', div_sub' hden]
  congr 1; ring

/-- The parabolic cubic jet invariant of a map $g \colon \mathbb{R} \to \mathbb{R}$ at $0$,
defined by $I_3(g) := g'''(0) / 6 - (g''(0) / 2)^2$. For a germ
$g(x) = x + a_2 x^2 + a_3 x^3 + O(x^4)$, this equals $a_3 - a_2^2$. -/
noncomputable def parabolicCubicInvariant (g : ℝ → ℝ) : ℝ :=
  iteratedDeriv 3 g 0 / 6 - (iteratedDeriv 2 g 0 / 2) ^ 2

/-- Definitional unfolding of `Dynamics.parabolicCubicInvariant`. -/
theorem parabolicCubicInvariant_def (g : ℝ → ℝ) :
    parabolicCubicInvariant g = iteratedDeriv 3 g 0 / 6 - (iteratedDeriv 2 g 0 / 2) ^ 2 := rfl

/-- Germ congruence at $0$ for `Dynamics.parabolicCubicInvariant`. -/
theorem parabolicCubicInvariant_congr {g₁ g₂ : ℝ → ℝ} (h : g₁ =ᶠ[𝓝 (0 : ℝ)] g₂) :
    parabolicCubicInvariant g₁ = parabolicCubicInvariant g₂ := by
  rw [parabolicCubicInvariant_def, parabolicCubicInvariant_def, h.iteratedDeriv_eq 3,
    h.iteratedDeriv_eq 2]

private lemma deriv_div_one_add_mul (lam : ℝ) :
    deriv (fun y : ℝ ↦ y / (1 + lam * y)) 0 = 1 := by
  have hden : HasDerivAt (fun y : ℝ ↦ 1 + lam * y) lam 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul lam)
    simpa [zero_add, mul_one] using h1
  have hdiv := (hasDerivAt_id (0 : ℝ)).fun_div hden (by norm_num)
  have hval : (1 * (1 + lam * (0 : ℝ)) - id (0 : ℝ) * lam) / (1 + lam * 0) ^ 2 = 1 := by
    simp
  rw [hval] at hdiv
  exact hdiv.deriv

private lemma iteratedDeriv_id_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    iteratedDeriv n (fun x : ℝ ↦ x) 0 = 0 := by
  have h : (fun x : ℝ ↦ x) = fun x : ℝ ↦ x ^ 1 := by ext x; simp
  rw [h, iteratedDeriv_fun_pow_zero]
  simp [show n ≠ 1 by omega]

private lemma iteratedDeriv_one_add_mul_zero {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ 1 + lam * y) 0 = 0 := by
  rw [iteratedDeriv_const_add (by omega : 0 < n), iteratedDeriv_const_mul_field,
    iteratedDeriv_id_zero_of_two_le hn, mul_zero]

/-- Every normalized parabolic fractional-linear map $y \mapsto y / (1 + \lambda y)$ has
vanishing parabolic cubic invariant $I_3(y \mapsto y / (1 + \lambda y)) = 0$ for all
$\lambda \in \mathbb{R}$. -/
theorem parabolicCubicInvariant_div_one_add_mul (lam : ℝ) :
    parabolicCubicInvariant (fun y : ℝ ↦ y / (1 + lam * y)) = 0 := by
  let h : ℝ → ℝ := fun y ↦ y / (1 + lam * y)
  have hh_cd : ContDiffAt ℝ 3 h 0 :=
    contDiffAt_id.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (by norm_num)
  have hh_eq : (fun y : ℝ ↦ (1 + lam * y) * h y) =ᶠ[𝓝 (0 : ℝ)] fun y ↦ y := by
    have hne : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), 1 + lam * y ≠ 0 :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (by norm_num)
    filter_upwards [hne] with y hy
    simpa [h] using mul_div_cancel₀ y hy
  have hh0 : h 0 = 0 := by simp [h]
  have hh1 : deriv h 0 = 1 := deriv_div_one_add_mul lam
  have hL : ContDiffAt ℝ 3 (fun y : ℝ ↦ 1 + lam * y) 0 :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hL0 : 1 + lam * (0 : ℝ) = 1 := by ring
  have hL1 : deriv (fun y : ℝ ↦ 1 + lam * y) 0 = lam := by
    have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul lam)
    rw [zero_add, mul_one] at hd; exact hd.deriv
  have hL2 : iteratedDeriv 2 (fun y : ℝ ↦ 1 + lam * y) 0 = 0 :=
    iteratedDeriv_one_add_mul_zero le_rfl lam
  have hL3 : iteratedDeriv 3 (fun y : ℝ ↦ 1 + lam * y) 0 = 0 :=
    iteratedDeriv_one_add_mul_zero (by omega) lam
  have hid2 : iteratedDeriv 2 (fun y : ℝ ↦ y) 0 = 0 := iteratedDeriv_id_zero_of_two_le le_rfl
  have hid3 : iteratedDeriv 3 (fun y : ℝ ↦ y) 0 = 0 := iteratedDeriv_id_zero_of_two_le (by omega)
  have hh2 : iteratedDeriv 2 h 0 = -2 * lam := by
    have h1 := hh_eq.iteratedDeriv_eq 2
    rw [iteratedDeriv_fun_mul (hL.of_le (by norm_num)) (hh_cd.of_le (by norm_num)),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, iteratedDeriv_zero, iteratedDeriv_one, Nat.sub_zero, Nat.sub_self,
      show 2 - 1 = 1 from rfl, hL0, hL1, hL2, hh0, hh1, hid2] at h1
    linarith
  have hh3 : iteratedDeriv 3 h 0 = 6 * lam ^ 2 := by
    have h1 := hh_eq.iteratedDeriv_eq 3
    rw [iteratedDeriv_fun_mul hL hh_cd, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h1
    have hc32 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, hc32, Nat.cast_one,
      Nat.cast_ofNat, iteratedDeriv_zero, iteratedDeriv_one, Nat.sub_zero, Nat.sub_self,
      show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, hL0, hL1, hL2, hL3, hh0, hh1, hh2,
      hid3] at h1
    linarith
  rw [parabolicCubicInvariant_def, show (fun y : ℝ ↦ y / (1 + lam * y)) = h from rfl, hh2, hh3]
  ring

/-- **Covariance of the 2nd derivative and parabolic cubic invariant under $C^3$-conjugacy**: if
$g, h$ are $C^3$ germs at $0$ with $g(0) = 0$, $g'(0) = h'(0) = 1$, locally $C^3$-conjugate via
$\alpha$ ($\alpha(0) = 0$, $\alpha'(0) \ne 0$, $\alpha \circ g =^{\mathrm{ev}}_0 h \circ \alpha$;
note $h(0) = 0$ follows automatically), then $h''(0) \alpha'(0) = g''(0)$ and
$I_3(h) (\alpha'(0))^2 = I_3(g)$. -/
theorem parabolicCubicInvariant_conj {g h α : ℝ → ℝ}
    (hg : ContDiffAt ℝ 3 g 0) (hg0 : g 0 = 0) (hg1 : deriv g 0 = 1)
    (hh : ContDiffAt ℝ 3 h 0) (hh1 : deriv h 0 = 1)
    (hα : ContDiffAt ℝ 3 α 0) (hα0 : α 0 = 0) (hα1 : deriv α 0 ≠ 0)
    (hconj : (α ∘ g) =ᶠ[𝓝 (0 : ℝ)] (h ∘ α)) :
    iteratedDeriv 2 h 0 * deriv α 0 = iteratedDeriv 2 g 0 ∧
      parabolicCubicInvariant h * deriv α 0 ^ 2 = parabolicCubicInvariant g := by
  have hg2 : ContDiffAt ℝ 2 g 0 := hg.of_le (by norm_num)
  have hh2 : ContDiffAt ℝ 2 h 0 := hh.of_le (by norm_num)
  have hα2 : ContDiffAt ℝ 2 α 0 := hα.of_le (by norm_num)
  have heq2 : iteratedDeriv 2 (α ∘ g) 0 = iteratedDeriv 2 (h ∘ α) 0 := hconj.iteratedDeriv_eq 2
  rw [iteratedDeriv_comp_two (hg0.symm ▸ hα2) hg2, iteratedDeriv_comp_two (hα0.symm ▸ hh2) hα2,
    hg0, hg1, hα0, hh1] at heq2
  have h2 : iteratedDeriv 2 h 0 * deriv α 0 = iteratedDeriv 2 g 0 :=
    mul_left_cancel₀ hα1 (by linear_combination -heq2)
  have heq3 : iteratedDeriv 3 (α ∘ g) 0 = iteratedDeriv 3 (h ∘ α) 0 := hconj.iteratedDeriv_eq 3
  rw [iteratedDeriv_comp_three (hg0.symm ▸ hα) hg, iteratedDeriv_comp_three (hα0.symm ▸ hh) hα,
    hg0, hg1, hα0, hh1] at heq3
  have h3 : iteratedDeriv 3 h 0 * deriv α 0 ^ 2 = iteratedDeriv 3 g 0 := by
    have hmul : deriv α 0 * (iteratedDeriv 3 h 0 * deriv α 0 ^ 2) =
        deriv α 0 * iteratedDeriv 3 g 0 := by
      linear_combination -heq3 - 3 * iteratedDeriv 2 α 0 * h2
    exact mul_left_cancel₀ hα1 hmul
  refine ⟨h2, ?_⟩
  rw [parabolicCubicInvariant_def, parabolicCubicInvariant_def]
  calc
    (iteratedDeriv 3 h 0 / 6 - (iteratedDeriv 2 h 0 / 2) ^ 2) * deriv α 0 ^ 2
        = (iteratedDeriv 3 h 0 * deriv α 0 ^ 2) / 6 -
            ((iteratedDeriv 2 h 0 * deriv α 0) / 2) ^ 2 := by ring
    _ = iteratedDeriv 3 g 0 / 6 - (iteratedDeriv 2 g 0 / 2) ^ 2 := by rw [h2, h3]

/-- **Parabolic obstruction for fractional-linear conjugacy at $0$**: if a parabolic $C^3$ germ $g$
at $0$ ($g(0) = 0$, $g'(0) = 1$) is locally $C^3$-conjugate via $\alpha$ ($\alpha(0) = 0$,
$\alpha'(0) \ne 0$) to `Dynamics.fracLinear1D a b c d` with $d \ne 0$, then $b = 0$, $a = d$,
and `Dynamics.parabolicCubicInvariant g = 0`. (In particular, nondegeneracy $a d - b c = d^2 \ne 0$
follows automatically.) -/
theorem parabolicCubicInvariant_eq_zero_of_conj_fracLinear {g α : ℝ → ℝ} {a b c d : ℝ}
    (hg : ContDiffAt ℝ 3 g 0) (hg0 : g 0 = 0) (hg1 : deriv g 0 = 1)
    (hα : ContDiffAt ℝ 3 α 0) (hα0 : α 0 = 0) (hα1 : deriv α 0 ≠ 0) (hd : d ≠ 0)
    (hconj : (α ∘ g) =ᶠ[𝓝 (0 : ℝ)] fun x ↦ fracLinear1D a b c d (α x)) :
    b = 0 ∧ a = d ∧ parabolicCubicInvariant g = 0 := by
  have hg_diff : DifferentiableAt ℝ g 0 := hg.differentiableAt (by norm_num)
  have hα_diff : DifferentiableAt ℝ α 0 := hα.differentiableAt (by norm_num)
  have hb : b = 0 := by
    have h0 := hconj.self_of_nhds
    simp only [Function.comp_apply, hg0, hα0, fracLinear1D_apply, mul_zero, zero_add] at h0
    exact (div_eq_zero_iff.mp h0.symm).resolve_right hd
  have hden_ne : ∀ᶠ x in 𝓝 (0 : ℝ), c * α x + d ≠ 0 :=
    ((continuousAt_const.mul hα_diff.continuousAt).add continuousAt_const).eventually_ne
      (by simpa [hα0] using hd)
  have hclear : (fun x ↦ (c * α x + d) * α (g x)) =ᶠ[𝓝 (0 : ℝ)] fun x ↦ a * α x := by
    filter_upwards [hconj, hden_ne] with x hx hdx
    simp only [Function.comp_apply, fracLinear1D_apply, hb, add_zero] at hx
    rw [hx, mul_div_cancel₀ _ hdx]
  have hd_lhs : HasDerivAt (fun x ↦ (c * α x + d) * α (g x)) (d * deriv α 0) 0 := by
    have h1 : HasDerivAt (fun x ↦ c * α x + d) (c * deriv α 0) 0 :=
      (hα_diff.hasDerivAt.const_mul c).add_const d
    have hα_fx : HasDerivAt α (deriv α 0) (g 0) := hg0.symm ▸ hα_diff.hasDerivAt
    have h2 : HasDerivAt (fun x ↦ α (g x)) (deriv α 0 * 1) 0 :=
      hg1 ▸ hα_fx.comp 0 hg_diff.hasDerivAt
    have hprod := h1.fun_mul h2
    have hval : c * deriv α 0 * α (g 0) + (c * α 0 + d) * (deriv α 0 * 1) = d * deriv α 0 := by
      rw [hg0, hα0]; ring
    rwa [hval] at hprod
  have ha : a = d := by
    have ha_eq : d * deriv α 0 = a * deriv α 0 :=
      (hd_lhs.congr_of_eventuallyEq hclear.symm).unique (hα_diff.hasDerivAt.const_mul a)
    exact mul_right_cancel₀ hα1 ha_eq.symm
  let lam : ℝ := c / d
  let h : ℝ → ℝ := fun y ↦ y / (1 + lam * y)
  have hh_cd : ContDiffAt ℝ 3 h 0 :=
    contDiffAt_id.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (by norm_num)
  have hconj' : (α ∘ g) =ᶠ[𝓝 (0 : ℝ)] (h ∘ α) := by
    filter_upwards [hconj] with x hx
    simp only [Function.comp_apply, fracLinear1D_apply, hb, ha, add_zero, h, lam] at hx ⊢
    rw [hx]
    have hden_eq : c * α x + d = d * (1 + c / d * α x) := by field_simp [hd]; ring
    rw [hden_eq, mul_div_mul_left _ _ hd]
  have hinv := (parabolicCubicInvariant_conj hg hg0 hg1 hh_cd
    (deriv_div_one_add_mul lam) hα hα0 hα1 hconj').2
  rw [parabolicCubicInvariant_div_one_add_mul lam, zero_mul] at hinv
  exact ⟨hb, ha, hinv.symm⟩

/-- **Translation-invariant parabolic fractional-linear obstruction**: removing the assumption
$\alpha(0) = 0$, if $g$ is $C^3$ at $0$ with $g(0) = 0$, $g'(0) = 1$, and locally $C^3$-conjugate
via $\alpha$ ($\alpha'(0) \ne 0$) to `Dynamics.fracLinear1D a b c d` regular at $\alpha(0)$
($c \alpha(0) + d \ne 0$), then `Dynamics.parabolicCubicInvariant g = 0`. -/
theorem parabolicCubicInvariant_eq_zero_of_conj_fracLinear_general {g α : ℝ → ℝ} {a b c d : ℝ}
    (hg : ContDiffAt ℝ 3 g 0) (hg0 : g 0 = 0) (hg1 : deriv g 0 = 1)
    (hα : ContDiffAt ℝ 3 α 0) (hα1 : deriv α 0 ≠ 0) (hden : c * α 0 + d ≠ 0)
    (hconj : (α ∘ g) =ᶠ[𝓝 (0 : ℝ)] fun x ↦ fracLinear1D a b c d (α x)) :
    parabolicCubicInvariant g = 0 := by
  let y₀ : ℝ := α 0
  let β : ℝ → ℝ := fun x ↦ α x - y₀
  have hβ : ContDiffAt ℝ 3 β 0 := hα.sub contDiffAt_const
  have hβ1 : deriv β 0 ≠ 0 := by
    have hd : deriv β 0 = deriv α 0 :=
      ((hα.differentiableAt (by norm_num)).hasDerivAt.sub_const y₀).deriv
    rwa [hd]
  have hden_ev : ∀ᶠ x in 𝓝 (0 : ℝ), c * α x + d ≠ 0 :=
    ((continuousAt_const.mul hα.continuousAt).add continuousAt_const).eventually_ne hden
  have hβ_conj : (β ∘ g) =ᶠ[𝓝 (0 : ℝ)] fun x ↦
      fracLinear1D (a - c * y₀) (a * y₀ + b - y₀ * (c * y₀ + d)) c (c * y₀ + d) (β x) := by
    filter_upwards [hconj, hden_ev] with x hx hdx
    simp only [β, Function.comp_apply] at hx ⊢
    rw [hx, fracLinear1D_sub_const_eq a b c d y₀ (α x) hdx]
  exact (parabolicCubicInvariant_eq_zero_of_conj_fracLinear hg hg0 hg1 hβ (sub_self y₀) hβ1 hden
    hβ_conj).2.2

end ParabolicObstruction

/-! ### Concrete positive and negative witnesses -/

section Witnesses

private lemma not_eventuallyEq_pow_zero {k : ℕ} :
    ¬ ((fun x : ℝ ↦ x ^ k) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ)) := by
  intro hev
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hmem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith
  exact pow_ne_zero k (by positivity) (hball hmem)

private lemma contDiff_iterate_of_contDiff {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (k : ℕ) :
    ContDiff ℝ n (f^[k]) := by
  induction k with
  | zero => exact contDiff_id
  | succ k ih => rw [iterate_succ']; exact hf.comp ih

private lemma iteratedDeriv_sub_pow_zero {n m : ℕ} (hn : 2 ≤ n) :
    iteratedDeriv n (fun x : ℝ ↦ x - x ^ m) 0 = -(if n = m then (m.factorial : ℝ) else 0) := by
  have h1 : ContDiffAt ℝ n (fun x : ℝ ↦ x) 0 := contDiffAt_id
  have h2 : ContDiffAt ℝ n (fun x : ℝ ↦ x ^ m) 0 := contDiffAt_id.pow m
  rw [iteratedDeriv_fun_sub h1 h2, iteratedDeriv_id_zero_of_two_le hn, iteratedDeriv_fun_pow_zero,
    zero_sub]
  split_ifs <;> simp

/-- Positive nonlinear real Koenigs witness: $x \mapsto x / 2 + x^2$ admits a normalized real
Koenigs linearizer at $0$ whose germ differs from $\mathrm{id}$. -/
theorem exists_isRealKoenigsLinearizer_half_mul_add_sq :
    ∃ φ : ℝ → ℝ, IsRealKoenigsLinearizer (fun x : ℝ ↦ x / 2 + x ^ 2) φ 0 ∧
      ¬ (φ =ᶠ[𝓝 (0 : ℝ)] id) := by
  let f : ℝ → ℝ := fun x ↦ x / 2 + x ^ 2
  have hf : AnalyticAt ℝ f 0 :=
    (analyticAt_id.div analyticAt_const two_ne_zero).add (analyticAt_id.pow 2)
  have hd : deriv f 0 = (1 / 2 : ℝ) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2 : ℝ) 0 := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    have h := h1.fun_add h2; rw [add_zero] at h; exact h.deriv
  obtain ⟨φ, hφ⟩ := exists_isRealKoenigsLinearizer hf (by simp [f])
    (by rw [hd]; norm_num) (by rw [hd]; norm_num)
  refine ⟨φ, hφ, fun hid ↦ ?_⟩
  have hft : Tendsto f (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc : ContinuousAt f 0 := (continuousAt_id.div_const 2).add (continuousAt_id.pow 2)
    simpa [f] using hc.tendsto
  apply not_eventuallyEq_pow_zero (k := 2)
  filter_upwards [hφ.comp_eventuallyEq, hid, hft.eventually hid] with x hx₁ hx₂ hx₃
  simp only [id_eq] at hx₂ hx₃
  change φ (f x) = deriv f 0 * φ x at hx₁
  rw [hx₃, hx₂, hd] at hx₁
  change x / 2 + x ^ 2 = (1 / 2 : ℝ) * x at hx₁
  linarith

/-- Positive repelling real Koenigs witness with negative multiplier: $\mathrm{id}$ is a normalized
real Koenigs linearizer of $x \mapsto -2 x$ at $0$. -/
theorem isRealKoenigsLinearizer_neg_two_mul :
    IsRealKoenigsLinearizer (fun x : ℝ ↦ -2 * x) id 0 := by
  refine ⟨analyticAt_id, rfl, by simp, ?_⟩
  filter_upwards with x; simp

/-- Negative real Koenigs witness: $x \mapsto x^2$ admits no normalized real Koenigs linearizer at
$0$. -/
theorem not_exists_isRealKoenigsLinearizer_sq :
    ¬ ∃ φ : ℝ → ℝ, IsRealKoenigsLinearizer (fun x : ℝ ↦ x ^ 2) φ 0 := by
  rintro ⟨φ, hφ⟩
  have hd : deriv (fun x : ℝ ↦ x ^ 2) 0 = 0 := by
    have h : HasDerivAt (fun x : ℝ ↦ x ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    exact h.deriv
  exact not_isRealKoenigsLinearizer_of_deriv_eq_zero (continuousAt_id.pow 2)
    (by simp) hd not_eventuallyEq_pow_zero hφ

/-- Positive real Böttcher witness ($\sigma = 1$, $d = 2$): $\mathrm{id}$ is a real Böttcher
coordinate for $x \mapsto x^2$ at $0$. -/
theorem isRealBoettcherCoord_id_sq :
    IsRealBoettcherCoord (fun x : ℝ ↦ x ^ 2) id 0 1 2 :=
  ⟨analyticAt_id, rfl, by simp, le_rfl, Or.inl rfl, Eventually.of_forall fun _ ↦ by simp⟩

/-- Positive nonlinear real Böttcher witness ($\sigma = -1$, $d = 2$): $x \mapsto -x^2 + x^3$
admits a real Böttcher coordinate of sign $-1$ and degree $2$ at $0$ with $\varphi'(0) = 1$ and
$\varphi \ne^{\mathrm{ev}}_0 \mathrm{id}$. -/
theorem exists_isRealBoettcherCoord_neg_sq_add_cube :
    ∃ φ : ℝ → ℝ, IsRealBoettcherCoord (fun x : ℝ ↦ -x ^ 2 + x ^ 3) φ 0 (-1) 2 ∧
      deriv φ 0 = 1 ∧ ¬ (φ =ᶠ[𝓝 (0 : ℝ)] id) := by
  let f : ℝ → ℝ := fun x ↦ -x ^ 2 + x ^ 3
  have hf : AnalyticAt ℝ f 0 := (analyticAt_id.pow 2).neg.add (analyticAt_id.pow 3)
  have hg : AnalyticAt ℝ (fun x : ℝ ↦ -1 + x) 0 := analyticAt_const.add analyticAt_id
  obtain ⟨φ, hφ, _, hpow⟩ := exists_isRealBoettcherCoord_of_cofactor (d := 2) (σ := -1) le_rfl
    (Or.inr rfl) hf hg (by norm_num) (Eventually.of_forall fun x ↦ by simp [f]; ring)
  have hd1 : deriv φ 0 = 1 := by simpa using hpow
  refine ⟨φ, hφ, hd1, fun hid ↦ ?_⟩
  have hft : Tendsto f (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc : ContinuousAt f 0 := (continuousAt_id.pow 2).neg.add (continuousAt_id.pow 3)
    simpa [f] using hc.tendsto
  apply not_eventuallyEq_pow_zero (k := 3)
  filter_upwards [hφ.comp_eventuallyEq, hid, hft.eventually hid] with x hx₁ hx₂ hx₃
  simp only [id_eq, neg_one_mul] at hx₁ hx₂ hx₃
  change φ (f x) = -(φ x ^ 2) at hx₁
  rw [hx₃, hx₂] at hx₁
  change -x ^ 2 + x ^ 3 = -(x ^ 2) at hx₁
  linarith

/-- Negative real Böttcher witness: $x \mapsto x / 2$ admits no real Böttcher coordinate at $0$ for
any sign $\sigma$ and degree $d$. -/
theorem not_exists_isRealBoettcherCoord_half_mul (σ : ℝ) (d : ℕ) :
    ¬ ∃ φ : ℝ → ℝ, IsRealBoettcherCoord (fun x : ℝ ↦ x / 2) φ 0 σ d := by
  rintro ⟨φ, hφ⟩
  have hd : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2 : ℝ) 0 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
  have h0 := hφ.deriv_eq_zero hd.differentiableAt (by simp)
  rw [hd.deriv] at h0
  norm_num at h0

/-- The second iterate of $x \mapsto x - x^2$ has parabolic cubic invariant $-2 \ne 0$. -/
theorem parabolicCubicInvariant_sub_sq_iterate_two :
    parabolicCubicInvariant ((fun x : ℝ ↦ x - x ^ 2)^[2]) = -2 := by
  let f : ℝ → ℝ := fun x ↦ x - x ^ 2
  have hf_cd : ContDiff ℝ 3 f := contDiff_id.sub (contDiff_id.pow 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : deriv f 0 = 1 := by
    have h := (hasDerivAt_id (0 : ℝ)).fun_sub (hasDerivAt_pow 2 (0 : ℝ))
    have hval : (1 : ℝ) - (2 : ℕ) * (0 : ℝ) ^ (2 - 1) = 1 := by norm_num
    rw [hval] at h; exact h.deriv
  have hf2 : iteratedDeriv 2 f 0 = -2 := by
    simpa [f, Nat.factorial] using iteratedDeriv_sub_pow_zero (n := 2) (m := 2) le_rfl
  have hf3 : iteratedDeriv 3 f 0 = 0 := by
    simpa [f] using iteratedDeriv_sub_pow_zero (n := 3) (m := 2) (by omega)
  have h2 : iteratedDeriv 2 (f^[2]) 0 = -4 := by
    change iteratedDeriv 2 (f ∘ f) 0 = -4
    rw [iteratedDeriv_comp_two (hf_cd.of_le (by norm_num)).contDiffAt
      (hf_cd.of_le (by norm_num)).contDiffAt, hf0, hf2, hf1]; norm_num
  have h3 : iteratedDeriv 3 (f^[2]) 0 = 12 := by
    change iteratedDeriv 3 (f ∘ f) 0 = 12
    rw [iteratedDeriv_comp_three hf_cd.contDiffAt hf_cd.contDiffAt, hf0, hf3, hf2, hf1]; norm_num
  rw [parabolicCubicInvariant_def, show ((fun x : ℝ ↦ x - x ^ 2)^[2]) = f^[2] from rfl, h2, h3]
  norm_num

/-- **Quadratic parabolic obstruction for $f^{[2]}$**: the second iterate of $x \mapsto x - x^2$ is
not locally $C^3$-conjugate near $0$ to any real fractional-linear map regular at $\alpha(0)$. -/
theorem not_exists_conj_fracLinear_sub_sq_iterate_two :
    ¬ ∃ (α : ℝ → ℝ) (a b c d : ℝ),
      ContDiffAt ℝ 3 α 0 ∧ deriv α 0 ≠ 0 ∧ c * α 0 + d ≠ 0 ∧
      (α ∘ (fun x : ℝ ↦ x - x ^ 2)^[2]) =ᶠ[𝓝 (0 : ℝ)] fun x ↦ fracLinear1D a b c d (α x) := by
  rintro ⟨α, a, b, c, d, hα, hα1, hden, hconj⟩
  let f : ℝ → ℝ := fun x ↦ x - x ^ 2
  have hf_cd : ContDiff ℝ 3 f := contDiff_id.sub (contDiff_id.pow 2)
  have hcd : ContDiffAt ℝ 3 (f^[2]) 0 := (contDiff_iterate_of_contDiff hf_cd 2).contDiffAt
  have h1 : deriv (f^[2]) 0 = 1 := by
    have hd : HasDerivAt f 1 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).fun_sub (hasDerivAt_pow 2 (0 : ℝ))
      have hval : (1 : ℝ) - (2 : ℕ) * (0 : ℝ) ^ (2 - 1) = 1 := by norm_num
      rwa [hval] at h
    have hd' : HasDerivAt f 1 (f 0) := by simpa [f] using hd
    have hcomp := hd'.comp 0 hd; rw [mul_one] at hcomp; exact hcomp.deriv
  have hinv := parabolicCubicInvariant_eq_zero_of_conj_fracLinear_general hcd (by simp [f]) h1
    hα hα1 hden hconj
  rw [parabolicCubicInvariant_sub_sq_iterate_two] at hinv
  norm_num at hinv

private lemma iteratedDeriv_sub_cube_iterate (k : ℕ) :
    ((fun x : ℝ ↦ x - x ^ 3)^[k] 0 = 0) ∧
      deriv ((fun x : ℝ ↦ x - x ^ 3)^[k]) 0 = 1 ∧
      iteratedDeriv 2 ((fun x : ℝ ↦ x - x ^ 3)^[k]) 0 = 0 ∧
      iteratedDeriv 3 ((fun x : ℝ ↦ x - x ^ 3)^[k]) 0 = -6 * (k : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ x - x ^ 3
  have hf_cd : ContDiff ℝ 3 f := contDiff_id.sub (contDiff_id.pow 3)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : deriv f 0 = 1 := by
    have h := (hasDerivAt_id (0 : ℝ)).fun_sub (hasDerivAt_pow 3 (0 : ℝ))
    have hval : (1 : ℝ) - (3 : ℕ) * (0 : ℝ) ^ (3 - 1) = 1 := by norm_num
    rw [hval] at h; exact h.deriv
  have hf2 : iteratedDeriv 2 f 0 = 0 := by
    simpa [f] using iteratedDeriv_sub_pow_zero (n := 2) (m := 3) le_rfl
  have hf3 : iteratedDeriv 3 f 0 = -6 := by
    simpa [f, Nat.factorial] using iteratedDeriv_sub_pow_zero (n := 3) (m := 3) (by omega)
  induction k with
  | zero =>
    refine ⟨rfl, by simp, iteratedDeriv_id_zero_of_two_le le_rfl, ?_⟩
    exact (iteratedDeriv_id_zero_of_two_le (n := 3) (by omega)).trans (by simp)
  | succ k ih =>
    obtain ⟨hk0, hk1, hk2, hk3⟩ := ih
    have hfk_cd : ContDiff ℝ 3 (f^[k]) := contDiff_iterate_of_contDiff hf_cd k
    have hfk0 : (f^[k + 1]) 0 = 0 := by rw [iterate_succ_apply', hk0, hf0]
    have hfk1 : deriv (f^[k + 1]) 0 = 1 := by
      rw [iterate_succ']
      have hd1 : HasDerivAt f 1 (f^[k] 0) := by
        rw [hk0, ← hf1]; exact (hf_cd.differentiable (by norm_num) 0).hasDerivAt
      have hd2 : HasDerivAt (f^[k]) 1 0 := by
        rw [← hk1]; exact (hfk_cd.differentiable (by norm_num) 0).hasDerivAt
      have hcomp := hd1.comp 0 hd2; rw [mul_one] at hcomp; exact hcomp.deriv
    have hfk2 : iteratedDeriv 2 (f^[k + 1]) 0 = 0 := by
      rw [iterate_succ', iteratedDeriv_comp_two
        (hf_cd.of_le (by norm_num)).contDiffAt (hfk_cd.of_le (by norm_num)).contDiffAt,
        hk0, hf2, hk1, hf1, hk2]; ring
    have hfk3 : iteratedDeriv 3 (f^[k + 1]) 0 = -6 * ((k + 1 : ℕ) : ℝ) := by
      rw [iterate_succ', iteratedDeriv_comp_three hf_cd.contDiffAt hfk_cd.contDiffAt,
        hk0, hf3, hf2, hf1, hk1, hk2, hk3]; push_cast; ring
    exact ⟨hfk0, hfk1, hfk2, hfk3⟩

/-- Every iterate $(x \mapsto x - x^3)^{[k]}$ has parabolic cubic invariant $-k$. -/
theorem parabolicCubicInvariant_sub_cube_iterate (k : ℕ) :
    parabolicCubicInvariant ((fun x : ℝ ↦ x - x ^ 3)^[k]) = -(k : ℝ) := by
  obtain ⟨_, _, h2, h3⟩ := iteratedDeriv_sub_cube_iterate k
  rw [parabolicCubicInvariant_def, h2, h3]; ring

/-- The second iterate of $x \mapsto x - x^3$ has parabolic cubic invariant $-2 \ne 0$. -/
theorem parabolicCubicInvariant_sub_cube_iterate_two :
    parabolicCubicInvariant ((fun x : ℝ ↦ x - x ^ 3)^[2]) = -2 := by
  simpa using parabolicCubicInvariant_sub_cube_iterate 2

/-- **Cubic parabolic obstruction for all positive iterates**: for every $k \ge 1$, the $k$-th
iterate of $x \mapsto x - x^3$ is not locally $C^3$-conjugate near $0$ to any real
fractional-linear map regular at $\alpha(0)$. -/
theorem not_exists_conj_fracLinear_sub_cube_iterate {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ (α : ℝ → ℝ) (a b c d : ℝ),
      ContDiffAt ℝ 3 α 0 ∧ deriv α 0 ≠ 0 ∧ c * α 0 + d ≠ 0 ∧
      (α ∘ (fun x : ℝ ↦ x - x ^ 3)^[k]) =ᶠ[𝓝 (0 : ℝ)] fun x ↦ fracLinear1D a b c d (α x) := by
  rintro ⟨α, a, b, c, d, hα, hα1, hden, hconj⟩
  obtain ⟨h0, h1, _, _⟩ := iteratedDeriv_sub_cube_iterate k
  have hf_cd : ContDiff ℝ 3 (fun x : ℝ ↦ x - x ^ 3) := contDiff_id.sub (contDiff_id.pow 3)
  have hcd : ContDiffAt ℝ 3 ((fun x : ℝ ↦ x - x ^ 3)^[k]) 0 :=
    (contDiff_iterate_of_contDiff hf_cd k).contDiffAt
  have hinv := parabolicCubicInvariant_eq_zero_of_conj_fracLinear_general hcd h0 h1 hα hα1 hden
    hconj
  rw [parabolicCubicInvariant_sub_cube_iterate k] at hinv
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  linarith

/-- **Cubic parabolic obstruction for $f^{[2]}$**: the second iterate of $x \mapsto x - x^3$ is not
locally $C^3$-conjugate near $0$ to any real fractional-linear map regular at $\alpha(0)$. -/
theorem not_exists_conj_fracLinear_sub_cube_iterate_two :
    ¬ ∃ (α : ℝ → ℝ) (a b c d : ℝ),
      ContDiffAt ℝ 3 α 0 ∧ deriv α 0 ≠ 0 ∧ c * α 0 + d ≠ 0 ∧
      (α ∘ (fun x : ℝ ↦ x - x ^ 3)^[2]) =ᶠ[𝓝 (0 : ℝ)] fun x ↦ fracLinear1D a b c d (α x) :=
  not_exists_conj_fracLinear_sub_cube_iterate (by omega)

/-- Positive witness: $x \mapsto x / (1 + x)$ has parabolic cubic invariant $0$. -/
theorem parabolicCubicInvariant_div_one_add :
    parabolicCubicInvariant (fun x : ℝ ↦ x / (1 + x)) = 0 := by
  simpa [one_mul] using parabolicCubicInvariant_div_one_add_mul 1

end Witnesses

end Dynamics
