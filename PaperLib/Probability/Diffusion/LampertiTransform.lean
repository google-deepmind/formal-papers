module

public import PaperLib.Probability.Diffusion.MartingaleProblem
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

/-!
# The Lamperti Transform, Generator Intertwining, and Geometric Brownian Realizations

This module formalizes Lamperti's variance-stabilizing coordinate transformation for
one-dimensional diffusions with strictly positive $C^1$ volatility, its global order-isomorphism
and inverse $C^2$ regularity theory, exact Itô generator intertwining with unit-volatility
diffusions, equivalence of Stroock–Varadhan martingale problems across the Lamperti diffeomorphism,
and the martingale-problem realization of geometric Brownian motion:

1. **Lamperti transform and local $C^2$ regularity** (`ProbabilityTheory.lampertiTransform`,
   `ProbabilityTheory.hasDerivAt_lampertiTransform`, `ProbabilityTheory.deriv_lampertiTransform`,
   `ProbabilityTheory.deriv_deriv_lampertiTransform`,
   `ProbabilityTheory.contDiff_lampertiTransform`,
   `ProbabilityTheory.strictMono_lampertiTransform`): anchored integral
   $\Lambda(x) = \int_{x_0}^x \sigma(u)^{-1}\,\mathrm{d}u$, pointwise derivatives
   $\Lambda'(x) = 1/\sigma(x) > 0$ and $\Lambda''(x) = -\sigma'(x)/\sigma(x)^2$, $C^2(\mathbb{R})$
   smoothness, and strict monotonicity assuming only $\sigma \in C^1(\mathbb{R})$ and $\sigma > 0$.
2. **Global order isomorphism, inverse $C^2$ regularity, and reduced drift**
   (`ProbabilityTheory.tendsto_lampertiTransform_atTop`,
   `ProbabilityTheory.tendsto_lampertiTransform_atBot`,
   `ProbabilityTheory.surjective_lampertiTransform`, `ProbabilityTheory.lampertiOrderIso`,
   `ProbabilityTheory.lampertiOrderIsoOfBounded`, `ProbabilityTheory.lampertiInv`,
   `ProbabilityTheory.lampertiReducedDrift`, `ProbabilityTheory.deriv_lampertiOrderIso_symm`,
   `ProbabilityTheory.deriv_deriv_lampertiOrderIso_symm`,
   `ProbabilityTheory.contDiff_lampertiOrderIso_symm`): divergence at $\pm\infty$ under upper
   bounds on $\sigma$, surjectivity via the intermediate value theorem, global order isomorphism
   $\Lambda : \mathbb{R} \simeq_o \mathbb{R}$, $C^2(\mathbb{R})$ inverse $\Psi = \Lambda^{-1}$ with
   $\Psi' = \sigma \circ \Psi$ and $\Psi'' = (\sigma \cdot \sigma') \circ \Psi$, and the Lamperti
   reduced drift $\tilde{b}(y) = b(\Psi(y))/\sigma(\Psi(y)) - \frac{1}{2}\sigma'(\Psi(y))$.
3. **Itô generator intertwining** (`ProbabilityTheory.itoGenerator_comp_lampertiTransform_of_eq`,
   `ProbabilityTheory.itoGenerator_comp_lampertiTransform`,
   `ProbabilityTheory.itoGenerator_unit_comp_lampertiOrderIso_symm`,
   `ProbabilityTheory.itoGenerator_comp_lampertiTransform_of_bounded`,
   `ProbabilityTheory.itoGenerator_unit_comp_lampertiOrderIsoOfBounded_symm`): local and global
   intertwining $\mathcal{A}_{b,\sigma}(g \circ \Lambda) =
   (\mathcal{A}_{\tilde{b},1} g) \circ \Lambda$
   and $\mathcal{A}_{\tilde{b},1}(f \circ \Psi) = (\mathcal{A}_{b,\sigma} f) \circ \Psi$ derived via
   the Bakry–Émery diffusion chain rule `ProbabilityTheory.isDiffusionOperatorOn_itoGenerator`.
4. **Martingale-problem equivalence and geometric Brownian realizations**
   (`ProbabilityTheory.isMartingaleProblemSolution_comp_lampertiTransform_iff`,
   `ProbabilityTheory.isMartingaleProblemSolution_comp_lampertiTransform_iff_of_bounded`,
   `ProbabilityTheory.IsGeometricBrownianTestFun`,
   `ProbabilityTheory.isMartingaleProblemSolution_geometricBrownianMotion`,
   `ProbabilityTheory.not_isMartingaleProblemSolution_geometricBrownianMotion_zero`):
   two-way transfer of `(itoGenerator b σ, C²(ℝ))` martingale-problem solutions under $\Lambda$,
   test-function class $\mathcal{D}_{\mathrm{GBM}}(s)$ with non-constant positive and negative
   witnesses, martingale-problem realization for `TauCeti.Probability.geometricBrownianMotion`, and
   a separating non-example on nontrivial filtered Brownian probability spaces.

## Main declarations

* `ProbabilityTheory.lampertiTransform`, `ProbabilityTheory.lampertiInv`,
  `ProbabilityTheory.lampertiReducedDrift`: Lamperti coordinate map, inverse map, and reduced
  unit-volatility drift.
* `ProbabilityTheory.lampertiOrderIso`, `ProbabilityTheory.lampertiOrderIsoOfBounded`,
  `ProbabilityTheory.contDiff_lampertiTransform`,
  `ProbabilityTheory.contDiff_lampertiOrderIso_symm`: $C^2$ order isomorphism
  $\mathbb{R} \simeq_o \mathbb{R}$ and $C^2$ regularity of $\Lambda$ and $\Lambda^{-1}$.
* `ProbabilityTheory.itoGenerator_comp_lampertiTransform_of_eq`,
  `ProbabilityTheory.itoGenerator_comp_lampertiTransform`,
  `ProbabilityTheory.itoGenerator_unit_comp_lampertiOrderIso_symm`: local and global Itô generator
  intertwining identities.
* `ProbabilityTheory.isMartingaleProblemSolution_comp_lampertiTransform_iff`,
  `ProbabilityTheory.IsGeometricBrownianTestFun`,
  `ProbabilityTheory.isMartingaleProblemSolution_geometricBrownianMotion`: martingale-problem
  transfer across $\Lambda$ and geometric Brownian realization.

## References

* Dominic Phillips, Charles Matthews, Benedict Leimkuhler, *Numerical Methods with Coordinate
  Transforms for Efficient Brownian Dynamics Simulations*, arXiv:2307.02913 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section LocalRegularity

/-- Lamperti's variance-stabilizing coordinate transformation anchored at $x_0 \in \mathbb{R}$ for
a volatility function $\sigma : \mathbb{R} \to \mathbb{R}$:
$\Lambda(x) = \int_{x_0}^x \sigma(u)^{-1}\,\mathrm{d}u$. -/
noncomputable def lampertiTransform (σ : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∫ u in x₀..x, (σ u)⁻¹

/-- Definitional function equality for `ProbabilityTheory.lampertiTransform`. -/
lemma lampertiTransform_def (σ : ℝ → ℝ) (x₀ : ℝ) :
    lampertiTransform σ x₀ = fun x ↦ ∫ u in x₀..x, (σ u)⁻¹ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.lampertiTransform`. -/
@[grind =]
lemma lampertiTransform_apply (σ : ℝ → ℝ) (x₀ x : ℝ) :
    lampertiTransform σ x₀ x = ∫ u in x₀..x, (σ u)⁻¹ := rfl

/-- At the anchor point $x_0$, `ProbabilityTheory.lampertiTransform` vanishes. -/
@[simp]
lemma lampertiTransform_self (σ : ℝ → ℝ) (x₀ : ℝ) :
    lampertiTransform σ x₀ x₀ = 0 := by
  simp [lampertiTransform_apply]

/-- For a constant volatility $\sigma \equiv c$, `ProbabilityTheory.lampertiTransform` reduces to
the affine rescaling $(x - x_0) / c$. -/
theorem lampertiTransform_const (c x₀ x : ℝ) :
    lampertiTransform (fun _ ↦ c) x₀ x = (x - x₀) / c := by
  rw [lampertiTransform_apply, intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]

/-- Pointwise strict derivative of `ProbabilityTheory.lampertiTransform` under continuous
everywhere-positive volatility $\sigma$: $\Lambda$ has strict derivative $1 / \sigma(x)$ at $x$. -/
theorem hasStrictDerivAt_lampertiTransform {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ_pos : ∀ x, 0 < σ x) (x₀ x : ℝ) :
    HasStrictDerivAt (lampertiTransform σ x₀) (1 / σ x) x := by
  have hinv_cont : Continuous (fun u ↦ (σ u)⁻¹) := hσ.inv₀ fun u ↦ (hσ_pos u).ne'
  simpa [lampertiTransform_def, one_div] using hinv_cont.integral_hasStrictDerivAt x₀ x

/-- Pointwise derivative `HasDerivAt` of `ProbabilityTheory.lampertiTransform` for
$\sigma \in C^1(\mathbb{R})$ with $\sigma > 0$: $\Lambda'(x) = 1 / \sigma(x)$. -/
theorem hasDerivAt_lampertiTransform {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ x, 0 < σ x) (x₀ x : ℝ) :
    HasDerivAt (lampertiTransform σ x₀) (1 / σ x) x :=
  (hasStrictDerivAt_lampertiTransform hσ.continuous hσ_pos x₀ x).hasDerivAt

/-- First derivative formula $\Lambda'(x) = 1 / \sigma(x)$ for
`ProbabilityTheory.lampertiTransform`. -/
theorem deriv_lampertiTransform {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ x, 0 < σ x) (x₀ x : ℝ) :
    deriv (lampertiTransform σ x₀) x = 1 / σ x :=
  (hasDerivAt_lampertiTransform hσ hσ_pos x₀ x).deriv

/-- Strict positivity $\Lambda'(x) > 0$ of the derivative of
`ProbabilityTheory.lampertiTransform` when $\sigma \in C^1(\mathbb{R})$ and $\sigma > 0$. -/
theorem deriv_lampertiTransform_pos {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ x, 0 < σ x) (x₀ x : ℝ) :
    0 < deriv (lampertiTransform σ x₀) x := by
  rw [deriv_lampertiTransform hσ hσ_pos x₀ x]
  exact one_div_pos.mpr (hσ_pos x)

/-- Second derivative formula $\Lambda''(x) = -\sigma'(x) / \sigma(x)^2$ for
`ProbabilityTheory.lampertiTransform` when $\sigma \in C^1(\mathbb{R})$ and $\sigma > 0$. -/
theorem deriv_deriv_lampertiTransform {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ x, 0 < σ x) (x₀ x : ℝ) :
    deriv (deriv (lampertiTransform σ x₀)) x = -deriv σ x / σ x ^ 2 := by
  have hd1 : deriv (lampertiTransform σ x₀) = σ⁻¹ :=
    funext fun u ↦ by rw [deriv_lampertiTransform hσ hσ_pos x₀ u, one_div, Pi.inv_apply]
  have hdσ : DifferentiableAt ℝ σ x := hσ.differentiable one_ne_zero x
  rw [hd1, (hdσ.hasDerivAt.inv (hσ_pos x).ne').deriv]

/-- Global $C^2(\mathbb{R})$ smoothness of `ProbabilityTheory.lampertiTransform` assuming only
$\sigma \in C^1(\mathbb{R})$ and $\sigma > 0$ everywhere. -/
theorem contDiff_lampertiTransform {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ x, 0 < σ x) (x₀ : ℝ) :
    ContDiff ℝ 2 (lampertiTransform σ x₀) := by
  have hd1 : deriv (lampertiTransform σ x₀) = fun u ↦ (σ u)⁻¹ :=
    funext fun u ↦ by rw [deriv_lampertiTransform hσ hσ_pos x₀ u, one_div]
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_lampertiTransform hσ hσ_pos x₀ x).differentiableAt,
    by simp, ?_⟩
  rw [hd1]
  exact hσ.inv fun x ↦ (hσ_pos x).ne'

/-- Strict monotonicity of `ProbabilityTheory.lampertiTransform` on $\mathbb{R}$ when
$\sigma \in C^1(\mathbb{R})$ and $\sigma > 0$ everywhere. -/
theorem strictMono_lampertiTransform {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ x, 0 < σ x) (x₀ : ℝ) :
    StrictMono (lampertiTransform σ x₀) :=
  strictMono_of_deriv_pos (deriv_lampertiTransform_pos hσ hσ_pos x₀)

end LocalRegularity

section OrderIsoAndInverse

/-- Under continuous everywhere-positive volatility $\sigma$ bounded above by $C$ on $\mathbb{R}$,
`ProbabilityTheory.lampertiTransform` tends to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_lampertiTransform_atTop {σ : ℝ → ℝ} {C : ℝ}
    (hσ : Continuous σ) (hσ_pos : ∀ x, 0 < σ x) (hσ_le : ∀ x, σ x ≤ C) (x₀ : ℝ) :
    Tendsto (lampertiTransform σ x₀) atTop atTop := by
  have hC : 0 < C := (hσ_pos x₀).trans_le (hσ_le x₀)
  have hinv_cont : Continuous (fun u ↦ (σ u)⁻¹) := hσ.inv₀ fun u ↦ (hσ_pos u).ne'
  have hlow : ∀ᶠ x in atTop, (x - x₀) * C⁻¹ ≤ lampertiTransform σ x₀ x := by
    filter_upwards [eventually_ge_atTop x₀] with x hx
    have hmono := intervalIntegral.integral_mono_on hx
      (intervalIntegrable_const (μ := volume) (c := C⁻¹)) (hinv_cont.intervalIntegrable x₀ x)
      fun u _ ↦ inv_anti₀ (hσ_pos u) (hσ_le u)
    simpa [lampertiTransform_apply, intervalIntegral.integral_const, smul_eq_mul] using hmono
  have htend : Tendsto (fun x : ℝ ↦ (x - x₀) * C⁻¹) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-x₀) tendsto_id).atTop_mul_const (inv_pos.mpr hC)
  exact tendsto_atTop_mono' atTop hlow (by simpa [sub_eq_add_neg] using htend)

/-- Under continuous everywhere-positive volatility $\sigma$ bounded above by $C$ on $\mathbb{R}$,
`ProbabilityTheory.lampertiTransform` tends to $-\infty$ as $x \to -\infty$. -/
theorem tendsto_lampertiTransform_atBot {σ : ℝ → ℝ} {C : ℝ}
    (hσ : Continuous σ) (hσ_pos : ∀ x, 0 < σ x) (hσ_le : ∀ x, σ x ≤ C) (x₀ : ℝ) :
    Tendsto (lampertiTransform σ x₀) atBot atBot := by
  have hC : 0 < C := (hσ_pos x₀).trans_le (hσ_le x₀)
  have hinv_cont : Continuous (fun u ↦ (σ u)⁻¹) := hσ.inv₀ fun u ↦ (hσ_pos u).ne'
  have hupp : ∀ᶠ x in atBot, lampertiTransform σ x₀ x ≤ (x - x₀) * C⁻¹ := by
    filter_upwards [eventually_le_atBot x₀] with x hx
    have hmono := intervalIntegral.integral_mono_on hx
      (intervalIntegrable_const (μ := volume) (c := C⁻¹)) (hinv_cont.intervalIntegrable x x₀)
      fun u _ ↦ inv_anti₀ (hσ_pos u) (hσ_le u)
    have hsymm := intervalIntegral.integral_symm (μ := volume) (f := fun u ↦ (σ u)⁻¹) x x₀
    rw [lampertiTransform_apply]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have htend : Tendsto (fun x : ℝ ↦ (x - x₀) * C⁻¹) atBot atBot :=
    (tendsto_atBot_add_const_right atBot (-x₀) tendsto_id).atBot_mul_const (inv_pos.mpr hC)
  exact tendsto_atBot_mono' atBot hupp (by simpa [sub_eq_add_neg] using htend)

/-- Global surjectivity of `ProbabilityTheory.lampertiTransform` onto $\mathbb{R}$ when
$\sigma \in C^1(\mathbb{R})$, $\sigma > 0$, and $\Lambda(x) \to \pm\infty$ as
$x \to \pm\infty$. -/
theorem surjective_lampertiTransform {σ : ℝ → ℝ} {x₀ : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x)
    (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) :
    Function.Surjective (lampertiTransform σ x₀) := by
  intro y
  have hcont : Continuous (lampertiTransform σ x₀) :=
    (contDiff_lampertiTransform hσ hσ_pos x₀).continuous
  obtain ⟨a, ha⟩ := (hbot.eventually_le_atBot y).exists
  obtain ⟨b, hb⟩ := (htop.eventually_ge_atTop y).exists
  exact mem_range_of_exists_le_of_exists_ge hcont ⟨a, ha⟩ ⟨b, hb⟩

/-- Global order isomorphism $\Lambda : \mathbb{R} \simeq_o \mathbb{R}$ induced by
`ProbabilityTheory.lampertiTransform` when $\sigma \in C^1(\mathbb{R})$, $\sigma > 0$, and
$\Lambda(x) \to \pm\infty$ as $x \to \pm\infty$. -/
noncomputable def lampertiOrderIso {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x)
    {x₀ : ℝ} (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (lampertiTransform σ x₀)
    (strictMono_lampertiTransform hσ hσ_pos x₀)
    (surjective_lampertiTransform hσ hσ_pos htop hbot)

/-- Pointwise evaluation of `ProbabilityTheory.lampertiOrderIso` as
`ProbabilityTheory.lampertiTransform`. -/
@[simp, grind =]
lemma lampertiOrderIso_apply {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x)
    {x₀ : ℝ} (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) (x : ℝ) :
    lampertiOrderIso hσ hσ_pos htop hbot x = lampertiTransform σ x₀ x := rfl

/-- Left-inverse cancellation for `(ProbabilityTheory.lampertiOrderIso ...).symm` applied after
`ProbabilityTheory.lampertiTransform`. -/
@[simp]
lemma lampertiOrderIso_symm_apply_self {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x)
    {x₀ : ℝ} (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) (x : ℝ) :
    (lampertiOrderIso hσ hσ_pos htop hbot).symm (lampertiTransform σ x₀ x) = x :=
  (lampertiOrderIso hσ hσ_pos htop hbot).symm_apply_apply x

/-- Right-inverse cancellation for `ProbabilityTheory.lampertiTransform` applied after
`(ProbabilityTheory.lampertiOrderIso ...).symm`. -/
@[simp]
lemma self_lampertiOrderIso_symm_apply {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x)
    {x₀ : ℝ} (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) (y : ℝ) :
    lampertiTransform σ x₀ ((lampertiOrderIso hσ hσ_pos htop hbot).symm y) = y :=
  (lampertiOrderIso hσ hσ_pos htop hbot).apply_symm_apply y

/-- Function-level left-inverse composition identity for
`(ProbabilityTheory.lampertiOrderIso ...).symm ∘ ProbabilityTheory.lampertiTransform`. -/
@[simp]
lemma lampertiOrderIso_symm_comp_self {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x)
    {x₀ : ℝ} (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) :
    (lampertiOrderIso hσ hσ_pos htop hbot).symm ∘ lampertiTransform σ x₀ = id :=
  funext (lampertiOrderIso_symm_apply_self hσ hσ_pos htop hbot)

/-- Function-level right-inverse composition identity for
`ProbabilityTheory.lampertiTransform ∘ (ProbabilityTheory.lampertiOrderIso ...).symm`. -/
@[simp]
lemma self_comp_lampertiOrderIso_symm {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x)
    {x₀ : ℝ} (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) :
    lampertiTransform σ x₀ ∘ (lampertiOrderIso hσ hσ_pos htop hbot).symm = id :=
  funext (self_lampertiOrderIso_symm_apply hσ hσ_pos htop hbot)

/-- Bounded-above specialization of `ProbabilityTheory.lampertiOrderIso`: when
$\sigma \in C^1(\mathbb{R})$ satisfies $0 < \sigma(x) \le C$ everywhere, the Lamperti transform
anchored at $x_0$ defines an order isomorphism $\mathbb{R} \simeq_o \mathbb{R}$. -/
noncomputable def lampertiOrderIsoOfBounded {σ : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x) (hσ_le : ∀ x, σ x ≤ C) (x₀ : ℝ) : ℝ ≃o ℝ :=
  lampertiOrderIso hσ hσ_pos (tendsto_lampertiTransform_atTop hσ.continuous hσ_pos hσ_le x₀)
    (tendsto_lampertiTransform_atBot hσ.continuous hσ_pos hσ_le x₀)

/-- Pointwise evaluation of `ProbabilityTheory.lampertiOrderIsoOfBounded` as
`ProbabilityTheory.lampertiTransform`. -/
@[simp, grind =]
lemma lampertiOrderIsoOfBounded_apply {σ : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x) (hσ_le : ∀ x, σ x ≤ C) (x₀ x : ℝ) :
    lampertiOrderIsoOfBounded hσ hσ_pos hσ_le x₀ x = lampertiTransform σ x₀ x := rfl

/-- Left-inverse cancellation for `(ProbabilityTheory.lampertiOrderIsoOfBounded ...).symm` applied
after `ProbabilityTheory.lampertiTransform`. -/
@[simp]
lemma lampertiOrderIsoOfBounded_symm_apply_self {σ : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x) (hσ_le : ∀ x, σ x ≤ C) (x₀ x : ℝ) :
    (lampertiOrderIsoOfBounded hσ hσ_pos hσ_le x₀).symm (lampertiTransform σ x₀ x) = x :=
  (lampertiOrderIsoOfBounded hσ hσ_pos hσ_le x₀).symm_apply_apply x

/-- Right-inverse cancellation for `ProbabilityTheory.lampertiTransform` applied after
`(ProbabilityTheory.lampertiOrderIsoOfBounded ...).symm`. -/
@[simp]
lemma self_lampertiOrderIsoOfBounded_symm_apply {σ : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x) (hσ_le : ∀ x, σ x ≤ C) (x₀ y : ℝ) :
    lampertiTransform σ x₀ ((lampertiOrderIsoOfBounded hσ hσ_pos hσ_le x₀).symm y) = y :=
  (lampertiOrderIsoOfBounded hσ hσ_pos hσ_le x₀).apply_symm_apply y

/-- Function-level left-inverse composition identity for
`(ProbabilityTheory.lampertiOrderIsoOfBounded ...).symm ∘ ProbabilityTheory.lampertiTransform`. -/
@[simp]
lemma lampertiOrderIsoOfBounded_symm_comp_self {σ : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x) (hσ_le : ∀ x, σ x ≤ C) (x₀ : ℝ) :
    (lampertiOrderIsoOfBounded hσ hσ_pos hσ_le x₀).symm ∘ lampertiTransform σ x₀ = id :=
  funext (lampertiOrderIsoOfBounded_symm_apply_self hσ hσ_pos hσ_le x₀)

/-- Function-level right-inverse composition identity for
`ProbabilityTheory.lampertiTransform ∘ (ProbabilityTheory.lampertiOrderIsoOfBounded ...).symm`. -/
@[simp]
lemma self_comp_lampertiOrderIsoOfBounded_symm {σ : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x) (hσ_le : ∀ x, σ x ≤ C) (x₀ : ℝ) :
    lampertiTransform σ x₀ ∘ (lampertiOrderIsoOfBounded hσ hσ_pos hσ_le x₀).symm = id :=
  funext (self_lampertiOrderIsoOfBounded_symm_apply hσ hσ_pos hσ_le x₀)

/-- Functional inverse $\Psi = \Lambda^{-1}$ of `ProbabilityTheory.lampertiTransform` anchored at
$x_0$, defined without regularity proof arguments via `Function.invFun`. -/
noncomputable def lampertiInv (σ : ℝ → ℝ) (x₀ y : ℝ) : ℝ :=
  Function.invFun (lampertiTransform σ x₀) y

/-- Definitional function equality for `ProbabilityTheory.lampertiInv`. -/
lemma lampertiInv_def (σ : ℝ → ℝ) (x₀ : ℝ) :
    lampertiInv σ x₀ = Function.invFun (lampertiTransform σ x₀) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.lampertiInv`. -/
@[grind =]
lemma lampertiInv_apply (σ : ℝ → ℝ) (x₀ y : ℝ) :
    lampertiInv σ x₀ y = Function.invFun (lampertiTransform σ x₀) y := rfl

/-- Under the global order-isomorphism hypotheses, `ProbabilityTheory.lampertiInv` coincides with
the inverse `(lampertiOrderIso hσ hσ_pos htop hbot).symm`. -/
theorem lampertiInv_eq_lampertiOrderIso_symm {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ x, 0 < σ x) {x₀ : ℝ}
    (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) :
    lampertiInv σ x₀ = (lampertiOrderIso hσ hσ_pos htop hbot).symm :=
  Function.invFun_eq_of_injective_of_rightInverse
    (strictMono_lampertiTransform hσ hσ_pos x₀).injective
    (self_lampertiOrderIso_symm_apply hσ hσ_pos htop hbot)

/-- Under bounded-above $C^1$ positive volatility, `ProbabilityTheory.lampertiInv` coincides with
`(lampertiOrderIsoOfBounded hσ hσ_pos hσ_le x₀).symm`. -/
theorem lampertiInv_eq_lampertiOrderIsoOfBounded_symm {σ : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x) (hσ_le : ∀ x, σ x ≤ C) (x₀ : ℝ) :
    lampertiInv σ x₀ = (lampertiOrderIsoOfBounded hσ hσ_pos hσ_le x₀).symm :=
  lampertiInv_eq_lampertiOrderIso_symm hσ hσ_pos
    (tendsto_lampertiTransform_atTop hσ.continuous hσ_pos hσ_le x₀)
    (tendsto_lampertiTransform_atBot hσ.continuous hσ_pos hσ_le x₀)

/-- Lamperti's reduced drift $\tilde{b}(y) = b(\Psi(y))/\sigma(\Psi(y)) -
\frac{1}{2}\sigma'(\Psi(y))$ in the variance-stabilized coordinate $y = \Lambda(x)$ where
$\Psi = \Lambda^{-1}$ is `ProbabilityTheory.lampertiInv`. -/
noncomputable def lampertiReducedDrift (b σ : ℝ → ℝ) (x₀ y : ℝ) : ℝ :=
  b (lampertiInv σ x₀ y) / σ (lampertiInv σ x₀ y) -
    (1 / 2 : ℝ) * deriv σ (lampertiInv σ x₀ y)

/-- Definitional function equality for `ProbabilityTheory.lampertiReducedDrift`. -/
lemma lampertiReducedDrift_def (b σ : ℝ → ℝ) (x₀ : ℝ) :
    lampertiReducedDrift b σ x₀ = fun y ↦
      b (lampertiInv σ x₀ y) / σ (lampertiInv σ x₀ y) -
        (1 / 2 : ℝ) * deriv σ (lampertiInv σ x₀ y) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.lampertiReducedDrift`. -/
@[simp, grind =]
lemma lampertiReducedDrift_apply (b σ : ℝ → ℝ) (x₀ y : ℝ) :
    lampertiReducedDrift b σ x₀ y =
      b (lampertiInv σ x₀ y) / σ (lampertiInv σ x₀ y) -
        (1 / 2 : ℝ) * deriv σ (lampertiInv σ x₀ y) := rfl

/-- Evaluating `ProbabilityTheory.lampertiReducedDrift` at $y = \Lambda(x)$ recovers
$b(x)/\sigma(x) - \frac{1}{2}\sigma'(x)$ assuming only $\sigma \in C^1(\mathbb{R})$ and
$\sigma > 0$ (since $\Lambda$ is injective). -/
theorem lampertiReducedDrift_lampertiTransform (b : ℝ → ℝ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x) (x₀ x : ℝ) :
    lampertiReducedDrift b σ x₀ (lampertiTransform σ x₀ x) =
      b x / σ x - (1 / 2 : ℝ) * deriv σ x := by
  have hinj : Function.Injective (lampertiTransform σ x₀) :=
    (strictMono_lampertiTransform hσ hσ_pos x₀).injective
  have hleft : lampertiInv σ x₀ (lampertiTransform σ x₀ x) = x :=
    Function.leftInverse_invFun hinj x
  rw [lampertiReducedDrift_apply, hleft]

/-- Pointwise derivative `HasDerivAt` of the inverse Lamperti diffeomorphism
$\Psi = \Lambda^{-1}$: $\Psi'(y) = \sigma(\Psi(y))$. -/
theorem hasDerivAt_lampertiOrderIso_symm {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ x, 0 < σ x) {x₀ : ℝ}
    (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) (y : ℝ) :
    HasDerivAt (lampertiOrderIso hσ hσ_pos htop hbot).symm
      (σ ((lampertiOrderIso hσ hσ_pos htop hbot).symm y)) y := by
  let Ψ := (lampertiOrderIso hσ hσ_pos htop hbot).symm
  have hcont : ContinuousAt Ψ y := Ψ.continuous.continuousAt
  have hd : HasDerivAt (lampertiTransform σ x₀) (1 / σ (Ψ y)) (Ψ y) :=
    hasDerivAt_lampertiTransform hσ hσ_pos x₀ (Ψ y)
  have hne : 1 / σ (Ψ y) ≠ 0 := one_div_ne_zero (hσ_pos (Ψ y)).ne'
  have hinv : ∀ᶠ z in 𝓝 y, lampertiTransform σ x₀ (Ψ z) = z :=
    Eventually.of_forall (self_lampertiOrderIso_symm_apply hσ hσ_pos htop hbot)
  simpa [one_div] using hd.of_local_left_inverse hcont hne hinv

/-- First derivative formula $\Psi'(y) = \sigma(\Psi(y))$ for the inverse Lamperti order
isomorphism $\Psi = \Lambda^{-1}$. -/
theorem deriv_lampertiOrderIso_symm {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ x, 0 < σ x) {x₀ : ℝ}
    (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) (y : ℝ) :
    deriv (lampertiOrderIso hσ hσ_pos htop hbot).symm y =
      σ ((lampertiOrderIso hσ hσ_pos htop hbot).symm y) :=
  (hasDerivAt_lampertiOrderIso_symm hσ hσ_pos htop hbot y).deriv

/-- Second derivative formula $\Psi''(y) = \sigma(\Psi(y))\,\sigma'(\Psi(y))$ for the inverse
Lamperti order isomorphism $\Psi = \Lambda^{-1}$. -/
theorem deriv_deriv_lampertiOrderIso_symm {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ x, 0 < σ x) {x₀ : ℝ}
    (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) (y : ℝ) :
    deriv (deriv (lampertiOrderIso hσ hσ_pos htop hbot).symm) y =
      σ ((lampertiOrderIso hσ hσ_pos htop hbot).symm y) *
        deriv σ ((lampertiOrderIso hσ hσ_pos htop hbot).symm y) := by
  let Ψ := (lampertiOrderIso hσ hσ_pos htop hbot).symm
  have hd1 : deriv Ψ = σ ∘ Ψ := funext (deriv_lampertiOrderIso_symm hσ hσ_pos htop hbot)
  have hdσ : HasDerivAt σ (deriv σ (Ψ y)) (Ψ y) :=
    (hσ.differentiable one_ne_zero (Ψ y)).hasDerivAt
  have hdΨ : HasDerivAt Ψ (σ (Ψ y)) y :=
    hasDerivAt_lampertiOrderIso_symm hσ hσ_pos htop hbot y
  rw [hd1, (hdσ.comp y hdΨ).deriv, mul_comm]

/-- Global $C^2(\mathbb{R})$ smoothness of the inverse Lamperti order isomorphism
$\Psi = \Lambda^{-1}$. -/
theorem contDiff_lampertiOrderIso_symm {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ x, 0 < σ x) {x₀ : ℝ}
    (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) :
    ContDiff ℝ 2 (lampertiOrderIso hσ hσ_pos htop hbot).symm := by
  let Ψ := (lampertiOrderIso hσ hσ_pos htop hbot).symm
  have hdΨ : Differentiable ℝ Ψ :=
    fun y ↦ (hasDerivAt_lampertiOrderIso_symm hσ hσ_pos htop hbot y).differentiableAt
  have hd1 : deriv Ψ = σ ∘ Ψ := funext (deriv_lampertiOrderIso_symm hσ hσ_pos htop hbot)
  have hΨ_c1 : ContDiff ℝ 1 Ψ := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hdΨ, hd1 ▸ hσ.continuous.comp Ψ.continuous⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hdΨ, by simp, hd1 ▸ hσ.comp hΨ_c1⟩

/-- First derivative formula for `ProbabilityTheory.lampertiInv` under the global order-isomorphism
hypotheses. -/
theorem deriv_lampertiInv {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x) {x₀ : ℝ}
    (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) (y : ℝ) :
    deriv (lampertiInv σ x₀) y = σ (lampertiInv σ x₀ y) := by
  rw [lampertiInv_eq_lampertiOrderIso_symm hσ hσ_pos htop hbot]
  exact deriv_lampertiOrderIso_symm hσ hσ_pos htop hbot y

/-- Second derivative formula for `ProbabilityTheory.lampertiInv` under the global
order-isomorphism hypotheses. -/
theorem deriv_deriv_lampertiInv {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x) {x₀ : ℝ}
    (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) (y : ℝ) :
    deriv (deriv (lampertiInv σ x₀)) y =
      σ (lampertiInv σ x₀ y) * deriv σ (lampertiInv σ x₀ y) := by
  rw [lampertiInv_eq_lampertiOrderIso_symm hσ hσ_pos htop hbot]
  exact deriv_deriv_lampertiOrderIso_symm hσ hσ_pos htop hbot y

/-- Global $C^2(\mathbb{R})$ smoothness of `ProbabilityTheory.lampertiInv` under the global
order-isomorphism hypotheses. -/
theorem contDiff_lampertiInv {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x) {x₀ : ℝ}
    (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) :
    ContDiff ℝ 2 (lampertiInv σ x₀) := by
  rw [lampertiInv_eq_lampertiOrderIso_symm hσ hσ_pos htop hbot]
  exact contDiff_lampertiOrderIso_symm hσ hσ_pos htop hbot

end OrderIsoAndInverse

section GeneratorIntertwining

/-- Local Itô generator intertwining under `ProbabilityTheory.lampertiTransform`: assuming only
$\sigma \in C^1(\mathbb{R})$, $\sigma > 0$ everywhere, and $g \in C^2(\mathbb{R})$, for any drift
$\tilde{b} : \mathbb{R} \to \mathbb{R}$ satisfying
$\tilde{b}(\Lambda(x)) = b(x) / \sigma(x) - \frac{1}{2}\sigma'(x)$ at a point $x \in \mathbb{R}$,
$(\mathcal{A}_{b,\sigma}(g \circ \Lambda))(x) = (\mathcal{A}_{\tilde{b},1} g)(\Lambda(x))$. -/
theorem itoGenerator_comp_lampertiTransform_of_eq (b : ℝ → ℝ) {σ b₁ g : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ u, 0 < σ u) (hg : ContDiff ℝ 2 g) (x₀ x : ℝ)
    (hb₁ : b₁ (lampertiTransform σ x₀ x) = b x / σ x - (1 / 2 : ℝ) * deriv σ x) :
    itoGenerator b σ (g ∘ lampertiTransform σ x₀) x =
      itoGenerator b₁ 1 g (lampertiTransform σ x₀ x) := by
  let Λ := lampertiTransform σ x₀
  have hΛ : ContDiff ℝ 2 Λ := contDiff_lampertiTransform hσ hσ_pos x₀
  have hchain := isDiffusionOperatorOn_itoGenerator b σ hΛ hg x
  have hΓ := bilinearCarreDuChamp_itoGenerator_self b σ hΛ x
  have hne : σ x ≠ 0 := (hσ_pos x).ne'
  have hLΛ : itoGenerator b σ Λ x = b₁ (Λ x) := by
    rw [itoGenerator_apply, deriv_lampertiTransform hσ hσ_pos x₀ x,
      deriv_deriv_lampertiTransform hσ hσ_pos x₀ x, hb₁]
    field_simp [hne]
    ring
  have hΓ_val : bilinearCarreDuChamp (itoGenerator b σ) Λ Λ x = 1 / 2 := by
    rw [hΓ, deriv_lampertiTransform hσ hσ_pos x₀ x]
    field_simp [hne]
  rw [hchain, hLΛ, hΓ_val, itoGenerator_apply, Pi.one_apply, one_pow, mul_one]
  ring

/-- Global forward Itô generator intertwining under `ProbabilityTheory.lampertiTransform`:
assuming only $\sigma \in C^1(\mathbb{R})$ and $\sigma > 0$ everywhere, for every
$g \in C^2(\mathbb{R})$ and $x \in \mathbb{R}$,
$(\mathcal{A}_{b,\sigma}(g \circ \Lambda))(x) =
(\mathcal{A}_{\tilde{b},1} g)(\Lambda(x))$ where $\tilde{b}$ is
`ProbabilityTheory.lampertiReducedDrift`. -/
theorem itoGenerator_comp_lampertiTransform (b : ℝ → ℝ) {σ g : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ u, 0 < σ u) (hg : ContDiff ℝ 2 g) (x₀ x : ℝ) :
    itoGenerator b σ (g ∘ lampertiTransform σ x₀) x =
      itoGenerator (lampertiReducedDrift b σ x₀) 1 g (lampertiTransform σ x₀ x) :=
  itoGenerator_comp_lampertiTransform_of_eq b hσ hσ_pos hg x₀ x
    (lampertiReducedDrift_lampertiTransform b hσ hσ_pos x₀ x)

/-- Global inverse Itô generator intertwining under `(lampertiOrderIso ...).symm`: for every
$f \in C^2(\mathbb{R})$ and $y \in \mathbb{R}$,
$(\mathcal{A}_{\tilde{b},1}(f \circ \Psi))(y) = (\mathcal{A}_{b,\sigma} f)(\Psi(y))$. -/
theorem itoGenerator_unit_comp_lampertiOrderIso_symm (b : ℝ → ℝ) {σ f : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ u, 0 < σ u) {x₀ : ℝ}
    (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot)
    (hf : ContDiff ℝ 2 f) (y : ℝ) :
    itoGenerator (lampertiReducedDrift b σ x₀) 1
      (f ∘ (lampertiOrderIso hσ hσ_pos htop hbot).symm) y =
      itoGenerator b σ f ((lampertiOrderIso hσ hσ_pos htop hbot).symm y) := by
  let Ψ := (lampertiOrderIso hσ hσ_pos htop hbot).symm
  have hΨ : ContDiff ℝ 2 Ψ := contDiff_lampertiOrderIso_symm hσ hσ_pos htop hbot
  have hg : ContDiff ℝ 2 (f ∘ Ψ) := hf.comp hΨ
  have hfwd := itoGenerator_comp_lampertiTransform b hσ hσ_pos hg x₀ (Ψ y)
  have hcomp : (f ∘ Ψ) ∘ lampertiTransform σ x₀ = f :=
    funext fun x ↦ congrArg f (lampertiOrderIso_symm_apply_self hσ hσ_pos htop hbot x)
  rw [hcomp, self_lampertiOrderIso_symm_apply hσ hσ_pos htop hbot y] at hfwd
  exact hfwd.symm

/-- Bounded-above specialization of `ProbabilityTheory.itoGenerator_comp_lampertiTransform` for
$0 < \sigma(x) \le C$. -/
theorem itoGenerator_comp_lampertiTransform_of_bounded (b : ℝ → ℝ) {σ g : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ u, 0 < σ u) (hσ_le : ∀ u, σ u ≤ C)
    (hg : ContDiff ℝ 2 g) (x₀ x : ℝ) :
    itoGenerator b σ (g ∘ lampertiOrderIsoOfBounded hσ hσ_pos hσ_le x₀) x =
      itoGenerator (lampertiReducedDrift b σ x₀) 1 g
        (lampertiOrderIsoOfBounded hσ hσ_pos hσ_le x₀ x) :=
  itoGenerator_comp_lampertiTransform b hσ hσ_pos hg x₀ x

/-- Bounded-above specialization of
`ProbabilityTheory.itoGenerator_unit_comp_lampertiOrderIso_symm` for $0 < \sigma(x) \le C$. -/
theorem itoGenerator_unit_comp_lampertiOrderIsoOfBounded_symm (b : ℝ → ℝ) {σ f : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ u, 0 < σ u) (hσ_le : ∀ u, σ u ≤ C)
    (hf : ContDiff ℝ 2 f) (x₀ y : ℝ) :
    itoGenerator (lampertiReducedDrift b σ x₀) 1
      (f ∘ (lampertiOrderIsoOfBounded hσ hσ_pos hσ_le x₀).symm) y =
      itoGenerator b σ f ((lampertiOrderIsoOfBounded hσ hσ_pos hσ_le x₀).symm y) :=
  itoGenerator_unit_comp_lampertiOrderIso_symm b hσ hσ_pos
    (tendsto_lampertiTransform_atTop hσ.continuous hσ_pos hσ_le x₀)
    (tendsto_lampertiTransform_atBot hσ.continuous hσ_pos hσ_le x₀) hf y

end GeneratorIntertwining

section MartingaleProblemAndGeometricBrownian

/-- Equivalence of Stroock–Varadhan martingale problems across
`ProbabilityTheory.lampertiTransform`: on any filtered measure space, $X$ solves the martingale
problem for $(\mathcal{A}_{b,\sigma}, C^2(\mathbb{R}))$ if and only if $\Lambda \circ X$ solves the
martingale problem for $(\mathcal{A}_{\tilde{b},1}, C^2(\mathbb{R}))$. -/
theorem isMartingaleProblemSolution_comp_lampertiTransform_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (b : ℝ → ℝ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ u, 0 < σ u) {x₀ : ℝ}
    (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot) :
    IsMartingaleProblemSolution (itoGenerator b σ) {f | ContDiff ℝ 2 f} ℱ X P ↔
      IsMartingaleProblemSolution (itoGenerator (lampertiReducedDrift b σ x₀) 1)
        {g | ContDiff ℝ 2 g} ℱ (fun t ω ↦ lampertiTransform σ x₀ (X t ω)) P := by
  let Λ := lampertiTransform σ x₀
  let Ψ := (lampertiOrderIso hσ hσ_pos htop hbot).symm
  have hΛ : ContDiff ℝ 2 Λ := contDiff_lampertiTransform hσ hσ_pos x₀
  have hΨ : ContDiff ℝ 2 Ψ := contDiff_lampertiOrderIso_symm hσ hσ_pos htop hbot
  constructor
  · intro hX
    exact hX.map Λ (𝒟₂ := {g | ContDiff ℝ 2 g}) (fun _ hg ↦ hg.comp hΛ) fun g hg ↦
      funext (itoGenerator_comp_lampertiTransform b hσ hσ_pos hg x₀)
  · intro hY
    have hmap := hY.map Ψ (𝒟₂ := {f | ContDiff ℝ 2 f}) (fun _ hf ↦ hf.comp hΨ) fun f hf ↦
      funext (itoGenerator_unit_comp_lampertiOrderIso_symm b hσ hσ_pos htop hbot hf)
    have hback : (fun t ω ↦ Ψ (Λ (X t ω))) = X :=
      funext₂ fun t ω ↦ lampertiOrderIso_symm_apply_self hσ hσ_pos htop hbot (X t ω)
    rwa [hback] at hmap

/-- Bounded-above specialization of
`ProbabilityTheory.isMartingaleProblemSolution_comp_lampertiTransform_iff` when
$\sigma \in C^1(\mathbb{R})$ satisfies $0 < \sigma(x) \le C$ everywhere. -/
theorem isMartingaleProblemSolution_comp_lampertiTransform_iff_of_bounded
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (b : ℝ → ℝ) {σ : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ u, 0 < σ u) (hσ_le : ∀ u, σ u ≤ C) (x₀ : ℝ) :
    IsMartingaleProblemSolution (itoGenerator b σ) {f | ContDiff ℝ 2 f} ℱ X P ↔
      IsMartingaleProblemSolution (itoGenerator (lampertiReducedDrift b σ x₀) 1)
        {g | ContDiff ℝ 2 g} ℱ (fun t ω ↦ lampertiTransform σ x₀ (X t ω)) P :=
  isMartingaleProblemSolution_comp_lampertiTransform_iff b hσ hσ_pos
    (tendsto_lampertiTransform_atTop hσ.continuous hσ_pos hσ_le x₀)
    (tendsto_lampertiTransform_atBot hσ.continuous hσ_pos hσ_le x₀)

/-- Geometric Brownian motion test-function class $\mathcal{D}_{\mathrm{GBM}}(s)$: observables
$f \in C^2(\mathbb{R})$ whose exponential pullback $x \mapsto f(s e^x)$ belongs to
$C^2_b(\mathbb{R})$ (`ProbabilityTheory.IsContDiffTwoBounded`). -/
def IsGeometricBrownianTestFun (s : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ IsContDiffTwoBounded (fun x ↦ f (s * Real.exp x))

/-- Logical characterization of `ProbabilityTheory.IsGeometricBrownianTestFun` as $C^2(\mathbb{R})$
regularity together with $C^2_b(\mathbb{R})$ regularity of the exponential pullback. -/
@[simp, grind =]
lemma isGeometricBrownianTestFun_iff {s : ℝ} {f : ℝ → ℝ} :
    IsGeometricBrownianTestFun s f ↔
      ContDiff ℝ 2 f ∧ IsContDiffTwoBounded (fun x ↦ f (s * Real.exp x)) := Iff.rfl

/-- Every observable in `ProbabilityTheory.IsGeometricBrownianTestFun` belongs to
$C^2(\mathbb{R})$. -/
lemma IsGeometricBrownianTestFun.contDiff {s : ℝ} {f : ℝ → ℝ}
    (hf : IsGeometricBrownianTestFun s f) : ContDiff ℝ 2 f := hf.1

/-- The exponential pullback $x \mapsto f(s e^x)$ of an observable in
`ProbabilityTheory.IsGeometricBrownianTestFun` belongs to $C^2_b(\mathbb{R})$. -/
lemma IsGeometricBrownianTestFun.isContDiffTwoBounded_comp_exp {s : ℝ} {f : ℝ → ℝ}
    (hf : IsGeometricBrownianTestFun s f) :
    IsContDiffTwoBounded (fun x ↦ f (s * Real.exp x)) := hf.2

/-- Every constant observable belongs to `ProbabilityTheory.IsGeometricBrownianTestFun`. -/
lemma isGeometricBrownianTestFun_const (s c : ℝ) :
    IsGeometricBrownianTestFun s (fun _ ↦ c) :=
  ⟨contDiff_const, isContDiffTwoBounded_const c⟩

/-- Additivity closure of `ProbabilityTheory.IsGeometricBrownianTestFun`. -/
lemma IsGeometricBrownianTestFun.add {s : ℝ} {f g : ℝ → ℝ}
    (hf : IsGeometricBrownianTestFun s f) (hg : IsGeometricBrownianTestFun s g) :
    IsGeometricBrownianTestFun s (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- Scalar multiplication closure of `ProbabilityTheory.IsGeometricBrownianTestFun`. -/
lemma IsGeometricBrownianTestFun.smul {s : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IsGeometricBrownianTestFun s f) :
    IsGeometricBrownianTestFun s (c • f) :=
  ⟨hf.1.const_smul c, hf.2.smul c⟩

private lemma abs_two_mul_le_one_add_sq (y : ℝ) : |2 * y| ≤ 1 + y ^ 2 := by
  rw [abs_mul, abs_of_pos zero_lt_two]
  nlinarith [sq_nonneg (|y| - 1), sq_abs y]

/-- Non-constant positive witness for `ProbabilityTheory.IsGeometricBrownianTestFun`: the smooth
rational observable $y \mapsto (1 + y^2)^{-1}$ belongs to $\mathcal{D}_{\mathrm{GBM}}(s)$ for
every $s \in \mathbb{R}$. -/
theorem isGeometricBrownianTestFun_inv_one_add_sq (s : ℝ) :
    IsGeometricBrownianTestFun s (fun y ↦ (1 + y ^ 2)⁻¹) := by
  let f : ℝ → ℝ := fun y ↦ (1 + y ^ 2)⁻¹
  let Φ : ℝ → ℝ := fun x ↦ s * Real.exp x
  have hden_pos : ∀ y : ℝ, 0 < 1 + y ^ 2 := fun y ↦ by positivity
  have hf_c2 : ContDiff ℝ 2 f :=
    (contDiff_const.add (contDiff_id.pow 2)).inv fun y ↦ (hden_pos y).ne'
  have hΦ_c2 : ContDiff ℝ 2 Φ := contDiff_const.mul Real.contDiff_exp
  have hg_c2 : ContDiff ℝ 2 (fun x ↦ f (Φ x)) := hf_c2.comp hΦ_c2
  have hdΦ : ∀ x, HasDerivAt Φ (Φ x) x := fun x ↦ by
    simpa [Φ] using (Real.hasDerivAt_exp x).const_mul s
  have hdf : ∀ y, HasDerivAt f (-2 * y / (1 + y ^ 2) ^ 2) y := fun y ↦ by
    have hq : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    exact (hq.inv (hden_pos y).ne').congr_deriv (by ring)
  have hdg1 : ∀ x, HasDerivAt (fun u ↦ f (Φ u))
      (-2 * Φ x ^ 2 / (1 + Φ x ^ 2) ^ 2) x := fun x ↦ by
    refine ((hdf (Φ x)).comp x (hdΦ x)).congr_deriv ?_
    ring
  have hdg1_eq : deriv (fun u ↦ f (Φ u)) = fun x ↦ -2 * Φ x ^ 2 / (1 + Φ x ^ 2) ^ 2 :=
    funext fun x ↦ (hdg1 x).deriv
  have hdg2 : ∀ x, deriv (deriv (fun u ↦ f (Φ u))) x =
      (-4 * Φ x ^ 2 * (1 + Φ x ^ 2) + 8 * (Φ x ^ 2) ^ 2) / (1 + Φ x ^ 2) ^ 3 := fun x ↦ by
    have hnum : HasDerivAt (fun u ↦ -2 * Φ u ^ 2) (-4 * Φ x ^ 2) x := by
      refine (((hdΦ x).pow 2).const_mul (-2)).congr_deriv ?_
      ring
    have hden2 : HasDerivAt (fun u ↦ (1 + Φ u ^ 2) ^ 2)
        (4 * Φ x ^ 2 * (1 + Φ x ^ 2)) x := by
      have hinner : HasDerivAt (fun u ↦ 1 + Φ u ^ 2) (2 * Φ x ^ 2) x :=
        (((hdΦ x).pow 2).const_add 1).congr_deriv (by ring)
      exact (hinner.pow 2).congr_deriv (by ring)
    have hquot : deriv (fun u ↦ -2 * Φ u ^ 2 / (1 + Φ u ^ 2) ^ 2) x =
        (-4 * Φ x ^ 2 * (1 + Φ x ^ 2) ^ 2 -
          -2 * Φ x ^ 2 * (4 * Φ x ^ 2 * (1 + Φ x ^ 2))) /
          ((1 + Φ x ^ 2) ^ 2) ^ 2 :=
      (hnum.div hden2 (pow_ne_zero 2 (hden_pos (Φ x)).ne')).deriv
    rw [hdg1_eq, hquot]
    have hne : 1 + Φ x ^ 2 ≠ 0 := (hden_pos (Φ x)).ne'
    field_simp [hne]
    ring
  refine ⟨hf_c2, hg_c2, ⟨1, fun x ↦ ?_⟩, ⟨1, fun x ↦ ?_⟩, ⟨12, fun x ↦ ?_⟩⟩
  · have hge : 1 ≤ 1 + Φ x ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    rw [abs_of_pos (inv_pos.mpr (hden_pos (Φ x)))]
    exact inv_le_one_of_one_le₀ hge
  · rw [hdg1_eq]
    have h1 : |-2 * Φ x ^ 2| ≤ (1 + Φ x ^ 2) ^ 2 := by
      rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_two_mul_le_one_add_sq (Φ x), sq_nonneg (Φ x)]
    rw [abs_div, abs_of_pos (pow_pos (hden_pos (Φ x)) 2)]
    exact (div_le_one (pow_pos (hden_pos (Φ x)) 2)).mpr h1
  · rw [hdg2 x]
    set u : ℝ := Φ x ^ 2
    have hu : 0 ≤ u := sq_nonneg _
    have h1 : |-4 * u * (1 + u) + 8 * u ^ 2| ≤ 12 * (1 + u) ^ 3 := by
      have habs : |-4 * u * (1 + u) + 8 * u ^ 2| ≤ 4 * u * (1 + u) + 8 * u ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        have ha : |-4 * u * (1 + u)| = 4 * u * (1 + u) := by
          rw [show -4 * u * (1 + u) = -(4 * u * (1 + u)) by ring, abs_neg]
          exact abs_of_nonneg (by positivity)
        have hb : |8 * u ^ 2| = 8 * u ^ 2 := abs_of_nonneg (by positivity)
        linarith
      nlinarith [pow_nonneg hu 2, pow_nonneg hu 3]
    rw [abs_div, abs_of_pos (pow_pos (by linarith : 0 < 1 + u) 3)]
    exact (div_le_iff₀ (pow_pos (by linarith : 0 < 1 + u) 3)).mpr h1

/-- Separating negative witness: for every nonzero initial scale $s \ne 0$, the unbounded
coordinate observable `id` does not belong to
`ProbabilityTheory.IsGeometricBrownianTestFun` $s$. -/
theorem not_isGeometricBrownianTestFun_id {s : ℝ} (hs : s ≠ 0) :
    ¬ IsGeometricBrownianTestFun s id := by
  rintro ⟨_, _, ⟨C, hC⟩, _⟩
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  obtain ⟨x, hx⟩ := (Real.tendsto_exp_atTop.const_mul_atTop hs_pos).eventually_gt_atTop C |>.exists
  have hle : |s * Real.exp x| ≤ C := hC x
  rw [abs_mul, abs_of_pos (Real.exp_pos x)] at hle
  linarith

private lemma itoGenerator_geometricBrownian_intertwining (s μ σ₀ : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (y : ℝ) :
    itoGenerator (fun _ ↦ μ - (1 / 2 : ℝ) * σ₀ ^ 2) (fun _ ↦ σ₀)
      (f ∘ fun x ↦ s * Real.exp x) y =
      itoGenerator (fun x ↦ μ * x) (fun x ↦ σ₀ * x) f (s * Real.exp y) := by
  let Φ : ℝ → ℝ := fun x ↦ s * Real.exp x
  have hΦ : ContDiff ℝ 2 Φ := contDiff_const.mul Real.contDiff_exp
  have hdΦ : ∀ x, HasDerivAt Φ (Φ x) x := fun x ↦ by
    simpa [Φ] using (Real.hasDerivAt_exp x).const_mul s
  have hdΦ1 : deriv Φ = Φ := funext fun x ↦ (hdΦ x).deriv
  have hchain := isDiffusionOperatorOn_itoGenerator
    (fun _ ↦ μ - (1 / 2 : ℝ) * σ₀ ^ 2) (fun _ ↦ σ₀) hΦ hf y
  have hΓ := bilinearCarreDuChamp_itoGenerator_self
    (fun _ ↦ μ - (1 / 2 : ℝ) * σ₀ ^ 2) (fun _ ↦ σ₀) hΦ y
  have hLΦ : itoGenerator (fun _ ↦ μ - (1 / 2 : ℝ) * σ₀ ^ 2) (fun _ ↦ σ₀) Φ y = μ * Φ y := by
    rw [itoGenerator_apply, hdΦ1, hdΦ1]
    ring
  rw [hchain, hLΦ, hΓ, hdΦ1, itoGenerator_apply]
  dsimp only [Φ]
  ring

/-- Geometric Brownian motion solves the Stroock–Varadhan martingale problem: if $W$ is a strongly
$\mathcal{F}$-progressively measurable real pre-Brownian motion under $P$, then for all
$s, \mu, \sigma_0 \in \mathbb{R}$, `TauCeti.Probability.geometricBrownianMotion` $s$ $\mu$
$\sigma_0$ $W$ solves the martingale problem for
$(\mathcal{A}_{x \mapsto \mu x,\, x \mapsto \sigma_0 x}, \mathcal{D}_{\mathrm{GBM}}(s))$ relative
to $\mathcal{F}$ under $P$. -/
theorem isMartingaleProblemSolution_geometricBrownianMotion
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hprog : IsStronglyProgressive ℱ W) (s μ σ₀ : ℝ) :
    IsMartingaleProblemSolution (itoGenerator (fun x ↦ μ * x) (fun x ↦ σ₀ * x))
      {f | IsGeometricBrownianTestFun s f} ℱ
      (TauCeti.Probability.geometricBrownianMotion s μ σ₀ W) P := by
  let b₀ : ℝ := μ - (1 / 2 : ℝ) * σ₀ ^ 2
  let Φ : ℝ → ℝ := fun y ↦ s * Real.exp y
  have hY := isMartingaleProblemSolution_affine_preBrownian hW hprog 0 b₀ σ₀
  have hmap := hY.map Φ (𝒟₂ := {f | IsGeometricBrownianTestFun s f})
    (fun _ hf ↦ hf.isContDiffTwoBounded_comp_exp)
    (fun f hf ↦ funext (itoGenerator_geometricBrownian_intertwining s μ σ₀ hf.contDiff))
  have hS : (fun (t : ℝ≥0) ω ↦ Φ (0 + b₀ * (t : ℝ) + σ₀ * W t ω)) =
      TauCeti.Probability.geometricBrownianMotion s μ σ₀ W := by
    ext t ω
    rw [TauCeti.Probability.geometricBrownianMotion_def]
    dsimp only [Φ, b₀]
    congr 2
    ring
  rwa [hS] at hmap

/-- Separating non-example on a nontrivial filtered Brownian probability space: for any nonzero
initial value $s \ne 0$ and nonzero drift rate $\mu \ne 0$,
`TauCeti.Probability.geometricBrownianMotion` $s$ $\mu$ $\sigma_0$ $W$ does not solve the
driftless geometric martingale problem
$(\mathcal{A}_{0,\, x \mapsto \sigma_0 x}, \{\mathrm{id}\})$. -/
theorem not_isMartingaleProblemSolution_geometricBrownianMotion_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {s μ : ℝ} (hs : s ≠ 0) (hμ : μ ≠ 0) (σ₀ : ℝ) :
    ¬ IsMartingaleProblemSolution (itoGenerator 0 (fun x ↦ σ₀ * x))
      {id} ℱ (TauCeti.Probability.geometricBrownianMotion s μ σ₀ W) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S := TauCeti.Probability.geometricBrownianMotion s μ σ₀ W
  intro hsol
  have hS1_int : Integrable (fun ω ↦ id (S 1 ω)) P :=
    hW.toIsPreBrownianReal.integrable_geometricBrownianMotion s μ σ₀ 1
  have hS0_int : Integrable (fun ω ↦ id (S 0 ω)) P :=
    hW.toIsPreBrownianReal.integrable_geometricBrownianMotion s μ σ₀ 0
  have hd := hsol.integral_comp_sub_eq (mem_singleton id) hS1_int hS0_int
  have hzero : ∀ r ω, itoGenerator 0 (fun x ↦ σ₀ * x) id (S r ω) = 0 :=
    fun r ω ↦ by rw [itoGenerator_id, Pi.zero_apply]
  have hmean1 : ∫ ω, id (S 1 ω) ∂P = s * Real.exp μ := by
    simpa only [S, id_eq, NNReal.coe_one, mul_one] using
      hW.toIsPreBrownianReal.integral_geometricBrownianMotion s μ σ₀ 1
  have hmean0 : ∫ ω, id (S 0 ω) ∂P = s := by
    simpa only [S, id_eq, NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one] using
      hW.toIsPreBrownianReal.integral_geometricBrownianMotion s μ σ₀ 0
  have hint0 : (∫ ω, (∫ u in (0 : ℝ)..((1 : ℝ≥0) : ℝ),
      itoGenerator 0 (fun x ↦ σ₀ * x) id (S u.toNNReal ω)) ∂P) = 0 := by
    simp_rw [hzero, intervalIntegral.integral_zero, integral_zero]
  rw [hmean1, hmean0, hint0] at hd
  have hexp : Real.exp μ = Real.exp 0 := by
    rw [Real.exp_zero]
    exact mul_left_cancel₀ hs (by linarith)
  exact hμ (Real.exp_injective hexp)

end MartingaleProblemAndGeometricBrownian

end ProbabilityTheory
