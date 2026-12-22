module

public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Disintegration

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weak Optimal Transport, Disintegration, and Barycentric Convex-Order Duality

This module develops the theory of Gozlan–Roberto–Samson–Tetali weak optimal transport on general
measurable spaces and separable real Banach and Hilbert spaces, bridging Markov-kernel variational
problems directly to `TauCeti` couplings, conditional kernels, and classical Kantorovich transport
costs.

Given measurable spaces $(X, \Sigma_X)$ and $(Y, \Sigma_Y)$ and an extended-nonnegative weak cost
functional $C: X \to \mathcal{M}_+(Y) \to [0, \infty]$, we establish:

1. **Weak optimal transport cost and weak $C$-transform**: `MeasureTheory.weakTransportCost` as the
   infimum of $\int_X C(x, \kappa(x)) \, d\mu(x)$ over Markov kernels $\kappa: X \leadsto Y$ with
   $\kappa \circ \mu = \nu$, and `MeasureTheory.weakCTransform` as the extended-real infimal
   transform over probability measures $p$ on $Y$ with $\psi \in L^1(p)$, together with its exact
   dual admissibility equivalence.
2. **Elementary calculus, Monge kernels, and point-mass evaluation**: cost monotonicity, total-mass
   conservation necessity, deterministic Monge upper bounds via Dirac kernels, diagonal vanishing,
   and exact evaluation on Dirac sources.
3. **Standard Borel disintegration equivalence and classical Kantorovich recovery**: representation
   of `MeasureTheory.weakTransportCost` via regular conditional kernels over `TauCeti.IsCoupling`,
   general dominance over `TauCeti.transportCost` for linear kernel costs, and exact equality on
   nonempty standard Borel targets.
4. **Weak Kantorovich duality inequality**: weak duality lower bounds on arbitrary measurable spaces
   without measurability hypotheses on $x \mapsto C(x, \kappa(x))$, proved in both weak
   $C$-transform and pointwise probability-integral forms.
5. **Totalized-integral-guarded barycentric weak cost and centered Markov dilations**:
   `MeasureTheory.barycentricWeakCost` guarding Bochner barycenters by `Integrable id p`, the
   centered Markov dilation relation `MeasureTheory.IsCenteredMarkovDilation`, conditional Jensen
   bounds, the Gozlan–Roberto–Samson–Tetali barycentric projection formula over centered Markov
   dilations, the Hilbert-space conditional-variance Pythagorean identity, and an explicit strict
   Jensen gap witness on $\mathbb{R}$.

## Main declarations

- `MeasureTheory.weakTransportCost`, `MeasureTheory.weakCTransform`,
  `MeasureTheory.coe_le_weakCTransform_iff`, `MeasureTheory.forall_coe_le_weakCTransform_iff`:
  weak optimal transport cost, weak $C$-transform, and dual admissibility characterizations.
- `MeasureTheory.weakTransportCost_mono`,
  `MeasureTheory.weakTransportCost_eq_top_of_measure_univ_ne`,
  `MeasureTheory.weakTransportCost_map_le_lintegral_dirac`,
  `MeasureTheory.weakTransportCost_self_eq_zero`,
  `MeasureTheory.weakTransportCost_dirac_left`: monotonicity, mass-mismatch obstruction, Monge
  bounds, and Dirac evaluation.
- `MeasureTheory.weakTransportCost_eq_iInf_isCoupling`,
  `MeasureTheory.transportCost_le_weakTransportCost_linear`,
  `MeasureTheory.weakTransportCost_linear_eq_transportCost`: regular conditional disintegration and
  recovery of `TauCeti.transportCost`.
- `MeasureTheory.ofReal_add_integral_le_weakTransportCost`,
  `MeasureTheory.ofReal_add_integral_le_weakTransportCost_of_le_weakCTransform`: weak Kantorovich
  duality inequalities on arbitrary measurable spaces.
- `MeasureTheory.barycentricWeakCost`, `MeasureTheory.IsCenteredMarkovDilation`,
  `MeasureTheory.weakTransportCost_barycentricWeakCost_le_transportCost`,
  `MeasureTheory.weakTransportCost_barycentricWeakCost_eq_iInf_dilation`,
  `MeasureTheory.weakTransportCost_barycentricWeakCost_eq_iInf_isMarkovKernel`,
  `MeasureTheory.integral_norm_sub_sq_compProd_eq`: guarded barycentric weak cost, centered Markov
  dilations, Gozlan–Roberto–Samson–Tetali projection duality, and Hilbert variance decomposition.

## Source correspondence

- Subsection:
  - Definition: `weakTransportCost`,
    `weakTransportCost_def`, `weakTransportCost_le_lintegral`, `le_weakTransportCost`,
    `weakTransportCost_lt_iff`, `weakCTransform`, `weakCTransform_def`, `weakCTransform_apply`,
    `weakCTransform_le`, `le_weakCTransform_iff`, `coe_le_weakCTransform_iff`,
    `forall_coe_le_weakCTransform_iff`
  - Proposition: `weakTransportCost_mono`,
    `weakTransportCost_eq_top_of_measure_univ_ne`, `weakTransportCost_map_le_lintegral_dirac`,
    `weakTransportCost_self_eq_zero`, `weakTransportCost_dirac_left`
  - Theorem:
    `weakTransportCost_eq_iInf_isCoupling`, `transportCost_le_weakTransportCost_linear`,
    `weakTransportCost_linear_eq_transportCost`
  - Theorem:
    `ofReal_add_integral_le_weakTransportCost`,
    `ofReal_add_integral_le_weakTransportCost_of_le_weakCTransform`
  - Definition: `barycentricWeakCost`,
    `barycentricWeakCost_def`, `barycentricWeakCost_of_integrable`,
    `barycentricWeakCost_of_not_integrable`, `IsCenteredMarkovDilation`,
    `isCenteredMarkovDilation_iff`, `isCenteredMarkovDilation_id`,
    `exists_isCenteredMarkovDilation_real`, `exists_not_isCenteredMarkovDilation_real`
  - Theorem:
    `weakTransportCost_barycentricWeakCost_le_transportCost`,
    `weakTransportCost_barycentricWeakCost_eq_iInf_dilation`,
    `weakTransportCost_barycentricWeakCost_eq_iInf_isMarkovKernel`,
    `integral_norm_sub_sq_compProd_eq`,
    `weakTransportCost_barycentricWeakCost_dirac_zero_rademacher`,
    `transportCost_sq_dirac_zero_rademacher`,
    `exists_weakTransportCost_barycentricWeakCost_lt_transportCost`

## References

* Bryan Liang, Marcel Nutz, Shunan Sheng, Valentin Tissot-Daguette, *Bid--Ask Martingale Optimal
  Transport*, arXiv:2603.24605 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Weak optimal transport cost and weak $C$-transform -/

section WeakTransportDefs

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {C C' : X → Measure Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y} {a : ℝ≥0∞}

/-- The weak optimal transport cost $\mathcal{V}_C(\mu, \nu)$ from $\mu$ to $\nu$ under an
extended-nonnegative weak cost functional $C : X \to \mathcal{M}_+(Y) \to [0, \infty]$, defined as
the infimum of $\int_X C(x, \kappa(x)) \, d\mu(x)$ over all Markov kernels $\kappa : X \leadsto Y$
satisfying $\kappa \circ \mu = \nu$ (evaluating to $\infty$ when no such Markov kernel exists). -/
def weakTransportCost (C : X → Measure Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (κ : Kernel X Y) (_ : IsMarkovKernel κ) (_ : κ ∘ₘ μ = ν), ∫⁻ x, C x (κ x) ∂μ

/-- Defining infimum representation of `MeasureTheory.weakTransportCost`. -/
theorem weakTransportCost_def (C : X → Measure Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    weakTransportCost C μ ν =
      ⨅ (κ : Kernel X Y) (_ : IsMarkovKernel κ) (_ : κ ∘ₘ μ = ν), ∫⁻ x, C x (κ x) ∂μ := by
  rfl

/-- Every feasible Markov kernel pushing $\mu$ to $\nu$ bounds `MeasureTheory.weakTransportCost`
from above. -/
theorem weakTransportCost_le_lintegral (κ : Kernel X Y) [IsMarkovKernel κ] (hκ : κ ∘ₘ μ = ν)
    (C : X → Measure Y → ℝ≥0∞) :
    weakTransportCost C μ ν ≤ ∫⁻ x, C x (κ x) ∂μ :=
  iInf_le_of_le κ <| iInf_le_of_le ‹_› <| iInf_le _ hκ

/-- A lower bound valid for every Markov kernel pushing $\mu$ to $\nu$ bounds
`MeasureTheory.weakTransportCost` from below. -/
theorem le_weakTransportCost
    (h : ∀ (κ : Kernel X Y), IsMarkovKernel κ → κ ∘ₘ μ = ν → a ≤ ∫⁻ x, C x (κ x) ∂μ) :
    a ≤ weakTransportCost C μ ν :=
  le_iInf fun κ ↦ le_iInf fun hM ↦ le_iInf fun hκ ↦ h κ hM hκ

/-- `MeasureTheory.weakTransportCost` lies strictly below a threshold $a$ if and only if some
feasible Markov kernel has cost strictly below $a$. -/
theorem weakTransportCost_lt_iff :
    weakTransportCost C μ ν < a ↔
      ∃ (κ : Kernel X Y), IsMarkovKernel κ ∧ κ ∘ₘ μ = ν ∧ ∫⁻ x, C x (κ x) ∂μ < a := by
  simp only [weakTransportCost_def, iInf_lt_iff, exists_prop]

/-- When no Markov kernel pushes $\mu$ to $\nu$, `MeasureTheory.weakTransportCost` equals $\infty$.
-/
theorem weakTransportCost_eq_top_of_not_exists_isMarkovKernel
    (h : ¬ ∃ (κ : Kernel X Y), IsMarkovKernel κ ∧ κ ∘ₘ μ = ν) (C : X → Measure Y → ℝ≥0∞) :
    weakTransportCost C μ ν = ∞ :=
  eq_top_iff.2 <| le_weakTransportCost fun κ hM hκ ↦ absurd ⟨κ, hM, hκ⟩ h

/-- Finite `MeasureTheory.weakTransportCost` guarantees the existence of a Markov kernel pushing
$\mu$ to $\nu$. -/
theorem exists_isMarkovKernel_of_weakTransportCost_ne_top (h : weakTransportCost C μ ν ≠ ∞) :
    ∃ (κ : Kernel X Y), IsMarkovKernel κ ∧ κ ∘ₘ μ = ν := by
  obtain ⟨κ, hM, hκ, -⟩ := weakTransportCost_lt_iff.1 h.lt_top
  exact ⟨κ, hM, hκ⟩

end WeakTransportDefs

section WeakCTransform

variable {X Y : Type*} [MeasurableSpace Y] {C : X → Measure Y → ℝ≥0∞}

/-- The weak $C$-transform $\psi^C : X \to [-\infty, +\infty]$ of a real potential
$\psi : Y \to \mathbb{R}$, taking at $x \in X$ the infimum of
$(C(x, p) : \overline{\mathbb{R}}) - \int_Y \psi \, dp$ over all probability measures $p$ on $Y$
for which $\psi$ is integrable. -/
def weakCTransform (C : X → Measure Y → ℝ≥0∞) (ψ : Y → ℝ) (x : X) : EReal :=
  ⨅ (p : Measure Y) (_ : IsProbabilityMeasure p) (_ : Integrable ψ p),
    (C x p : EReal) - (↑(∫ y, ψ y ∂p) : EReal)

/-- Function-level defining formula for `MeasureTheory.weakCTransform`. -/
theorem weakCTransform_def (C : X → Measure Y → ℝ≥0∞) (ψ : Y → ℝ) :
    weakCTransform C ψ = fun x ↦
      ⨅ (p : Measure Y) (_ : IsProbabilityMeasure p) (_ : Integrable ψ p),
        (C x p : EReal) - (↑(∫ y, ψ y ∂p) : EReal) := by
  rfl

/-- Pointwise defining infimum for `MeasureTheory.weakCTransform`. -/
theorem weakCTransform_apply (C : X → Measure Y → ℝ≥0∞) (ψ : Y → ℝ) (x : X) :
    weakCTransform C ψ x =
      ⨅ (p : Measure Y) (_ : IsProbabilityMeasure p) (_ : Integrable ψ p),
        (C x p : EReal) - (↑(∫ y, ψ y ∂p) : EReal) := by
  rfl

/-- Every probability measure $p$ on $Y$ with $\psi \in L^1(p)$ bounds
`MeasureTheory.weakCTransform` from above at $x$. -/
theorem weakCTransform_le (C : X → Measure Y → ℝ≥0∞) {ψ : Y → ℝ} (x : X) (p : Measure Y)
    [IsProbabilityMeasure p] (hψ : Integrable ψ p) :
    weakCTransform C ψ x ≤ (C x p : EReal) - (↑(∫ y, ψ y ∂p) : EReal) :=
  iInf_le_of_le p <| iInf_le_of_le ‹_› <| iInf_le _ hψ

/-- Universal lower-bound characterization of `MeasureTheory.weakCTransform` in
$\overline{\mathbb{R}}$. -/
theorem le_weakCTransform_iff {ψ : Y → ℝ} {x : X} {b : EReal} :
    b ≤ weakCTransform C ψ x ↔
      ∀ (p : Measure Y), IsProbabilityMeasure p → Integrable ψ p →
        b ≤ (C x p : EReal) - (↑(∫ y, ψ y ∂p) : EReal) := by
  simp only [weakCTransform_apply, le_iInf_iff]

private lemma coe_le_ereal_sub_iff (r₁ r₂ : ℝ) (c : ℝ≥0∞) :
    (r₁ : EReal) ≤ (c : EReal) - (r₂ : EReal) ↔ ENNReal.ofReal (r₁ + r₂) ≤ c := by
  cases c with
  | top => simp
  | coe q =>
    change (r₁ : EReal) ≤ ((q : ℝ) : EReal) - (r₂ : EReal) ↔ ENNReal.ofReal (r₁ + r₂) ≤ (q : ℝ≥0∞)
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, ENNReal.ofReal_le_iff_le_toReal (by simp),
      ENNReal.coe_toReal]
    exact le_sub_iff_add_le

/-- Pointwise dual admissibility equivalence: a real value $r \in \mathbb{R}$ (such as $\varphi(x)$)
lies at or below $\psi^C(x)$ in $\overline{\mathbb{R}}$ if and only if
$(r + \int_Y \psi \, dp)_+ \le C(x, p)$ for every probability measure $p$ on $Y$ with
$\psi \in L^1(p)$. -/
theorem coe_le_weakCTransform_iff {ψ : Y → ℝ} {x : X} {r : ℝ} :
    (r : EReal) ≤ weakCTransform C ψ x ↔
      ∀ (p : Measure Y), IsProbabilityMeasure p → Integrable ψ p →
        ENNReal.ofReal (r + ∫ y, ψ y ∂p) ≤ C x p := by
  rw [le_weakCTransform_iff]
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact coe_le_ereal_sub_iff r (∫ y, ψ y ∂p) (C x p)

/-- Global dual admissibility equivalence for a real potential pair $(\varphi, \psi)$ against a
weak cost $C$. -/
theorem forall_coe_le_weakCTransform_iff {φ : X → ℝ} {ψ : Y → ℝ} :
    (∀ x, (φ x : EReal) ≤ weakCTransform C ψ x) ↔
      ∀ (x : X) (p : Measure Y), IsProbabilityMeasure p → Integrable ψ p →
        ENNReal.ofReal (φ x + ∫ y, ψ y ∂p) ≤ C x p :=
  forall_congr' fun _ ↦ coe_le_weakCTransform_iff

end WeakCTransform

section WeakTransportBasic

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {C C' : X → Measure Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y}

/-! ### Elementary properties, deterministic Monge kernels, and point-mass evaluation -/

/-- Pointwise dominance between weak cost functionals preserves
`MeasureTheory.weakTransportCost`. -/
@[gcongr]
theorem weakTransportCost_mono (h : ∀ x p, C x p ≤ C' x p) :
    weakTransportCost C μ ν ≤ weakTransportCost C' μ ν :=
  le_weakTransportCost fun κ hM hκ ↦ by
    let _ := hM
    exact (weakTransportCost_le_lintegral κ hκ C).trans (lintegral_mono fun x ↦ h x (κ x))

/-- Mass conservation necessity: if $\mu(X) \ne \nu(Y)$, no Markov kernel can push $\mu$ to $\nu$,
so `MeasureTheory.weakTransportCost` equals $\infty$. -/
theorem weakTransportCost_eq_top_of_measure_univ_ne (h : μ Set.univ ≠ ν Set.univ)
    (C : X → Measure Y → ℝ≥0∞) :
    weakTransportCost C μ ν = ∞ := by
  refine weakTransportCost_eq_top_of_not_exists_isMarkovKernel ?_ C
  rintro ⟨κ, hM, hκ⟩
  let _ := hM
  apply h
  rw [← hκ, Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
  simp

/-- Deterministic Monge upper bound: for any measurable map $T : X \to Y$, the deterministic Dirac
kernel $x \mapsto \delta_{T(x)}$ pushes $\mu$ to $T_\# \mu$ and bounds
$\mathcal{V}_C(\mu, T_\# \mu)$ by $\int_X C(x, \delta_{T(x)}) \, d\mu(x)$. -/
theorem weakTransportCost_map_le_lintegral_dirac {T : X → Y} (hT : Measurable T)
    (C : X → Measure Y → ℝ≥0∞) (μ : Measure X) :
    weakTransportCost C μ (μ.map T) ≤ ∫⁻ x, C x (Measure.dirac (T x)) ∂μ := by
  have hcomp : Kernel.deterministic T hT ∘ₘ μ = μ.map T :=
    Measure.deterministic_comp_eq_map hT
  simpa only [Kernel.deterministic_apply] using
    weakTransportCost_le_lintegral (Kernel.deterministic T hT) hcomp C

/-- Diagonal vanishing: if $C(x, \delta_x) = 0$ for $\mu$-almost every $x \in X$, then
$\mathcal{V}_C(\mu, \mu) = 0$. -/
theorem weakTransportCost_self_eq_zero {C : X → Measure X → ℝ≥0∞} {μ : Measure X}
    (hC : ∀ᵐ x ∂μ, C x (Measure.dirac x) = 0) :
    weakTransportCost C μ μ = 0 := by
  refine nonpos_iff_eq_zero.1 ?_
  calc
    weakTransportCost C μ μ
      = weakTransportCost C μ (μ.map id) := by rw [Measure.map_id]
    _ ≤ ∫⁻ x, C x (Measure.dirac x) ∂μ := weakTransportCost_map_le_lintegral_dirac measurable_id C μ
    _ = 0 := lintegral_eq_zero_of_ae_eq_zero hC

/-- Dirac source evaluation: when singletons in $X$ are measurable and $\nu$ is a probability
measure on $Y$, the weak transport cost from $\delta_{x_0}$ to $\nu$ equals $C(x_0, \nu)$. -/
@[simp, grind =]
theorem weakTransportCost_dirac_left [MeasurableSingletonClass X] [IsProbabilityMeasure ν]
    (C : X → Measure Y → ℝ≥0∞) (x₀ : X) :
    weakTransportCost C (Measure.dirac x₀) ν = C x₀ ν := by
  refine le_antisymm ?_ (le_weakTransportCost fun κ hM hκ ↦ ?_)
  · have hconst : Kernel.const X ν ∘ₘ Measure.dirac x₀ = ν := by
      ext s hs
      rw [Measure.bind_apply hs (Kernel.const X ν).aemeasurable, lintegral_dirac,
        Kernel.const_apply]
    simpa only [lintegral_dirac, Kernel.const_apply] using
      weakTransportCost_le_lintegral (Kernel.const X ν) hconst C
  · let _ := hM
    have hκx : κ x₀ = ν := by
      ext s hs
      rw [← hκ, Measure.bind_apply hs κ.aemeasurable, lintegral_dirac]
    rw [lintegral_dirac, hκx]

end WeakTransportBasic

/-! ### Standard Borel disintegration equivalence and classical Kantorovich recovery -/

section DisintegrationAndKantorovich

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- Standard Borel coupling representation: when $Y$ is a nonempty standard Borel space and $\mu$ is
a finite measure on $X$, `MeasureTheory.weakTransportCost` equals the infimum of
$\int_X C(x, \kappa_\pi(x)) \, d\mu(x)$ over couplings $\pi \in \Pi(\mu, \nu)$ via Mathlib's
regular conditional probability kernel `π.condKernel`. -/
theorem weakTransportCost_eq_iInf_isCoupling [StandardBorelSpace Y] [Nonempty Y]
    [IsFiniteMeasure μ] (C : X → Measure Y → ℝ≥0∞) (ν : Measure Y) :
    weakTransportCost C μ ν =
      ⨅ (π : Measure (X × Y)) (hπ : TauCeti.IsCoupling π μ ν),
        ∫⁻ x, C x (@Measure.condKernel _ _ _ _ _ _ π hπ.isFiniteMeasure x) ∂μ := by
  refine le_antisymm (le_iInf fun π ↦ le_iInf fun hπ ↦ ?_)
    (le_weakTransportCost fun κ hM hκ ↦ ?_)
  · let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
    exact weakTransportCost_le_lintegral π.condKernel hπ.condKernel_comp C
  · let _ := hM
    have hπ : TauCeti.IsCoupling (μ ⊗ₘ κ) μ ν := (TauCeti.isCoupling_compProd_iff μ κ).2 hκ
    have hae : κ =ᵐ[μ] (μ ⊗ₘ κ).condKernel := (hπ.ae_eq_condKernel_iff_compProd_eq κ).2 rfl
    have hint : ∫⁻ x, C x ((μ ⊗ₘ κ).condKernel x) ∂μ = ∫⁻ x, C x (κ x) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    exact (iInf_le_of_le (μ ⊗ₘ κ) <| iInf_le _ hπ).trans_eq hint

/-- Linear weak costs dominate classical Kantorovich transport costs: for any product-measurable
cost $c : X \times Y \to [0, \infty]$ and $s$-finite source measure $\mu$,
$\mathcal{T}_c(\mu, \nu) \le \mathcal{V}_{C_c}(\mu, \nu)$ where $C_c(x, p) = \int_Y c(x, y) \, dp$.
-/
theorem transportCost_le_weakTransportCost_linear [SFinite μ] {c : X × Y → ℝ≥0∞}
    (hc : Measurable c) (ν : Measure Y) :
    TauCeti.transportCost c μ ν ≤ weakTransportCost (fun x p ↦ ∫⁻ y, c (x, y) ∂p) μ ν := by
  refine le_weakTransportCost fun κ hM hκ ↦ ?_
  let _ := hM
  have hπ : TauCeti.IsCoupling (μ ⊗ₘ κ) μ ν := (TauCeti.isCoupling_compProd_iff μ κ).2 hκ
  exact (TauCeti.transportCost_le_lintegral hπ c).trans_eq (Measure.lintegral_compProd hc)

/-- Classical Kantorovich recovery: when $Y$ is a nonempty standard Borel space, $\mu$ is finite,
and $c : X \times Y \to [0, \infty]$ is product-measurable, the weak transport cost for the linear
functional $C_c(x, p) = \int_Y c(x, y) \, dp$ coincides with `TauCeti.transportCost`. -/
theorem weakTransportCost_linear_eq_transportCost [StandardBorelSpace Y] [Nonempty Y]
    [IsFiniteMeasure μ] {c : X × Y → ℝ≥0∞} (hc : Measurable c) (ν : Measure Y) :
    weakTransportCost (fun x p ↦ ∫⁻ y, c (x, y) ∂p) μ ν = TauCeti.transportCost c μ ν := by
  refine le_antisymm ?_ (transportCost_le_weakTransportCost_linear hc ν)
  rw [weakTransportCost_eq_iInf_isCoupling, TauCeti.transportCost_def]
  refine iInf_mono fun π ↦ iInf_mono fun hπ ↦ ?_
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  exact le_of_eq ((Measure.lintegral_compProd hc).symm.trans (by rw [hπ.compProd_condKernel]))

end DisintegrationAndKantorovich

/-! ### Weak Kantorovich duality inequality -/

section WeakDuality

private lemma integral_comp_measure {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {κ : Kernel X Y} {f : Y → F} (hf : Integrable f (κ ∘ₘ μ)) :
    Integrable (fun x ↦ ∫ y, f y ∂(κ x)) μ ∧
      ∫ x, (∫ y, f y ∂(κ x)) ∂μ = ∫ y, f y ∂(κ ∘ₘ μ) := by
  have hf' : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply]
  refine ⟨?_, ?_⟩
  · simpa using hf'.integral_comp
  · rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hf']
    simp

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {C : X → Measure Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y} {φ : X → ℝ} {ψ : Y → ℝ}

/-- Weak Kantorovich duality inequality (pointwise probability-integral form): on arbitrary
measurable spaces $(X, \Sigma_X)$ and $(Y, \Sigma_Y)$, if $\varphi \in L^1(\mu)$ and
$\psi \in L^1(\nu)$ satisfy $(\varphi(x) + \int_Y \psi \, dp)_+ \le C(x, p)$ for every $x \in X$ and
every probability measure $p$ on $Y$ with $\psi \in L^1(p)$, then
$(\int_X \varphi \, d\mu + \int_Y \psi \, d\nu)_+ \le \mathcal{V}_C(\mu, \nu)$. -/
theorem ofReal_add_integral_le_weakTransportCost
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν)
    (hadm : ∀ (x : X) (p : Measure Y), IsProbabilityMeasure p → Integrable ψ p →
      ENNReal.ofReal (φ x + ∫ y, ψ y ∂p) ≤ C x p) :
    ENNReal.ofReal (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) ≤ weakTransportCost C μ ν := by
  refine le_weakTransportCost fun κ hM hκ ↦ ?_
  let _ := hM
  have hψ' : Integrable ψ (κ ∘ₘ μ) := hκ.symm ▸ hψ
  obtain ⟨hψ_int, hψ_eq⟩ := integral_comp_measure hψ'
  have hψ_ae : ∀ᵐ x ∂μ, Integrable ψ (κ x) := Measure.ae_integrable_of_integrable_comp hψ'
  let u : X → ℝ := fun x ↦ φ x + ∫ y, ψ y ∂(κ x)
  have hu : Integrable u μ := hφ.add hψ_int
  have hu_pos : Integrable (fun x ↦ max (u x) 0) μ := hu.sup (integrable_zero _ _ μ)
  have hsum : ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν = ∫ x, u x ∂μ := by
    rw [← hκ, ← hψ_eq, ← integral_add hφ hψ_int]
  calc
    ENNReal.ofReal (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν)
      = ENNReal.ofReal (∫ x, u x ∂μ) := by rw [hsum]
    _ ≤ ENNReal.ofReal (∫ x, max (u x) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hu hu_pos fun x ↦ le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (u x) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hu_pos (Eventually.of_forall fun _ ↦ le_max_right _ _)
    _ = ∫⁻ x, ENNReal.ofReal (u x) ∂μ := by simp
    _ ≤ ∫⁻ x, C x (κ x) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hψ_ae] with x hx
        exact hadm x (κ x) inferInstance hx

/-- Weak Kantorovich duality inequality (weak $C$-transform form): if $\varphi \in L^1(\mu)$ and
$\psi \in L^1(\nu)$ satisfy $(\varphi(x) : \overline{\mathbb{R}}) \le \psi^C(x)$ for every
$x \in X$, then $(\int_X \varphi \, d\mu + \int_Y \psi \, d\nu)_+ \le \mathcal{V}_C(\mu, \nu)$. -/
theorem ofReal_add_integral_le_weakTransportCost_of_le_weakCTransform
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν)
    (hle : ∀ x, (φ x : EReal) ≤ weakCTransform C ψ x) :
    ENNReal.ofReal (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) ≤ weakTransportCost C μ ν :=
  ofReal_add_integral_le_weakTransportCost hφ hψ (forall_coe_le_weakCTransform_iff.1 hle)

end WeakDuality

/-! ### Guarded barycentric weak cost and centered Markov dilations -/

section BarycentricDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The totalized-integral-guarded barycentric weak cost $B_\theta(x, p)$, evaluating to
$\theta(x - \int_E y \, dp(y))$ when $\mathrm{id}_E \in L^1(p)$ and to $\infty$ when
$\mathrm{id}_E \notin L^1(p)$. -/
def barycentricWeakCost (θ : E → ℝ≥0∞) (x : E) (p : Measure E) : ℝ≥0∞ :=
  have := Classical.propDecidable (Integrable id p)
  if Integrable id p then θ (x - ∫ y, y ∂p) else ∞

/-- Defining conditional expression for `MeasureTheory.barycentricWeakCost`. -/
theorem barycentricWeakCost_def (θ : E → ℝ≥0∞) (x : E) (p : Measure E) :
    barycentricWeakCost θ x p =
      (have := Classical.propDecidable (Integrable id p)
       if Integrable id p then θ (x - ∫ y, y ∂p) else ∞) := by
  rfl

/-- Evaluation of `MeasureTheory.barycentricWeakCost` on a measure with integrable identity. -/
@[simp, grind =]
theorem barycentricWeakCost_of_integrable (θ : E → ℝ≥0∞) (x : E) {p : Measure E}
    (hp : Integrable id p) :
    barycentricWeakCost θ x p = θ (x - ∫ y, y ∂p) := by
  simp [barycentricWeakCost_def, hp]

/-- Evaluation of `MeasureTheory.barycentricWeakCost` on a measure whose identity map is not
integrable. -/
@[simp, grind =]
theorem barycentricWeakCost_of_not_integrable (θ : E → ℝ≥0∞) (x : E) {p : Measure E}
    (hp : ¬ Integrable id p) :
    barycentricWeakCost θ x p = ∞ := by
  simp [barycentricWeakCost_def, hp]

/-- A centered Markov dilation $(\eta, \delta) \in \mathcal{D}(\nu)$ of a target measure $\nu$ on a
real normed space $E$ consists of a probability measure $\eta$ on $E$ and a Markov kernel
$\delta : E \leadsto E$ pushing $\eta$ to $\nu$ whose fibers $\delta(z)$ have integrable identity
with Bochner barycenter $z$ for $\eta$-almost every $z \in E$. -/
structure IsCenteredMarkovDilation (η : Measure E) (δ : Kernel E E) (ν : Measure E) : Prop where
  /-- The intermediate measure $\eta$ is a probability measure. -/
  isProbabilityMeasure_left : IsProbabilityMeasure η
  /-- The dilation kernel $\delta$ is a Markov kernel. -/
  isMarkovKernel : IsMarkovKernel δ
  /-- Averaging $\delta$ against $\eta$ recovers $\nu$. -/
  comp_eq : δ ∘ₘ η = ν
  /-- Almost every fiber $\delta(z)$ has integrable identity with barycenter $z$. -/
  ae_barycenter : ∀ᵐ z ∂η, Integrable id (δ z) ∧ ∫ y, y ∂(δ z) = z

/-- Conjunction characterization of `MeasureTheory.IsCenteredMarkovDilation`. -/
@[simp, grind =]
theorem isCenteredMarkovDilation_iff {η : Measure E} {δ : Kernel E E} {ν : Measure E} :
    IsCenteredMarkovDilation η δ ν ↔
      IsProbabilityMeasure η ∧ IsMarkovKernel δ ∧ δ ∘ₘ η = ν ∧
        ∀ᵐ z ∂η, Integrable id (δ z) ∧ ∫ y, y ∂(δ z) = z :=
  ⟨fun h ↦ ⟨h.isProbabilityMeasure_left, h.isMarkovKernel, h.comp_eq, h.ae_barycenter⟩, fun ⟨h₁, h₂,
    h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Any target of a centered Markov dilation is automatically a probability measure. -/
theorem IsCenteredMarkovDilation.isProbabilityMeasure_right {η : Measure E} {δ : Kernel E E}
    {ν : Measure E} (h : IsCenteredMarkovDilation η δ ν) :
    IsProbabilityMeasure ν := by
  let _ := h.isProbabilityMeasure_left
  let _ := h.isMarkovKernel
  rw [← h.comp_eq]
  infer_instance

/-- Reflexivity of centered Markov dilations: on a complete normed space with measurable singletons,
the identity Markov kernel `Kernel.id` exhibits any probability measure as a centered Markov
dilation of itself. -/
theorem isCenteredMarkovDilation_id [CompleteSpace E] [MeasurableSingletonClass E]
    (ν : Measure E) [IsProbabilityMeasure ν] :
    IsCenteredMarkovDilation ν Kernel.id ν where
  isProbabilityMeasure_left := inferInstance
  isMarkovKernel := inferInstance
  comp_eq := by
    rw [Kernel.id, Measure.deterministic_comp_eq_map measurable_id, Measure.map_id]
  ae_barycenter := Eventually.of_forall fun z ↦ by
    rw [Kernel.id_apply]
    exact ⟨integrable_dirac (by simp), integral_dirac id z⟩

end BarycentricDefs

/-! ### Non-vacuity witnesses for centered Markov dilations on $\mathbb{R}$ -/

section DilationWitnesses

private def rademacherMeasure : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)

/-- The symmetric Rademacher distribution on `ℝ` is a probability measure. -/
private local instance instIsProbabilityMeasureRademacher :
    IsProbabilityMeasure rademacherMeasure := by
  refine ⟨?_⟩
  simp [rademacherMeasure, ENNReal.inv_two_add_inv_two]

private lemma integrable_id_rademacher : Integrable id rademacherMeasure := by
  refine Integrable.add_measure ?_ ?_
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

private lemma integral_id_rademacher : ∫ y, y ∂rademacherMeasure = 0 := by
  have h1 : Integrable id ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable id ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  change ∫ y, id y ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) = 0
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

/-- Non-trivial positive witness on $\mathbb{R}$: the constant Rademacher kernel dilates $\delta_0$
to $\frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$ while preserving barycenter $0$. -/
theorem exists_isCenteredMarkovDilation_real :
    ∃ (η ν : Measure ℝ) (δ : Kernel ℝ ℝ),
      η ≠ ν ∧ IsCenteredMarkovDilation η δ ν := by
  refine ⟨Measure.dirac (0 : ℝ), rademacherMeasure, Kernel.const ℝ rademacherMeasure, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun m : Measure ℝ ↦ m {(0 : ℝ)}) heq
    simp [rademacherMeasure] at h0
  · refine ⟨inferInstance, inferInstance, ?_, ?_⟩
    · ext s hs
      rw [Measure.bind_apply hs (Kernel.const ℝ rademacherMeasure).aemeasurable,
        lintegral_dirac, Kernel.const_apply]
    · have hz0 : ∀ᵐ z ∂Measure.dirac (0 : ℝ), z = 0 := ae_iff.2 (by simp)
      filter_upwards [hz0] with z hz
      subst hz
      simp only [Kernel.const_apply]
      exact ⟨integrable_id_rademacher, integral_id_rademacher⟩

/-- Non-degenerate negative witness on $\mathbb{R}$: pushing $\delta_0$ to $\delta_1$ via the
constant Markov kernel $\delta_1$ satisfies the probability, Markov, and marginal conditions, yet
fails `MeasureTheory.IsCenteredMarkovDilation` because the fiber barycenter shifts from $0$ to $1$.
-/
theorem exists_not_isCenteredMarkovDilation_real :
    ∃ (η ν : Measure ℝ) (δ : Kernel ℝ ℝ),
      IsProbabilityMeasure η ∧ IsMarkovKernel δ ∧ δ ∘ₘ η = ν ∧
        ¬ IsCenteredMarkovDilation η δ ν := by
  let η : Measure ℝ := Measure.dirac (0 : ℝ)
  let ν : Measure ℝ := Measure.dirac (1 : ℝ)
  let δ : Kernel ℝ ℝ := Kernel.const ℝ ν
  have hcomp : δ ∘ₘ η = ν := by
    ext s hs
    rw [Measure.bind_apply hs δ.aemeasurable, lintegral_dirac, Kernel.const_apply]
  refine ⟨η, ν, δ, inferInstance, inferInstance, hcomp, fun h ↦ ?_⟩
  have hz0 : ∀ᵐ z ∂η, z = 0 := ae_iff.2 (by simp [η])
  obtain ⟨z, rfl, -, hbary⟩ := (hz0.and h.ae_barycenter).exists
  have h1 : ∫ y, y ∂(δ 0) = (1 : ℝ) := by
    simp [δ, ν]
  linarith

end DilationWitnesses

/-! ### Conditional Jensen bound, Gozlan–Roberto–Samson–Tetali duality, and Hilbert variance -/

section GozlanMartingale

private lemma barycentricWeakCost_le_lintegral_of_convexOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {f : E → ℝ} (hf_cont : Continuous f)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ z, 0 ≤ f z) (x : E)
    {p : Measure E} [IsProbabilityMeasure p] (hp : Integrable id p) :
    barycentricWeakCost (fun z ↦ ENNReal.ofReal (f z)) x p ≤
      ∫⁻ y, ENNReal.ofReal (f (x - y)) ∂p := by
  rw [barycentricWeakCost_of_integrable _ x hp]
  by_cases htop : ∫⁻ y, ENNReal.ofReal (f (x - y)) ∂p = ∞
  · rw [htop]; exact le_top
  · let φ : E → E := fun y ↦ x - y
    have hp' : Integrable (fun y ↦ y) p := hp
    have hφ_int : Integrable φ p := (integrable_const x).sub hp'
    have h_fφ_meas : Measurable (f ∘ φ) :=
      (hf_cont.comp (continuous_const.sub continuous_id)).measurable
    have h_fφ_int : Integrable (f ∘ φ) p := by
      refine ⟨h_fφ_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun y ↦ ‖(f ∘ φ) y‖ₑ) = fun y ↦ ENNReal.ofReal (f (x - y)) := by
        ext y; exact Real.eNorm_eq_ofReal (hf_nonneg (x - y))
      rw [heq]
      exact Ne.lt_top htop
    have h_int_φ : ∫ y, φ y ∂p = x - ∫ y, y ∂p := by
      change ∫ y, (x - y) ∂p = x - ∫ y, y ∂p
      rw [integral_sub (integrable_const x) hp', integral_const, probReal_univ, one_smul]
    have hjensen : f (∫ y, φ y ∂p) ≤ ∫ y, (f ∘ φ) y ∂p :=
      hf_conv.map_integral_le hf_cont.continuousOn isClosed_univ
        (Eventually.of_forall fun _ ↦ Set.mem_univ _) hφ_int h_fφ_int
    rw [h_int_φ] at hjensen
    calc
      ENNReal.ofReal (f (x - ∫ y, y ∂p))
        ≤ ENNReal.ofReal (∫ y, (f ∘ φ) y ∂p) := ENNReal.ofReal_le_ofReal hjensen
      _ = ∫⁻ y, ENNReal.ofReal (f (x - y)) ∂p :=
        ofReal_integral_eq_lintegral_ofReal h_fφ_int
          (Eventually.of_forall fun y ↦ hf_nonneg (x - y))

section BanachSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Conditional Jensen comparison with classical Kantorovich transport: on a separable real Banach
space $E$, for any continuous, convex, nonnegative function $f : E \to \mathbb{R}$ with
$\theta(z) = (f(z))_+$, finite source measure $\mu$, and target measure $\nu$ with
$\mathrm{id}_E \in L^1(\nu)$,
$\mathcal{V}_{B_\theta}(\mu, \nu) \le \mathcal{T}_{(x, y) \mapsto \theta(x - y)}(\mu, \nu)$. -/
theorem weakTransportCost_barycentricWeakCost_le_transportCost
    {f : E → ℝ} (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_nonneg : ∀ z, 0 ≤ f z) {μ ν : Measure E} [IsFiniteMeasure μ] (hν : Integrable id ν) :
    weakTransportCost (barycentricWeakCost (fun z ↦ ENNReal.ofReal (f z))) μ ν ≤
      TauCeti.transportCost (fun q : E × E ↦ ENNReal.ofReal (f (q.1 - q.2))) μ ν := by
  refine TauCeti.le_transportCost fun π hπ ↦ ?_
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hκ_comp : π.condKernel ∘ₘ μ = ν := hπ.condKernel_comp
  have hν' : Integrable id (π.condKernel ∘ₘ μ) := hκ_comp.symm ▸ hν
  have hκ_int_ae : ∀ᵐ x ∂μ, Integrable id (π.condKernel x) :=
    Measure.ae_integrable_of_integrable_comp hν'
  have hcost_meas : Measurable (fun q : E × E ↦ ENNReal.ofReal (f (q.1 - q.2))) :=
    (hf_cont.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
  calc
    weakTransportCost (barycentricWeakCost (fun z ↦ ENNReal.ofReal (f z))) μ ν
      ≤ ∫⁻ x, barycentricWeakCost (fun z ↦ ENNReal.ofReal (f z)) x (π.condKernel x) ∂μ :=
        weakTransportCost_le_lintegral π.condKernel hκ_comp _
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f (x - y)) ∂(π.condKernel x) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hκ_int_ae] with x hx
        exact barycentricWeakCost_le_lintegral_of_convexOn hf_cont hf_conv hf_nonneg x hx
    _ = ∫⁻ q, ENNReal.ofReal (f (q.1 - q.2)) ∂(μ ⊗ₘ π.condKernel) :=
        (Measure.lintegral_compProd hcost_meas).symm
    _ = ∫⁻ q, ENNReal.ofReal (f (q.1 - q.2)) ∂π := by rw [hπ.compProd_condKernel]

private lemma exists_dilation_of_isMarkovKernel
    {μ ν : Measure E} [IsProbabilityMeasure μ] (hν : Integrable id ν)
    (κ : Kernel E E) [IsMarkovKernel κ] (hκ : κ ∘ₘ μ = ν) (θ : E → ℝ≥0∞) :
    ∃ (η : Measure E) (δ : Kernel E E), IsCenteredMarkovDilation η δ ν ∧
      TauCeti.transportCost (fun q : E × E ↦ θ (q.1 - q.2)) μ η ≤
        ∫⁻ x, barycentricWeakCost θ x (κ x) ∂μ := by
  let T : E → E := fun x ↦ ∫ y, y ∂(κ x)
  have hT_meas : Measurable T := (measurable_id.stronglyMeasurable.integral_kernel).measurable
  let η : Measure E := μ.map T
  let _ : IsProbabilityMeasure η :=
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_comp : Integrable id (κ ∘ₘ μ) := hκ.symm ▸ hν
  have hκ_int_ae : ∀ᵐ x ∂μ, Integrable id (κ x) := Measure.ae_integrable_of_integrable_comp hν_comp
  have hT_int : Integrable T μ := (integral_comp_measure hν_comp).1
  have hη_int : Integrable id η :=
    (integrable_map_measure measurable_id.stronglyMeasurable.aestronglyMeasurable
      hT_meas.aemeasurable).2 hT_int
  let Φ : E × E → E × E := fun q ↦ (T q.1, q.2)
  have hΦ_meas : Measurable Φ := (hT_meas.comp measurable_fst).prodMk measurable_snd
  let γ : Measure (E × E) := (μ ⊗ₘ κ).map Φ
  let _ : IsProbabilityMeasure γ :=
    ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hγ_coup : TauCeti.IsCoupling γ η ν := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hΦ_meas]
      change (μ ⊗ₘ κ).map (T ∘ Prod.fst) = μ.map T
      rw [← Measure.map_map hT_meas measurable_fst]
      exact congrArg (fun m : Measure E ↦ m.map T) (Measure.fst_compProd μ κ)
    · rw [Measure.snd, Measure.map_map measurable_snd hΦ_meas]
      change (μ ⊗ₘ κ).snd = ν
      rw [Measure.snd_compProd, hκ]
  let δ : Kernel E E := γ.condKernel
  have hδ_comp : δ ∘ₘ η = ν := hγ_coup.condKernel_comp
  have hγ_disint : η ⊗ₘ δ = γ := hγ_coup.compProd_condKernel
  have hν_δ : Integrable id (δ ∘ₘ η) := hδ_comp.symm ▸ hν
  have hδ_int_ae : ∀ᵐ z ∂η, Integrable id (δ z) := Measure.ae_integrable_of_integrable_comp hν_δ
  have hmδ_int : Integrable (fun z ↦ ∫ y, y ∂(δ z)) η := (integral_comp_measure hν_δ).1
  have hsnd_εδ : Integrable Prod.snd (η ⊗ₘ δ) :=
    (Measure.integrable_compProd_snd_iff hν_δ.aestronglyMeasurable).2 hν_δ
  have hsnd_μκ : Integrable Prod.snd (μ ⊗ₘ κ) :=
    (Measure.integrable_compProd_snd_iff hν_comp.aestronglyMeasurable).2 hν_comp
  have hmδ_ae : (fun z ↦ ∫ y, y ∂(δ z)) =ᵐ[η] id := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ ↦ hmδ_int.integrableOn) (fun s _ _ ↦ hη_int.integrableOn) fun B hB _ ↦ ?_
    have h1 : ∫ z in B, (∫ y, y ∂(δ z)) ∂η = ∫ q in B ×ˢ Set.univ, q.2 ∂γ := by
      rw [← hγ_disint, Measure.setIntegral_compProd hB MeasurableSet.univ hsnd_εδ.integrableOn]
      simp
    have h2 : ∫ q in B ×ˢ Set.univ, q.2 ∂γ = ∫ q in (T ⁻¹' B) ×ˢ Set.univ, q.2 ∂(μ ⊗ₘ κ) := by
      have hpre : Φ ⁻¹' (B ×ˢ Set.univ) = (T ⁻¹' B) ×ˢ Set.univ := by ext ⟨x, y⟩; simp [Φ]
      rw [← hpre]
      exact setIntegral_map (hB.prod MeasurableSet.univ)
        measurable_snd.stronglyMeasurable.aestronglyMeasurable hΦ_meas.aemeasurable
    have h3 : ∫ q in (T ⁻¹' B) ×ˢ Set.univ, q.2 ∂(μ ⊗ₘ κ) = ∫ x in T ⁻¹' B, T x ∂μ := by
      rw [Measure.setIntegral_compProd (hT_meas hB) MeasurableSet.univ hsnd_μκ.integrableOn]
      simp [T]
    have h4 : ∫ z in B, z ∂η = ∫ x in T ⁻¹' B, T x ∂μ :=
      setIntegral_map hB measurable_id.stronglyMeasurable.aestronglyMeasurable hT_meas.aemeasurable
    exact h1.trans (h2.trans (h3.trans h4.symm))
  refine ⟨η, δ, ⟨inferInstance, inferInstance, hδ_comp, ?_⟩, ?_⟩
  · filter_upwards [hδ_int_ae, hmδ_ae] with z hz₁ hz₂ using ⟨hz₁, hz₂⟩
  · have hlaw : HasLaw T η μ := { aemeasurable := hT_meas.aemeasurable, map_eq := rfl }
    refine (TauCeti.transportCost_le_lintegral_of_hasLaw hlaw _).trans (le_of_eq ?_)
    refine lintegral_congr_ae ?_
    filter_upwards [hκ_int_ae] with x hx
    rw [barycentricWeakCost_of_integrable _ x hx]

/-- Gozlan–Roberto–Samson–Tetali barycentric projection theorem: on a separable real Banach space
$E$, for any Borel probability measure $\mu$, Borel measure $\nu$ with $\mathrm{id}_E \in L^1(\nu)$
(in particular any Borel probability measure $\nu$ with finite first moment), and continuous,
convex, nonnegative $f : E \to \mathbb{R}$ with $\theta(z) = (f(z))_+$, the barycentric weak
transport cost equals the infimum of classical transport costs $\mathcal{T}_{(x, z) \mapsto
\theta(x - z)}(\mu, \eta)$ over centered Markov dilations $(\eta, \delta) \in \mathcal{D}(\nu)$. -/
theorem weakTransportCost_barycentricWeakCost_eq_iInf_dilation
    {f : E → ℝ} (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_nonneg : ∀ z, 0 ≤ f z) {μ ν : Measure E} [IsProbabilityMeasure μ] (hν : Integrable id ν) :
    weakTransportCost (barycentricWeakCost (fun z ↦ ENNReal.ofReal (f z))) μ ν =
      ⨅ (η : Measure E) (δ : Kernel E E) (_ : IsCenteredMarkovDilation η δ ν),
        TauCeti.transportCost (fun q : E × E ↦ ENNReal.ofReal (f (q.1 - q.2))) μ η := by
  let θ : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f z)
  refine le_antisymm ?_ (le_weakTransportCost fun κ hM hκ ↦ ?_)
  · refine le_iInf fun η ↦ le_iInf fun δ ↦ le_iInf fun hδ ↦ ?_
    let _ := hδ.isProbabilityMeasure_left
    let _ := hδ.isMarkovKernel
    refine TauCeti.le_transportCost fun π₁ hπ₁ ↦ ?_
    let _ : IsFiniteMeasure π₁ := hπ₁.isFiniteMeasure
    let κ₁ : Kernel E E := π₁.condKernel
    have hκ₁_comp : κ₁ ∘ₘ μ = η := hπ₁.condKernel_comp
    let κ : Kernel E E := δ ∘ₖ κ₁
    have hκ_comp : κ ∘ₘ μ = ν := by
      rw [← Measure.comp_assoc, hκ₁_comp, hδ.comp_eq]
    have hν_δ : Integrable id (δ ∘ₘ η) := hδ.comp_eq.symm ▸ hν
    have hmδ_int : Integrable (fun z ↦ ∫ y, y ∂(δ z)) η := (integral_comp_measure hν_δ).1
    have hη_int : Integrable id η :=
      hmδ_int.congr (hδ.ae_barycenter.mono fun _ hz ↦ hz.2)
    have hκ₁_int_ae : ∀ᵐ x ∂μ, Integrable id (κ₁ x) :=
      Measure.ae_integrable_of_integrable_comp (hκ₁_comp.symm ▸ hη_int)
    have hκ_int_ae : ∀ᵐ x ∂μ, Integrable id (κ x) :=
      Measure.ae_integrable_of_integrable_comp (hκ_comp.symm ▸ hν)
    have hδ_bary_κ₁ : ∀ᵐ x ∂μ, ∀ᵐ z ∂(κ₁ x), ∫ y, y ∂(δ z) = z :=
      Measure.ae_ae_of_ae_comp (hκ₁_comp.symm ▸ (hδ.ae_barycenter.mono fun _ hz ↦ hz.2))
    have hcost_meas : Measurable (fun q : E × E ↦ θ (q.1 - q.2)) :=
      (hf_cont.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
    calc
      weakTransportCost (barycentricWeakCost θ) μ ν
        ≤ ∫⁻ x, barycentricWeakCost θ x (κ x) ∂μ := weakTransportCost_le_lintegral κ hκ_comp _
      _ = ∫⁻ x, barycentricWeakCost θ x (κ₁ x) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hκ_int_ae, hκ₁_int_ae, hδ_bary_κ₁] with x hx_κ hx_κ₁ hx_bary
          rw [barycentricWeakCost_of_integrable _ x hx_κ,
            barycentricWeakCost_of_integrable _ x hx_κ₁]
          have hbary_eq : ∫ y, y ∂(κ x) = ∫ z, z ∂(κ₁ x) := by
            change ∫ y, id y ∂((δ ∘ₖ κ₁) x) = ∫ z, z ∂(κ₁ x)
            rw [Kernel.integral_comp hx_κ]
            exact integral_congr_ae hx_bary
          rw [hbary_eq]
      _ ≤ ∫⁻ x, ∫⁻ z, θ (x - z) ∂(κ₁ x) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hκ₁_int_ae] with x hx_κ₁
          exact barycentricWeakCost_le_lintegral_of_convexOn hf_cont hf_conv hf_nonneg x hx_κ₁
      _ = ∫⁻ q, θ (q.1 - q.2) ∂(μ ⊗ₘ κ₁) := (Measure.lintegral_compProd hcost_meas).symm
      _ = ∫⁻ q, θ (q.1 - q.2) ∂π₁ := by rw [hπ₁.compProd_condKernel]
  · let _ := hM
    obtain ⟨η, δ, hδ, hle⟩ := exists_dilation_of_isMarkovKernel hν κ hκ θ
    exact (iInf_le_of_le η <| iInf_le_of_le δ <| iInf_le _ hδ).trans hle

/-- Unpacked iterated-infimum form of the Gozlan–Roberto–Samson–Tetali barycentric projection
theorem, quantifying directly over probability measures $\eta$ and Markov kernels $\delta$ with
$\delta \circ \eta = \nu$ and $\eta$-almost everywhere centered barycenter. -/
theorem weakTransportCost_barycentricWeakCost_eq_iInf_isMarkovKernel
    {f : E → ℝ} (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_nonneg : ∀ z, 0 ≤ f z) {μ ν : Measure E} [IsProbabilityMeasure μ] (hν : Integrable id ν) :
    weakTransportCost (barycentricWeakCost (fun z ↦ ENNReal.ofReal (f z))) μ ν =
      ⨅ (η : Measure E) (_ : IsProbabilityMeasure η) (δ : Kernel E E) (_ : IsMarkovKernel δ)
        (_ : δ ∘ₘ η = ν) (_ : ∀ᵐ z ∂η, Integrable id (δ z) ∧ ∫ y, y ∂(δ z) = z),
        TauCeti.transportCost (fun q : E × E ↦ ENNReal.ofReal (f (q.1 - q.2))) μ η := by
  rw [weakTransportCost_barycentricWeakCost_eq_iInf_dilation hf_cont hf_conv hf_nonneg hν]
  refine le_antisymm
    (le_iInf fun η ↦ le_iInf fun hη ↦ le_iInf fun δ ↦ le_iInf fun hδ ↦
      le_iInf fun hcomp ↦ le_iInf fun hbary ↦
        iInf_le_of_le η <| iInf_le_of_le δ <| iInf_le _ ⟨hη, hδ, hcomp, hbary⟩)
    (le_iInf fun η ↦ le_iInf fun δ ↦ le_iInf fun h ↦
      iInf_le_of_le η <| iInf_le_of_le h.isProbabilityMeasure_left <| iInf_le_of_le δ <|
        iInf_le_of_le h.isMarkovKernel <| iInf_le_of_le h.comp_eq <| iInf_le _ h.ae_barycenter)

end BanachSpace

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

/-- Conditional variance decomposition on separable real Hilbert spaces: for Borel probability
measures $\mu, \nu$ on $H$ with finite second moments ($\mathrm{id}_H \in L^2(\mu)$ and
$\mathrm{id}_H \in L^2(\nu)$) and any Markov kernel $\kappa : H \leadsto H$ with
$\kappa \circ \mu = \nu$, the quadratic coupling integral splits orthogonally into the squared
barycenter transport error and the expected conditional variance. -/
theorem integral_norm_sub_sq_compProd_eq
    {μ ν : Measure H} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    (κ : Kernel H H) [IsMarkovKernel κ] (hκ : κ ∘ₘ μ = ν) :
    ∫ q, ‖q.1 - q.2‖ ^ 2 ∂(μ ⊗ₘ κ) =
      ∫ x, ‖x - ∫ y, y ∂(κ x)‖ ^ 2 ∂μ + ∫ x, (∫ y, ‖y - ∫ w, w ∂(κ x)‖ ^ 2 ∂(κ x)) ∂μ := by
  let m : H → H := fun x ↦ ∫ y, y ∂(κ x)
  have hm_sm : StronglyMeasurable m := measurable_id.stronglyMeasurable.integral_kernel
  have hfst_L2 : MemLp Prod.fst 2 (μ ⊗ₘ κ) := by
    have hμ' : MemLp id 2 ((μ ⊗ₘ κ).map Prod.fst) := by
      rwa [← Measure.fst, Measure.fst_compProd]
    exact (memLp_map_measure_iff measurable_id.stronglyMeasurable.aestronglyMeasurable
      measurable_fst.aemeasurable).1 hμ'
  have hsnd_L2 : MemLp Prod.snd 2 (μ ⊗ₘ κ) := by
    have hν' : MemLp id 2 ((μ ⊗ₘ κ).map Prod.snd) := by
      rwa [← Measure.snd, Measure.snd_compProd, hκ]
    exact (memLp_map_measure_iff measurable_id.stronglyMeasurable.aestronglyMeasurable
      measurable_snd.aemeasurable).1 hν'
  have hdiff_sq : Integrable (fun q : H × H ↦ ‖q.1 - q.2‖ ^ 2) (μ ⊗ₘ κ) :=
    (hfst_L2.sub hsnd_L2).integrable_norm_pow (by norm_num)
  have hsnd_sq : Integrable (fun q : H × H ↦ ‖q.2‖ ^ 2) (μ ⊗ₘ κ) :=
    hsnd_L2.integrable_norm_pow (by norm_num)
  have hsnd_sq_dis := (Measure.integrable_compProd_iff hsnd_sq.aestronglyMeasurable).1 hsnd_sq
  have hν_int : Integrable id (κ ∘ₘ μ) := hκ.symm ▸ (hν.integrable one_le_two)
  have hκ_int_ae : ∀ᵐ x ∂μ, Integrable id (κ x) := Measure.ae_integrable_of_integrable_comp hν_int
  have hm_sq_int : Integrable (fun x ↦ ‖m x‖ ^ 2) μ := by
    refine hsnd_sq_dis.2.mono' (hm_sm.measurable.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hsnd_sq_dis.1, hκ_int_ae] with x hx_sq hx_int
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h_norm_int : Integrable (fun y ↦ ‖y‖) (κ x) := hx_int.norm
    have h1 : ‖m x‖ ^ 2 ≤ (∫ y, ‖y‖ ∂(κ x)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
    have h2 : (∫ y, ‖y‖ ∂(κ x)) ^ 2 ≤ ∫ y, ‖y‖ ^ 2 ∂(κ x) :=
      (Even.convexOn_pow (by decide : Even 2)).map_integral_le
        (continuous_pow 2).continuousOn isClosed_univ
        (Eventually.of_forall fun _ ↦ Set.mem_univ _) h_norm_int hx_sq
    have h3 : ∫ y, ‖y‖ ^ 2 ∂(κ x) = ∫ y, ‖‖(x, y).2‖ ^ 2‖ ∂(κ x) := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp [Real.norm_of_nonneg (sq_nonneg _)]
    exact (h1.trans h2).trans_eq h3
  have hm_L2 : MemLp m 2 μ :=
    (memLp_two_iff_integrable_sq_norm hm_sm.aestronglyMeasurable).2 hm_sq_int
  have hterm1_int : Integrable (fun x ↦ ‖x - m x‖ ^ 2) μ :=
    (hμ.sub hm_L2).integrable_norm_pow (by norm_num)
  have h_pyth_ae : ∀ᵐ x ∂μ, ∫ y, ‖x - y‖ ^ 2 ∂(κ x) =
      ‖x - m x‖ ^ 2 + ∫ y, ‖y - m x‖ ^ 2 ∂(κ x) := by
    filter_upwards [hsnd_sq_dis.1, hκ_int_ae] with x hx_sq hx_int
    have hy_L2 : MemLp id 2 (κ x) :=
      (memLp_two_iff_integrable_sq_norm
        measurable_id.stronglyMeasurable.aestronglyMeasurable).2 hx_sq
    have hvar_int : Integrable (fun y ↦ ‖y - m x‖ ^ 2) (κ x) :=
      (hy_L2.sub (memLp_const (m x))).integrable_norm_pow (by norm_num)
    let L : H →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ (x - m x)
    have hsub_int : Integrable (fun y ↦ y - m x) (κ x) := hx_int.sub (integrable_const (m x))
    have hcross_int : Integrable (fun y ↦ L (y - m x)) (κ x) := L.integrable_comp hsub_int
    have hconst_int : Integrable (fun _ : H ↦ ‖x - m x‖ ^ 2) (κ x) :=
      integrable_const (‖x - m x‖ ^ 2)
    have hcross_zero : ∫ y, L (y - m x) ∂(κ x) = 0 := by
      rw [L.integral_comp_comm hsub_int]
      have hzero : ∫ y, (y - m x) ∂(κ x) = 0 := by
        change ∫ y, (id y - m x) ∂(κ x) = 0
        rw [integral_sub hx_int (integrable_const (m x)), integral_const, probReal_univ, one_smul]
        exact sub_self (m x)
      rw [hzero, map_zero]
    have hdiff_int : Integrable (fun y ↦ ‖x - m x‖ ^ 2 - L (y - m x)) (κ x) :=
      hconst_int.sub hcross_int
    have hexpand : (fun y ↦ ‖x - y‖ ^ 2) =
        fun y ↦ (‖x - m x‖ ^ 2 - L (y - m x)) + ‖y - m x‖ ^ 2 := by
      ext y
      have hsplit : x - y = (x - m x) - (y - m x) := by abel
      rw [hsplit, norm_sub_sq_real]
      simp only [L, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hexpand, integral_add hdiff_int hvar_int,
      integral_sub hconst_int hcross_int, hcross_zero, sub_zero,
      integral_const, probReal_univ, one_smul]
  have houter_int : Integrable (fun x ↦ ∫ y, ‖x - y‖ ^ 2 ∂(κ x)) μ := hdiff_sq.integral_compProd
  have hterm2_int : Integrable (fun x ↦ ∫ y, ‖y - m x‖ ^ 2 ∂(κ x)) μ := by
    refine (houter_int.sub hterm1_int).congr ?_
    filter_upwards [h_pyth_ae] with x hx
    dsimp
    linarith
  rw [Measure.integral_compProd hdiff_sq, integral_congr_ae h_pyth_ae,
    integral_add hterm1_int hterm2_int]

end HilbertSpace

/-! ### Explicit strict-gap witness on $\mathbb{R}$ -/

section StrictGapWitness

attribute [local instance] instIsProbabilityMeasureRademacher

/-- Under the quadratic barycentric weak cost $\theta(z) = (z^2)_+$ on $\mathbb{R}$, transporting
$\delta_0$ to the symmetric Rademacher law $\frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$ has zero
weak transport cost because the target barycenter equals $0$. -/
theorem weakTransportCost_barycentricWeakCost_dirac_zero_rademacher :
    weakTransportCost (barycentricWeakCost (fun z : ℝ ↦ ENNReal.ofReal (z ^ 2)))
      (Measure.dirac (0 : ℝ))
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) = 0 := by
  change weakTransportCost (barycentricWeakCost (fun z : ℝ ↦ ENNReal.ofReal (z ^ 2)))
    (Measure.dirac (0 : ℝ)) rademacherMeasure = 0
  rw [weakTransportCost_dirac_left, barycentricWeakCost_of_integrable _ _ integrable_id_rademacher,
    integral_id_rademacher]
  simp

/-- Classical quadratic Kantorovich transport cost from $\delta_0$ to the symmetric Rademacher law
$\frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$ on $\mathbb{R}$ equals $1$. -/
theorem transportCost_sq_dirac_zero_rademacher :
    TauCeti.transportCost (fun q : ℝ × ℝ ↦ ENNReal.ofReal ((q.1 - q.2) ^ 2))
      (Measure.dirac (0 : ℝ))
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) = 1 := by
  change TauCeti.transportCost (fun q : ℝ × ℝ ↦ ENNReal.ofReal ((q.1 - q.2) ^ 2))
    (Measure.dirac (0 : ℝ)) rademacherMeasure = 1
  have hc : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal ((q.1 - q.2) ^ 2)) :=
    ((continuous_fst.sub continuous_snd).pow 2).measurable.ennreal_ofReal
  rw [TauCeti.transportCost_dirac_left hc (0 : ℝ)]
  simp [rademacherMeasure, lintegral_add_measure, lintegral_smul_measure,
    ENNReal.inv_two_add_inv_two]

/-- Non-vacuity and strict Jensen-gap witness on $\mathbb{R}$: there exist Borel probability
measures $\mu, \nu$ on $\mathbb{R}$ with integrable identity for which quadratic barycentric weak
transport cost equals $0$ whereas classical quadratic Kantorovich transport cost equals $1$. -/
theorem exists_weakTransportCost_barycentricWeakCost_lt_transportCost :
    ∃ (μ ν : Measure ℝ), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ Integrable id ν ∧
      weakTransportCost (barycentricWeakCost (fun z : ℝ ↦ ENNReal.ofReal (z ^ 2))) μ ν = 0 ∧
      TauCeti.transportCost (fun q : ℝ × ℝ ↦ ENNReal.ofReal ((q.1 - q.2) ^ 2)) μ ν = 1 :=
  ⟨Measure.dirac (0 : ℝ), rademacherMeasure, inferInstance, inferInstance, integrable_id_rademacher,
    weakTransportCost_barycentricWeakCost_dirac_zero_rademacher,
    transportCost_sq_dirac_zero_rademacher⟩

end StrictGapWitness

end GozlanMartingale

end MeasureTheory

end
