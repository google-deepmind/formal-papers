/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.FirstOrder.AffineSmoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Difference-of-Convex Objectives, Majorization-Minimization (DCA), and Cluster Criticality

Coordinate-free Hilbert-space theory of Difference-of-Convex (DC) optimization problems
$\min_{x \in E} G(x) - H(x)$ with proper lower-semicontinuous convex $G \in \Gamma_0(E)$ and
differentiable convex $H : E \to \mathbb{R}$, together with the Difference-of-Convex Algorithm
(DCA):

1. **DC objective, tangent majorizer, and DC criticality**: `Optimization.dcObj`,
   `Optimization.dcMajorizer`, global majorization `dcObj_le_dcMajorizer`, $\Gamma_0$-preservation
   `inGamma0_dcMajorizer`, Clarke/Toland DC criticality `Optimization.IsDCCriticalPoint`, gradient
   characterization `isDCCriticalPoint_iff_gradient_mem`, and DCA subproblem optimality
   `gradient_mem_subdifferential_of_isMinOn_dcMajorizer`.
2. **Zero-Bregman gradient equality**: without strong or strict convexity, any convex differentiable
   function $H$ on a real Hilbert space satisfies $\nabla H(x) = \nabla H(y)$ whenever its Bregman
   divergence $D_H(x, y)$ vanishes (`eq_gradient_of_convexOn_of_bregmanDivergence_eq_zero`), via
   first-order optimality of the tilted convex function $z \mapsto H(z) - \langle \nabla H(y), z
   \rangle$.
3. **DCA descent and cluster-point criticality**: `Optimization.IsDCASequence`, the one-step
   Bregman descent inequality `dcObj_succ_add_bregman_le`, objective monotonicity
   `antitone_dcObj_of_isDCASequence`, vanishing Bregman steps
   `tendsto_bregmanDivergence_zero_of_isDCASequence`, and cluster-point DC criticality on compact
   containers (`isDCCriticalPoint_of_tendsto_isDCASequence`) and compact sublevel sets
   (`isDCCriticalPoint_of_tendsto_isDCASequence_sublevel`,
   `exists_tendsto_isDCCriticalPoint_of_isCompact_sublevel`).
4. **Non-vacuity and sharpness witnesses**: an explicit nonsmooth nonconvex DC trajectory on
   $\mathbb{R}$ converging to a DC critical point, a coercive double-well compact-sublevel witness,
   and a Hilbert-space counterexample showing that flipping the sign of the tangent term destroys
   both global majorization and descent.

## Main declarations

- **DC objective & majorizer**: `Optimization.dcObj`, `Optimization.dcObj_def`,
  `Optimization.dcObj_apply`, `Optimization.dcObj_ne_bot`, `Optimization.dcObj_eq_top_iff`,
  `Optimization.dcObj_ne_top_iff`, `Optimization.dcObj_eq_coe`, `Optimization.toReal_dcObj`,
  `Optimization.lowerSemicontinuous_dcObj`, `Optimization.dcMajorizer`,
  `Optimization.dcMajorizer_def`, `Optimization.dcMajorizer_apply`,
  `Optimization.dcMajorizer_self`, `Optimization.dcMajorizer_ne_bot`,
  `Optimization.dcMajorizer_eq_top_iff`, `Optimization.dcMajorizer_eq_affine_perturbation`,
  `Optimization.dcMajorizer_sub_dcObj`, `Optimization.dcObj_add_sub_inner_eq_dcMajorizer`,
  `Optimization.dcObj_le_dcMajorizer`, `Optimization.dcObj_le_dcMajorizer_gradient`,
  `Optimization.inGamma0_dcMajorizer`.
- **DC criticality & subproblem optimality**: `Optimization.IsDCCriticalPoint`,
  `Optimization.isDCCriticalPoint_def`, `Optimization.isDCCriticalPoint_iff`,
  `Optimization.isDCCriticalPoint_iff_gradient_mem`,
  `Optimization.gradient_mem_subdifferential_of_isMinOn_dcMajorizer`,
  `Optimization.ne_top_of_isMinOn_dcMajorizer`.
- **Zero-Bregman gradient equality**: `Optimization.bregmanDivergence_eq_of_hasGradientAt`,
  `Optimization.eq_of_convexOn_of_hasGradientAt_of_sub_inner_eq_zero`,
  `Optimization.eq_gradient_of_convexOn_of_sub_inner_eq_zero`,
  `Optimization.eq_gradient_of_convexOn_of_bregmanDivergence_eq_zero`.
- **DCA sequence & convergence**: `Optimization.IsDCASequence`,
  `Optimization.isDCASequence_def`, `Optimization.isDCASequence_iff`,
  `Optimization.dcObj_ne_top_of_isDCASequence`, `Optimization.dcObj_succ_add_sub_inner_le`,
  `Optimization.dcObj_succ_add_bregman_le`, `Optimization.antitone_dcObj_of_isDCASequence`,
  `Optimization.tendsto_sub_inner_zero_of_isDCASequence`,
  `Optimization.tendsto_bregmanDivergence_zero_of_isDCASequence`,
  `Optimization.isDCCriticalPoint_of_tendsto_isDCASequence`,
  `Optimization.isDCCriticalPoint_of_tendsto_isDCASequence_sublevel`,
  `Optimization.exists_tendsto_isDCCriticalPoint_of_isCompact_sublevel`.
- **Positive & negative witnesses**: `Optimization.exists_nonconvex_dc_convergent_witness`,
  `Optimization.exists_coercive_nonconvex_dc_sublevel_witness`,
  `Optimization.exists_sign_flipped_minorizer_counterexample`.

## References

* Reza Rahimi Baghbadorani, Ali Nikseresht, Jehum Cho, Yashar Ghiassi-Farrokhfal, *Dynamic
  Congestion Pricing in Distribution Networks via a Convex-Analytic Bilevel Reformulation*,
  arXiv:2607.03359 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open TauCeti (subdifferential)
open VariationalAnalysis (InGamma0 IsProperPotential)
open scoped InnerProductSpace

namespace Optimization

/-! ### 1. DC Objective, Tangent Majorizer, and Criticality -/

section ObjectiveAndMajorizer

/-- Difference-of-convex (DC) extended-real objective `G x - (H x : EReal)`. -/
noncomputable def dcObj {E : Type*} (G : E → EReal) (H : E → ℝ) (x : E) : EReal :=
  G x - (H x : EReal)

/-- Definitional unfolding of `dcObj`. -/
theorem dcObj_def {E : Type*} (G : E → EReal) (H : E → ℝ) (x : E) :
    dcObj G H x = G x - (H x : EReal) := rfl

@[grind =]
theorem dcObj_apply {E : Type*} (G : E → EReal) (H : E → ℝ) (x : E) :
    dcObj G H x = G x - (H x : EReal) := rfl

/-- When `G x ≠ ⊥`, the DC objective `dcObj G H x` never takes the value `⊥`. -/
theorem dcObj_ne_bot {E : Type*} {G : E → EReal} {x : E} (hG : G x ≠ ⊥) (H : E → ℝ) :
    dcObj G H x ≠ ⊥ := by
  rw [dcObj_def, sub_eq_add_neg, ← EReal.coe_neg]
  exact EReal.add_ne_bot_iff.2 ⟨hG, EReal.coe_ne_bot _⟩

/-- The DC objective `dcObj G H x` equals `⊤` if and only if `G x = ⊤`. -/
@[simp]
theorem dcObj_eq_top_iff {E : Type*} (G : E → EReal) (H : E → ℝ) (x : E) :
    dcObj G H x = ⊤ ↔ G x = ⊤ := by
  rw [dcObj_def]
  cases hGx : G x with
  | bot => simp [sub_eq_add_neg]
  | top => simp
  | coe r => simp only [← EReal.coe_sub, EReal.coe_ne_top]

/-- The DC objective `dcObj G H x` is not `⊤` if and only if `G x ≠ ⊤`. -/
theorem dcObj_ne_top_iff {E : Type*} (G : E → EReal) (H : E → ℝ) (x : E) :
    dcObj G H x ≠ ⊤ ↔ G x ≠ ⊤ :=
  (dcObj_eq_top_iff G H x).not

/-- Explicit real-coercion form of `dcObj G H x` when `G x` is finite. -/
theorem dcObj_eq_coe {E : Type*} {G : E → EReal} {x : E} (hbot : G x ≠ ⊥) (htop : G x ≠ ⊤)
    (H : E → ℝ) :
    dcObj G H x = (((G x).toReal - H x : ℝ) : EReal) := by
  conv_lhs => rw [dcObj_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_sub]

/-- Real representative of `dcObj G H x` when `G x` is finite. -/
theorem toReal_dcObj {E : Type*} {G : E → EReal} {x : E} (hbot : G x ≠ ⊥) (htop : G x ≠ ⊤)
    (H : E → ℝ) :
    (dcObj G H x).toReal = (G x).toReal - H x := by
  rw [dcObj_eq_coe hbot htop H, EReal.toReal_coe]

/-- If `G` is lower semicontinuous and `H` is continuous, then `dcObj G H` is lower
semicontinuous. -/
theorem lowerSemicontinuous_dcObj {E : Type*} [TopologicalSpace E] {G : E → EReal} {H : E → ℝ}
    (hG : LowerSemicontinuous G) (hH : Continuous H) :
    LowerSemicontinuous (dcObj G H) := by
  have heq : dcObj G H = fun x ↦ G x + ((-H x : ℝ) : EReal) := by
    ext x
    rw [dcObj_def, sub_eq_add_neg, EReal.coe_neg]
  rw [heq]
  exact hG.add' (continuous_coe_real_ereal.comp hH.neg).lowerSemicontinuous fun x ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

section InnerProductMajorizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex majorizer of `dcObj G H` at base point `y`, formed by replacing `H` with its affine
tangent approximation `x ↦ H y + ⟪gradH y, x - y⟫_ℝ`. -/
noncomputable def dcMajorizer (G : E → EReal) (H : E → ℝ) (gradH : E → E) (y x : E) : EReal :=
  G x - ((H y + ⟪gradH y, x - y⟫_ℝ : ℝ) : EReal)

/-- Definitional unfolding of `dcMajorizer`. -/
theorem dcMajorizer_def (G : E → EReal) (H : E → ℝ) (gradH : E → E) (y x : E) :
    dcMajorizer G H gradH y x = G x - ((H y + ⟪gradH y, x - y⟫_ℝ : ℝ) : EReal) := rfl

@[grind =]
theorem dcMajorizer_apply (G : E → EReal) (H : E → ℝ) (gradH : E → E) (y x : E) :
    dcMajorizer G H gradH y x = G x - ((H y + ⟪gradH y, x - y⟫_ℝ : ℝ) : EReal) := rfl

/-- At the base point `y`, `dcMajorizer G H gradH y` agrees exactly with `dcObj G H y`. -/
@[simp, grind =]
theorem dcMajorizer_self (G : E → EReal) (H : E → ℝ) (gradH : E → E) (y : E) :
    dcMajorizer G H gradH y y = dcObj G H y := by
  simp [dcMajorizer_def, dcObj_def]

/-- When `G x ≠ ⊥`, the majorizer `dcMajorizer G H gradH y x` never takes the value `⊥`. -/
theorem dcMajorizer_ne_bot {G : E → EReal} {x : E} (hG : G x ≠ ⊥) (H : E → ℝ) (gradH : E → E)
    (y : E) : dcMajorizer G H gradH y x ≠ ⊥ := by
  rw [dcMajorizer_def, sub_eq_add_neg, ← EReal.coe_neg]
  exact EReal.add_ne_bot_iff.2 ⟨hG, EReal.coe_ne_bot _⟩

/-- The majorizer `dcMajorizer G H gradH y x` equals `⊤` if and only if `G x = ⊤`. -/
@[simp]
theorem dcMajorizer_eq_top_iff (G : E → EReal) (H : E → ℝ) (gradH : E → E) (y x : E) :
    dcMajorizer G H gradH y x = ⊤ ↔ G x = ⊤ := by
  rw [dcMajorizer_def]
  cases hGx : G x with
  | bot => simp [sub_eq_add_neg]
  | top => simp
  | coe r => simp only [← EReal.coe_sub, EReal.coe_ne_top]

/-- Expresses `dcMajorizer G H gradH y` as an explicit continuous affine perturbation of `G`. -/
theorem dcMajorizer_eq_affine_perturbation (G : E → EReal) (H : E → ℝ) (gradH : E → E) (y x : E) :
    dcMajorizer G H gradH y x =
      G x + ((⟪x, -gradH y⟫_ℝ + (⟪gradH y, y⟫_ℝ - H y) : ℝ) : EReal) := by
  rw [dcMajorizer_def, sub_eq_add_neg, ← EReal.coe_neg]
  congr 2
  rw [inner_neg_right, inner_sub_right, real_inner_comm x (gradH y)]
  ring

/-- When `G x` is finite, the gap between the majorizer and the DC objective equals the Bregman
remainder of `H`. -/
theorem dcMajorizer_sub_dcObj {G : E → EReal} {x : E} (hbot : G x ≠ ⊥) (htop : G x ≠ ⊤)
    (H : E → ℝ) (gradH : E → E) (y : E) :
    dcMajorizer G H gradH y x - dcObj G H x =
      ((H x - H y - ⟪gradH y, x - y⟫_ℝ : ℝ) : EReal) := by
  rw [dcMajorizer_def, dcObj_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_sub, ← EReal.coe_sub,
    ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  ring

/-- Unconditional identity
`dcObj G H x + (H x - H y - ⟪gradH y, x - y⟫) = dcMajorizer G H gradH y x`
holding without finiteness assumptions on `G x`. -/
theorem dcObj_add_sub_inner_eq_dcMajorizer (G : E → EReal) (H : E → ℝ) (gradH : E → E) (y x : E) :
    dcObj G H x + ((H x - H y - ⟪gradH y, x - y⟫_ℝ : ℝ) : EReal) =
      dcMajorizer G H gradH y x := by
  rw [dcObj_def, dcMajorizer_def]
  cases hGx : G x with
  | bot => simp [sub_eq_add_neg]
  | top => simp [sub_eq_add_neg]
  | coe r =>
    simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring

/-- **Global majorization**: if `H` is convex on `Set.univ` and has gradient `gradH y` at `y`, then
`dcMajorizer G H gradH y` majorizes `dcObj G H` everywhere. -/
theorem dcObj_le_dcMajorizer [CompleteSpace E] {H : E → ℝ} {gradH : E → E}
    (hH : ConvexOn ℝ Set.univ H) {y : E} (hg : HasGradientAt H (gradH y) y) (G : E → EReal)
    (x : E) : dcObj G H x ≤ dcMajorizer G H gradH y x := by
  have hepi : Convex ℝ {p : E × ℝ | (H p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hH
  have hmem : gradH y ∈ subdifferential (innerₗ E) (fun z ↦ (H z : EReal)) y :=
    TauCeti.mem_subdifferential_of_hasFDerivAt (innerₗ E) hepi (fun _ ↦ EReal.coe_ne_bot _)
      (EReal.coe_ne_top _) hg.hasFDerivAt fun v ↦ by
        simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have htan : H y + ⟪gradH y, x - y⟫_ℝ ≤ H x := by
    have hs := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) H).1 hmem x
    rw [innerₗ_apply_apply, real_inner_comm] at hs
    have hsub : ⟪gradH y, x - y⟫_ℝ = ⟪gradH y, x⟫_ℝ - ⟪gradH y, y⟫_ℝ := inner_sub_right _ _ _
    linarith
  rw [dcObj_def, dcMajorizer_def]
  exact EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2 htan)

/-- Global majorization specialized to `gradH = gradient H` on a real Hilbert space. -/
theorem dcObj_le_dcMajorizer_gradient [CompleteSpace E] {H : E → ℝ}
    (hH : ConvexOn ℝ Set.univ H) {y : E} (hd : DifferentiableAt ℝ H y) (G : E → EReal) (x : E) :
    dcObj G H x ≤ dcMajorizer G H (gradient H) y x :=
  dcObj_le_dcMajorizer hH hd.hasGradientAt G x

/-- If `G ∈ Γ₀(E)`, then `dcMajorizer G H gradH y ∈ Γ₀(E)` for every base point `y`. -/
theorem inGamma0_dcMajorizer {G : E → EReal} (hG : InGamma0 G) (H : E → ℝ) (gradH : E → E)
    (y : E) : InGamma0 (dcMajorizer G H gradH y) := by
  have heq : dcMajorizer G H gradH y =
      fun x ↦ G x + ((⟪x, -gradH y⟫_ℝ + (⟪gradH y, y⟫_ℝ - H y) : ℝ) : EReal) :=
    funext (dcMajorizer_eq_affine_perturbation G H gradH y)
  rw [heq]
  exact hG.add_affine (-gradH y) (⟪gradH y, y⟫_ℝ - H y)

/-- **Clarke/Toland DC criticality**: `x` is a critical point of `G - H` if the subdifferentials
`∂G(x)` and `∂H(x)` intersect. -/
def IsDCCriticalPoint (G : E → EReal) (H : E → ℝ) (x : E) : Prop :=
  ∃ v : E, v ∈ subdifferential (innerₗ E) G x ∧
    v ∈ subdifferential (innerₗ E) (fun z ↦ (H z : EReal)) x

/-- Definitional unfolding of `IsDCCriticalPoint`. -/
theorem isDCCriticalPoint_def (G : E → EReal) (H : E → ℝ) (x : E) :
    IsDCCriticalPoint G H x =
      (∃ v : E, v ∈ subdifferential (innerₗ E) G x ∧
        v ∈ subdifferential (innerₗ E) (fun z ↦ (H z : EReal)) x) := rfl

@[simp, grind =]
theorem isDCCriticalPoint_iff (G : E → EReal) (H : E → ℝ) (x : E) :
    IsDCCriticalPoint G H x ↔
      ∃ v : E, v ∈ subdifferential (innerₗ E) G x ∧
        v ∈ subdifferential (innerₗ E) (fun z ↦ (H z : EReal)) x := Iff.rfl

/-- For convex `H` differentiable at `x`, `x` is a DC critical point of `G - H` if and only if
`gradient H x ∈ ∂G(x)`. -/
theorem isDCCriticalPoint_iff_gradient_mem [CompleteSpace E] (G : E → EReal) {H : E → ℝ}
    (hH : ConvexOn ℝ Set.univ H) {x : E} (hd : DifferentiableAt ℝ H x) :
    IsDCCriticalPoint G H x ↔ gradient H x ∈ subdifferential (innerₗ E) G x := by
  rw [isDCCriticalPoint_iff]
  constructor
  · rintro ⟨v, hvG, hvH⟩
    have hv : gradient H x = v :=
      TauCeti.gradient_toReal_eq_of_mem_subdifferential hvH
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hd
    exact hv ▸ hvG
  · intro hg
    refine ⟨gradient H x, hg, (TauCeti.mem_subdifferential_coe_iff (innerₗ E) H).2 fun z ↦ ?_⟩
    have htan := hH.inner_gradient_sub_le hd z
    rw [innerₗ_apply_apply, real_inner_comm]
    linarith

/-- Any global minimizer `x'` of `dcMajorizer G H gradH y` satisfies `gradH y ∈ ∂G(x')`. -/
theorem gradient_mem_subdifferential_of_isMinOn_dcMajorizer {G : E → EReal}
    (hG : IsProperPotential G) {H : E → ℝ} {gradH : E → E} {y x' : E}
    (hmin : IsMinOn (dcMajorizer G H gradH y) Set.univ x') :
    gradH y ∈ subdifferential (innerₗ E) G x' := by
  have hprop_maj : IsProperPotential (dcMajorizer G H gradH y) := by
    refine ⟨fun x ↦ dcMajorizer_ne_bot (hG.ne_bot x) H gradH y, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hG.exists_ne_top
    exact ⟨x₀, (dcMajorizer_eq_top_iff G H gradH y x₀).not.2 hx₀⟩
  have h0 : (0 : E) ∈ subdifferential (innerₗ E) (dcMajorizer G H gradH y) x' :=
    (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ E) hprop_maj).2 hmin
  have heq : dcMajorizer G H gradH y =
      fun z ↦ G z + (((innerₗ E) z (-gradH y) + (⟪gradH y, y⟫_ℝ - H y) : ℝ) : EReal) := by
    ext z
    simpa [innerₗ_apply_apply] using dcMajorizer_eq_affine_perturbation G H gradH y z
  rw [heq, TauCeti.mem_subdifferential_add_affine_iff] at h0
  simpa using h0

/-- Any global minimizer `x'` of `dcMajorizer G H gradH y` lies in the effective domain of `G`
(`G x' ≠ ⊤`). -/
theorem ne_top_of_isMinOn_dcMajorizer {G : E → EReal} (hG : IsProperPotential G)
    {H : E → ℝ} {gradH : E → E} {y x' : E}
    (hmin : IsMinOn (dcMajorizer G H gradH y) Set.univ x') : G x' ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ E)
    (gradient_mem_subdifferential_of_isMinOn_dcMajorizer hG hmin)

end InnerProductMajorizer

end ObjectiveAndMajorizer

/-! ### 2. Zero-Bregman Gradient Equality and DCA Convergence -/

section ZeroBregmanGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product expression of `bregmanDivergence H x y` when `HasGradientAt H g y`. -/
theorem bregmanDivergence_eq_of_hasGradientAt [CompleteSpace E] (H : E → ℝ) {g y : E}
    (hg : HasGradientAt H g y) (x : E) :
    bregmanDivergence H x y = H x - H y - ⟪g, x - y⟫_ℝ := by
  rw [hg.hasFDerivAt.bregmanDivergence_eq x, InnerProductSpace.toDual_apply_apply]

/-- **Zero-Bregman gradient equality** (without strong convexity): if `H` is
convex on `Set.univ`, has gradients `gx` at `x` and `gy` at `y`, and the Bregman gap
`H x - H y - ⟪gy, x - y⟫_ℝ` vanishes, then `gx = gy`. -/
theorem eq_of_convexOn_of_hasGradientAt_of_sub_inner_eq_zero [CompleteSpace E] {H : E → ℝ}
    (hH : ConvexOn ℝ Set.univ H) {x y gx gy : E} (hx : HasGradientAt H gx x)
    (hy : HasGradientAt H gy y) (hbreg : H x - H y - ⟪gy, x - y⟫_ℝ = 0) :
    gx = gy := by
  have hepi : Convex ℝ {p : E × ℝ | (H p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hH
  have hmem : gy ∈ subdifferential (innerₗ E) (fun z ↦ (H z : EReal)) y :=
    TauCeti.mem_subdifferential_of_hasFDerivAt (innerₗ E) hepi (fun _ ↦ EReal.coe_ne_bot _)
      (EReal.coe_ne_top _) hy.hasFDerivAt fun v ↦ by
        simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  let φ : E → ℝ := fun z ↦ H z - ⟪gy, z⟫_ℝ
  have hmin : IsMinOn φ Set.univ x := by
    intro z _
    have htan : ⟪gy, z - y⟫_ℝ ≤ H z - H y := by
      have hs := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) H).1 hmem z
      rw [innerₗ_apply_apply, real_inner_comm] at hs
      have hsub : ⟪gy, z - y⟫_ℝ = ⟪gy, z⟫_ℝ - ⟪gy, y⟫_ℝ := inner_sub_right _ _ _
      linarith
    have hsub_y : ⟪gy, z - y⟫_ℝ = ⟪gy, z⟫_ℝ - ⟪gy, y⟫_ℝ := inner_sub_right _ _ _
    have hsub_x : ⟪gy, x - y⟫_ℝ = ⟪gy, x⟫_ℝ - ⟪gy, y⟫_ℝ := inner_sub_right _ _ _
    change H x - ⟪gy, x⟫_ℝ ≤ H z - ⟪gy, z⟫_ℝ
    linarith
  have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ E (gx - gy)) x := by
    have hlin : HasFDerivAt (fun z : E ↦ ⟪gy, z⟫_ℝ) (innerSL ℝ gy) x :=
      (innerSL ℝ gy).hasFDerivAt
    convert hx.hasFDerivAt.sub hlin using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  have hzero : InnerProductSpace.toDual ℝ E (gx - gy) = 0 :=
    IsLocalMin.hasFDerivAt_eq_zero (hmin.isLocalMin Filter.univ_mem) hfd
  exact sub_eq_zero.1 ((InnerProductSpace.toDual ℝ E).injective (by simpa using hzero))

/-- **Zero-Bregman gradient equality** (explicit inner-product form on a Hilbert space). -/
theorem eq_gradient_of_convexOn_of_sub_inner_eq_zero [CompleteSpace E] {H : E → ℝ}
    (hH : ConvexOn ℝ Set.univ H) {x y : E} (hx : DifferentiableAt ℝ H x)
    (hy : DifferentiableAt ℝ H y) (hbreg : H x - H y - ⟪gradient H y, x - y⟫_ℝ = 0) :
    gradient H x = gradient H y :=
  eq_of_convexOn_of_hasGradientAt_of_sub_inner_eq_zero hH hx.hasGradientAt hy.hasGradientAt hbreg

/-- **Zero-Bregman gradient equality** (Bregman-divergence form on a Hilbert space): for any
convex differentiable `H` on a real Hilbert space, `bregmanDivergence H x y = 0` implies
`gradient H x = gradient H y`, with no strong convexity assumption. -/
theorem eq_gradient_of_convexOn_of_bregmanDivergence_eq_zero [CompleteSpace E] {H : E → ℝ}
    (hH : ConvexOn ℝ Set.univ H) {x y : E} (hx : DifferentiableAt ℝ H x)
    (hy : DifferentiableAt ℝ H y) (hbreg : bregmanDivergence H x y = 0) :
    gradient H x = gradient H y := by
  rw [bregmanDivergence_eq_of_hasGradientAt H hy.hasGradientAt x] at hbreg
  exact eq_gradient_of_convexOn_of_sub_inner_eq_zero hH hx hy hbreg

end ZeroBregmanGradient

section DCAConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A sequence `z : ℕ → E` is a *DCA sequence* for `(G, H, gradH)` if each iterate `z (k + 1)`
globally minimizes the convex majorizer `dcMajorizer G H gradH (z k)`. -/
def IsDCASequence (G : E → EReal) (H : E → ℝ) (gradH : E → E) (z : ℕ → E) : Prop :=
  ∀ k : ℕ, IsMinOn (dcMajorizer G H gradH (z k)) Set.univ (z (k + 1))

/-- Definitional unfolding of `IsDCASequence`. -/
theorem isDCASequence_def (G : E → EReal) (H : E → ℝ) (gradH : E → E) (z : ℕ → E) :
    IsDCASequence G H gradH z =
      (∀ k : ℕ, IsMinOn (dcMajorizer G H gradH (z k)) Set.univ (z (k + 1))) := rfl

@[simp, grind =]
theorem isDCASequence_iff (G : E → EReal) (H : E → ℝ) (gradH : E → E) (z : ℕ → E) :
    IsDCASequence G H gradH z ↔
      ∀ k : ℕ, IsMinOn (dcMajorizer G H gradH (z k)) Set.univ (z (k + 1)) := Iff.rfl

/-- If `z` is a DCA sequence initialized at `G (z 0) ≠ ⊤`, then every iterate stays in the
effective domain of `G` and `dcObj G H (z k) ≠ ⊤`. -/
theorem dcObj_ne_top_of_isDCASequence {G : E → EReal} {H : E → ℝ} {gradH : E → E} {z : ℕ → E}
    (hz : IsDCASequence G H gradH z) (hz0 : G (z 0) ≠ ⊤) (k : ℕ) :
    G (z k) ≠ ⊤ ∧ dcObj G H (z k) ≠ ⊤ := by
  have hG_top : ∀ n : ℕ, G (z n) ≠ ⊤ := by
    intro n
    induction n with
    | zero => exact hz0
    | succ n ih =>
      have hle : dcMajorizer G H gradH (z n) (z (n + 1)) ≤ dcObj G H (z n) := by
        simpa [dcMajorizer_self] using hz n (mem_univ (z n))
      have hmaj_top : dcMajorizer G H gradH (z n) (z (n + 1)) ≠ ⊤ :=
        ne_top_of_le_ne_top ((dcObj_ne_top_iff G H (z n)).2 ih) hle
      exact (dcMajorizer_eq_top_iff G H gradH (z n) (z (n + 1))).not.1 hmaj_top
  exact ⟨hG_top k, (dcObj_ne_top_iff G H (z k)).2 (hG_top k)⟩

/-- One-step Bregman descent inequality for a DCA sequence (inner-product form). -/
theorem dcObj_succ_add_sub_inner_le {G : E → EReal} {H : E → ℝ} {gradH : E → E} {z : ℕ → E}
    (hz : IsDCASequence G H gradH z) (k : ℕ) :
    dcObj G H (z (k + 1)) +
        ((H (z (k + 1)) - H (z k) - ⟪gradH (z k), z (k + 1) - z k⟫_ℝ : ℝ) : EReal) ≤
      dcObj G H (z k) := by
  rw [dcObj_add_sub_inner_eq_dcMajorizer]
  simpa [dcMajorizer_self] using hz k (mem_univ (z k))

/-- One-step Bregman descent inequality for a DCA sequence using `bregmanDivergence`. -/
theorem dcObj_succ_add_bregman_le [CompleteSpace E] {G : E → EReal} {H : E → ℝ} {gradH : E → E}
    {z : ℕ → E} (hz : IsDCASequence G H gradH z) {k : ℕ}
    (hg : HasGradientAt H (gradH (z k)) (z k)) :
    dcObj G H (z (k + 1)) + (bregmanDivergence H (z (k + 1)) (z k) : EReal) ≤
      dcObj G H (z k) := by
  rw [bregmanDivergence_eq_of_hasGradientAt H hg (z (k + 1))]
  exact dcObj_succ_add_sub_inner_le hz k

/-- Monotonicity of the DC objective along a DCA sequence: `k₁ ≤ k₂` implies
`dcObj G H (z k₂) ≤ dcObj G H (z k₁)`. -/
theorem antitone_dcObj_of_isDCASequence [CompleteSpace E] {G : E → EReal} {H : E → ℝ}
    {gradH : E → E} {z : ℕ → E} (hH_conv : ConvexOn ℝ Set.univ H)
    (hH_grad : ∀ k, HasGradientAt H (gradH (z k)) (z k)) (hz : IsDCASequence G H gradH z)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    dcObj G H (z k₂) ≤ dcObj G H (z k₁) := by
  have hstep : ∀ k : ℕ, dcObj G H (z (k + 1)) ≤ dcObj G H (z k) := fun k ↦
    (dcObj_le_dcMajorizer hH_conv (hH_grad k) G (z (k + 1))).trans
      (by simpa [dcMajorizer_self] using hz k (mem_univ (z k)))
  exact antitone_nat_of_succ_le (f := fun k ↦ dcObj G H (z k)) hstep hk

/-- If a DCA sequence is bounded below by `(c : EReal)` and initialized at `G (z 0) ≠ ⊤`, then the
Bregman remainder `H (z (k + 1)) - H (z k) - ⟪gradH (z k), z (k + 1) - z k⟫_ℝ` tends to `0`. -/
theorem tendsto_sub_inner_zero_of_isDCASequence [CompleteSpace E] {G : E → EReal} {H : E → ℝ}
    {gradH : E → E} {z : ℕ → E} (hH_conv : ConvexOn ℝ Set.univ H)
    (hH_grad : ∀ k, HasGradientAt H (gradH (z k)) (z k)) (hz : IsDCASequence G H gradH z)
    (hz0 : G (z 0) ≠ ⊤) {c : ℝ} (hbdd : ∀ k, (c : EReal) ≤ dcObj G H (z k)) :
    Tendsto (fun k ↦ H (z (k + 1)) - H (z k) - ⟪gradH (z k), z (k + 1) - z k⟫_ℝ)
      atTop (𝓝 0) := by
  have htop : ∀ k, dcObj G H (z k) ≠ ⊤ := fun k ↦ (dcObj_ne_top_of_isDCASequence hz hz0 k).2
  have hbot : ∀ k, dcObj G H (z k) ≠ ⊥ := fun k hk ↦ by
    have hle := hbdd k
    rw [hk] at hle
    exact absurd hle (not_le_of_gt (EReal.bot_lt_coe c))
  let f : ℕ → ℝ := fun k ↦ (dcObj G H (z k)).toReal
  have hf_coe : ∀ k, dcObj G H (z k) = (f k : EReal) := fun k ↦
    (EReal.coe_toReal (htop k) (hbot k)).symm
  have hf_antitone : Antitone f := fun k₁ k₂ hk ↦ by
    have hle := antitone_dcObj_of_isDCASequence hH_conv hH_grad hz hk
    rwa [hf_coe k₁, hf_coe k₂, EReal.coe_le_coe_iff] at hle
  have hf_bdd : BddBelow (Set.range f) := ⟨c, by
    rintro _ ⟨k, rfl⟩
    have hle := hbdd k
    rwa [hf_coe k, EReal.coe_le_coe_iff] at hle⟩
  have hL := tendsto_atTop_ciInf hf_antitone hf_bdd
  have hdiff_lim : Tendsto (fun k ↦ f k - f (k + 1)) atTop (𝓝 0) := by
    simpa only [sub_self] using hL.sub ((tendsto_add_atTop_iff_nat 1).2 hL)
  let b : ℕ → ℝ := fun k ↦ H (z (k + 1)) - H (z k) - ⟪gradH (z k), z (k + 1) - z k⟫_ℝ
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k ↦ by
    have hle := dcObj_le_dcMajorizer hH_conv (hH_grad k) (fun _ ↦ (0 : EReal)) (z (k + 1))
    rw [dcObj_def, dcMajorizer_def, zero_sub, zero_sub, EReal.neg_le_neg_iff,
      EReal.coe_le_coe_iff] at hle
    change 0 ≤ H (z (k + 1)) - H (z k) - ⟪gradH (z k), z (k + 1) - z k⟫_ℝ
    linarith
  have hb_le : ∀ k, b k ≤ f k - f (k + 1) := fun k ↦ by
    have hle := dcObj_succ_add_sub_inner_le hz k
    rw [hf_coe k, hf_coe (k + 1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim hb_nonneg hb_le

/-- Along a DCA sequence for `(G, H, gradient H)` bounded below on a real Hilbert space, the
Bregman divergences `bregmanDivergence H (z (k + 1)) (z k)` converge to `0`. -/
theorem tendsto_bregmanDivergence_zero_of_isDCASequence [CompleteSpace E] {G : E → EReal}
    {H : E → ℝ} {z : ℕ → E} (hH_conv : ConvexOn ℝ Set.univ H) (hH_diff : Differentiable ℝ H)
    (hz : IsDCASequence G H (gradient H) z) (hz0 : G (z 0) ≠ ⊤) {c : ℝ}
    (hbdd : ∀ k, (c : EReal) ≤ dcObj G H (z k)) :
    Tendsto (fun k ↦ bregmanDivergence H (z (k + 1)) (z k)) atTop (𝓝 0) := by
  have heq : (fun k ↦ bregmanDivergence H (z (k + 1)) (z k)) =
      fun k ↦ H (z (k + 1)) - H (z k) - ⟪gradient H (z k), z (k + 1) - z k⟫_ℝ := by
    ext k
    exact bregmanDivergence_eq_of_hasGradientAt H (hH_diff (z k)).hasGradientAt (z (k + 1))
  rw [heq]
  exact tendsto_sub_inner_zero_of_isDCASequence hH_conv
    (fun k ↦ (hH_diff (z k)).hasGradientAt) hz hz0 hbdd

/-- **DCA cluster-point criticality theorem**: if `G ∈ Γ₀(E)`, `H` is convex and differentiable,
and `z` is a DCA sequence initialized in `dom G` remaining inside a compact set `K`, then every
cluster point `zStar` of `z` is a DC critical point of `G - H`. -/
theorem isDCCriticalPoint_of_tendsto_isDCASequence [CompleteSpace E] {G : E → EReal}
    {H : E → ℝ} {z : ℕ → E} {K : Set E} {zStar : E} (hG : InGamma0 G)
    (hH_conv : ConvexOn ℝ Set.univ H) (hH_diff : Differentiable ℝ H)
    (hz : IsDCASequence G H (gradient H) z) (hz0 : G (z 0) ≠ ⊤) (hK : IsCompact K)
    (hzK : ∀ k, z k ∈ K) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_lim : Tendsto (fun k ↦ z (φ k)) atTop (𝓝 zStar)) :
    IsDCCriticalPoint G H zStar := by
  have hlsc : LowerSemicontinuous (dcObj G H) :=
    lowerSemicontinuous_dcObj hG.lowerSemicontinuous hH_diff.continuous
  obtain ⟨xMin, _, hxMin⟩ :=
    LowerSemicontinuousOn.exists_isMinOn ⟨z 0, hzK 0⟩ hK (hlsc.lowerSemicontinuousOn K)
  have hmin_bot : dcObj G H xMin ≠ ⊥ := dcObj_ne_bot (hG.ne_bot xMin) H
  have hmin_top : dcObj G H xMin ≠ ⊤ := by
    have hle : dcObj G H xMin ≤ dcObj G H (z 0) := hxMin (hzK 0)
    exact ne_top_of_le_ne_top ((dcObj_ne_top_iff G H (z 0)).2 hz0) hle
  have hbdd : ∀ k, ((dcObj G H xMin).toReal : EReal) ≤ dcObj G H (z k) := fun k ↦ by
    rw [EReal.coe_toReal hmin_top hmin_bot]
    exact hxMin (hzK k)
  have hbreg_zero :=
    tendsto_sub_inner_zero_of_isDCASequence hH_conv
      (fun k ↦ (hH_diff (z k)).hasGradientAt) hz hz0 hbdd
  let p : ℕ → ℕ := fun k ↦ φ (k + 1) - 1
  have hp_succ : ∀ k, p k + 1 = φ (k + 1) := fun k ↦ by
    have h1 : 1 ≤ φ (k + 1) := le_trans (Nat.succ_le_succ (Nat.zero_le k)) (hφ.id_le (k + 1))
    exact Nat.sub_add_cancel h1
  have hp_tendsto : Tendsto p atTop atTop := by
    refine tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun k hk ↦ ?_⟩
    have h1 : N + 1 ≤ φ (k + 1) := by
      have hk1 : N + 1 ≤ k + 1 := Nat.succ_le_succ hk
      exact hk1.trans (hφ.id_le (k + 1))
    exact Nat.le_sub_of_add_le h1
  obtain ⟨uStar, _, ψ, hψ, hu_lim⟩ :=
    hK.isSeqCompact (fun k ↦ hzK (p k))
  let m : ℕ → ℕ := fun k ↦ p (ψ k)
  have hm_succ : ∀ k, m k + 1 = φ (ψ k + 1) := fun k ↦ hp_succ (ψ k)
  have hm_tendsto : Tendsto m atTop atTop := hp_tendsto.comp hψ.tendsto_atTop
  have hzm_lim : Tendsto (fun k ↦ z (m k)) atTop (𝓝 uStar) := hu_lim
  have hzms_lim : Tendsto (fun k ↦ z (m k + 1)) atTop (𝓝 zStar) := by
    have hfun : (fun k ↦ z (m k + 1)) = fun k ↦ z (φ (ψ k + 1)) :=
      funext fun k ↦ congrArg z (hm_succ k)
    rw [hfun]
    exact hz_lim.comp ((tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop)
  have hgrad_cont : Continuous (gradient H) :=
    continuous_gradient_of_convexOn hH_conv hH_diff
  have hgrad_lim : Tendsto (fun k ↦ gradient H (z (m k))) atTop (𝓝 (gradient H uStar)) :=
    (hgrad_cont.tendsto uStar).comp hzm_lim
  have hsub_mem : ∀ k, gradient H (z (m k)) ∈ subdifferential (innerₗ E) G (z (m k + 1)) :=
    fun k ↦ gradient_mem_subdifferential_of_isMinOn_dcMajorizer hG.isProperPotential (hz (m k))
  have hu_mem : gradient H uStar ∈ subdifferential (innerₗ E) G zStar := by
    have hbound : ∀ w : E, G w ≠ ⊤ →
        G zStar ≤ (((G w).toReal - ⟪w - zStar, gradient H uStar⟫_ℝ : ℝ) : EReal) := by
      intro w hw
      have hlim_rhs : Tendsto
          (fun k ↦ (((G w).toReal - ⟪w - z (m k + 1), gradient H (z (m k))⟫_ℝ : ℝ) : EReal))
          atTop (𝓝 (((G w).toReal - ⟪w - zStar, gradient H uStar⟫_ℝ : ℝ) : EReal)) :=
        continuous_coe_real_ereal.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub ((tendsto_const_nhds.sub hzms_lim).inner hgrad_lim))
      calc G zStar
          ≤ liminf G (𝓝 zStar) := hG.lowerSemicontinuous.le_liminf zStar
        _ ≤ liminf (fun k ↦ G (z (m k + 1))) atTop :=
            liminf_le_liminf_of_le (u := G) hzms_lim
        _ ≤ liminf (fun k ↦
              (((G w).toReal - ⟪w - z (m k + 1), gradient H (z (m k))⟫_ℝ : ℝ) : EReal))
              atTop := by
            refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
            have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E)
              (hsub_mem k) hw
            rw [innerₗ_apply_apply] at h1
            rw [← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) (hsub_mem k))
              (hG.ne_bot (z (m k + 1))), EReal.coe_le_coe_iff]
            linarith
        _ = (((G w).toReal - ⟪w - zStar, gradient H uStar⟫_ℝ : ℝ) : EReal) :=
            hlim_rhs.liminf_eq
    obtain ⟨w₀, hw₀⟩ := hG.exists_ne_top
    have hzStar_top : G zStar ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hbound w₀ hw₀)
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E)
      hG.ne_bot hzStar_top).2 fun w hw ↦ ?_
    have hle := hbound w hw
    rw [← EReal.coe_toReal hzStar_top (hG.ne_bot zStar), EReal.coe_le_coe_iff] at hle
    rw [innerₗ_apply_apply]
    linarith
  have hbreg_sub :
      Tendsto (fun k ↦ H (z (m k + 1)) - H (z (m k)) -
          ⟪gradient H (z (m k)), z (m k + 1) - z (m k)⟫_ℝ) atTop (𝓝 0) :=
    hbreg_zero.comp hm_tendsto
  have hbreg_lim :
      Tendsto (fun k ↦ H (z (m k + 1)) - H (z (m k)) -
          ⟪gradient H (z (m k)), z (m k + 1) - z (m k)⟫_ℝ)
        atTop (𝓝 (H zStar - H uStar - ⟪gradient H uStar, zStar - uStar⟫_ℝ)) :=
    (((hH_diff.continuous.tendsto zStar).comp hzms_lim).sub
      ((hH_diff.continuous.tendsto uStar).comp hzm_lim)).sub
      (hgrad_lim.inner (hzms_lim.sub hzm_lim))
  have hbreg_eq : H zStar - H uStar - ⟪gradient H uStar, zStar - uStar⟫_ℝ = 0 :=
    tendsto_nhds_unique hbreg_lim hbreg_sub
  have hgrad_eq : gradient H zStar = gradient H uStar :=
    eq_gradient_of_convexOn_of_sub_inner_eq_zero hH_conv (hH_diff zStar) (hH_diff uStar) hbreg_eq
  rw [isDCCriticalPoint_iff_gradient_mem G hH_conv (hH_diff zStar), hgrad_eq]
  exact hu_mem

/-- **DCA cluster-point criticality under compact sublevel sets**: replaces the explicit compact
container `K` by compactness of the initial sublevel set `{x | dcObj G H x ≤ dcObj G H (z 0)}`. -/
theorem isDCCriticalPoint_of_tendsto_isDCASequence_sublevel [CompleteSpace E] {G : E → EReal}
    {H : E → ℝ} {z : ℕ → E} {zStar : E} (hG : InGamma0 G) (hH_conv : ConvexOn ℝ Set.univ H)
    (hH_diff : Differentiable ℝ H) (hz : IsDCASequence G H (gradient H) z) (hz0 : G (z 0) ≠ ⊤)
    (hsub : IsCompact {x : E | dcObj G H x ≤ dcObj G H (z 0)}) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_lim : Tendsto (fun k ↦ z (φ k)) atTop (𝓝 zStar)) :
    IsDCCriticalPoint G H zStar :=
  isDCCriticalPoint_of_tendsto_isDCASequence hG hH_conv hH_diff hz hz0 hsub
    (fun k ↦ antitone_dcObj_of_isDCASequence hH_conv
      (fun m ↦ (hH_diff (z m)).hasGradientAt) hz (Nat.zero_le k))
    hφ hz_lim

/-- **Existence of a DC critical cluster point under compact sublevel sets**: if the initial
sublevel set `{x | dcObj G H x ≤ dcObj G H (z 0)}` is compact, a DCA sequence admits at least one
convergent subsequence, and its limit is a DC critical point. -/
theorem exists_tendsto_isDCCriticalPoint_of_isCompact_sublevel [CompleteSpace E] {G : E → EReal}
    {H : E → ℝ} {z : ℕ → E} (hG : InGamma0 G) (hH_conv : ConvexOn ℝ Set.univ H)
    (hH_diff : Differentiable ℝ H) (hz : IsDCASequence G H (gradient H) z) (hz0 : G (z 0) ≠ ⊤)
    (hsub : IsCompact {x : E | dcObj G H x ≤ dcObj G H (z 0)}) :
    ∃ (zStar : E) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ z (φ k)) atTop (𝓝 zStar) ∧ IsDCCriticalPoint G H zStar := by
  have hzK : ∀ k, z k ∈ {x : E | dcObj G H x ≤ dcObj G H (z 0)} := fun k ↦
    antitone_dcObj_of_isDCASequence hH_conv (fun m ↦ (hH_diff (z m)).hasGradientAt) hz
      (Nat.zero_le k)
  obtain ⟨zStar, _, φ, hφ, hz_lim⟩ := hsub.isSeqCompact hzK
  exact ⟨zStar, φ, hφ, hz_lim,
    isDCCriticalPoint_of_tendsto_isDCASequence hG hH_conv hH_diff hz hz0 hsub hzK hφ hz_lim⟩

end DCAConvergence

/-! ### 3. Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

/-- **Positive nonsmooth nonconvex DC witness**: on `ℝ`, the objective
`dcObj G H x = |x| - (1 / 2) * x ^ 2` with `G(x) = |x| + (1 / 2) * x ^ 2 ∈ Γ₀(ℝ)` and
`H(x) = x ^ 2` is nonconvex, yet the explicit DCA sequence `3 / 4, 1 / 2, 0, 0, ...` stays in the
compact interval `[-1, 1]` and converges to the DC critical point `0`. -/
theorem exists_nonconvex_dc_convergent_witness :
    ∃ (G : ℝ → EReal) (H : ℝ → ℝ) (z : ℕ → ℝ),
      InGamma0 G ∧ ConvexOn ℝ Set.univ H ∧ Differentiable ℝ H ∧
        ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ (dcObj G H x).toReal) ∧
        IsDCASequence G H (gradient H) z ∧ G (z 0) ≠ ⊤ ∧
        (∀ k, z k ∈ Icc (-1 : ℝ) 1) ∧ Tendsto z atTop (𝓝 (0 : ℝ)) ∧
        IsDCCriticalPoint G H (0 : ℝ) := by
  let gReal : ℝ → ℝ := fun x ↦ |x| + (1 / 2 : ℝ) * x ^ 2
  let G : ℝ → EReal := fun x ↦ (gReal x : EReal)
  let H : ℝ → ℝ := fun x ↦ x ^ 2
  let z : ℕ → ℝ
    | 0 => 3 / 4
    | 1 => 1 / 2
    | _ + 2 => 0
  have hH_conv : ConvexOn ℝ Set.univ H := by
    convert (convexOn_univ_norm (E := ℝ)).pow (fun _ _ ↦ norm_nonneg _) 2 using 1
    ext x
    simp [H, Real.norm_eq_abs]
  have hg_conv : ConvexOn ℝ Set.univ gReal :=
    (convexOn_univ_norm (E := ℝ)).add (hH_conv.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hg_cont : Continuous gReal := by fun_prop
  have hG : InGamma0 G := by
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous, ?_⟩
    simpa only [G, mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg_conv
  have hH_diff : Differentiable ℝ H := fun x ↦ ((hasDerivAt_pow 2 x).differentiableAt)
  have hH_grad : ∀ y : ℝ, gradient H y = 2 * y := fun y ↦ by
    have hd : HasDerivAt H (2 * y) y := by
      convert hasDerivAt_pow 2 y using 1
      ring
    exact hd.hasGradientAt.gradient
  have hnonconv : ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ (dcObj G H x).toReal) := by
    intro hc
    have hmid := hc.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add, dcObj_apply, G, gReal, H,
      ← EReal.coe_sub, EReal.toReal_coe] at hmid
    norm_num at hmid
  have hz_seq : IsDCASequence G H (gradient H) z := by
    intro k
    rw [isMinOn_iff]
    intro x _
    rw [dcMajorizer_apply, dcMajorizer_apply, hH_grad]
    simp only [G, gReal, H, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    match k with
    | 0 =>
      dsimp only [z]
      nlinarith [le_abs_self x, sq_nonneg (x - 1 / 2)]
    | 1 =>
      dsimp only [z]
      nlinarith [le_abs_self x, sq_nonneg x]
    | _ + 2 =>
      dsimp only [z]
      nlinarith [abs_nonneg x, sq_nonneg x]
  have hzK : ∀ k, z k ∈ Icc (-1 : ℝ) 1 := fun k ↦ by
    match k with
    | 0 => dsimp only [z]; norm_num
    | 1 => dsimp only [z]; norm_num
    | _ + 2 => dsimp only [z]; norm_num
  have hlim : Tendsto z atTop (𝓝 (0 : ℝ)) :=
    tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rfl
  have hcrit : IsDCCriticalPoint G H (0 : ℝ) :=
    isDCCriticalPoint_of_tendsto_isDCASequence hG hH_conv hH_diff hz_seq (EReal.coe_ne_top _)
      isCompact_Icc hzK strictMono_id hlim
  exact ⟨G, H, z, hG, hH_conv, hH_diff, hnonconv, hz_seq, EReal.coe_ne_top _, hzK, hlim, hcrit⟩

/-- **Positive coercive double-well DC witness (compact sublevel)**: on `ℝ`, the coercive
objective `dcObj G H x = (1 / 4) * x ^ 4 - (1 / 2) * x ^ 2` with
`G(x) = (1 / 4) * x ^ 4 + (1 / 2) * x ^ 2` and `H(x) = x ^ 2` is nonconvex, has compact initial
sublevel set `{x | dcObj G H x ≤ dcObj G H 1}`, and admits the stationary DCA trajectory
`z k = 1` converging to the DC critical point `1`. -/
theorem exists_coercive_nonconvex_dc_sublevel_witness :
    ∃ (G : ℝ → EReal) (H : ℝ → ℝ) (z : ℕ → ℝ),
      InGamma0 G ∧ ConvexOn ℝ Set.univ H ∧ Differentiable ℝ H ∧
        ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ (dcObj G H x).toReal) ∧
        IsCompact {x : ℝ | dcObj G H x ≤ dcObj G H (z 0)} ∧
        IsDCASequence G H (gradient H) z ∧ G (z 0) ≠ ⊤ ∧
        Tendsto z atTop (𝓝 (1 : ℝ)) ∧ IsDCCriticalPoint G H (1 : ℝ) := by
  let gReal : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x ^ 4 + (1 / 2 : ℝ) * x ^ 2
  let G : ℝ → EReal := fun x ↦ (gReal x : EReal)
  let H : ℝ → ℝ := fun x ↦ x ^ 2
  let z : ℕ → ℝ := fun _ ↦ 1
  have hH_conv : ConvexOn ℝ Set.univ H := by
    convert (convexOn_univ_norm (E := ℝ)).pow (fun _ _ ↦ norm_nonneg _) 2 using 1
    ext x
    simp [H, Real.norm_eq_abs]
  have hg_conv : ConvexOn ℝ Set.univ gReal := by
    have h4 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 4) := by
      convert (convexOn_univ_norm (E := ℝ)).pow (fun _ _ ↦ norm_nonneg _) 4 using 1
      ext x
      simp only [Pi.pow_apply, Real.norm_eq_abs]
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    exact (h4.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)).add
      (hH_conv.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hG : InGamma0 G := by
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp (by fun_prop : Continuous gReal)).lowerSemicontinuous, ?_⟩
    simpa only [G, mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg_conv
  have hH_diff : Differentiable ℝ H := fun x ↦ ((hasDerivAt_pow 2 x).differentiableAt)
  have hH_grad : ∀ y : ℝ, gradient H y = 2 * y := fun y ↦ by
    have hd : HasDerivAt H (2 * y) y := by
      convert hasDerivAt_pow 2 y using 1
      ring
    exact hd.hasGradientAt.gradient
  have hnonconv : ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ (dcObj G H x).toReal) := by
    intro hc
    have hmid := hc.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, dcObj_apply, G, gReal, H, ← EReal.coe_sub, EReal.toReal_coe] at hmid
    norm_num at hmid
  have hsub_eq : {x : ℝ | dcObj G H x ≤ dcObj G H (z 0)} = ({-1, 1} : Set ℝ) := by
    ext x
    simp only [mem_ofPred_eq, dcObj_apply, G, gReal, H, z, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hle
      have hsq1 : (x ^ 2 - 1) ^ 2 ≤ 0 := by linarith
      have hsq0 : x ^ 2 = 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq1 (sq_nonneg _)))
      exact eq_or_eq_neg_of_sq_eq_sq x 1 (by linarith) |>.symm
    · rintro (rfl | rfl) <;> norm_num
  have hsub : IsCompact {x : ℝ | dcObj G H x ≤ dcObj G H (z 0)} := by
    rw [hsub_eq]
    exact (Set.finite_singleton (1 : ℝ)).insert (-1) |>.isCompact
  have hz_seq : IsDCASequence G H (gradient H) z := by
    intro k
    rw [isMinOn_iff]
    intro x _
    rw [dcMajorizer_apply, dcMajorizer_apply, hH_grad]
    simp only [G, gReal, H, z, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    have hpoly : (1 / 4 : ℝ) * x ^ 4 + (1 / 2 : ℝ) * x ^ 2 - (1 ^ 2 + (x - 1) * (2 * 1)) -
        ((1 / 4 : ℝ) * 1 ^ 4 + (1 / 2 : ℝ) * 1 ^ 2 - (1 ^ 2 + (1 - 1) * (2 * 1))) =
        (1 / 4 : ℝ) * (x - 1) ^ 2 * ((x + 1) ^ 2 + 4) := by ring
    have hnn : 0 ≤ (1 / 4 : ℝ) * (x - 1) ^ 2 * ((x + 1) ^ 2 + 4) := by positivity
    linarith
  have hlim : Tendsto z atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
  have hcrit : IsDCCriticalPoint G H (1 : ℝ) :=
    isDCCriticalPoint_of_tendsto_isDCASequence_sublevel hG hH_conv hH_diff hz_seq
      (EReal.coe_ne_top _) hsub strictMono_id hlim
  exact ⟨G, H, z, hG, hH_conv, hH_diff, hnonconv, hsub, hz_seq, EReal.coe_ne_top _, hlim, hcrit⟩

/-- **Negative witness on any nontrivial real Hilbert space**: flipping the sign of the tangent
term in `dcMajorizer` to the affine minorizer `x ↦ G x - (H y - ⟪gradient H y, x - y⟫_ℝ)` breaks
both global majorization (`¬ ∀ x, dcObj G H x ≤ ...`) and objective descent at a global minimizer.
-/
theorem exists_sign_flipped_minorizer_counterexample {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (G : E → EReal) (H : E → ℝ) (y x' : E),
      InGamma0 G ∧ ConvexOn ℝ Set.univ H ∧ Differentiable ℝ H ∧
      let minorizer := fun y x ↦ G x - ((H y - ⟪gradient H y, x - y⟫_ℝ : ℝ) : EReal)
      (¬ ∀ x : E, dcObj G H x ≤ minorizer y x) ∧
      IsMinOn (minorizer y) Set.univ x' ∧
      dcObj G H y < dcObj G H x' := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu)
  let G : E → EReal := fun x ↦ (2 : EReal) * VariationalAnalysis.halfNormSq (x - u)
  let H : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hG_eq : ∀ w : E, G w = ((‖w - u‖ ^ 2 : ℝ) : EReal) := fun w ↦ by
    dsimp only [G, VariationalAnalysis.halfNormSq_apply]
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    ring
  have hG : InGamma0 G := (VariationalAnalysis.inGamma0_halfNormSq.comp_sub u).smul_pos zero_lt_two
  have hH_conv : ConvexOn ℝ Set.univ H :=
    ((convexOn_univ_norm (E := E)).pow (fun _ _ ↦ norm_nonneg _) 2).smul (by norm_num)
  have hH_grad : ∀ v : E, HasGradientAt H v v := fun v ↦ by
    simpa only [H, add_zero, one_smul] using
      TauCeti.hasGradientAt_mul_norm_sq_add (E := E) (a := 1) (c := 0) v
  have hH_diff : Differentiable ℝ H := fun v ↦ (hH_grad v).differentiableAt
  have hgrad_eq : ∀ v : E, gradient H v = v := fun v ↦ (hH_grad v).gradient
  have hH0 : H 0 = 0 := by simp [H]
  have hH2u : H ((2 : ℝ) • u) = 2 * ‖u‖ ^ 2 := by
    simp [H, norm_smul]
    ring
  have hG0 : G 0 = ((‖u‖ ^ 2 : ℝ) : EReal) := by rw [hG_eq, zero_sub, norm_neg]
  refine ⟨G, H, (2 : ℝ) • u, 0, hG, hH_conv, hH_diff, ?_, ?_, ?_⟩
  · intro hmaj
    have h0 := hmaj 0
    have hinner : ⟪gradient H ((2 : ℝ) • u), 0 - (2 : ℝ) • u⟫_ℝ = -4 * ‖u‖ ^ 2 := by
      rw [hgrad_eq, zero_sub, inner_neg_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    dsimp only at h0
    rw [dcObj_apply, hG0, hH0, hH2u, hinner, ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at h0
    linarith
  · rw [isMinOn_iff]
    intro x _
    have hGx : G x = ((‖x - u‖ ^ 2 : ℝ) : EReal) := hG_eq x
    have hmin_0 :
        H ((2 : ℝ) • u) - ⟪gradient H ((2 : ℝ) • u), (0 : E) - (2 : ℝ) • u⟫_ℝ = 6 * ‖u‖ ^ 2 := by
      rw [hgrad_eq, hH2u, zero_sub, inner_neg_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    have hmin_x :
        H ((2 : ℝ) • u) - ⟪gradient H ((2 : ℝ) • u), x - (2 : ℝ) • u⟫_ℝ =
          6 * ‖u‖ ^ 2 - 2 * ⟪u, x⟫_ℝ := by
      simp only [hgrad_eq, hH2u, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    dsimp only
    rw [hG0, hGx, hmin_0, hmin_x, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hnorm : ‖x - u‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real x u
    rw [real_inner_comm] at hnorm
    linarith [sq_nonneg ‖x‖]
  · have hG2u : G ((2 : ℝ) • u) = ((‖u‖ ^ 2 : ℝ) : EReal) := by
      rw [hG_eq, show (2 : ℝ) • u - u = u by module]
    rw [dcObj_apply, dcObj_apply, hG2u, hG0, hH2u, hH0, ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.coe_lt_coe_iff]
    linarith

end Witnesses

end Optimization
