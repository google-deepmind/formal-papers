module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# McShane–Whitney Hölder Envelopes and Quantitative Radial Mollifier Blowup

Global McShane–Whitney $\alpha$-Hölder envelope extensions on pseudo-metric spaces (`Metric`) and
Haar-rescaled radial convolution mollification with quantitative $C^0$, $C^1$, and $C^2$ Hölder
blowup rates and quadratic Hessian compensation on finite-dimensional real inner product spaces
(`MeasureTheory`).

## Main declarations

* `Metric.holderSupEnvelope`, `Metric.holderInfEnvelope`, `Metric.clippedHolderSupEnvelope`,
  `Metric.holderWith_holderSupEnvelope`, `Metric.holderWith_holderInfEnvelope`,
  `Metric.holderWith_clippedHolderSupEnvelope`: McShane–Whitney $(\kappa, \alpha)$-Hölder envelopes
  and global $(\kappa, \alpha)$-Hölder extension ($0 \le \alpha \le 1$).
* `MeasureTheory.rescaledMollifier`, `MeasureTheory.radialMollification`,
  `MeasureTheory.radialSmoothBump`, `MeasureTheory.normalizedRadialBump`,
  `MeasureTheory.integral_rescaledMollifier`, `MeasureTheory.radialMollification_comm`:
  Haar-rescaled radial mollification, normalized bump, mass conservation, orthogonal invariance,
  $L\delta$ Lipschitz rate, and double-mollification commutativity on $L^1(E)$.
* `HasCompactSupport.integral_fderiv_eq_zero`, `MeasureTheory.mollifierFirstDerivConst`,
  `MeasureTheory.mollifierSecondDerivConst`, `MeasureTheory.mollifierFirstDerivConst_pos`,
  `MeasureTheory.mollifierSecondDerivConst_pos`: vanishing integrated derivative under compact
  support and strict positivity $C_1(\varphi), C_2(\varphi) > 0$ on nontrivial spaces.
* `MeasureTheory.abs_radialMollification_sub_le_of_holderOnWith`,
  `MeasureTheory.fderiv_radialMollification_eq_integral_sub`,
  `MeasureTheory.norm_fderiv_radialMollification_le_of_holderOnWith`,
  `MeasureTheory.fderiv_fderiv_radialMollification_eq_integral_sub`,
  `MeasureTheory.norm_iteratedFDeriv_two_radialMollification_le_of_holderOnWith`,
  `MeasureTheory.iteratedFDeriv_two_radialMollification_add_norm_sq_nonneg`: quantitative
  $O(\delta^\alpha)$, $O(\delta^{\alpha - 1})$, $O(\delta^{\alpha - 2})$ bounds and Hessian
  compensation.

## References

* Francesco Calabrò, Gianluca Fabiani, Constantinos Siettos, *Extreme learning machine
  collocation for the numerical solution of elliptic PDEs with sharp gradients*,
  arXiv:2012.05871 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

/-! ### Section 1: McShane–Whitney $\alpha$-Hölder envelopes on pseudo-metric spaces -/

namespace Metric

open Set
open scoped NNReal

section Envelopes
variable {X : Type*} [PseudoMetricSpace X] {κ α : ℝ≥0} {S : Set X} {u u₁ u₂ : X → ℝ} {M : ℝ}

/-- McShane–Whitney $(\kappa, \alpha)$-Hölder supremum envelope on $X$. -/
def holderSupEnvelope (κ α : ℝ≥0) (S : Set X) (u : X → ℝ) (x : X) : ℝ :=
  sSup ((fun y ↦ u y - κ * dist x y ^ (α : ℝ)) '' S)

/-- Definitional formula for `Metric.holderSupEnvelope`. -/
theorem holderSupEnvelope_def (κ α : ℝ≥0) (S : Set X) (u : X → ℝ) :
    holderSupEnvelope κ α S u = fun x ↦ sSup ((fun y ↦ u y - κ * dist x y ^ (α : ℝ)) '' S) := by
  rfl

/-- Pointwise evaluation of `Metric.holderSupEnvelope`. -/
@[simp, grind =] theorem holderSupEnvelope_apply (κ α : ℝ≥0) (S : Set X) (u : X → ℝ) (x : X) :
    holderSupEnvelope κ α S u x = sSup ((fun y ↦ u y - κ * dist x y ^ (α : ℝ)) '' S) := by rfl

/-- McShane–Whitney $(\kappa, \alpha)$-Hölder infimum envelope on $X$. -/
def holderInfEnvelope (κ α : ℝ≥0) (S : Set X) (u : X → ℝ) (x : X) : ℝ :=
  sInf ((fun y ↦ u y + κ * dist x y ^ (α : ℝ)) '' S)

/-- Definitional formula for `Metric.holderInfEnvelope`. -/
theorem holderInfEnvelope_def (κ α : ℝ≥0) (S : Set X) (u : X → ℝ) :
    holderInfEnvelope κ α S u = fun x ↦ sInf ((fun y ↦ u y + κ * dist x y ^ (α : ℝ)) '' S) := by
  rfl

/-- Pointwise evaluation of `Metric.holderInfEnvelope`. -/
@[simp, grind =] theorem holderInfEnvelope_apply (κ α : ℝ≥0) (S : Set X) (u : X → ℝ) (x : X) :
    holderInfEnvelope κ α S u x = sInf ((fun y ↦ u y + κ * dist x y ^ (α : ℝ)) '' S) := by rfl

/-- $[-M, M]$-clipped McShane–Whitney $(\kappa, \alpha)$-Hölder supremum envelope. -/
def clippedHolderSupEnvelope (M : ℝ) (κ α : ℝ≥0) (S : Set X) (u : X → ℝ) (x : X) : ℝ :=
  max (-M) (min M (holderSupEnvelope κ α S u x))

/-- Definitional formula for `Metric.clippedHolderSupEnvelope`. -/
theorem clippedHolderSupEnvelope_def (M : ℝ) (κ α : ℝ≥0) (S : Set X) (u : X → ℝ) :
    clippedHolderSupEnvelope M κ α S u =
      fun x ↦ max (-M) (min M (holderSupEnvelope κ α S u x)) := by rfl

/-- Pointwise evaluation of `Metric.clippedHolderSupEnvelope`. -/
@[simp, grind =]
theorem clippedHolderSupEnvelope_apply (M : ℝ) (κ α : ℝ≥0) (S : Set X) (u : X → ℝ) (x : X) :
    clippedHolderSupEnvelope M κ α S u x = max (-M) (min M (holderSupEnvelope κ α S u x)) := by rfl

private lemma dist_rpow_le_add (hα : α ≤ 1) (x a b : X) :
    dist a b ^ (α : ℝ) ≤ dist x a ^ (α : ℝ) + dist x b ^ (α : ℝ) :=
  (Real.rpow_le_rpow dist_nonneg (dist_comm x a ▸ dist_triangle a x b) α.coe_nonneg).trans
    (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg α.coe_nonneg (NNReal.coe_le_coe.mpr hα))

private lemma holderOnWith_neg_of_holderOnWith (hu : HolderOnWith κ α u S) :
    HolderOnWith κ α (fun y ↦ -u y) S :=
  HolderOnWith.of_dist_le fun x hx y hy ↦ by
    simpa [Real.dist_eq, abs_sub_comm, dist_comm] using hu.dist_le hy hx

/-- Upper boundedness of $\{u(y) - \kappa\, d(x, y)^\alpha : y \in S\}$ for $\alpha \le 1$. -/
theorem bddAbove_holderSupEnvelope_image (hα : α ≤ 1) (hu : HolderOnWith κ α u S) (x : X) :
    BddAbove ((fun y ↦ u y - κ * dist x y ^ (α : ℝ)) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  · refine ⟨u y₀ + κ * dist x y₀ ^ (α : ℝ), fun _ ⟨y, hy, hy_eq⟩ ↦ ?_⟩
    have hd := hu.dist_le hy hy₀; rw [Real.dist_eq] at hd
    linarith [hy_eq, (le_abs_self _).trans hd,
      mul_le_mul_of_nonneg_left (dist_rpow_le_add hα x y y₀) κ.coe_nonneg]

/-- Duality $\underline{u}_{\kappa, \alpha, S}(x) = -\overline{(-u)}_{\kappa, \alpha, S}(x)$. -/
theorem holderInfEnvelope_eq_neg_holderSupEnvelope (κ α : ℝ≥0) (S : Set X) (u : X → ℝ) (x : X) :
    holderInfEnvelope κ α S u x = -holderSupEnvelope κ α S (fun y ↦ -u y) x := by
  rw [holderInfEnvelope_apply, holderSupEnvelope_apply, Real.sInf_def]; congr 2; ext t
  simp only [Set.mem_neg, Set.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, by linarith⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, by linarith⟩⟩

/-- Lower boundedness of $\{u(y) + \kappa\, d(x, y)^\alpha : y \in S\}$ for $\alpha \le 1$. -/
theorem bddBelow_holderInfEnvelope_image (hα : α ≤ 1) (hu : HolderOnWith κ α u S) (x : X) :
    BddBelow ((fun y ↦ u y + κ * dist x y ^ (α : ℝ)) '' S) := by
  obtain ⟨B, hB⟩ := bddAbove_holderSupEnvelope_image hα (holderOnWith_neg_of_holderOnWith hu) x
  exact ⟨-B, fun _ ⟨y, hy, hy_eq⟩ ↦ by linarith [hy_eq, hB (mem_image_of_mem _ hy)]⟩

/-- Lower bound $u(y) - \kappa\, d(x, y)^\alpha \le \overline{u}_{\kappa, \alpha, S}(x)$ on $S$. -/
theorem le_holderSupEnvelope_of_mem (hα : α ≤ 1) (hu : HolderOnWith κ α u S) {y : X} (hy : y ∈ S)
    (x : X) : u y - κ * dist x y ^ (α : ℝ) ≤ holderSupEnvelope κ α S u x :=
  le_csSup (bddAbove_holderSupEnvelope_image hα hu x) (mem_image_of_mem _ hy)

/-- Upper bound $\underline{u}_{\kappa, \alpha, S}(x) \le u(y) + \kappa\, d(x, y)^\alpha$ on $S$. -/
theorem holderInfEnvelope_le_of_mem (hα : α ≤ 1) (hu : HolderOnWith κ α u S) {y : X} (hy : y ∈ S)
    (x : X) : holderInfEnvelope κ α S u x ≤ u y + κ * dist x y ^ (α : ℝ) :=
  csInf_le (bddBelow_holderInfEnvelope_image hα hu x) (mem_image_of_mem _ hy)

/-- Exact agreement $\overline{u}_{\kappa, \alpha, S}(x) = u(x)$ on $S$ when $0 < \alpha \le 1$. -/
theorem holderSupEnvelope_eq_of_mem (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : HolderOnWith κ α u S)
    {x : X} (hx : x ∈ S) : holderSupEnvelope κ α S u x = u x := by
  refine le_antisymm (csSup_le (Nonempty.image _ ⟨x, hx⟩) fun _ ⟨y, hy, hy_eq⟩ ↦ ?_) ?_
  · have hd := hu.dist_le hy hx; rw [Real.dist_eq, dist_comm y x] at hd
    linarith [hy_eq, (le_abs_self _).trans hd]
  · simpa [Real.zero_rpow (NNReal.coe_pos.mpr hα0).ne'] using
      le_holderSupEnvelope_of_mem hα1 hu hx x

/-- Exact agreement $\underline{u}_{\kappa, \alpha, S}(x) = u(x)$ on $S$ when $0 < \alpha \le 1$. -/
theorem holderInfEnvelope_eq_of_mem (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : HolderOnWith κ α u S)
    {x : X} (hx : x ∈ S) : holderInfEnvelope κ α S u x = u x := by
  rw [holderInfEnvelope_eq_neg_holderSupEnvelope,
    holderSupEnvelope_eq_of_mem hα0 hα1 (holderOnWith_neg_of_holderOnWith hu) hx, neg_neg]

/-- Envelope ordering $\overline{u}_{\kappa, \alpha, S}(x) \le \underline{u}_{\kappa, \alpha, S}(x)$
on nonempty $S$ for $\alpha \le 1$. -/
theorem holderSupEnvelope_le_holderInfEnvelope (hS : S.Nonempty) (hα : α ≤ 1)
    (hu : HolderOnWith κ α u S) (x : X) :
    holderSupEnvelope κ α S u x ≤ holderInfEnvelope κ α S u x := by
  refine csSup_le (hS.image _) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ le_csInf (hS.image _) ?_
  rintro _ ⟨z, hz, rfl⟩; have hd := hu.dist_le hy hz; rw [Real.dist_eq] at hd
  linarith [(le_abs_self _).trans hd,
    mul_le_mul_of_nonneg_left (dist_rpow_le_add hα x y z) κ.coe_nonneg]

/-- Monotonicity of `Metric.holderSupEnvelope` on nonempty $S$ ($\alpha \le 1$). -/
theorem holderSupEnvelope_mono (hS : S.Nonempty) (hα : α ≤ 1) (hu₂ : HolderOnWith κ α u₂ S)
    (h12 : ∀ y ∈ S, u₁ y ≤ u₂ y) (x : X) :
    holderSupEnvelope κ α S u₁ x ≤ holderSupEnvelope κ α S u₂ x :=
  csSup_le (hS.image _) fun _ ⟨y, hy, hy_eq⟩ ↦
    hy_eq ▸ (sub_le_sub_right (h12 y hy) _).trans (le_holderSupEnvelope_of_mem hα hu₂ hy x)

/-- Monotonicity of `Metric.holderInfEnvelope` on nonempty $S$ ($\alpha \le 1$). -/
theorem holderInfEnvelope_mono (hS : S.Nonempty) (hα : α ≤ 1) (hu₁ : HolderOnWith κ α u₁ S)
    (h12 : ∀ y ∈ S, u₁ y ≤ u₂ y) (x : X) :
    holderInfEnvelope κ α S u₁ x ≤ holderInfEnvelope κ α S u₂ x := by
  rw [holderInfEnvelope_eq_neg_holderSupEnvelope, holderInfEnvelope_eq_neg_holderSupEnvelope,
    neg_le_neg_iff]
  exact holderSupEnvelope_mono hS hα (holderOnWith_neg_of_holderOnWith hu₁)
    (fun y hy ↦ neg_le_neg (h12 y hy)) x

/-- Monotonicity of `Metric.clippedHolderSupEnvelope` on nonempty $S$ ($\alpha \le 1$). -/
theorem clippedHolderSupEnvelope_mono (M : ℝ) (hS : S.Nonempty) (hα : α ≤ 1)
    (hu₂ : HolderOnWith κ α u₂ S) (h12 : ∀ y ∈ S, u₁ y ≤ u₂ y) (x : X) :
    clippedHolderSupEnvelope M κ α S u₁ x ≤ clippedHolderSupEnvelope M κ α S u₂ x :=
  max_le_max le_rfl (min_le_min le_rfl (holderSupEnvelope_mono hS hα hu₂ h12 x))

/-- Global $(\kappa, \alpha)$-Hölder continuity of `Metric.holderSupEnvelope` on $X$. -/
theorem holderWith_holderSupEnvelope (hS : S.Nonempty) (hα : α ≤ 1) (hu : HolderOnWith κ α u S) :
    HolderWith κ α (holderSupEnvelope κ α S u) := by
  have h_one : ∀ x₁ x₂ : X, holderSupEnvelope κ α S u x₁ - holderSupEnvelope κ α S u x₂ ≤
      κ * dist x₁ x₂ ^ (α : ℝ) := fun x₁ x₂ ↦
    sub_le_iff_le_add.mpr <| csSup_le (hS.image _) fun _ ⟨y, hy, hy_eq⟩ ↦ by
      linarith [hy_eq, le_holderSupEnvelope_of_mem hα hu hy x₂,
        mul_le_mul_of_nonneg_left (dist_rpow_le_add hα x₁ x₂ y) κ.coe_nonneg]
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x₁ _ x₂ _ ↦ ?_)
  rw [Real.dist_eq, abs_le]
  exact ⟨by have h := h_one x₂ x₁; rw [dist_comm] at h; linarith, h_one x₁ x₂⟩

/-- Global $(\kappa, \alpha)$-Hölder continuity of `Metric.holderInfEnvelope` on $X$. -/
theorem holderWith_holderInfEnvelope (hS : S.Nonempty) (hα : α ≤ 1) (hu : HolderOnWith κ α u S) :
    HolderWith κ α (holderInfEnvelope κ α S u) := by
  have hsup := holderWith_holderSupEnvelope hS hα (holderOnWith_neg_of_holderOnWith hu)
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x₁ _ x₂ _ ↦ ?_)
  rw [holderInfEnvelope_eq_neg_holderSupEnvelope, holderInfEnvelope_eq_neg_holderSupEnvelope]
  simpa [Real.dist_eq, abs_sub_comm, dist_comm] using hsup.dist_le x₂ x₁

/-- Uniform $L^\infty$ bound $|\overline{u}_{\kappa, \alpha, S}^{[M]}(x)| \le M$ for $M \ge 0$. -/
theorem abs_clippedHolderSupEnvelope_le (hM : 0 ≤ M) (κ α : ℝ≥0) (S : Set X) (u : X → ℝ) (x : X) :
    |clippedHolderSupEnvelope M κ α S u x| ≤ M := by
  rw [clippedHolderSupEnvelope_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Agreement $\overline{u}_{\kappa, \alpha, S}^{[M]}(x) = u(x)$ when $x \in S$, $|u x| \le M$. -/
theorem clippedHolderSupEnvelope_eq_of_mem (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : HolderOnWith κ α u S)
    {x : X} (hx : x ∈ S) (hM : |u x| ≤ M) : clippedHolderSupEnvelope M κ α S u x = u x := by
  rw [clippedHolderSupEnvelope_apply, holderSupEnvelope_eq_of_mem hα0 hα1 hu hx]
  obtain ⟨h1, h2⟩ := abs_le.mp hM; rw [min_eq_right h2, max_eq_right h1]

/-- Global $(\kappa, \alpha)$-Hölder continuity of `Metric.clippedHolderSupEnvelope` on $X$. -/
theorem holderWith_clippedHolderSupEnvelope (M : ℝ) (hS : S.Nonempty) (hα : α ≤ 1)
    (hu : HolderOnWith κ α u S) : HolderWith κ α (clippedHolderSupEnvelope M κ α S u) := by
  have h_clip : HolderWith 1 1 (fun t : ℝ ↦ max (-M) (min M t)) :=
    ((LipschitzWith.id.const_min M).const_max (-M)).holderWith
  have h_eq : clippedHolderSupEnvelope M κ α S u =
      (fun t : ℝ ↦ max (-M) (min M t)) ∘ holderSupEnvelope κ α S u := by ext x; simp
  simpa [h_eq] using h_clip.comp (holderWith_holderSupEnvelope hS hα hu)

end Envelopes
end Metric

/-! ### Section 2: Haar-rescaled radial mollification and quantitative $C^0/C^1/C^2$ blowup -/

/-- Any compactly supported $C^1$ map $f : G \to F$ on a real normed group with an $s$-finite,
locally finite, left- and negation-invariant Borel measure has $\int_G Df(y)\,\mathrm{d}\mu = 0$. -/
theorem _root_.HasCompactSupport.integral_fderiv_eq_zero {G F : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G] {μ : MeasureTheory.Measure G}
    [MeasureTheory.SFinite μ] [MeasureTheory.IsLocallyFiniteMeasure μ] [μ.IsAddLeftInvariant]
    [μ.IsNegInvariant] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G → F}
    (hf_supp : HasCompactSupport f) (hf_diff : ContDiff ℝ 1 f) : ∫ y : G, fderiv ℝ f y ∂μ = 0 := by
  open scoped Convolution in
  let L : F →L[ℝ] ℝ →L[ℝ] F := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip
  have h_conv : (f ⋆[L, μ] fun _ : G ↦ (1 : ℝ)) = fun _ : G ↦ ∫ y : G, f y ∂μ := by
    ext x; simp [MeasureTheory.convolution_def, L]
  have h_eq0 := (hf_supp.hasFDerivAt_convolution_left L hf_diff
    (MeasureTheory.locallyIntegrable_const (1 : ℝ)) 0).unique
    (h_conv ▸ hasFDerivAt_const (∫ y : G, f y ∂μ) (0 : G))
  have h_eval : ((fderiv ℝ f) ⋆[L.precompL G, μ] fun _ : G ↦ (1 : ℝ)) 0 =
      ∫ y : G, fderiv ℝ f y ∂μ := by
    rw [MeasureTheory.convolution_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); ext v; simp [L]
  rwa [h_eval] at h_eq0

namespace MeasureTheory

open Set Filter Metric Topology ContinuousLinearMap
open scoped ContDiff NNReal ENNReal Convolution

section NormedBump
variable {E : Type*} [NormedAddCommGroup E]

/-- Canonical radial bump $\Phi_E(x) = \gamma(1 - \|x\|^2)$ using `expNegInvGlue`. -/
def radialSmoothBump (x : E) : ℝ := expNegInvGlue (1 - ‖x‖ ^ 2)

/-- Definitional formula for `MeasureTheory.radialSmoothBump`. -/
theorem radialSmoothBump_def : (radialSmoothBump : E → ℝ) = fun x ↦ expNegInvGlue (1 - ‖x‖ ^ 2) :=
  by rfl

/-- Pointwise evaluation of `MeasureTheory.radialSmoothBump`. -/
@[simp, grind =] theorem radialSmoothBump_apply (x : E) :
    radialSmoothBump x = expNegInvGlue (1 - ‖x‖ ^ 2) := by rfl

/-- Pointwise nonnegativity of `MeasureTheory.radialSmoothBump`. -/
theorem radialSmoothBump_nonneg (x : E) : 0 ≤ radialSmoothBump x := expNegInvGlue.nonneg _

/-- `MeasureTheory.radialSmoothBump` vanishes whenever $\|x\| \ge 1$. -/
theorem radialSmoothBump_eq_zero_of_one_le_norm {x : E} (hx : 1 ≤ ‖x‖) : radialSmoothBump x = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith [norm_nonneg x])

/-- Strict positivity $\Phi_E(0) > 0$ at the origin. -/
theorem radialSmoothBump_pos_at_zero : 0 < radialSmoothBump (0 : E) := by
  have h0 : radialSmoothBump (0 : E) = Real.exp (-1) := by simp [expNegInvGlue]
  exact h0 ▸ Real.exp_pos (-1)

/-- Evenness $\Phi_E(-x) = \Phi_E(x)$ of `MeasureTheory.radialSmoothBump`. -/
theorem radialSmoothBump_neg (x : E) : radialSmoothBump (-x) = radialSmoothBump x := by simp

end NormedBump

section InnerProductKernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : E → ℝ} {δ : ℝ}

/-- $C^n$ smoothness ($n \in \mathbb{N}_\infty$) of `MeasureTheory.radialSmoothBump` on $E$. -/
theorem contDiff_radialSmoothBump {n : ℕ∞} : ContDiff ℝ n (radialSmoothBump : E → ℝ) := by
  have h : ContDiff ℝ ∞ (radialSmoothBump : E → ℝ) := by
    rw [radialSmoothBump_def]
    exact (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).comp (contDiff_norm_sq ℝ)
  exact h.of_le (WithTop.coe_le_coe.mpr le_top)

/-- Orthogonal invariance of `radialSmoothBump` under $O : E \simeq_{\mathrm{li}} E$. -/
theorem radialSmoothBump_comp_linearIsometryEquiv (O : E ≃ₗᵢ[ℝ] E) (x : E) :
    radialSmoothBump (O x) = radialSmoothBump x := by simp

/-- Rescaled mollifier kernel $\varphi_\delta(x) = \delta^{-\dim E} \varphi(\delta^{-1} x)$. -/
def rescaledMollifier (φ : E → ℝ) (δ : ℝ) (x : E) : ℝ :=
  δ ^ (-(Module.finrank ℝ E : ℝ)) * φ (δ⁻¹ • x)

/-- Definitional formula for `MeasureTheory.rescaledMollifier`. -/
theorem rescaledMollifier_def (φ : E → ℝ) (δ : ℝ) :
    rescaledMollifier φ δ = fun x ↦ δ ^ (-(Module.finrank ℝ E : ℝ)) * φ (δ⁻¹ • x) := by rfl

/-- Pointwise evaluation of `MeasureTheory.rescaledMollifier`. -/
@[simp, grind =] theorem rescaledMollifier_apply (φ : E → ℝ) (δ : ℝ) (x : E) :
    rescaledMollifier φ δ x = δ ^ (-(Module.finrank ℝ E : ℝ)) * φ (δ⁻¹ • x) := by rfl

/-- At unit scale $\delta = 1$, `MeasureTheory.rescaledMollifier` equals $\varphi$. -/
theorem rescaledMollifier_one (φ : E → ℝ) : rescaledMollifier φ 1 = φ := by ext x; simp

/-- Nonnegativity of `MeasureTheory.rescaledMollifier` for $\delta \ge 0$ and $\varphi \ge 0$. -/
theorem rescaledMollifier_nonneg (hδ : 0 ≤ δ) (hφ : ∀ y, 0 ≤ φ y) (x : E) :
    0 ≤ rescaledMollifier φ δ x := mul_nonneg (Real.rpow_nonneg hδ _) (hφ _)

/-- Vanishing $\varphi_\delta(x) = 0$ for $\|x\| \ge \delta$ when $\varphi = 0$ outside $B_1(0)$. -/
theorem rescaledMollifier_eq_zero_of_le_norm (hδ : 0 < δ) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0)
    {x : E} (hx : δ ≤ ‖x‖) : rescaledMollifier φ δ x = 0 := by
  have h_norm : 1 ≤ ‖δ⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]; exact (one_le_inv_mul₀ hδ).mpr hx
  rw [rescaledMollifier_apply, hφ_supp _ h_norm, mul_zero]

/-- Support containment $\mathrm{supp}(\varphi_\delta) \subseteq B_\delta(0)$ when $\delta > 0$. -/
theorem support_rescaledMollifier_subset_ball (hδ : 0 < δ) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) :
    Function.support (rescaledMollifier φ δ) ⊆ Metric.ball 0 δ := fun x hx ↦ by
  rw [Function.mem_support] at hx; rw [Metric.mem_ball, dist_zero_right]
  by_contra! hge; exact hx (rescaledMollifier_eq_zero_of_le_norm hδ hφ_supp hge)

/-- $C^n$ smoothness of `MeasureTheory.rescaledMollifier` from $C^n$ regularity of $\varphi$. -/
theorem contDiff_rescaledMollifier {n : WithTop ℕ∞} (δ : ℝ) (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (rescaledMollifier φ δ) := by
  rw [rescaledMollifier_def]; exact contDiff_const.mul (hφ.comp (contDiff_id.const_smul δ⁻¹))

/-- Orthogonal invariance of `rescaledMollifier` under $O : E \simeq_{\mathrm{li}} E$. -/
theorem rescaledMollifier_comp_linearIsometryEquiv (δ : ℝ) (O : E ≃ₗᵢ[ℝ] E)
    (hφ : ∀ z, φ (O z) = φ z) (x : E) : rescaledMollifier φ δ (O x) = rescaledMollifier φ δ x := by
  simp only [rescaledMollifier_apply, ← map_smul O δ⁻¹ x, hφ (δ⁻¹ • x)]

private lemma iteratedFDeriv_rescaledMollifier {i : ℕ} (δ : ℝ) (hφ : ContDiff ℝ i φ) (x : E) :
    iteratedFDeriv ℝ i (rescaledMollifier φ δ) x =
      (δ ^ (-(Module.finrank ℝ E : ℝ)) * (δ⁻¹) ^ i) • iteratedFDeriv ℝ i φ (δ⁻¹ • x) := by
  have h_eq : rescaledMollifier φ δ =
      fun z ↦ δ ^ (-(Module.finrank ℝ E : ℝ)) • φ (δ⁻¹ • z) := by ext z; simp [smul_eq_mul]
  rw [h_eq, iteratedFDeriv_const_smul_apply' (f := fun z ↦ φ (δ⁻¹ • z))
      (hφ.comp (contDiff_id.const_smul δ⁻¹)).contDiffAt,
    iteratedFDeriv_comp_const_smul δ⁻¹ hφ, smul_smul]

private lemma fderiv_rescaledMollifier_eq_zero_of_lt_norm (hδ : 0 < δ)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) {y : E} (hy : δ < ‖y‖) :
    fderiv ℝ (rescaledMollifier φ δ) y = 0 := by
  refine Filter.EventuallyEq.fderiv_eq ?_ |>.trans (fderiv_const_apply (0 : ℝ))
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
  exact rescaledMollifier_eq_zero_of_le_norm hδ hφ_supp hz.le

private lemma iteratedFDeriv_two_add_norm_sq_nonneg_of_norm_le {f : E → ℝ} {c : ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (h_le : ‖iteratedFDeriv ℝ 2 f x‖ ≤ 2 * c) (v : E) :
    0 ≤ iteratedFDeriv ℝ 2 (fun z : E ↦ f z + c * ‖z‖ ^ 2) x (fun _ : Fin 2 ↦ v) := by
  have h_q : ContDiff ℝ 2 (fun z : E ↦ c * ‖z‖ ^ 2) := contDiff_const.mul (contDiff_norm_sq ℝ)
  have h_q_eq : iteratedFDeriv ℝ 2 (fun z : E ↦ c * ‖z‖ ^ 2) x (fun _ : Fin 2 ↦ v) =
      2 * c * ‖v‖ ^ 2 := by
    have h1 : fderiv ℝ (fun z : E ↦ c * ‖z‖ ^ 2) = ⇑((2 * c) • innerSL ℝ (E := E)) := by
      ext z w; rw [fderiv_const_mul ((contDiff_norm_sq ℝ).differentiable one_ne_zero z)]
      simp [two_smul]; ring
    rw [iteratedFDeriv_two_apply, h1, ContinuousLinearMap.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  change 0 ≤ iteratedFDeriv ℝ 2 (f + fun z : E ↦ c * ‖z‖ ^ 2) x (fun _ : Fin 2 ↦ v)
  rw [iteratedFDeriv_add_apply hf h_q.contDiffAt, add_apply, h_q_eq]
  have h_op := (iteratedFDeriv ℝ 2 f x).le_opNorm (fun _ : Fin 2 ↦ v)
  rw [Fin.prod_univ_two, Real.norm_eq_abs, ← sq] at h_op
  linarith [(abs_le.mp h_op).1, mul_le_mul_of_nonneg_right h_le (sq_nonneg ‖v‖)]

end InnerProductKernel

section FiniteDimensionalSupport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compact support of `rescaledMollifier` when $\delta > 0$ and $\varphi = 0$ outside $B_1(0)$. -/
theorem hasCompactSupport_rescaledMollifier {φ : E → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) : HasCompactSupport (rescaledMollifier φ δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ)
    ((support_rescaledMollifier_subset_ball hδ hφ_supp).trans Metric.ball_subset_closedBall)

private lemma hasCompactSupport_of_one_le_norm {φ : E → ℝ}
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) : HasCompactSupport φ :=
  rescaledMollifier_one φ ▸ hasCompactSupport_rescaledMollifier zero_lt_one hφ_supp

/-- Compact support of `MeasureTheory.radialSmoothBump` on $E$. -/
theorem hasCompactSupport_radialSmoothBump : HasCompactSupport (radialSmoothBump : E → ℝ) :=
  hasCompactSupport_of_one_le_norm fun _ ↦ radialSmoothBump_eq_zero_of_one_le_norm

end FiniteDimensionalSupport

section FiniteDimensionalHaar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {φ ψ u u₁ u₂ v w : E → ℝ} {δ r s : ℝ} {κ α : ℝ≥0}

/-- Integrability of `rescaledMollifier` when $\delta > 0$ and $\varphi \in L^1(E)$. -/
theorem integrable_rescaledMollifier (hδ : 0 < δ) (hφ : Integrable φ volume) :
    Integrable (rescaledMollifier φ δ) volume := by
  rw [rescaledMollifier_def]
  exact (hφ.comp_smul (inv_ne_zero hδ.ne')).const_mul (δ ^ (-(Module.finrank ℝ E : ℝ)))

/-- Haar dilation mass conservation $\int_E \varphi_\delta = \int_E \varphi$ for $\delta > 0$. -/
theorem integral_rescaledMollifier (hδ : 0 < δ) : ∫ x, rescaledMollifier φ δ x = ∫ x, φ x := by
  simp_rw [rescaledMollifier_apply]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume φ δ⁻¹ (hR := inv_nonneg.mpr hδ.le),
    inv_pow, inv_inv, smul_eq_mul, ← mul_assoc, Real.rpow_neg hδ.le, Real.rpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero (Module.finrank ℝ E) hδ.ne'), one_mul]

/-- Radial convolution mollification $u^\delta(x) = \int_E u(x - y)\,\varphi_\delta(y)\,\mathrm{d}y$
against canonical Haar `volume` on $E$. -/
def radialMollification (φ : E → ℝ) (δ : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  ∫ y, u (x - y) * rescaledMollifier φ δ y

/-- Definitional formula for `MeasureTheory.radialMollification`. -/
theorem radialMollification_def (φ : E → ℝ) (δ : ℝ) (u : E → ℝ) :
    radialMollification φ δ u = fun x ↦ ∫ y, u (x - y) * rescaledMollifier φ δ y := by rfl

/-- Pointwise evaluation of `MeasureTheory.radialMollification`. -/
@[simp, grind =] theorem radialMollification_apply (φ : E → ℝ) (δ : ℝ) (u : E → ℝ) (x : E) :
    radialMollification φ δ u x = ∫ y, u (x - y) * rescaledMollifier φ δ y := by rfl

/-- Bridge identifying `radialMollification` with `rescaledMollifier φ δ ⋆[lsmul ℝ ℝ, volume] u`. -/
theorem radialMollification_eq_convolution (φ : E → ℝ) (δ : ℝ) (u : E → ℝ) :
    radialMollification φ δ u =
      rescaledMollifier φ δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
  ext x; rw [radialMollification_apply, convolution_lsmul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)

/-- Scalar homogeneity of `MeasureTheory.radialMollification` in the profile $u$. -/
theorem radialMollification_const_mul (φ : E → ℝ) (δ c : ℝ) (u : E → ℝ) (x : E) :
    radialMollification φ δ (fun z ↦ c * u z) x = c * radialMollification φ δ u x := by
  simp only [radialMollification_apply, mul_assoc, integral_const_mul]

/-- Constant-profile scaling under `MeasureTheory.radialMollification` for $\delta > 0$. -/
theorem radialMollification_const (hδ : 0 < δ) (c : ℝ) (x : E) :
    radialMollification φ δ (fun _ ↦ c) x = c * ∫ y, φ y := by
  rw [radialMollification_apply, integral_const_mul, integral_rescaledMollifier hδ]

/-- Preservation of constant profiles when $\delta > 0$ and $\int_E \varphi = 1$. -/
theorem radialMollification_const_of_integral_eq_one (hδ : 0 < δ) (hφ_int : ∫ y, φ y = 1)
    (c : ℝ) (x : E) : radialMollification φ δ (fun _ ↦ c) x = c := by
  rw [radialMollification_const hδ c x, hφ_int, mul_one]

/-- Nonnegativity preservation of `MeasureTheory.radialMollification`. -/
theorem radialMollification_nonneg (hδ : 0 ≤ δ) (hφ : ∀ y, 0 ≤ φ y) (hu : ∀ z, 0 ≤ u z) (x : E) :
    0 ≤ radialMollification φ δ u x :=
  integral_nonneg fun y ↦ mul_nonneg (hu (x - y)) (rescaledMollifier_nonneg hδ hφ y)

/-- $C^n$ smoothness ($n \in \mathbb{N}_\infty$) of `radialMollification` for
$u \in L^1_{\mathrm{loc}}(E)$ and $C^n$ kernel $\varphi$ vanishing outside $B_1(0)$. -/
theorem contDiff_radialMollification {n : ℕ∞} (hδ : 0 < δ) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0)
    (hφ_diff : ContDiff ℝ n φ) (hu : LocallyIntegrable u volume) :
    ContDiff ℝ n (radialMollification φ δ u) := by
  rw [radialMollification_eq_convolution]
  exact (hasCompactSupport_rescaledMollifier hδ hφ_supp).contDiff_convolution_left
    (lsmul ℝ ℝ) (contDiff_rescaledMollifier δ hφ_diff) hu

/-- Integrability of $y \mapsto u(x - y)\,\varphi_\delta(y)$ for $u \in L^1_{\mathrm{loc}}(E)$. -/
theorem integrable_mul_rescaledMollifier_of_locallyIntegrable (hδ : 0 < δ) (hφ_cont : Continuous φ)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hu : LocallyIntegrable u volume) (x : E) :
    Integrable (fun y ↦ u (x - y) * rescaledMollifier φ δ y) volume :=
  ((hasCompactSupport_rescaledMollifier hδ hφ_supp).convolutionExists_left (lsmul ℝ ℝ)
    (contDiff_rescaledMollifier δ (contDiff_zero.mpr hφ_cont)).continuous hu x).integrable.congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Integrability $v^\delta \in L^1(E)$ when $v \in L^1(E)$ and $\varphi \in C_c(E)$ in $B_1(0)$. -/
theorem integrable_radialMollification (hδ : 0 < δ) (hφ_cont : Continuous φ)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hv : Integrable v volume) :
    Integrable (radialMollification φ δ v) volume := by
  rw [radialMollification_eq_convolution]
  exact (integrable_rescaledMollifier hδ (hφ_cont.integrable_of_hasCompactSupport
    (hasCompactSupport_of_one_le_norm hφ_supp))).integrable_convolution (lsmul ℝ ℝ) hv

/-- Additivity of `MeasureTheory.radialMollification` on locally integrable profiles. -/
theorem radialMollification_add (hδ : 0 < δ) (hφ_cont : Continuous φ)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hu₁ : LocallyIntegrable u₁ volume)
    (hu₂ : LocallyIntegrable u₂ volume) (x : E) :
    radialMollification φ δ (fun z ↦ u₁ z + u₂ z) x =
      radialMollification φ δ u₁ x + radialMollification φ δ u₂ x := by
  simp only [radialMollification_apply, add_mul]
  exact integral_add (integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont hφ_supp
    hu₁ x) (integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont hφ_supp hu₂ x)

/-- Subtraction linearity of `MeasureTheory.radialMollification` on locally integrable profiles. -/
theorem radialMollification_sub (hδ : 0 < δ) (hφ_cont : Continuous φ)
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hu₁ : LocallyIntegrable u₁ volume)
    (hu₂ : LocallyIntegrable u₂ volume) (x : E) :
    radialMollification φ δ (fun z ↦ u₁ z - u₂ z) x =
      radialMollification φ δ u₁ x - radialMollification φ δ u₂ x := by
  simp only [radialMollification_apply, sub_mul]
  exact integral_sub (integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont hφ_supp
    hu₁ x) (integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont hφ_supp hu₂ x)

/-- Local monotonicity of `radialMollification` when $u_1 \le u_2$ on $\overline{B_\delta(x)}$. -/
theorem radialMollification_mono_on_closedBall (hδ : 0 < δ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) {x : E}
    (hu₁ : Integrable (fun y ↦ u₁ (x - y) * rescaledMollifier φ δ y) volume)
    (hu₂ : Integrable (fun y ↦ u₂ (x - y) * rescaledMollifier φ δ y) volume)
    (h12 : ∀ z ∈ Metric.closedBall x δ, u₁ z ≤ u₂ z) :
    radialMollification φ δ u₁ x ≤ radialMollification φ δ u₂ x := by
  refine integral_mono hu₁ hu₂ fun y ↦ ?_
  by_cases hy : δ ≤ ‖y‖
  · rw [rescaledMollifier_eq_zero_of_le_norm hδ hφ_supp hy, mul_zero, mul_zero]
  · push Not at hy
    exact mul_le_mul_of_nonneg_right
      (h12 (x - y) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy.le))
      (rescaledMollifier_nonneg hδ.le hφ_nn y)

/-- Orthogonal invariance $u^\delta \circ O = u^\delta$ for $O : E \simeq_{\mathrm{li}} E$. -/
theorem radialMollification_comp_linearIsometryEquiv (δ : ℝ) (O : E ≃ₗᵢ[ℝ] E)
    (hu : ∀ z, u (O z) = u z) (hφ : ∀ z, φ (O z) = φ z) (x : E) :
    radialMollification φ δ u (O x) = radialMollification φ δ u x := by
  simp only [radialMollification_apply]
  rw [← O.measurePreserving.integral_comp O.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
  rw [← map_sub O x y, hu (x - y), rescaledMollifier_comp_linearIsometryEquiv δ O hφ y]

/-- Double-mollification commutativity $\varphi_r \star (\psi_s \star v) =
\psi_s \star (\varphi_r \star v)$ on $L^1(E)$ for continuous $\varphi, \psi$ in $B_1(0)$. -/
theorem radialMollification_comm (hr : 0 < r) (hs : 0 < s) (hφ_cont : Continuous φ)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ y : E, 1 ≤ ‖y‖ → ψ y = 0) (hv : Integrable v volume) :
    radialMollification φ r (radialMollification ψ s v) =
      radialMollification ψ s (radialMollification φ r v) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let f := rescaledMollifier φ r; let g := rescaledMollifier ψ s
  have hf_cs := hasCompactSupport_rescaledMollifier hr hφ_supp
  have hg_cs := hasCompactSupport_rescaledMollifier hs hψ_supp
  have hf_c : Continuous f := (contDiff_rescaledMollifier r (contDiff_zero.mpr hφ_cont)).continuous
  have hg_c : Continuous g := (contDiff_rescaledMollifier s (contDiff_zero.mpr hψ_cont)).continuous
  have h_assoc : ∀ (a b : E → ℝ), HasCompactSupport a → Continuous a → HasCompactSupport b →
      Continuous b → ∀ x₀, (a ⋆[L, volume] (b ⋆[L, volume] v)) x₀ =
        ((a ⋆[L, volume] b) ⋆[L, volume] v) x₀ := fun a b ha_cs ha_c hb_cs hb_c x₀ ↦ by
    have hb_i : Integrable b volume := hb_c.integrable_of_hasCompactSupport hb_cs
    exact (convolution_assoc L L L L (fun p q t ↦ mul_smul p q t)
      ha_c.aestronglyMeasurable hb_c.aestronglyMeasurable hv.aestronglyMeasurable
      (Eventually.of_forall (ha_cs.convolutionExists_left L ha_c hb_i.locallyIntegrable))
      (Eventually.of_forall (hb_cs.norm.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
        hb_c.norm hv.norm.locallyIntegrable))
      (ha_cs.norm.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) ha_c.norm
        (hb_i.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
          hv.norm).locallyIntegrable x₀)).symm
  have h_flip : L.flip = L := by ext; simp [L]
  have h_symm : (f ⋆[L, volume] g) = (g ⋆[L, volume] f) := by rw [← convolution_flip, h_flip]
  ext x₀; simp only [radialMollification_eq_convolution]
  rw [h_assoc f g hf_cs hf_c hg_cs hg_c x₀, h_symm, ← h_assoc g f hg_cs hg_c hf_cs hf_c x₀]

/-- Haar integrability of `MeasureTheory.radialSmoothBump` on $E$. -/
theorem integrable_radialSmoothBump : Integrable (radialSmoothBump : E → ℝ) volume :=
  (contDiff_radialSmoothBump (n := 0)).continuous.integrable_of_hasCompactSupport
    hasCompactSupport_radialSmoothBump

/-- Strictly positive total Haar mass $\int_E \Phi_E(y)\,\mathrm{d}y > 0$. -/
theorem integral_radialSmoothBump_pos : 0 < ∫ y : E, radialSmoothBump y :=
  (contDiff_radialSmoothBump (n := 0)).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hasCompactSupport_radialSmoothBump radialSmoothBump_nonneg
    (radialSmoothBump_pos_at_zero (E := E)).ne'

/-- Unit-normalized canonical smooth radial bump $\widetilde{\Phi}_E$ on $E$. -/
def normalizedRadialBump (x : E) : ℝ := (∫ y : E, radialSmoothBump y)⁻¹ * radialSmoothBump x

/-- Definitional formula for `MeasureTheory.normalizedRadialBump`. -/
theorem normalizedRadialBump_def :
    (normalizedRadialBump : E → ℝ) =
      fun x ↦ (∫ y : E, radialSmoothBump y)⁻¹ * radialSmoothBump x := by rfl

/-- Pointwise evaluation of `MeasureTheory.normalizedRadialBump`. -/
@[simp, grind =] theorem normalizedRadialBump_apply (x : E) :
    normalizedRadialBump x = (∫ y : E, radialSmoothBump y)⁻¹ * radialSmoothBump x := by rfl

/-- $C^n$ smoothness ($n \in \mathbb{N}_\infty$) of `MeasureTheory.normalizedRadialBump`. -/
theorem contDiff_normalizedRadialBump {n : ℕ∞} : ContDiff ℝ n (normalizedRadialBump : E → ℝ) := by
  rw [normalizedRadialBump_def]; exact contDiff_const.mul contDiff_radialSmoothBump

/-- Pointwise nonnegativity of `MeasureTheory.normalizedRadialBump`. -/
theorem normalizedRadialBump_nonneg (x : E) : 0 ≤ normalizedRadialBump x :=
  mul_nonneg (inv_nonneg.mpr integral_radialSmoothBump_pos.le) (radialSmoothBump_nonneg x)

/-- `MeasureTheory.normalizedRadialBump` vanishes whenever $\|x\| \ge 1$. -/
theorem normalizedRadialBump_eq_zero_of_one_le_norm {x : E} (hx : 1 ≤ ‖x‖) :
    normalizedRadialBump x = 0 := by
  rw [normalizedRadialBump_apply, radialSmoothBump_eq_zero_of_one_le_norm hx, mul_zero]

/-- Compact support of `MeasureTheory.normalizedRadialBump` on $E$. -/
theorem hasCompactSupport_normalizedRadialBump :
    HasCompactSupport (normalizedRadialBump : E → ℝ) :=
  hasCompactSupport_of_one_le_norm fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm

/-- Haar integrability of `MeasureTheory.normalizedRadialBump` on $E$. -/
theorem integrable_normalizedRadialBump : Integrable (normalizedRadialBump : E → ℝ) volume := by
  rw [normalizedRadialBump_def]; exact integrable_radialSmoothBump.const_mul _

/-- Unit Haar mass $\int_E \widetilde{\Phi}_E(y)\,\mathrm{d}y = 1$. -/
theorem integral_normalizedRadialBump : ∫ y : E, normalizedRadialBump y = 1 := by
  simp_rw [normalizedRadialBump_apply]
  rw [integral_const_mul, inv_mul_cancel₀ integral_radialSmoothBump_pos.ne']

/-- Strict positivity $\widetilde{\Phi}_E(0) > 0$ at the origin. -/
theorem normalizedRadialBump_pos_at_zero : 0 < normalizedRadialBump (0 : E) :=
  mul_pos (inv_pos.mpr integral_radialSmoothBump_pos) radialSmoothBump_pos_at_zero

/-- Orthogonal invariance of `normalizedRadialBump` under $O : E \simeq_{\mathrm{li}} E$. -/
theorem normalizedRadialBump_comp_linearIsometryEquiv (O : E ≃ₗᵢ[ℝ] E) (x : E) :
    normalizedRadialBump (O x) = normalizedRadialBump x := by
  rw [normalizedRadialBump_apply, normalizedRadialBump_apply,
    radialSmoothBump_comp_linearIsometryEquiv]

/-- Evenness $\widetilde{\Phi}_E(-x) = \widetilde{\Phi}_E(x)$ of `normalizedRadialBump`. -/
theorem normalizedRadialBump_neg (x : E) : normalizedRadialBump (-x) = normalizedRadialBump x :=
  normalizedRadialBump_comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ) x

/-! ### Derivative $L^1$ constants and quantitative $C^0/C^1/C^2$ Hölder blowup -/

private lemma integral_norm_iteratedFDeriv_rescaledMollifier {i : ℕ} (hδ : 0 < δ)
    (hφ : ContDiff ℝ i φ) : ∫ y : E, ‖iteratedFDeriv ℝ i (rescaledMollifier φ δ) y‖ =
      (δ⁻¹) ^ i * ∫ y : E, ‖iteratedFDeriv ℝ i φ y‖ := by
  have h_pt : ∀ y : E, ‖iteratedFDeriv ℝ i (rescaledMollifier φ δ) y‖ =
      (δ ^ (-(Module.finrank ℝ E : ℝ)) * (δ⁻¹) ^ i) * ‖iteratedFDeriv ℝ i φ (δ⁻¹ • y)‖ := fun y ↦ by
    rw [iteratedFDeriv_rescaledMollifier δ hφ y, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hδ.le _) (pow_nonneg (inv_nonneg.mpr hδ.le) _))]
  simp_rw [h_pt]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun y ↦ ‖iteratedFDeriv ℝ i φ y‖) δ⁻¹
      (hR := inv_nonneg.mpr hδ.le), smul_eq_mul, Real.rpow_neg hδ.le, Real.rpow_natCast]
  simp only [inv_pow, inv_inv]
  have hne : δ ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero (Module.finrank ℝ E) hδ.ne'
  calc ((δ ^ Module.finrank ℝ E)⁻¹ * (δ ^ i)⁻¹) *
        (δ ^ Module.finrank ℝ E * ∫ y, ‖iteratedFDeriv ℝ i φ y‖)
      = ((δ ^ Module.finrank ℝ E)⁻¹ * δ ^ Module.finrank ℝ E) *
          ((δ ^ i)⁻¹ * ∫ y, ‖iteratedFDeriv ℝ i φ y‖) := by ring
    _ = (δ ^ i)⁻¹ * ∫ y, ‖iteratedFDeriv ℝ i φ y‖ := by rw [inv_mul_cancel₀ hne, one_mul]

/-- First-derivative $L^1$ constant $C_1(\varphi) = \int_E \|D\varphi(y)\|\,\mathrm{d}y$. -/
def mollifierFirstDerivConst (φ : E → ℝ) : ℝ := ∫ y : E, ‖fderiv ℝ φ y‖

/-- Definitional formula for `MeasureTheory.mollifierFirstDerivConst`. -/
theorem mollifierFirstDerivConst_def (φ : E → ℝ) :
    mollifierFirstDerivConst φ = ∫ y : E, ‖fderiv ℝ φ y‖ := by rfl

/-- Nonnegativity $C_1(\varphi) \ge 0$ of `MeasureTheory.mollifierFirstDerivConst`. -/
theorem mollifierFirstDerivConst_nonneg (φ : E → ℝ) : 0 ≤ mollifierFirstDerivConst φ :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Strict positivity $C_1(\varphi) > 0$ on nontrivial $E$ when $\varphi \in C^1(E)$ vanishes
outside $B_1(0)$ and $\varphi(0) \neq 0$. -/
theorem mollifierFirstDerivConst_pos [Nontrivial E] (hφ_diff : ContDiff ℝ 1 φ)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ0 : φ 0 ≠ 0) : 0 < mollifierFirstDerivConst φ := by
  have hex : ∃ y : E, fderiv ℝ φ y ≠ 0 := by
    by_contra! hf0
    obtain ⟨e₁, he₁⟩ := exists_norm_eq (E := E) zero_le_one
    exact hφ0 ((is_const_of_fderiv_eq_zero (hφ_diff.differentiable one_ne_zero) hf0 0 e₁).trans
      (hφ_supp e₁ he₁.symm.le))
  obtain ⟨y, hy⟩ := hex
  rw [mollifierFirstDerivConst_def]
  exact (hφ_diff.continuous_fderiv
      one_ne_zero).norm.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    ((hasCompactSupport_of_one_le_norm hφ_supp).fderiv ℝ).norm (fun _ ↦ norm_nonneg _)
    (norm_ne_zero_iff.mpr hy)

/-- Second-derivative $L^1$ constant $C_2(\varphi) = \int_E \|D^2\varphi(y)\|\,\mathrm{d}y$. -/
def mollifierSecondDerivConst (φ : E → ℝ) : ℝ := ∫ y : E, ‖iteratedFDeriv ℝ 2 φ y‖

/-- Definitional formula for `MeasureTheory.mollifierSecondDerivConst`. -/
theorem mollifierSecondDerivConst_def (φ : E → ℝ) :
    mollifierSecondDerivConst φ = ∫ y : E, ‖iteratedFDeriv ℝ 2 φ y‖ := by rfl

/-- Nonnegativity $C_2(\varphi) \ge 0$ of `MeasureTheory.mollifierSecondDerivConst`. -/
theorem mollifierSecondDerivConst_nonneg (φ : E → ℝ) : 0 ≤ mollifierSecondDerivConst φ :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Strict positivity $C_2(\varphi) > 0$ on nontrivial $E$ when $\varphi \in C^2(E)$ vanishes
outside $B_1(0)$ and $\varphi(0) \neq 0$. -/
theorem mollifierSecondDerivConst_pos [Nontrivial E] (hφ_diff : ContDiff ℝ 2 φ)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ0 : φ 0 ≠ 0) : 0 < mollifierSecondDerivConst φ := by
  have hex : ∃ y : E, iteratedFDeriv ℝ 2 φ y ≠ 0 := by
    by_contra! h2
    have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := ((contDiff_succ_iff_fderiv (n := 1)).mp hφ_diff).2.2
    have hf_const := is_const_of_fderiv_eq_zero (hφ1.differentiable one_ne_zero) fun y ↦ by
      have hy : ‖iteratedFDeriv ℝ 2 φ y‖ = 0 := by rw [h2 y, norm_zero]
      rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, norm_eq_zero] at hy
    obtain ⟨e₂, he₂⟩ := exists_norm_eq (E := E) zero_le_two
    have hf_e₂ : fderiv ℝ φ e₂ = 0 := rescaledMollifier_one φ ▸
      fderiv_rescaledMollifier_eq_zero_of_lt_norm zero_lt_one hφ_supp (he₂.symm ▸ one_lt_two)
    have hc1_pos := mollifierFirstDerivConst_pos (hφ_diff.of_le one_le_two) hφ_supp hφ0
    have hc1_zero : mollifierFirstDerivConst φ = 0 := by
      simp [mollifierFirstDerivConst_def, fun y ↦ (hf_const y e₂).trans hf_e₂]
    linarith
  obtain ⟨y, hy⟩ := hex
  rw [mollifierSecondDerivConst_def]
  exact (hφ_diff.continuous_iteratedFDeriv
    le_rfl).norm.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    ((hasCompactSupport_of_one_le_norm hφ_supp).iteratedFDeriv (𝕜 := ℝ) 2).norm
    (fun _ ↦ norm_nonneg _) (norm_ne_zero_iff.mpr hy)

/-- Quantitative $C^0$ error $|u^\delta(x) - u(x)| \le \kappa\,\delta^\alpha$ when $u$ is
$(\kappa, \alpha)$-Hölder on $\overline{B_\delta(x)}$ ($\delta > 0$, $\alpha > 0$). -/
theorem abs_radialMollification_sub_le_of_holderOnWith {x : E} (hδ : 0 < δ) (hα : 0 < α)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y : E, φ y = 1)
    (hu : HolderOnWith κ α u (Metric.closedBall x δ)) :
    |radialMollification φ δ u x - u x| ≤ κ * δ ^ (α : ℝ) := by
  let g : E → ℝ := (Metric.closedBall x δ).indicator u
  have hg_meas : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      ((hu.continuousOn hα).aestronglyMeasurable Metric.isClosed_closedBall.measurableSet)
  have hsupp := support_rescaledMollifier_subset_ball hδ hφ_supp
  have h_ind : (rescaledMollifier φ δ ⋆[lsmul ℝ ℝ, volume] g) x =
      (rescaledMollifier φ δ ⋆[lsmul ℝ ℝ, volume] u) x :=
    convolution_indicator_eq_of_forall_sub_mem (lsmul ℝ ℝ) fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact (mem_ball_zero_iff.mp (hsupp hy)).le
  rw [congr_fun (radialMollification_eq_convolution φ δ u) x, ← h_ind, ← Real.dist_eq]
  refine dist_convolution_le (mul_nonneg κ.coe_nonneg (Real.rpow_nonneg hδ.le _)) hsupp
    (rescaledMollifier_nonneg hδ.le hφ_nn) ((integral_rescaledMollifier hδ).trans hφ_int) hg_meas
    fun z hz ↦ ?_
  have hz_cb : z ∈ Metric.closedBall x δ := Metric.ball_subset_closedBall hz
  dsimp only [g]; rw [Set.indicator_of_mem hz_cb]
  exact (hu.dist_le hz_cb (Metric.mem_closedBall_self hδ.le)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hz_cb α.coe_nonneg) κ.coe_nonneg)

/-- Quantitative uniform bound $|u^\delta(x) - u(x)| \le L\,\delta$ for $L$-Lipschitz $u$. -/
theorem abs_radialMollification_sub_le_of_lipschitzWith {L : ℝ≥0} {x : E} (hδ : 0 < δ)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y : E, φ y = 1)
    (hu : LipschitzWith L u) : |radialMollification φ δ u x - u x| ≤ L * δ := by
  have h := abs_radialMollification_sub_le_of_holderOnWith hδ zero_lt_one hφ_nn hφ_supp hφ_int
    (hu.holderWith.holderOnWith (Metric.closedBall x δ))
  rwa [NNReal.coe_one, Real.rpow_one] at h

/-- Pointwise convergence $\lim_{\delta \to 0^+} u^\delta(x) = u(x)$ for $L$-Lipschitz $u$. -/
theorem tendsto_radialMollification_of_lipschitzWith {L : ℝ≥0} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y : E, φ y = 1) (hu : LipschitzWith L u)
    (x : E) : Tendsto (fun δ : ℝ ↦ radialMollification φ δ u x) (𝓝[>] 0) (𝓝 (u x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun δ : ℝ ↦ (L : ℝ) * δ)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [Real.norm_eq_abs]
    exact abs_radialMollification_sub_le_of_lipschitzWith hδ hφ_nn hφ_supp hφ_int hu
  · have h_zero : Tendsto (fun δ : ℝ ↦ (L : ℝ) * δ) (𝓝 0) (𝓝 ((L : ℝ) * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h_zero; exact h_zero.mono_left nhdsWithin_le_nhds

private lemma fderiv_convolution_flip_lsmul_eq_integral_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} (hg_cs : HasCompactSupport g) (hg_c1 : ContDiff ℝ 1 g)
    (hu : LocallyIntegrable u volume) (x : E) :
    fderiv ℝ (g ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip, volume] u) x =
      ∫ y : E, (u (x - y) - u x) • fderiv ℝ g y := by
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip
  have h_hd := hg_cs.hasFDerivAt_convolution_left L hg_c1 hu x
  have h_un : fderiv ℝ (g ⋆[L, volume] u) x = ∫ y : E, u (x - y) • fderiv ℝ g y := by
    rw [h_hd.fderiv, convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); ext z; simp [L]
  have h_int_u : Integrable (fun y ↦ u (x - y) • fderiv ℝ g y) volume :=
    ((hg_cs.fderiv ℝ).convolutionExists_left (L.precompL E)
      (hg_c1.continuous_fderiv one_ne_zero) hu x).integrable.congr
      (Eventually.of_forall fun _ ↦ by ext z; simp [L])
  have h_int_c : Integrable (fun y ↦ u x • fderiv ℝ g y) volume :=
    ((hg_c1.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hg_cs.fderiv ℝ)).smul
      (u x)
  have h_zero : ∫ y : E, u x • fderiv ℝ g y = 0 := by
    rw [integral_smul, hg_cs.integral_fderiv_eq_zero hg_c1, smul_zero]
  rw [h_un, ← sub_zero (∫ y, _), ← h_zero, ← integral_sub h_int_u h_int_c]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ (sub_smul _ _ _).symm)

private lemma norm_integral_smul_le_of_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : E → ℝ} {g : E → F} {B : ℝ} (hg_int : Integrable (fun y ↦ ‖g y‖) volume)
    (hq : ∀ y, ‖y‖ ≤ δ → |q y| ≤ B) (hg0 : ∀ y, δ < ‖y‖ → g y = 0) :
    ‖∫ y : E, q y • g y‖ ≤ B * ∫ y : E, ‖g y‖ := by
  refine (norm_integral_le_of_norm_le (hg_int.const_mul B)
    (Eventually.of_forall fun y ↦ ?_)).trans_eq (integral_const_mul B _)
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hy : ‖y‖ ≤ δ
  · exact mul_le_mul_of_nonneg_right (hq y hy) (norm_nonneg _)
  · push Not at hy; rw [hg0 y hy, norm_zero, mul_zero, mul_zero]

/-- Uncentered derivative $Du^\delta(x) = \int_E u(x - y)\,D\varphi_\delta(y)\,\mathrm{d}y$. -/
theorem fderiv_radialMollification_eq_integral (hδ : 0 < δ)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_diff : ContDiff ℝ 1 φ)
    (hu : LocallyIntegrable u volume) (x : E) :
    fderiv ℝ (radialMollification φ δ u) x =
      ∫ y : E, u (x - y) • fderiv ℝ (rescaledMollifier φ δ) y := by
  have h_hd : HasFDerivAt (radialMollification φ δ u)
      (((fderiv ℝ (rescaledMollifier φ δ)) ⋆[(lsmul ℝ ℝ).precompL E, volume] u) x) x := by
    rw [radialMollification_eq_convolution]
    exact (hasCompactSupport_rescaledMollifier hδ hφ_supp).hasFDerivAt_convolution_left
      (lsmul ℝ ℝ) (contDiff_rescaledMollifier δ hφ_diff) hu x
  rw [h_hd.fderiv, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); ext z; simp [mul_comm]

/-- Centered Fréchet derivative
$Du^\delta(x) = \int_E (u(x - y) - u(x))\,D\varphi_\delta(y)\,\mathrm{d}y$. -/
theorem fderiv_radialMollification_eq_integral_sub (hδ : 0 < δ)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_diff : ContDiff ℝ 1 φ)
    (hu : LocallyIntegrable u volume) (x : E) :
    fderiv ℝ (radialMollification φ δ u) x =
      ∫ y : E, (u (x - y) - u x) • fderiv ℝ (rescaledMollifier φ δ) y := by
  have h_flip : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by ext; simp
  rw [radialMollification_eq_convolution, ← h_flip]
  exact fderiv_convolution_flip_lsmul_eq_integral_sub
    (hasCompactSupport_rescaledMollifier hδ hφ_supp) (contDiff_rescaledMollifier δ hφ_diff) hu x

/-- Local $L^\infty$-to-gradient bound $\|Dw^\delta(x)\| \le B\,C_1(\varphi)\,\delta^{-1}$ when
$|w| \le B$ on $\overline{B_\delta(x)}$ ($\delta > 0$). -/
theorem norm_fderiv_radialMollification_le_of_abs_le_on_closedBall {B : ℝ} {x : E} (hδ : 0 < δ)
    (hφ_supp : ∀ z : E, 1 ≤ ‖z‖ → φ z = 0) (hφ_diff : ContDiff ℝ 1 φ)
    (hw_loc : LocallyIntegrable w volume) (hw : ∀ z ∈ Metric.closedBall x δ, |w z| ≤ B) :
    ‖fderiv ℝ (radialMollification φ δ w) x‖ ≤ B * mollifierFirstDerivConst φ * δ⁻¹ := by
  rw [fderiv_radialMollification_eq_integral hδ hφ_supp hφ_diff hw_loc x]
  have h_le := norm_integral_smul_le_of_ball
    (((contDiff_rescaledMollifier δ hφ_diff).continuous_fderiv
      one_ne_zero).norm.integrable_of_hasCompactSupport
      ((hasCompactSupport_rescaledMollifier hδ hφ_supp).fderiv ℝ).norm)
    (fun y hy ↦ hw (x - y) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy))
    (fun y hy ↦ fderiv_rescaledMollifier_eq_zero_of_lt_norm hδ hφ_supp hy)
  have h_scale := integral_norm_iteratedFDeriv_rescaledMollifier (i := 1) hδ hφ_diff
  simp only [norm_iteratedFDeriv_one, pow_one] at h_scale
  rw [h_scale, ← mollifierFirstDerivConst_def] at h_le
  exact h_le.trans_eq (by ring)

/-- Quantitative $C^1$ bound $\|Du^\delta(x)\| \le C_1(\varphi)\,\kappa\,\delta^{\alpha - 1}$ for
$u \in L^1_{\mathrm{loc}}(E)$ that is $(\kappa, \alpha)$-Hölder on $\overline{B_\delta(x)}$. -/
theorem norm_fderiv_radialMollification_le_of_holderOnWith {x : E} (hδ : 0 < δ)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_diff : ContDiff ℝ 1 φ)
    (hu_loc : LocallyIntegrable u volume) (hu : HolderOnWith κ α u (Metric.closedBall x δ)) :
    ‖fderiv ℝ (radialMollification φ δ u) x‖ ≤
      mollifierFirstDerivConst φ * κ * δ ^ ((α : ℝ) - 1) := by
  have hu_sub_loc : LocallyIntegrable (fun z ↦ u z - u x) volume :=
    hu_loc.sub (locallyIntegrable_const _)
  rw [(fderiv_radialMollification_eq_integral_sub hδ hφ_supp hφ_diff hu_loc x).trans
    (fderiv_radialMollification_eq_integral hδ hφ_supp hφ_diff hu_sub_loc x).symm]
  refine (norm_fderiv_radialMollification_le_of_abs_le_on_closedBall (B := κ * δ ^ (α : ℝ))
    hδ hφ_supp hφ_diff hu_sub_loc fun z hz ↦ ?_).trans_eq ?_
  · have hd := hu.dist_le hz (Metric.mem_closedBall_self hδ.le); rw [Real.dist_eq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hz α.coe_nonneg) κ.coe_nonneg)
  · rw [Real.rpow_sub hδ, Real.rpow_one, div_eq_mul_inv]; ring

/-- Centered second-derivative representation
$D(Du^\delta)(x) = \int_E (u(x - y) - u(x))\,D(D\varphi_\delta)(y)\,\mathrm{d}y$. -/
theorem fderiv_fderiv_radialMollification_eq_integral_sub (hδ : 0 < δ)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_diff : ContDiff ℝ 2 φ)
    (hu : LocallyIntegrable u volume) (x : E) :
    fderiv ℝ (fderiv ℝ (radialMollification φ δ u)) x =
      ∫ y : E, (u (x - y) - u x) • fderiv ℝ (fderiv ℝ (rescaledMollifier φ δ)) y := by
  have h_fd : fderiv ℝ (radialMollification φ δ u) =
      (fderiv ℝ (rescaledMollifier φ δ)) ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ]
        (E →L[ℝ] ℝ)).flip, volume] u := funext fun z ↦ by
    rw [fderiv_radialMollification_eq_integral hδ hφ_supp (hφ_diff.of_le one_le_two) hu z,
      convolution_def]; rfl
  rw [h_fd]
  exact fderiv_convolution_flip_lsmul_eq_integral_sub
    ((hasCompactSupport_rescaledMollifier hδ hφ_supp).fderiv ℝ)
    (((contDiff_succ_iff_fderiv (n := 1)).mp (contDiff_rescaledMollifier δ hφ_diff)).2.2) hu x

/-- Quantitative $C^2$ bound $\|D^2 u^\delta(x)\| \le C_2(\varphi)\,\kappa\,\delta^{\alpha - 2}$
for $u \in L^1_{\mathrm{loc}}(E)$ that is $(\kappa, \alpha)$-Hölder on $\overline{B_\delta(x)}$. -/
theorem norm_iteratedFDeriv_two_radialMollification_le_of_holderOnWith {x : E} (hδ : 0 < δ)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_diff : ContDiff ℝ 2 φ)
    (hu_loc : LocallyIntegrable u volume) (hu : HolderOnWith κ α u (Metric.closedBall x δ)) :
    ‖iteratedFDeriv ℝ 2 (radialMollification φ δ u) x‖ ≤
      mollifierSecondDerivConst φ * κ * δ ^ ((α : ℝ) - 2) := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one,
    fderiv_fderiv_radialMollification_eq_integral_sub hδ hφ_supp hφ_diff hu_loc x]
  have h_norm : (fun y ↦ ‖fderiv ℝ (fderiv ℝ (rescaledMollifier φ δ)) y‖) =
      fun y ↦ ‖iteratedFDeriv ℝ 2 (rescaledMollifier φ δ) y‖ := by
    ext y; rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  have h_int : Integrable (fun y ↦ ‖fderiv ℝ (fderiv ℝ (rescaledMollifier φ δ)) y‖) volume := by
    rw [h_norm]
    exact ((contDiff_rescaledMollifier δ hφ_diff).continuous_iteratedFDeriv
      le_rfl).norm.integrable_of_hasCompactSupport
      ((hasCompactSupport_rescaledMollifier hδ hφ_supp).iteratedFDeriv (𝕜 := ℝ) 2).norm
  have h_le := norm_integral_smul_le_of_ball (F := E →L[ℝ] E →L[ℝ] ℝ) (B := κ * δ ^ (α : ℝ)) h_int
    (fun y hy ↦ by
      have hy_mem : x - y ∈ Metric.closedBall x δ := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy
      have hd := hu.dist_le hy_mem (Metric.mem_closedBall_self hδ.le)
      rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg y) hy α.coe_nonneg) κ.coe_nonneg))
    (fun y hy ↦ by
      refine Filter.EventuallyEq.fderiv_eq ?_ |>.trans (fderiv_const_apply (0 : E →L[ℝ] ℝ))
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      exact fderiv_rescaledMollifier_eq_zero_of_lt_norm hδ hφ_supp hz)
  rw [h_norm, integral_norm_iteratedFDeriv_rescaledMollifier (i := 2) hδ hφ_diff,
    ← mollifierSecondDerivConst_def] at h_le
  refine h_le.trans_eq ?_
  rw [Real.rpow_sub hδ, Real.rpow_two, div_eq_mul_inv, inv_pow]; ring

/-- Quadratic Hessian compensation: for $A \ge C_2(\varphi) / 2$,
$z \mapsto u^\delta(z) + A\,\kappa\,\delta^{\alpha - 2}\,\|z\|^2$ has positive semidefinite second
Fréchet derivative at $x$ whenever $u \in L^1_{\mathrm{loc}}(E)$ is $(\kappa, \alpha)$-Hölder on
$\overline{B_\delta(x)}$ ($\delta > 0$). -/
theorem iteratedFDeriv_two_radialMollification_add_norm_sq_nonneg {A : ℝ} {x : E} (hδ : 0 < δ)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_diff : ContDiff ℝ 2 φ)
    (hu_loc : LocallyIntegrable u volume) (hu : HolderOnWith κ α u (Metric.closedBall x δ))
    (hA : mollifierSecondDerivConst φ / 2 ≤ A) (z₀ : E) :
    0 ≤ iteratedFDeriv ℝ 2
      (fun z ↦ radialMollification φ δ u z + A * κ * δ ^ ((α : ℝ) - 2) * ‖z‖ ^ 2) x
      (fun _ : Fin 2 ↦ z₀) := by
  refine iteratedFDeriv_two_add_norm_sq_nonneg_of_norm_le
    (contDiff_radialMollification hδ hφ_supp (n := 2) hφ_diff hu_loc).contDiffAt ?_ z₀
  refine (norm_iteratedFDeriv_two_radialMollification_le_of_holderOnWith hδ hφ_supp hφ_diff
    hu_loc hu).trans ?_
  nlinarith [mul_nonneg κ.coe_nonneg (Real.rpow_nonneg hδ.le ((α : ℝ) - 2))]

/-- Non-vacuity witness on any nontrivial finite-dimensional real inner product space $E$: for
$0 < \alpha \le 1$ and $\delta > 0$, `Metric.clippedHolderSupEnvelope` of $x \mapsto \|x\|^\alpha$
and `MeasureTheory.normalizedRadialBump` realize non-triviality off null sets, $C^\infty$
smoothing, $C_1(\varphi), C_2(\varphi) > 0$, $O(\delta^\alpha)$ approximation,
$O(\delta^{\alpha - 1})$ gradient control, and quadratic Hessian compensation. -/
theorem exists_holder_radialMollification_c2_compensation [Nontrivial E] (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hδ : 0 < δ) :
    ∃ φ u : E → ℝ, ¬ (u =ᵐ[volume] 0) ∧ (∀ x, |u x| ≤ 1) ∧
      ContDiff ℝ ∞ (radialMollification φ δ u) ∧
      0 < mollifierFirstDerivConst φ ∧ 0 < mollifierSecondDerivConst φ ∧
      (∀ x : E, |radialMollification φ δ u x - u x| ≤ δ ^ (α : ℝ)) ∧
      (∀ x : E, ‖fderiv ℝ (radialMollification φ δ u) x‖ ≤
        mollifierFirstDerivConst φ * δ ^ ((α : ℝ) - 1)) ∧
      (∀ x z₀ : E, 0 ≤ iteratedFDeriv ℝ 2
        (fun z ↦ radialMollification φ δ u z +
          (mollifierSecondDerivConst φ / 2) * δ ^ ((α : ℝ) - 2) * ‖z‖ ^ 2) x (fun _ ↦ z₀)) := by
  let S : Set E := Metric.closedBall 0 1; let u₀ : E → ℝ := fun x ↦ ‖x‖ ^ (α : ℝ)
  let f : E → ℝ := Metric.clippedHolderSupEnvelope 1 1 α S u₀
  have hu₀ : HolderOnWith 1 α u₀ S := (TauCeti.holderWith_norm_rpow hα1).holderOnWith S
  have hf_hw : HolderWith 1 α f :=
    Metric.holderWith_clippedHolderSupEnvelope 1 ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hα1 hu₀
  have hf_loc : LocallyIntegrable f volume := (hf_hw.continuous hα0).locallyIntegrable
  have hf_ne : ¬ (f =ᵐ[volume] 0) := fun h0 ↦ by
    obtain ⟨e₁, he₁⟩ := exists_norm_eq (E := E) zero_le_one
    have hf_e₁ : f e₁ = 1 := by
      dsimp only [f]; rw [Metric.clippedHolderSupEnvelope_eq_of_mem hα0 hα1 hu₀
        (by simp [S, he₁]) (by simp [u₀, he₁])]; simp [u₀, he₁]
    have hf_zero : f e₁ = 0 := congr_fun
      ((Continuous.ae_eq_iff_eq volume (hf_hw.continuous hα0) continuous_const).mp h0) e₁
    linarith
  have hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → normalizedRadialBump y = 0 :=
    fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm
  have hφ0 : normalizedRadialBump (0 : E) ≠ 0 := normalizedRadialBump_pos_at_zero.ne'
  refine ⟨normalizedRadialBump, f, hf_ne, Metric.abs_clippedHolderSupEnvelope_le zero_le_one 1 α S
    u₀, contDiff_radialMollification hδ hφ_supp contDiff_normalizedRadialBump hf_loc,
    mollifierFirstDerivConst_pos contDiff_normalizedRadialBump hφ_supp hφ0,
    mollifierSecondDerivConst_pos contDiff_normalizedRadialBump hφ_supp hφ0,
    fun x ↦ ?_, fun x ↦ ?_, fun x z₀ ↦ ?_⟩
  · simpa only [NNReal.coe_one, one_mul] using abs_radialMollification_sub_le_of_holderOnWith hδ
      hα0 normalizedRadialBump_nonneg hφ_supp integral_normalizedRadialBump (hf_hw.holderOnWith _)
  · simpa only [NNReal.coe_one, mul_one] using norm_fderiv_radialMollification_le_of_holderOnWith hδ
      hφ_supp contDiff_normalizedRadialBump hf_loc (hf_hw.holderOnWith _)
  · simpa only [NNReal.coe_one, mul_one] using
      iteratedFDeriv_two_radialMollification_add_norm_sq_nonneg hδ hφ_supp
        contDiff_normalizedRadialBump hf_loc (hf_hw.holderOnWith _) le_rfl z₀

end FiniteDimensionalHaar
end MeasureTheory
