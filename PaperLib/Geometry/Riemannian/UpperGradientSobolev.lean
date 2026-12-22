module

public import PaperLib.Analysis.MetricMeasure.CurveModulus
public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import PaperLib.Geometry.Riemannian.FlatTorus
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity
import TauCeti.Topology.VectorBundle.GramSchmidt

/-!
# Weak Upper Gradients and Fuglede Transfer on Riemannian Manifolds

This module defines minimal `p`-weak upper gradients and Newton–Sobolev membership
`MeasureTheory.IsMinimalWeakUpperGradient` and `MeasureTheory.MemNewtonSobolev` on general
metric measure spaces, proves `p`-weak upper gradient stability under `μ`-a.e. function changes,
and establishes on compact Riemannian manifolds `(M, g)` that:

1. Along any `C¹` curve `γ`, the metric derivative equals the extended Riemannian speed
   `‖curveVelocity I γ t‖ₑ`, and the descending slope of a `C¹` function `f` is bounded above by
   `‖mgradient I f x‖ₑ`.
2. Every `C¹` function `f` on a compact Riemannian manifold is globally Lipschitz and has
   `‖mgradient I f‖ₑ` as both a strong upper gradient and a `p`-weak upper gradient (`p > 0`).
3. **Fuglede Sobolev-to-Newton transfer**: for every `1 ≤ p` and `(u, g)` satisfying
   `TauCeti.Manifold.HasWeakMGradientLp I p u g`, `u` admits a Riemannian-volume-a.e.
   representative `u'` with `‖g‖ₑ` as a `p`-weak upper gradient (and directly for `u` itself when
   `u` is continuous).

## Main declarations

* `MeasureTheory.IsMinimalWeakUpperGradient`, `MeasureTheory.isMinimalWeakUpperGradient_def`,
  `MeasureTheory.isMinimalWeakUpperGradient_iff`, `MeasureTheory.MemNewtonSobolev`,
  `MeasureTheory.memNewtonSobolev_def`, `MeasureTheory.memNewtonSobolev_iff`,
  `MeasureTheory.IsWeakUpperGradient.congr_ae_fun`,
  `MeasureTheory.IsMinimalWeakUpperGradient.congr_ae_fun`.
* `RiemannianManifold.metricDerivative_eq_enorm_curveVelocity`,
  `RiemannianManifold.descendingSlope_le_enorm_mgradient`,
  `RiemannianManifold.exists_lipschitzWith_of_contMDiff`,
  `RiemannianManifold.isStrongUpperGradient_norm_mgradient`,
  `RiemannianManifold.isWeakUpperGradient_norm_mgradient`.
* `RiemannianManifold.exists_ae_eq_isWeakUpperGradient_of_hasWeakMGradientLp`,
  `RiemannianManifold.isWeakUpperGradient_of_hasWeakMGradientLp_continuous`.

## References

* Brian Allen, Edward Bryden, *Exploring a modification of dp convergence*, arXiv:2311.13450
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Interval

/-! ### 1. Minimal `p`-weak upper gradients and Newton–Sobolev membership -/

namespace MeasureTheory

section MinimalNewtonDefs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A function `g : X → ℝ≥0∞` is a *minimal `p`-weak upper gradient* of `u : X → ℝ` with respect to
`μ` if `g` is an `L^p(μ)`-integrable `p`-weak upper gradient of `u` satisfying `g ≤ᵐ[μ] h` for every
`L^p(μ)`-integrable `p`-weak upper gradient `h` of `u`. -/
def IsMinimalWeakUpperGradient (p : ℝ) (μ : Measure X) (u : X → ℝ) (g : X → ℝ≥0∞) : Prop :=
  AEMeasurable g μ ∧ eLpNorm g (ENNReal.ofReal p) μ < ⊤ ∧ IsWeakUpperGradient p μ u g ∧
    ∀ h : X → ℝ≥0∞, AEMeasurable h μ → eLpNorm h (ENNReal.ofReal p) μ < ⊤ →
      IsWeakUpperGradient p μ u h → g ≤ᵐ[μ] h

/-- Explicit unfolding formula for `IsMinimalWeakUpperGradient`. -/
theorem isMinimalWeakUpperGradient_def (p : ℝ) (μ : Measure X) (u : X → ℝ) (g : X → ℝ≥0∞) :
    IsMinimalWeakUpperGradient p μ u g =
      (AEMeasurable g μ ∧ eLpNorm g (ENNReal.ofReal p) μ < ⊤ ∧ IsWeakUpperGradient p μ u g ∧
        ∀ h : X → ℝ≥0∞, AEMeasurable h μ → eLpNorm h (ENNReal.ofReal p) μ < ⊤ →
          IsWeakUpperGradient p μ u h → g ≤ᵐ[μ] h) := by
  rw [IsMinimalWeakUpperGradient]

/-- Logical characterization of `IsMinimalWeakUpperGradient`. -/
@[grind =]
theorem isMinimalWeakUpperGradient_iff {p : ℝ} {μ : Measure X} {u : X → ℝ} {g : X → ℝ≥0∞} :
    IsMinimalWeakUpperGradient p μ u g ↔
      AEMeasurable g μ ∧ eLpNorm g (ENNReal.ofReal p) μ < ⊤ ∧ IsWeakUpperGradient p μ u g ∧
        ∀ h : X → ℝ≥0∞, AEMeasurable h μ → eLpNorm h (ENNReal.ofReal p) μ < ⊤ →
          IsWeakUpperGradient p μ u h → g ≤ᵐ[μ] h := by
  rw [IsMinimalWeakUpperGradient]

theorem IsMinimalWeakUpperGradient.aemeasurable {p : ℝ} {μ : Measure X} {u : X → ℝ}
    {g : X → ℝ≥0∞} (hg : IsMinimalWeakUpperGradient p μ u g) : AEMeasurable g μ :=
  hg.1

theorem IsMinimalWeakUpperGradient.eLpNorm_lt_top {p : ℝ} {μ : Measure X} {u : X → ℝ}
    {g : X → ℝ≥0∞} (hg : IsMinimalWeakUpperGradient p μ u g) :
    eLpNorm g (ENNReal.ofReal p) μ < ⊤ :=
  hg.2.1

theorem IsMinimalWeakUpperGradient.isWeakUpperGradient {p : ℝ} {μ : Measure X} {u : X → ℝ}
    {g : X → ℝ≥0∞} (hg : IsMinimalWeakUpperGradient p μ u g) :
    IsWeakUpperGradient p μ u g :=
  hg.2.2.1

theorem IsMinimalWeakUpperGradient.le_ae {p : ℝ} {μ : Measure X} {u : X → ℝ} {g h : X → ℝ≥0∞}
    (hg : IsMinimalWeakUpperGradient p μ u g) (hh_meas : AEMeasurable h μ)
    (hh_lp : eLpNorm h (ENNReal.ofReal p) μ < ⊤) (hh : IsWeakUpperGradient p μ u h) :
    g ≤ᵐ[μ] h :=
  hg.2.2.2 h hh_meas hh_lp hh

/-- Almost-everywhere uniqueness of minimal `p`-weak upper gradients. -/
theorem IsMinimalWeakUpperGradient.ae_eq {p : ℝ} {μ : Measure X} {u : X → ℝ} {g₁ g₂ : X → ℝ≥0∞}
    (h₁ : IsMinimalWeakUpperGradient p μ u g₁) (h₂ : IsMinimalWeakUpperGradient p μ u g₂) :
    g₁ =ᵐ[μ] g₂ :=
  (h₁.le_ae h₂.1 h₂.2.1 h₂.2.2.1).antisymm (h₂.le_ae h₁.1 h₁.2.1 h₁.2.2.1)

/-- Almost-everywhere invariance of `IsMinimalWeakUpperGradient` in the gradient density (`0 < p`,
Borel space). -/
theorem IsMinimalWeakUpperGradient.congr_ae [BorelSpace X] {p : ℝ} (hp : 0 < p) {μ : Measure X}
    {u : X → ℝ} {g₁ g₂ : X → ℝ≥0∞} (h₁ : IsMinimalWeakUpperGradient p μ u g₁)
    (h12 : g₁ =ᵐ[μ] g₂) : IsMinimalWeakUpperGradient p μ u g₂ :=
  ⟨h₁.1.congr h12, eLpNorm_congr_ae h12 ▸ h₁.2.1, h₁.2.2.1.congr_ae hp h12,
    fun h hm hlp hw ↦ h12.symm.le.trans (h₁.2.2.2 h hm hlp hw)⟩

/-- A real-valued function `u : X → ℝ` belongs to the Newton–Sobolev space `N^{1,p}(X, d, μ)`
(`MemNewtonSobolev p μ u`) if `u ∈ L^p(μ)` and `u` admits an `L^p(μ)`-integrable `p`-weak upper
gradient. -/
def MemNewtonSobolev (p : ℝ) (μ : Measure X) (u : X → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) μ ∧
    ∃ g : X → ℝ≥0∞, AEMeasurable g μ ∧ eLpNorm g (ENNReal.ofReal p) μ < ⊤ ∧
      IsWeakUpperGradient p μ u g

/-- Explicit unfolding formula for `MemNewtonSobolev`. -/
theorem memNewtonSobolev_def (p : ℝ) (μ : Measure X) (u : X → ℝ) :
    MemNewtonSobolev p μ u =
      (MemLp u (ENNReal.ofReal p) μ ∧
        ∃ g : X → ℝ≥0∞, AEMeasurable g μ ∧ eLpNorm g (ENNReal.ofReal p) μ < ⊤ ∧
          IsWeakUpperGradient p μ u g) := by
  rw [MemNewtonSobolev]

/-- Logical characterization of `MemNewtonSobolev`. -/
@[grind =]
theorem memNewtonSobolev_iff {p : ℝ} {μ : Measure X} {u : X → ℝ} :
    MemNewtonSobolev p μ u ↔
      MemLp u (ENNReal.ofReal p) μ ∧
        ∃ g : X → ℝ≥0∞, AEMeasurable g μ ∧ eLpNorm g (ENNReal.ofReal p) μ < ⊤ ∧
          IsWeakUpperGradient p μ u g := by
  rw [MemNewtonSobolev]

theorem MemNewtonSobolev.memLp {p : ℝ} {μ : Measure X} {u : X → ℝ} (hu : MemNewtonSobolev p μ u) :
    MemLp u (ENNReal.ofReal p) μ :=
  hu.1

theorem MemNewtonSobolev.of_isMinimalWeakUpperGradient {p : ℝ} {μ : Measure X} {u : X → ℝ}
    {g : X → ℝ≥0∞} (hu : MemLp u (ENNReal.ofReal p) μ)
    (hg : IsMinimalWeakUpperGradient p μ u g) : MemNewtonSobolev p μ u :=
  ⟨hu, g, hg.1, hg.2.1, hg.2.2.1⟩

/-- Negation preserves Newton–Sobolev membership. -/
theorem MemNewtonSobolev.neg {p : ℝ} {μ : Measure X} {u : X → ℝ} (hu : MemNewtonSobolev p μ u) :
    MemNewtonSobolev p μ (-u) := by
  obtain ⟨hulp, g, hgm, hglp, hgw⟩ := hu
  exact ⟨hulp.neg, g, hgm, hglp, hgw.neg⟩

/-- Scalar multiplication preserves Newton–Sobolev membership. -/
theorem MemNewtonSobolev.const_smul {p : ℝ} {μ : Measure X} {u : X → ℝ}
    (hu : MemNewtonSobolev p μ u) (c : ℝ) : MemNewtonSobolev p μ (c • u) := by
  obtain ⟨hulp, g, hgm, hglp, hgw⟩ := hu
  refine ⟨hulp.const_smul c, ‖c‖ₑ • g, hgm.const_mul ‖c‖ₑ, ?_, hgw.const_smul c⟩
  have hsmul : (‖c‖ₑ • g : X → ℝ≥0∞) = (‖c‖₊ : ℝ≥0) • g := by
    ext x; simp [Pi.smul_apply, ENNReal.smul_def, eNorm_eq_nnNorm]
  rw [hsmul, eLpNorm_const_smul_nnreal]
  exact ENNReal.mul_lt_top eNorm_lt_top hglp

/-- Addition preserves Newton–Sobolev membership (`0 < p`). -/
theorem MemNewtonSobolev.add {p : ℝ} (hp : 0 < p) {μ : Measure X} {u₁ u₂ : X → ℝ}
    (h₁ : MemNewtonSobolev p μ u₁) (h₂ : MemNewtonSobolev p μ u₂) :
    MemNewtonSobolev p μ (u₁ + u₂) := by
  obtain ⟨h1lp, g₁, h1m, h1glp, h1w⟩ := h₁
  obtain ⟨h2lp, g₂, h2m, h2glp, h2w⟩ := h₂
  refine ⟨h1lp.add h2lp, g₁ + g₂, h1m.add h2m, ?_, h1w.add hp h2w⟩
  exact (eLpNorm_add_le' (f := g₁) (g := g₂) (ENNReal.ofReal p)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _) (ENNReal.add_lt_top.2 ⟨h1glp, h2glp⟩))

end MinimalNewtonDefs

section MetricMeasureStability

variable {X : Type*} [MetricSpace X]

omit [MetricSpace X] in
private lemma eLpNorm_lt_top_iff_lintegral_rpow_lt_top [MeasurableSpace X] {p : ℝ} (hp : 0 < p)
    {μ : Measure X} {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) :
    eLpNorm g (ENNReal.ofReal p) μ < ⊤ ↔ ∫⁻ x, g x ^ p ∂μ < ⊤ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  simp only [eNorm_eq_self]
  refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp.le) h.ne⟩
  have h1 : ((∫⁻ x, g x ^ p ∂μ) ^ (1 / p)) ^ p < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hp.le h.ne
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h1

private lemma lintegral_reverse_unit {γ : ℝ → X} (f : X → ℝ≥0∞) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ t in Ioc a b, f (γ (1 - t)) * TauCeti.metricDerivative (fun s ↦ γ (1 - s)) t =
      ∫⁻ t in Ioc (1 - b) (1 - a), f (γ t) * TauCeti.metricDerivative γ t := by
  have hmd (t : ℝ) : TauCeti.metricDerivative (fun s ↦ γ (1 - s)) t =
      TauCeti.metricDerivative γ (1 - t) := by
    simpa [sub_eq_add_neg, add_comm] using TauCeti.metricDerivative_comp_mul_add γ (-1) 1 t
  simp_rw [hmd]
  have hsub := TauCeti.setLIntegral_comp_mul_add_uIoc
    (fun s ↦ f (γ s) * TauCeti.metricDerivative γ s) (c := -1) (by norm_num) 1 a b
  have h1 : (-1 : ℝ) * a + 1 = 1 - a := by ring
  have h2 : (-1 : ℝ) * b + 1 = 1 - b := by ring
  have hc : |(-1 : ℝ)⁻¹| = 1 := by norm_num
  rw [h1, h2, hc, ENNReal.ofReal_one, one_mul, uIoc_of_le hab, uIoc_comm,
    uIoc_of_le (by linarith)] at hsub
  rw [← hsub]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  have ht : (-1 : ℝ) * t + 1 = 1 - t := by ring
  rw [ht]

private lemma eq_zero_at_zero_of_continuousOn {γ : ℝ → X}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) {w : X → ℝ}
    (hw : ContinuousOn (w ∘ γ) (Icc 0 1)) {E : Set X} (hE_sub : ∀ x, w x ≠ 0 → x ∈ E)
    (hpos : 0 < ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γ t)
    (hE0 : ∫⁻ t in Ioc (0 : ℝ) 1, E.indicator 1 (γ t) * TauCeti.metricDerivative γ t = 0) :
    w (γ 0) = 0 := by
  let L : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ s in Ioc (0 : ℝ) t, TauCeti.metricDerivative γ s
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | L t = 0}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simp [L]⟩
  have hS_bdd : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup S
  have ht₀_ge : 0 ≤ t₀ := le_csSup hS_bdd h0S
  have ht₀_le : t₀ ≤ 1 := csSup_le ⟨0, h0S⟩ fun t ht ↦ ht.1.2
  have hLt₀ : L t₀ = 0 := by
    rcases ht₀_ge.eq_or_lt with h0 | ht₀_pos
    · simp [L, ← h0]
    · have hIoo : ∫⁻ s in Ioo (0 : ℝ) t₀, TauCeti.metricDerivative γ s = 0 := by
        have hunion : Ioo (0 : ℝ) t₀ =
            ⋃ n : ℕ, Ioc (0 : ℝ) (max 0 (t₀ - 1 / ((n : ℝ) + 1))) := by
          ext s; simp only [mem_Ioo, mem_iUnion, mem_Ioc]
          refine ⟨fun ⟨hs0, hst⟩ ↦ ?_, fun ⟨n, hs0, hle⟩ ↦ ⟨hs0, ?_⟩⟩
          · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hst)
            exact ⟨n, hs0, le_trans (by linarith) (le_max_right _ _)⟩
          · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            rcases le_max_iff.1 hle with h | h <;> linarith
        rw [hunion, ← nonpos_iff_eq_zero]
        refine (lintegral_iUnion_le _ _).trans ?_
        rw [nonpos_iff_eq_zero, tsum_eq_zero_iff]
        intro n
        have hposn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨u, huS, hru⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩
          (max_lt ht₀_pos (by linarith : t₀ - 1 / ((n : ℝ) + 1) < t₀))
        exact nonpos_iff_eq_zero.1
          ((lintegral_mono_set (Ioc_subset_Ioc_right hru.le)).trans huS.2.le)
      change ∫⁻ s in Ioc (0 : ℝ) t₀, TauCeti.metricDerivative γ s = 0
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, hIoo]
  have hγt₀ : γ t₀ = γ 0 := by
    rw [← edist_eq_zero, edist_comm]
    have hle := hγ.edist_le_lintegral_metricDerivative (s := 0) (u := t₀)
      left_mem_uIcc (Icc_subset_uIcc ⟨ht₀_ge, ht₀_le⟩)
    rw [uIoc_of_le ht₀_ge] at hle
    exact nonpos_iff_eq_zero.1 (hle.trans hLt₀.le)
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_le fun h1 ↦ hpos.ne' (h1 ▸ hLt₀)
  by_contra hne0
  have hne : w (γ t₀) ≠ 0 := hγt₀.symm ▸ hne0
  have hmem : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t₀, w (γ s) ≠ 0 :=
    (hw.continuousWithinAt ⟨ht₀_ge, ht₀_le⟩).tendsto (isOpen_ne.mem_nhds hne)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  set r := min 1 (t₀ + δ / 2)
  have hr_gt : t₀ < r := lt_min ht₀_lt (by linarith)
  have hr_le : r ≤ 1 := min_le_left _ _
  have hIoc0 : ∫⁻ s in Ioc t₀ r, TauCeti.metricDerivative γ s = 0 := by
    refine nonpos_iff_eq_zero.1 ?_
    calc ∫⁻ s in Ioc t₀ r, TauCeti.metricDerivative γ s
        = ∫⁻ s in Ioc t₀ r, E.indicator 1 (γ s) * TauCeti.metricDerivative γ s :=
          setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            have hs_dist : dist s t₀ < δ := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
              linarith [hs.2.trans (min_le_right _ _)]
            have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨ht₀_ge.trans hs.1.le, hs.2.trans hr_le⟩
            simp [Set.indicator_of_mem (hE_sub _ (hδ ⟨Metric.mem_ball.2 hs_dist, hs_mem⟩))]
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, E.indicator 1 (γ s) * TauCeti.metricDerivative γ s :=
          lintegral_mono_set (Ioc_subset_Ioc ht₀_ge hr_le)
      _ = 0 := hE0
  have hLr : L r = 0 := by
    simp only [L]
    rw [← Ioc_union_Ioc_eq_Ioc ht₀_ge hr_gt.le,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    exact (congrArg₂ (· + ·) hLt₀ hIoc0).trans (zero_add 0)
  exact hr_gt.not_ge (le_csSup hS_bdd ⟨⟨ht₀_ge.trans hr_gt.le, hr_le⟩, hLr⟩)

private lemma comp_mul_add_ac {γ : ℝ → X} {a b c d : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ (c * a + d) (c * b + d)) (hc : c ≠ 0) :
    AbsolutelyContinuousOnInterval (fun t ↦ γ (c * t + d)) a b := by
  have hL (s u : ℝ) : ∫⁻ r in Ι s u, TauCeti.metricDerivative (fun t ↦ γ (c * t + d)) r =
      ∫⁻ r in Ι (c * s + d) (c * u + d), TauCeti.metricDerivative γ r := by
    simpa using TauCeti.setLIntegral_metricDerivative_comp_mul_add_rpow 1 γ hc d s u
  have hmem {s : ℝ} (hs : s ∈ uIcc a b) : c * s + d ∈ uIcc (c * a + d) (c * b + d) := by
    rcases le_total a b with hab | hba <;> rcases le_total 0 c with hc0 | hc0
    · rw [uIcc_of_le hab] at hs; rw [uIcc_of_le (by nlinarith)]
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    · rw [uIcc_of_le hab] at hs; rw [uIcc_comm, uIcc_of_le (by nlinarith)]
      exact ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
    · rw [uIcc_comm, uIcc_of_le hba] at hs; rw [uIcc_comm, uIcc_of_le (by nlinarith)]
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    · rw [uIcc_comm, uIcc_of_le hba] at hs; rw [uIcc_of_le (by nlinarith)]
      exact ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
  refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
    (by rw [hL]; exact hγ.lintegral_metricDerivative_lt_top.ne) fun s hs u hu ↦ ?_
  rw [hL]
  exact hγ.edist_le_lintegral_metricDerivative (hmem hs) (hmem hu)

private lemma eq_zero_at_endpoints_of_continuousOn {γ : ℝ → X}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) {w : X → ℝ}
    (hw : ContinuousOn (fun t ↦ w (γ t)) (Icc 0 1)) {E : Set X} (hE_sub : ∀ x, w x ≠ 0 → x ∈ E)
    (hpos : 0 < ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γ t)
    (hE0 : ∫⁻ t in Ioc (0 : ℝ) 1, E.indicator 1 (γ t) * TauCeti.metricDerivative γ t = 0) :
    w (γ 0) = 0 ∧ w (γ 1) = 0 := by
  refine ⟨eq_zero_at_zero_of_continuousOn hγ hw hE_sub hpos hE0, ?_⟩
  let γrev : ℝ → X := fun t ↦ γ (1 - t)
  have hγrev_ac : AbsolutelyContinuousOnInterval γrev 0 1 := by
    have hsym : AbsolutelyContinuousOnInterval γ ((-1 : ℝ) * 0 + 1) ((-1 : ℝ) * 1 + 1) := by
      simpa using hγ.symm
    convert comp_mul_add_ac hsym (by norm_num) using 1
    ext t; simp [γrev, sub_eq_add_neg, add_comm]
  have hwrev : ContinuousOn (fun t ↦ w (γrev t)) (Icc 0 1) :=
    hw.comp (continuousOn_const.sub continuousOn_id) fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hrev_len : 0 < ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γrev t := by
    have h := lintegral_reverse_unit (γ := γ) (fun _ ↦ 1) zero_le_one
    simp only [sub_self, sub_zero, one_mul] at h
    exact h.symm ▸ hpos
  have hrev_E0 : ∫⁻ t in Ioc (0 : ℝ) 1, E.indicator 1 (γrev t) *
      TauCeti.metricDerivative γrev t = 0 := by
    have h := lintegral_reverse_unit (γ := γ) (E.indicator 1) zero_le_one
    simp only [sub_self, sub_zero] at h
    exact h.trans hE0
  simpa [γrev] using eq_zero_at_zero_of_continuousOn hγrev_ac hwrev hE_sub hrev_len hrev_E0

private lemma pos_length_of_edist_gt_lintegral {γ : ℝ → X} {u : X → ℝ} {g : X → ℝ≥0∞}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1)
    (hlt : ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t <
      edist (u (γ 0)) (u (γ 1))) :
    0 < ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γ t := by
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have heq01 : γ 0 = γ 1 := by
    rw [← edist_eq_zero]
    have hle := hγ.edist_le_lintegral_metricDerivative left_mem_uIcc right_mem_uIcc
    rw [uIoc_of_le (zero_le_one' ℝ)] at hle
    exact nonpos_iff_eq_zero.1 (hle.trans h0.le)
  rw [heq01, edist_self] at hlt
  exact not_lt_bot hlt

private lemma affineSubcurve_ac {γ : ℝ → X} (hγ : AbsolutelyContinuousOnInterval γ 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    AbsolutelyContinuousOnInterval (fun t ↦ γ ((1 - t) * a + t * b)) 0 1 := by
  rcases hab.eq_or_lt with rfl | hlt
  · have : (fun t ↦ γ ((1 - t) * a + t * a)) = fun _ ↦ γ a := funext fun t ↦ by ring_nf
    exact this ▸ (LipschitzWith.const (γ a)).lipschitzOnWith.absolutelyContinuousOnInterval
  · have hlin : (fun t ↦ γ ((1 - t) * a + t * b)) = fun t ↦ γ ((b - a) * t + a) :=
      funext fun t ↦ by ring_nf
    rw [hlin]
    have hsub : uIcc ((b - a) * 0 + a) ((b - a) * 1 + a) ⊆ uIcc (0 : ℝ) 1 := by
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
      exact uIcc_subset_uIcc (Icc_subset_uIcc ⟨ha, hab.trans hb⟩)
        (Icc_subset_uIcc ⟨ha.trans hab, hb⟩)
    exact comp_mul_add_ac (hγ.mono hsub) (sub_pos.2 hlt).ne'

/-- **Shanmugalingam a.e.-modification stability of weak upper gradients.** On a Borel metric
space, if `u₁ =ᵐ[μ] u₂` and both `u₁` and `u₂` admit `L^p(μ)`-integrable `p`-weak upper
gradients (`0 < p`), then every `L^p(μ)`-integrable `p`-weak upper gradient of `u₂` is also a
`p`-weak upper gradient of `u₁`. -/
theorem IsWeakUpperGradient.congr_ae_fun [MeasurableSpace X] [BorelSpace X] {p : ℝ} (hp : 0 < p)
    {μ : Measure X} {u₁ u₂ : X → ℝ} {g₁ g₂ : X → ℝ≥0∞} (hu : u₁ =ᵐ[μ] u₂)
    (h1m : AEMeasurable g₁ μ) (h1lp : eLpNorm g₁ (ENNReal.ofReal p) μ < ⊤)
    (hw₁ : IsWeakUpperGradient p μ u₁ g₁)
    (h2m : AEMeasurable g₂ μ) (h2lp : eLpNorm g₂ (ENNReal.ofReal p) μ < ⊤)
    (hw₂ : IsWeakUpperGradient p μ u₂ g₂) :
    IsWeakUpperGradient p μ u₁ g₂ := by
  let w : X → ℝ := u₁ - u₂
  let H : X → ℝ≥0∞ := h1m.mk g₁ + h2m.mk g₂
  have hH_meas : Measurable H := h1m.measurable_mk.add h2m.measurable_mk
  have hH_ae : g₁ + g₂ =ᵐ[μ] H := h1m.ae_eq_mk.add h2m.ae_eq_mk
  have hHw : IsWeakUpperGradient p μ w H := (hw₁.sub hp hw₂).congr_ae hp hH_ae
  have hH_lp : ∫⁻ x, H x ^ p ∂μ < ⊤ := by
    rw [← eLpNorm_lt_top_iff_lintegral_rpow_lt_top hp hH_meas.aemeasurable,
      ← eLpNorm_congr_ae hH_ae]
    exact (eLpNorm_add_le' (f := g₁) (g := g₂) (ENNReal.ofReal p)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _) (ENNReal.add_lt_top.2 ⟨h1lp, h2lp⟩))
  let E : Set X := toMeasurable μ {x | w x ≠ 0}
  have hE_null : μ E = 0 := by
    rw [measure_toMeasurable]
    exact measure_mono_null
      (show {x | w x ≠ 0} ⊆ {x | ¬ u₁ x = u₂ x} from fun x hx h ↦ hx (sub_eq_zero.2 h))
      (ae_iff.1 hu)
  let Γ_E : Set (ℝ → X) :=
    {γ | 0 < ∫⁻ t in Ioc (0 : ℝ) 1, E.indicator 1 (γ t) * TauCeti.metricDerivative γ t}
  let Γ_top : Set (ℝ → X) :=
    {γ | ∫⁻ t in Ioc (0 : ℝ) 1, H (γ t) * TauCeti.metricDerivative γ t = ⊤}
  let Γ_viol : Set (ℝ → X) :=
    {γ | AbsolutelyContinuousOnInterval γ 0 1 ∧
      ∫⁻ t in Ioc (0 : ℝ) 1, H (γ t) * TauCeti.metricDerivative γ t < edist (w (γ 0)) (w (γ 1))}
  let Γ_sub : Set (ℝ → X) :=
    {γ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ (fun t ↦ γ ((1 - t) * a + t * b)) ∈ Γ_viol}
  let Γ_w₂ : Set (ℝ → X) :=
    {γ | AbsolutelyContinuousOnInterval γ 0 1 ∧
      ∫⁻ t in Ioc (0 : ℝ) 1, g₂ (γ t) * TauCeti.metricDerivative γ t < edist (u₂ (γ 0)) (u₂ (γ 1))}
  have hmod_E : curveModulus p μ Γ_E = 0 :=
    curveModulus_pos_lintegral_indicator_eq_zero hp (measurableSet_toMeasurable μ _) hE_null
  have hmod_top : curveModulus p μ Γ_top = 0 :=
    curveModulus_eq_zero_of_exists_lintegral_eq_top hp hH_meas hH_lp fun _ h ↦ h
  have hmod_sub : curveModulus p μ Γ_sub = 0 :=
    nonpos_iff_eq_zero.1 ((curveModulus_le_of_affineSubcurve fun _ h ↦ h).trans
      (isWeakUpperGradient_iff.1 hHw).le)
  rw [isWeakUpperGradient_iff, ← nonpos_iff_eq_zero]
  refine (curveModulus_mono (Γ₂ := Γ_w₂ ∪ Γ_E ∪ Γ_top ∪ Γ_sub) fun γ hγ ↦ ?_).trans
    (curveModulus_eq_zero_union hp
      (curveModulus_eq_zero_union hp
        (curveModulus_eq_zero_union hp (isWeakUpperGradient_iff.1 hw₂) hmod_E) hmod_top)
      hmod_sub).le
  by_contra hnot
  simp only [mem_union, not_or] at hnot
  obtain ⟨⟨⟨hnot_w₂, hnot_E⟩, hnot_top⟩, hnot_sub⟩ := hnot
  have hnot_w₂' : edist (u₂ (γ 0)) (u₂ (γ 1)) ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, g₂ (γ t) * TauCeti.metricDerivative γ t :=
    not_lt.1 fun h ↦ hnot_w₂ ⟨hγ.1, h⟩
  have hpos_len := pos_length_of_edist_gt_lintegral hγ.1 hγ.2
  have hsub_le : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      edist (w (γ a)) (w (γ b)) ≤
        ∫⁻ t in Ioc a b, H (γ t) * TauCeti.metricDerivative γ t := fun a b ha hab hb ↦ by
    let σ : ℝ → X := fun t ↦ γ ((1 - t) * a + t * b)
    have hnot_viol : edist (w (σ 0)) (w (σ 1)) ≤
        ∫⁻ t in Ioc (0 : ℝ) 1, H (σ t) * TauCeti.metricDerivative σ t :=
      not_lt.1 fun hlt ↦ hnot_sub ⟨a, b, ha, hab, hb, affineSubcurve_ac hγ.1 ha hab hb, hlt⟩
    have h0 : σ 0 = γ a := by simp [σ]
    have h1 : σ 1 = γ b := by simp [σ]
    rw [h0, h1] at hnot_viol
    refine hnot_viol.trans ?_
    have hmono := lintegral_metricDerivative_affineSubcurve_le γ H ha hab hb
    rcases hab.eq_or_lt with rfl | hlt
    · have : σ = fun _ ↦ γ a := funext fun t ↦ by simp [σ]; ring_nf
      simp [this]
    · set c := b - a
      have hc : 0 < c := sub_pos.2 hlt
      have hσ_eq : σ = fun s ↦ γ (c * s + a) := funext fun s ↦ by
        simp only [σ, c]; congr 1; ring
      have hint : (fun t ↦ H (σ t) * TauCeti.metricDerivative σ t) =
          fun t ↦ ENNReal.ofReal |c| *
            (H (γ (c * t + a)) * TauCeti.metricDerivative γ (c * t + a)) := by
        ext t; rw [hσ_eq, TauCeti.metricDerivative_comp_mul_add]; ring
      rw [hint, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← uIoc_of_le (zero_le_one' ℝ),
        TauCeti.setLIntegral_comp_mul_add_uIoc
          (fun u ↦ H (γ u) * TauCeti.metricDerivative γ u) hc.ne' a 0 1]
      have hcancel : ENNReal.ofReal |c| * ENNReal.ofReal |c⁻¹| = 1 := by
        rw [abs_of_pos hc, abs_of_pos (inv_pos.2 hc), ← ENNReal.ofReal_mul hc.le,
          mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
      have hca0 : c * 0 + a = a := by ring
      have hca1 : c * 1 + a = b := by dsimp [c]; ring
      rw [hca0, hca1, uIoc_of_le hab, ← mul_assoc, hcancel, one_mul]
  have hw_ac : AbsolutelyContinuousOnInterval (w ∘ γ) 0 1 := by
    refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
      (m := fun t ↦ H (γ t) * TauCeti.metricDerivative γ t) ?_ fun s hs u hu ↦ ?_
    · rw [uIoc_of_le (zero_le_one' ℝ)]; exact hnot_top
    · rw [uIcc_of_le (zero_le_one' ℝ)] at hs hu
      rcases le_total s u with hsu | hus
      · rw [uIoc_of_le hsu]; exact hsub_le s u hs.1 hsu hu.2
      · rw [edist_comm, uIoc_comm, uIoc_of_le hus]; exact hsub_le u s hu.1 hus hs.2
  have hw_cont : ContinuousOn (w ∘ γ) (Icc 0 1) := by
    have h := hw_ac.continuousOn; rwa [uIcc_of_le (zero_le_one' ℝ)] at h
  obtain ⟨hw0, hw1⟩ := eq_zero_at_endpoints_of_continuousOn hγ.1 hw_cont
    (fun _ h ↦ subset_toMeasurable μ _ h) hpos_len (nonpos_iff_eq_zero.1 (le_of_not_gt hnot_E))
  exact hγ.2.not_ge (sub_eq_zero.1 hw0 ▸ sub_eq_zero.1 hw1 ▸ hnot_w₂')

/-- Almost-everywhere modification invariance of `IsMinimalWeakUpperGradient` for functions in
`N^{1,p}` (`0 < p`, Borel metric space). -/
theorem IsMinimalWeakUpperGradient.congr_ae_fun [MeasurableSpace X] [BorelSpace X] {p : ℝ}
    (hp : 0 < p) {μ : Measure X} {u₁ u₂ : X → ℝ} {g₁ g₂ : X → ℝ≥0∞} (hu : u₁ =ᵐ[μ] u₂)
    (h₁ : IsMinimalWeakUpperGradient p μ u₁ g₁)
    (h2m : AEMeasurable g₂ μ) (h2lp : eLpNorm g₂ (ENNReal.ofReal p) μ < ⊤)
    (hw₂ : IsWeakUpperGradient p μ u₂ g₂) :
    IsMinimalWeakUpperGradient p μ u₂ g₁ :=
  ⟨h₁.1, h₁.2.1, hw₂.congr_ae_fun hp hu.symm h2m h2lp h₁.1 h₁.2.1 h₁.2.2.1,
    fun h hm hlp hw ↦ h₁.2.2.2 h hm hlp (h₁.2.2.1.congr_ae_fun hp hu h₁.1 h₁.2.1 hm hlp hw)⟩

private lemma curveModulus_continuous_ae_eq_ne_eq_zero [MeasurableSpace X] {p : ℝ} (hp : 0 < p)
    {μ : Measure X} {u u' : X → ℝ} (hu : Continuous u) (heq : u' =ᵐ[μ] u) :
    curveModulus p μ
      {γ : ℝ → X | AbsolutelyContinuousOnInterval γ 0 1 ∧ ContinuousOn (u' ∘ γ) (Icc 0 1) ∧
        0 < ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γ t ∧
        (u (γ 0) ≠ u' (γ 0) ∨ u (γ 1) ≠ u' (γ 1))} = 0 := by
  let E : Set X := toMeasurable μ {x | u' x ≠ u x}
  have hE_null : μ E = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 heq
  rw [← nonpos_iff_eq_zero]
  refine (curveModulus_mono (Γ₂ := {γ : ℝ → X | 0 < ∫⁻ t in Ioc (0 : ℝ) 1,
      E.indicator 1 (γ t) * TauCeti.metricDerivative γ t}) fun γ hγ ↦ ?_).trans
    (curveModulus_pos_lintegral_indicator_eq_zero hp (measurableSet_toMeasurable μ _) hE_null).le
  obtain ⟨hγac, hu'cont, hpos, hne⟩ := hγ
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    have h0 := hγac.continuousOn'; rwa [uIcc_of_le (zero_le_one' ℝ)] at h0
  have hw_cont : ContinuousOn (fun t ↦ u' (γ t) - u (γ t)) (Icc 0 1) :=
    hu'cont.sub (hu.continuousOn.comp hγ_cont fun _ _ ↦ mem_univ _)
  by_contra hnot
  obtain ⟨h0, h1⟩ := eq_zero_at_endpoints_of_continuousOn hγac hw_cont
    (fun _ h ↦ subset_toMeasurable μ _ (sub_ne_zero.1 h)) hpos
    (nonpos_iff_eq_zero.1 (le_of_not_gt hnot))
  exact hne.elim (fun h ↦ h (sub_eq_zero.1 h0).symm) (fun h ↦ h (sub_eq_zero.1 h1).symm)

end MetricMeasureStability

end MeasureTheory

/-! ### 2. `C¹` functions and curve metric derivatives on Riemannian manifolds -/

namespace RiemannianManifold

section C1UpperGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The metric derivative of a `C¹` curve `γ : ℝ → M` in a Riemannian manifold equals the extended
Riemannian norm of its velocity vector `‖curveVelocity I γ t‖ₑ`. -/
theorem metricDerivative_eq_enorm_curveVelocity {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t) :
    TauCeti.metricDerivative γ t = ‖curveVelocity I γ t‖ₑ := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.metricDerivative_def]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨u, hu_open, htu, hγu⟩ := hγ.contMDiffOn' le_rfl (by simp)
    have hγu' : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ u := by simpa using hγu
    have hcont_v : ContinuousAt (fun s ↦ ‖curveVelocity I γ s‖) t := by
      have h1 := (hγu'.continuousOn_norm_mfderiv le_rfl hu_open (1 : ℝ)).continuousAt
        (hu_open.mem_nhds htu)
      simpa [curveVelocity_apply] using h1
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
    have hnear : ∀ᶠ s in 𝓝 t, s ∈ u ∧
        ‖curveVelocity I γ s‖ ≤ ‖curveVelocity I γ t‖ + (ε : ℝ) :=
      Filter.inter_mem (hu_open.mem_nhds htu) (hcont_v.eventually (ge_mem_nhds (by linarith)))
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1 hnear
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδpos), self_mem_nhdsWithin] with
      s hs _
    have hs_dist : dist s t < δ := Metric.mem_ball.1 hs
    have hseg : ∀ r ∈ uIcc s t, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ r ∧
        ‖curveVelocity I γ r‖ ≤ ‖curveVelocity I γ t‖ + (ε : ℝ) := fun r hr ↦ by
      have hr_dist : dist r t < δ := by
        rw [Real.dist_eq] at hs_dist ⊢
        rcases le_total s t with hst | hts
        · rw [uIcc_of_le hst] at hr
          rw [abs_lt]; constructor <;>
            linarith [hr.1, hr.2, (abs_lt.1 hs_dist).1, (abs_lt.1 hs_dist).2]
        · rw [uIcc_comm, uIcc_of_le hts] at hr
          rw [abs_lt]; constructor <;>
            linarith [hr.1, hr.2, (abs_lt.1 hs_dist).1, (abs_lt.1 hs_dist).2]
      exact ⟨(hγu' r (hδ hr_dist).1).contMDiffAt (hu_open.mem_nhds (hδ hr_dist).1),
        (hδ hr_dist).2⟩
    let K : ℝ≥0 := ⟨‖curveVelocity I γ t‖ + (ε : ℝ), by positivity⟩
    have hlip : LipschitzOnWith K γ (uIcc s t) :=
      TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
        ordConnected_uIcc (fun r hr ↦ (hseg r hr).1) (fun r hr ↦ (hseg r hr).2)
    have hdiv : edist (γ s) (γ t) / edist s t ≤ (K : ℝ≥0∞) :=
      ENNReal.div_le_of_le_mul' (by rw [mul_comm]; exact hlip left_mem_uIcc right_mem_uIcc)
    refine hdiv.trans_eq ?_
    have hK_eq : (K : ℝ≥0∞) = ENNReal.ofReal (‖curveVelocity I γ t‖ + (ε : ℝ)) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
    rw [hK_eq, ENNReal.ofReal_add (norm_nonneg _) (NNReal.coe_nonneg ε), ofReal_norm,
      ENNReal.ofReal_coe_nnreal]
  · set v := curveVelocity I γ t
    rcases eq_or_ne ‖v‖ₑ 0 with hv0 | hvne
    · rw [hv0]; exact bot_le
    · let ℓ : TangentSpace I (γ t) →L[ℝ] ℝ := innerSL ℝ v
      have hℓ_norm : ‖ℓ‖ₑ = ‖v‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        exact congrArg ENNReal.ofReal
          (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (TangentSpace I (γ t))) v)
      let ℓE : E →L[ℝ] ℝ :=
        ℓ.comp (LinearMap.id : E →ₗ[ℝ] TangentSpace I (γ t)).toContinuousLinearMap
      have hcomp_deriv : HasDerivAt (fun s ↦ ℓE (extChartAt I (γ t) (γ s))) (‖v‖ ^ 2) t := by
        have hchart : HasDerivAt (extChartAt I (γ t) ∘ γ) v t :=
          hasDerivAt_extChartAt_comp_curve
            (hasMFDerivAt_curveVelocity (hγ.mdifferentiableAt one_ne_zero))
        have hf := ℓE.hasFDerivAt.comp_hasDerivAt t hchart
        have heq : ℓE v = ‖v‖ ^ 2 :=
          innerSL_apply_apply (𝕜 := ℝ) v v ▸ real_inner_self_eq_norm_sq v
        exact heq ▸ hf
      have htend_num : Tendsto
          (fun s ↦ ‖ℓ (extChartAt I (γ t) (γ s) - extChartAt I (γ t) (γ t))‖ₑ / edist s t)
          (𝓝[≠] t) (𝓝 (‖v‖ₑ * ‖v‖ₑ)) := by
        have h1 := hcomp_deriv.tendsto_edist_div
        have hsq : ‖‖v‖ ^ 2‖ₑ = ‖v‖ₑ * ‖v‖ₑ := by
          rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), sq,
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
        rw [hsq] at h1
        exact h1.congr fun s ↦ by rw [eDist_eq_eNorm_sub, ← map_sub ℓE]; rfl
      suffices hmul : ∀ r : ℝ, 1 < r →
          ‖v‖ₑ ≤ ENNReal.ofReal r * TauCeti.metricDerivative γ t by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa only [add_zero] using
            tendsto_const_nhds (x := (1 : ℝ)) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
          simpa only [Function.comp_def, ENNReal.ofReal_one] using
            (ENNReal.continuous_ofReal.tendsto 1).comp h1
        have htend_r := ENNReal.Tendsto.mul_const h2 (Or.inl (by simp))
          (b := TauCeti.metricDerivative γ t)
        rw [one_mul] at htend_r
        exact ge_of_tendsto htend_r (Eventually.of_forall fun n ↦
          hmul _ (lt_add_of_pos_right 1 (by positivity)))
      intro r hr
      have hev := (hγ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))).eventually
        (eventually_enorm_apply_extChartAt_sub_le (I := I) (F := ℝ) (γ t) hr)
      have hle_lim : ‖v‖ₑ * ‖v‖ₑ ≤
          ENNReal.ofReal r * ‖v‖ₑ * TauCeti.metricDerivative γ t := by
        rw [TauCeti.metricDerivative_def]
        have hlim_le : limsup
            (fun s ↦ ‖ℓ (extChartAt I (γ t) (γ s) - extChartAt I (γ t) (γ t))‖ₑ / edist s t)
            (𝓝[≠] t) ≤
            limsup (fun s ↦ ENNReal.ofReal r * ‖v‖ₑ * (edist (γ s) (γ t) / edist s t))
              (𝓝[≠] t) := by
          refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
          filter_upwards [hev] with s hs
          have h1 := hs ℓ
          rw [hℓ_norm, edist_comm] at h1
          exact (ENNReal.div_le_div_right h1 _).trans_eq (mul_div_assoc _ _ _)
        rw [htend_num.limsup_eq] at hlim_le
        refine hlim_le.trans_eq ?_
        exact ENNReal.limsup_const_mul_of_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
      have hmul_comm : ENNReal.ofReal r * ‖v‖ₑ * TauCeti.metricDerivative γ t =
          ‖v‖ₑ * (ENNReal.ofReal r * TauCeti.metricDerivative γ t) := by ring
      rw [hmul_comm] at hle_lim
      exact (ENNReal.mul_le_mul_iff_right hvne eNorm_ne_top).1 hle_lim

/-- At every point `x`, the metric descending slope of a `C¹` function `f : M → ℝ` is bounded
above by `‖mgradient I f x‖ₑ`. -/
theorem descendingSlope_le_enorm_mgradient {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) :
    TauCeti.descendingSlope (fun y ↦ (f y : EReal)) x ≤ ‖mgradient I f x‖ₑ := by
  let φ := extChartAt I x
  let ℓ : TangentSpace I x →L[ℝ] ℝ := mvfderiv I f x
  have hℓ_norm : ‖ℓ‖ₑ = ‖mgradient I f x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_mgradient_eq_norm_mvfderiv]
  let idE : TangentSpace I x →L[ℝ] E :=
    (LinearMap.id : TangentSpace I x →ₗ[ℝ] E).toContinuousLinearMap
  have hderiv : HasFDerivWithinAt (f ∘ φ.symm) (ℓ : E →L[ℝ] ℝ) (range I) (φ x) :=
    (hf.mdifferentiableAt one_ne_zero).hasMFDerivAt.2
  have hlo : ∀ δ > 0, ∀ᶠ y in 𝓝 x,
      ‖f y - f x - ℓ (φ y - φ x)‖ₑ ≤ ENNReal.ofReal δ * ‖φ y - φ x‖ₑ := fun δ hδ ↦ by
    have hcont : Tendsto φ (𝓝 x) (𝓝[range I] (φ x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (continuousAt_extChartAt x)
        (Filter.mem_of_superset (extChartAt_source_mem_nhds (I := I) x) fun y hy ↦
          extChartAt_target_subset_range x (φ.map_source hy))
    filter_upwards [hcont.eventually (Asymptotics.isLittleO_iff.1 hderiv.isLittleO hδ),
      extChartAt_source_mem_nhds (I := I) x] with y hy hysrc
    simp only [Function.comp_apply, φ.left_inv hysrc, φ.left_inv (mem_extChartAt_source x)] at hy
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hδ.le]
    exact ENNReal.ofReal_le_ofReal hy
  suffices hbound : ∀ r : ℝ, 1 < r → ∀ δ > 0,
      TauCeti.descendingSlope (fun y ↦ (f y : EReal)) x ≤
        ENNReal.ofReal r * ‖mgradient I f x‖ₑ +
          ENNReal.ofReal δ * (ENNReal.ofReal r * ‖idE‖ₑ) by
    have hr : ∀ r : ℝ, 1 < r →
        TauCeti.descendingSlope (fun y ↦ (f y : EReal)) x ≤
          ENNReal.ofReal r * ‖mgradient I f x‖ₑ := fun r hr ↦ by
      have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have htend := tendsto_const_nhds (x := ENNReal.ofReal r * ‖mgradient I f x‖ₑ) |>.add
        (ENNReal.Tendsto.mul_const h0 (Or.inr (by finiteness : ENNReal.ofReal r * ‖idE‖ₑ ≠ ⊤)))
      rw [zero_mul, add_zero] at htend
      exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hbound r hr _ (by positivity))
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds (x := (1 : ℝ)) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto 1).comp h1
    have htend := ENNReal.Tendsto.mul_const h2 (Or.inr (eNorm_ne_top (x := mgradient I f x)))
    rw [one_mul] at htend
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦
      hr _ (lt_add_of_pos_right 1 (by positivity)))
  intro r hr δ hδ
  refine TauCeti.descendingSlope_le_of_eventually_le ?_
  filter_upwards [nhdsWithin_le_nhds (hlo δ hδ),
    nhdsWithin_le_nhds (eventually_enorm_apply_extChartAt_sub_le (I := I) (F := ℝ) x hr),
    nhdsWithin_le_nhds (eventually_enorm_apply_extChartAt_sub_le (I := I) (F := E) x hr)]
    with y hyl hyℓ hyid
  have hsub : ((f x : EReal) - (f y : EReal)).toENNReal ≤ ‖f y - f x‖ₑ := by
    rw [← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ← ofReal_norm, Real.norm_eq_abs, abs_sub_comm]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hid_le : ‖φ y - φ x‖ₑ ≤ ENNReal.ofReal r * ‖idE‖ₑ * edist x y := hyid idE
  calc ((f x : EReal) - (f y : EReal)).toENNReal
      ≤ ‖f y - f x‖ₑ := hsub
    _ = ‖ℓ (φ y - φ x) + (f y - f x - ℓ (φ y - φ x))‖ₑ := by ring_nf
    _ ≤ ‖ℓ (φ y - φ x)‖ₑ + ‖f y - f x - ℓ (φ y - φ x)‖ₑ := eNorm_add_le _ _
    _ ≤ ENNReal.ofReal r * ‖ℓ‖ₑ * edist x y + ENNReal.ofReal δ * ‖φ y - φ x‖ₑ :=
        add_le_add (hyℓ ℓ) hyl
    _ ≤ ENNReal.ofReal r * ‖mgradient I f x‖ₑ * edist x y +
          ENNReal.ofReal δ * (ENNReal.ofReal r * ‖idE‖ₑ * edist x y) := by
        rw [hℓ_norm]; exact add_le_add le_rfl (mul_le_mul_right hid_le _)
    _ = (ENNReal.ofReal r * ‖mgradient I f x‖ₑ +
          ENNReal.ofReal δ * (ENNReal.ofReal r * ‖idE‖ₑ)) * edist x y := by ring

/-- Every `C¹` real-valued function on a compact Riemannian manifold is globally Lipschitz. -/
theorem exists_lipschitzWith_of_contMDiff [CompactSpace M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) : ∃ C : ℝ≥0, LipschitzWith C f := by
  obtain ⟨B, hB⟩ := (continuous_norm_mgradient hf).bounded_above_of_compact_support
    (HasCompactSupport.of_compactSpace _)
  let C : ℝ≥0 := ⟨max B 1, by positivity⟩
  have hC0 : C ≠ 0 := fun h ↦ by
    have h0 : (C : ℝ) = 0 := congrArg NNReal.toReal h
    have : (1 : ℝ) ≤ 0 := h0 ▸ le_max_right B 1
    linarith
  refine ⟨C, fun x y ↦ ?_⟩
  rw [IsRiemannianManifold.out (I := I) x y]
  refine edist_le_mul_riemannianEDist hf hC0 (fun z v ↦ ?_) x y
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  rw [← norm_mgradient_eq_norm_mvfderiv]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hBz := hB z; rw [Real.norm_of_nonneg (norm_nonneg _)] at hBz
  exact hBz.trans (le_max_left B 1)

/-- For every `C¹` function `f` on a compact Riemannian manifold, `‖mgradient I f‖ₑ` is a strong
upper gradient of `f`. -/
theorem isStrongUpperGradient_norm_mgradient [CompactSpace M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    TauCeti.IsStrongUpperGradient (fun x ↦ (f x : EReal)) (fun x ↦ ‖mgradient I f x‖ₑ) := by
  obtain ⟨C, hC⟩ := exists_lipschitzWith_of_contMDiff (I := I) hf
  exact hC.locallyLipschitz.isStrongUpperGradient_descendingSlope.mono fun x ↦
    descendingSlope_le_enorm_mgradient (hf x)

/-- For every `C¹` function `f` on a compact Riemannian manifold and every `0 < p`,
`‖mgradient I f‖ₑ` is a `p`-weak upper gradient of `f` with respect to Riemannian volume. -/
theorem isWeakUpperGradient_norm_mgradient [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {p : ℝ} (hp : 0 < p) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    IsWeakUpperGradient p (TauCeti.riemannianVolume I M) f (fun x ↦ ‖mgradient I f x‖ₑ) :=
  (isStrongUpperGradient_norm_mgradient (I := I) hf).isWeakUpperGradient hp
    (TauCeti.riemannianVolume I M)

end C1UpperGradient

/-! ### 3. Fuglede `W^{1,p} → N^{1,p}` transfer on manifolds -/

section FugledeTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma exists_fast_subseq_tendsto_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : ℕ → α → ℝ} {p : ℝ} (hp : 0 < p)
    (hta : Tendsto (fun k ↦ ∫ x, |a k x| ^ p ∂μ) atTop (𝓝 0))
    (htb : Tendsto (fun k ↦ ∫ x, |b k x| ^ p ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ k, (∫ x, |a (φ k) x| ^ p ∂μ) ^ (1 / p) < (1 / 2 : ℝ) ^ (k + 1)) ∧
      (∀ k, (∫ x, |b (φ k) x| ^ p ∂μ) ^ (1 / p) < (1 / 2 : ℝ) ^ (k + 1)) := by
  have h1p : p⁻¹ ≠ 0 := inv_ne_zero hp.ne'
  have ht1 : Tendsto (fun k ↦ (∫ x, |a k x| ^ p ∂μ) ^ (1 / p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div, Real.zero_rpow h1p] using
      (Real.continuous_rpow_const (one_div_nonneg.2 hp.le)).continuousAt.tendsto.comp hta
  have ht2 : Tendsto (fun k ↦ (∫ x, |b k x| ^ p ∂μ) ^ (1 / p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div, Real.zero_rpow h1p] using
      (Real.continuous_rpow_const (one_div_nonneg.2 hp.le)).continuousAt.tendsto.comp htb
  have hstep : ∀ k N : ℕ, ∃ m ≥ N,
      (∫ x, |a m x| ^ p ∂μ) ^ (1 / p) < (1 / 2 : ℝ) ^ (k + 1) ∧
      (∫ x, |b m x| ^ p ∂μ) ^ (1 / p) < (1 / 2 : ℝ) ^ (k + 1) := fun k N ↦ by
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    exact ((Filter.eventually_ge_atTop N).and
      ((ht1.eventually (gt_mem_nhds hpow)).and (ht2.eventually (gt_mem_nhds hpow)))).exists
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0))
    (fun k prev ↦ Classical.choose (hstep (k + 1) (prev + 1)))
  have hbd : ∀ k, (∫ x, |a (φ k) x| ^ p ∂μ) ^ (1 / p) < (1 / 2 : ℝ) ^ (k + 1) ∧
      (∫ x, |b (φ k) x| ^ p ∂μ) ^ (1 / p) < (1 / 2 : ℝ) ^ (k + 1)
    | 0 => (Classical.choose_spec (hstep 0 0)).2
    | k + 1 => (Classical.choose_spec (hstep (k + 1) (φ k + 1))).2
  exact ⟨φ, strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hstep (k + 1) (φ k + 1))).1,
    fun k ↦ (hbd k).1, fun k ↦ (hbd k).2⟩

private lemma eLpNorm_enorm_le_of_integral_rpow_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p r : ℝ} (hp : 0 < p)
    (hm : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) (hint : Integrable (fun x ↦ |f x| ^ p) μ)
    (hbd : (∫ x, |f x| ^ p ∂μ) ^ (1 / p) ≤ r) :
    eLpNorm (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal r := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  simp only [eNorm_eq_self]
  have h2 : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, |f x| ^ p ∂μ) := by
    have hcongr : (fun x ↦ ‖f x‖ₑ ^ p) = fun x ↦ ENNReal.ofReal (|f x| ^ p) := funext fun x ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
  have h3 : ENNReal.ofReal (∫ x, |f x| ^ p ∂μ) ^ (1 / p) =
      ENNReal.ofReal ((∫ x, |f x| ^ p ∂μ) ^ (1 / p)) :=
    ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (one_div_nonneg.2 hp.le)
  rw [h2, h3]
  exact ENNReal.ofReal_le_ofReal hbd

private lemma tsum_half_eLpNorm_lintegral_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) {f : ℕ → α → ℝ≥0∞} (hfm : ∀ k, Measurable (f k))
    (hf_bd : ∀ k, eLpNorm (f k) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 1))) :
    ∫⁻ x, (∑' k, f k x) ^ p ∂μ < ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hle_lp (k : ℕ) : (∫⁻ x, f k x ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 1)) := by
    have h1 := hf_bd k
    rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top (hfm k).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le] at h1
    simpa only [eNorm_eq_self] using h1
  have hgeo : ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 1)) < ⊤ := by
    have hle (k : ℕ) : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 1)) ≤
        2 * (1 / 2 : ℝ≥0∞) ^ k := by
      have h1 : (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 1) ≤ 2 * (1 / 2 : ℝ) ^ k := by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        linarith [pow_succ (1 / 2 : ℝ) k, pow_succ (1 / 2 : ℝ) (k + 1)]
      refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    refine (tsum_le_tsum hle).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top (by norm_num) (by norm_num)
  have hnorm : (∫⁻ x, (∑' k, f k x) ^ p ∂μ) ^ (1 / p) < ⊤ := by
    have hsup : (fun x ↦ (∑' k : ℕ, f k x) ^ p) =
        fun x ↦ ⨆ N : ℕ, (∑ k ∈ Finset.range N, f k x) ^ p := by
      ext x; rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos hp0]
    have hfin (N : ℕ) : (∫⁻ x, (∑ k ∈ Finset.range N, f k x) ^ p ∂μ) ^ (1 / p) ≤
        ∑' k, (∫⁻ x, f k x ^ p ∂μ) ^ (1 / p) := by
      have hm_part : Measurable (fun x ↦ ∑ k ∈ Finset.range N, f k x) :=
        Finset.measurable_sum _ fun k _ ↦ hfm k
      have hfun : (fun x ↦ ∑ k ∈ Finset.range N, f k x) = ∑ k ∈ Finset.range N, f k := by
        ext x; simp
      have h1 : (∫⁻ x, (∑ k ∈ Finset.range N, f k x) ^ p ∂μ) ^ (1 / p) =
          eLpNorm (∑ k ∈ Finset.range N, f k) (ENNReal.ofReal p) μ := by
        rw [← hfun, eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top hm_part.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le]
        simp only [eNorm_eq_self]
      rw [h1]
      refine (eLpNorm_sum_le (s := Finset.range N) (f := f) hp1).trans ?_
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_le_tsum _)
      rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top (hfm k).aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le]
      simp only [eNorm_eq_self]; exact le_rfl
    have hmono : Monotone (fun (N : ℕ) x ↦ (∑ k ∈ Finset.range N, f k x) ^ p) :=
      fun _ _ hmn _ ↦ ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hp0.le
    rw [hsup, lintegral_iSup (fun N ↦ (Finset.measurable_sum _ fun k _ ↦ hfm k).pow_const p) hmono,
      ENNReal.iSup_rpow_of_pos (one_div_pos.2 hp0)]
    exact (iSup_le hfin).trans_lt ((tsum_le_tsum hle_lp).trans_lt hgeo)
  have htop := ENNReal.rpow_lt_top_of_nonneg hp0.le hnorm.ne
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at htop

private lemma affineSubcurve_edist_diff_le {X : Type*} [MetricSpace X] {v : ℕ → X → ℝ}
    {h₂ : ℕ → X → ℝ≥0∞} {γ : ℝ → X} (hγac : AbsolutelyContinuousOnInterval γ 0 1)
    (hsub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ∀ k,
      let σ := fun s ↦ γ ((1 - s) * a + s * b);
      AbsolutelyContinuousOnInterval σ 0 1 →
      edist (v (k + 1) (σ 0) - v k (σ 0)) (v (k + 1) (σ 1) - v k (σ 1)) ≤
        ∫⁻ s in Ioc (0 : ℝ) 1, h₂ k (σ s) * TauCeti.metricDerivative σ s)
    {k : ℕ} {t t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    edist (v (k + 1) (γ t) - v k (γ t)) (v (k + 1) (γ t₀) - v k (γ t₀)) ≤
      ∫⁻ s in Ioc (0 : ℝ) 1, h₂ k (γ s) * TauCeti.metricDerivative γ s := by
  rcases le_total t₀ t with ht_ge | ht_le
  · have hle_σ := hsub t₀ t ht₀.1 ht_ge ht.2 k (MeasureTheory.affineSubcurve_ac hγac ht₀.1
      ht_ge ht.2)
    dsimp only at hle_σ
    have h0 : (1 - (0 : ℝ)) * t₀ + (0 : ℝ) * t = t₀ := by ring
    have h1 : (1 - (1 : ℝ)) * t₀ + (1 : ℝ) * t = t := by ring
    rw [h0, h1, edist_comm] at hle_σ
    exact hle_σ.trans (lintegral_metricDerivative_affineSubcurve_le γ (h₂ k) ht₀.1 ht_ge ht.2)
  · have hle_σ := hsub t t₀ ht.1 ht_le ht₀.2 k (MeasureTheory.affineSubcurve_ac hγac ht.1
      ht_le ht₀.2)
    dsimp only at hle_σ
    have h0 : (1 - (0 : ℝ)) * t + (0 : ℝ) * t₀ = t := by ring
    have h1 : (1 - (1 : ℝ)) * t + (1 : ℝ) * t₀ = t₀ := by ring
    rw [h0, h1] at hle_σ
    exact hle_σ.trans (lintegral_metricDerivative_affineSubcurve_le γ (h₂ k) ht.1 ht_le ht₀.2)

private lemma ae_tendsto_of_sum_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ} (hp : 1 ≤ p) {v : ℕ → α → ℝ} {u : α → ℝ}
    {δu : ℕ → α → ℝ≥0∞} (hδu_def : ∀ k x, δu k x = ‖v k x - u x‖ₑ)
    (hδu_ae : ∀ k, AEMeasurable (δu k) μ)
    (hδu_lp : ∀ k, eLpNorm (δu k) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ v k x) atTop (𝓝 (u x)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let δu' : ℕ → α → ℝ≥0∞ := fun k ↦ (hδu_ae k).mk (δu k)
  have hδu'_ae (k : ℕ) : δu k =ᵐ[μ] δu' k := (hδu_ae k).ae_eq_mk
  have hhalf (k : ℕ) : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ≤ (1 / 2 : ℝ≥0∞) ^ k := by
    refine (ENNReal.ofReal_le_ofReal (by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      linarith [pow_succ (1 / 2 : ℝ) k])).trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hsum_δu : ∫⁻ x, ∑' k, δu' k x ∂μ < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hδu_ae k).measurable_mk.aemeasurable]
    have hbd (k : ℕ) : ∫⁻ x, δu' k x ∂μ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) * (μ univ) ^ (1 - 1 / p) := by
      have hcongr : eLpNorm (δu' k) 1 μ = ∫⁻ x, δu' k x ∂μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hδu_ae k).measurable_mk.aestronglyMeasurable]
        simp only [eNorm_eq_self]; rfl
      have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ) (f := δu' k)
        (p := 1) (q := ENNReal.ofReal p) hp1 one_pos
      rw [hcongr, ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofReal hp0.le,
        ← eLpNorm_congr_ae (hδu'_ae k)] at hcomp
      exact hcomp.trans (mul_le_mul_left (hδu_lp k) _)
    have hgeom : ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) * (μ univ) ^ (1 - 1 / p) < ⊤ := by
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top ((tsum_le_tsum hhalf).trans_lt (by
        rw [ENNReal.tsum_geometric]; norm_num))
        (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 (div_le_one_of_le₀ hp (by positivity)))
          (measure_lt_top μ univ).ne)
    exact (tsum_le_tsum hbd).trans_lt hgeom
  have hlt_top := ae_lt_top (Measurable.tsum fun k ↦ (hδu_ae k).measurable_mk) hsum_δu.ne
  filter_upwards [hlt_top, ae_all_iff.2 hδu'_ae] with x hx_top hx_ae
  have hsum' : ∑' k, δu k x < ⊤ := by
    have : (fun k ↦ δu k x) = fun k ↦ δu' k x := funext fun k ↦ hx_ae k
    simpa only [this] using hx_top
  have ht0 : Tendsto (fun k ↦ δu k x) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum'.ne
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht0
  rw [ENNReal.toReal_zero] at ht1
  exact ht1.congr fun k ↦ by simp [hδu_def, ← ofReal_norm]

omit [CompactSpace M] in
private lemma good_curve_uniform_limit {v : ℕ → M → ℝ}
    (hv_cont : ∀ k, Continuous (v k)) {h₁ h₂ : ℕ → M → ℝ≥0∞}
    (hh₁_def : ∀ k x, h₁ k x = ‖v (k + 1) x - v k x‖ₑ)
    (hh₂_meas : ∀ k, Measurable (h₂ k)) {γ : ℝ → M}
    (hγac : AbsolutelyContinuousOnInterval γ 0 1)
    (hpos : 0 < ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γ t)
    (hH₁_fin : ∫⁻ t in Ioc (0 : ℝ) 1, (∑' k, h₁ k (γ t)) * TauCeti.metricDerivative γ t < ⊤)
    (hH₂_fin : ∫⁻ t in Ioc (0 : ℝ) 1, (∑' k, h₂ k (γ t)) * TauCeti.metricDerivative γ t < ⊤)
    (hdiff_k : ∀ {k : ℕ} {t t₀ : ℝ}, t₀ ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      edist (v (k + 1) (γ t) - v k (γ t)) (v (k + 1) (γ t₀) - v k (γ t₀)) ≤
        ∫⁻ s in Ioc (0 : ℝ) 1, h₂ k (γ s) * TauCeti.metricDerivative γ s) :
    let u' : M → ℝ := fun x ↦ limUnder atTop (fun k ↦ v k x)
    ContinuousOn (u' ∘ γ) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k ↦ v k (γ t)) atTop (𝓝 (u' (γ t))) := by
  intro u'
  have hγ_ae : AEMeasurable γ (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have h0 := hγac.continuousOn'; rw [uIcc_of_le (zero_le_one' ℝ)] at h0
    exact (h0.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have hmd : AEMeasurable (TauCeti.metricDerivative γ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    simpa [uIoc_of_le (zero_le_one' ℝ)] using hγac.aemeasurable_metricDerivative
  have h_ex : ∃ t₀ ∈ Ioc (0 : ℝ) 1, (∑' k, h₁ k (γ t₀)) < ⊤ := by
    by_contra hnone; push Not at hnone
    have heq : ∫⁻ t in Ioc (0 : ℝ) 1, (∑' k, h₁ k (γ t)) * TauCeti.metricDerivative γ t =
        ∫⁻ _t in Ioc (0 : ℝ) 1, ⊤ * TauCeti.metricDerivative γ _t :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [top_le_iff.1 (hnone t ht)]
    rw [heq, lintegral_const_mul'' _ hmd, ENNReal.top_mul hpos.ne'] at hH₁_fin
    exact hH₁_fin.ne rfl
  obtain ⟨t₀, ht₀, ht₀_fin⟩ := h_ex
  let b : ℕ → ℝ≥0∞ := fun k ↦
    sSup {edist (v (k + 1) (γ s)) (v k (γ s)) | s ∈ Icc (0 : ℝ) 1}
  have hsum_unif : ∑' k, b k < ⊤ := by
    have hterm (k : ℕ) : b k ≤
        h₁ k (γ t₀) + ∫⁻ s in Ioc (0 : ℝ) 1, h₂ k (γ s) * TauCeti.metricDerivative γ s := by
      refine sSup_le ?_; rintro _ ⟨t, ht, rfl⟩
      calc edist (v (k + 1) (γ t)) (v k (γ t))
          = ‖(v (k + 1) (γ t₀) - v k (γ t₀)) +
              ((v (k + 1) (γ t) - v k (γ t)) - (v (k + 1) (γ t₀) - v k (γ t₀)))‖ₑ := by
            rw [eDist_eq_eNorm_sub]; ring_nf
        _ ≤ h₁ k (γ t₀) +
              edist (v (k + 1) (γ t) - v k (γ t)) (v (k + 1) (γ t₀) - v k (γ t₀)) :=
            (eNorm_add_le _ _).trans_eq (by rw [hh₁_def, eDist_eq_eNorm_sub])
        _ ≤ h₁ k (γ t₀) + ∫⁻ s in Ioc (0 : ℝ) 1, h₂ k (γ s) * TauCeti.metricDerivative γ s :=
            add_le_add le_rfl (hdiff_k (Ioc_subset_Icc_self ht₀) ht)
    refine (tsum_le_tsum hterm).trans_lt ?_
    rw [tsum_add]
    refine ENNReal.add_lt_top.2 ⟨ht₀_fin, ?_⟩
    have hsum_eq : (fun s ↦ (∑' k, h₂ k (γ s)) * TauCeti.metricDerivative γ s) =
        fun s ↦ ∑' k, (h₂ k (γ s) * TauCeti.metricDerivative γ s) := by
      ext s; simp only [ENNReal.tsum_mul_right]
    have htsum_eq : ∫⁻ s in Ioc (0 : ℝ) 1, ∑' k, (h₂ k (γ s) * TauCeti.metricDerivative γ s) =
        ∑' k, ∫⁻ s in Ioc (0 : ℝ) 1, h₂ k (γ s) * TauCeti.metricDerivative γ s :=
      lintegral_tsum (f := fun k s ↦ h₂ k (γ s) * TauCeti.metricDerivative γ s)
        fun k ↦ ((hh₂_meas k).comp_aemeasurable hγ_ae).mul hmd
    rw [hsum_eq, htsum_eq] at hH₂_fin
    exact hH₂_fin
  have h_tendsto : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k ↦ v k (γ t)) atTop (𝓝 (u' (γ t))) :=
    fun t ht ↦ by
      have hfin_t : ∑' k, ‖v (k + 1) (γ t) - v k (γ t)‖ₑ < ⊤ :=
        (tsum_le_tsum fun k ↦ le_sSup (s := {edist (v (k + 1) (γ s)) (v k (γ s)) | s ∈ Icc 0 1})
          ⟨t, ht, eDist_eq_eNorm_sub _ _⟩).trans_lt hsum_unif
      have hreal_sum : Summable (fun k ↦ ‖v k (γ t) - v (k + 1) (γ t)‖₊) := by
        rw [← ENNReal.tsum_coe_ne_top_iff_summable]
        simpa only [← eNorm_eq_nnNorm, eNorm_sub_rev] using hfin_t.ne
      have hdist_sum : Summable (fun k ↦ dist (v k (γ t)) (v (k + 1) (γ t))) := by
        have heq : (fun k ↦ dist (v k (γ t)) (v (k + 1) (γ t))) =
            fun k ↦ (‖v k (γ t) - v (k + 1) (γ t)‖₊ : ℝ) := funext fun k ↦ by
          rw [dist_eq_norm, coe_nnNorm]
        rw [heq]; exact NNReal.summable_coe.2 hreal_sum
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist_sum)
      change Tendsto (fun k ↦ v k (γ t)) atTop (𝓝 (limUnder atTop (fun k ↦ v k (γ t))))
      rwa [hl.limUnder_eq]
  have h_unif_lim : TendstoUniformlyOn (fun k t ↦ v k (γ t)) (u' ∘ γ) atTop (Icc (0 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h_tail := ENNReal.tendsto_sum_nat_add b hsum_unif.ne
    filter_upwards [h_tail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with N hN t ht
    have h_ed_lt : edist (v N (γ t)) (u' (γ t)) < ENNReal.ofReal ε := by
      have htele : ∀ m : ℕ, edist (v N (γ t)) (v (N + m) (γ t)) ≤
          ∑ k ∈ Finset.range m, edist (v (N + k) (γ t)) (v (N + k + 1) (γ t)) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          exact (edist_triangle _ (v (N + m) (γ t)) _).trans (add_le_add ih le_rfl)
      have htend_m : Tendsto (fun m ↦ edist (v N (γ t)) (v (N + m) (γ t))) atTop
          (𝓝 (edist (v N (γ t)) (u' (γ t)))) :=
        tendsto_const_nhds.edist ((h_tendsto t ht).comp
          (by simpa only [Nat.add_comm] using tendsto_add_atTop_nat N))
      calc edist (v N (γ t)) (u' (γ t))
          ≤ ∑' k, edist (v (N + k) (γ t)) (v (N + k + 1) (γ t)) :=
            le_of_tendsto htend_m (Eventually.of_forall fun m ↦ (htele m).trans (sum_le_tsum _))
        _ ≤ ∑' k, b (k + N) := tsum_le_tsum fun k ↦ by
            rw [edist_comm, Nat.add_comm N k]
            exact le_sSup (s := {edist (v (k + N + 1) (γ s)) (v (k + N) (γ s)) | s ∈ Icc 0 1})
              ⟨t, ht, rfl⟩
        _ < ENNReal.ofReal ε := hN
    rw [edist_dist, dist_comm] at h_ed_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 h_ed_lt
  refine ⟨h_unif_lim.continuousOn (Filter.Eventually.frequently (Eventually.of_forall fun k ↦ ?_)),
    h_tendsto⟩
  have h0 := hγac.continuousOn'; rw [uIcc_of_le (zero_le_one' ℝ)] at h0
  exact (hv_cont k).comp_continuousOn h0

private lemma hasWeakMGradientLp_exists_rep_aux {p : ℝ} (hp : 1 ≤ p) {u : M → ℝ}
    {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g) :
    ∃ u' : M → ℝ, u' =ᵐ[TauCeti.riemannianVolume I M] u ∧
      IsWeakUpperGradient p (TauCeti.riemannianVolume I M) u' (fun x ↦ ‖g x‖ₑ) ∧
      curveModulus p (TauCeti.riemannianVolume I M)
        {γ : ℝ → M | AbsolutelyContinuousOnInterval γ 0 1 ∧
          0 < ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γ t ∧
          ¬ ContinuousOn (u' ∘ γ) (Icc 0 1)} = 0 := by
  let dV := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  obtain ⟨hu_lp, _, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    (hasWeakMGradientLp_iff I p u g).1 h
  have hconv_g' : Tendsto
      (fun k ↦ ∫ x, |‖mgradient I (uSeq k) x - g x‖| ^ p ∂dV) atTop (𝓝 0) :=
    hconv_g.congr fun k ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [abs_of_nonneg (norm_nonneg _)])
  obtain ⟨φ, _, hbd_u, hbd_g⟩ := exists_fast_subseq_tendsto_zero (μ := dV)
    (a := fun k x ↦ uSeq k x - u x) (b := fun k x ↦ ‖mgradient I (uSeq k) x - g x‖)
    hp0 hconv_u hconv_g'
  let v : ℕ → M → ℝ := fun k ↦ uSeq (φ k)
  let hv_diff (k : ℕ) : ContMDiff I 𝓘(ℝ) 1 (v k) := huSeq (φ k)
  let δu : ℕ → M → ℝ≥0∞ := fun k x ↦ ‖v k x - u x‖ₑ
  let δg : ℕ → M → ℝ≥0∞ := fun k x ↦ ‖mgradient I (v k) x - g x‖ₑ
  have hδu_ae (k : ℕ) : AEMeasurable (δu k) dV :=
    ((hv_diff k).continuous.aestronglyMeasurable.sub hu_lp.aestronglyMeasurable).eNorm
  have hδg_ae (k : ℕ) : AEMeasurable (δg k) dV := by
    have h3 : AEMeasurable (fun x ↦ ‖mgradient I (v k) x - g x‖) dV := by
      have : (fun x ↦ ‖mgradient I (v k) x - g x‖) =
          fun x ↦ (‖mgradient I (v k) x - g x‖ ^ p) ^ (1 / p) := by
        ext x; rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      rw [this]; exact (hint_g (φ k)).1.aemeasurable.pow_const _
    have h4 : δg k = fun x ↦ ENNReal.ofReal ‖mgradient I (v k) x - g x‖ := by
      ext x; exact (ofReal_norm (mgradient I (v k) x - g x)).symm
    rw [h4]; exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable h3
  have hδu_lp (j : ℕ) :
      eLpNorm (δu j) (ENNReal.ofReal p) dV ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) :=
    eLpNorm_enorm_le_of_integral_rpow_lt hp0 (hδu_ae j) (hint_u (φ j)) (hbd_u j).le
  have hδg_lp (j : ℕ) :
      eLpNorm (δg j) (ENNReal.ofReal p) dV ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
    have heq_δg : δg j = fun x ↦ ‖‖mgradient I (v j) x - g x‖‖ₑ :=
      funext fun x ↦ by simp [δg]
    have hint_g' : Integrable (fun x ↦ |‖mgradient I (v j) x - g x‖| ^ p) dV :=
      (hint_g (φ j)).congr (Eventually.of_forall fun x ↦ by
        dsimp only [v]; rw [abs_of_nonneg (norm_nonneg _)])
    rw [heq_δg]
    exact eLpNorm_enorm_le_of_integral_rpow_lt hp0 (heq_δg ▸ hδg_ae j) hint_g' (hbd_g j).le
  let h₁ : ℕ → M → ℝ≥0∞ := fun k x ↦ ‖v (k + 1) x - v k x‖ₑ
  let h₂ : ℕ → M → ℝ≥0∞ := fun k x ↦ ‖mgradient I (v (k + 1)) x - mgradient I (v k) x‖ₑ
  have h₁_meas (k : ℕ) : Measurable (h₁ k) := by
    have hcont : Continuous (fun x ↦ v (k + 1) x - v k x) :=
      (hv_diff (k + 1)).continuous.sub (hv_diff k).continuous
    have heq : h₁ k = fun x ↦ ENNReal.ofReal ‖v (k + 1) x - v k x‖ := by
      ext x; exact (ofReal_norm _).symm
    rw [heq]; exact (ENNReal.continuous_ofReal.comp hcont.norm).measurable
  have hsub_mgrad (k : ℕ) (x : M) :
      mgradient I (v (k + 1) - v k) x = mgradient I (v (k + 1)) x - mgradient I (v k) x := by
    have hadd := congrFun (mgradient_add ((hv_diff (k + 1)).mdifferentiable one_ne_zero)
      ((hv_diff k).neg.mdifferentiable one_ne_zero)) x
    rw [show (v (k + 1) - v k : M → ℝ) = v (k + 1) + fun y ↦ -v k y from sub_eq_add_neg _ _,
      hadd, Pi.add_apply]
    have hneg : mgradient I (fun y ↦ -v k y) x = -mgradient I (v k) x := mgradient_neg
    rw [hneg, ← sub_eq_add_neg]
  have h₂_meas (k : ℕ) : Measurable (h₂ k) := by
    have hcont := continuous_norm_mgradient ((hv_diff (k + 1)).sub (hv_diff k))
    have heq : h₂ k = fun x ↦ ENNReal.ofReal ‖mgradient I (v (k + 1) - v k) x‖ := by
      ext x; rw [hsub_mgrad k x, ofReal_norm]
    rw [heq]; exact (ENNReal.continuous_ofReal.comp hcont).measurable
  have h₁_eLp (k : ℕ) : eLpNorm (h₁ k) (ENNReal.ofReal p) dV ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 1)) := by
    have htri (x : M) : h₁ k x ≤ δu (k + 1) x + δu k x := by
      have : v (k + 1) x - v k x = (v (k + 1) x - u x) - (v k x - u x) := by ring
      simpa only [h₁, δu, this] using eNorm_sub_le (a := v (k + 1) x - u x) (b := v k x - u x)
    refine ((eLpNorm_mono_eNorm (g := δu (k + 1) + δu k) (h₁_meas k).aestronglyMeasurable
      (fun x ↦ by simpa only [eNorm_eq_self, Pi.add_apply] using htri x)).trans
      (eLpNorm_add_le hp1)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (hδu_lp (k + 1)) (hδu_lp k)
  have h₂_eLp (k : ℕ) : eLpNorm (h₂ k) (ENNReal.ofReal p) dV ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 1)) := by
    have htri (x : M) : h₂ k x ≤ δg (k + 1) x + δg k x := by
      have : mgradient I (v (k + 1)) x - mgradient I (v k) x =
          (mgradient I (v (k + 1)) x - g x) - (mgradient I (v k) x - g x) := by
        rw [sub_sub_sub_cancel_right]
      simpa only [h₂, δg, this] using
        eNorm_sub_le (a := mgradient I (v (k + 1)) x - g x) (b := mgradient I (v k) x - g x)
    refine ((eLpNorm_mono_eNorm (g := δg (k + 1) + δg k) (h₂_meas k).aestronglyMeasurable
      (fun x ↦ by simpa only [eNorm_eq_self, Pi.add_apply] using htri x)).trans
      (eLpNorm_add_le hp1)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (hδg_lp (k + 1)) (hδg_lp k)
  let δg' : ℕ → M → ℝ≥0∞ := fun k ↦ (hδg_ae k).mk (δg k)
  have hδg_ae_mk (k : ℕ) : δg k =ᵐ[dV] δg' k := (hδg_ae k).ae_eq_mk
  have hδg'_tsum : ∑' k : ℕ, (∫⁻ x, (δg' k x) ^ p ∂dV) ^ (1 / p) < ⊤ := by
    have hbd (k : ℕ) : (∫⁻ x, (δg' k x) ^ p ∂dV) ^ (1 / p) ≤ (1 / 2 : ℝ≥0∞) ^ k := by
      have heq : ∫⁻ x, (δg' k x) ^ p ∂dV = ∫⁻ x, (δg k x) ^ p ∂dV :=
        lintegral_congr_ae ((hδg_ae_mk k).symm.mono fun x hx ↦ by dsimp only; rw [hx])
      have h1 := hδg_lp k
      rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top (hδg_ae k).aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le] at h1
      simp only [eNorm_eq_self] at h1
      rw [heq]
      refine h1.trans ((ENNReal.ofReal_le_ofReal (by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        linarith [pow_succ (1 / 2 : ℝ) k])).trans_eq ?_)
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos two_pos,
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    exact (tsum_le_tsum hbd).trans_lt (by rw [ENNReal.tsum_geometric]; norm_num)
  let u' : M → ℝ := fun x ↦ limUnder atTop (fun k ↦ v k x)
  have hu'_ae : u' =ᵐ[dV] u :=
    (ae_tendsto_of_sum_eLpNorm_le hp (fun _ _ ↦ rfl) hδu_ae hδu_lp).mono fun _ hx ↦ hx.limUnder_eq
  let H₁ : M → ℝ≥0∞ := fun x ↦ ∑' k, h₁ k x
  let H₂ : M → ℝ≥0∞ := fun x ↦ ∑' k, h₂ k x
  let Γ_H₁ : Set (ℝ → M) := {γ | ∫⁻ t in Ioc (0 : ℝ) 1, H₁ (γ t) * TauCeti.metricDerivative γ t = ⊤}
  let Γ_H₂ : Set (ℝ → M) := {γ | ∫⁻ t in Ioc (0 : ℝ) 1, H₂ (γ t) * TauCeti.metricDerivative γ t = ⊤}
  let Γ_g : Set (ℝ → M) := {γ | ¬ Tendsto (fun k ↦ ∫⁻ t in Ioc (0 : ℝ) 1,
    δg' k (γ t) * TauCeti.metricDerivative γ t) atTop (𝓝 0)}
  let Γ_g_ne : Set (ℝ → M) := ⋃ k : ℕ, {γ | 0 < ∫⁻ t in Ioc (0 : ℝ) 1,
    (toMeasurable dV {x | δg' k x ≠ δg k x}).indicator 1 (γ t) * TauCeti.metricDerivative γ t}
  let Γ_v : Set (ℝ → M) := ⋃ k : ℕ, {γ | AbsolutelyContinuousOnInterval γ 0 1 ∧
    ∫⁻ t in Ioc (0 : ℝ) 1, ‖mgradient I (v k) (γ t)‖ₑ * TauCeti.metricDerivative γ t <
      edist (v k (γ 0)) (v k (γ 1))}
  let Γ_sub₁ : Set (ℝ → M) := ⋃ k : ℕ, {γ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
    let σ := fun t ↦ γ ((1 - t) * a + t * b);
    AbsolutelyContinuousOnInterval σ 0 1 ∧
      ∫⁻ t in Ioc (0 : ℝ) 1, h₂ k (σ t) * TauCeti.metricDerivative σ t <
        edist (v (k + 1) (σ 0) - v k (σ 0)) (v (k + 1) (σ 1) - v k (σ 1))}
  have hmod_H₁ : curveModulus p dV Γ_H₁ = 0 :=
    curveModulus_eq_zero_of_exists_lintegral_eq_top hp0 (Measurable.tsum h₁_meas)
      (tsum_half_eLpNorm_lintegral_lt_top hp h₁_meas h₁_eLp) fun _ h ↦ h
  have hmod_H₂ : curveModulus p dV Γ_H₂ = 0 :=
    curveModulus_eq_zero_of_exists_lintegral_eq_top hp0 (Measurable.tsum h₂_meas)
      (tsum_half_eLpNorm_lintegral_lt_top hp h₂_meas h₂_eLp) fun _ h ↦ h
  have hmod_g := curveModulus_not_tendsto_lintegral_eq_zero hp
    (fun k ↦ (hδg_ae k).measurable_mk) hδg'_tsum
  have hmod_g_ne : curveModulus p dV Γ_g_ne = 0 :=
    curveModulus_eq_zero_iUnion hp0 fun k ↦ curveModulus_pos_lintegral_indicator_eq_zero hp0
      (measurableSet_toMeasurable dV _)
      (by rw [measure_toMeasurable]; exact ae_iff.1 (hδg_ae_mk k).symm)
  have hmod_v : curveModulus p dV Γ_v = 0 :=
    curveModulus_eq_zero_iUnion hp0 fun k ↦
      isWeakUpperGradient_iff.1 (isWeakUpperGradient_norm_mgradient (I := I) hp0 (hv_diff k))
  have hmod_sub₁ : curveModulus p dV Γ_sub₁ = 0 := by
    refine curveModulus_eq_zero_iUnion hp0 fun k ↦ ?_
    rw [← nonpos_iff_eq_zero]
    refine (curveModulus_le_of_affineSubcurve (Γ₂ := {γ | AbsolutelyContinuousOnInterval γ 0 1 ∧
        ∫⁻ t in Ioc (0 : ℝ) 1, h₂ k (γ t) * TauCeti.metricDerivative γ t <
          edist ((v (k + 1) - v k) (γ 0)) ((v (k + 1) - v k) (γ 1))}) fun γ hγ ↦ hγ).trans ?_
    have hw := isWeakUpperGradient_norm_mgradient (I := I) hp0 ((hv_diff (k + 1)).sub (hv_diff k))
    have heq_m : (fun x ↦ ‖mgradient I (fun y ↦ v (k + 1) y - v k y) x‖ₑ) = h₂ k :=
      funext fun x ↦ congrArg (‖·‖ₑ) (hsub_mgrad k x)
    rw [heq_m] at hw
    exact (isWeakUpperGradient_iff.1 hw).le
  let Γ₀ : Set (ℝ → M) := Γ_H₁ ∪ Γ_H₂ ∪ Γ_g ∪ Γ_g_ne ∪ Γ_v ∪ Γ_sub₁
  have hmod_Γ₀ : curveModulus p dV Γ₀ = 0 :=
    curveModulus_eq_zero_union hp0 (curveModulus_eq_zero_union hp0
      (curveModulus_eq_zero_union hp0 (curveModulus_eq_zero_union hp0
        (curveModulus_eq_zero_union hp0 hmod_H₁ hmod_H₂) hmod_g) hmod_g_ne) hmod_v) hmod_sub₁
  have hgood : ∀ γ, γ ∉ Γ₀ → AbsolutelyContinuousOnInterval γ 0 1 →
      0 < ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γ t →
      ContinuousOn (u' ∘ γ) (Icc 0 1) ∧ edist (u' (γ 0)) (u' (γ 1)) ≤
        ∫⁻ t in Ioc (0 : ℝ) 1, ‖g (γ t)‖ₑ * TauCeti.metricDerivative γ t := by
    intro γ hγ hγac hpos
    simp only [Γ₀, mem_union, not_or] at hγ
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, hg⟩, hgne⟩, hv⟩, hsub₁⟩ := hγ
    have hdiff_k : ∀ {k : ℕ} {t t₀ : ℝ}, t₀ ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
        edist (v (k + 1) (γ t) - v k (γ t)) (v (k + 1) (γ t₀) - v k (γ t₀)) ≤
          ∫⁻ s in Ioc (0 : ℝ) 1, h₂ k (γ s) * TauCeti.metricDerivative γ s :=
      fun ht₀ ht ↦ affineSubcurve_edist_diff_le (v := v) (h₂ := h₂) hγac
        (fun a b ha hab hb k hσ_ac ↦ not_lt.1 fun hlt ↦
          hsub₁ (mem_iUnion.2 ⟨k, a, b, ha, hab, hb, hσ_ac, hlt⟩)) ht₀ ht
    obtain ⟨h_cont_u', h_tendsto⟩ := good_curve_uniform_limit (fun k ↦ (hv_diff k).continuous)
      (fun _ _ ↦ rfl) h₂_meas hγac hpos (lt_top_iff_ne_top.2 h1) (lt_top_iff_ne_top.2 h2) hdiff_k
    have h_edist_lim : Tendsto (fun k ↦ edist (v k (γ 0)) (v k (γ 1))) atTop
        (𝓝 (edist (u' (γ 0)) (u' (γ 1)))) :=
      (h_tendsto 0 ⟨le_rfl, zero_le_one⟩).edist (h_tendsto 1 ⟨zero_le_one, le_rfl⟩)
    have hγ_ae : AEMeasurable γ (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have h0 := hγac.continuousOn'; rw [uIcc_of_le (zero_le_one' ℝ)] at h0
      exact (h0.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
    have hmd : AEMeasurable (TauCeti.metricDerivative γ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      simpa [uIoc_of_le (zero_le_one' ℝ)] using hγac.aemeasurable_metricDerivative
    have h_ae_eq (k : ℕ) : (fun t ↦ δg' k (γ t) * TauCeti.metricDerivative γ t) =ᵐ[
        volume.restrict (Ioc 0 1)] fun t ↦ δg k (γ t) * TauCeti.metricDerivative γ t := by
      have hgne_k : ∫⁻ t in Ioc (0 : ℝ) 1,
          (toMeasurable dV {x | δg' k x ≠ δg k x}).indicator 1 (γ t) *
            TauCeti.metricDerivative γ t = 0 :=
        nonpos_iff_eq_zero.1 (le_of_not_gt fun hc ↦ hgne (mem_iUnion.2 ⟨k, hc⟩))
      have h_ae0 : (fun t ↦ (toMeasurable dV {x | δg' k x ≠ δg k x}).indicator 1 (γ t) *
          TauCeti.metricDerivative γ t) =ᵐ[volume.restrict (Ioc 0 1)] 0 :=
        (lintegral_eq_zero_iff' (((measurable_one.indicator
          (measurableSet_toMeasurable dV _)).comp_aemeasurable hγ_ae).mul hmd)).1 hgne_k
      filter_upwards [h_ae0] with t ht
      rcases eq_or_ne (TauCeti.metricDerivative γ t) 0 with hmd0 | hmdne
      · simp [hmd0]
      · have hnot_mem : γ t ∉ toMeasurable dV {x | δg' k x ≠ δg k x} := fun hm ↦ by
          have h1 : (1 : ℝ≥0∞) * TauCeti.metricDerivative γ t = 0 := by
            simpa [Set.indicator_of_mem hm] using ht
          rw [one_mul] at h1; exact hmdne h1
        rw [not_ne_iff.1 fun hne ↦ hnot_mem (subset_toMeasurable dV _ hne)]
    have h_δ_tend : Tendsto (fun k ↦ ∫⁻ t in Ioc (0 : ℝ) 1,
        δg k (γ t) * TauCeti.metricDerivative γ t) atTop (𝓝 0) :=
      (not_not.1 fun hc ↦ hg hc).congr fun k ↦ lintegral_congr_ae (h_ae_eq k)
    have h_upper (k : ℕ) : ∫⁻ t in Ioc (0 : ℝ) 1,
        ‖mgradient I (v k) (γ t)‖ₑ * TauCeti.metricDerivative γ t ≤
        (∫⁻ t in Ioc (0 : ℝ) 1, ‖g (γ t)‖ₑ * TauCeti.metricDerivative γ t) +
          ∫⁻ t in Ioc (0 : ℝ) 1, δg k (γ t) * TauCeti.metricDerivative γ t := by
      have hm_δ : AEMeasurable (fun t ↦ δg' k (γ t) * TauCeti.metricDerivative γ t)
          (volume.restrict (Ioc (0 : ℝ) 1)) :=
        ((hδg_ae k).measurable_mk.comp_aemeasurable hγ_ae).mul hmd
      rw [← lintegral_congr_ae (h_ae_eq k), add_comm, ← lintegral_add_left' hm_δ]
      refine lintegral_mono_ae ?_
      filter_upwards [h_ae_eq k] with t ht
      rw [ht, ← add_mul]
      refine mul_le_mul_left ?_ _
      have hsplit : mgradient I (v k) (γ t) = (mgradient I (v k) (γ t) - g (γ t)) + g (γ t) := by
        abel
      exact hsplit ▸ eNorm_add_le (mgradient I (v k) (γ t) - g (γ t)) (g (γ t))
    have h_lim_rhs : Tendsto (fun k ↦
        (∫⁻ t in Ioc (0 : ℝ) 1, ‖g (γ t)‖ₑ * TauCeti.metricDerivative γ t) +
          ∫⁻ t in Ioc (0 : ℝ) 1, δg k (γ t) * TauCeti.metricDerivative γ t) atTop
        (𝓝 (∫⁻ t in Ioc (0 : ℝ) 1, ‖g (γ t)‖ₑ * TauCeti.metricDerivative γ t)) := by
      simpa only [add_zero] using tendsto_const_nhds.add h_δ_tend
    refine ⟨h_cont_u', le_of_tendsto_of_tendsto' h_edist_lim h_lim_rhs fun k ↦ ?_⟩
    exact (not_lt.1 fun hlt ↦ hv (mem_iUnion.2 ⟨k, hγac, hlt⟩)).trans (h_upper k)
  refine ⟨u', hu'_ae, ?_, ?_⟩
  · rw [isWeakUpperGradient_iff, ← nonpos_iff_eq_zero]
    refine (curveModulus_mono (Γ₂ := Γ₀) fun γ hγ ↦ ?_).trans hmod_Γ₀.le
    by_contra hnot
    exact hγ.2.not_ge
      (hgood γ hnot hγ.1
        (MeasureTheory.pos_length_of_edist_gt_lintegral (u := u') (g := fun x ↦ ‖g x‖ₑ)
          hγ.1 hγ.2)).2
  · rw [← nonpos_iff_eq_zero]
    refine (curveModulus_mono (Γ₂ := Γ₀) fun γ hγ ↦ ?_).trans hmod_Γ₀.le
    by_contra hnot
    exact hγ.2.2 (hgood γ hnot hγ.1 hγ.2.1).1

/-- **Fuglede's Sobolev-to-Newton transfer**: if `1 ≤ p` and `u` has weak `W^{1,p}` gradient `g`,
then `u` agrees `dV`-almost everywhere with a function `u'` for which `‖g‖ₑ` is a `p`-weak upper
gradient. -/
theorem exists_ae_eq_isWeakUpperGradient_of_hasWeakMGradientLp {p : ℝ} (hp : 1 ≤ p) {u : M → ℝ}
    {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g) :
    ∃ u' : M → ℝ, u' =ᵐ[TauCeti.riemannianVolume I M] u ∧
      IsWeakUpperGradient p (TauCeti.riemannianVolume I M) u' (fun x ↦ ‖g x‖ₑ) := by
  let ⟨u', hu', hw, _⟩ := hasWeakMGradientLp_exists_rep_aux hp h
  exact ⟨u', hu', hw⟩

/-- For a continuous function `u` with weak `W^{1,p}` gradient `g` (`1 ≤ p`), `‖g‖ₑ` is directly a
`p`-weak upper gradient of `u` itself without modifying `u` on a null set. -/
theorem isWeakUpperGradient_of_hasWeakMGradientLp_continuous {p : ℝ} (hp : 1 ≤ p) {u : M → ℝ}
    (hu : Continuous u) {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g) :
    IsWeakUpperGradient p (TauCeti.riemannianVolume I M) u (fun x ↦ ‖g x‖ₑ) := by
  let dV := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨u', hu'_ae, hw', hmod_cont⟩ := hasWeakMGradientLp_exists_rep_aux hp h
  have hmod_ne := MeasureTheory.curveModulus_continuous_ae_eq_ne_eq_zero (μ := dV) hp0 hu hu'_ae
  let Γ_w : Set (ℝ → M) := {γ | AbsolutelyContinuousOnInterval γ 0 1 ∧
    ∫⁻ t in Ioc (0 : ℝ) 1, ‖g (γ t)‖ₑ * TauCeti.metricDerivative γ t < edist (u' (γ 0)) (u' (γ 1))}
  let Γ_nc : Set (ℝ → M) := {γ | AbsolutelyContinuousOnInterval γ 0 1 ∧
    0 < ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γ t ∧ ¬ ContinuousOn (u' ∘ γ) (Icc 0 1)}
  let Γ_diff : Set (ℝ → M) := {γ | AbsolutelyContinuousOnInterval γ 0 1 ∧
    ContinuousOn (u' ∘ γ) (Icc 0 1) ∧ 0 < ∫⁻ t in Ioc (0 : ℝ) 1, TauCeti.metricDerivative γ t ∧
    (u (γ 0) ≠ u' (γ 0) ∨ u (γ 1) ≠ u' (γ 1))}
  rw [isWeakUpperGradient_iff, ← nonpos_iff_eq_zero]
  refine (curveModulus_mono (Γ₂ := Γ_w ∪ Γ_nc ∪ Γ_diff) fun γ hγ ↦ ?_).trans
    (curveModulus_eq_zero_union hp0
      (curveModulus_eq_zero_union hp0 (isWeakUpperGradient_iff.1 hw') hmod_cont) hmod_ne).le
  by_contra hnot
  simp only [mem_union, not_or] at hnot
  obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
  have hpos := MeasureTheory.pos_length_of_edist_gt_lintegral
    (u := u) (g := fun x ↦ ‖g x‖ₑ) hγ.1 hγ.2
  have hcont : ContinuousOn (u' ∘ γ) (Icc 0 1) := by by_contra hc; exact h2 ⟨hγ.1, hpos, hc⟩
  have heq01 : u (γ 0) = u' (γ 0) ∧ u (γ 1) = u' (γ 1) := by
    by_contra hne; rw [not_and_or] at hne; exact h3 ⟨hγ.1, hcont, hpos, hne⟩
  have hbd : edist (u' (γ 0)) (u' (γ 1)) ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖g (γ t)‖ₑ * TauCeti.metricDerivative γ t :=
    not_lt.1 fun hlt ↦ h1 ⟨hγ.1, hlt⟩
  rw [← heq01.1, ← heq01.2] at hbd
  exact hγ.2.not_ge hbd

end FugledeTransfer

end RiemannianManifold

end
