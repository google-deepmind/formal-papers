/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SubcriticalTrace.Multiplicative

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Subcritical Boundary Trace Operator and Compactness on Bounded Lipschitz Domains

Under standard Lean axioms, this module constructs the subcritical boundary trace operator
`TauCeti.W1p.subcriticalFrontierTrace : W^{1,p}(\Omega) \to_L L^q(\partial\Omega, \sigma)` on a
bounded Lipschitz domain $\Omega \subset \mathbb{R} \times E$ for $1 < p < \infty$ and
$1 \le q < \infty$ satisfying $(n) p^{-1} < (n - 1) q^{-1} + 1$, establishes its almost-everywhere
agreement with `TauCeti.W1p.frontierTrace` and continuous-up-to-the-boundary evaluation, and proves
that it is a compact operator by Riesz--Thorin / $L^p$ interpolation.

## Main declarations

* `TauCeti.W1p.subcriticalFrontierTrace`: bounded linear subcritical boundary trace operator
  $W^{1,p}(\Omega) \to_L L^q(\partial\Omega, \sigma)$.
* `TauCeti.W1p.subcriticalFrontierTrace_ae_eq_frontierTrace`: almost-everywhere equality on
  $\partial\Omega$ with `TauCeti.W1p.frontierTrace`.
* `TauCeti.W1p.subcriticalFrontierTrace_ae_eq_of_continuousOn`: almost-everywhere evaluation on
  $\partial\Omega$ for functions continuous up to $\overline{\Omega}$.
* `TauCeti.W1p.isCompactOperator_subcriticalFrontierTrace`: compactness of
  `TauCeti.W1p.subcriticalFrontierTrace`.

## References

* Emer Lopera, Nsoki Mavinga, Diana Sanchez, *Nonresonance for problems involving
  $(p,q)$-Laplacian equations with nonlinear perturbations*, arXiv:2507.08229 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal

namespace TauCeti.W1p

section SubcriticalTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma isFiniteMeasure_restrict_frontier
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    IsFiniteMeasure ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  obtain ⟨t, e, φ, a, b, hchart, hcover⟩ := hΩ.exists_finset_isLipschitzChartWith_cover hb
  have hsub : frontier (Ω : Set (WithLp 2 (ℝ × E))) ⊆
      ⋃ x ∈ t, frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e x ⁻¹' normalCylinder (a x) (b x) :=
    fun y hy ↦ let ⟨x, hxt, hyC⟩ := mem_iUnion₂.1 (hcover hy); mem_iUnion₂.2 ⟨x, hxt, hy, hyC⟩
  refine (measure_mono hsub).trans_lt ((measure_biUnion_finset_le t _).trans_lt ?_)
  refine ENNReal.sum_lt_top.2 fun x hxt ↦
    (hchart x hxt).2.2.euclideanHausdorffMeasure_frontier_inter_le.trans_lt ?_
  have hball : normalGraphEmbedding (φ x) ⁻¹' normalCylinder (a x) (b x) ⊆ ball (0 : E) (b x) :=
    fun z hz ↦ by simpa [mem_ball, dist_zero_right] using (mem_normalCylinder.1 hz).2.2
  exact ENNReal.mul_lt_top (by finiteness)
    ((measure_mono hball).trans_lt (measure_ball_lt_top (μ := (volume : Measure E))))

private def lpOfExponentLECLM {α : Type*} [MeasurableSpace α]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p' q' : ℝ≥0∞) [Fact (1 ≤ p')] [Fact (1 ≤ q')] (μ : Measure α) [IsFiniteMeasure μ]
    (hpq : p' ≤ q') :
    Lp F q' μ →L[ℝ] Lp F p' μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.val, Lp.antitone hpq f.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ((μ Set.univ ^ (1 / p'.toReal - 1 / q'.toReal)).toReal)
    fun f ↦ by
      have hexp : 0 ≤ 1 / p'.toReal - 1 / q'.toReal := by
        rcases eq_or_ne q' (∞ : ℝ≥0∞) with rfl | hq
        · simp only [ENNReal.toReal_top, div_zero, sub_zero]
          positivity
        · exact sub_nonneg.2 (one_div_le_one_div_of_le (ENNReal.toReal_pos
            (zero_lt_one.trans_le Fact.out).ne' (ne_top_of_le_ne_top hq hpq))
            (ENNReal.toReal_mono hq hpq))
      change ‖(⟨f.val, Lp.antitone hpq f.property⟩ : Lp F p' μ)‖ ≤ _
      rw [Lp.norm_def, Lp.norm_def]
      calc
        (eLpNorm (f : α → F) p' μ).toReal
          ≤ (eLpNorm (f : α → F) q' μ * μ Set.univ ^ (1 / p'.toReal - 1 / q'.toReal)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
              (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ _)))
              (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable f))
        _ = (μ Set.univ ^ (1 / p'.toReal - 1 / q'.toReal)).toReal * (eLpNorm f q' μ).toReal := by
            rw [ENNReal.toReal_mul, mul_comm]

private lemma coeFn_lpOfExponentLECLM {α : Type*} [MeasurableSpace α]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p' q' : ℝ≥0∞) [Fact (1 ≤ p')] [Fact (1 ≤ q')] (μ : Measure α) [IsFiniteMeasure μ]
    (hpq : p' ≤ q') (f : Lp F q' μ) :
    (lpOfExponentLECLM F p' q' μ hpq f : α → F) =ᵐ[μ] f :=
  ae_eq_refl _

private lemma frontier_memLp_ofTestFunction (q : ℝ≥0∞)
    (Ω : Opens (WithLp 2 (ℝ × E))) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    MemLp (φ : WithLp 2 (ℝ × E) → ℝ) q
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))) := by
  have : IsFiniteMeasure ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
    isFiniteMeasure_restrict_frontier hΩ hb
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  exact memLp_top_of_bound φ.continuous.aestronglyMeasurable C
    (ae_of_all _ hC) |>.mono_exponent le_top

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_norm_le_of_testFunction
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ∃ C : ℝ, ∀ x : WithLp 2 (ℝ × E), ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ≤ C :=
  φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_norm_gradient_le_of_testFunction
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ∃ C : ℝ, ∀ x : WithLp 2 (ℝ × E), ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ≤ C :=
  (φ.contDiff.continuous_gradient (by simp)).bounded_above_of_compact_support
    φ.hasCompactSupport.gradient

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_norm_rpow_of_testFunction
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) {r : ℝ} (hr : 1 < r) :
    ContDiff ℝ 1 (fun x : WithLp 2 (ℝ × E) ↦ ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ r) :=
  (φ.contDiff.of_le (by simp)).norm_rpow hr

omit [FiniteDimensional ℝ E] in
private lemma memLp_norm_rpow_of_testFunction
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    (μ : Measure (WithLp 2 (ℝ × E))) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 1 < r) (q : ℝ≥0∞) :
    MemLp (fun x : WithLp 2 (ℝ × E) ↦ ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ r) q μ := by
  obtain ⟨Mφ, hMφ⟩ := exists_norm_le_of_testFunction φ
  have hg_cd := contDiff_norm_rpow_of_testFunction φ hr
  refine (memLp_top_of_bound hg_cd.continuous.aestronglyMeasurable (Mφ ^ r)
    (ae_of_all _ fun x ↦ ?_)).mono_exponent le_top
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (hMφ x) (zero_lt_one.trans hr).le

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_gradient_norm_rpow_of_testFunction_le
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) {r : ℝ} (hr : 1 < r)
    (x : WithLp 2 (ℝ × E)) :
    ‖∇ (fun y : WithLp 2 (ℝ × E) ↦ ‖(φ : WithLp 2 (ℝ × E) → ℝ) y‖ ^ r) x‖ ≤
      r * (|φ x| ^ (r - 1) * ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖) := by
  rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv, ← mul_assoc]
  simpa only [Real.norm_eq_abs] using
    norm_fderiv_norm_rpow_le ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero)
      (x := x) hr

private lemma memLp_gradient_norm_rpow_of_testFunction
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    (μ : Measure (WithLp 2 (ℝ × E))) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 1 < r) (q : ℝ≥0∞) :
    MemLp (∇ fun x : WithLp 2 (ℝ × E) ↦ ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ r) q μ := by
  obtain ⟨Mφ, hMφ⟩ := exists_norm_le_of_testFunction φ
  obtain ⟨Mgφ, hMgφ⟩ := exists_norm_gradient_le_of_testFunction φ
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg (φ 0)).trans (hMφ 0)
  have hg_cd := contDiff_norm_rpow_of_testFunction φ hr
  refine (memLp_top_of_bound (hg_cd.continuous_gradient (by simp)).aestronglyMeasurable
    (r * (Mφ ^ (r - 1) * Mgφ)) (ae_of_all _ fun x ↦ ?_)).mono_exponent le_top
  refine (norm_gradient_norm_rpow_of_testFunction_le φ hr x).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hMgφ x)
      (norm_nonneg _) (Real.rpow_nonneg hMφ0 _)) (zero_lt_one.trans hr).le)
  exact Real.rpow_le_rpow (abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using hMφ x) (sub_nonneg.2 hr.le)

private lemma exists_w1p_one_norm_rpow_of_testFunction
    (Ω : Opens (WithLp 2 (ℝ × E))) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) {r : ℝ} (hr : 1 < r) :
    ∃ w : W1p volume Ω 1,
      value w =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        (fun x ↦ ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ r) ∧
      gradient w =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        (∇ fun x : WithLp 2 (ℝ × E) ↦ ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ r) ∧
      frontierTrace ENNReal.one_ne_top hΩ hb w =ᵐ[
        (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))))]
        (fun x ↦ ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ r) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have hg_cd := contDiff_norm_rpow_of_testFunction φ hr
  have hv := memLp_norm_rpow_of_testFunction φ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) hr 1
  have hg := memLp_gradient_norm_rpow_of_testFunction φ
    (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) hr 1
  obtain ⟨w, hwv, hwg⟩ := exists_value_gradient_ae_eq_of_contDiffOn
    (p := 1) hg_cd.contDiffOn hv hg
  exact ⟨w, hwv, hwg,
    frontierTrace_ae_eq_of_continuousOn ENNReal.one_ne_top hΩ hb
      hg_cd.continuous.continuousOn hwv⟩

private def frontierTestFunctionₗ (q : ℝ≥0∞)
    (Ω : Opens (WithLp 2 (ℝ × E))) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) →ₗ[ℝ]
      Lp ℝ q ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))) where
  toFun φ := (frontier_memLp_ofTestFunction q Ω hΩ hb φ).toLp φ
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [(frontier_memLp_ofTestFunction q Ω hΩ hb (φ + ψ)).coeFn_toLp,
      Lp.coeFn_add ((frontier_memLp_ofTestFunction q Ω hΩ hb φ).toLp φ)
        ((frontier_memLp_ofTestFunction q Ω hΩ hb ψ).toLp ψ),
      (frontier_memLp_ofTestFunction q Ω hΩ hb φ).coeFn_toLp,
      (frontier_memLp_ofTestFunction q Ω hΩ hb ψ).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    rfl
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [(frontier_memLp_ofTestFunction q Ω hΩ hb (c • φ)).coeFn_toLp,
      Lp.coeFn_smul c ((frontier_memLp_ofTestFunction q Ω hΩ hb φ).toLp φ),
      (frontier_memLp_ofTestFunction q Ω hΩ hb φ).coeFn_toLp] with x h1 h2 h3
    simp only [RingHom.id_apply]
    rw [h1, h2, Pi.smul_apply, h3]
    rfl

private lemma frontierTestFunctionₗ_apply_ae (q : ℝ≥0∞)
    (Ω : Opens (WithLp 2 (ℝ × E))) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    (frontierTestFunctionₗ q Ω hΩ hb φ : WithLp 2 (ℝ × E) → ℝ) =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))] φ :=
  (frontier_memLp_ofTestFunction q Ω hΩ hb φ).coeFn_toLp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma subcritical_aux_exponent_props {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) (hq : q ≠ (∞ : ℝ≥0∞)) (hpq : p < q)
    (hsub : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) * p⁻¹ <
      (finrank ℝ E : ℝ≥0∞) * q⁻¹ + 1) :
    let s := ENNReal.ofReal (p.toReal * (q.toReal - 1) / (p.toReal - 1))
    1 < p.toReal * (q.toReal - 1) / (p.toReal - 1) ∧
      q < s ∧ s ≠ (∞ : ℝ≥0∞) ∧
      p⁻¹ < s⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ := by
  have hp_r : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp hp1
  have hq_r : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq hpq
  have hp_sub : 0 < p.toReal - 1 := sub_pos.2 hp_r
  have hq_sub : 0 < q.toReal - 1 := by linarith
  set s₀ : ℝ := p.toReal * (q.toReal - 1) / (p.toReal - 1)
  have hs₀_gt_q : q.toReal < s₀ := (lt_div_iff₀ hp_sub).2 (by nlinarith)
  have hs₀_gt_one : 1 < s₀ := hp_r.trans (hq_r.trans hs₀_gt_q)
  set m : ℕ := finrank ℝ E
  set n : ℕ := finrank ℝ (WithLp 2 (ℝ × E))
  have hn_eq : n = m + 1 := by
    dsimp [n, m]
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, Module.finrank_prod, Module.finrank_self,
      add_comm]
  have hp_inv : p⁻¹ = ENNReal.ofReal p.toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hp_r), ENNReal.ofReal_toReal hp]
  have hq_inv : q⁻¹ = ENNReal.ofReal q.toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_toReal hq]
  have hm_coe : (m : ℝ≥0∞) = ENNReal.ofReal (m : ℝ) := (ENNReal.ofReal_natCast m).symm
  have hn_coe : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
  have hsub_r : (m + 1 : ℝ) * p.toReal⁻¹ < (m : ℝ) * q.toReal⁻¹ + 1 := by
    rw [hp_inv, hq_inv, hm_coe, hn_coe, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
      ← ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hsub
    simpa [hn_eq, Nat.cast_add, Nat.cast_one] using hsub
  have hgain_r : p.toReal⁻¹ < s₀⁻¹ + (n : ℝ)⁻¹ := by
    have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_r
    have hq_pos : 0 < q.toReal := zero_lt_one.trans (hp_r.trans hq_r)
    have h2 : (m + 1 : ℝ) * q.toReal < p.toReal * q.toReal + (m : ℝ) * p.toReal := by
      have h1' := mul_lt_mul_of_pos_right hsub_r (mul_pos hp_pos hq_pos)
      have hL : ((m + 1 : ℝ) * p.toReal⁻¹) * (p.toReal * q.toReal) = (m + 1 : ℝ) * q.toReal := by
        field_simp
      have hR : ((m : ℝ) * q.toReal⁻¹ + 1) * (p.toReal * q.toReal) =
          p.toReal * q.toReal + (m : ℝ) * p.toReal := by
        field_simp; ring
      linarith
    have hs_inv : s₀⁻¹ = (p.toReal - 1) / (p.toReal * (q.toReal - 1)) := by simp [s₀, inv_div]
    rw [hs_inv, hn_eq, Nat.cast_add, Nat.cast_one]
    have hden : 0 < p.toReal * (q.toReal - 1) * (m + 1 : ℝ) :=
      mul_pos (mul_pos hp_pos hq_sub) (by positivity)
    have hdiff : p.toReal⁻¹ - (p.toReal - 1) / (p.toReal * (q.toReal - 1)) < (m + 1 : ℝ)⁻¹ := by
      rw [← sub_pos]
      have hid : (m + 1 : ℝ)⁻¹ - (p.toReal⁻¹ - (p.toReal - 1) / (p.toReal * (q.toReal - 1))) =
          (p.toReal * (q.toReal - 1) - (m + 1 : ℝ) * (q.toReal - p.toReal)) /
            (p.toReal * (q.toReal - 1) * (m + 1 : ℝ)) := by
        field_simp; ring
      rw [hid]
      exact div_pos (by linarith) hden
    linarith
  refine ⟨hs₀_gt_one, ?_, ENNReal.ofReal_ne_top, ?_⟩
  · rw [← ENNReal.ofReal_toReal hq]
    exact ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hs₀_gt_one) |>.2 hs₀_gt_q
  · have hn_inv : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (n : ℝ)⁻¹ := by
      rw [← ENNReal.ofReal_natCast n, ENNReal.ofReal_inv_of_pos (by rw [hn_eq]; positivity)]
    rw [hp_inv, ← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hs₀_gt_one), hn_inv,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 hgain_r

private lemma norm_value_w1p_one_norm_rpow_le
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) {q : ℝ≥0∞} (hq : q ≠ (∞ : ℝ≥0∞))
    (hpq_lt : p < q)
    (hsub : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) * p⁻¹ <
      (finrank ℝ E : ℝ≥0∞) * q⁻¹ + 1)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (Cs : ℝ≥0) (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    {Mφ : ℝ} (hMφ : ∀ x : WithLp 2 (ℝ × E), ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ≤ Mφ)
    (u : W1p volume Ω p)
    (hs_bound : (eLpNorm (φ : WithLp 2 (ℝ × E) → ℝ)
      (ENNReal.ofReal (p.toReal * (q.toReal - 1) / (p.toReal - 1)))
      (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))).toReal ≤ (Cs : ℝ) * ‖u‖)
    (w : W1p volume Ω 1)
    (hw_val_Ω : value w =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (fun x ↦ ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ q.toReal)) :
    ‖value w‖ ≤
      ((volume (Ω : Set (WithLp 2 (ℝ × E)))) ^
        (1 / q.toReal - 1 / (p.toReal * (q.toReal - 1) / (p.toReal - 1)))).toReal ^ q.toReal *
        (Cs : ℝ) ^ q.toReal * ‖u‖ ^ q.toReal := by
  obtain ⟨hs₀_gt_one, hqs, hs_ne_top, _⟩ :=
    subcritical_aux_exponent_props hp1 hp hq hpq_lt hsub
  set s₀ : ℝ := p.toReal * (q.toReal - 1) / (p.toReal - 1)
  set s : ℝ≥0∞ := ENNReal.ofReal s₀
  have hs_toReal : s.toReal = s₀ := ENNReal.toReal_ofReal (zero_lt_one.trans hs₀_gt_one).le
  have hp_gt_one : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp hp1
  have hq_gt_one : 1 < q.toReal := hp_gt_one.trans (ENNReal.toReal_strict_mono hq hpq_lt)
  have hq_pos : 0 < q.toReal := zero_lt_one.trans hq_gt_one
  have hq0 : q ≠ 0 := (zero_lt_one.trans (hp1.trans hpq_lt)).ne'
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let Cv : ℝ := ((volume (Ω : Set (WithLp 2 (ℝ × E)))) ^ (1 / q.toReal - 1 / s₀)).toReal
  have hCv_nonneg : 0 ≤ Cv := ENNReal.toReal_nonneg
  have hmem_top_φ : MemLp (φ : WithLp 2 (ℝ × E) → ℝ) ∞
      (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    memLp_top_of_bound φ.continuous.aestronglyMeasurable Mφ (ae_of_all _ hMφ)
  have h1 : ‖value w‖ = ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), |φ x| ^ q.toReal := by
    have h := Lp.integral_norm_rpow_eq_norm_rpow (p := (1 : ℝ≥0∞)) one_ne_zero
      ENNReal.one_ne_top (value w)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    rw [← h]
    refine integral_congr_ae (hw_val_Ω.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_eq_abs]
  have hmem_q : MemLp (φ : WithLp 2 (ℝ × E) → ℝ) q
      (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    hmem_top_φ.mono_exponent le_top
  have hq_int : ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), |φ x| ^ q.toReal =
      (eLpNorm (φ : WithLp 2 (ℝ × E) → ℝ) q
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))).toReal ^ q.toReal := by
    have h := Lp.integral_norm_rpow_eq_norm_rpow hq0 hq
      (hmem_q.toLp (φ : WithLp 2 (ℝ × E) → ℝ))
    rw [Lp.norm_toLp] at h
    refine (integral_congr_ae (hmem_q.coeFn_toLp.mono fun x hx ↦ ?_)).symm.trans h
    rw [hx, Real.norm_eq_abs]
  have hexp : 0 ≤ 1 / q.toReal - 1 / s₀ :=
    sub_nonneg.2 (one_div_le_one_div_of_le hq_pos (by
      simpa [hs_toReal] using ENNReal.toReal_mono hs_ne_top hqs.le))
  have hle_lp : (eLpNorm (φ : WithLp 2 (ℝ × E) → ℝ) q
      (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))).toReal ≤
      Cv * (eLpNorm (φ : WithLp 2 (ℝ × E) → ℝ) s
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))).toReal := by
    have hmem_s : MemLp (φ : WithLp 2 (ℝ × E) → ℝ) s
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
      hmem_top_φ.mono_exponent le_top
    have hm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqs.le hmem_s.aestronglyMeasurable
    have hfin : eLpNorm (φ : WithLp 2 (ℝ × E) → ℝ) s
          (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) *
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) Set.univ ^
          (1 / q.toReal - 1 / s.toReal) ≠ (∞ : ℝ≥0∞) := by
      rw [hs_toReal]
      exact ENNReal.mul_ne_top hmem_s.eLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _))
    have hm' := ENNReal.toReal_mono hfin hm
    rw [ENNReal.toReal_mul, mul_comm, hs_toReal] at hm'
    simpa [Cv] using hm'
  rw [h1, hq_int]
  calc
    (eLpNorm (φ : WithLp 2 (ℝ × E) → ℝ) q
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))).toReal ^ q.toReal
      ≤ (Cv * ((Cs : ℝ) * ‖u‖)) ^ q.toReal :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg
          (hle_lp.trans (mul_le_mul_of_nonneg_left hs_bound hCv_nonneg)) hq_pos.le
    _ = Cv ^ q.toReal * (Cs : ℝ) ^ q.toReal * ‖u‖ ^ q.toReal := by
        rw [Real.mul_rpow hCv_nonneg (mul_nonneg Cs.coe_nonneg (norm_nonneg u)),
          Real.mul_rpow Cs.coe_nonneg (norm_nonneg u)]
        ring

private lemma norm_gradient_w1p_one_norm_rpow_le
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) {q : ℝ≥0∞} (hq : q ≠ (∞ : ℝ≥0∞))
    (hpq_lt : p < q)
    (hsub : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) * p⁻¹ <
      (finrank ℝ E : ℝ≥0∞) * q⁻¹ + 1)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (Cs : ℝ≥0) (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    {Mφ Mgφ : ℝ}
    (hMφ : ∀ x : WithLp 2 (ℝ × E), ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ≤ Mφ)
    (hMgφ : ∀ x : WithLp 2 (ℝ × E), ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ≤ Mgφ)
    (u : W1p volume Ω p)
    (hu : u = (restrictL (le_top : Ω ≤ ⊤)) (ofTestFunctionₗ volume ⊤ p φ))
    (hs_bound : (eLpNorm (φ : WithLp 2 (ℝ × E) → ℝ)
      (ENNReal.ofReal (p.toReal * (q.toReal - 1) / (p.toReal - 1)))
      (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))).toReal ≤ (Cs : ℝ) * ‖u‖)
    (w : W1p volume Ω 1)
    (hw_grad_Ω : gradient w =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (∇ fun x : WithLp 2 (ℝ × E) ↦ ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ q.toReal)) :
    ‖gradient w‖ ≤ q.toReal * (Cs : ℝ) ^ (q.toReal - 1) * ‖u‖ ^ q.toReal := by
  obtain ⟨hs₀_gt_one, _, hs_ne_top, _⟩ :=
    subcritical_aux_exponent_props hp1 hp hq hpq_lt hsub
  set s₀ : ℝ := p.toReal * (q.toReal - 1) / (p.toReal - 1)
  set s : ℝ≥0∞ := ENNReal.ofReal s₀
  have hs_toReal : s.toReal = s₀ := ENNReal.toReal_ofReal (zero_lt_one.trans hs₀_gt_one).le
  have hs_pos : s ≠ 0 := by simp [s, zero_lt_one.trans hs₀_gt_one]
  have hp_gt_one : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp hp1
  have hq_gt_one : 1 < q.toReal := hp_gt_one.trans (ENNReal.toReal_strict_mono hq hpq_lt)
  have hq_pos : 0 < q.toReal := zero_lt_one.trans hq_gt_one
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let g : WithLp 2 (ℝ × E) → ℝ := fun x ↦ ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ q.toReal
  have hpt_grad : ∀ x : WithLp 2 (ℝ × E), ‖∇ g x‖ ≤
      q.toReal * (|φ x| ^ (q.toReal - 1) * ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖) := fun x ↦
    norm_gradient_norm_rpow_of_testFunction_le φ hq_gt_one x
  have hmem_top_φ : MemLp (φ : WithLp 2 (ℝ × E) → ℝ) ∞
      (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    memLp_top_of_bound φ.continuous.aestronglyMeasurable Mφ (ae_of_all _ hMφ)
  have hs_int : ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), |φ x| ^ s₀ =
      (eLpNorm (φ : WithLp 2 (ℝ × E) → ℝ) s
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))).toReal ^ s₀ := by
    have hmem : MemLp (φ : WithLp 2 (ℝ × E) → ℝ) s
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
      hmem_top_φ.mono_exponent le_top
    have h := Lp.integral_norm_rpow_eq_norm_rpow hs_pos hs_ne_top
      (hmem.toLp (φ : WithLp 2 (ℝ × E) → ℝ))
    rw [Lp.norm_toLp, hs_toReal] at h
    refine (integral_congr_ae ?_).symm.trans h
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs]
  have h1 : ‖gradient w‖ = ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), ‖∇ g x‖ := by
    have h := Lp.integral_norm_rpow_eq_norm_rpow (p := (1 : ℝ≥0∞)) one_ne_zero
      ENNReal.one_ne_top (gradient w)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    rw [← h]
    exact integral_congr_ae (hw_grad_Ω.mono fun x hx ↦ by dsimp only; rw [hx])
  have hconj := (Real.HolderConjugate.conjExponent hp_gt_one).symm
  set p' := p.toReal.conjExponent
  have hp'_eq : p' = p.toReal / (p.toReal - 1) := rfl
  have hf_cont : Continuous (fun x : WithLp 2 (ℝ × E) ↦ |φ x| ^ (q.toReal - 1)) :=
    φ.continuous.abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.2 hq_gt_one.le)
  have hf_mem : MemLp (fun x ↦ |φ x| ^ (q.toReal - 1)) (ENNReal.ofReal p')
      (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    (memLp_top_of_bound hf_cont.aestronglyMeasurable (Mφ ^ (q.toReal - 1))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using hMφ x) (sub_nonneg.2 hq_gt_one.le))).mono_exponent
      le_top
  have hh_mem : MemLp (fun x ↦ ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖) (ENNReal.ofReal p.toReal)
      (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    (memLp_top_of_bound (φ.contDiff.continuous_gradient (by simp)).norm.aestronglyMeasurable
      Mgφ (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_norm]; exact hMgφ x)).mono_exponent
      le_top
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (ae_of_all _ fun _ ↦ norm_nonneg _) hf_mem hh_mem
  have hpow_f : (∫ x in (Ω : Set (WithLp 2 (ℝ × E))), (|φ x| ^ (q.toReal - 1)) ^ p') =
      ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), |φ x| ^ s₀ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (abs_nonneg _), hp'_eq]
    congr 1
    ring
  have hpow_h : (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
      ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ p.toReal) ^ (1 / p.toReal) =
      ‖gradient u‖ := by
    have hg_u : gradient u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        ∇ (φ : WithLp 2 (ℝ × E) → ℝ) := by
      rw [hu]
      exact (gradient_restrictL_ae le_top _).trans
        (ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _)
          (by rw [gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae p _))
    have heq_int : ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ p.toReal =
        ‖gradient u‖ ^ p.toReal := by
      rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp (gradient u)]
      exact integral_congr_ae (hg_u.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [heq_int, ← Real.rpow_mul (norm_nonneg _), one_div,
      mul_inv_cancel₀ (zero_lt_one.trans hp_gt_one).ne', Real.rpow_one]
  have hmono : (∫ x in (Ω : Set (WithLp 2 (ℝ × E))), ‖∇ g x‖) ≤
      q.toReal * ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        |φ x| ^ (q.toReal - 1) * ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ := by
    have : (ENNReal.ofReal p').HolderTriple (ENNReal.ofReal p.toReal) 1 := ⟨by
      rw [← ENNReal.ofReal_inv_of_pos hconj.pos, ← ENNReal.ofReal_inv_of_pos hconj.symm.pos,
        ← ENNReal.ofReal_add (inv_nonneg.2 hconj.pos.le) (inv_nonneg.2 hconj.symm.pos.le),
        hconj.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      ((hf_mem.integrable_mul hh_mem).const_mul q.toReal) (ae_of_all _ hpt_grad)
  have hexp_s : s₀ * (1 / p') = q.toReal - 1 := by
    rw [hp'_eq]
    have hp_sub_ne : p.toReal - 1 ≠ 0 := (sub_pos.2 hp_gt_one).ne'
    have hp_ne : p.toReal ≠ 0 := (zero_lt_one.trans hp_gt_one).ne'
    dsimp [s₀]
    field_simp
  rw [h1]
  refine hmono.trans ((mul_le_mul_of_nonneg_left hholder hq_pos.le).trans ?_)
  rw [hpow_f, hs_int, hpow_h, ← Real.rpow_mul ENNReal.toReal_nonneg, hexp_s]
  calc
    q.toReal * ((eLpNorm (φ : WithLp 2 (ℝ × E) → ℝ) s
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))).toReal ^ (q.toReal - 1) *
        ‖gradient u‖)
      ≤ q.toReal * (((Cs : ℝ) * ‖u‖) ^ (q.toReal - 1) * ‖u‖) := by
        gcongr
        exact norm_gradient_le u
    _ = q.toReal * (Cs : ℝ) ^ (q.toReal - 1) * ‖u‖ ^ q.toReal := by
        rw [Real.mul_rpow Cs.coe_nonneg (norm_nonneg u)]
        have hru : ‖u‖ ^ (q.toReal - 1) * ‖u‖ = ‖u‖ ^ q.toReal := by
          simpa using
            (Real.rpow_add_one' (norm_nonneg u) (by linarith : q.toReal - 1 + 1 ≠ 0)).symm
        calc
          q.toReal * ((Cs : ℝ) ^ (q.toReal - 1) * ‖u‖ ^ (q.toReal - 1) * ‖u‖)
            = q.toReal * (Cs : ℝ) ^ (q.toReal - 1) * (‖u‖ ^ (q.toReal - 1) * ‖u‖) := by ring
          _ = q.toReal * (Cs : ℝ) ^ (q.toReal - 1) * ‖u‖ ^ q.toReal := by rw [hru]

private lemma frontierTestFunctionₗ_le_of_w1p_one
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    (hpq_lt : p < q)
    (hsub : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) * p⁻¹ <
      (finrank ℝ E : ℝ≥0∞) * q⁻¹ + 1)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {Cs : ℝ≥0}
    (hCs : ∀ v : W1p volume Ω p,
      eLpNorm (value v) (ENNReal.ofReal (p.toReal * (q.toReal - 1) / (p.toReal - 1)))
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) ≤ Cs * ‖v‖ₑ)
    {C1 : ℝ} (hC1_nonneg : 0 ≤ C1)
    (hC1 : ∀ v : W1p volume Ω 1, ‖frontierTrace ENNReal.one_ne_top hΩ hb v‖ ≤ C1 * ‖v‖)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    {Mφ Mgφ : ℝ}
    (hMφ : ∀ x : WithLp 2 (ℝ × E), ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ≤ Mφ)
    (hMgφ : ∀ x : WithLp 2 (ℝ × E), ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ≤ Mgφ)
    (u : W1p volume Ω p)
    (hu : u = (restrictL (le_top : Ω ≤ ⊤)) (ofTestFunctionₗ volume ⊤ p φ))
    (K : ℝ)
    (hK : K = (C1 * ((((volume (Ω : Set (WithLp 2 (ℝ × E)))) ^
      (1 / q.toReal - 1 / (p.toReal * (q.toReal - 1) / (p.toReal - 1)))).toReal) ^ q.toReal *
      (Cs : ℝ) ^ q.toReal + q.toReal * (Cs : ℝ) ^ (q.toReal - 1))) ^ (1 / q.toReal))
    (w : W1p volume Ω 1)
    (hwv : value w =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (fun x ↦ ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ q.toReal))
    (hwg : gradient w =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (∇ fun x : WithLp 2 (ℝ × E) ↦ ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ q.toReal))
    (hwt : frontierTrace ENNReal.one_ne_top hΩ hb w =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))]
      (fun x ↦ ‖(φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ q.toReal)) :
    ‖frontierTestFunctionₗ q Ω hΩ hb φ‖ ≤ K * ‖u‖ := by
  let σ : Measure (WithLp 2 (ℝ × E)) :=
    (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict_frontier hΩ hb
  have hp_gt_one : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp hp1
  have hq_gt_one : 1 < q.toReal := hp_gt_one.trans (ENNReal.toReal_strict_mono hq hpq_lt)
  have hq_pos : 0 < q.toReal := zero_lt_one.trans hq_gt_one
  have hq0 : q ≠ 0 := (zero_lt_one.trans (hp1.trans hpq_lt)).ne'
  let s₀ : ℝ := p.toReal * (q.toReal - 1) / (p.toReal - 1)
  let Cv : ℝ := ((volume (Ω : Set (WithLp 2 (ℝ × E)))) ^ (1 / q.toReal - 1 / s₀)).toReal
  let K_total : ℝ :=
    C1 * (Cv ^ q.toReal * (Cs : ℝ) ^ q.toReal + q.toReal * (Cs : ℝ) ^ (q.toReal - 1))
  have hK_nonneg : 0 ≤ K_total := by positivity
  have hs_bound : (eLpNorm (φ : WithLp 2 (ℝ × E) → ℝ) (ENNReal.ofReal s₀)
      (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))).toReal ≤ (Cs : ℝ) * ‖u‖ := by
    have he := (eLpNorm_congr_ae (value_restrictL_ofTestFunctionₗ_ae le_top φ).symm).trans_le
      (hCs ((restrictL (le_top : Ω ≤ ⊤)) (ofTestFunctionₗ volume ⊤ p φ)))
    rw [← hu] at he
    have hfin : (Cs : ℝ≥0∞) * ‖u‖ₑ ≠ (∞ : ℝ≥0∞) := by finiteness
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
      ENNReal.toReal_mono hfin he
  have hq_norm_pow : ‖frontierTestFunctionₗ q Ω hΩ hb φ‖ ^ q.toReal =
      ‖frontierTrace ENNReal.one_ne_top hΩ hb w‖ := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq]
    have h1_norm : ‖frontierTrace ENNReal.one_ne_top hΩ hb w‖ =
        ∫ x, ‖frontierTrace ENNReal.one_ne_top hΩ hb w x‖ ∂σ := by
      simpa only [ENNReal.toReal_one, Real.rpow_one] using
        (Lp.integral_norm_rpow_eq_norm_rpow (p := (1 : ℝ≥0∞)) one_ne_zero
          ENNReal.one_ne_top (frontierTrace ENNReal.one_ne_top hΩ hb w)).symm
    rw [h1_norm]
    refine integral_congr_ae ?_
    filter_upwards [frontierTestFunctionₗ_apply_ae q Ω hΩ hb φ, hwt] with x hx1 hx2
    rw [hx1, hx2, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hw_val := norm_value_w1p_one_norm_rpow_le hp1 hp hq hpq_lt hsub hb Cs φ hMφ u hs_bound w hwv
  have hw_grad := norm_gradient_w1p_one_norm_rpow_le hp1 hp hq hpq_lt hsub hb Cs φ
    hMφ hMgφ u hu hs_bound w hwg
  have htotal_pow : ‖frontierTestFunctionₗ q Ω hΩ hb φ‖ ^ q.toReal ≤
      (K_total ^ (1 / q.toReal) * ‖u‖) ^ q.toReal := by
    rw [hq_norm_pow]
    calc
      ‖frontierTrace ENNReal.one_ne_top hΩ hb w‖
        ≤ C1 * ‖w‖ := hC1 w
      _ ≤ C1 * (‖value w‖ + ‖gradient w‖) :=
          mul_le_mul_of_nonneg_left (norm_le_norm_value_add_norm_gradient w) hC1_nonneg
      _ ≤ C1 * (Cv ^ q.toReal * (Cs : ℝ) ^ q.toReal * ‖u‖ ^ q.toReal +
            q.toReal * (Cs : ℝ) ^ (q.toReal - 1) * ‖u‖ ^ q.toReal) :=
          mul_le_mul_of_nonneg_left (add_le_add hw_val hw_grad) hC1_nonneg
      _ = K_total * ‖u‖ ^ q.toReal := by ring
      _ = (K_total ^ (1 / q.toReal) * ‖u‖) ^ q.toReal := by
          rw [Real.mul_rpow (Real.rpow_nonneg hK_nonneg _) (norm_nonneg u),
            ← Real.rpow_mul hK_nonneg, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  rw [hK]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hK_nonneg _) (norm_nonneg u)) hq_pos).mp htotal_pow

private lemma exists_norm_frontierTestFunctionₗ_le
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    (hsub : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) * p⁻¹ <
      (finrank ℝ E : ℝ≥0∞) * q⁻¹ + 1)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C : ℝ, ∀ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      ‖frontierTestFunctionₗ q Ω hΩ hb φ‖ ≤
        C * ‖(restrictL (le_top : Ω ≤ ⊤)) (ofTestFunctionₗ volume ⊤ p φ)‖ := by
  let σ : Measure (WithLp 2 (ℝ × E)) :=
    (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict_frontier hΩ hb
  rcases lt_or_ge p q with hpq_lt | hqp
  · obtain ⟨_, _, hs_ne_top, hgain⟩ :=
      subcritical_aux_exponent_props hp1 hp hq hpq_lt hsub
    obtain ⟨Cs, hCs⟩ :=
      exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
        hs_ne_top hgain hΩ hb
    obtain ⟨C1, hC1_nonneg, hC1⟩ :=
      exists_norm_frontierTrace_le (Ω := Ω) (p := 1) ENNReal.one_ne_top hΩ hb
    have hp_gt_one : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp hp1
    have hq_gt_one : 1 < q.toReal := hp_gt_one.trans (ENNReal.toReal_strict_mono hq hpq_lt)
    let s₀ : ℝ := p.toReal * (q.toReal - 1) / (p.toReal - 1)
    let Cv : ℝ := ((volume (Ω : Set (WithLp 2 (ℝ × E)))) ^ (1 / q.toReal - 1 / s₀)).toReal
    let K_total : ℝ :=
      C1 * (Cv ^ q.toReal * (Cs : ℝ) ^ q.toReal + q.toReal * (Cs : ℝ) ^ (q.toReal - 1))
    refine ⟨K_total ^ (1 / q.toReal), fun φ ↦ ?_⟩
    have hMφ_ex := exists_norm_le_of_testFunction φ
    have hMgφ_ex := exists_norm_gradient_le_of_testFunction φ
    have hw_ex := exists_w1p_one_norm_rpow_of_testFunction Ω hΩ hb φ hq_gt_one
    exact frontierTestFunctionₗ_le_of_w1p_one hp1 hp hq hpq_lt hsub hΩ hb hCs hC1_nonneg hC1
      φ hMφ_ex.choose_spec hMgφ_ex.choose_spec
      ((restrictL (le_top : Ω ≤ ⊤)) (ofTestFunctionₗ volume ⊤ p φ)) rfl
      (K_total ^ (1 / q.toReal)) rfl hw_ex.choose
      hw_ex.choose_spec.1 hw_ex.choose_spec.2.1 hw_ex.choose_spec.2.2
  · let incl := lpOfExponentLECLM ℝ q p σ hqp
    refine ⟨‖incl‖ * ‖frontierTrace hp hΩ hb‖, fun φ ↦ ?_⟩
    let u := (restrictL (le_top : Ω ≤ ⊤)) (ofTestFunctionₗ volume ⊤ p φ)
    have htr : incl (frontierTrace hp hΩ hb u) = frontierTestFunctionₗ q Ω hΩ hb φ := by
      apply Lp.ext
      exact (coeFn_lpOfExponentLECLM ℝ q p σ hqp _).trans <|
        (frontierTrace_ae_eq_of_continuousOn hp hΩ hb φ.continuous.continuousOn
          (value_restrictL_ofTestFunctionₗ_ae le_top φ)).trans
          (frontierTestFunctionₗ_apply_ae q Ω hΩ hb φ).symm
    rw [← htr]
    calc
      ‖incl (frontierTrace hp hΩ hb u)‖ ≤ ‖incl‖ * ‖frontierTrace hp hΩ hb u‖ :=
        incl.le_opNorm _
      _ ≤ ‖incl‖ * (‖frontierTrace hp hΩ hb‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left ((frontierTrace hp hΩ hb).le_opNorm u) (norm_nonneg _)
      _ = ‖incl‖ * ‖frontierTrace hp hΩ hb‖ * ‖u‖ := by ring

/-- **Subcritical boundary trace operator on a bounded Lipschitz domain.** For `1 < p < ∞` and
`1 ≤ q < ∞` satisfying `(dim X) * p⁻¹ < (dim E) * q⁻¹ + 1`, restriction of functions smooth up to
the boundary extends uniquely to a bounded linear operator
`subcriticalFrontierTrace : W^{1,p}(Ω) →L[ℝ] L^q(∂Ω, σ)`. -/
def subcriticalFrontierTrace
    (_hp1 : 1 < p) (_hp : p ≠ (∞ : ℝ≥0∞)) {q : ℝ≥0∞} [Fact (1 ≤ q)] (_hq : q ≠ (∞ : ℝ≥0∞))
    (_hsub : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) * p⁻¹ <
      (finrank ℝ E : ℝ≥0∞) * q⁻¹ + 1)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    W1p volume Ω p →L[ℝ]
      Lp ℝ q ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
  (frontierTestFunctionₗ q Ω hΩ hb).extendOfNorm
    ((restrictL (le_top : Ω ≤ ⊤)).toLinearMap.comp
      (ofTestFunctionₗ volume ⊤ p))

private lemma subcriticalFrontierTrace_restrictL_ofTestFunctionₗ
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    (hsub : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) * p⁻¹ <
      (finrank ℝ E : ℝ≥0∞) * q⁻¹ + 1)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    subcriticalFrontierTrace hp1 hp hq hsub hΩ hb
        ((restrictL (le_top : Ω ≤ ⊤)) (ofTestFunctionₗ volume ⊤ p φ)) =
      frontierTestFunctionₗ q Ω hΩ hb φ := by
  dsimp only [subcriticalFrontierTrace]
  exact LinearMap.extendOfNorm_eq (Eₗ := W1p volume Ω p)
    (e := (restrictL (le_top : Ω ≤ ⊤)).toLinearMap.comp (ofTestFunctionₗ volume ⊤ p))
    (by simpa only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_def] using
      denseRange_restrictL_ofTestFunctionₗ_top hp hΩ hb)
    (by simpa only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_def] using
      exists_norm_frontierTestFunctionₗ_le hp1 hp hq hsub hΩ hb) φ

/-- **Agreement of the subcritical trace with `frontierTrace`.** For every `u ∈ W^{1,p}(Ω)`,
`subcriticalFrontierTrace` agrees almost everywhere on `∂Ω` with `frontierTrace`. -/
theorem subcriticalFrontierTrace_ae_eq_frontierTrace
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    (hsub : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) * p⁻¹ <
      (finrank ℝ E : ℝ≥0∞) * q⁻¹ + 1)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω p) :
    subcriticalFrontierTrace hp1 hp hq hsub hΩ hb u =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))]
      frontierTrace hp hΩ hb u := by
  let σ : Measure (WithLp 2 (ℝ × E)) :=
    (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict_frontier hΩ hb
  let r : ℝ≥0∞ := min p q
  have : Fact (1 ≤ r) := ⟨le_min Fact.out Fact.out⟩
  let Iq : Lp ℝ q σ →L[ℝ] Lp ℝ r σ := lpOfExponentLECLM ℝ r q σ (min_le_right p q)
  let Ip : Lp ℝ p σ →L[ℝ] Lp ℝ r σ := lpOfExponentLECLM ℝ r p σ (min_le_left p q)
  have heq : Iq.comp (subcriticalFrontierTrace hp1 hp hq hsub hΩ hb) =
      Ip.comp (frontierTrace hp hΩ hb) := by
    refine DFunLike.coe_injective <|
      (denseRange_restrictL_ofTestFunctionₗ_top hp hΩ hb).equalizer
        (Iq.comp (subcriticalFrontierTrace hp1 hp hq hsub hΩ hb)).continuous
        (Ip.comp (frontierTrace hp hΩ hb)).continuous (funext fun φ ↦ ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
    change Iq (subcriticalFrontierTrace hp1 hp hq hsub hΩ hb
      ((restrictL (le_top : Ω ≤ ⊤)) (ofTestFunctionₗ volume ⊤ p φ))) = _
    rw [subcriticalFrontierTrace_restrictL_ofTestFunctionₗ]
    apply Lp.ext
    exact (coeFn_lpOfExponentLECLM ℝ r q σ (min_le_right p q) _).trans <|
      (frontierTestFunctionₗ_apply_ae q Ω hΩ hb φ).trans <|
      (frontierTrace_ae_eq_of_continuousOn hp hΩ hb φ.continuous.continuousOn
        (value_restrictL_ofTestFunctionₗ_ae le_top φ)).symm.trans
        (coeFn_lpOfExponentLECLM ℝ r p σ (min_le_left p q) _).symm
  have hIq : (subcriticalFrontierTrace hp1 hp hq hsub hΩ hb u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σ]
      Iq (subcriticalFrontierTrace hp1 hp hq hsub hΩ hb u) :=
    (coeFn_lpOfExponentLECLM ℝ r q σ (min_le_right p q) _).symm
  have hIp : (Ip (frontierTrace hp hΩ hb u) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σ]
      frontierTrace hp hΩ hb u :=
    coeFn_lpOfExponentLECLM ℝ r p σ (min_le_left p q) _
  have hmid : Iq (subcriticalFrontierTrace hp1 hp hq hsub hΩ hb u) =
      Ip (frontierTrace hp hΩ hb u) :=
    DFunLike.congr_fun heq u
  exact hIq.trans (by rw [hmid]; exact hIp)

/-- **Continuous-up-to-boundary evaluation of the subcritical trace.** If `u ∈ W^{1,p}(Ω)` agrees
almost everywhere on `Ω` with `f` continuous on `closure Ω`, then `subcriticalFrontierTrace` agrees
almost everywhere on `∂Ω` with `f`. -/
theorem subcriticalFrontierTrace_ae_eq_of_continuousOn
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    (hsub : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) * p⁻¹ <
      (finrank ℝ E : ℝ≥0∞) * q⁻¹ + 1)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {u : W1p volume Ω p}
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hu : value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f) :
    subcriticalFrontierTrace hp1 hp hq hsub hΩ hb u =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))] f :=
  (subcriticalFrontierTrace_ae_eq_frontierTrace hp1 hp hq hsub hΩ hb u).trans
    (frontierTrace_ae_eq_of_continuousOn hp hΩ hb hf hu)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_subcritical_trace_interp {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) (hq : q ≠ (∞ : ℝ≥0∞)) (hpq : p ≤ q)
    (hsub : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) * p⁻¹ <
      (finrank ℝ E : ℝ≥0∞) * q⁻¹ + 1) :
    ∃ q₁ : ℝ≥0∞, ∃ θ : ℝ, 1 ≤ q₁ ∧ q₁ ≠ (∞ : ℝ≥0∞) ∧
      (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) * p⁻¹ <
        (finrank ℝ E : ℝ≥0∞) * q₁⁻¹ + 1 ∧
      0 ≤ θ ∧ θ < 1 ∧
      q⁻¹ = ENNReal.ofReal (1 - θ) * p⁻¹ + ENNReal.ofReal θ * q₁⁻¹ := by
  have hq1 : 1 ≤ q := hp1.le.trans hpq
  set m : ℕ := finrank ℝ E
  set n : ℕ := finrank ℝ (WithLp 2 (ℝ × E))
  have hn_eq : n = m + 1 := by
    dsimp [n, m]
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, Module.finrank_prod, Module.finrank_self,
      add_comm]
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hn1 : n = 1 := by omega
    have hp_lt_one : p⁻¹ < 1 := ENNReal.inv_lt_one.2 hp1
    have hlt : p⁻¹ < q⁻¹ + 1 := lt_of_lt_of_le hp_lt_one le_add_self
    obtain ⟨q₁, θ, hq₁1, hq₁, _, hθ0, hθ1, hrel⟩ :=
      exists_inv_eq_of_inv_lt_inv_add hq1 hq hpq hlt
    refine ⟨q₁, θ, hq₁1, hq₁, ?_, hθ0, hθ1, hrel⟩
    simpa [m, n, hn1, hm0] using hp_lt_one
  · have hp_r : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp hp1
    have hq_r : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
    have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
    set ν₀ : ℝ := (1 - p.toReal⁻¹) / (m : ℝ)
    have hν₀_pos : 0 < ν₀ := div_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hp_r)) hm_pos_r
    have hp_inv : p⁻¹ = ENNReal.ofReal p.toReal⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hp_r), ENNReal.ofReal_toReal hp]
    have hq_inv : q⁻¹ = ENNReal.ofReal q.toReal⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (zero_lt_one.trans (hp_r.trans_le hq_r)),
        ENNReal.ofReal_toReal hq]
    have hm_coe : (m : ℝ≥0∞) = ENNReal.ofReal (m : ℝ) := (ENNReal.ofReal_natCast m).symm
    have hn_coe : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
    have hsub_r : (m + 1 : ℝ) * p.toReal⁻¹ < (m : ℝ) * q.toReal⁻¹ + 1 := by
      rw [hp_inv, hq_inv, hm_coe, hn_coe, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
        ← ENNReal.ofReal_add (by positivity) zero_le_one,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hsub
      simpa [hn_eq, Nat.cast_add, Nat.cast_one] using hsub
    have hlt_r : p.toReal⁻¹ < q.toReal⁻¹ + ν₀ := by
      have hνm : (m : ℝ) * ν₀ = 1 - p.toReal⁻¹ := mul_div_cancel₀ _ hm_pos_r.ne'
      exact (mul_lt_mul_iff_right₀ hm_pos_r).1 (by linarith)
    have hlt : p⁻¹ < q⁻¹ + ENNReal.ofReal ν₀ := by
      rw [hp_inv, hq_inv, ← ENNReal.ofReal_add (by positivity) hν₀_pos.le]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 hlt_r
    obtain ⟨q₁, θ, hq₁1, hq₁, hgain, hθ0, hθ1, hrel⟩ :=
      exists_inv_eq_of_inv_lt_inv_add hq1 hq hpq hlt
    refine ⟨q₁, θ, hq₁1, hq₁, ?_, hθ0, hθ1, hrel⟩
    have hq₁_inv : q₁⁻¹ = ENNReal.ofReal q₁.toReal⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos
        (zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hq₁ hq₁1)),
        ENNReal.ofReal_toReal hq₁]
    have hgain_r : p.toReal⁻¹ < q₁.toReal⁻¹ + ν₀ := by
      rw [hp_inv, hq₁_inv, ← ENNReal.ofReal_add (by positivity) hν₀_pos.le,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hgain
      exact hgain
    have hsub₁_r : (n : ℝ) * p.toReal⁻¹ < (m : ℝ) * q₁.toReal⁻¹ + 1 := by
      have h1 := (mul_lt_mul_iff_right₀ hm_pos_r).2 hgain_r
      have hνm : (m : ℝ) * ν₀ = 1 - p.toReal⁻¹ := mul_div_cancel₀ _ hm_pos_r.ne'
      rw [mul_add, hνm] at h1
      rw [hn_eq, Nat.cast_add, Nat.cast_one]
      linarith
    rw [hp_inv, hq₁_inv, hm_coe, hn_coe, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
      ← ENNReal.ofReal_add (by positivity) zero_le_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 hsub₁_r

/-- **Compactness of the subcritical boundary trace operator.** For `1 < p < ∞` and `1 ≤ q < ∞`
satisfying `(dim X) * p⁻¹ < (dim E) * q⁻¹ + 1`, `subcriticalFrontierTrace` is a compact
operator from `W^{1,p}(Ω)` to `L^q(∂Ω, σ)`. -/
theorem isCompactOperator_subcriticalFrontierTrace
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    (hsub : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) * p⁻¹ <
      (finrank ℝ E : ℝ≥0∞) * q⁻¹ + 1)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    IsCompactOperator (subcriticalFrontierTrace hp1 hp hq hsub hΩ hb) := by
  have hK := isCompactOperator_frontierTrace_of_one_lt hp1 hp hΩ hb
  have hae := subcriticalFrontierTrace_ae_eq_frontierTrace hp1 hp hq hsub hΩ hb
  rcases le_total q p with hqp | hpq
  · have : IsFiniteMeasure ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
      isFiniteMeasure_restrict_frontier hΩ hb
    exact hK.of_forall_ae_eq_of_le hqp hae
  · obtain ⟨q₁, θ, hq₁1, hq₁, hsub₁, hθ0, hθ1, hrel⟩ :=
      exists_subcritical_trace_interp hp1 hp hq hpq hsub
    have : Fact (1 ≤ q₁) := ⟨hq₁1⟩
    let T := subcriticalFrontierTrace hp1 hp hq₁ hsub₁ hΩ hb
    refine hK.of_forall_ae_eq_of_interpolation T hθ0 hθ1 hrel hae fun u ↦ ?_
    exact (hae u).trans
      (subcriticalFrontierTrace_ae_eq_frontierTrace hp1 hp hq₁ hsub₁ hΩ hb u).symm

end SubcriticalTrace

end TauCeti.W1p
