/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DirichletGreen.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.DirichletProblem.Poincare
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Divergence-Form Green Potentials

For a symmetric uniformly elliptic operator `-div (a ∇ ·)` on a bounded open domain `Ω ⊆ ℝ^m`
(`m ≥ 3`), a symmetric Dini Dirichlet Green kernel `G`, and a bounded measurable vector field
`F : ℝ^m → ℝ^m`, this module proves under standard Lean axioms that the divergence-form Green
potential `v(x) = ∫_Ω ⟪F y, ∇ (G x) y⟫ dy` agrees almost everywhere on `Ω` with the unique
`u ∈ H¹₀(Ω)` solving `a[u, w] = ∫_Ω ⟪F, ∇ w⟫`, and on any open subset `U ⊆ Ω` where `F = 0`, `v`
belongs to `C¹(U)` with Fréchet derivative obtained by differentiating under the integral sign and
solves `-div (a ∇ v) = 0` weakly on `U`.

## Main declarations

* `PDE.exists_w1p0_divergence_potential_of_isDiniDirichletGreenKernel`: full `H¹₀(Ω)`
  weak representation and off-support `C¹` harmonicity for divergence-form Green potentials.

## References

* Grigori Rozenblum, Nikolai Shirokov, *Approximation of functions on a compact set by solutions
  of elliptic equations. Quantitative results*, arXiv:2307.11219 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

namespace PDE

open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix Topology

section Helpers

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma nontrivial_euclideanSpace_of_pos_dp {m : ℕ} (hm : 1 ≤ m) :
    Nontrivial (EuclideanSpace ℝ (Fin m)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma restrict_sdiff_null_eq_dp {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (s t : Set E) (ht : μ t = 0) :
    μ.restrict (s \ t) = μ.restrict s := by
  refine Measure.ext fun u hu ↦ ?_
  rw [Measure.restrict_apply hu, Measure.restrict_apply hu,
    show u ∩ (s \ t) = (u ∩ s) \ t by ext y; simp [and_assoc]]
  exact measure_sdiff_null ht

private lemma memLp_two_of_bdd_on_bounded {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hf_bd : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖f y‖ ≤ M) :
    MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  have hmeas_lt : volume (Ω : Set (EuclideanSpace ℝ (Fin m))) < ⊤ := hΩ.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    ⟨by simpa using hmeas_lt⟩
  refine MemLp.of_bound hf_meas M ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
  exact hf_bd y hy

private lemma integrableOn_norm_sub_rpow_prod {m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {s : ℝ} (hs : -(m : ℝ) < s) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ‖p.1 - p.2‖ ^ s)
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) := by
  have := nontrivial_euclideanSpace_of_pos_dp hm
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  have hmeas_lt : volume (Ω : Set (EuclideanSpace ℝ (Fin m))) < ⊤ := hΩ_bdd.measure_lt_top
  have hm' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) < s := by
    simpa [finrank_euclideanSpace_fin] using hs
  have haesm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ‖p.1 - p.2‖ ^ s)
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :=
    (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      ‖p.1 - p.2‖ ^ s).aestronglyMeasurable
  refine ⟨haesm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ (by fun_prop)]
  set D : ℝ := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hD : 0 ≤ D := Metric.diam_nonneg
  let C : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
    (D ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) + s) /
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) + s))
  have hinner : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      ∫⁻ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖‖x - y‖ ^ s‖ₑ ≤ ENNReal.ofReal C := by
    intro x hx
    have hΩ_cb : (Ω : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.closedBall x D := fun y hy ↦
      Metric.mem_closedBall.mpr (Metric.dist_le_diam_of_mem hΩ_bdd hy hx)
    have hle_enorm : ∀ y : EuclideanSpace ℝ (Fin m), ‖‖x - y‖ ^ s‖ₑ ≤ ‖x - y‖ₑ ^ s := fun y ↦ by
      by_cases hxy : x = y
      · subst hxy
        rw [sub_self, norm_zero, eNorm_zero]
        rcases eq_or_ne s 0 with rfl | hs0
        · simp
        · simp [Real.zero_rpow hs0]
      · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
          ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm]
    calc ∫⁻ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖‖x - y‖ ^ s‖ₑ
      _ ≤ ∫⁻ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖x - y‖ₑ ^ s :=
        lintegral_mono hle_enorm
      _ ≤ ∫⁻ y in Metric.closedBall x D, ‖x - y‖ₑ ^ s := lintegral_mono_set hΩ_cb
      _ = ENNReal.ofReal C := TauCeti.setLIntegral_closedBall_enorm_sub_rpow hm' hD x
  have houter : ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
      ∫⁻ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖‖x - y‖ ^ s‖ₑ ≤
      ENNReal.ofReal C * volume (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
    calc ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
        ∫⁻ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖‖x - y‖ ^ s‖ₑ
      _ ≤ ∫⁻ _ in (Ω : Set (EuclideanSpace ℝ (Fin m))), ENNReal.ofReal C := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact hinner x hx
      _ = ENNReal.ofReal C * volume (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
        rw [setLIntegral_const]
  exact houter.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmeas_lt)

private lemma aestronglyMeasurable_gradY_prod {m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G) :
    AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ∇ (G p.1) p.2)
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) := by
  have := nontrivial_euclideanSpace_of_pos_dp hm
  let W : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    {p | p.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧
      p.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2}
  let diag : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    {p | p.1 = p.2}
  have hW_eq : W = ((Ω : Set (EuclideanSpace ℝ (Fin m))) ×ˢ
      (Ω : Set (EuclideanSpace ℝ (Fin m)))) \ diag := by
    ext ⟨x, y⟩; simp [W, diag, and_assoc]
  have hW_open : IsOpen W := by
    rw [hW_eq]
    exact (Ω.isOpen.prod Ω.isOpen).sdiff isClosed_diagonal
  have haeW : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ∇ (G p.1) p.2)
      ((volume.prod volume).restrict W) :=
    hG.continuousOn_gradY.aestronglyMeasurable hW_open.measurableSet
  have hdiag_vol : (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) diag = 0 := by
    rw [Measure.prod_apply (show MeasurableSet diag from isClosed_diagonal.measurableSet)]
    have hpre : ∀ x : EuclideanSpace ℝ (Fin m), Prod.mk x ⁻¹' diag = {x} := fun x ↦ by
      ext y; simp [diag, eq_comm]
    simp_rw [hpre, measure_singleton]
    simp
  have hres_eq : (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin m)))).restrict W =
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
    rw [Measure.prod_restrict, hW_eq]
    exact restrict_sdiff_null_eq_dp _ _ diag hdiag_vol
  rwa [← hres_eq]

private lemma ae_off_diagonal_prod {m : ℕ} (hm : 1 ≤ m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)
      ∂((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))),
      p.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧
        p.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2 := by
  have := nontrivial_euclideanSpace_of_pos_dp hm
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  let diag : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) := {p | p.1 = p.2}
  have hdiag_vol : (ν.prod ν) diag = 0 := by
    have hdiag_v : (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) diag = 0 := by
      rw [Measure.prod_apply (show MeasurableSet diag from isClosed_diagonal.measurableSet)]
      have hpre : ∀ x : EuclideanSpace ℝ (Fin m), Prod.mk x ⁻¹' diag = {x} := fun x ↦ by
        ext y; simp [diag, eq_comm]
      simp_rw [hpre, measure_singleton]
      simp
    exact le_antisymm
      ((Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self diag).trans_eq hdiag_v)
      (by positivity)
  have hmem : ∀ᵐ p ∂(ν.prod ν), p.1 ∈ (Ω : Set _) ∧ p.2 ∈ (Ω : Set _) := by
    have hpr : ν.prod ν = (volume.prod volume).restrict ((Ω : Set _) ×ˢ (Ω : Set _)) := by
      simp [ν, Measure.prod_restrict]
    rw [hpr]
    filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.prod Ω.isOpen.measurableSet)] with p hp
    exact hp
  have hne : ∀ᵐ p ∂(ν.prod ν), p.1 ≠ p.2 := compl_mem_ae_iff.mpr hdiag_vol
  filter_upwards [hmem, hne] with p ⟨hp1, hp2⟩ hne using ⟨hp1, hp2, hne⟩

private lemma integrable_kernel_mul_prod {m : ℕ} (hm : 3 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDirichletGreenKernel Ω a K₁ K₂ G)
    {g₁ g₂ : EuclideanSpace ℝ (Fin m) → ℝ} {B₁ B₂ : ℝ}
    (hg₁ : AEStronglyMeasurable g₁ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hg₂ : AEStronglyMeasurable g₂ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hB₁ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖g₁ x‖ ≤ B₁)
    (hB₂ : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖g₂ y‖ ≤ B₂) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        g₁ p.1 * (g₂ p.2 * G p.1 p.2))
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hfin : IsFiniteMeasure ν := ⟨by simpa [ν] using hΩ_bdd.measure_lt_top⟩
  have hm' : -(m : ℝ) < 2 - (m : ℝ) := by linarith
  have hdom : Integrable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        (|B₁| * |B₂| * K₁) * ‖p.1 - p.2‖ ^ (2 - (m : ℝ))) (ν.prod ν) :=
    (integrableOn_norm_sub_rpow_prod (by omega) hΩ_bdd hm').const_mul _
  have haesm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        g₁ p.1 * (g₂ p.2 * G p.1 p.2)) (ν.prod ν) :=
    hg₁.comp_fst.mul (hg₂.comp_snd.mul hG.measurable.aestronglyMeasurable)
  refine hdom.mono' haesm ?_
  filter_upwards [ae_off_diagonal_prod (by omega) Ω] with p ⟨hp1, hp2, hne⟩
  have hGnn := hG.nonneg hp1 hp2 hne
  have hGub := hG.upper hp1 hp2 hne
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg hGnn]
  have hb1 : |g₁ p.1| ≤ |B₁| := by
    simpa [Real.norm_eq_abs] using (hB₁ p.1 hp1).trans (le_abs_self _)
  have hb2 : |g₂ p.2| ≤ |B₂| := by
    simpa [Real.norm_eq_abs] using (hB₂ p.2 hp2).trans (le_abs_self _)
  calc |g₁ p.1| * (|g₂ p.2| * G p.1 p.2)
    _ ≤ |B₁| * (|B₂| * (K₁ * ‖p.1 - p.2‖ ^ (2 - (m : ℝ)))) :=
      mul_le_mul hb1 (mul_le_mul hb2 hGub hGnn (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) hGnn) (abs_nonneg _)
    _ = (|B₁| * |B₂| * K₁) * ‖p.1 - p.2‖ ^ (2 - (m : ℝ)) := by ring

private def divergenceForcing {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (F_lp : Lp (EuclideanSpace ℝ (Fin m)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    StrongDual ℝ (W1p0 volume Ω 2) :=
  (innerSL ℝ F_lp).comp
    ((W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).comp
      (w1p0Submodule volume Ω 2).toSubmodule.subtypeL)

private lemma divergenceForcing_apply {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (F_lp : Lp (EuclideanSpace ℝ (Fin m)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (w : W1p0 volume Ω 2) :
    divergenceForcing F_lp w = ⟪F_lp, W1p.gradient (w : W1p volume Ω 2)⟫_ℝ := by
  rw [divergenceForcing, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Submodule.subtypeL_apply]

private lemma divergenceForcing_toLp_apply {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hF : MemLp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (w : W1p0 volume Ω 2) :
    divergenceForcing (hF.toLp F) w =
      ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))),
        ⟪F y, W1p.gradient (w : W1p volume Ω 2) y⟫_ℝ := by
  rw [divergenceForcing_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with y hy
  rw [hy]

private lemma existsUnique_w1p0_divergence_solution_succ
    {k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (k + 1)))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (k + 1)))))
    {a : EuclideanSpace ℝ (Fin (k + 1)) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    {lam Lam : ℝ}
    (ha_ell : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (k + 1)))) a lam Lam)
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (k + 1))))))
    {F : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))} {M : ℝ}
    (hF_meas : AEStronglyMeasurable F
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (k + 1))))))
    (hF_bd : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin (k + 1)))), ‖F y‖ ≤ M) :
    ∃! u : W1p0 volume Ω 2,
      ∀ w : W1p0 volume Ω 2,
        energyFormH1 a 0 0 (u : W1p volume Ω 2) (w : W1p volume Ω 2) =
          ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin (k + 1)))),
            ⟪F y, W1p.gradient (w : W1p volume Ω 2) y⟫_ℝ := by
  let R := Classical.choose (hΩ_bdd.subset_ball 0)
  have hΩ_ball : (Ω : Set (EuclideanSpace ℝ (Fin (k + 1)))) ⊆ Metric.ball 0 R :=
    Classical.choose_spec (hΩ_bdd.subset_ball 0)
  have hF_memLp := memLp_two_of_bdd_on_bounded hΩ_bdd hF_meas hF_bd
  have hcoeff := memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0)
    (beta := 0) (gamma := 0) ha_ell.upper_nonneg ha_meas
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ ha_ell.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hcoer := ha_ell.isCoercive_energyFormH1L0_of_subset_ball (b := 0) (c := 0)
    (beta := 0) (gamma := 0) ha_meas aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hΩ_ball
    (by simpa using ha_ell.pos) hcoeff
  have hℓ := fun w ↦ divergenceForcing_toLp_apply hF_memLp w
  simpa only [energyFormH1L0_apply, hℓ] using
    hcoer.existsUnique_forall_eq (divergenceForcing (hF_memLp.toLp F))

private lemma existsUnique_w1p0_divergence_solution :
    ∀ {m : ℕ}, 3 ≤ m →
    ∀ {Ω : Opens (EuclideanSpace ℝ (Fin m))},
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))) →
    ∀ {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {lam Lam : ℝ},
      UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin m))) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) →
    ∀ {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {M : ℝ},
      AEStronglyMeasurable F (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) →
      (∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖F y‖ ≤ M) →
    ∃! u : W1p0 volume Ω 2,
      ∀ w : W1p0 volume Ω 2,
        energyFormH1 a 0 0 (u : W1p volume Ω 2) (w : W1p volume Ω 2) =
          ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))),
            ⟪F y, W1p.gradient (w : W1p volume Ω 2) y⟫_ℝ := by
  intro m hm
  cases m with
  | zero => omega
  | succ k =>
    intro Ω hΩ_bdd a lam Lam ha_ell ha_meas F M hF_meas hF_bd
    exact existsUnique_w1p0_divergence_solution_succ hΩ_bdd ha_ell ha_meas hF_meas hF_bd

private lemma divergencePotential_ae_eq_w1p0
    {m : ℕ} (hm : 3 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (ha_symm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), (a x).IsSymm)
    {K₁ K₂ C₁ C₂ : ℝ} {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    (hG_symm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), G x y = G y x)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {M : ℝ} (hM : 0 ≤ M)
    (hF_meas : AEStronglyMeasurable F (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hF_bd : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖F y‖ ≤ M)
    {u : W1p0 volume Ω 2}
    (hu_eq : ∀ w : W1p0 volume Ω 2,
      energyFormH1 a 0 0 (u : W1p volume Ω 2) (w : W1p volume Ω 2) =
        ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ⟪F y, W1p.gradient (w : W1p volume Ω 2) y⟫_ℝ) :
    W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), ⟪F y, ∇ (G x) y⟫_ℝ := by
  classical
  have := nontrivial_euclideanSpace_of_pos_dp (by omega : 1 ≤ m)
  let E := EuclideanSpace ℝ (Fin m)
  let ν : Measure E := volume.restrict (Ω : Set E)
  have hfin : IsFiniteMeasure ν := ⟨by simpa [ν] using hΩ_bdd.measure_lt_top⟩
  let v : E → ℝ := fun x ↦ ∫ y in (Ω : Set E), ⟪F y, ∇ (G x) y⟫_ℝ
  have hgrad_prod := aestronglyMeasurable_gradY_prod (by omega : 1 ≤ m) hG
  have hae_off := ae_off_diagonal_prod (by omega : 1 ≤ m) Ω
  have hint_prod_v : Integrable (fun p : E × E ↦ ⟪F p.2, ∇ (G p.1) p.2⟫_ℝ) (ν.prod ν) := by
    have hm1 : -(m : ℝ) < 1 - (m : ℝ) := by linarith
    refine ((integrableOn_norm_sub_rpow_prod (by omega) hΩ_bdd hm1).const_mul (M * C₁)).mono'
      (hF_meas.comp_snd.inner hgrad_prod) ?_
    filter_upwards [hae_off] with p ⟨hp1, hp2, hne⟩
    rw [Real.norm_eq_abs]
    calc |⟪F p.2, ∇ (G p.1) p.2⟫_ℝ|
      _ ≤ ‖F p.2‖ * ‖∇ (G p.1) p.2‖ := abs_real_inner_le_norm _ _
      _ ≤ M * (C₁ * ‖p.1 - p.2‖ ^ (1 - (m : ℝ))) :=
        mul_le_mul (hF_bd p.2 hp2) (hG.norm_grad_right_le hp1 hp2 hne) (norm_nonneg _) hM
      _ = (M * C₁) * ‖p.1 - p.2‖ ^ (1 - (m : ℝ)) := by ring
  have hv_int : Integrable v ν := hint_prod_v.integral_prod_left
  have key : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set E) →
      ∫ x, φ x • (W1p.value (u : W1p volume Ω 2) x - v x) = 0 := by
    intro φ hφ_cd hφ_cpt hφ_sub
    let ψ : 𝓓(Ω, ℝ) := ⟨φ, hφ_cd, hφ_cpt, hφ_sub⟩
    obtain ⟨Bψ, hBψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuousOn ψ.continuous.continuousOn
    let Bψ' : ℝ := max Bψ 0
    have hψ_bdd : ∀ x : E, ‖(ψ : E → ℝ) x‖ ≤ Bψ' := fun x ↦ by
      by_cases hx : x ∈ tsupport (ψ : E → ℝ)
      · exact (hBψ x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
        exact le_max_right _ _
    obtain ⟨w_ψ, hw_sol, hw_val⟩ := hG.toDirichlet.exists_weakSolutionDirichlet ψ
    have hint_ψv : Integrable (fun p : E × E ↦ (ψ : E → ℝ) p.1 * ⟪F p.2, ∇ (G p.1) p.2⟫_ℝ)
        (ν.prod ν) := by
      have hm1 : -(m : ℝ) < 1 - (m : ℝ) := by linarith
      refine ((integrableOn_norm_sub_rpow_prod (by omega) hΩ_bdd hm1).const_mul
          (Bψ' * M * C₁)).mono'
        ((ψ.continuous.aestronglyMeasurable.comp_fst).mul
          (hF_meas.comp_snd.inner hgrad_prod)) ?_
      filter_upwards [hae_off] with p ⟨hp1, hp2, hne⟩
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hBψ'_nn : 0 ≤ Bψ' := le_max_right _ _
      calc |(ψ : E → ℝ) p.1| * |⟪F p.2, ∇ (G p.1) p.2⟫_ℝ|
        _ ≤ Bψ' * (‖F p.2‖ * ‖∇ (G p.1) p.2‖) :=
          mul_le_mul (hψ_bdd p.1) (abs_real_inner_le_norm _ _) (abs_nonneg _) hBψ'_nn
        _ ≤ Bψ' * (M * (C₁ * ‖p.1 - p.2‖ ^ (1 - (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hF_bd p.2 hp2) (hG.norm_grad_right_le hp1 hp2 hne)
              (norm_nonneg _) hM) hBψ'_nn
        _ = (Bψ' * M * C₁) * ‖p.1 - p.2‖ ^ (1 - (m : ℝ)) := by ring
    let g_star : E → E := fun y ↦ ∫ x in (Ω : Set E), (ψ : E → ℝ) x • ∇ (G x) y
    have hint_ψgrad : Integrable (fun p : E × E ↦ (ψ : E → ℝ) p.1 • ∇ (G p.1) p.2)
        (ν.prod ν) := by
      have hm1 : -(m : ℝ) < 1 - (m : ℝ) := by linarith
      refine ((integrableOn_norm_sub_rpow_prod (by omega) hΩ_bdd hm1).const_mul
          (Bψ' * C₁)).mono'
        ((ψ.continuous.aestronglyMeasurable.comp_fst).smul hgrad_prod) ?_
      filter_upwards [hae_off] with p ⟨hp1, hp2, hne⟩
      rw [norm_smul, Real.norm_eq_abs]
      have hBψ'_nn : 0 ≤ Bψ' := le_max_right _ _
      calc |(ψ : E → ℝ) p.1| * ‖∇ (G p.1) p.2‖
        _ ≤ Bψ' * (C₁ * ‖p.1 - p.2‖ ^ (1 - (m : ℝ))) :=
          mul_le_mul (hψ_bdd p.1) (hG.norm_grad_right_le hp1 hp2 hne) (norm_nonneg _) hBψ'_nn
        _ = (Bψ' * C₁) * ‖p.1 - p.2‖ ^ (1 - (m : ℝ)) := by ring
    have hg_star_int : Integrable g_star ν := hint_ψgrad.integral_prod_right
    let w_star : E → ℝ := fun y ↦ ∫ x in (Ω : Set E), (ψ : E → ℝ) x * G x y
    have hw_star_weak : HasWeakFDerivOn volume Ω w_star (fun y ↦ innerSL ℝ (g_star y)) := by
      rw [hasWeakFDerivOn_iff]
      intro e
      have hint_w_star : Integrable w_star ν := by
        have hp := integrable_kernel_mul_prod hm hΩ_bdd hG.toDirichlet (g₂ := fun _ ↦ (1 : ℝ))
          (B₂ := (1 : ℝ)) ψ.continuous.aestronglyMeasurable aestronglyMeasurable_const
          (fun x _ ↦ hψ_bdd x) (fun _ _ ↦ by simp)
        simpa [w_star, one_mul] using hp.integral_prod_right
      have hw_star_loc : LocallyIntegrableOn w_star (Ω : Set E) volume := fun _ _ ↦
        ⟨(Ω : Set E), self_mem_nhdsWithin, hint_w_star⟩
      have he_int : Integrable (fun y ↦ innerSL ℝ (g_star y) e) ν :=
        (hg_star_int.inner_const e).congr (ae_of_all _ fun y ↦ by simp [real_inner_comm])
      have he_loc : LocallyIntegrableOn (fun y ↦ innerSL ℝ (g_star y) e) (Ω : Set E) volume :=
        fun _ _ ↦ ⟨(Ω : Set E), self_mem_nhdsWithin, he_int⟩
      refine (hasWeakLineDerivOn_iff hw_star_loc he_loc).mpr fun η hη hηc hηs ↦ ?_
      let η_tf : 𝓓(Ω, ℝ) := ⟨η, hη, hηc, hηs⟩
      obtain ⟨Bη0, hBη0⟩ := hηc.exists_bound_of_continuousOn hη.continuous.continuousOn
      let Bη0' : ℝ := max Bη0 0
      have hη_bdd : ∀ y : E, ‖η y‖ ≤ Bη0' := fun y ↦ by
        by_cases hy : y ∈ tsupport η
        · exact (hBη0 y hy).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
          exact le_max_right _ _
      let Dη : E → ℝ := fun y ↦ lineDeriv ℝ η y e
      have hDη_cont : Continuous Dη := by
        have heq : Dη = fun y ↦ fderiv ℝ η y e :=
          funext fun y ↦ (hη.differentiable (by simp) y).lineDeriv_eq_fderiv
        rw [heq]
        exact (hη.continuous_fderiv (by simp)).clm_apply continuous_const
      have hDη_cpt : HasCompactSupport Dη := by
        have heq : Dη = fun y ↦ fderiv ℝ η y e :=
          funext fun y ↦ (hη.differentiable (by simp) y).lineDeriv_eq_fderiv
        rw [heq]
        exact (hηc.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] ℝ ↦ T e) (zero_apply e)
      obtain ⟨Bη, hBη⟩ := hDη_cpt.exists_bound_of_continuousOn hDη_cont.continuousOn
      let Bη' : ℝ := max Bη 0
      have hDη_bdd : ∀ y : E, ‖Dη y‖ ≤ Bη' := fun y ↦ by
        by_cases hy : y ∈ tsupport Dη
        · exact (hBη y hy).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
          exact le_max_right _ _
      have hint1 : Integrable (fun p : E × E ↦ (ψ : E → ℝ) p.1 * (Dη p.2 * G p.1 p.2))
          (ν.prod ν) :=
        integrable_kernel_mul_prod hm hΩ_bdd hG.toDirichlet ψ.continuous.aestronglyMeasurable
          hDη_cont.aestronglyMeasurable (fun x _ ↦ hψ_bdd x) (fun y _ ↦ hDη_bdd y)
      have hint2 : Integrable
          (fun p : E × E ↦ (ψ : E → ℝ) p.1 * (η p.2 * ⟪∇ (G p.1) p.2, e⟫_ℝ))
          (ν.prod ν) := by
        have hm1 : -(m : ℝ) < 1 - (m : ℝ) := by linarith
        refine ((integrableOn_norm_sub_rpow_prod (by omega) hΩ_bdd hm1).const_mul
            (Bψ' * Bη0' * ‖e‖ * C₁)).mono'
          ((ψ.continuous.aestronglyMeasurable.comp_fst).mul
            ((hη.continuous.aestronglyMeasurable.comp_snd).mul
              (hgrad_prod.inner aestronglyMeasurable_const))) ?_
        filter_upwards [hae_off] with p ⟨hp1, hp2, hne⟩
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hBψ'_nn : 0 ≤ Bψ' := le_max_right _ _
        have hBη0'_nn : 0 ≤ Bη0' := le_max_right _ _
        calc |(ψ : E → ℝ) p.1| * (|η p.2| * |⟪∇ (G p.1) p.2, e⟫_ℝ|)
          _ ≤ Bψ' * (Bη0' * (‖∇ (G p.1) p.2‖ * ‖e‖)) :=
            mul_le_mul (hψ_bdd p.1)
              (mul_le_mul (hη_bdd p.2) ((abs_real_inner_le_norm _ _).trans (by rw [mul_comm]))
                (abs_nonneg _) hBη0'_nn)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hBψ'_nn
          _ ≤ Bψ' * (Bη0' * ((C₁ * ‖p.1 - p.2‖ ^ (1 - (m : ℝ))) * ‖e‖)) := by
            gcongr; exact hG.norm_grad_right_le hp1 hp2 hne
          _ = (Bψ' * Bη0' * ‖e‖ * C₁) * ‖p.1 - p.2‖ ^ (1 - (m : ℝ)) := by ring
      have hlhs_eq : ∫ y, Dη y • w_star y =
          ∫ y in (Ω : Set E), ∫ x in (Ω : Set E), (ψ : E → ℝ) x * (Dη y * G x y) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E)) fun y hy ↦ by
          have hnot : y ∉ tsupport η := fun hmem ↦ hy (hηs hmem)
          have hfd0 : fderiv ℝ η y = 0 := fderiv_of_notMem_tsupport ℝ hnot
          have hD0 : Dη y = 0 := by
            dsimp [Dη]
            rw [(hη.differentiable (by simp) y).lineDeriv_eq_fderiv, hfd0, zero_apply]
          rw [hD0, zero_smul]]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp [w_star]
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      have hswap1 := (integral_integral_swap (f := fun x y ↦ (ψ : E → ℝ) x * (Dη y * G x y))
        hint1).symm
      have hinner_ibp : ∀ x ∈ (Ω : Set E),
          ∫ y in (Ω : Set E), Dη y * G x y =
            -∫ y in (Ω : Set E), η y * ⟪∇ (G x) y, e⟫_ℝ := fun x hx ↦ by
        have hibp := ((hG.hasWeakFDerivOn_gradient (by omega) hx).hasWeakLineDerivOn
          e).integral_lineDeriv_smul_eq_neg_integral_smul η_tf
        have h_lhs_s : ∫ y, lineDeriv ℝ (η_tf : E → ℝ) y e • G x y =
            ∫ y in (Ω : Set E), lineDeriv ℝ (η_tf : E → ℝ) y e • G x y := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
          have hnot : y ∉ tsupport η := fun hmem ↦ hy (hηs hmem)
          have hfd0 : fderiv ℝ η y = 0 := fderiv_of_notMem_tsupport ℝ hnot
          have hD0 : lineDeriv ℝ (η_tf : E → ℝ) y e = 0 := by
            change lineDeriv ℝ η y e = 0
            rw [(hη.differentiable (by simp) y).lineDeriv_eq_fderiv, hfd0, zero_apply]
          rw [hD0, zero_smul]
        have h_rhs_s : ∫ y, (η_tf : E → ℝ) y • innerSL ℝ (∇ (G x) y) e =
            ∫ y in (Ω : Set E), (η_tf : E → ℝ) y • innerSL ℝ (∇ (G x) y) e := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
          have h0 : (η_tf : E → ℝ) y = 0 := η_tf.zero_on_compl hy
          rw [h0, zero_smul]
        rw [h_lhs_s, h_rhs_s] at hibp
        simpa [Dη, η_tf, smul_eq_mul, innerSL_apply_apply] using hibp
      have hrhs_eq : -∫ y, η y • innerSL ℝ (g_star y) e =
          -∫ x in (Ω : Set E), (ψ : E → ℝ) x *
            ∫ y in (Ω : Set E), η y * ⟪∇ (G x) y, e⟫_ℝ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E)) fun y hy ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hηs hm), zero_smul]]
        have hswap2 := integral_integral_swap
          (f := fun x y ↦ (ψ : E → ℝ) x * (η y * ⟪∇ (G x) y, e⟫_ℝ)) hint2
        congr 1
        have hrhs_in : ∫ x in (Ω : Set E), (ψ : E → ℝ) x *
            ∫ y in (Ω : Set E), η y * ⟪∇ (G x) y, e⟫_ℝ =
            ∫ x, ∫ y, (ψ : E → ℝ) x * (η y * ⟪∇ (G x) y, e⟫_ℝ) ∂ν ∂ν :=
          integral_congr_ae (ae_of_all _ fun x ↦ (integral_const_mul _ _).symm)
        rw [hrhs_in, hswap2]
        refine integral_congr_ae ?_
        filter_upwards [hint_ψgrad.prod_left_ae] with y hy
        simp only [smul_eq_mul, innerSL_apply_apply]
        have hinner_y : ⟪g_star y, e⟫_ℝ =
            ∫ x in (Ω : Set E), (ψ : E → ℝ) x * ⟪∇ (G x) y, e⟫_ℝ := by
          dsimp [g_star]
          rw [real_inner_comm, ← integral_inner hy e]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [real_inner_smul_right, real_inner_comm]
        rw [hinner_y, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      rw [hlhs_eq, hswap1, hrhs_eq, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      simp_rw [integral_const_mul]
      rw [show ∫ y, Dη y * G x y ∂ν = ∫ y in (Ω : Set E), Dη y * G x y from rfl,
        hinner_ibp x hx, mul_neg]
    have hw_val' : W1p.value (w_ψ : W1p volume Ω 2) =ᵐ[ν] w_star := by
      refine hw_val.trans ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
      dsimp [w_star]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [hG_symm y hy x hx, mul_comm]
    have hw_grad_eq : W1p.gradient (w_ψ : W1p volume Ω 2) =ᵐ[ν] g_star := by
      have hae := ((W1p.hasWeakFDerivOn (w_ψ : W1p volume Ω 2)).congr_ae hw_val').ae_eq
        hw_star_weak
      filter_upwards [hae] with y hy
      exact (InnerProductSpace.toDual ℝ E).injective (by
        ext e
        have h := DFunLike.congr_fun hy e
        simpa [InnerProductSpace.toDual_apply_apply] using h)
    have hint_lhs : ∫ x in (Ω : Set E), (ψ : E → ℝ) x * v x =
        ∫ y in (Ω : Set E), ⟪F y, W1p.gradient (w_ψ : W1p volume Ω 2) y⟫_ℝ := by
      calc ∫ x in (Ω : Set E), (ψ : E → ℝ) x * v x
        _ = ∫ x in (Ω : Set E),
            ∫ y in (Ω : Set E), (ψ : E → ℝ) x * ⟪F y, ∇ (G x) y⟫_ℝ := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp [v]; rw [← integral_const_mul]
        _ = ∫ y in (Ω : Set E),
            ∫ x in (Ω : Set E), (ψ : E → ℝ) x * ⟪F y, ∇ (G x) y⟫_ℝ :=
          integral_integral_swap (f := fun x y ↦ (ψ : E → ℝ) x * ⟪F y, ∇ (G x) y⟫_ℝ) hint_ψv
        _ = ∫ y in (Ω : Set E), ⟪F y, g_star y⟫_ℝ := by
          refine integral_congr_ae ?_
          filter_upwards [hint_ψgrad.prod_left_ae] with y hy
          dsimp [g_star]
          rw [← integral_inner hy (F y)]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [real_inner_smul_right]
        _ = ∫ y in (Ω : Set E), ⟪F y, W1p.gradient (w_ψ : W1p volume Ω 2) y⟫_ℝ := by
          refine integral_congr_ae ?_
          filter_upwards [hw_grad_eq] with y hy
          rw [hy]
    have hsymm_form : energyFormH1 a 0 0 (u : W1p volume Ω 2) (w_ψ : W1p volume Ω 2) =
        energyFormH1 a 0 0 (w_ψ : W1p volume Ω 2) (u : W1p volume Ω 2) :=
      energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := Ω) (a := a)
        (by filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
            exact ha_symm x hx) _ _
    have hw_sol_u := hw_sol.energyFormH1_eq_dirichletForcing u
    rw [dirichletForcing_apply_eq_setIntegral] at hw_sol_u
    have hint_rhs : ∫ x in (Ω : Set E), (ψ : E → ℝ) x * W1p.value (u : W1p volume Ω 2) x =
        ∫ y in (Ω : Set E), ⟪F y, W1p.gradient (w_ψ : W1p volume Ω 2) y⟫_ℝ := by
      calc ∫ x in (Ω : Set E), (ψ : E → ℝ) x * W1p.value (u : W1p volume Ω 2) x
        _ = ∫ x in (Ω : Set E), testFunctionLp 2 ψ x * W1p.value (u : W1p volume Ω 2) x := by
          refine integral_congr_ae ?_
          filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ] with x hx
          rw [hx]
        _ = energyFormH1 a 0 0 (w_ψ : W1p volume Ω 2) (u : W1p volume Ω 2) := hw_sol_u.symm
        _ = energyFormH1 a 0 0 (u : W1p volume Ω 2) (w_ψ : W1p volume Ω 2) := hsymm_form.symm
        _ = ∫ y in (Ω : Set E), ⟪F y, W1p.gradient (w_ψ : W1p volume Ω 2) y⟫_ℝ := hu_eq w_ψ
    have hdiff_int : ∫ x in (Ω : Set E),
        (ψ : E → ℝ) x * (W1p.value (u : W1p volume Ω 2) x - v x) = 0 := by
      have hi1 : Integrable (fun x ↦ (ψ : E → ℝ) x * W1p.value (u : W1p volume Ω 2) x) ν :=
        ((Lp.memLp (W1p.value (u : W1p volume Ω 2))).integrable (by norm_num)).bdd_mul
          ψ.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ hψ_bdd x)
      have hi2 : Integrable (fun x ↦ (ψ : E → ℝ) x * v x) ν :=
        hv_int.bdd_mul ψ.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ hψ_bdd x)
      have hsub : (fun x ↦ (ψ : E → ℝ) x * (W1p.value (u : W1p volume Ω 2) x - v x)) =
          fun x ↦ (ψ : E → ℝ) x * W1p.value (u : W1p volume Ω 2) x -
            (ψ : E → ℝ) x * v x := by ext x; simp [mul_sub]
      rw [hsub, integral_sub hi1 hi2, hint_rhs, hint_lhs, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E)) fun x hx ↦ by
      have h0 : φ x = 0 := ψ.zero_on_compl hx
      rw [h0, zero_smul]]
    simpa [ψ, smul_eq_mul] using hdiff_int
  have hint_diff : Integrable (fun x ↦ W1p.value (u : W1p volume Ω 2) x - v x) ν :=
    ((Lp.memLp (W1p.value (u : W1p volume Ω 2))).integrable (by norm_num)).sub hv_int
  have hloc_diff : LocallyIntegrableOn (fun x ↦ W1p.value (u : W1p volume Ω 2) x - v x)
      (Ω : Set E) volume := fun _ _ ↦ ⟨(Ω : Set E), self_mem_nhdsWithin, hint_diff⟩
  have hae_zero := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_diff key
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, ae_restrict_of_ae hae_zero]
    with x hxΩ hx0
  exact sub_eq_zero.mp (hx0 hxΩ)

private lemma aestronglyMeasurable_mixedDeriv_sdiff {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hF_meas : AEStronglyMeasurable F (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {x : EuclideanSpace ℝ (Fin m)} (hxU : x ∈ U) :
    AEStronglyMeasurable
      (fun y ↦ (innerSL ℝ (F y)).comp (fderiv ℝ (fun z ↦ ∇ (G z) y) x))
      (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ U)) := by
  have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) := hUΩ hxU
  have hcont_y : ContinuousOn (fun y ↦ fderiv ℝ (fun z ↦ ∇ (G z) y) x)
      ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ U) := by
    refine hG.continuousOn_fderiv_gradY.comp
      (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ?_
    exact ⟨hxΩ, hy.1, fun heq : x = y ↦ hy.2 (heq ▸ hxU)⟩
  have hae_fd : AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z ↦ ∇ (G z) y) x)
      (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ U)) :=
    hcont_y.aestronglyMeasurable (Ω.isOpen.measurableSet.diff hU.measurableSet)
  have hF_μ₀ : AEStronglyMeasurable F
      (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ U)) :=
    hF_meas.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have heq_sum : (fun y ↦ (innerSL ℝ (F y)).comp (fderiv ℝ (fun z ↦ ∇ (G z) y) x)) =
      fun y ↦ ∑ i : Fin m, (F y i) • ((innerSL ℝ (b i)).comp (fderiv ℝ (fun z ↦ ∇ (G z) y) x)) := by
    ext y v
    have hF_exp : F y = ∑ i : Fin m, (F y i) • b i := by
      simpa [b] using (b.sum_repr (F y)).symm
    conv_lhs => rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hF_exp, sum_inner]
    simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_smul_left]
  rw [heq_sum]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  have hcoord : AEStronglyMeasurable (fun y ↦ F y i)
      (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ U)) :=
    (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hF_μ₀
  have hcomp_i : Continuous (fun T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) ↦
      (innerSL ℝ (b i)).comp T) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ℝ)
      (innerSL ℝ (b i))).continuous
  exact hcoord.smul (hcomp_i.comp_aestronglyMeasurable hae_fd)

private lemma ball_contDiffOn_divergencePotential
    {m : ℕ} (hm : 3 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {K₁ K₂ C₁ C₂ : ℝ} {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {M : ℝ} (hM : 0 ≤ M)
    (hF_meas : AEStronglyMeasurable F (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hF_bd : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖F y‖ ≤ M)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hF_zero : ∀ y ∈ U, F y = 0)
    {x₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r) (hB2U : Metric.ball x₀ (2 * r) ⊆ U) :
    let v : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦
      ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), ⟪F y, ∇ (G x) y⟫_ℝ
    ContDiffOn ℝ 1 v (Metric.ball x₀ r) ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ h : EuclideanSpace ℝ (Fin m),
        fderiv ℝ v x h =
          ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))) \ U,
            ⟪F y, fderiv ℝ (fun z ↦ ∇ (G z) y) x h⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin m)
  let v : E → ℝ := fun x ↦ ∫ y in (Ω : Set E), ⟪F y, ∇ (G x) y⟫_ℝ
  have hv_eq_sdiff : ∀ x, v x = ∫ y in (Ω : Set E) \ U, ⟪F y, ∇ (G x) y⟫_ℝ := fun x ↦ by
    dsimp [v]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet Set.sdiff_subset]
    intro y hy
    have hyU : y ∈ U := by
      by_contra hny
      exact hy.2 ⟨hy.1, hny⟩
    rw [hF_zero y hyU, inner_zero_left]
  have hμ₀_fin : IsFiniteMeasure (volume.restrict ((Ω : Set E) \ U)) :=
    ⟨lt_of_le_of_lt (by simpa using measure_mono Set.sdiff_subset) hΩ_bdd.measure_lt_top⟩
  have hBU : Metric.ball x₀ r ⊆ U := (Metric.ball_subset_ball (by linarith)).trans hB2U
  have hdist_r : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ (Ω : Set E) \ U, r ≤ ‖x - y‖ := by
    intro x hx y hy
    have hny : y ∉ Metric.ball x₀ (2 * r) := fun hmem ↦ hy.2 (hB2U hmem)
    rw [Metric.mem_ball, not_lt, dist_comm] at hny
    have hxx0 : dist x x₀ < r := Metric.mem_ball.mp hx
    have htri := dist_triangle x₀ x y
    rw [dist_comm x₀ x] at htri
    rw [← dist_eq_norm]
    linarith
  have hm_diff : MeasurableSet ((Ω : Set E) \ U) := Ω.isOpen.measurableSet.diff hU.measurableSet
  have hF_μ₀ : AEStronglyMeasurable F (volume.restrict ((Ω : Set E) \ U)) :=
    hF_meas.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)
  have hΦ_bound : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ (Ω : Set E) \ U,
      ‖(innerSL ℝ (F y)).comp (fderiv ℝ (fun z ↦ ∇ (G z) y) x)‖ ≤
        M * C₂ * r ^ (-(m : ℝ)) := by
    intro x hx y hy
    have hxΩ : x ∈ (Ω : Set E) := hUΩ (hBU hx)
    have hne : x ≠ y := fun heq ↦ hy.2 (heq ▸ hBU hx)
    have hrpow : ‖x - y‖ ^ (-(m : ℝ)) ≤ r ^ (-(m : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hr (hdist_r x hx y hy) (by linarith)
    have hinner_op : ‖innerSL ℝ (F y)‖ ≤ M :=
      ContinuousLinearMap.opNorm_le_bound _ hM fun w ↦
        (abs_real_inner_le_norm (F y) w).trans (mul_le_mul_of_nonneg_right (hF_bd y hy.1)
          (norm_nonneg w))
    calc ‖(innerSL ℝ (F y)).comp (fderiv ℝ (fun z ↦ ∇ (G z) y) x)‖
      _ ≤ ‖innerSL ℝ (F y)‖ * ‖fderiv ℝ (fun z ↦ ∇ (G z) y) x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (C₂ * ‖x - y‖ ^ (-(m : ℝ))) :=
        mul_le_mul hinner_op (hG.norm_fderiv_gradY_le hxΩ hy.1 hne) (norm_nonneg _) hM
      _ ≤ M * (C₂ * r ^ (-(m : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow hG.C₂_pos.le) hM
      _ = M * C₂ * r ^ (-(m : ℝ)) := by ring
  let F' : E → E → E →L[ℝ] ℝ := fun z y ↦
    (innerSL ℝ (F y)).comp (fderiv ℝ (fun w ↦ ∇ (G w) y) z)
  have hhasFDeriv : ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt v (∫ y in (Ω : Set E) \ U, F' x y) x := by
    intro x hx
    have heq_fun : v = fun z ↦ ∫ y in (Ω : Set E) \ U, ⟪F y, ∇ (G z) y⟫_ℝ :=
      funext hv_eq_sdiff
    rw [heq_fun]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F') (s := Metric.ball x₀ r)
      (Metric.isOpen_ball.mem_nhds hx) ?_ ?_
      (aestronglyMeasurable_mixedDeriv_sdiff hG hF_meas hU hUΩ (hBU hx))
      ?_ (integrable_const (M * C₂ * r ^ (-(m : ℝ)))) ?_
    · filter_upwards [Metric.ball_mem_nhds x hr] with z hz
      have hz_ball : z ∈ Metric.ball x₀ (2 * r) :=
        Metric.mem_ball.mpr (by
          have h1 := Metric.mem_ball.mp hz
          have h2 := Metric.mem_ball.mp hx
          linarith [dist_triangle z x x₀])
      have hcont_g : ContinuousOn (fun y ↦ ∇ (G z) y) ((Ω : Set E) \ U) := by
        refine hG.continuousOn_gradY.comp
          (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ?_
        exact ⟨hUΩ (hB2U hz_ball), hy.1, fun heq : z = y ↦ hy.2 (heq ▸ hB2U hz_ball)⟩
      exact hF_μ₀.inner (hcont_g.aestronglyMeasurable hm_diff)
    · have hcont_g : ContinuousOn (fun y ↦ ∇ (G x) y) ((Ω : Set E) \ U) := by
        refine hG.continuousOn_gradY.comp
          (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ?_
        exact ⟨hUΩ (hBU hx), hy.1, fun heq : x = y ↦ hy.2 (heq ▸ hBU hx)⟩
      refine (integrable_const (M * C₁ * r ^ (1 - (m : ℝ)))).mono'
        (hF_μ₀.inner (hcont_g.aestronglyMeasurable hm_diff)) ?_
      filter_upwards [ae_restrict_mem hm_diff] with y hy
      have hne : x ≠ y := fun heq ↦ hy.2 (heq ▸ hBU hx)
      have hrpow : ‖x - y‖ ^ (1 - (m : ℝ)) ≤ r ^ (1 - (m : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hr (hdist_r x hx y hy) (by
          have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith)
      rw [Real.norm_eq_abs]
      calc |⟪F y, ∇ (G x) y⟫_ℝ|
        _ ≤ ‖F y‖ * ‖∇ (G x) y‖ := abs_real_inner_le_norm _ _
        _ ≤ M * (C₁ * ‖x - y‖ ^ (1 - (m : ℝ))) :=
          mul_le_mul (hF_bd y hy.1) (hG.norm_grad_right_le (hUΩ (hBU hx)) hy.1 hne)
            (norm_nonneg _) hM
        _ ≤ M * (C₁ * r ^ (1 - (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow hG.C₁_pos.le) hM
        _ = M * C₁ * r ^ (1 - (m : ℝ)) := by ring
    · filter_upwards [ae_restrict_mem hm_diff] with y hy z hz
      exact hΦ_bound z hz y hy
    · filter_upwards [ae_restrict_mem hm_diff] with y hy z hz
      have hz_mem : z ∈ (Ω : Set E) \ {y} :=
        ⟨hUΩ (hBU hz), fun heq ↦ hy.2 (heq ▸ hBU hz)⟩
      have hdiff_grad : DifferentiableAt ℝ (fun w ↦ ∇ (G w) y) z :=
        ((hG.contDiffOn_gradY_left hy.1).differentiableOn one_ne_zero z hz_mem).differentiableAt
          ((Ω.isOpen.sdiff isClosed_singleton).mem_nhds hz_mem)
      exact (innerSL ℝ (F y)).hasFDerivAt.comp z hdiff_grad.hasFDerivAt
  have hfd_eq : ∀ x ∈ Metric.ball x₀ r,
      fderiv ℝ v x = ∫ y in (Ω : Set E) \ U, F' x y := fun x hx ↦
    (hhasFDeriv x hx).fderiv
  have hcont_fd : ContinuousOn (fderiv ℝ v) (Metric.ball x₀ r) := by
    refine (continuousOn_of_dominated (bound := fun _ ↦ M * C₂ * r ^ (-(m : ℝ)))
      (fun x hx ↦ aestronglyMeasurable_mixedDeriv_sdiff hG hF_meas hU hUΩ (hBU hx))
      ?_ (integrable_const _) ?_).congr fun x hx ↦ hfd_eq x hx
    · intro x hx
      filter_upwards [ae_restrict_mem hm_diff] with y hy
      exact hΦ_bound x hx y hy
    · filter_upwards [ae_restrict_mem hm_diff] with y hy
      intro x hx
      have hfd_cont : ContinuousOn (fun z ↦ fderiv ℝ (fun w ↦ ∇ (G w) y) z)
          (Metric.ball x₀ r) :=
        hG.continuousOn_fderiv_gradY.comp
          (continuous_id.prodMk continuous_const).continuousOn fun z hz ↦
            ⟨hUΩ (hBU hz), hy.1, fun heq : z = y ↦ hy.2 (heq ▸ hBU hz)⟩
      exact (((ContinuousLinearMap.compL ℝ E E ℝ) (innerSL ℝ (F y))).continuous.comp_continuousOn
        hfd_cont) x hx
  have hv_cd_ball : ContDiffOn ℝ 1 v (Metric.ball x₀ r) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    exact ⟨fun x hx ↦ (hhasFDeriv x hx).differentiableAt.differentiableWithinAt,
      fun htop ↦ by simp at htop, contDiffOn_zero.mpr hcont_fd⟩
  refine ⟨hv_cd_ball, ?_⟩
  intro x hx h
  rw [hfd_eq x hx]
  have hint_Φ : Integrable (fun y ↦ F' x y) (volume.restrict ((Ω : Set E) \ U)) := by
    refine (integrable_const (M * C₂ * r ^ (-(m : ℝ)))).mono'
      (aestronglyMeasurable_mixedDeriv_sdiff hG hF_meas hU hUΩ (hBU hx)) ?_
    filter_upwards [ae_restrict_mem hm_diff] with y hy
    exact hΦ_bound x hx y hy
  rw [ContinuousLinearMap.integral_apply hint_Φ h]
  rfl

private lemma divergencePotential_contDiffOn_and_weakZero
    {m : ℕ} (hm : 3 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (ha_symm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), (a x).IsSymm)
    {K₁ K₂ C₁ C₂ : ℝ} {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {M : ℝ} (hM : 0 ≤ M)
    (hF_meas : AEStronglyMeasurable F (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hF_bd : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖F y‖ ≤ M)
    {u : W1p0 volume Ω 2}
    (hu_eq : ∀ w : W1p0 volume Ω 2,
      energyFormH1 a 0 0 (u : W1p volume Ω 2) (w : W1p volume Ω 2) =
        ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ⟪F y, W1p.gradient (w : W1p volume Ω 2) y⟫_ℝ)
    (hu_val : W1p.value (u : W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
        fun x ↦ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), ⟪F y, ∇ (G x) y⟫_ℝ)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hF_zero : ∀ y ∈ U, F y = 0) :
    let v : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦
      ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), ⟪F y, ∇ (G x) y⟫_ℝ
    ContDiffOn ℝ 1 v U ∧
      (∀ x ∈ U, ∀ h : EuclideanSpace ℝ (Fin m),
        fderiv ℝ v x h =
          ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))) \ U,
            ⟪F y, fderiv ℝ (fun z ↦ ∇ (G z) y) x h⟫_ℝ) ∧
      LocallyIntegrableOn (∇ v) U volume ∧
      (∀ φ : 𝓓(⟨U, hU⟩, ℝ),
        ∫ x in U, matrixBilinearForm (a x) (∇ v x) (∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x) =
          0) := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  let v : E → ℝ := fun x ↦ ∫ y in (Ω : Set E), ⟪F y, ∇ (G x) y⟫_ℝ
  have hv_cd : ContDiffOn ℝ 1 v U := by
    intro x hx
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hU x hx
    have hB' : Metric.ball x (2 * (δ / 2)) ⊆ U := by simpa [two_mul] using hB
    have hcd_ball := (ball_contDiffOn_divergencePotential hm hΩ_bdd hG hM hF_meas hF_bd
      hU hUΩ hF_zero (half_pos hδ) hB').1
    exact (hcd_ball.contDiffAt (Metric.ball_mem_nhds x (half_pos hδ))).contDiffWithinAt
  have hv_fd : ∀ x ∈ U, ∀ h : E, fderiv ℝ v x h =
      ∫ y in (Ω : Set E) \ U, ⟪F y, fderiv ℝ (fun z ↦ ∇ (G z) y) x h⟫_ℝ := by
    intro x hx h
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hU x hx
    have hB' : Metric.ball x (2 * (δ / 2)) ⊆ U := by simpa [two_mul] using hB
    exact (ball_contDiffOn_divergencePotential hm hΩ_bdd hG hM hF_meas hF_bd
      hU hUΩ hF_zero (half_pos hδ) hB').2 x (Metric.mem_ball_self (half_pos hδ)) h
  have hv_loc : LocallyIntegrableOn (∇ v) U volume := by
    have hfd_cont := hv_cd.continuousOn_fderiv_of_isOpen hU le_rfl
    exact ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      hfd_cont).locallyIntegrableOn hU.measurableSet
  refine ⟨hv_cd, hv_fd, hv_loc, fun φ ↦ ?_⟩
  let U_open : Opens E := ⟨U, hU⟩
  let φ_Ω : 𝓓(Ω, ℝ) :=
    ⟨(φ : E → ℝ), φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUΩ⟩
  have hu_ae_U : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict U] v :=
    ae_restrict_of_ae_restrict_of_subset hUΩ hu_val
  have hw_u_U : HasWeakFDerivOn volume U_open v
      (fun x ↦ innerSL ℝ (W1p.gradient (u : W1p volume Ω 2) x)) :=
    ((W1p.hasWeakFDerivOn (u : W1p volume Ω 2)).mono hUΩ).congr_ae hu_ae_U
  have hw_v_U : HasWeakFDerivOn volume U_open v (fun x ↦ innerSL ℝ (∇ v x)) :=
    hasWeakFDerivOn_gradient_of_contDiffOn hv_cd
  have hgrad_ae_U : ∇ v =ᵐ[volume.restrict U] W1p.gradient (u : W1p volume Ω 2) := by
    have hae := hw_v_U.ae_eq hw_u_U
    filter_upwards [hae] with x hx
    exact (InnerProductSpace.toDual ℝ E).injective (by
      ext w
      have h := DFunLike.congr_fun hx w
      simpa [InnerProductSpace.toDual_apply_apply] using h)
  have hgrad_φ_ae : W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ_Ω)
      =ᵐ[volume.restrict (Ω : Set E)] ∇ (φ : E → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ_Ω
  have hint_eq : ∫ x in U, matrixBilinearForm (a x) (∇ v x) (∇ (φ : E → ℝ) x) =
      energyFormH1 a 0 0 (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ_Ω) := by
    rw [energyFormH1_zero_zero_eq_setIntegral]
    have h1 : ∫ x in U, matrixBilinearForm (a x) (∇ v x) (∇ (φ : E → ℝ) x) =
        ∫ x in U, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
          (W1p.gradient (u : W1p volume Ω 2) x) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hU.measurableSet, hgrad_ae_U] with x hxU hxg
      rw [hxg, ← matrixBilinearForm_transpose_apply, (ha_symm x (hUΩ hxU)).eq]
    have h2 : ∫ x in (Ω : Set E), matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ_Ω) x)
        (W1p.gradient (u : W1p volume Ω 2) x) =
        ∫ x in U, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
          (W1p.gradient (u : W1p volume Ω 2) x) := by
      have hcongr : ∫ x in (Ω : Set E), matrixBilinearForm (a x)
          (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ_Ω) x)
          (W1p.gradient (u : W1p volume Ω 2) x) =
          ∫ x in (Ω : Set E), matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
            (W1p.gradient (u : W1p volume Ω 2) x) := by
        refine integral_congr_ae ?_
        filter_upwards [hgrad_φ_ae] with x hx
        rw [hx]
      rw [hcongr, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hUΩ]
      intro x hx
      have hnot : x ∉ tsupport (φ : E → ℝ) := fun hmem ↦ hx.2 (φ.tsupport_subset hmem)
      have hfd0 : ∇ (φ : E → ℝ) x = 0 := by
        simp [gradient, fderiv_of_notMem_tsupport ℝ hnot]
      simp [hfd0]
    rw [h1, ← h2]
  have heq0 : energyFormH1 a 0 0 (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ_Ω) =
      ∫ y in (Ω : Set E),
        ⟪F y, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ_Ω) y⟫_ℝ :=
    hu_eq ⟨W1p.ofTestFunctionₗ volume Ω 2 φ_Ω, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ_Ω⟩
  have hgrad_test : ∫ y in (Ω : Set E),
      ⟪F y, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ_Ω) y⟫_ℝ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hgrad_φ_ae] with y hyΩ hyg
    rw [hyg]
    by_cases hyU : y ∈ U
    · rw [hF_zero y hyU, inner_zero_left]
      simp
    · have hnot : y ∉ tsupport (φ : E → ℝ) := fun hmem ↦ hyU (φ.tsupport_subset hmem)
      have hfd0 : ∇ (φ : E → ℝ) y = 0 := by
        simp [gradient, fderiv_of_notMem_tsupport ℝ hnot]
      rw [hfd0, inner_zero_right]
      simp
  rw [hint_eq, heq0, hgrad_test]

end Helpers

/-- **Divergence-form Green potentials in `H¹₀(Ω)`**: for a symmetric uniformly elliptic operator
`-div (a ∇ ·)` on a bounded open domain `Ω ⊆ ℝ^m` (`m ≥ 3`), a symmetric Dini Dirichlet Green
kernel `G`, and a bounded measurable vector field `F : ℝ^m → ℝ^m`, the divergence potential
`v(x) = ∫_Ω ⟪F y, ∇ (G x) y⟫ dy` agrees almost everywhere on `Ω` with the unique `u ∈ H¹₀(Ω)`
solving `a[u, w] = ∫_Ω ⟪F, ∇ w⟫`. Moreover, on any open subset `U ⊆ Ω` where `F = 0`, `v` is
`C¹(U)` with Fréchet derivative obtained by differentiating under the integral sign, and solves
`-div (a ∇ v) = 0` weakly on `U`. -/
theorem exists_w1p0_divergence_potential_of_isDiniDirichletGreenKernel
    {m : ℕ} (hm : 3 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {lam Lam : ℝ}
    (ha_symm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), (a x).IsSymm)
    (ha_ell : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin m))) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    {K₁ K₂ C₁ C₂ : ℝ} {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    (hG_symm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), G x y = G y x)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {M : ℝ} (hM : 0 ≤ M)
    (hF_meas : AEStronglyMeasurable F (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hF_bd : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖F y‖ ≤ M) :
    let v : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦
      ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), ⟪F y, ∇ (G x) y⟫_ℝ
    (∃! u : W1p0 volume Ω 2,
      (∀ w : W1p0 volume Ω 2,
        energyFormH1 a 0 0 (u : W1p volume Ω 2) (w : W1p volume Ω 2) =
          ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))),
            ⟪F y, W1p.gradient (w : W1p volume Ω 2) y⟫_ℝ) ∧
      (W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
        v)) ∧
    (∀ {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U),
      U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin m))) →
      (∀ y ∈ U, F y = 0) →
      ContDiffOn ℝ 1 v U ∧
      (∀ x ∈ U, ∀ h : EuclideanSpace ℝ (Fin m),
        fderiv ℝ v x h =
          ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))) \ U,
            ⟪F y, fderiv ℝ (fun z ↦ ∇ (G z) y) x h⟫_ℝ) ∧
      LocallyIntegrableOn (∇ v) U volume ∧
      (∀ φ : 𝓓(⟨U, hU⟩, ℝ),
        ∫ x in U, matrixBilinearForm (a x) (∇ v x) (∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x) =
          0)) := by
  obtain ⟨u, hu_eq, hu_uniq⟩ := existsUnique_w1p0_divergence_solution hm hΩ_bdd ha_ell ha_meas
    hF_meas hF_bd
  have hu_val := divergencePotential_ae_eq_w1p0 hm hΩ_bdd ha_symm hG hG_symm hM hF_meas hF_bd hu_eq
  refine ⟨⟨u, ⟨hu_eq, hu_val⟩, fun u' ⟨hu'1, _⟩ ↦ hu_uniq u' hu'1⟩, fun hU hUΩ hF_zero ↦ ?_⟩
  exact divergencePotential_contDiffOn_and_weakZero hm hΩ_bdd ha_symm hG hM hF_meas hF_bd hu_eq
    hu_val hU hUΩ hF_zero

end PDE
