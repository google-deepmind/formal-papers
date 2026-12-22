/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.WholeSpaceSobolev
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Polar Integration, Radial Divergence Theorem, and Poincaré/Green/Rellich Identities

Polar coordinates, radial divergence theorem, and Poincaré, Green, and Rellich identities on
Euclidean balls $B_r(0) \subset \mathbb{R}^N$.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient Topology

namespace TauCeti

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))

section PolarCoordinates

private lemma nontrivial_euclidean_of_pos {N : ℕ} (hN : 1 ≤ N) : Nontrivial ℝ^[N] := by
  refine ⟨⟨PiLp.single 2 ⟨0, hN⟩ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : ℝ^[N] ↦ v ⟨0, hN⟩) h
  simp at h0

private lemma measurePreserving_polar {N : ℕ} (hN : 1 ≤ N) :
    MeasurePreserving (homeomorphUnitSphereProd ℝ^[N])
      ((volume : Measure ℝ^[N]).comap Subtype.val)
      ((volume : Measure ℝ^[N]).toSphere.prod (Measure.volumeIoiPow (N - 1))) := by
  have : Nontrivial ℝ^[N] := nontrivial_euclidean_of_pos hN
  simpa only [finrank_euclideanSpace_fin] using
    (volume : Measure ℝ^[N]).measurePreserving_homeomorphUnitSphereProd

private lemma measurePreserving_polar_symm {N : ℕ} (hN : 1 ≤ N) :
    MeasurePreserving (homeomorphUnitSphereProd ℝ^[N]).toMeasurableEquiv.symm
      ((volume : Measure ℝ^[N]).toSphere.prod (Measure.volumeIoiPow (N - 1)))
      ((volume : Measure ℝ^[N]).comap Subtype.val) :=
  (measurePreserving_polar hN).symm (homeomorphUnitSphereProd ℝ^[N]).toMeasurableEquiv

private lemma integrable_polar_iff {N : ℕ} (hN : 1 ≤ N) (f : ℝ^[N] → ℝ) :
    Integrable f (volume : Measure ℝ^[N]) ↔
      Integrable (fun p : sphere (0 : ℝ^[N]) 1 × Ioi (0 : ℝ) ↦ f (p.2.val • p.1.val))
        ((volume : Measure ℝ^[N]).toSphere.prod (Measure.volumeIoiPow (N - 1))) := by
  have : Nontrivial ℝ^[N] := nontrivial_euclidean_of_pos hN
  have hmp := measurePreserving_polar_symm hN
  have hlhs : Integrable f (volume : Measure ℝ^[N]) ↔
      Integrable (fun x : ({(0 : ℝ^[N])}ᶜ : Set ℝ^[N]) ↦ f x.val)
        ((volume : Measure ℝ^[N]).comap Subtype.val) := by
    have h1 : IntegrableOn f {(0 : ℝ^[N])}ᶜ (volume : Measure ℝ^[N]) ↔
        Integrable (f ∘ (Subtype.val : ({(0 : ℝ^[N])}ᶜ : Set ℝ^[N]) → ℝ^[N]))
          ((volume : Measure ℝ^[N]).comap Subtype.val) :=
      integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl
    rw [IntegrableOn, restrict_compl_singleton] at h1
    exact h1
  rw [hlhs]
  have h := hmp.integrable_comp_emb
    (homeomorphUnitSphereProd ℝ^[N]).toMeasurableEquiv.symm.measurableEmbedding
    (g := fun x : ({(0 : ℝ^[N])}ᶜ : Set ℝ^[N]) ↦ f x.val)
  simpa only [Function.comp_def, Homeomorph.toMeasurableEquiv_symm_coe,
    homeomorphUnitSphereProd_symm_apply_coe] using h.symm

/-- Polar-coordinate integration of an integrable function on $\mathbb{R}^N$ ($N \ge 1$). -/
theorem polar_integral_eq {N : ℕ} (hN : 1 ≤ N) {f : ℝ^[N] → ℝ}
    (hf : Integrable f (volume : Measure ℝ^[N])) :
    ∫ x : ℝ^[N], f x =
      ∫ t in Ioi (0 : ℝ), t ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, f (t • ω.val) ∂(volume : Measure ℝ^[N]).toSphere := by
  have : Nontrivial ℝ^[N] := nontrivial_euclidean_of_pos hN
  have hmp := measurePreserving_polar_symm hN
  have hf_prod := (integrable_polar_iff hN f).mp hf
  calc ∫ x : ℝ^[N], f x
      = ∫ x : ({(0 : ℝ^[N])}ᶜ : Set ℝ^[N]), f x.val ∂((volume : Measure ℝ^[N]).comap Subtype.val) :=
        by rw [integral_subtype_comap (measurableSet_singleton _).compl f,
          restrict_compl_singleton]
    _ = ∫ p : sphere (0 : ℝ^[N]) 1 × Ioi (0 : ℝ), f (p.2.val • p.1.val)
          ∂((volume : Measure ℝ^[N]).toSphere.prod (Measure.volumeIoiPow (N - 1))) := by
        simpa only [Function.comp_def, Homeomorph.toMeasurableEquiv_symm_coe,
          homeomorphUnitSphereProd_symm_apply_coe] using
          (hmp.integral_comp
            (homeomorphUnitSphereProd ℝ^[N]).toMeasurableEquiv.symm.measurableEmbedding
            (fun x : ({(0 : ℝ^[N])}ᶜ : Set ℝ^[N]) ↦ f x.val)).symm
    _ = ∫ t : Ioi (0 : ℝ),
          (∫ ω : sphere (0 : ℝ^[N]) 1, f (t.val • ω.val) ∂(volume : Measure ℝ^[N]).toSphere)
          ∂(Measure.volumeIoiPow (N - 1)) := integral_prod_symm _ hf_prod
    _ = ∫ t in Ioi (0 : ℝ), t ^ (N - 1) *
          ∫ ω : sphere (0 : ℝ^[N]) 1, f (t • ω.val) ∂(volume : Measure ℝ^[N]).toSphere := by
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul
          ((measurable_subtypeVal.pow_const _).real_toNNReal),
          integral_subtype_comap measurableSet_Ioi
            (fun a : ℝ ↦ Real.toNNReal (a ^ (N - 1)) •
              ∫ ω : sphere (0 : ℝ^[N]) 1, f (a • ω.val) ∂(volume : Measure ℝ^[N]).toSphere)]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ht.out.le _), smul_eq_mul]

private lemma norm_smul_sphere_eq {N : ℕ} {t : ℝ} (ht : 0 < t) (ω : sphere (0 : ℝ^[N]) 1) :
    ‖t • ω.val‖ = t := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.mp ω.property, mul_one]

/-- Polar-coordinate integration of a function integrable on an open ball $B_r(0)$. -/
theorem setIntegral_ball_eq_polar {N : ℕ} (hN : 1 ≤ N) {r : ℝ} {g : ℝ^[N] → ℝ}
    (hg : IntegrableOn g (ball (0 : ℝ^[N]) r) volume) :
    ∫ x in ball (0 : ℝ^[N]) r, g x =
      ∫ t in Ioo (0 : ℝ) r, t ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, g (t • ω.val) ∂(volume : Measure ℝ^[N]).toSphere := by
  rw [← integral_indicator measurableSet_ball,
    polar_integral_eq hN ((integrable_indicator_iff measurableSet_ball).mpr hg)]
  have hsupp : ∀ t ∈ Ioi (0 : ℝ),
      t ^ (N - 1) * (∫ ω : sphere (0 : ℝ^[N]) 1,
        (ball (0 : ℝ^[N]) r).indicator g (t • ω.val) ∂(volume : Measure ℝ^[N]).toSphere) =
      (Ioo (0 : ℝ) r).indicator (fun s ↦ s ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, g (s • ω.val) ∂(volume : Measure ℝ^[N]).toSphere) t := by
    intro t ht
    by_cases htr : t < r
    · rw [indicator_of_mem (⟨ht, htr⟩ : t ∈ Ioo (0 : ℝ) r)]
      refine congrArg (t ^ (N - 1) * ·) (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
      exact indicator_of_mem (by rw [mem_ball_zero_iff, norm_smul_sphere_eq ht ω]; exact htr) _
    · rw [indicator_of_notMem (fun (h : t ∈ Ioo (0 : ℝ) r) ↦ htr h.2)]
      have hz : (fun ω : sphere (0 : ℝ^[N]) 1 ↦
          (ball (0 : ℝ^[N]) r).indicator g (t • ω.val)) = fun _ ↦ 0 := funext fun ω ↦
        indicator_of_notMem (by rw [mem_ball_zero_iff, norm_smul_sphere_eq ht ω]; exact htr) _
      rw [hz, integral_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hsupp, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self]

/-- Integrability of the radial slice $t \mapsto t^{N-1} \int_{S^{N-1}} g(t\omega)\,d\sigma$
on $(0, r)$ whenever $g$ is integrable on $B_r(0)$. -/
theorem integrableOn_polar_Ioo {N : ℕ} (hN : 1 ≤ N) {r : ℝ} {g : ℝ^[N] → ℝ}
    (hg : IntegrableOn g (ball (0 : ℝ^[N]) r) volume) :
    IntegrableOn (fun t : ℝ ↦ t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, g (t • ω.val) ∂(volume : Measure ℝ^[N]).toSphere)
      (Ioo (0 : ℝ) r) volume := by
  have : Nontrivial ℝ^[N] := nontrivial_euclidean_of_pos hN
  have hf_prod := (integrable_polar_iff hN ((ball (0 : ℝ^[N]) r).indicator g)).mp
    ((integrable_indicator_iff measurableSet_ball).mpr hg)
  have hright := hf_prod.integral_prod_right
  rw [Measure.volumeIoiPow,
    integrable_withDensity_iff_integrable_smul'
      ((measurable_subtypeVal.pow_const _).ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hright
  have hioi : IntegrableOn (fun t : ℝ ↦ t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, (ball (0 : ℝ^[N]) r).indicator g (t • ω.val)
        ∂(volume : Measure ℝ^[N]).toSphere) (Ioi (0 : ℝ)) volume := by
    rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
    refine hright.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_def]
    rw [ENNReal.toReal_ofReal (pow_nonneg t.property.out.le _), smul_eq_mul]
  refine (hioi.mono_set Ioo_subset_Ioi_self).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  refine congrArg (t ^ (N - 1) * ·) (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
  exact indicator_of_mem (by rw [mem_ball_zero_iff, norm_smul_sphere_eq ht.1 ω]; exact ht.2) _

/-- Difference of ball integrals equals the radial interval integral of spherical averages. -/
theorem setIntegral_ball_sub_eq_intervalIntegral {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) {g : ℝ^[N] → ℝ}
    (hg : IntegrableOn g (ball (0 : ℝ^[N]) b) volume) :
    (∫ x in ball (0 : ℝ^[N]) b, g x) - (∫ x in ball (0 : ℝ^[N]) a, g x) =
      ∫ t in a..b, t ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, g (t • ω.val) ∂(volume : Measure ℝ^[N]).toSphere := by
  have hg_a : IntegrableOn g (ball (0 : ℝ^[N]) a) volume := hg.mono_set (ball_subset_ball hab)
  rw [setIntegral_ball_eq_polar hN hg, setIntegral_ball_eq_polar hN hg_a]
  have hint_b := integrableOn_polar_Ioo hN hg
  have hint_a := integrableOn_polar_Ioo hN hg_a
  have h1 : (∫ t in Ioo (0 : ℝ) b, t ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, g (t • ω.val) ∂(volume : Measure ℝ^[N]).toSphere) =
      ∫ t in (0 : ℝ)..b, t ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, g (t • ω.val) ∂(volume : Measure ℝ^[N]).toSphere := by
    rw [intervalIntegral.integral_of_le (ha.trans hab), integral_Ioc_eq_integral_Ioo]
  have h2 : (∫ t in Ioo (0 : ℝ) a, t ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, g (t • ω.val) ∂(volume : Measure ℝ^[N]).toSphere) =
      ∫ t in (0 : ℝ)..a, t ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, g (t • ω.val) ∂(volume : Measure ℝ^[N]).toSphere := by
    rw [intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo]
  rw [h1, h2]
  have hi_0a : IntervalIntegrable (fun t : ℝ ↦ t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, g (t • ω.val) ∂(volume : Measure ℝ^[N]).toSphere) volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha]; exact hint_a
  have hi_ab : IntervalIntegrable (fun t : ℝ ↦ t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, g (t • ω.val) ∂(volume : Measure ℝ^[N]).toSphere) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact hint_b.mono_set (Ioo_subset_Ioo ha le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_0a hi_ab, add_sub_cancel_left]

/-- Continuity of spherical integrals $t \mapsto \int_{S^{N-1}} g(t\omega)\,d\sigma$ for
continuous $g : \mathbb{R}^N \to \mathbb{R}$. -/
theorem continuous_sphere_integral_of_continuous {N : ℕ} {g : ℝ^[N] → ℝ} (hg : Continuous g) :
    Continuous (fun t : ℝ ↦
      ∫ ω : sphere (0 : ℝ^[N]) 1, g (t • ω.val) ∂(volume : Measure ℝ^[N]).toSphere) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ^[N]) (|t₀| + 1)).exists_bound_of_continuousOn
    hg.continuousOn
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun ω : sphere (0 : ℝ^[N]) 1 ↦ g (t • ω.val))
      (volume : Measure ℝ^[N]).toSphere := fun t ↦ by
    have hc : Continuous (fun ω : sphere (0 : ℝ^[N]) 1 ↦ g (t • ω.val)) := by fun_prop
    exact hc.aestronglyMeasurable
  have hcont_t : ∀ ω : sphere (0 : ℝ^[N]) 1, ContinuousAt (fun t : ℝ ↦ g (t • ω.val)) t₀ :=
    fun ω ↦ by
      have hc : Continuous (fun t : ℝ ↦ g (t • ω.val)) := by fun_prop
      exact hc.continuousAt
  refine continuousAt_of_dominated (bound := fun _ : sphere (0 : ℝ^[N]) 1 ↦ max B 0)
    (Eventually.of_forall hmeas) ?_ (integrable_const _) (Eventually.of_forall hcont_t)
  filter_upwards [closedBall_mem_nhds t₀ zero_lt_one] with t ht
  refine Eventually.of_forall fun ω ↦ ?_
  have hmem : t • ω.val ∈ closedBall (0 : ℝ^[N]) (|t₀| + 1) := by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp ω.property, mul_one,
      Real.norm_eq_abs]
    have hdist : |t - t₀| ≤ 1 := by simpa [Real.dist_eq] using mem_closedBall.mp ht
    linarith [abs_sub_abs_le_abs_sub t t₀]
  exact (hB (t • ω.val) hmem).trans (le_max_left _ _)

/-- Polar slicing of a.e. properties on an open ball $B_R(0)$. -/
theorem ae_polar_of_ae_ball {N : ℕ} (hN : 1 ≤ N) {R : ℝ} {P : ℝ^[N] → Prop}
    (hP : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict (ball 0 R)), P x) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) R)),
      ∀ᵐ ω ∂(volume : Measure ℝ^[N]).toSphere, P (t • ω.val) := by
  have : Nontrivial ℝ^[N] := nontrivial_euclidean_of_pos hN
  have hmp := measurePreserving_polar_symm hN
  rw [ae_restrict_iff' measurableSet_ball] at hP
  have hP' : ∀ᵐ x ∂((volume : Measure ℝ^[N]).comap
        (Subtype.val : ({(0 : ℝ^[N])}ᶜ : Set ℝ^[N]) → ℝ^[N])),
      x.val ∈ ball (0 : ℝ^[N]) R → P x.val := by
    have h0 : ∀ᵐ x ∂((volume : Measure ℝ^[N]).restrict ({(0 : ℝ^[N])}ᶜ : Set ℝ^[N])),
        x ∈ ball (0 : ℝ^[N]) R → P x := ae_restrict_of_ae hP
    exact (ae_restrict_iff_subtype (measurableSet_singleton _).compl).mp h0
  have hprod : ∀ᵐ p ∂((volume : Measure ℝ^[N]).toSphere.prod (Measure.volumeIoiPow (N - 1))),
      p.2.val • p.1.val ∈ ball (0 : ℝ^[N]) R → P (p.2.val • p.1.val) := by
    have h := hmp.quasiMeasurePreserving.ae hP'
    simpa only [Homeomorph.toMeasurableEquiv_symm_coe,
      homeomorphUnitSphereProd_symm_apply_coe] using h
  have hswap : ∀ᵐ q ∂((Measure.volumeIoiPow (N - 1)).prod (volume : Measure ℝ^[N]).toSphere),
      q.1.val • q.2.val ∈ ball (0 : ℝ^[N]) R → P (q.1.val • q.2.val) := by
    have h := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod
    simpa only [Prod.snd_swap, Prod.fst_swap] using h
  have hae_pow : ∀ᵐ t ∂(Measure.volumeIoiPow (N - 1)),
      ∀ᵐ ω ∂(volume : Measure ℝ^[N]).toSphere, t.val • ω.val ∈ ball (0 : ℝ^[N]) R →
          P (t.val • ω.val) :=
    Measure.ae_ae_of_ae_prod hswap
  rw [Measure.volumeIoiPow,
    ae_withDensity_iff ((measurable_subtypeVal.pow_const _).ennreal_ofReal)] at hae_pow
  have hae_comap : ∀ᵐ t ∂((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)),
      ∀ᵐ ω ∂(volume : Measure ℝ^[N]).toSphere, t.val < R → P (t.val • ω.val) := by
    refine hae_pow.mono fun t ht ↦ ?_
    have hpos : ENNReal.ofReal (t.val ^ (N - 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos t.property.out _)).ne'
    refine (ht hpos).mono fun ω hω htr ↦ hω ?_
    rw [mem_ball_zero_iff, norm_smul_sphere_eq t.property.out ω]; exact htr
  have hae_ioi : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
      ∀ᵐ ω ∂(volume : Measure ℝ^[N]).toSphere, t < R → P (t • ω.val) :=
    (ae_restrict_iff_subtype measurableSet_Ioi).mpr hae_comap
  rw [ae_restrict_iff' measurableSet_Ioi] at hae_ioi
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine hae_ioi.mono fun t ht hmem ↦ (ht hmem.1).mono fun ω hω ↦ hω hmem.2

/-- Continuity of the gradient $\nabla u$ for $u \in C^1(\mathbb{R}^N)$. -/
theorem continuous_gradient_of_contDiff {N : ℕ} {u : ℝ^[N] → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (∇ u) := by
  have heq : ∇ u = fun x ↦ (InnerProductSpace.toDual ℝ ℝ^[N]).symm (fderiv ℝ u x) :=
    funext fun x ↦ by
      apply (InnerProductSpace.toDual ℝ ℝ^[N]).injective
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left,
        LinearIsometryEquiv.apply_symm_apply]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)

/-- Continuity of the radial flux
$t \mapsto t^{N-1} \int_{S^{N-1}} \langle F(t\omega), \omega\rangle\,d\sigma$. -/
theorem continuous_radial_flux {N : ℕ} {F : ℝ^[N] → ℝ^[N]} (hF : Continuous F) :
    Continuous (fun t : ℝ ↦ t ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, ⟪F (t • ω.val), ω.val⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere) := by
  refine (continuous_pow (N - 1)).mul ?_
  rw [continuous_iff_continuousAt]; intro t₀
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ^[N]) (|t₀| + 1)).exists_bound_of_continuousOn
    hF.continuousOn
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable
      (fun ω : sphere (0 : ℝ^[N]) 1 ↦ ⟪F (t • ω.val), ω.val⟫_ℝ)
      (volume : Measure ℝ^[N]).toSphere := fun t ↦ by
    have hc : Continuous (fun ω : sphere (0 : ℝ^[N]) 1 ↦ ⟪F (t • ω.val), ω.val⟫_ℝ) := by fun_prop
    exact hc.aestronglyMeasurable
  have hcont_t : ∀ ω : sphere (0 : ℝ^[N]) 1,
      ContinuousAt (fun t : ℝ ↦ ⟪F (t • ω.val), ω.val⟫_ℝ) t₀ := fun ω ↦ by
    have hc : Continuous (fun t : ℝ ↦ ⟪F (t • ω.val), ω.val⟫_ℝ) := by fun_prop
    exact hc.continuousAt
  refine continuousAt_of_dominated (bound := fun _ : sphere (0 : ℝ^[N]) 1 ↦ max B 0)
    (Eventually.of_forall hmeas) ?_ (integrable_const _) (Eventually.of_forall hcont_t)
  filter_upwards [closedBall_mem_nhds t₀ zero_lt_one] with t ht
  refine Eventually.of_forall fun ω ↦ ?_
  have hmem : t • ω.val ∈ closedBall (0 : ℝ^[N]) (|t₀| + 1) := by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp ω.property, mul_one,
      Real.norm_eq_abs]
    have hdist : |t - t₀| ≤ 1 := by simpa [Real.dist_eq] using mem_closedBall.mp ht
    linarith [abs_sub_abs_le_abs_sub t t₀]
  calc ‖⟪F (t • ω.val), ω.val⟫_ℝ‖ ≤ ‖F (t • ω.val)‖ * ‖ω.val‖ := norm_inner_le_norm _ _
    _ = ‖F (t • ω.val)‖ := by rw [mem_sphere_zero_iff_norm.mp ω.property, mul_one]
    _ ≤ max B 0 := (hB (t • ω.val) hmem).trans (le_max_left _ _)

end PolarCoordinates

section RadialDivergenceTheorem

private lemma contDiffAt_norm_euclidean {N : ℕ} {x : ℝ^[N]} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ^[N] ↦ ‖y‖) x := by
  have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ^[N] ↦ ⟪y, y⟫_ℝ) :=
    contDiff_id.inner ℝ contDiff_id
  have hne : ⟪x, x⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ^[N] ↦ Real.sqrt ⟪y, y⟫_ℝ) x :=
    hinner.contDiffAt.sqrt hne
  have heq : (fun y : ℝ^[N] ↦ Real.sqrt ⟪y, y⟫_ℝ) = fun y ↦ ‖y‖ := funext fun y ↦ by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
  rwa [heq] at hsqrt

private lemma smoothRadialTest_contDiff {N : ℕ} {r ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r / 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ^[N] ↦ Real.smoothTransition ((r - ‖x‖) / ε)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < r / 2
  · have hev : (fun y : ℝ^[N] ↦ Real.smoothTransition ((r - ‖y‖) / ε)) =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
      have hy' : ‖y‖ < r / 2 := mem_ball_zero_iff.mp hy
      exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := fun h0 ↦ hx (by rw [h0, norm_zero]; linarith)
    have hlin : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ^[N] ↦ (r - ‖y‖) / ε) x :=
      (contDiffAt_const.sub (contDiffAt_norm_euclidean hx0)).div_const ε
    exact Real.smoothTransition.contDiff.contDiffAt.comp x hlin

private lemma smoothRadialTest_hasCompactSupport {N : ℕ} {r ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (fun x : ℝ^[N] ↦ Real.smoothTransition ((r - ‖x‖) / ε)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ^[N]) r) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  rw [mem_closedBall_zero_iff]
  by_contra hgt
  push Not at hgt
  exact hx (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))

private lemma smoothRadialTest_gradient {N : ℕ} {r ε : ℝ}
    {x : ℝ^[N]} (hx : x ≠ 0) :
    ∇ (fun y : ℝ^[N] ↦ Real.smoothTransition ((r - ‖y‖) / ε)) x =
      -(deriv Real.smoothTransition ((r - ‖x‖) / ε) / ε) • (‖x‖⁻¹ • x) := by
  have haff : HasDerivAt (fun t : ℝ ↦ (r - t) / ε) (-ε⁻¹) ‖x‖ := by
    have h0 := ((hasDerivAt_id ‖x‖).const_sub r).div_const ε
    simpa only [id_eq, neg_div, one_div] using h0
  have h1 := haff.comp_hasFDerivAt x (PaperLib.Sobolev.hasFDerivAt_norm_euclidean hx)
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((r - ‖x‖) / ε))
      ((r - ‖x‖) / ε) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞)).differentiable one_ne_zero _).hasDerivAt
  have h3' : HasFDerivAt (fun y : ℝ^[N] ↦ Real.smoothTransition ((r - ‖y‖) / ε))
      (deriv Real.smoothTransition ((r - ‖x‖) / ε) •
        ((-ε⁻¹) • ‖x‖⁻¹ • innerSL ℝ x)) x := by
    simpa only [Function.comp_def] using h2.comp_hasFDerivAt x h1
  have hfderiv : fderiv ℝ (fun y : ℝ^[N] ↦ Real.smoothTransition ((r - ‖y‖) / ε)) x =
      innerSL ℝ (-(deriv Real.smoothTransition ((r - ‖x‖) / ε) / ε) • (‖x‖⁻¹ • x)) := by
    rw [h3'.fderiv]
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    ring
  apply (InnerProductSpace.toDual ℝ ℝ^[N]).injective
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hfderiv,
    innerSL_apply_apply]

private lemma smoothRadialTest_rhs_eq_intervalIntegral {N : ℕ} (hN : 1 ≤ N)
    {F : ℝ^[N] → ℝ^[N]} (hF : Continuous F) {r ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r / 2) :
    -∫ x : ℝ^[N], ⟪∇ (fun y : ℝ^[N] ↦ Real.smoothTransition ((r - ‖y‖) / ε)) x, F x⟫_ℝ =
      ∫ s in (0 : ℝ)..1, deriv Real.smoothTransition s *
        ((r - ε * s) ^ (N - 1) *
          ∫ ω : sphere (0 : ℝ^[N]) 1, ⟪F ((r - ε * s) • ω.val), ω.val⟫_ℝ
            ∂(volume : Measure ℝ^[N]).toSphere) := by
  set ψ : ℝ^[N] → ℝ := fun y ↦ Real.smoothTransition ((r - ‖y‖) / ε)
  set φ : ℝ → ℝ := fun t ↦ t ^ (N - 1) *
    ∫ ω : sphere (0 : ℝ^[N]) 1, ⟪F (t • ω.val), ω.val⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere
  have hψ_cd := smoothRadialTest_contDiff (N := N) hε hεr
  have hgrad_zero_out : ∀ x : ℝ^[N], r < ‖x‖ → ∇ ψ x = 0 := fun x hx ↦ by
    have hev : ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
    have hf0 : fderiv ℝ ψ x = 0 := hev.fderiv_eq.trans (by simp)
    apply (InnerProductSpace.toDual ℝ ℝ^[N]).injective
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hf0, map_zero]
  have hgrad_cont : Continuous (fun x : ℝ^[N] ↦ ⟪∇ ψ x, F x⟫_ℝ) :=
    (continuous_gradient_of_contDiff (hψ_cd.of_le (by simp))).inner hF
  have hint_all : Integrable (fun x : ℝ^[N] ↦ -⟪∇ ψ x, F x⟫_ℝ) volume := by
    refine hgrad_cont.neg.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ^[N]) r) ?_
    intro x hx
    rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
    simp only [Function.mem_support, Pi.neg_apply, hgrad_zero_out x hgt, inner_zero_left,
      neg_zero, ne_eq, not_true_eq_false] at hx
  have hstep1 : -∫ x : ℝ^[N], ⟪∇ ψ x, F x⟫_ℝ =
      ∫ t in Ioo (0 : ℝ) r, (deriv Real.smoothTransition ((r - t) / ε) / ε) * φ t := by
    rw [← integral_neg, polar_integral_eq hN hint_all]
    have hioi : ∀ t ∈ Ioi (0 : ℝ),
        t ^ (N - 1) * (∫ ω : sphere (0 : ℝ^[N]) 1, -⟪∇ ψ (t • ω.val), F (t • ω.val)⟫_ℝ
          ∂(volume : Measure ℝ^[N]).toSphere) =
        (Ioo (0 : ℝ) r).indicator
          (fun u ↦ (deriv Real.smoothTransition ((r - u) / ε) / ε) * φ u) t := by
      intro t ht
      have hne : ∀ ω : sphere (0 : ℝ^[N]) 1, t • ω.val ≠ 0 := fun ω ↦
        smul_ne_zero ht.out.ne' (ne_of_mem_sphere ω.property one_ne_zero)
      by_cases htr : t < r
      · rw [Set.indicator_of_mem (show t ∈ Ioo (0 : ℝ) r from ⟨ht, htr⟩)]
        have hinner : ∀ ω : sphere (0 : ℝ^[N]) 1,
            -⟪∇ ψ (t • ω.val), F (t • ω.val)⟫_ℝ =
              (deriv Real.smoothTransition ((r - t) / ε) / ε) * ⟪F (t • ω.val), ω.val⟫_ℝ :=
                  fun ω ↦ by
          rw [smoothRadialTest_gradient (hne ω), norm_smul_sphere_eq ht ω,
            real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm]
          field_simp [ht.out.ne']
        simp_rw [hinner, integral_const_mul]; dsimp only [φ]; ring
      · rw [Set.indicator_of_notMem (show t ∉ Ioo (0 : ℝ) r from fun h ↦ htr h.2)]
        have hz : deriv Real.smoothTransition ((r - t) / ε) = 0 := by
          by_cases hlt : r < t
          · have hev : Real.smoothTransition =ᶠ[𝓝 ((r - t) / ε)] 0 := by
              filter_upwards [isOpen_Iio.mem_nhds
                (div_neg_of_neg_of_pos (by linarith) hε)] with u hu
              exact Real.smoothTransition.zero_of_nonpos hu.out.le
            exact hev.deriv_eq.trans (deriv_const _ 0)
          · have hteq : t = r := le_antisymm (not_lt.mp hlt) (not_lt.mp htr)
            rw [hteq, sub_self, zero_div]
            have hlim : HasDerivWithinAt Real.smoothTransition 0 (Iic 0) 0 :=
              (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
                (fun u hu ↦ Real.smoothTransition.zero_of_nonpos hu)
                (Real.smoothTransition.zero_of_nonpos le_rfl)
            have hd := (Real.smoothTransition.contDiff (n := (1 : ℕ∞)).differentiable
              one_ne_zero (0 : ℝ)).hasDerivAt.hasDerivWithinAt (s := Iic 0)
            exact (hd.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
              (hlim.derivWithin (uniqueDiffWithinAt_Iic 0))
        have hinner : ∀ ω : sphere (0 : ℝ^[N]) 1, -⟪∇ ψ (t • ω.val), F (t • ω.val)⟫_ℝ = 0 :=
            fun ω ↦ by
          rw [smoothRadialTest_gradient (hne ω), norm_smul_sphere_eq ht ω, hz]; simp
        simp_rw [hinner, integral_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hioi, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self]
  have hstep2 : (∫ t in Ioo (0 : ℝ) r, (deriv Real.smoothTransition ((r - t) / ε) / ε) * φ t) =
      ∫ t in (r - ε)..r, (deriv Real.smoothTransition ((r - t) / ε) / ε) * φ t := by
    have hsplit : (∫ t in (0 : ℝ)..r, (deriv Real.smoothTransition ((r - t) / ε) / ε) * φ t) =
        (∫ t in (0 : ℝ)..(r - ε), (deriv Real.smoothTransition ((r - t) / ε) / ε) * φ t) +
        (∫ t in (r - ε)..r, (deriv Real.smoothTransition ((r - t) / ε) / ε) * φ t) := by
      have hcont : Continuous (fun t ↦ (deriv Real.smoothTransition ((r - t) / ε) / ε) * φ t) := by
        have hd : Continuous (deriv Real.smoothTransition) :=
          Real.smoothTransition.contDiff (n := (1 : ℕ∞)).continuous_deriv le_rfl
        exact ((hd.comp ((continuous_const.sub continuous_id).div_const ε)).div_const ε).mul
          (continuous_radial_flux hF)
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hzero_left :
        (∫ t in (0 : ℝ)..(r - ε), (deriv Real.smoothTransition ((r - t) / ε) / ε) * φ t) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hev : Real.smoothTransition =ᶠ[𝓝 ((r - t) / ε)] fun _ ↦ 1 := by
        filter_upwards [isOpen_Ioi.mem_nhds (by rw [mem_Ioi, one_lt_div hε]; linarith [ht.2])] with
          u hu
        exact Real.smoothTransition.one_of_one_le hu.out.le
      rw [hev.deriv_eq, deriv_const, zero_div, zero_mul]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      hsplit, hzero_left, zero_add]
  have hstep3 : (∫ t in (r - ε)..r, (deriv Real.smoothTransition ((r - t) / ε) / ε) * φ t) =
      ∫ s in (0 : ℝ)..1, deriv Real.smoothTransition s * φ (r - ε * s) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun t ↦ (deriv Real.smoothTransition ((r - t) / ε) / ε) * φ t) (a := 0) (b := ε) r
    simp only [sub_zero, sub_sub_cancel] at hsub
    have hmul := intervalIntegral.integral_comp_mul_left
      (f := fun u ↦ deriv Real.smoothTransition (u / ε) * φ (r - u)) (a := 0) (b := 1) hε.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    calc (∫ t in (r - ε)..r, (deriv Real.smoothTransition ((r - t) / ε) / ε) * φ t)
        = ∫ u in (0 : ℝ)..ε, (deriv Real.smoothTransition (u / ε) / ε) * φ (r - u) := hsub.symm
      _ = ε⁻¹ * ∫ u in (0 : ℝ)..ε, deriv Real.smoothTransition (u / ε) * φ (r - u) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_; ring
      _ = ∫ s in (0 : ℝ)..1, deriv Real.smoothTransition (ε * s / ε) * φ (r - ε * s) := hmul.symm
      _ = ∫ s in (0 : ℝ)..1, deriv Real.smoothTransition s * φ (r - ε * s) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [mul_div_cancel_left₀ s hε.ne']
  rw [hstep1, hstep2, hstep3]

/-- Radial Divergence Theorem on $B_r(0)$ for continuous $F$ with locally integrable weak div. -/
theorem radial_divergence_ball {N : ℕ} (hN : 1 ≤ N)
    {F : ℝ^[N] → ℝ^[N]} {d : ℝ^[N] → ℝ}
    (hF : Continuous F) (hd : LocallyIntegrable d volume)
    (hdiv : ∀ ψ : 𝓓(⊤Ω[N], ℝ),
      ∫ x : ℝ^[N], (ψ : ℝ^[N] → ℝ) x * d x = -∫ x : ℝ^[N], ⟪∇ (ψ : ℝ^[N] → ℝ) x, F x⟫_ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∫ x in ball (0 : ℝ^[N]) r, d x =
      r ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, ⟪F
            (r • ω.val), ω.val⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere := by
  set ε : ℕ → ℝ := fun n ↦ r / (2 * ((n : ℝ) + 1))
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ div_pos hr (by positivity)
  have hε_le : ∀ n : ℕ, ε n ≤ r / 2 := fun n ↦ by
    dsimp only [ε]
    exact div_le_div_of_nonneg_left hr.le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop zero_lt_two h1
    exact tendsto_const_nhds.div_atTop h2
  set φ : ℝ → ℝ := fun t ↦ t ^ (N - 1) *
    ∫ ω : sphere (0 : ℝ^[N]) 1, ⟪F (t • ω.val), ω.val⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere
  have hφ_cont : Continuous φ := continuous_radial_flux hF
  have heq : ∀ n : ℕ,
      ∫ x : ℝ^[N], Real.smoothTransition ((r - ‖x‖) / ε n) * d x =
        ∫ s in (0 : ℝ)..1, deriv Real.smoothTransition s * φ (r - ε n * s) := fun n ↦ by
    let ψn : 𝓓(⊤Ω[N], ℝ) :=
      ⟨fun x ↦ Real.smoothTransition ((r - ‖x‖) / ε n),
        smoothRadialTest_contDiff (hε_pos n) (hε_le n),
        smoothRadialTest_hasCompactSupport (hε_pos n), subset_univ _⟩
    exact (hdiv ψn).trans (smoothRadialTest_rhs_eq_intervalIntegral hN hF (hε_pos n) (hε_le n))
  have hlhs : Tendsto (fun n : ℕ ↦ ∫ x : ℝ^[N], Real.smoothTransition ((r - ‖x‖) / ε n) * d x)
      atTop (𝓝 (∫ x in ball (0 : ℝ^[N]) r, d x)) := by
    rw [← integral_indicator measurableSet_ball]
    refine tendsto_integral_of_dominated_convergence
      ((closedBall (0 : ℝ^[N]) r).indicator (fun x ↦ ‖d x‖)) ?_ ?_ ?_ ?_
    · intro n
      exact ((smoothRadialTest_contDiff (hε_pos n) (hε_le n)).continuous.aestronglyMeasurable).mul
        hd.aestronglyMeasurable
    · exact ((integrable_indicator_iff measurableSet_closedBall).mpr
        ((hd.integrableOn_isCompact (isCompact_closedBall 0 r)).norm))
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ closedBall (0 : ℝ^[N]) r
      · rw [indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
      · rw [indicator_of_notMem hx]
        have hgt : r < ‖x‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hx)
        rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (hε_pos n).le), zero_mul, norm_zero]
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ ball (0 : ℝ^[N]) r
      · rw [indicator_of_mem hx]
        have hlt : ‖x‖ < r := mem_ball_zero_iff.mp hx
        have hev : ∀ᶠ n in atTop, Real.smoothTransition ((r - ‖x‖) / ε n) * d x = d x := by
          filter_upwards [(tendsto_order.mp hε_lim).2 (r - ‖x‖) (sub_pos.mpr hlt)] with n hn
          rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (hε_pos n)]; linarith),
            one_mul]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · rw [indicator_of_notMem hx]
        have hge : r ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hx)
        have h0 : ∀ n : ℕ, Real.smoothTransition ((r - ‖x‖) / ε n) * d x = 0 := fun n ↦ by
          rw [Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (hε_pos n).le), zero_mul]
        simp_rw [h0]; exact tendsto_const_nhds
  have hrhs : Tendsto
      (fun n : ℕ ↦ ∫ s in (0 : ℝ)..1, deriv Real.smoothTransition s * φ (r - ε n * s))
      atTop (𝓝 (φ r)) := by
    have hd_cont : Continuous (deriv Real.smoothTransition) :=
      Real.smoothTransition.contDiff (n := (1 : ℕ∞)).continuous_deriv le_rfl
    have hftc : (∫ s in (0 : ℝ)..1, deriv Real.smoothTransition s * φ r) = φ r := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_deriv_eq_sub
          (fun s _ ↦ Real.smoothTransition.contDiff (n := (1 : ℕ∞)).differentiable one_ne_zero s)
          (hd_cont.intervalIntegrable 0 1),
        Real.smoothTransition.one_of_one_le le_rfl,
        Real.smoothTransition.zero_of_nonpos le_rfl]
      ring
    rw [← hftc]
    obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hd_cont.continuousOn
    obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r)).exists_bound_of_continuousOn
      hφ_cont.continuousOn
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ max C1 0 * max C2 0) ?_ ?_ (intervalIntegrable_const) ?_
    · refine Eventually.of_forall fun n ↦
        (hd_cont.mul (hφ_cont.comp (continuous_const.sub
          (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun s hs ↦ ?_
      rw [uIoc_of_le zero_le_one] at hs
      rw [norm_mul]
      have hs_mem : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
      have hrs_mem : r - ε n * s ∈ Icc (0 : ℝ) r :=
        ⟨by nlinarith [hε_le n, hε_pos n, hs_mem.1, hs_mem.2],
         by nlinarith [hε_pos n, hs_mem.1]⟩
      exact mul_le_mul ((hC1 s hs_mem).trans (le_max_left _ _))
        ((hC2 _ hrs_mem).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    · refine Eventually.of_forall fun s _ ↦ ?_
      have harg : Tendsto (fun n ↦ r - ε n * s) atTop (𝓝 r) := by
        simpa using tendsto_const_nhds.sub (hε_lim.mul_const s)
      exact tendsto_const_nhds.mul (hφ_cont.continuousAt.tendsto.comp harg)
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (heq n).symm)

/-- Coordinate form of the Radial Divergence Theorem on $B_r(0)$. -/
theorem radial_divergence_ball_of_coord_weak_derivs {N : ℕ} (hN : 1 ≤ N)
    {F : ℝ^[N] → ℝ^[N]} {d : Fin N → ℝ^[N] → ℝ}
    (hF : Continuous F)
    (hwd : ∀ i : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ F x i) (d i) (PiLp.single 2 i (1 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    ∫ x in ball (0 : ℝ^[N]) r, ∑ i : Fin N, d i x =
      r ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, ⟪F
            (r • ω.val), ω.val⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere := by
  have h0 : ∀ i : Fin N, LocallyIntegrable (d i) volume := fun i ↦
    locallyIntegrableOn_univ.mp (by simpa [Opens.coe_top] using (hwd i).locallyIntegrableOn_deriv)
  have hd_loc : LocallyIntegrable (fun x : ℝ^[N] ↦ ∑ i : Fin N, d i x) volume := by
    have hsum : ∀ s : Finset (Fin N),
        LocallyIntegrable (fun x : ℝ^[N] ↦ ∑ i ∈ s, d i x) volume := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using (locallyIntegrable_const (0 : ℝ))
      | @insert a s ha ih =>
        exact ((h0 a).add ih).congr
          (Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])
    exact hsum Finset.univ
  refine radial_divergence_ball hN hF hd_loc (fun ψ ↦ ?_) hr
  have h1 : ∀ i : Fin N, Integrable (fun x : ℝ^[N] ↦ (ψ : ℝ^[N] → ℝ) x * d i x) volume := fun i ↦
    (h0 i).integrable_smul_left_of_hasCompactSupport ψ.contDiff.continuous ψ.hasCompactSupport
  have h2 : ∀ i : Fin N, Integrable (fun x : ℝ^[N] ↦
      lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ)) * F x i) volume := fun i ↦ by
    have hd_cont : Continuous (fun x : ℝ^[N] ↦
        lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ))) := by
      have heq : (fun x : ℝ^[N] ↦ lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ))) =
          fun x ↦ fderiv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ)) := funext fun x ↦
        (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
      rw [heq]; exact (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hd_supp : HasCompactSupport (fun x : ℝ^[N] ↦
        lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ))) :=
      ψ.hasCompactSupport.mono' fun x hx ↦
        by_contra fun h ↦ hx (lineDeriv_of_notMem_tsupport h _)
    exact (hd_cont.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hF))
      |>.integrable_of_hasCompactSupport hd_supp.mul_right
  have hinner : (fun x : ℝ^[N] ↦ ⟪∇ (ψ : ℝ^[N] → ℝ) x, F x⟫_ℝ) =
      fun x ↦ ∑ i : Fin N, lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ)) * F x i := by
    ext x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : (∇ (ψ : ℝ^[N] → ℝ) x) i =
        lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ)) := by
      have h0 : (∇ (ψ : ℝ^[N] → ℝ) x) i = ⟪∇ (ψ : ℝ^[N] → ℝ) x, PiLp.single 2 i (1 : ℝ)⟫_ℝ := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [h0, inner_gradient_left, (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    rw [hcoord, RCLike.inner_apply]; simp [mul_comm]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ h1 i, hinner, integral_finsetSum _ fun i _ ↦ h2 i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw := (hwd i).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  simp only [smul_eq_mul] at hw
  linarith

end RadialDivergenceTheorem

section FubiniIBP

/-- Integration by parts against a primitive on `[a, b]`. -/
theorem integral_deriv_mul_primitive_eq_sub_of_le {a b : ℝ} {φ φ' f : ℝ → ℝ} (hab : a ≤ b)
    (hφ : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t) (hφ' : ContinuousOn φ' (Icc a b))
    (hf : IntervalIntegrable f volume a b) :
    ∫ t in a..b, φ' t * (∫ s in a..t, f s) =
      φ b * (∫ s in a..b, f s) - ∫ t in a..b, φ t * f t := by
  have hφ_cont : ContinuousOn φ (Icc a b) := fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt
  set G : ℝ → ℝ → ℝ := fun t s ↦ φ' t * (Iio t).indicator f s with hG_def
  have hGi : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ'
    have hfi : Integrable f (volume.restrict (Ioc a b)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf
    refine Integrable.mono' ((integrable_const (max C 0)).mul_prod hfi.norm) ?_ ?_
    · have heq : Function.uncurry G = fun p : ℝ × ℝ ↦
          φ' p.1 * {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.2) p := by
        ext ⟨t, s⟩; simp [G, indicator]
      have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ' p.1)
          ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
        (hφ'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.comp_fst
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.2)
          ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
        hfi.aestronglyMeasurable.comp_snd
      rw [heq]
      exact hm1.mul (hm2.indicator (measurableSet_lt measurable_snd measurable_fst))
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      simp only [Function.uncurry, G, norm_mul]
      have hCp : ‖φ' p.1‖ ≤ max C 0 := (hC p.1 (Ioc_subset_Icc_self hp.1)).trans (le_max_left _ _)
      exact mul_le_mul hCp (norm_indicator_le_norm_self _ _) (norm_nonneg _) (le_max_right _ _)
  have hleft : EqOn (fun t ↦ ∫ s in a..b, G t s) (fun t ↦ φ' t * ∫ s in a..t, f s) (uIcc a b) := by
    intro t ht; rw [uIcc_of_le hab] at ht
    have hset : Ioc a b ∩ Iio t = Ioo a t := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by linarith [ht.2]⟩, h.2⟩⟩
    simp only [hG_def, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le ht.1,
      setIntegral_indicator measurableSet_Iio, hset, integral_Ioc_eq_integral_Ioo]
  have hright : EqOn (fun s ↦ ∫ t in a..b, G t s) (fun s ↦ φ b * f s - φ s * f s) (uIcc a b) := by
    intro s hs; rw [uIcc_of_le hab] at hs
    have hGs : ∀ t, G t s = (Ioi s).indicator φ' t * f s := fun t ↦ by
      by_cases hst : s < t <;> simp [G, indicator, hst]
    calc ∫ t in a..b, G t s = (∫ t in a..b, (Ioi s).indicator φ' t) * f s := by
          simp_rw [hGs]; exact intervalIntegral.integral_mul_const _ _
      _ = (∫ t in s..b, φ' t) * f s := by
          rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioi,
            Ioc_inter_Ioi, sup_eq_right.2 hs.1, ← intervalIntegral.integral_of_le hs.2]
      _ = φ b * f s - φ s * f s := by
          have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht ↦ hφ t (Icc_subset_Icc hs.1 le_rfl (by rwa [uIcc_of_le hs.2] at ht)))
            ((hφ'.mono (by rw [uIcc_of_le hs.2]; exact Icc_subset_Icc hs.1 le_rfl))
              |>.intervalIntegrable)
          rw [hsub, sub_mul]
  have hswap : (∫ t in a..b, ∫ s in a..b, G t s) = ∫ s in a..b, ∫ t in a..b, G t s := by
    simp_rw [intervalIntegral.integral_of_le hab]
    exact integral_integral_swap hGi
  rw [← intervalIntegral.integral_congr hleft, hswap,
    intervalIntegral.integral_congr hright,
    intervalIntegral.integral_sub (hf.const_mul (φ b))
      (hf.continuousOn_mul (by rwa [uIcc_of_le hab])),
    intervalIntegral.integral_const_mul]

end FubiniIBP

section WeakDivergenceIdentities

private lemma memLp_two_restrict_of_continuous {N : ℕ} {f : ℝ^[N] → ℝ} (hf : Continuous f)
    {K : Set ℝ^[N]} (hK : IsCompact K) : MemLp f 2 (volume.restrict K) := by
  have : IsFiniteMeasure ((volume : Measure ℝ^[N]).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable B (ae_restrict_of_forall_mem hK.measurableSet hB)

private lemma hasWeakLineDerivOn_mul_of_cont_memLp2 {N : ℕ} {v : ℝ^[N]}
    {f f' g g' : ℝ^[N] → ℝ}
    (hf_wd : HasWeakLineDerivOn volume ⊤Ω[N] f f' v)
    (hg_wd : HasWeakLineDerivOn volume ⊤Ω[N] g g' v)
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf'_loc : ∀ K : Set ℝ^[N], IsCompact K → MemLp f' 2 (volume.restrict K))
    (hg'_loc : ∀ K : Set ℝ^[N], IsCompact K → MemLp g' 2 (volume.restrict K)) :
    HasWeakLineDerivOn volume ⊤Ω[N] (fun x ↦ f x * g x) (fun x ↦ f' x * g x + f x * g' x) v := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact hf_wd.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2) (q := 2) (q' := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [ENNReal.inv_two_add_inv_two]) (by rw [ENNReal.inv_two_add_inv_two])
    (by rw [ENNReal.inv_two_add_inv_two]) hg_wd
    (fun K hK _ ↦ memLp_two_restrict_of_continuous hf_cont hK)
    (fun K hK _ ↦ hf'_loc K hK)
    (fun K hK _ ↦ memLp_two_restrict_of_continuous hg_cont hK)
    (fun K hK _ ↦ hg'_loc K hK)

private lemma hasWeakLineDerivOn_coord {N : ℕ} (k i : Fin N) :
    HasWeakLineDerivOn volume ⊤Ω[N] (fun x : ℝ^[N] ↦ x k)
      (fun _ ↦ if k = i then (1 : ℝ) else 0) (PiLp.single 2 i (1 : ℝ)) := by
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.locallyIntegrable.locallyIntegrableOn _)
    (continuous_const.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
  have hfd := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := x)
  have hld := hfd.hasLineDerivAt (PiLp.single 2 i (1 : ℝ))
  have hval : (EuclideanSpace.proj (𝕜 := ℝ) k) (PiLp.single 2 i (1 : ℝ)) =
      if k = i then 1 else 0 := by
    simp [PiLp.single_apply]
  rwa [hval] at hld

private lemma hasWeakLineDerivOn_u_coord {N : ℕ} {u : ℝ^[N] → ℝ} (hu : ContDiff ℝ 1 u)
    (i : Fin N) :
    HasWeakLineDerivOn volume ⊤Ω[N] u
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (PiLp.single 2 i (1 : ℝ)) := by
  have h0 := hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := ⊤Ω[N]) hu.contDiffOn
  exact (h0.hasWeakLineDerivOn (PiLp.single 2 i (1 : ℝ))).congr_ae_deriv
    (Eventually.of_forall fun _ ↦ by simp only [innerSL_apply_apply, inner_gradient_left])

private lemma norm_gradient_sq_eq_sum_fderiv_sq {N : ℕ} {u : ℝ^[N] → ℝ} (x : ℝ^[N]) :
    ‖∇ u x‖ ^ 2 = ∑ k : Fin N, (fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (∇ u x) k = fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) := by
    have h0 : (∇ u x) k = ⟪∇ u x, PiLp.single 2 k (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [h0, inner_gradient_left]
  rw [hk, Real.norm_eq_abs, sq_abs]

private lemma inner_x_gradient_eq_sum {N : ℕ} {u : ℝ^[N] → ℝ} (x : ℝ^[N]) :
    ⟪x, ∇ u x⟫_ℝ = ∑ k : Fin N, x k * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (∇ u x) k = fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) := by
    have h0 : (∇ u x) k = ⟪∇ u x, PiLp.single 2 k (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [h0, inner_gradient_left]
  rw [hk, RCLike.inner_apply]; simp [mul_comm]

/-- Ball Poincaré inequality ($N \ge 2$) for $u \in C^1(\mathbb{R}^N)$ on $B_r(0)$. -/
theorem poincare_ball_ineq {N : ℕ} (hN : 2 ≤ N) {u : ℝ^[N] → ℝ} (hu : ContDiff ℝ 1 u)
    {r : ℝ} (hr : 0 < r) :
    ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 ≤
      r * (r ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, u (r • ω.val) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere) +
      r ^ 2 * ∫ x in ball (0 : ℝ^[N]) r, ‖∇ u x‖ ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  have hu_c : Continuous u := hu.continuous
  have hgu_c : Continuous (∇ u) := continuous_gradient_of_contDiff hu
  set F : ℝ^[N] → ℝ^[N] := fun x ↦ u x ^ 2 • x
  have hF_cont : Continuous F := (hu_c.pow 2).smul continuous_id
  have hwd_F : ∀ i : Fin N, HasWeakLineDerivOn volume ⊤Ω[N] (fun x ↦ F x i)
      (fun x ↦ u x ^ 2 + 2 * u x * fderiv ℝ u x (PiLp.single 2 i (1 : ℝ)) * x i)
      (PiLp.single 2 i (1 : ℝ)) := fun i ↦ by
    have hdu := hasWeakLineDerivOn_u_coord hu i
    have hdu_c : Continuous (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) :=
      (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hu2 := hasWeakLineDerivOn_mul_of_cont_memLp2 hdu hdu hu_c hu_c
      (fun _ hK ↦ memLp_two_restrict_of_continuous hdu_c hK)
      (fun _ hK ↦ memLp_two_restrict_of_continuous hdu_c hK)
    have hprod := hasWeakLineDerivOn_mul_of_cont_memLp2 hu2 (hasWeakLineDerivOn_coord i i)
      (hu_c.mul hu_c) (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      (fun _ hK ↦ memLp_two_restrict_of_continuous
        ((hdu_c.mul hu_c).add (hu_c.mul hdu_c)) hK)
      (fun _ hK ↦ memLp_two_restrict_of_continuous continuous_const hK)
    refine (hprod.congr_ae (Eventually.of_forall fun x ↦ by
      simp only [F, PiLp.smul_apply, smul_eq_mul, sq])).congr_ae_deriv
        (Eventually.of_forall fun x ↦ ?_)
    simp only [ite_true]; ring
  have hdiv := radial_divergence_ball_of_coord_weak_derivs hN1 hF_cont hwd_F hr
  have hflux : r ^ (N - 1) *
      (∫ ω : sphere (0 : ℝ^[N]) 1, ⟪F (r • ω.val), ω.val⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere) =
      r * (r ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, u (r • ω.val) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere) := by
    have hin : ∀ ω : sphere (0 : ℝ^[N]) 1, ⟪F (r • ω.val), ω.val⟫_ℝ = r * u (r • ω.val) ^ 2 :=
        fun ω ↦ by
      dsimp only [F]
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp ω.property]; ring
    simp_rw [hin, integral_const_mul]; ring
  have hsum : (fun x : ℝ^[N] ↦ ∑ i : Fin N,
        (u x ^ 2 + 2 * u x * fderiv ℝ u x (PiLp.single 2 i (1 : ℝ)) * x i)) =
      fun x ↦ (N : ℝ) * u x ^ 2 + 2 * (u x * ⟪x, ∇ u x⟫_ℝ) := by
    ext x
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inner_x_gradient_eq_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hflux, hsum] at hdiv
  have hi_u2 : IntegrableOn (fun x : ℝ^[N] ↦ u x ^ 2) (ball 0 r) volume :=
    ((hu_c.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have hi_g2 : IntegrableOn (fun x : ℝ^[N] ↦ ‖∇ u x‖ ^ 2) (ball 0 r) volume :=
    ((hgu_c.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have hi_cross : IntegrableOn (fun x : ℝ^[N] ↦ 2 * (u x * ⟪x, ∇ u x⟫_ℝ)) (ball 0 r) volume := by
    have hc : Continuous (fun x : ℝ^[N] ↦ 2 * (u x * ⟪x, ∇ u x⟫_ℝ)) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  rw [integral_add (hi_u2.const_mul (N : ℝ)) hi_cross, integral_const_mul] at hdiv
  have hpt : ∀ x ∈ ball (0 : ℝ^[N]) r,
      -(2 * (u x * ⟪x, ∇ u x⟫_ℝ)) ≤ u x ^ 2 + r ^ 2 * ‖∇ u x‖ ^ 2 := fun x hx ↦ by
    have hxr : ‖x‖ ≤ r := le_of_lt (mem_ball_zero_iff.mp hx)
    have hcs : |u x * ⟪x, ∇ u x⟫_ℝ| ≤ |u x| * (r * ‖∇ u x‖) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_real_inner_le_norm x (∇ u x)).trans
        (mul_le_mul_of_nonneg_right hxr (norm_nonneg _))
    have ham : 2 * (|u x| * (r * ‖∇ u x‖)) ≤ u x ^ 2 + r ^ 2 * ‖∇ u x‖ ^ 2 := by
      nlinarith [sq_nonneg (|u x| - r * ‖∇ u x‖), sq_abs (u x)]
    linarith [neg_abs_le (u x * ⟪x, ∇ u x⟫_ℝ)]
  have hbound : -(∫ x in ball (0 : ℝ^[N]) r, 2 * (u x * ⟪x, ∇ u x⟫_ℝ)) ≤
      (∫ x in ball (0 : ℝ^[N]) r, u x ^ 2) + r ^ 2 * (∫ x in ball (0 : ℝ^[N]) r, ‖∇ u x‖ ^ 2) := by
    rw [← integral_neg, ← integral_const_mul, ← integral_add hi_u2 (hi_g2.const_mul (r ^ 2))]
    exact setIntegral_mono_on hi_cross.neg (hi_u2.add (hi_g2.const_mul (r ^ 2)))
      measurableSet_ball hpt
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hu2_nn : 0 ≤ ∫ x in ball (0 : ℝ^[N]) r, u x ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  nlinarith

/-- Green identity on $B_r(0)$ for $u \in C^1(\mathbb{R}^N)$ with $L^2$ weak Hessian. -/
theorem green_ball_identity {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0 : ℝ^[N]) r, ‖∇ u x‖ ^ 2) +
      (∫ x in ball (0 : ℝ^[N]) r, u x * ∑ i : Fin N, g i i x) =
      r ^ (N - 1) * ∫ ω : sphere (0 : ℝ^[N]) 1,
        u (r • ω.val) * ⟪∇ u (r • ω.val), ω.val⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere := by
  have hu_c : Continuous u := hu.continuous
  have hgu_c : Continuous (∇ u) := continuous_gradient_of_contDiff hu
  set F : ℝ^[N] → ℝ^[N] := fun x ↦ u x • ∇ u x
  have hF_cont : Continuous F := hu_c.smul hgu_c
  have hwd_F : ∀ i : Fin N, HasWeakLineDerivOn volume ⊤Ω[N] (fun x ↦ F x i)
      (fun x ↦ (fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) ^ 2 + u x * g i i x)
      (PiLp.single 2 i (1 : ℝ)) := fun i ↦ by
    have hdu := hasWeakLineDerivOn_u_coord hu i
    have hdu_c : Continuous (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) :=
      (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hprod := hasWeakLineDerivOn_mul_of_cont_memLp2 hdu (hg_wd i i) hu_c hdu_c
      (fun _ hK ↦ memLp_two_restrict_of_continuous hdu_c hK)
      (fun _ _ ↦ (hg_mem i i).mono_measure Measure.restrict_le_self)
    refine (hprod.congr_ae (Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv
      (Eventually.of_forall fun x ↦ by ring)
    have hk : (∇ u x) i = fderiv ℝ u x (PiLp.single 2 i (1 : ℝ)) := by
      have h0 : (∇ u x) i = ⟪∇ u x, PiLp.single 2 i (1 : ℝ)⟫_ℝ := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [h0, inner_gradient_left]
    simp only [F, PiLp.smul_apply, smul_eq_mul, hk]
  have hdiv := radial_divergence_ball_of_coord_weak_derivs hN hF_cont hwd_F hr
  have hflux : ∀ ω : sphere (0 : ℝ^[N]) 1,
      ⟪F (r • ω.val), ω.val⟫_ℝ = u (r • ω.val) * ⟪∇ u (r • ω.val), ω.val⟫_ℝ := fun ω ↦ by
    dsimp only [F]; rw [real_inner_smul_left]
  simp_rw [hflux] at hdiv
  have hsum : (fun x : ℝ^[N] ↦ ∑ i : Fin N,
        ((fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) ^ 2 + u x * g i i x)) =
      fun x ↦ ‖∇ u x‖ ^ 2 + u x * ∑ i : Fin N, g i i x := by
    ext x
    rw [Finset.sum_add_distrib, ← norm_gradient_sq_eq_sum_fderiv_sq, ← Finset.mul_sum]
  rw [hsum] at hdiv
  have hi1 : IntegrableOn (fun x : ℝ^[N] ↦ ‖∇ u x‖ ^ 2) (ball 0 r) volume :=
    ((hgu_c.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have hi2 : IntegrableOn (fun x : ℝ^[N] ↦ u x * ∑ i : Fin N, g i i x) (ball 0 r) volume := by
    have hu_m : MemLp u 2 (volume.restrict (ball (0 : ℝ^[N]) r)) :=
      (memLp_two_restrict_of_continuous hu_c (isCompact_closedBall 0 r)).mono_measure
        (Measure.restrict_mono ball_subset_closedBall le_rfl)
    have hg_m : MemLp (fun x ↦ ∑ i : Fin N, g i i x) 2 (volume.restrict (ball (0 : ℝ^[N]) r)) :=
      (memLp_finsetSum Finset.univ fun i _ ↦ hg_mem i i).mono_measure Measure.restrict_le_self
    exact hu_m.integrable_mul hg_m
  rwa [integral_add hi1 hi2] at hdiv

/-- Radial derivative of the unweighted spherical $L^2$ norm
$h(r) = \int_{S^{N-1}} u(r\omega)^2\,d\sigma$. -/
theorem hasDerivAt_sphere_sq_integral {N : ℕ} {u : ℝ^[N] → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦
        ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.val) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere)
      (2 * ∫ ω : sphere (0 : ℝ^[N]) 1,
        u (r • ω.val) * ⟪∇ u (r • ω.val), ω.val⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere) r := by
  have hu_c : Continuous u := hu.continuous
  have hgu_c : Continuous (∇ u) := continuous_gradient_of_contDiff hu
  obtain ⟨Bu, hBu⟩ := (isCompact_closedBall (0 : ℝ^[N]) (|r| + 1)).exists_bound_of_continuousOn
    hu_c.continuousOn
  obtain ⟨Bg, hBg⟩ := (isCompact_closedBall (0 : ℝ^[N]) (|r| + 1)).exists_bound_of_continuousOn
    hgu_c.continuousOn
  have hF_cont : ∀ t : ℝ, Continuous (fun ω : sphere (0 : ℝ^[N]) 1 ↦ u (t • ω.val) ^ 2) :=
      fun t ↦ by
    fun_prop
  have hF'_cont : Continuous (fun ω : sphere (0 : ℝ^[N]) 1 ↦
      2 * u (r • ω.val) * ⟪∇ u (r • ω.val), ω.val⟫_ℝ) := by fun_prop
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ^[N]).toSphere)
    (F := fun t (ω : sphere (0 : ℝ^[N]) 1) ↦ u (t • ω.val) ^ 2)
    (F' := fun t (ω : sphere (0 : ℝ^[N]) 1) ↦ 2 * u (t • ω.val) * ⟪∇ u (t • ω.val), ω.val⟫_ℝ)
    (bound := fun _ ↦ 2 * max Bu 0 * max Bg 0)
    (closedBall_mem_nhds r zero_lt_one)
    (Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
    ((hF_cont r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF'_cont.aestronglyMeasurable
    (Eventually.of_forall fun ω t ht ↦ by
      have hmem : t • ω.val ∈ closedBall (0 : ℝ^[N]) (|r| + 1) := by
        rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp ω.property, mul_one,
          Real.norm_eq_abs]
        have hdist : |t - r| ≤ 1 := by simpa [Real.dist_eq] using mem_closedBall.mp ht
        linarith [abs_sub_abs_le_abs_sub t r]
      have h1 : ‖u (t • ω.val)‖ ≤ max Bu 0 := (hBu _ hmem).trans (le_max_left _ _)
      have h2 : ‖⟪∇ u (t • ω.val), ω.val⟫_ℝ‖ ≤ max Bg 0 := by
        calc ‖⟪∇ u (t • ω.val), ω.val⟫_ℝ‖ ≤ ‖∇ u (t • ω.val)‖ * ‖ω.val‖ := norm_inner_le_norm _ _
          _ = ‖∇ u (t • ω.val)‖ := by rw [mem_sphere_zero_iff_norm.mp ω.property, mul_one]
          _ ≤ max Bg 0 := (hBg _ hmem).trans (le_max_left _ _)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num)]
      have h3 : 2 * ‖u (t • ω.val)‖ ≤ 2 * max Bu 0 := by linarith
      exact mul_le_mul h3 h2 (norm_nonneg _) (by positivity))
    (integrable_const _)
    (Eventually.of_forall fun ω t _ ↦ by
      have hpath : HasDerivAt (fun s : ℝ ↦ s • ω.val) ω.val t := by
        simpa using (hasDerivAt_id t).smul_const ω.val
      have hcomp : HasDerivAt (fun s : ℝ ↦ u (s • ω.val)) (⟪∇ u (t • ω.val), ω.val⟫_ℝ) t := by
        have hfd := (hu.differentiable one_ne_zero (t • ω.val)).hasFDerivAt
        simpa only [Function.comp_def, inner_gradient_left] using hfd.comp_hasDerivAt t hpath
      have hmul : HasDerivAt (fun s : ℝ ↦ u (s • ω.val) ^ 2)
          (⟪∇ u (t • ω.val), ω.val⟫_ℝ * u (t • ω.val) +
              u (t • ω.val) * ⟪∇ u (t • ω.val), ω.val⟫_ℝ) t :=
        (hcomp.mul hcomp).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by dsimp only [Pi.mul_apply]; ring)
      exact hmul.congr_deriv (by ring))
  have hsimp : (∫ ω : sphere (0 : ℝ^[N]) 1,
      2 * u (r • ω.val) * ⟪∇ u (r • ω.val), ω.val⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere) =
      2 * ∫ ω : sphere (0 : ℝ^[N]) 1,
        u (r • ω.val) * ⟪∇ u (r • ω.val), ω.val⟫_ℝ ∂(volume : Measure ℝ^[N]).toSphere := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  simpa only [hsimp] using hder.2

/-- Radial derivative of the weighted spherical energy
$H(r) = r^{N-1} \int_{S^{N-1}} u(r\omega)^2\,d\sigma$:
$$H'(r) = \frac{N - 1}{r} H(r) + 2 D(r).$$ -/
theorem hasDerivAt_weighted_sphere_sq_integral {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ t ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, u (t • ω.val) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere)
      (((N - 1 : ℕ) : ℝ) / r * (r ^ (N - 1) *
          ∫ ω : sphere (0 : ℝ^[N]) 1, u (r • ω.val) ^ 2 ∂(volume : Measure ℝ^[N]).toSphere) +
        2 * ((∫ x in ball (0 : ℝ^[N]) r, ‖∇ u x‖ ^ 2) +
          (∫ x in ball (0 : ℝ^[N]) r, u x * ∑ i : Fin N, g i i x))) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (N - 1)) (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)) r :=
    hasDerivAt_pow (N - 1) r
  have h2 := hasDerivAt_sphere_sq_integral hu r
  have hprod := h1.mul h2
  have hgreen := green_ball_identity hN hu hg_mem hg_wd hr
  refine hprod.congr_deriv ?_
  rw [hgreen]
  cases hNm : N - 1 with
  | zero => simp
  | succ k =>
    have hpow : r ^ (k + 1) = r * r ^ k := by rw [pow_succ']
    simp only [Nat.add_sub_cancel]
    field_simp [hr.ne']
    rw [hpow]; ring

private lemma rellich_component_weak_deriv {N : ℕ}
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (i : Fin N) :
    HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x : ℝ^[N] ↦ (‖∇ u x‖ ^ 2 • x - (2 * ⟪x, ∇ u x⟫_ℝ) • ∇ u x) i)
      (fun x : ℝ^[N] ↦
        (∑ k : Fin N,
          ((2 * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) * g k i x) * x i +
            (fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) ^ 2)) -
        2 * ∑ k : Fin N,
          (((if k = i then (1 : ℝ) else 0) * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) +
              x k * g k i x) * fderiv ℝ u x (PiLp.single 2 i (1 : ℝ)) +
            (x k * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) * g i i x))
      (PiLp.single 2 i (1 : ℝ)) := by
  have hdu_c : ∀ k : Fin N, Continuous (fun x : ℝ^[N] ↦ fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) :=
    fun k ↦ (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have htermA : ∀ k : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ (fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) ^ 2 * x i)
      (fun x ↦ (2 * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) * g k i x) * x i +
        (fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) ^ 2)
      (PiLp.single 2 i (1 : ℝ)) := fun k ↦ by
    have hsq := hasWeakLineDerivOn_mul_of_cont_memLp2 (hg_wd k i) (hg_wd k i) (hdu_c k) (hdu_c k)
      (fun _ _ ↦ (hg_mem k i).mono_measure Measure.restrict_le_self)
      (fun _ _ ↦ (hg_mem k i).mono_measure Measure.restrict_le_self)
    have hsq' : HasWeakLineDerivOn volume ⊤Ω[N]
        (fun x ↦ (fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) ^ 2)
        (fun x ↦ 2 * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) * g k i x)
        (PiLp.single 2 i (1 : ℝ)) :=
      (hsq.congr_ae (Eventually.of_forall fun _ ↦ by ring)).congr_ae_deriv
        (Eventually.of_forall fun _ ↦ by ring)
    have hmem_sq' : ∀ K : Set ℝ^[N], IsCompact K →
        MemLp (fun x ↦ 2 * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) * g k i x) 2
          (volume.restrict K) := fun K hK ↦ by
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hdu_c k).continuousOn
      have hgK : MemLp (g k i) 2 (volume.restrict K) :=
        (hg_mem k i).mono_measure Measure.restrict_le_self
      refine (hgK.const_mul (2 * max B 0)).mono
        (((continuous_const.mul (hdu_c k)).aestronglyMeasurable).mul hgK.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [norm_mul, norm_mul, norm_mul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * max B 0),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hbx : ‖fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))‖ ≤ max B 0 :=
        (hB x hx).trans (le_max_left _ _)
      nlinarith [norm_nonneg (g k i x)]
    have hprod := hasWeakLineDerivOn_mul_of_cont_memLp2 hsq' (hasWeakLineDerivOn_coord i i)
      ((hdu_c k).pow 2) (EuclideanSpace.proj (𝕜 := ℝ) i).continuous hmem_sq'
      (fun _ hK ↦ memLp_two_restrict_of_continuous continuous_const hK)
    exact hprod.congr_ae_deriv (Eventually.of_forall fun x ↦ by simp only [ite_true]; ring)
  have htermB : ∀ k : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ (x k * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) *
        fderiv ℝ u x (PiLp.single 2 i (1 : ℝ)))
      (fun x ↦ ((if k = i then (1 : ℝ) else 0) * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) +
          x k * g k i x) * fderiv ℝ u x (PiLp.single 2 i (1 : ℝ)) +
        (x k * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) * g i i x)
      (PiLp.single 2 i (1 : ℝ)) := fun k ↦ by
    have hxk := hasWeakLineDerivOn_mul_of_cont_memLp2 (hasWeakLineDerivOn_coord k i) (hg_wd k i)
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous (hdu_c k)
      (fun _ hK ↦ memLp_two_restrict_of_continuous continuous_const hK)
      (fun _ _ ↦ (hg_mem k i).mono_measure Measure.restrict_le_self)
    have hmem_xk' : ∀ K : Set ℝ^[N], IsCompact K →
        MemLp (fun x ↦ (if k = i then (1 : ℝ) else 0) * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) +
          x k * g k i x) 2 (volume.restrict K) := fun K hK ↦ by
      have h1 : MemLp (fun x : ℝ^[N] ↦
          (if k = i then (1 : ℝ) else 0) * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)))
          2 (volume.restrict K) :=
        memLp_two_restrict_of_continuous (continuous_const.mul (hdu_c k)) hK
      obtain ⟨B, hB⟩ :=
        hK.exists_bound_of_continuousOn (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn
      have hgK : MemLp (g k i) 2 (volume.restrict K) :=
        (hg_mem k i).mono_measure Measure.restrict_le_self
      have h2 : MemLp (fun x : ℝ^[N] ↦ x k * g k i x) 2 (volume.restrict K) := by
        refine (hgK.const_mul (max B 0)).mono
          (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable).mul
            hgK.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
        exact mul_le_mul_of_nonneg_right ((hB x hx).trans (le_max_left _ _)) (norm_nonneg _)
      exact h1.add h2
    exact hasWeakLineDerivOn_mul_of_cont_memLp2 hxk (hg_wd i i)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.mul (hdu_c k)) (hdu_c i) hmem_xk'
      (fun _ _ ↦ (hg_mem i i).mono_measure Measure.restrict_le_self)
  have hsumA : HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ ∑ k : Fin N, (fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) ^ 2 * x i)
      (fun x ↦ ∑ k : Fin N, ((2 * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) * g k i x) * x i +
        (fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) ^ 2))
      (PiLp.single 2 i (1 : ℝ)) := by
    have h := HasWeakLineDerivOn.sum (s := Finset.univ) fun k _ ↦ htermA k
    exact (h.congr_ae (Eventually.of_forall fun _ ↦ by simp)).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp)
  have hsumB : HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ ∑ k : Fin N, (x k * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) *
        fderiv ℝ u x (PiLp.single 2 i (1 : ℝ)))
      (fun x ↦ ∑ k : Fin N, (((if k = i then (1 : ℝ) else 0) *
          fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) + x k * g k i x) *
          fderiv ℝ u x (PiLp.single 2 i (1 : ℝ)) +
        (x k * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) * g i i x))
      (PiLp.single 2 i (1 : ℝ)) := by
    have h := HasWeakLineDerivOn.sum (s := Finset.univ) fun k _ ↦ htermB k
    exact (h.congr_ae (Eventually.of_forall fun _ ↦ by simp)).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp)
  have hcomb := hsumA.sub (hsumB.const_smul (2 : ℝ))
  refine (hcomb.congr_ae (Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv
    (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
  have hi : (∇ u x) i = fderiv ℝ u x (PiLp.single 2 i (1 : ℝ)) := by
    have h0 : (∇ u x) i = ⟪∇ u x, PiLp.single 2 i (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [h0, inner_gradient_left]
  simp only [Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hi,
    norm_gradient_sq_eq_sum_fderiv_sq, inner_x_gradient_eq_sum, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Rellich identity on $B_r(0)$ for $u \in C^1(\mathbb{R}^N)$ with symmetric $L^2$ weak Hessian. -/
theorem rellich_ball_identity {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (hg_symm : ∀ i j : Fin N, g i j =ᵐ[volume] g j i)
    {r : ℝ} (hr : 0 < r) :
    r * (r ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1, ‖∇ u (r • ω.val)‖ ^ 2 ∂(volume : Measure ℝ^[N]).toSphere) =
    ((N : ℝ) - 2) * (∫ x in ball (0 : ℝ^[N]) r, ‖∇ u x‖ ^ 2) +
    2 * r * (r ^ (N - 1) *
      ∫ ω : sphere (0 : ℝ^[N]) 1,
        ⟪∇ u (r • ω.val), ω.val⟫_ℝ ^ 2 ∂(volume : Measure ℝ^[N]).toSphere) -
    2 * (∫ x in ball (0 : ℝ^[N]) r, ⟪x, ∇ u x⟫_ℝ * ∑ i : Fin N, g i i x) := by
  have hgu_c : Continuous (∇ u) := continuous_gradient_of_contDiff hu
  set F : ℝ^[N] → ℝ^[N] := fun x ↦ ‖∇ u x‖ ^ 2 • x - (2 * ⟪x, ∇ u x⟫_ℝ) • ∇ u x
  have hF_cont : Continuous F := by dsimp only [F]; fun_prop
  have hdiv := radial_divergence_ball_of_coord_weak_derivs hN hF_cont
    (fun i ↦ rellich_component_weak_deriv hu hg_mem hg_wd i) hr
  have hsymm_all : ∀ᵐ x : ℝ^[N], ∀ i k : Fin N, g i k x = g k i x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k; exact hg_symm i k
  have hae_div : (fun x : ℝ^[N] ↦ ∑ i : Fin N,
        ((∑ k : Fin N,
          ((2 * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) * g k i x) * x i +
            (fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) ^ 2)) -
        2 * ∑ k : Fin N,
          (((if k = i then (1 : ℝ) else 0) * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)) +
              x k * g k i x) * fderiv ℝ u x (PiLp.single 2 i (1 : ℝ)) +
            (x k * fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))) * g i i x))) =ᵐ[volume]
      fun x ↦ ((N : ℝ) - 2) * ‖∇ u x‖ ^ 2 - 2 * (⟪x, ∇ u x⟫_ℝ * ∑ i : Fin N, g i i x) := by
    refine hsymm_all.mono fun x hsym ↦ ?_
    dsimp only
    set p : Fin N → ℝ := fun k ↦ fderiv ℝ u x (PiLp.single 2 k (1 : ℝ))
    have hA : ∑ i : Fin N, ∑ k : Fin N, ((2 * p k * g k i x) * x i + p k ^ 2) =
        (∑ i : Fin N, ∑ k : Fin N, 2 * p k * g k i x * x i) + (N : ℝ) * ‖∇ u x‖ ^ 2 := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, norm_gradient_sq_eq_sum_fderiv_sq]
      dsimp only [p]
    have hB1 : ∑ i : Fin N, ∑ k : Fin N,
        (if k = i then (1 : ℝ) else 0) * p k * p i = ‖∇ u x‖ ^ 2 := by
      rw [norm_gradient_sq_eq_sum_fderiv_sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [p]; simp [sq]
    have hB2 : ∑ i : Fin N, ∑ k : Fin N, x k * g k i x * p i =
        ∑ i : Fin N, ∑ k : Fin N, p k * g k i x * x i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hsym i k]; ring
    have hB3 : ∑ i : Fin N, ∑ k : Fin N, (x k * p k) * g i i x =
        ⟪x, ∇ u x⟫_ℝ * ∑ i : Fin N, g i i x := by
      rw [inner_x_gradient_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul]
    have hB : ∑ i : Fin N, 2 * ∑ k : Fin N,
        (((if k = i then (1 : ℝ) else 0) * p k + x k * g k i x) * p i +
          (x k * p k) * g i i x) =
        2 * ‖∇ u x‖ ^ 2 + 2 * (∑ i : Fin N, ∑ k : Fin N, p k * g k i x * x i) +
          2 * (⟪x, ∇ u x⟫_ℝ * ∑ i : Fin N, g i i x) := by
      have hexp : ∀ i : Fin N,
          2 * ∑ k : Fin N, (((if k = i then (1 : ℝ) else 0) * p k + x k * g k i x) * p i +
            (x k * p k) * g i i x) =
          2 * (∑ k : Fin N, (if k = i then (1 : ℝ) else 0) * p k * p i) +
          2 * (∑ k : Fin N, x k * g k i x * p i) +
          2 * (∑ k : Fin N, (x k * p k) * g i i x) := fun i ↦ by
        simp_rw [add_mul, Finset.sum_add_distrib]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hB1, hB2, hB3]
    have h2A : (∑ i : Fin N, ∑ k : Fin N, 2 * p k * g k i x * x i) =
        2 * (∑ i : Fin N, ∑ k : Fin N, p k * g k i x * x i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_sub_distrib, hA, hB, h2A]; ring
  rw [setIntegral_congr_ae measurableSet_ball
    (hae_div.mono fun x hx _ ↦ hx)] at hdiv
  have hi1 : IntegrableOn (fun x : ℝ^[N] ↦ ((N : ℝ) - 2) * ‖∇ u x‖ ^ 2) (ball 0 r) volume := by
    have hc : Continuous (fun x : ℝ^[N] ↦ ((N : ℝ) - 2) * ‖∇ u x‖ ^ 2) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have hi2 : IntegrableOn (fun x : ℝ^[N] ↦ 2 * (⟪x, ∇ u x⟫_ℝ * ∑ i : Fin N, g i i x))
      (ball 0 r) volume := by
    have hc1 : Continuous (fun x : ℝ^[N] ↦ 2 * ⟪x, ∇ u x⟫_ℝ) := by fun_prop
    have h1 : MemLp (fun x : ℝ^[N] ↦ 2 * ⟪x, ∇ u x⟫_ℝ) 2 (volume.restrict (ball (0 : ℝ^[N]) r)) :=
      (memLp_two_restrict_of_continuous hc1 (isCompact_closedBall 0 r)).mono_measure
        (Measure.restrict_mono ball_subset_closedBall le_rfl)
    have h2 : MemLp (fun x ↦ ∑ i : Fin N, g i i x) 2 (volume.restrict (ball (0 : ℝ^[N]) r)) :=
      (memLp_finsetSum Finset.univ fun i _ ↦ hg_mem i i).mono_measure Measure.restrict_le_self
    exact (h1.integrable_mul h2).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul] at hdiv
  have hflux : ∀ ω : sphere (0 : ℝ^[N]) 1,
      ⟪F (r • ω.val), ω.val⟫_ℝ =
        r * ‖∇ u (r • ω.val)‖ ^ 2 - 2 * r * ⟪∇ u (r • ω.val), ω.val⟫_ℝ ^ 2 := fun ω ↦ by
    dsimp only [F]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp ω.property,
      real_inner_comm ω.val (∇ u (r • ω.val))]
    ring
  simp_rw [hflux] at hdiv
  have hs1 : Integrable (fun ω : sphere (0 : ℝ^[N]) 1 ↦ r * ‖∇ u (r • ω.val)‖ ^ 2)
      (volume : Measure ℝ^[N]).toSphere := by
    have hc : Continuous (fun ω : sphere (0 : ℝ^[N]) 1 ↦ r * ‖∇ u (r • ω.val)‖ ^ 2) := by fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs2 : Integrable (fun ω : sphere (0 : ℝ^[N]) 1 ↦ 2 * r * ⟪∇ u (r • ω.val), ω.val⟫_ℝ ^ 2)
      (volume : Measure ℝ^[N]).toSphere := by
    have hc : Continuous (fun ω : sphere (0 : ℝ^[N]) 1 ↦
        2 * r * ⟪∇ u (r • ω.val), ω.val⟫_ℝ ^ 2) := by fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hs1 hs2, integral_const_mul, integral_const_mul] at hdiv
  linarith

end WeakDivergenceIdentities

end TauCeti
