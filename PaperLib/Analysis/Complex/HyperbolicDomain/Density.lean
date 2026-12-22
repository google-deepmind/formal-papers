/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HyperbolicDomain.Basic
public import Mathlib.Basic.ENNReal.Basic
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import PaperLib.Analysis.Complex.SchwarzianZero
import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
import PaperLib.Analysis.CoronaCauchyBeltrami.TransitiveAut
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Basic.ENNReal.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Rotation
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.Instances.UniversalCover
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Homeomorph

/-!
# Poincaré Hyperbolic Density, Schwarzian Norm, and Inner Radius on Planar Domains

This module develops the infinitesimal Poincaré hyperbolic density `Complex.hyperbolicDensity` on
hyperbolic planar domains `Ω ⊆ ℂ`, the twice-punctured plane hyperbolicity criterion, conformal
invariance and domain monotonicity of `hyperbolicDensity`, the holomorphic Schwarzian norm
`Complex.schwarzianNorm` in `ℝ≥0∞`, and the univalence inner radius `Complex.innerRadius`,
including Möbius invariance, finite-puncture monotonicity, and Hille's upper bound `σ(𝔻) ≤ 2`.

## Main declarations

* `Complex.isConnected_sdiff_finset`, `Complex.isHyperbolicDomain_of_omits_two_points`,
  `Complex.isHyperbolicDomain_compl_pair`: finite-puncture connectedness and hyperbolicity of
  connected open sets omitting two points.
* `Complex.hyperbolicDensity`, `Complex.hyperbolicDensity_def`,
  `Complex.hyperbolicDensity_eq_zero_of_notMem`,
  `Complex.hyperbolicDensity_eq_inv_norm_deriv_zero`,
  `Complex.hyperbolicDensity_pos`, `Complex.hyperbolicDensity_nonneg`,
  `Complex.hyperbolicDensity_comp_covering`, `Complex.hyperbolicDensity_ball_zero_one`,
  `Complex.hyperbolicDensity_le_of_mapsTo`, `Complex.hyperbolicDensity_le_of_subset`,
  `Complex.hyperbolicDensity_comp_bijOn`, `Complex.isHyperbolicDomain_of_bijOn`,
  `Complex.isHyperbolicDomain_image_moebius`: Poincaré density and Schwarz–Pick monotonicity.
* `Complex.schwarzianNorm`, `Complex.schwarzianNorm_def`, `Complex.schwarzianNorm_le_iff`,
  `Complex.schwarzianNorm_ball_le_iff`, `Complex.schwarzianNorm_mono`,
  `Complex.schwarzianNorm_comp_bijOn`: Schwarzian norm on hyperbolic domains.
* `Complex.innerRadius`, `Complex.innerRadius_def`,
  `Complex.injOn_of_schwarzianNorm_lt_innerRadius`, `Complex.innerRadius_congr_moebius`,
  `Complex.innerRadius_sdiff_le`, `Complex.innerRadius_ball_zero_one_le_two`: inner radius of
  univalence and Hille's upper bound `σ(𝔻) ≤ 2`.

## References

* Iason Efraimidis, Rodrigo Hernández, *Harmonic mappings, univalence criteria and a theorem of
  Lehtinen*, arXiv:2604.00269 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Real UpperHalfPlane

namespace Complex

/-! ### Section 1: Finite-Puncture Connectedness and Twice-Punctured Hyperbolicity -/

private lemma nonempty_sdiff_finset_of_isOpen {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩne : Ω.Nonempty) (F : Finset ℂ) : (Ω \ (F : Set ℂ)).Nonempty := by
  obtain ⟨z, hz⟩ := hΩne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩo z hz
  let f : ℕ → ℂ := fun n ↦ z + ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have h1 : ((r / ((m : ℝ) + 2) : ℝ) : ℂ) = ((r / ((n : ℝ) + 2) : ℝ) : ℂ) := by
      linear_combination hmn
    have h2 : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) := Complex.ofReal_injective h1
    have h3 : ((m : ℝ) + 2) = (n : ℝ) + 2 := by
      have hr0 : r ≠ 0 := hr.ne'
      have hm : (m : ℝ) + 2 ≠ 0 := by positivity
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hr0, hm, hn] at h2
      linarith
    exact Nat.cast_injective (by linarith : (m : ℝ) = n)
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
  obtain ⟨w, ⟨n, rfl⟩, hwF⟩ := (hinf.sdiff F.finite_toSet).nonempty
  refine ⟨f n, hsub ?_, hwF⟩
  simp only [f, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < r / ((n : ℝ) + 2))]
  have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  exact div_lt_self hr hn

/-- Removing a finite set of points `F` from a nonempty connected open subset `Ω ⊆ ℂ` leaves a
connected open set. -/
theorem isConnected_sdiff_finset {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (F : Finset ℂ) : IsConnected (Ω \ (F : Set ℂ)) := by
  refine ⟨nonempty_sdiff_finset_of_isOpen hΩo hΩc.nonempty F, ?_⟩
  exact TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
    hΩo hΩc.isPreconnected F.finite_toSet.isClosed F.finite_toSet.isDiscrete

private lemma mdifferentiableAt_subtypeVal_opens (U : TopologicalSpace.Opens ℂ) (x : U) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → ℂ) x :=
  ((contMDiff_subtypeVal (n := ω) (U := U)).of_le
    (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero x

/-- **Twice-punctured plane hyperbolicity criterion**: any connected open subset `W ⊆ ℂ` omitting
two distinct complex points `a ≠ b` is a hyperbolic domain. -/
theorem isHyperbolicDomain_of_omits_two_points {W : Set ℂ} (hWo : IsOpen W) (hWc : IsConnected W)
    {a b : ℂ} (hab : a ≠ b) (ha : a ∉ W) (hb : b ∉ W) : IsHyperbolicDomain W := by
  let W_open : TopologicalSpace.Opens ℂ := ⟨W, hWo⟩
  obtain ⟨z₀, hz₀⟩ := hWc.nonempty
  let w₀ : W_open := ⟨z₀, hz₀⟩
  have : Nonempty W_open := ⟨w₀⟩
  have : PreconnectedSpace W_open := isPreconnected_iff_preconnectedSpace.mp hWc.isPreconnected
  have : LocallyPathConnectedSpace W_open :=
    _root_.ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) W_open
  have : TauCeti.SemilocallySimplyConnectedSpace W_open :=
    _root_.ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) W_open
  let U := TauCeti.UniversalCover w₀
  have hcov := TauCeti.UniversalCover.isCoveringMap w₀
  have : T2Space U := hcov.t2Space
  have : ConnectedSpace U := inferInstance
  have : SecondCountableTopology U := hcov.secondCountableTopology
  have hU_sc : TopologicalSpace.IsSimplyConnectedSpace U :=
    TopologicalSpace.isSimplyConnectedSpace_of_simplyConnectedSpace U
  have hU_nc : ¬ CompactSpace U := by
    intro hcomp
    have hW_comp : IsCompact W := by
      have him : (Subtype.val '' (TauCeti.UniversalCover.proj (x₀ := w₀) '' Set.univ)) = W := by
        rw [Set.image_univ, hcov.surjective.range_eq, Set.image_univ]
        exact Subtype.range_coe
      rw [← him]
      exact (isCompact_univ.image hcov.continuous).image continuous_subtypeVal
    have hW_univ : W = Set.univ := IsClopen.eq_univ ⟨hW_comp.isClosed, hWo⟩ hWc.nonempty
    exact ha (hW_univ ▸ Set.mem_univ a)
  rcases Complex.noncompact_uniformization_complex_or_upperHalfPlane U hU_sc hU_nc with
      hC | hH
  · obtain ⟨eC⟩ := hC
    exfalso
    let g : ℂ → ℂ := fun z ↦ (TauCeti.UniversalCover.proj (eC.symm z)).val
    have hg_diff : Differentiable ℂ g := fun z ↦ by
      have hproj : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (TauCeti.UniversalCover.proj (x₀ := w₀)) (eC.symm z) :=
        ((TauCeti.UniversalCover.contMDiff_proj (I := 𝓘(ℂ)) (n := ω) w₀).of_le
          (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero _
      exact mdifferentiableAt_iff_differentiableAt.mp <|
        ((mdifferentiableAt_subtypeVal_opens W_open _).comp _ hproj).comp z
          (eC.symm.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ω) |>.mdifferentiable one_ne_zero z)
    have hg_nc : ∃ z₁ z₂ : ℂ, g z₁ ≠ g z₂ := by
      obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hWo z₀ hz₀
      have hz₁ : z₀ + (r / 2 : ℝ) ∈ W := hr_sub (by
        simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
        linarith)
      obtain ⟨u₀, hu₀⟩ := hcov.surjective ⟨z₀, hz₀⟩
      obtain ⟨u₁, hu₁⟩ := hcov.surjective ⟨z₀ + (r / 2 : ℝ), hz₁⟩
      refine ⟨eC u₀, eC u₁, fun heq ↦ ?_⟩
      have h1 : g (eC u₀) = z₀ := by simp [g, hu₀]
      have h2 : g (eC u₁) = z₀ + (r / 2 : ℝ) := by simp [g, hu₁]
      have h12 : z₀ = z₀ + (r / 2 : ℝ) := h1.symm.trans (heq.trans h2)
      have h3 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination -h12
      exact (by positivity : (0 : ℝ) < r / 2).ne' (Complex.ofReal_eq_zero.mp h3)
    have hsub := Complex.subsingleton_compl_range_of_differentiable hg_diff hg_nc
    have ha_om : a ∈ (Set.range g)ᶜ := by
      rintro ⟨z, hz⟩
      exact ha (hz ▸ (TauCeti.UniversalCover.proj (eC.symm z)).property)
    have hb_om : b ∈ (Set.range g)ᶜ := by
      rintro ⟨z, hz⟩
      exact hb (hz ▸ (TauCeti.UniversalCover.proj (eC.symm z)).property)
    exact hab (hsub ha_om hb_om)
  · classical
    obtain ⟨eU⟩ := hH
    let e := eU.trans Complex.cayleyBiholomorphBallUpperHalfPlane.symm
    let p : ℂ → ℂ := fun z ↦ if hz : z ∈ ball (0 : ℂ) 1 then
      ((TauCeti.UniversalCover.proj (e.symm ⟨z, hz⟩) : W_open) : ℂ)
      else 0
    have hmaps : MapsTo p (ball (0 : ℂ) 1) W := fun z hz ↦ by
      simp only [p, hz, ↓reduceDIte]
      exact (TauCeti.UniversalCover.proj (e.symm ⟨z, hz⟩)).property
    have hdiff : DifferentiableOn ℂ p (ball (0 : ℂ) 1) := by
      have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
      let hopen := (Metric.isOpen_ball : IsOpen (ball (0 : ℂ) 1)).isOpenEmbedding_subtypeVal
      have hsymm_cm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
          (hopen.toOpenPartialHomeomorph (Subtype.val : ball (0 : ℂ) 1 → ℂ)).symm
          (ball (0 : ℂ) 1) := by
        convert contMDiffOn_isOpenEmbedding_symm hopen
        exact Subtype.range_coe.symm
      have hcomp_cd : ContDiffOn ℂ ω
          ((Subtype.val ∘ TauCeti.UniversalCover.proj ∘ e.symm) ∘
            (hopen.toOpenPartialHomeomorph (Subtype.val : ball (0 : ℂ) 1 → ℂ)).symm)
          (ball (0 : ℂ) 1) :=
        contMDiffOn_iff_contDiffOn.mp
          ((((contMDiff_subtypeVal (n := ω) (U := W_open)).comp
            (TauCeti.UniversalCover.contMDiff_proj (I := 𝓘(ℂ)) (n := ω) w₀)).comp
              e.symm.contMDiff).comp_contMDiffOn hsymm_cm)
      refine (hcomp_cd.differentiableOn (by simp)).congr fun w hw ↦ ?_
      have hleft :
          (hopen.toOpenPartialHomeomorph (Subtype.val : ball (0 : ℂ) 1 → ℂ)).symm w =
            ⟨w, hw⟩ :=
        Subtype.ext (hopen.toOpenPartialHomeomorph_right_inv Subtype.val ⟨⟨w, hw⟩, rfl⟩)
      simp only [Function.comp_apply, hleft, p, hw, ↓reduceDIte]
    have hcov' : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) W) := by
      have hrestr : hmaps.restrict p (ball (0 : ℂ) 1) W =
          TauCeti.UniversalCover.proj ∘ e.symm.toHomeomorph := by
        ext ⟨z, hz⟩
        simp only [MapsTo.restrict, Subtype.map, Function.comp_apply, p, hz, ↓reduceDIte]
        rfl
      rw [hrestr]
      exact hcov.comp_homeomorph e.symm.toHomeomorph
    exact ⟨hWo, hWc, p, hmaps, hdiff, hcov'⟩

/-- The complex plane punctured at two distinct points `{a, b}ᶜ` is a hyperbolic domain. -/
theorem isHyperbolicDomain_compl_pair {a b : ℂ} (hab : a ≠ b) :
    IsHyperbolicDomain ({a, b}ᶜ : Set ℂ) := by
  have hfin : ({a, b} : Set ℂ).Finite := by simp
  have hopen : IsOpen ({a, b}ᶜ : Set ℂ) := hfin.isClosed.isOpen_compl
  have hconn : IsConnected ({a, b}ᶜ : Set ℂ) :=
    TauCeti.isConnected_compl_of_finite_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) hfin
  exact isHyperbolicDomain_of_omits_two_points hopen hconn hab (by simp) (by simp)

/-! ### Section 2: Poincaré Hyperbolic Density -/

private lemma covering_deriv_ne_zero {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hdiff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hcov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : deriv p u ≠ 0 := by
  obtain ⟨V, hVo, huV, hVinj⟩ := hcov.isLocalHomeomorph.isLocallyInjective ⟨u, hu⟩
  let U : Set ℂ := Subtype.val '' V
  have hUo : IsOpen U := isOpen_ball.isOpenMap_subtypeVal V hVo
  have hUsub : U ⊆ ball (0 : ℂ) 1 := by rintro _ ⟨a, -, rfl⟩; exact a.property
  have hUinj : InjOn p U := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact congrArg Subtype.val (hVinj ha hb (Subtype.ext hab))
  exact TauCeti.deriv_ne_zero_of_injOn (hdiff.mono hUsub) hUo hUinj ⟨⟨u, hu⟩, huV, rfl⟩

private lemma exists_discLift_eq_zero_of_covering {Ω : Set ℂ} {p₁ p₂ : ℂ → ℂ}
    {hmaps₁ : MapsTo p₁ (ball (0 : ℂ) 1) Ω} {hmaps₂ : MapsTo p₂ (ball (0 : ℂ) 1) Ω}
    (hdiff₁ : DifferentiableOn ℂ p₁ (ball (0 : ℂ) 1))
    (hdiff₂ : DifferentiableOn ℂ p₂ (ball (0 : ℂ) 1))
    (hcov₁ : IsCoveringMap (hmaps₁.restrict p₁ (ball (0 : ℂ) 1) Ω))
    (hcov₂ : IsCoveringMap (hmaps₂.restrict p₂ (ball (0 : ℂ) 1) Ω))
    {w : ℂ} (hp₁0 : p₁ 0 = w) (hp₂0 : p₂ 0 = w) :
    ‖deriv p₁ 0‖ = ‖deriv p₂ 0‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have : PreconnectedSpace (ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
  obtain ⟨φ, hφ_diff, hφ_maps, hφ0, hp₂φ⟩ :=
    exists_holomorphic_lift_ball_of_isCoveringMap isOpen_ball hdiff₁ hmaps₁ Subset.rfl
      hmaps₂ hdiff₂ hcov₂ h0 h0 (hp₁0.trans hp₂0.symm)
  obtain ⟨ψ, hψ_diff, hψ_maps, hψ0, hp₁ψ⟩ :=
    exists_holomorphic_lift_ball_of_isCoveringMap isOpen_ball hdiff₂ hmaps₂ Subset.rfl
      hmaps₁ hdiff₁ hcov₁ h0 h0 (hp₂0.trans hp₁0.symm)
  let Φ : C(ball (0 : ℂ) 1, ball (0 : ℂ) 1) :=
    ⟨fun z ↦ ⟨φ z.val, hφ_maps z.property⟩, Continuous.subtype_mk
      (hφ_diff.continuousOn.comp_continuous continuous_subtypeVal fun z ↦ z.property) _⟩
  let Ψ : C(ball (0 : ℂ) 1, ball (0 : ℂ) 1) :=
    ⟨fun z ↦ ⟨ψ z.val, hψ_maps z.property⟩, Continuous.subtype_mk
      (hψ_diff.continuousOn.comp_continuous continuous_subtypeVal fun z ↦ z.property) _⟩
  have hcomp_eq : hmaps₁.restrict p₁ (ball (0 : ℂ) 1) Ω ∘ (Ψ ∘ Φ) =
      hmaps₁.restrict p₁ (ball (0 : ℂ) 1) Ω ∘ ContinuousMap.id _ := by
    ext ⟨z, hz⟩
    change p₁ (ψ (φ z)) = p₁ z
    rw [hp₁ψ (φ z) (hφ_maps hz), hp₂φ z hz]
  have hid_eq : Ψ ∘ Φ = ContinuousMap.id _ :=
    hcov₁.eq_of_comp_eq (Ψ.continuous.comp Φ.continuous) continuous_id hcomp_eq ⟨0, h0⟩
      (Subtype.ext (by change ψ (φ 0) = 0; rw [hφ0, hψ0]))
  have hψφ : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z := fun z hz ↦
    congrArg Subtype.val (congrFun hid_eq ⟨z, hz⟩)
  have hrot := TauCeti.eqOn_deriv_zero_mul_of_leftInvOn_ball_of_map_zero
    hφ_diff hψ_diff hφ_maps hψ_maps hψφ hφ0
  have hev : p₁ =ᶠ[𝓝 (0 : ℂ)] p₂ ∘ φ := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact (hp₂φ z hz).symm
  have hderiv : deriv p₁ 0 = deriv p₂ 0 * deriv φ 0 := by
    rw [hev.deriv_eq]
    have hcomp := deriv_comp (0 : ℂ)
      (hdiff₂.differentiableAt (isOpen_ball.mem_nhds (by rwa [hφ0])))
      (hφ_diff.differentiableAt (isOpen_ball.mem_nhds h0))
    simpa [hφ0] using hcomp
  rw [hderiv, norm_mul, hrot.1, mul_one]

/-- The **Poincaré hyperbolic density** `Complex.hyperbolicDensity Ω w` on a hyperbolic domain
`Ω ⊆ ℂ`: equal to `‖deriv p 0‖⁻¹` for any holomorphic covering map `p : ball 0 1 → Ω` with
`p 0 = w`, and totalized to `0` when `Ω` is not hyperbolic or `w ∉ Ω`. -/
noncomputable def hyperbolicDensity (Ω : Set ℂ) (w : ℂ) : ℝ :=
  @dite _ (IsHyperbolicDomain Ω ∧ w ∈ Ω) (Classical.propDecidable _)
    (fun h ↦ ‖deriv (exists_isCoveringMap_zero_eq h.1 h.2).choose 0‖⁻¹)
    (fun _ ↦ 0)

/-- Definitional formula for `Complex.hyperbolicDensity`. -/
theorem hyperbolicDensity_def (Ω : Set ℂ) (w : ℂ) :
    hyperbolicDensity Ω w =
      @dite _ (IsHyperbolicDomain Ω ∧ w ∈ Ω) (Classical.propDecidable _)
        (fun h ↦ ‖deriv (exists_isCoveringMap_zero_eq h.1 h.2).choose 0‖⁻¹)
        (fun _ ↦ 0) := by
  rfl

/-- Outside `Ω`, the hyperbolic density vanishes by convention. -/
@[simp, grind =]
theorem hyperbolicDensity_eq_zero_of_notMem {Ω : Set ℂ} {w : ℂ} (hw : w ∉ Ω) :
    hyperbolicDensity Ω w = 0 := by
  have hnot : ¬ (IsHyperbolicDomain Ω ∧ w ∈ Ω) := fun h ↦ hw h.2
  rw [hyperbolicDensity_def, dite_eq_right_of_eq_false (eq_false hnot)]

/-- Evaluation of `Complex.hyperbolicDensity` via any holomorphic covering map
`p : Metric.ball (0 : ℂ) 1 → Ω` sending `0` to `w`. -/
theorem hyperbolicDensity_eq_inv_norm_deriv_zero {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω)
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hdiff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hcov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    {w : ℂ} (hp0 : p 0 = w) :
    hyperbolicDensity Ω w = ‖deriv p 0‖⁻¹ := by
  have hw : w ∈ Ω := hp0 ▸ hmaps (mem_ball_self one_pos)
  have hcond : IsHyperbolicDomain Ω ∧ w ∈ Ω := ⟨hΩ, hw⟩
  rw [hyperbolicDensity_def, dite_eq_left_of_eq_true (eq_true hcond)]
  obtain ⟨hm₀, hd₀, hc₀, hp₀0⟩ := (exists_isCoveringMap_zero_eq hcond.1 hcond.2).choose_spec
  exact congrArg Inv.inv
    (exists_discLift_eq_zero_of_covering hd₀ hdiff hc₀ hcov hp₀0 hp0)

/-- The hyperbolic density is strictly positive at every point of a hyperbolic domain. -/
theorem hyperbolicDensity_pos {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω) {w : ℂ} (hw : w ∈ Ω) :
    0 < hyperbolicDensity Ω w := by
  obtain ⟨p, hmaps, hdiff, hcov, hp0⟩ := exists_isCoveringMap_zero_eq hΩ hw
  rw [hyperbolicDensity_eq_inv_norm_deriv_zero hΩ hdiff hcov hp0]
  exact inv_pos.mpr (norm_pos_iff.mpr (covering_deriv_ne_zero hdiff hcov (mem_ball_self one_pos)))

/-- The hyperbolic density is everywhere nonnegative. -/
theorem hyperbolicDensity_nonneg (Ω : Set ℂ) (w : ℂ) : 0 ≤ hyperbolicDensity Ω w := by
  by_cases h : IsHyperbolicDomain Ω ∧ w ∈ Ω
  · exact (hyperbolicDensity_pos h.1 h.2).le
  · rw [hyperbolicDensity_def, dite_eq_right_of_eq_false (eq_false h)]

private noncomputable def ballMoebiusNegHomeomorph (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
    ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 where
  toFun u :=
    ⟨(u.val - (-a)) / (1 - starRingEnd ℂ (-a) * u.val),
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
        (by simpa [mem_ball_zero_iff] using ha) u.property⟩
  invFun v :=
    ⟨(v.val - a) / (1 - starRingEnd ℂ a * v.val),
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
        (mem_ball_zero_iff.mp ha) v.property⟩
  left_inv u := Subtype.ext <| by
    simpa [sub_neg_eq_add, map_neg, neg_mul] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
        (a := -a) (by simpa [mem_ball_zero_iff] using ha) u.property
  right_inv v := Subtype.ext <|
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := a)
      (mem_ball_zero_iff.mp ha) v.property
  continuous_toFun := Continuous.subtype_mk
    ((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -a)
      (by simpa [mem_ball_zero_iff] using ha)).continuousOn.comp_continuous
      continuous_subtypeVal fun u ↦ u.property) _
  continuous_invFun := Continuous.subtype_mk
    ((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := a)
      (mem_ball_zero_iff.mp ha)).continuousOn.comp_continuous
      continuous_subtypeVal fun v ↦ v.property) _

/-- **Fundamental pullback identity**: for any holomorphic covering map
`p : Metric.ball (0 : ℂ) 1 → Ω` onto a hyperbolic domain `Ω` and any `u ∈ Metric.ball (0 : ℂ) 1`,
`hyperbolicDensity Ω (p u) * ‖deriv p u‖ = (1 - ‖u‖ ^ 2)⁻¹`. -/
theorem hyperbolicDensity_comp_covering {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω) {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hdiff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hcov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    hyperbolicDensity Ω (p u) * ‖deriv p u‖ = (1 - ‖u‖ ^ 2)⁻¹ := by
  let m : ℂ → ℂ := fun z ↦ (z - (-u)) / (1 - starRingEnd ℂ (-u) * z)
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hm_maps : MapsTo m (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hu1)
  have hm_diff : DifferentiableOn ℂ m (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hu1)
  have hcov_comp : IsCoveringMap
      ((hmaps.comp hm_maps).restrict (p ∘ m) (ball (0 : ℂ) 1) Ω) := by
    have heq : (hmaps.comp hm_maps).restrict (p ∘ m) (ball (0 : ℂ) 1) Ω =
        hmaps.restrict p (ball (0 : ℂ) 1) Ω ∘ ballMoebiusNegHomeomorph u hu := by
      ext ⟨z, hz⟩; rfl
    rw [heq]
    exact hcov.comp_homeomorph (ballMoebiusNegHomeomorph u hu)
  have hm0 : m 0 = u := by simp [m]
  have hden_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hdm : deriv m 0 = (1 : ℂ) - starRingEnd ℂ u * u := by
    have h := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-u) 0 (by simp)
    simpa [m, map_neg] using h.deriv
  have hnorm_dm : ‖deriv m 0‖ = 1 - ‖u‖ ^ 2 := by
    rw [hdm, show (1 : ℂ) - starRingEnd ℂ u * u = ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.conj_mul']; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  have hdens := hyperbolicDensity_eq_inv_norm_deriv_zero hΩ (hdiff.comp hm_diff hm_maps)
    hcov_comp (by simp [hm0] : (p ∘ m) 0 = p u)
  have hcomp_deriv : deriv (p ∘ m) 0 = deriv p u * deriv m 0 := by
    simpa [hm0] using deriv_comp 0 (hdiff.differentiableAt (isOpen_ball.mem_nhds (by rwa [hm0])))
      (hm_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
  have hdp_ne : deriv p u ≠ 0 := covering_deriv_ne_zero hdiff hcov hu
  have hnorm_dp : ‖deriv p u‖ ≠ 0 := norm_ne_zero_iff.mpr hdp_ne
  rw [hdens, hcomp_deriv, norm_mul, hnorm_dm, mul_inv, mul_comm (‖deriv p u‖⁻¹),
    mul_assoc, inv_mul_cancel₀ hnorm_dp, mul_one]

/-- Exact formula for the Poincaré density on the unit disc `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem hyperbolicDensity_ball_zero_one {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hyperbolicDensity (ball (0 : ℂ) 1) z = (1 - ‖z‖ ^ 2)⁻¹ := by
  have hcov : IsCoveringMap ((mapsTo_id (ball (0 : ℂ) 1)).restrict id
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) := IsCoveringMap.id
  have h := hyperbolicDensity_comp_covering isHyperbolicDomain_ball_zero_one
    differentiableOn_id hcov hz
  simpa using h

/-- **Schwarz–Pick contraction for the hyperbolic density**: a holomorphic map `f : Ω₁ → Ω₂`
between hyperbolic domains satisfies `hyperbolicDensity Ω₂ (f z) * ‖deriv f z‖ ≤
hyperbolicDensity Ω₁ z` for all `z ∈ Ω₁`. -/
theorem hyperbolicDensity_le_of_mapsTo {Ω₁ Ω₂ : Set ℂ} (hΩ₁ : IsHyperbolicDomain Ω₁)
    (hΩ₂ : IsHyperbolicDomain Ω₂) {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f Ω₁)
    (hf_maps : MapsTo f Ω₁ Ω₂) {z : ℂ} (hz : z ∈ Ω₁) :
    hyperbolicDensity Ω₂ (f z) * ‖deriv f z‖ ≤ hyperbolicDensity Ω₁ z := by
  obtain ⟨p₁, hm₁, hd₁, hc₁, hp₁0⟩ := exists_isCoveringMap_zero_eq hΩ₁ hz
  obtain ⟨p₂, hm₂, hd₂, hc₂, hp₂0⟩ := exists_isCoveringMap_zero_eq hΩ₂ (hf_maps hz)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨φ, hφ_diff, hφ_maps, hφ0, hp₂φ⟩ :=
    exists_holomorphic_lift_ball_of_isCoveringMap isOpen_ball (hf_diff.comp hd₁ hm₁)
      (hf_maps.comp hm₁) Subset.rfl hm₂ hd₂ hc₂ h0 h0 (by simp [hp₁0, hp₂0])
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hφ_diff hφ_maps h0
  simp only [hφ0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, div_one] at hsp
  have hev : f ∘ p₁ =ᶠ[𝓝 (0 : ℂ)] p₂ ∘ φ := by
    filter_upwards [isOpen_ball.mem_nhds h0] with u hu
    exact (hp₂φ u hu).symm
  have hcomp : deriv (f ∘ p₁) 0 = deriv p₂ 0 * deriv φ 0 := by
    rw [hev.deriv_eq]
    have hdc := deriv_comp (0 : ℂ)
      (hd₂.differentiableAt (isOpen_ball.mem_nhds (by rwa [hφ0])))
      (hφ_diff.differentiableAt (isOpen_ball.mem_nhds h0))
    simpa [hφ0] using hdc
  have hfp₁ : deriv (f ∘ p₁) 0 = deriv f z * deriv p₁ 0 := by
    have hdc := deriv_comp (0 : ℂ)
      (hf_diff.differentiableAt (hΩ₁.isOpen.mem_nhds (by rwa [hp₁0])))
      (hd₁.differentiableAt (isOpen_ball.mem_nhds h0))
    simpa [hp₁0] using hdc
  have hdp₁_ne : ‖deriv p₁ 0‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (covering_deriv_ne_zero hd₁ hc₁ h0)
  have hdp₂_ne : ‖deriv p₂ 0‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (covering_deriv_ne_zero hd₂ hc₂ h0)
  have hdp₂_pos : 0 < ‖deriv p₂ 0‖ := lt_of_le_of_ne (norm_nonneg _) hdp₂_ne.symm
  have hnorm_eq : ‖deriv f z‖ * ‖deriv p₁ 0‖ = ‖deriv p₂ 0‖ * ‖deriv φ 0‖ := by
    rw [← norm_mul, ← hfp₁, hcomp, norm_mul]
  rw [hyperbolicDensity_eq_inv_norm_deriv_zero hΩ₂ hd₂ hc₂ hp₂0,
    hyperbolicDensity_eq_inv_norm_deriv_zero hΩ₁ hd₁ hc₁ hp₁0]
  have h1 : ‖deriv f z‖ / ‖deriv p₂ 0‖ ≤ ‖deriv p₁ 0‖⁻¹ := by
    rw [div_le_iff₀ hdp₂_pos]
    calc ‖deriv f z‖ = (‖deriv f z‖ * ‖deriv p₁ 0‖) / ‖deriv p₁ 0‖ := by
          field_simp [hdp₁_ne]
      _ = (‖deriv p₂ 0‖ * ‖deriv φ 0‖) / ‖deriv p₁ 0‖ := by rw [hnorm_eq]
      _ ≤ (‖deriv p₂ 0‖ * 1) / ‖deriv p₁ 0‖ := by gcongr
      _ = ‖deriv p₁ 0‖⁻¹ * ‖deriv p₂ 0‖ := by ring
  simpa [div_eq_inv_mul] using h1

/-- **Domain monotonicity of the hyperbolic density**: if `Ω₁ ⊆ Ω₂` are hyperbolic domains, then
`hyperbolicDensity Ω₂ z ≤ hyperbolicDensity Ω₁ z` for every `z ∈ Ω₁`. -/
theorem hyperbolicDensity_le_of_subset {Ω₁ Ω₂ : Set ℂ} (hΩ₁ : IsHyperbolicDomain Ω₁)
    (hΩ₂ : IsHyperbolicDomain Ω₂) (hsub : Ω₁ ⊆ Ω₂) {z : ℂ} (hz : z ∈ Ω₁) :
    hyperbolicDensity Ω₂ z ≤ hyperbolicDensity Ω₁ z := by
  have h := hyperbolicDensity_le_of_mapsTo hΩ₁ hΩ₂ differentiableOn_id
    (fun _ hx ↦ hsub hx) hz
  simpa using h

/-- **Conformal invariance of the hyperbolic density**: for any biholomorphism `f : Ω₁ → Ω₂`
between hyperbolic domains (`BijOn f Ω₁ Ω₂`),
`hyperbolicDensity Ω₂ (f z) * ‖deriv f z‖ = hyperbolicDensity Ω₁ z` for all `z ∈ Ω₁`. -/
theorem hyperbolicDensity_comp_bijOn {Ω₁ Ω₂ : Set ℂ} (hΩ₁ : IsHyperbolicDomain Ω₁)
    (hΩ₂ : IsHyperbolicDomain Ω₂) {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f Ω₁)
    (hbij : BijOn f Ω₁ Ω₂) {z : ℂ} (hz : z ∈ Ω₁) :
    hyperbolicDensity Ω₂ (f z) * ‖deriv f z‖ = hyperbolicDensity Ω₁ z := by
  have hle : hyperbolicDensity Ω₂ (f z) * ‖deriv f z‖ ≤ hyperbolicDensity Ω₁ z :=
    hyperbolicDensity_le_of_mapsTo hΩ₁ hΩ₂ hf_diff hbij.mapsTo hz
  let g := Function.invFunOn f Ω₁
  have hg_diff : DifferentiableOn ℂ g Ω₂ := by
    have h := DifferentiableOn.invFunOn hf_diff hΩ₁.isOpen hbij.injOn
    rwa [hbij.image_eq] at h
  have hg_maps : MapsTo g Ω₂ Ω₁ := hbij.surjOn.mapsTo_invFunOn
  have hle_inv := hyperbolicDensity_le_of_mapsTo hΩ₂ hΩ₁ hg_diff hg_maps (hbij.mapsTo hz)
  have hgf : g (f z) = z := hbij.injOn.leftInvOn_invFunOn hz
  have hdg : deriv g (f z) = (deriv f z)⁻¹ :=
    (TauCeti.hasDerivAt_invFunOn hf_diff hΩ₁.isOpen hbij.injOn hz).deriv
  have hdf_ne : deriv f z ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hf_diff hΩ₁.isOpen hbij.injOn hz
  have hnorm_df_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr hdf_ne
  rw [hgf, hdg, norm_inv] at hle_inv
  have hge : hyperbolicDensity Ω₁ z ≤ hyperbolicDensity Ω₂ (f z) * ‖deriv f z‖ := by
    have h1 : hyperbolicDensity Ω₁ z * ‖deriv f z‖⁻¹ * ‖deriv f z‖ ≤
        hyperbolicDensity Ω₂ (f z) * ‖deriv f z‖ :=
      mul_le_mul_of_nonneg_right hle_inv hnorm_df_pos.le
    simpa [mul_assoc, inv_mul_cancel₀ hnorm_df_pos.ne'] using h1
  exact le_antisymm hle hge

/-- Biholomorphic preservation of `IsHyperbolicDomain`: if `Ω` is a hyperbolic domain and
`BijOn f Ω Ω'` with `f` holomorphic on `Ω`, then `Ω'` is also a hyperbolic domain. -/
theorem isHyperbolicDomain_of_bijOn {Ω Ω' : Set ℂ} (hΩ : IsHyperbolicDomain Ω) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f Ω) (hbij : BijOn f Ω Ω') : IsHyperbolicDomain Ω' := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩ'o : IsOpen Ω' := by
    rw [← hbij.image_eq]
    exact TauCeti.isOpen_image_of_differentiableOn_of_injOn hΩo hf_diff hbij.injOn
  have hΩ'c : IsConnected Ω' := by
    rw [← hbij.image_eq]
    exact hΩ.isConnected.image f hf_diff.continuousOn
  obtain ⟨-, -, p, hmaps, hp_diff, hp_cov⟩ := hΩ
  let e : Ω ≃ₜ Ω' := DifferentiableOn.toHomeomorphOfBijOn hf_diff hΩo hbij
  have hmaps' : MapsTo (f ∘ p) (ball (0 : ℂ) 1) Ω' := hbij.mapsTo.comp hmaps
  have hdiff' : DifferentiableOn ℂ (f ∘ p) (ball (0 : ℂ) 1) := hf_diff.comp hp_diff hmaps
  have hcov' : IsCoveringMap (hmaps'.restrict (f ∘ p) (ball (0 : ℂ) 1) Ω') := by
    have heq : hmaps'.restrict (f ∘ p) (ball (0 : ℂ) 1) Ω' =
        e ∘ hmaps.restrict p (ball (0 : ℂ) 1) Ω := by
      ext u
      simp only [MapsTo.restrict, Subtype.map, Function.comp_apply, Subtype.coe_mk, e]
      exact (DifferentiableOn.toHomeomorphOfBijOn_apply hf_diff hΩo hbij ⟨p u.val, hmaps
          u.property⟩).symm
    rw [heq]
    exact hp_cov.homeomorph_comp e
  exact ⟨hΩ'o, hΩ'c, f ∘ p, hmaps', hdiff', hcov'⟩

private noncomputable def moebiusFn (a b c d : ℂ) (z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)

private lemma moebiusFn_comp_inv {a b c d : ℂ} {z : ℂ}
    (hz : c * z + d ≠ 0) (hz2 : (-c) * ((a * z + b) / (c * z + d)) + a ≠ 0) :
    moebiusFn d (-b) (-c) a (moebiusFn a b c d z) = z := by
  simp only [moebiusFn]
  rw [div_eq_iff hz2]
  apply mul_right_cancel₀ hz
  have hw : (a * z + b) / (c * z + d) * (c * z + d) = a * z + b := div_mul_cancel₀ _ hz
  calc (d * ((a * z + b) / (c * z + d)) + -b) * (c * z + d)
      = d * ((a * z + b) / (c * z + d) * (c * z + d)) - b * (c * z + d) := by ring
    _ = d * (a * z + b) - b * (c * z + d) := by rw [hw]
    _ = z * ((-c) * (a * z + b) + a * (c * z + d)) := by ring
    _ = z * ((-c) * ((a * z + b) / (c * z + d) * (c * z + d)) + a * (c * z + d)) := by rw [hw]
    _ = z * ((-c) * ((a * z + b) / (c * z + d)) + a) * (c * z + d) := by ring

private lemma moebius_inv_den_ne_zero {a b c d : ℂ} (hD : a * d - b * c ≠ 0) {z : ℂ}
    (hz : c * z + d ≠ 0) :
    (-c) * ((a * z + b) / (c * z + d)) + a ≠ 0 := by
  intro h
  have h1 : (-c) * (a * z + b) + a * (c * z + d) = 0 := by
    calc (-c) * (a * z + b) + a * (c * z + d)
        = ((-c) * ((a * z + b) / (c * z + d)) + a) * (c * z + d) := by
          field_simp [hz]
      _ = 0 := by rw [h, zero_mul]
  have h2 : a * d - b * c = 0 := by linear_combination h1
  exact hD h2

private lemma moebius_bijOn_image {Ω : Set ℂ} {a b c d : ℂ} (hD : a * d - b * c ≠ 0)
    (hden : ∀ z ∈ Ω, c * z + d ≠ 0) :
    BijOn (fun z ↦ (a * z + b) / (c * z + d)) Ω
      ((fun z ↦ (a * z + b) / (c * z + d)) '' Ω) := by
  refine ⟨mapsTo_image _ Ω, ?_, surjOn_image _ Ω⟩
  intro x hx y hy hxy
  have hx' := hden x hx
  have hy' := hden y hy
  have hix := moebius_inv_den_ne_zero hD hx'
  have hiy := moebius_inv_den_ne_zero hD hy'
  have hxy' : moebiusFn a b c d x = moebiusFn a b c d y := hxy
  calc x = moebiusFn d (-b) (-c) a (moebiusFn a b c d x) :=
        (moebiusFn_comp_inv hx' hix).symm
    _ = moebiusFn d (-b) (-c) a (moebiusFn a b c d y) := by rw [hxy']
    _ = y := moebiusFn_comp_inv hy' hiy

private lemma moebius_differentiableOn {Ω : Set ℂ} {a b c d : ℂ}
    (hden : ∀ z ∈ Ω, c * z + d ≠ 0) :
    DifferentiableOn ℂ (fun z ↦ (a * z + b) / (c * z + d)) Ω := fun z hz ↦
  ((((differentiableAt_const a).mul differentiableAt_id).add (differentiableAt_const b)).div
    (((differentiableAt_const c).mul differentiableAt_id).add (differentiableAt_const d))
    (hden z hz)).differentiableWithinAt

/-- Pole-free Möbius images of hyperbolic domains are hyperbolic domains. -/
theorem isHyperbolicDomain_image_moebius {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω)
    {a b c d : ℂ} (hD : a * d - b * c ≠ 0) (hden : ∀ z ∈ Ω, c * z + d ≠ 0) :
    IsHyperbolicDomain ((fun z ↦ (a * z + b) / (c * z + d)) '' Ω) :=
  isHyperbolicDomain_of_bijOn hΩ (moebius_differentiableOn hden)
    (moebius_bijOn_image hD hden)

/-! ### Section 3: Schwarzian Norm and Inner Radius of Univalence -/

/-- The **hyperbolic Schwarzian norm** of `f : ℂ → ℂ` on `Ω ⊆ ℂ`, defined as
`⨆ z ∈ Ω, ENNReal.ofReal (‖TauCeti.schwarzian f z‖ / hyperbolicDensity Ω z ^ 2)` in `ℝ≥0∞`. -/
noncomputable def schwarzianNorm (f : ℂ → ℂ) (Ω : Set ℂ) : ℝ≥0∞ :=
  ⨆ z ∈ Ω, ENNReal.ofReal (‖TauCeti.schwarzian f z‖ / hyperbolicDensity Ω z ^ 2)

/-- Definitional formula for `Complex.schwarzianNorm`. -/
theorem schwarzianNorm_def (f : ℂ → ℂ) (Ω : Set ℂ) :
    schwarzianNorm f Ω =
      ⨆ z ∈ Ω, ENNReal.ofReal (‖TauCeti.schwarzian f z‖ / hyperbolicDensity Ω z ^ 2) := by
  rfl

/-- Characterization of `schwarzianNorm f Ω ≤ (c : ℝ≥0∞)` for `c : ℝ≥0` on a hyperbolic domain
`Ω`: equivalent to `‖TauCeti.schwarzian f z‖ / hyperbolicDensity Ω z ^ 2 ≤ c` for all `z ∈ Ω`. -/
@[simp, grind =]
theorem schwarzianNorm_le_iff {f : ℂ → ℂ} {Ω : Set ℂ} {c : ℝ≥0} :
    schwarzianNorm f Ω ≤ (c : ℝ≥0∞) ↔
      ∀ z ∈ Ω, ‖TauCeti.schwarzian f z‖ / hyperbolicDensity Ω z ^ 2 ≤ (c : ℝ) := by
  rw [schwarzianNorm_def, iSup₂_le_iff]
  refine forall₂_congr fun z _ ↦ ?_
  exact ENNReal.ofReal_le_coe

/-- Characterization of `schwarzianNorm f (Metric.ball 0 1) ≤ ENNReal.ofReal c` for `0 ≤ c` in
terms of the classical unit-disc weight `(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ c`. -/
theorem schwarzianNorm_ball_le_iff {f : ℂ → ℂ} {c : ℝ} (hc : 0 ≤ c) :
    schwarzianNorm f (ball (0 : ℂ) 1) ≤ ENNReal.ofReal c ↔
      ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ c := by
  rw [ENNReal.ofReal_eq_coe_nnreal hc, schwarzianNorm_le_iff]
  refine forall₂_congr fun z hz ↦ ?_
  rw [hyperbolicDensity_ball_zero_one hz, NNReal.coe_mk, inv_pow, div_inv_eq_mul, mul_comm]

/-- **Domain monotonicity of the Schwarzian norm**: for hyperbolic domains `Ω₁ ⊆ Ω₂`,
`schwarzianNorm f Ω₂` bounds `schwarzianNorm f Ω₁` on `Ω₁` whenever the density satisfies
`hyperbolicDensity Ω₂ z ≤ hyperbolicDensity Ω₁ z`. -/
theorem schwarzianNorm_mono {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ} (hΩ₁ : IsHyperbolicDomain Ω₁)
    (hΩ₂ : IsHyperbolicDomain Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    schwarzianNorm f Ω₁ ≤ schwarzianNorm f Ω₂ := by
  rw [schwarzianNorm_def, schwarzianNorm_def]
  refine iSup₂_le fun z hz ↦ le_iSup₂_of_le z (hsub hz) ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos₂ : 0 < hyperbolicDensity Ω₂ z := hyperbolicDensity_pos hΩ₂ (hsub hz)
  have hle : hyperbolicDensity Ω₂ z ≤ hyperbolicDensity Ω₁ z :=
    hyperbolicDensity_le_of_subset hΩ₁ hΩ₂ hsub hz
  have hsq : hyperbolicDensity Ω₂ z ^ 2 ≤ hyperbolicDensity Ω₁ z ^ 2 := by
    nlinarith [hpos₂.le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hpos₂ 2) hsq

private lemma schwarzian_comp_ratio_eq {Ω₁ Ω₂ : Set ℂ} (hΩ₁ : IsHyperbolicDomain Ω₁)
    (hΩ₂ : IsHyperbolicDomain Ω₂) {φ f : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω₁)
    (hbij : BijOn φ Ω₁ Ω₂) (hSφ : ∀ z ∈ Ω₁, TauCeti.schwarzian φ z = 0)
    (hf_diff : DifferentiableOn ℂ f Ω₂) {z : ℂ} (hz : z ∈ Ω₁) :
    ‖TauCeti.schwarzian (f ∘ φ) z‖ / hyperbolicDensity Ω₁ z ^ 2 =
      ‖TauCeti.schwarzian f (φ z)‖ / hyperbolicDensity Ω₂ (φ z) ^ 2 := by
  have hd_inv : hyperbolicDensity Ω₂ (φ z) * ‖deriv φ z‖ = hyperbolicDensity Ω₁ z :=
    hyperbolicDensity_comp_bijOn hΩ₁ hΩ₂ hφ_diff hbij hz
  have hdφ_ne : deriv φ z ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hφ_diff hΩ₁.isOpen hbij.injOn hz
  have hS_comp : TauCeti.schwarzian (f ∘ φ) z =
      TauCeti.schwarzian f (φ z) * deriv φ z ^ 2 := by
    by_cases hfz : deriv f (φ z) = 0
    · have hfc : deriv (f ∘ φ) z = 0 := by
        rw [deriv_comp z (hf_diff.differentiableAt (hΩ₂.isOpen.mem_nhds (hbij.mapsTo hz)))
          (hφ_diff.differentiableAt (hΩ₁.isOpen.mem_nhds hz)), hfz, zero_mul]
      rw [TauCeti.schwarzian_of_deriv_eq_zero hfc, TauCeti.schwarzian_of_deriv_eq_zero hfz,
        zero_mul]
    · have h := TauCeti.schwarzian_comp
        (hf_diff.analyticAt (hΩ₂.isOpen.mem_nhds (hbij.mapsTo hz)))
        (hφ_diff.analyticAt (hΩ₁.isOpen.mem_nhds hz)) hfz
      rwa [hSφ z hz, add_zero] at h
  rw [hS_comp, norm_mul, norm_pow, ← hd_inv, mul_pow]
  have hne : ‖deriv φ z‖ ≠ 0 := norm_ne_zero_iff.mpr hdφ_ne
  field_simp [hne]

/-- **Conformal invariance of the Schwarzian norm under Schwarzian-zero biholomorphisms** (in
particular Möbius transformations): if `φ : Ω₁ → Ω₂` is a holomorphic bijection between
hyperbolic domains with `TauCeti.schwarzian φ ≡ 0` on `Ω₁`, then
`schwarzianNorm (f ∘ φ) Ω₁ = schwarzianNorm f Ω₂` for every holomorphic `f` on `Ω₂`. -/
theorem schwarzianNorm_comp_bijOn {Ω₁ Ω₂ : Set ℂ} (hΩ₁ : IsHyperbolicDomain Ω₁)
    (hΩ₂ : IsHyperbolicDomain Ω₂) {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω₁)
    (hbij : BijOn φ Ω₁ Ω₂) (hSφ : ∀ z ∈ Ω₁, TauCeti.schwarzian φ z = 0)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f Ω₂) :
    schwarzianNorm (f ∘ φ) Ω₁ = schwarzianNorm f Ω₂ := by
  rw [schwarzianNorm_def, schwarzianNorm_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun z hz ↦ le_iSup₂_of_le (φ z) (hbij.mapsTo hz) ?_
    rw [schwarzian_comp_ratio_eq hΩ₁ hΩ₂ hφ_diff hbij hSφ hf_diff hz]
  · refine iSup₂_le fun w hw ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
    refine le_iSup₂_of_le z hz ?_
    rw [schwarzian_comp_ratio_eq hΩ₁ hΩ₂ hφ_diff hbij hSφ hf_diff hz]

/-- The **inner radius of univalence** `Complex.innerRadius Ω : ℝ≥0∞` of a domain `Ω ⊆ ℂ`: the
supremum of all `c : ℝ≥0` such that every locally univalent holomorphic function `f` on `Ω` with
`schwarzianNorm f Ω ≤ c` is globally injective on `Ω`. -/
noncomputable def innerRadius (Ω : Set ℂ) : ℝ≥0∞ :=
  ⨆ (c : ℝ≥0) (_ : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Ω →
    (∀ z ∈ Ω, deriv f z ≠ 0) → schwarzianNorm f Ω ≤ (c : ℝ≥0∞) → InjOn f Ω), (c : ℝ≥0∞)

/-- Definitional formula for `Complex.innerRadius`. -/
theorem innerRadius_def (Ω : Set ℂ) :
    innerRadius Ω =
      ⨆ (c : ℝ≥0) (_ : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Ω →
        (∀ z ∈ Ω, deriv f z ≠ 0) → schwarzianNorm f Ω ≤ (c : ℝ≥0∞) → InjOn f Ω),
        (c : ℝ≥0∞) := by
  rfl

/-- Any locally univalent holomorphic function `f` on `Ω` whose Schwarzian norm is strictly less
than `Complex.innerRadius Ω` is globally injective on `Ω`. -/
theorem injOn_of_schwarzianNorm_lt_innerRadius {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hf_deriv : ∀ z ∈ Ω, deriv f z ≠ 0)
    (hS : schwarzianNorm f Ω < innerRadius Ω) : InjOn f Ω := by
  rw [innerRadius_def] at hS
  obtain ⟨c, hc⟩ := lt_iSup_iff.mp hS
  obtain ⟨hUnic, hc_gt⟩ := lt_iSup_iff.mp hc
  exact hUnic f hf hf_deriv hc_gt.le

/-- **Möbius invariance of the inner radius**: for any hyperbolic domain `Ω` and any pole-free
Möbius transformation `T z = (a * z + b) / (c * z + d)`,
`innerRadius (T '' Ω) = innerRadius Ω`. -/
theorem innerRadius_congr_moebius {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω)
    {a b c d : ℂ} (hD : a * d - b * c ≠ 0) (hden : ∀ z ∈ Ω, c * z + d ≠ 0) :
    innerRadius ((fun z ↦ (a * z + b) / (c * z + d)) '' Ω) = innerRadius Ω := by
  let T : ℂ → ℂ := fun z ↦ (a * z + b) / (c * z + d)
  let S : ℂ → ℂ := fun w ↦ (d * w + (-b)) / ((-c) * w + a)
  let Ω' : Set ℂ := T '' Ω
  have hΩ' : IsHyperbolicDomain Ω' := isHyperbolicDomain_image_moebius hΩ hD hden
  have hD' : d * a - (-b) * (-c) ≠ 0 := by
    convert hD using 1; ring
  have hden' : ∀ w ∈ Ω', (-c) * w + a ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact moebius_inv_den_ne_zero hD (hden z hz)
  have hT_diff : DifferentiableOn ℂ T Ω := moebius_differentiableOn hden
  have hT_bij : BijOn T Ω Ω' := moebius_bijOn_image hD hden
  have hST_eq : ∀ z ∈ Ω, S (T z) = z := fun z hz ↦
    @moebiusFn_comp_inv a b c d z (hden z hz) (hden' (T z) ⟨z, hz, rfl⟩)
  have hTS_eq : ∀ w ∈ Ω', T (S w) = w := by
    rintro w ⟨z, hz, rfl⟩
    rw [hST_eq z hz]
  have hS_diff : DifferentiableOn ℂ S Ω' := moebius_differentiableOn hden'
  have hS_bij : BijOn S Ω' Ω := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rwa [hST_eq z hz]
    · intro w₁ hw₁ w₂ hw₂ hw
      rw [← hTS_eq w₁ hw₁, ← hTS_eq w₂ hw₂, hw]
    · intro z hz
      exact ⟨T z, ⟨z, hz, rfl⟩, hST_eq z hz⟩
  have hST_schwarz : ∀ z ∈ Ω, TauCeti.schwarzian T z = 0 := fun z hz ↦
    schwarzian_moebius_eq_zero hD (hden z hz)
  have hSS_schwarz : ∀ w ∈ Ω', TauCeti.schwarzian S w = 0 := fun w hw ↦
    schwarzian_moebius_eq_zero hD' (hden' w hw)
  have hdT_ne : ∀ z ∈ Ω, deriv T z ≠ 0 := fun z hz ↦
    TauCeti.deriv_ne_zero_of_injOn hT_diff hΩ.isOpen hT_bij.injOn hz
  have hdS_ne : ∀ w ∈ Ω', deriv S w ≠ 0 := fun w hw ↦
    TauCeti.deriv_ne_zero_of_injOn hS_diff hΩ'.isOpen hS_bij.injOn hw
  refine le_antisymm ?_ ?_
  · rw [innerRadius_def, innerRadius_def]
    refine iSup₂_le fun r hr ↦ le_iSup₂_of_le r ?_ le_rfl
    intro f hf hf_deriv hfS
    have hcomp_diff : DifferentiableOn ℂ (f ∘ S) Ω' := hf.comp hS_diff hS_bij.mapsTo
    have hcomp_deriv : ∀ w ∈ Ω', deriv (f ∘ S) w ≠ 0 := fun w hw ↦ by
      rw [deriv_comp w (hf.differentiableAt (hΩ.isOpen.mem_nhds (hS_bij.mapsTo hw)))
        (hS_diff.differentiableAt (hΩ'.isOpen.mem_nhds hw))]
      exact mul_ne_zero (hf_deriv (S w) (hS_bij.mapsTo hw)) (hdS_ne w hw)
    have hcomp_norm : schwarzianNorm (f ∘ S) Ω' ≤ (r : ℝ≥0∞) := by
      rwa [schwarzianNorm_comp_bijOn hΩ' hΩ hS_diff hS_bij hSS_schwarz hf]
    have hinj := hr (f ∘ S) hcomp_diff hcomp_deriv hcomp_norm
    intro z₁ hz₁ z₂ hz₂ hz_eq
    have heq : (f ∘ S) (T z₁) = (f ∘ S) (T z₂) := by
      simp only [Function.comp_apply, hST_eq z₁ hz₁, hST_eq z₂ hz₂, hz_eq]
    have hTeq := hinj ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ heq
    exact hT_bij.injOn hz₁ hz₂ hTeq
  · rw [innerRadius_def, innerRadius_def]
    refine iSup₂_le fun r hr ↦ le_iSup₂_of_le r ?_ le_rfl
    intro g hg hg_deriv hgS
    have hcomp_diff : DifferentiableOn ℂ (g ∘ T) Ω := hg.comp hT_diff hT_bij.mapsTo
    have hcomp_deriv : ∀ z ∈ Ω, deriv (g ∘ T) z ≠ 0 := fun z hz ↦ by
      rw [deriv_comp z (hg.differentiableAt (hΩ'.isOpen.mem_nhds (hT_bij.mapsTo hz)))
        (hT_diff.differentiableAt (hΩ.isOpen.mem_nhds hz))]
      exact mul_ne_zero (hg_deriv (T z) (hT_bij.mapsTo hz)) (hdT_ne z hz)
    have hcomp_norm : schwarzianNorm (g ∘ T) Ω ≤ (r : ℝ≥0∞) := by
      rwa [schwarzianNorm_comp_bijOn hΩ hΩ' hT_diff hT_bij hST_schwarz hg]
    have hinj := hr (g ∘ T) hcomp_diff hcomp_deriv hcomp_norm
    rintro w₁ ⟨z₁, hz₁, rfl⟩ w₂ ⟨z₂, hz₂, rfl⟩ hw_eq
    exact congrArg T (hinj hz₁ hz₂ hw_eq)

/-- **Finite-puncture monotonicity of the inner radius**: removing finitely many points `F` from a
hyperbolic domain `Ω` does not increase its inner radius (`innerRadius (Ω \ F) ≤ innerRadius Ω`).
-/
theorem innerRadius_sdiff_le {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω) (F : Finset ℂ) :
    innerRadius (Ω \ (F : Set ℂ)) ≤ innerRadius Ω := by
  let Ω' : Set ℂ := Ω \ (F : Set ℂ)
  have hΩ'o : IsOpen Ω' := hΩ.isOpen.sdiff F.finite_toSet.isClosed
  have hΩ'c : IsConnected Ω' := isConnected_sdiff_finset hΩ.isOpen hΩ.isConnected F
  have hΩ'_open_hyp : IsHyperbolicOpen Ω' :=
    hΩ.isHyperbolicOpen.mono hΩ'o Set.sdiff_subset
  have hΩ' : IsHyperbolicDomain Ω' := by
    obtain ⟨w₀, hw₀⟩ := hΩ'c.nonempty
    have hcc := hΩ'c.isPreconnected.connectedComponentIn hw₀
    have hd := hΩ'_open_hyp.isHyperbolicDomain_connectedComponentIn hw₀
    rwa [hcc] at hd
  rw [innerRadius_def, innerRadius_def]
  refine iSup₂_le fun r hr ↦ le_iSup₂_of_le r ?_ le_rfl
  intro f hf hf_deriv hfS
  have hf_diff' : DifferentiableOn ℂ f Ω' := hf.mono Set.sdiff_subset
  have hf_deriv' : ∀ z ∈ Ω', deriv f z ≠ 0 := fun z hz ↦ hf_deriv z hz.1
  have hfS' : schwarzianNorm f Ω' ≤ (r : ℝ≥0∞) :=
    (schwarzianNorm_mono hΩ' hΩ Set.sdiff_subset).trans hfS
  have hinj' : InjOn f Ω' := hr f hf_diff' hf_deriv' hfS'
  intro z₁ hz₁ z₂ hz₂ hfz
  by_contra hne
  let B₁ : Set ℂ := ball z₁ (‖z₁ - z₂‖ / 2)
  let B₂ : Set ℂ := ball z₂ (‖z₁ - z₂‖ / 2)
  have hnorm_half : 0 < ‖z₁ - z₂‖ / 2 := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) two_pos
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have d1 : dist w z₁ < ‖z₁ - z₂‖ / 2 := hw₁
    have d2 : dist w z₂ < ‖z₁ - z₂‖ / 2 := hw₂
    have d12 : dist z₁ z₂ ≤ dist z₁ w + dist w z₂ := dist_triangle z₁ w z₂
    rw [dist_comm z₁ w, dist_eq_norm z₁ z₂] at d12
    linarith
  have hloc_open : ∀ z₀ ∈ Ω, ∃ B : Set ℂ, IsOpen B ∧ z₀ ∈ B ∧ B ⊆ Ω ∧
      B \ {z₀} ⊆ Ω' ∧ InjOn f B := by
    intro z₀ hz₀
    obtain ⟨U₀, hU₀, hU₀_inj⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
      (hf.analyticAt (hΩ.isOpen.mem_nhds hz₀))).mpr (hf_deriv z₀ hz₀)
    let S' : Set ℂ := (F : Set ℂ) \ {z₀}
    have hS'_closed : IsClosed S' := F.finite_toSet.sdiff.isClosed
    have hz₀_nS' : z₀ ∉ S' := fun h ↦ h.2 rfl
    let U : Set ℂ := U₀ ∩ Ω ∩ S'ᶜ
    have hU_nhds : U ∈ 𝓝 z₀ :=
      Filter.inter_mem (Filter.inter_mem hU₀ (hΩ.isOpen.mem_nhds hz₀))
        (hS'_closed.isOpen_compl.mem_nhds hz₀_nS')
    obtain ⟨B, hB_sub, hB_open, hz₀B⟩ := _root_.mem_nhds_iff.mp hU_nhds
    refine ⟨B, hB_open, hz₀B, fun _ hw ↦ (hB_sub hw).1.2, ?_, ?_⟩
    · intro w ⟨hwB, hwz⟩
      refine ⟨(hB_sub hwB).1.2, fun hwF ↦ (hB_sub hwB).2 ⟨hwF, hwz⟩⟩
    · exact hU₀_inj.mono (hB_sub.trans (inter_subset_left.trans inter_subset_left))
  obtain ⟨W₁, hW₁_open, hz₁W₁, hW₁_sub, hW₁_om, hW₁_inj⟩ := hloc_open z₁ hz₁
  obtain ⟨W₂, hW₂_open, hz₂W₂, hW₂_sub, hW₂_om, hW₂_inj⟩ := hloc_open z₂ hz₂
  let G₁ := W₁ ∩ B₁
  let G₂ := W₂ ∩ B₂
  have hG₁_open : IsOpen G₁ := hW₁_open.inter isOpen_ball
  have hG₂_open : IsOpen G₂ := hW₂_open.inter isOpen_ball
  have hz₁G₁ : z₁ ∈ G₁ := ⟨hz₁W₁, mem_ball_self hnorm_half⟩
  have hz₂G₂ : z₂ ∈ G₂ := ⟨hz₂W₂, mem_ball_self hnorm_half⟩
  have hG₁_im_open : IsOpen (f '' G₁) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hG₁_open
      (hf.mono (inter_subset_left.trans hW₁_sub)) (hW₁_inj.mono inter_subset_left)
  have hG₂_im_open : IsOpen (f '' G₂) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hG₂_open
      (hf.mono (inter_subset_left.trans hW₂_sub)) (hW₂_inj.mono inter_subset_left)
  have hI_open : IsOpen (f '' G₁ ∩ f '' G₂) := hG₁_im_open.inter hG₂_im_open
  have hfz_mem : f z₁ ∈ f '' G₁ ∩ f '' G₂ :=
    ⟨⟨z₁, hz₁G₁, rfl⟩, ⟨z₂, hz₂G₂, hfz.symm⟩⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hI_open (f z₁) hfz_mem
  let w₀ : ℂ := f z₁ + ((δ / 2 : ℝ) : ℂ)
  have hw₀_ne : w₀ ≠ f z₁ := by
    intro h
    have h1 : ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination h
    exact (by positivity : (0 : ℝ) < δ / 2).ne' (Complex.ofReal_eq_zero.mp h1)
  have hw₀_mem : w₀ ∈ f '' G₁ ∩ f '' G₂ := hδ_sub (by
    simp only [w₀, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < δ / 2)]
    linarith)
  obtain ⟨u₁, hu₁G₁, hfu₁⟩ := hw₀_mem.1
  obtain ⟨u₂, hu₂G₂, hfu₂⟩ := hw₀_mem.2
  have hu₁_ne : u₁ ≠ z₁ := fun h ↦ hw₀_ne (by rw [← hfu₁, h])
  have hu₂_ne : u₂ ≠ z₂ := fun h ↦ hw₀_ne (by rw [← hfu₂, h, hfz])
  have hu₁_om : u₁ ∈ Ω' := hW₁_om ⟨hu₁G₁.1, hu₁_ne⟩
  have hu₂_om : u₂ ∈ Ω' := hW₂_om ⟨hu₂G₂.1, hu₂_ne⟩
  have hu₁₂_ne : u₁ ≠ u₂ := fun h ↦
    Set.disjoint_left.mp hdisj hu₁G₁.2 (h ▸ hu₂G₂.2)
  exact hu₁₂_ne (hinj' hu₁_om hu₂_om (hfu₁.trans hfu₂.symm))

/-! ### Section 4: Hille's Upper Bound $\sigma(\mathbb{D}) \le 2$ -/

private noncomputable def rightHalfCayley (z : ℂ) : ℂ := (1 + z) / (1 - z)

private lemma rightHalfCayley_re_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (rightHalfCayley z).re := by
  have hmem := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz
  have him : 0 < (Complex.I * rightHalfCayley z).im := by
    simpa [rightHalfCayley, mul_div_assoc] using hmem
  simpa [rightHalfCayley] using him

private lemma rightHalfCayley_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    rightHalfCayley z ∈ Complex.slitPlane :=
  Or.inl (rightHalfCayley_re_pos hz)

private lemma rightHalfCayley_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    rightHalfCayley z ≠ 0 :=
  Complex.slitPlane_ne_zero (rightHalfCayley_mem_slitPlane hz)

private lemma rightHalfCayley_analyticAt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ rightHalfCayley z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hne : (1 : ℂ) - z ≠ 0 := fun h ↦ by
    have : z = 1 := (sub_eq_zero.mp h).symm; simp [this] at hz1
  exact (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hne

private lemma rightHalfCayley_deriv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv rightHalfCayley z = 2 / (1 - z) ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hne : (1 : ℂ) - z ≠ 0 := fun h ↦ by
    have : z = 1 := (sub_eq_zero.mp h).symm; simp [this] at hz1
  have hd := ((hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_id z)).div
    ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)) hne
  have hval : ((0 + 1) * (1 - z) - (1 + z) * (0 - 1)) / (1 - z) ^ 2 = 2 / (1 - z) ^ 2 := by
    ring
  rw [← hval]
  exact hd.deriv

private lemma rightHalfCayley_schwarzian {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    TauCeti.schwarzian rightHalfCayley z = 0 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hne : (-1 : ℂ) * z + 1 ≠ 0 := fun h ↦ by
    have : z = 1 := by linear_combination -h
    simp [this] at hz1
  have hzero : TauCeti.schwarzian (fun w ↦ (1 * w + 1) / ((-1) * w + 1)) z = 0 :=
    schwarzian_moebius_eq_zero (by norm_num) hne
  have heq : (fun w ↦ (1 * w + 1) / ((-1) * w + 1)) = rightHalfCayley := by
    ext w
    simp [rightHalfCayley]
    ring_nf
  rwa [heq] at hzero

private lemma hille_logPow_hasDerivAt (ε : ℝ) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (fun ζ ↦ Complex.exp (Complex.I * (ε : ℂ) * Complex.log ζ))
      (Complex.I * (ε : ℂ) * w⁻¹ *
        Complex.exp (Complex.I * (ε : ℂ) * Complex.log w)) w := by
  have hlog := (Complex.hasDerivAt_log hw).const_mul (Complex.I * (ε : ℂ))
  have hexp := hlog.cexp
  convert hexp using 1
  ring

private lemma hille_logPow_schwarzian {ε : ℝ} (hε : 0 < ε) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    TauCeti.schwarzian (fun ζ ↦ Complex.exp (Complex.I * (ε : ℂ) * Complex.log ζ)) w =
      ((1 + (ε : ℂ) ^ 2) / 2) / w ^ 2 := by
  let g : ℂ → ℂ := fun ζ ↦ Complex.exp (Complex.I * (ε : ℂ) * Complex.log ζ)
  let α : ℂ := Complex.I * (ε : ℂ)
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hα0 : α ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne')
  have hg_an : AnalyticAt ℂ g w :=
    (analyticAt_const.mul (analyticAt_clog hw)).cexp
  have hlog_an : ∀ᶠ ζ in 𝓝 w, ζ ∈ Complex.slitPlane :=
    Complex.isOpen_slitPlane.mem_nhds hw
  have hderiv_ev : deriv g =ᶠ[𝓝 w] fun ζ ↦ α * ζ⁻¹ * g ζ := by
    filter_upwards [hlog_an] with ζ hζ
    exact (hille_logPow_hasDerivAt ε hζ).deriv
  have hdg_w : deriv g w = α * w⁻¹ * g w := Filter.EventuallyEq.eq_of_nhds hderiv_ev
  have hdg_ne : deriv g w ≠ 0 := by
    rw [hdg_w]
    exact mul_ne_zero (mul_ne_zero hα0 (inv_ne_zero hw0)) (Complex.exp_ne_zero _)
  have hP_ev : logDeriv (deriv g) =ᶠ[𝓝 w] fun ζ ↦ (α - 1) * ζ⁻¹ := by
    filter_upwards [hlog_an] with ζ hζ
    have hζ0 : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ
    have h_mul : HasDerivAt (fun t ↦ α * t⁻¹ * g t)
        (α * (-(ζ ^ 2)⁻¹) * g ζ + α * ζ⁻¹ * (α * ζ⁻¹ * g ζ)) ζ := by
      have hinv := (hasDerivAt_inv hζ0).const_mul α
      have hg' := hille_logPow_hasDerivAt ε hζ
      exact hinv.mul hg'
    have h_ev' : deriv g =ᶠ[𝓝 ζ] fun t ↦ α * t⁻¹ * g t := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hζ] with t ht
      exact (hille_logPow_hasDerivAt ε ht).deriv
    rw [logDeriv_apply, h_ev'.deriv_eq, Filter.EventuallyEq.eq_of_nhds h_ev', h_mul.deriv]
    have hg0 : g ζ ≠ 0 := Complex.exp_ne_zero _
    field_simp [hζ0, hα0, hg0]
    ring
  have hP_deriv : deriv (logDeriv (deriv g)) w = -(α - 1) * (w ^ 2)⁻¹ := by
    rw [hP_ev.deriv_eq]
    have h := (hasDerivAt_inv hw0).const_mul (α - 1)
    convert h.deriv using 1
    ring
  rw [TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hg_an hdg_ne,
    hP_deriv, Filter.EventuallyEq.eq_of_nhds hP_ev]
  have hα2 : α ^ 2 = -((ε : ℂ) ^ 2) := by
    dsimp [α]
    rw [mul_pow, Complex.I_sq]
    ring
  field_simp [hw0]
  rw [show (α - 1) * (-2 - (α - 1)) = 1 - α ^ 2 by ring, hα2]
  ring

private lemma hille_counterexample_schwarzian {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    TauCeti.schwarzian (fun ζ ↦ Complex.exp (Complex.I * (ε : ℂ) *
        Complex.log (rightHalfCayley ζ))) z =
      2 * (1 + (ε : ℂ) ^ 2) / (1 - z ^ 2) ^ 2 := by
  let g : ℂ → ℂ := fun ζ ↦ Complex.exp (Complex.I * (ε : ℂ) * Complex.log ζ)
  let φ := rightHalfCayley
  have hφ_mem : φ z ∈ Complex.slitPlane := rightHalfCayley_mem_slitPlane hz
  have hφ_ne0 : φ z ≠ 0 := Complex.slitPlane_ne_zero hφ_mem
  have hg_an : AnalyticAt ℂ g (φ z) :=
    (analyticAt_const.mul (analyticAt_clog hφ_mem)).cexp
  have hφ_an : AnalyticAt ℂ φ z := rightHalfCayley_analyticAt hz
  have hdg_ne : deriv g (φ z) ≠ 0 := by
    rw [(hille_logPow_hasDerivAt ε hφ_mem).deriv]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne'))
        (inv_ne_zero hφ_ne0))
      (Complex.exp_ne_zero _)
  have hcomp := TauCeti.schwarzian_comp hg_an hφ_an hdg_ne
  change TauCeti.schwarzian (g ∘ φ) z = _
  rw [hcomp, hille_logPow_schwarzian hε hφ_mem, rightHalfCayley_schwarzian hz,
    rightHalfCayley_deriv hz, add_zero]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : (1 : ℂ) - z ≠ 0 := fun h ↦ by
    have : z = 1 := (sub_eq_zero.mp h).symm; simp [this] at hz1
  have h1pz : (1 : ℂ) + z ≠ 0 := fun h ↦ by
    have : z = -1 := by linear_combination h
    simp [this] at hz1
  have h1z2 : (1 : ℂ) - z ^ 2 ≠ 0 := by
    rw [show (1 : ℂ) - z ^ 2 = (1 - z) * (1 + z) by ring]
    exact mul_ne_zero h1z h1pz
  dsimp [φ, rightHalfCayley]
  field_simp [h1z, h1pz, h1z2]
  ring

private lemma one_sub_norm_sq_le_norm_one_sub_sq (z : ℂ) :
    1 - ‖z‖ ^ 2 ≤ ‖(1 : ℂ) - z ^ 2‖ := by
  have h := norm_le_norm_add_norm_sub' (1 : ℂ) (z ^ 2)
  rw [norm_one, norm_pow] at h
  linarith

/-- **Hille's upper bound**: the inner radius of univalence of the open unit disc
`Metric.ball (0 : ℂ) 1` satisfies `innerRadius (ball 0 1) ≤ 2`. -/
theorem innerRadius_ball_zero_one_le_two : innerRadius (ball (0 : ℂ) 1) ≤ 2 := by
  rw [innerRadius_def]
  refine iSup₂_le fun c hc ↦ ?_
  by_contra hlt
  push Not at hlt
  have hc_gt : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hlt
  let ε : ℝ := Real.sqrt (((c : ℝ) - 2) / 4)
  have hε_sq : ε ^ 2 = ((c : ℝ) - 2) / 4 := Real.sq_sqrt (by linarith)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by linarith)
  have hbound_lt : 2 * (1 + ε ^ 2) < (c : ℝ) := by
    rw [hε_sq]
    linarith
  let f : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.I * (ε : ℂ) * Complex.log (rightHalfCayley z))
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := by
    intro z hz
    have hφ_an := rightHalfCayley_analyticAt hz
    have hlog : AnalyticAt ℂ
        (fun ζ ↦ Complex.I * (ε : ℂ) * Complex.log (rightHalfCayley ζ)) z :=
      analyticAt_const.mul (hφ_an.clog (rightHalfCayley_mem_slitPlane hz))
    exact hlog.cexp.differentiableAt.differentiableWithinAt
  have hf_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0 := by
    intro z hz
    have hφ_mem := rightHalfCayley_mem_slitPlane hz
    have hφ_an := rightHalfCayley_analyticAt hz
    have hg_diff : DifferentiableAt ℂ
        (fun ζ ↦ Complex.exp (Complex.I * (ε : ℂ) * Complex.log ζ)) (rightHalfCayley z) :=
      (analyticAt_const.mul (analyticAt_clog hφ_mem)).cexp.differentiableAt
    have hcomp_eq : f = (fun ζ ↦ Complex.exp (Complex.I * (ε : ℂ) * Complex.log ζ)) ∘
        rightHalfCayley := rfl
    rw [hcomp_eq, deriv_comp z hg_diff hφ_an.differentiableAt,
      (hille_logPow_hasDerivAt ε hφ_mem).deriv, rightHalfCayley_deriv hz]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : (1 : ℂ) - z ≠ 0 := fun h ↦ by
      have : z = 1 := (sub_eq_zero.mp h).symm; simp [this] at hz1
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hε_pos.ne'))
          (inv_ne_zero (rightHalfCayley_ne_zero hz)))
        (Complex.exp_ne_zero _))
      (div_ne_zero two_ne_zero (pow_ne_zero 2 h1z))
  have hf_norm : schwarzianNorm f (ball (0 : ℂ) 1) ≤ (c : ℝ≥0∞) := by
    rw [show (c : ℝ≥0∞) = ENNReal.ofReal (c : ℝ) from (ENNReal.ofReal_coe_nnreal).symm,
      schwarzianNorm_ball_le_iff c.coe_nonneg]
    intro z hz
    rw [hille_counterexample_schwarzian hε_pos hz, norm_div, norm_mul, norm_pow,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hnum_eq : ‖(1 : ℂ) + (ε : ℂ) ^ 2‖ = 1 + ε ^ 2 := by
      have : (1 : ℂ) + (ε : ℂ) ^ 2 = ((1 + ε ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnum_eq]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hden_le : (1 - ‖z‖ ^ 2) ^ 2 ≤ ‖(1 : ℂ) - z ^ 2‖ ^ 2 :=
      pow_le_pow_left₀ h1z2_pos.le (one_sub_norm_sq_le_norm_one_sub_sq z) 2
    have hden_pos : 0 < ‖(1 : ℂ) - z ^ 2‖ ^ 2 :=
      lt_of_lt_of_le (pow_pos h1z2_pos 2) hden_le
    calc (1 - ‖z‖ ^ 2) ^ 2 * (2 * (1 + ε ^ 2) / ‖(1 : ℂ) - z ^ 2‖ ^ 2)
        = (2 * (1 + ε ^ 2)) * ((1 - ‖z‖ ^ 2) ^ 2 / ‖(1 : ℂ) - z ^ 2‖ ^ 2) := by ring
      _ ≤ (2 * (1 + ε ^ 2)) * 1 := by
          gcongr
          exact (div_le_one hden_pos).mpr hden_le
      _ ≤ (c : ℝ) := by linarith
  have hinj : InjOn f (ball (0 : ℂ) 1) := hc f hf_diff hf_deriv hf_norm
  let t : ℝ := Real.pi / (2 * ε)
  let x₁ : ℂ := ((-Real.tanh t : ℝ) : ℂ)
  let x₂ : ℂ := ((Real.tanh t : ℝ) : ℂ)
  have ht_pos : 0 < t := div_pos Real.pi_pos (by positivity)
  have htanh_mem : Real.tanh t ∈ Set.Ioo (-1 : ℝ) 1 := Real.tanh_bijOn.mapsTo (mem_univ t)
  have htanh_pos : 0 < Real.tanh t := by
    by_contra hle
    push Not at hle
    have h0 : Real.artanh (Real.tanh t) ≤ 0 := Real.artanh_nonpos hle
    rw [Real.artanh_tanh t] at h0
    linarith
  have hx₁ : x₁ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos htanh_pos]
    exact htanh_mem.2
  have hx₂ : x₂ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos htanh_pos]
    exact htanh_mem.2
  have hx₁₂_ne : x₁ ≠ x₂ := by
    intro h
    have hre := Complex.ofReal_injective h
    linarith
  have hcay_tanh : ∀ s : ℝ,
      (1 + (Real.tanh s : ℂ)) / (1 - (Real.tanh s : ℂ)) =
        ((Real.exp (2 * s) : ℝ) : ℂ) := by
    intro s
    have h1 : (Real.tanh s : ℝ) = Real.sinh s / Real.cosh s := Real.tanh_eq_sinh_div_cosh s
    have hr : (1 + Real.tanh s) / (1 - Real.tanh s) = Real.exp (2 * s) := by
      rw [h1, Real.sinh_eq, Real.cosh_eq]
      have hden_pos : Real.exp s + Real.exp (-s) ≠ 0 := by positivity
      have h12 : Real.exp (2 * s) = Real.exp s * Real.exp s := by
        rw [two_mul, Real.exp_add]
      have h_inv : Real.exp (-s) = (Real.exp s)⁻¹ := Real.exp_neg s
      rw [h12, h_inv]
      have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
      field_simp [hden_pos, hexp_ne]
      ring
    exact_mod_cast hr
  have hφx₂ : rightHalfCayley x₂ = ((Real.exp (2 * t) : ℝ) : ℂ) := by
    simpa [rightHalfCayley, x₂] using hcay_tanh t
  have hφx₁ : rightHalfCayley x₁ = ((Real.exp (-2 * t) : ℝ) : ℂ) := by
    have h := hcay_tanh (-t)
    rw [Real.tanh_neg] at h
    simpa [rightHalfCayley, x₁, neg_mul] using h
  have hfx₂ : f x₂ = -1 := by
    dsimp [f]
    rw [hφx₂, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    have h_arg : Complex.I * (ε : ℂ) * ((2 * t : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      have hreal : ε * (2 * t) = Real.pi := by
        dsimp [t]
        field_simp [hε_pos.ne']
      calc Complex.I * (ε : ℂ) * ((2 * t : ℝ) : ℂ)
          = ((ε * (2 * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = (Real.pi : ℂ) * Complex.I := by rw [hreal]
    rw [h_arg, Complex.exp_pi_mul_I]
  have hfx₁ : f x₁ = -1 := by
    dsimp [f]
    rw [hφx₁, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    have h_arg : Complex.I * (ε : ℂ) * ((-2 * t : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
      have hreal : ε * (-2 * t) = -Real.pi := by
        dsimp [t]
        field_simp [hε_pos.ne']
      calc Complex.I * (ε : ℂ) * ((-2 * t : ℝ) : ℂ)
          = ((ε * (-2 * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = ((-Real.pi : ℝ) : ℂ) * Complex.I := by rw [hreal]
        _ = -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [h_arg, Complex.exp_neg_pi_mul_I]
  exact hx₁₂_ne (hinj hx₁ hx₂ (hfx₁.trans hfx₂.symm))

end Complex
