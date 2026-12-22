/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.Capacity
public import TauCeti.Analysis.PDE.Perron.Barrier

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Scaling Invariance and Outer Regularity of Variational Dirichlet Capacity

This module establishes the scaling, translation, and linear-isometry invariance of variational
Dirichlet $2$-capacity, the dyadic Wiener series, and classical barriers, together with the exact
unit-ball dyadic rescaling identity and outer regularity of capacity by finite unions of closed
balls.

All declarations are proved under standard Lean axioms without axioms beyond `{propext,
Classical.choice,
Quot.sound}`.
-/

public section

noncomputable section

open Filter Metric Module Set TopologicalSpace MeasureTheory InnerProductSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti.Wiener

/-! ### Section 1: Invariance and Scaling of Capacity, Wiener Series, and Barriers -/

section Scaling

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]

/-- The Dirichlet energy `lintegral` of a test function equals `ENNReal.ofReal` of its whole-space
Bochner integral. -/
theorem setLIntegral_enorm_fderiv_sq_eq_ofReal_integral [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] {U : Opens E} (φ : 𝓓(U, ℝ)) :
    ∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu =
      ENNReal.ofReal (∫ x, ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 ∂mu) := by
  have hcont : Continuous (fun x => ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2) :=
    ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).norm.pow 2
  have hcpt : HasCompactSupport (fun x => ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2) :=
    (φ.hasCompactSupport.fderiv ℝ).norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hint : Integrable (fun x => ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2) mu :=
    hcont.integrable_of_hasCompactSupport hcpt
  have hsupp : Function.support (fun x => ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2) ⊆ (U : Set E) := by
    intro x hx
    rw [Function.mem_support] at hx
    refine φ.tsupport_subset ?_
    by_contra hnot
    rw [fderiv_of_notMem_tsupport ℝ hnot] at hx
    simp at hx
  rw [setLIntegral_eq_of_support_subset hsupp,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma sInf_mul_image {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (S : Set ℝ≥0∞) :
    sInf ((fun b => c * b) '' S) = c * sInf S := by
  refine le_antisymm ?_ ?_
  · have hle : c⁻¹ * sInf ((fun b => c * b) '' S) ≤ sInf S := by
      refine le_sInf fun b hb => ?_
      have h1 : sInf ((fun b => c * b) '' S) ≤ c * b := sInf_le ⟨b, hb, rfl⟩
      calc c⁻¹ * sInf ((fun b => c * b) '' S) ≤ c⁻¹ * (c * b) := by gcongr
        _ = (c⁻¹ * c) * b := (mul_assoc _ _ _).symm
        _ = b := by rw [ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    calc sInf ((fun b => c * b) '' S)
        = (c * c⁻¹) * sInf ((fun b => c * b) '' S) := by
            rw [ENNReal.mul_inv_cancel hc0 hctop, one_mul]
      _ = c * (c⁻¹ * sInf ((fun b => c * b) '' S)) := mul_assoc _ _ _
      _ ≤ c * sInf S := by gcongr
  · refine le_sInf ?_
    rintro _ ⟨b, hb, rfl⟩
    dsimp only
    have := sInf_le hb
    gcongr

/-- Scaling the measure by a finite nonzero constant scales `dirichletCapacity` by the same
constant. -/
theorem dirichletCapacity_smul (mu : Measure E) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (K : Set E) (U : Opens E) :
    MeasureTheory.dirichletCapacity (c • mu) K U = c * MeasureTheory.dirichletCapacity mu K U := by
  simp only [MeasureTheory.dirichletCapacity_def]
  have heq :
      {a : ℝ≥0∞ | ∃ φ : 𝓓(U, ℝ), (∀ x ∈ K, 1 ≤ φ x) ∧
          a = ∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂(c • mu)} =
      (fun b => c * b) '' {b : ℝ≥0∞ | ∃ φ : 𝓓(U, ℝ), (∀ x ∈ K, 1 ≤ φ x) ∧
          b = ∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu} := by
    ext a
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      refine ⟨∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu, ⟨φ, hφ, rfl⟩, ?_⟩
      rw [Measure.restrict_smul, lintegral_smul_measure]
      rfl
    · rintro ⟨b, ⟨φ, hφ, rfl⟩, rfl⟩
      refine ⟨φ, hφ, ?_⟩
      rw [Measure.restrict_smul, lintegral_smul_measure]
      rfl
  rw [heq, sInf_mul_image hc0 hctop]

/-- The dyadic Wiener series is invariant under scaling by a positive finite constant. -/
theorem wienerSeries_smul (mu : Measure E) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (Ω : Set E) (x₀ : E) :
    MeasureTheory.wienerSeries (c • mu) Ω x₀ = MeasureTheory.wienerSeries mu Ω x₀ := by
  simp only [MeasureTheory.wienerSeries_def]
  refine tsum_congr fun k => ?_
  rw [dirichletCapacity_smul mu hc0 hctop, dirichletCapacity_smul mu hc0 hctop,
    ENNReal.mul_div_mul_left _ _ hc0 hctop]

/-- Any two additive Haar measures yield the exact same Wiener capacity series. -/
theorem wienerSeries_eq_of_isAddHaarMeasure [FiniteDimensional ℝ E] [BorelSpace E]
    (mu nu : Measure E) [mu.IsAddHaarMeasure] [nu.IsAddHaarMeasure] (Ω : Set E) (x₀ : E) :
    MeasureTheory.wienerSeries mu Ω x₀ = MeasureTheory.wienerSeries nu Ω x₀ := by
  have hsmul := Measure.isAddLeftInvariant_eq_smul mu nu
  have hc0 : Measure.addHaarScalarFactor mu nu ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hsmul
    have hpos : 0 < mu (ball (0 : E) 1) := measure_ball_pos mu 0 zero_lt_one
    rw [hsmul] at hpos
    exact lt_irrefl 0 hpos
  conv_lhs => rw [hsmul]
  exact wienerSeries_smul nu (ENNReal.coe_ne_zero.mpr hc0) ENNReal.coe_ne_top Ω x₀

/-- Translation invariance of `dirichletCapacity` for an additive Haar measure. -/
theorem dirichletCapacity_image_add_right [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (a : E) (K : Set E) (U : Opens E) :
    MeasureTheory.dirichletCapacity mu ((· + a) '' K)
        ⟨(· + a) '' (U : Set E), (Homeomorph.addRight a).isOpenMap _ U.isOpen⟩ =
      MeasureTheory.dirichletCapacity mu K U := by
  have hle : ∀ (b : E) (L : Set E) (V : Opens E),
      MeasureTheory.dirichletCapacity mu ((· + b) '' L)
          ⟨(· + b) '' (V : Set E), (Homeomorph.addRight b).isOpenMap _ V.isOpen⟩ ≤
        MeasureTheory.dirichletCapacity mu L V := by
    intro b L V
    let V' : Opens E := ⟨(· + b) '' (V : Set E), (Homeomorph.addRight b).isOpenMap _ V.isOpen⟩
    refine le_sInf fun c ⟨φ, hφ, hc⟩ => ?_
    let g : E → ℝ := fun x => φ (x - b)
    have hts : tsupport g ⊆ (V' : Set E) := by
      have hsupp : Function.support g = (Homeomorph.subRight b) ⁻¹' Function.support (φ : E → ℝ) :=
        rfl
      rw [tsupport, hsupp, ← (Homeomorph.subRight b).preimage_closure]
      intro x hx
      refine ⟨x - b, φ.tsupport_subset hx, sub_add_cancel x b⟩
    have hgc : HasCompactSupport g := by
      have hg : g = (φ : E → ℝ) ∘ (Homeomorph.subRight b) := rfl
      rw [hg]
      exact φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight b)
    let ψ : 𝓓(V', ℝ) := ⟨g, φ.contDiff.comp (contDiff_id.sub contDiff_const), hgc, hts⟩
    refine (MeasureTheory.dirichletCapacity_le_of_testFunction ψ ?_).trans_eq ?_
    · rintro _ ⟨x, hx, rfl⟩
      simpa [ψ, g] using hφ x hx
    · rw [hc, setLIntegral_enorm_fderiv_sq_eq_ofReal_integral mu ψ,
        setLIntegral_enorm_fderiv_sq_eq_ofReal_integral mu φ]
      congr 1
      have hfd : ∀ x, ‖fderiv ℝ (ψ : E → ℝ) x‖ ^ 2 = ‖fderiv ℝ (φ : E → ℝ) (x - b)‖ ^ 2 :=
        fun x => by
          have : fderiv ℝ (ψ : E → ℝ) x = fderiv ℝ (φ : E → ℝ) (x - b) := by
            change fderiv ℝ (fun y => (φ : E → ℝ) (y - b)) x = _
            exact fderiv_comp_sub b
          rw [this]
      simp_rw [hfd]
      exact integral_sub_right_eq_self (fun y => ‖fderiv ℝ (φ : E → ℝ) y‖ ^ 2) b
  refine le_antisymm (hle a K U) ?_
  let U' : Opens E := ⟨(· + a) '' (U : Set E), (Homeomorph.addRight a).isOpenMap _ U.isOpen⟩
  have h1 := hle (-a) ((· + a) '' K) U'
  have hK : (· + -a) '' ((· + a) '' K) = K := by
    ext x
    simp [add_assoc]
  have hUeq : (⟨(· + -a) '' (U' : Set E), (Homeomorph.addRight (-a)).isOpenMap _ U'.isOpen⟩ :
      Opens E) = U := by
    ext x
    simp [U', add_assoc]
  rw [hK, hUeq] at h1
  exact h1

private lemma dirichletCapacity_linearIsometryEquiv_le [BorelSpace E] [BorelSpace F]
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (T : E ≃ₗᵢ[ℝ] F) (L : Set E) (V : Opens E) :
    MeasureTheory.dirichletCapacity (ν.map T) (T '' L)
        ⟨T '' (V : Set E), T.toHomeomorph.isOpenMap _ V.isOpen⟩ ≤
      MeasureTheory.dirichletCapacity ν L V := by
  let V' : Opens F := ⟨T '' (V : Set E), T.toHomeomorph.isOpenMap _ V.isOpen⟩
  have _ : (ν.map T).IsAddHaarMeasure :=
    T.toAddEquiv.isAddHaarMeasure_map ν T.continuous T.symm.continuous
  refine le_sInf fun c ⟨φ, hφ, hc⟩ => ?_
  let g : F → ℝ := fun y => φ (T.symm y)
  have hts : tsupport g ⊆ (V' : Set F) := by
    have hsupp : Function.support g = T.symm.toHomeomorph ⁻¹' Function.support (φ : E → ℝ) := rfl
    rw [tsupport, hsupp, ← T.symm.toHomeomorph.preimage_closure]
    intro y hy
    exact ⟨T.symm y, φ.tsupport_subset hy, T.apply_symm_apply y⟩
  have hgc : HasCompactSupport g := by
    have hg : g = (φ : E → ℝ) ∘ T.symm.toHomeomorph := rfl
    rw [hg]
    exact φ.hasCompactSupport.comp_homeomorph T.symm.toHomeomorph
  let ψ : 𝓓(V', ℝ) := ⟨g, φ.contDiff.comp T.symm.contDiff, hgc, hts⟩
  refine (MeasureTheory.dirichletCapacity_le_of_testFunction ψ ?_).trans_eq ?_
  · rintro _ ⟨x, hx, rfl⟩
    simpa [ψ, g] using hφ x hx
  · rw [hc, setLIntegral_enorm_fderiv_sq_eq_ofReal_integral (ν.map T) ψ,
      setLIntegral_enorm_fderiv_sq_eq_ofReal_integral ν φ]
    congr 1
    have hfd : ∀ y, ‖fderiv ℝ (ψ : F → ℝ) y‖ ^ 2 = ‖fderiv ℝ (φ : E → ℝ) (T.symm y)‖ ^ 2 := by
      intro y
      have hcomp : HasFDerivAt (ψ : F → ℝ)
          ((fderiv ℝ (φ : E → ℝ) (T.symm y)).comp
            T.symm.toContinuousLinearEquiv.toContinuousLinearMap) y :=
        ((φ.contDiff.differentiable (by simp) (T.symm y)).hasFDerivAt).comp y
          T.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      rw [hcomp.fderiv]
      have hop : ‖(fderiv ℝ (φ : E → ℝ) (T.symm y)).comp
          T.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ =
          ‖fderiv ℝ (φ : E → ℝ) (T.symm y)‖ := by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
          simpa [LinearIsometryEquiv.norm_map] using
            ContinuousLinearMap.le_opNorm (fderiv ℝ (φ : E → ℝ) (T.symm y)) (T.symm v)
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
          have := ContinuousLinearMap.le_opNorm
            ((fderiv ℝ (φ : E → ℝ) (T.symm y)).comp
              T.symm.toContinuousLinearEquiv.toContinuousLinearMap) (T v)
          simpa [LinearIsometryEquiv.norm_map] using this
      rw [hop]
    have hcontψ : Continuous (fun y => ‖fderiv ℝ (ψ : F → ℝ) y‖ ^ 2) :=
      ((ψ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).norm.pow 2
    rw [integral_map T.continuous.aemeasurable hcontψ.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [hfd (T x), T.symm_apply_apply]

/-- Linear isometry invariance of `dirichletCapacity`. -/
theorem dirichletCapacity_linearIsometryEquiv [BorelSpace E] [BorelSpace F]
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (e : E ≃ₗᵢ[ℝ] F) (K : Set E) (U : Opens E) :
    MeasureTheory.dirichletCapacity (mu.map e) (e '' K)
        ⟨e '' (U : Set E), e.toHomeomorph.isOpenMap _ U.isOpen⟩ =
      MeasureTheory.dirichletCapacity mu K U := by
  let U' : Opens F := ⟨e '' (U : Set E), e.toHomeomorph.isOpenMap _ U.isOpen⟩
  have hmap_symm : (mu.map e).map e.symm = mu := by
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp
  refine le_antisymm (dirichletCapacity_linearIsometryEquiv_le mu e K U) ?_
  have _ : (mu.map e).IsAddHaarMeasure :=
    e.toAddEquiv.isAddHaarMeasure_map mu e.continuous e.symm.continuous
  have hback := dirichletCapacity_linearIsometryEquiv_le (mu.map e) e.symm (e '' K) U'
  have hK : e.symm '' (e '' K) = K := by
    ext x
    simp
  have hUeq : (⟨e.symm '' (U' : Set F), e.symm.toHomeomorph.isOpenMap _ U'.isOpen⟩ : Opens E) =
      U := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  rw [hmap_symm, hK, hUeq] at hback
  exact hback

/-- Invariance of `HasWienerConditionAt` under `T x = e (x - x₀)`. -/
theorem hasWienerConditionAt_iff_linearIsometryEquiv_sub [BorelSpace E]
    [FiniteDimensional ℝ F] [BorelSpace F] (mu : Measure E) [mu.IsAddHaarMeasure]
    (nu : Measure F) [nu.IsAddHaarMeasure] (e : E ≃ₗᵢ[ℝ] F) (Ω : Set E) (x₀ : E) :
    MeasureTheory.HasWienerConditionAt mu Ω x₀ ↔
      MeasureTheory.HasWienerConditionAt nu ((fun x => e (x - x₀)) '' Ω) 0 := by
  let T : E → F := fun x => e (x - x₀)
  have _ : (mu.map e).IsAddHaarMeasure :=
    e.toAddEquiv.isAddHaarMeasure_map mu e.continuous e.symm.continuous
  have hnu : MeasureTheory.wienerSeries nu (T '' Ω) 0 =
      MeasureTheory.wienerSeries (mu.map e) (T '' Ω) 0 :=
    wienerSeries_eq_of_isAddHaarMeasure nu (mu.map e) (T '' Ω) 0
  rw [MeasureTheory.hasWienerConditionAt_def, MeasureTheory.hasWienerConditionAt_def,
    show (fun x => e (x - x₀)) = T from rfl, hnu]
  simp only [MeasureTheory.wienerSeries_def]
  suffices hterm : ∀ k : ℕ,
      MeasureTheory.dirichletCapacity (mu.map e)
          ((T '' Ω)ᶜ ∩ closedBall (0 : F) ((2 : ℝ)⁻¹ ^ k))
          ⟨ball (0 : F) (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
        MeasureTheory.dirichletCapacity (mu.map e)
          (closedBall (0 : F) ((2 : ℝ)⁻¹ ^ k))
          ⟨ball (0 : F) (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ =
      MeasureTheory.dirichletCapacity mu
          (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
        MeasureTheory.dirichletCapacity mu
          (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ by
    simp_rw [hterm]
  intro k
  have himg_ball : ∀ r : ℝ, e '' ((· + (-x₀)) '' ball x₀ r) = ball (0 : F) r := by
    intro r
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [mem_ball_zero_iff]
      dsimp only
      rw [← sub_eq_add_neg, LinearIsometryEquiv.norm_map]
      simpa [mem_ball, dist_eq_norm] using hx
    · intro hy
      refine ⟨e.symm y, ⟨e.symm y + x₀, ?_, by simp⟩, by simp⟩
      simpa [mem_ball, dist_eq_norm] using hy
  have himg_cball : ∀ r : ℝ, e '' ((· + (-x₀)) '' closedBall x₀ r) = closedBall (0 : F) r := by
    intro r
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff]
      dsimp only
      rw [← sub_eq_add_neg, LinearIsometryEquiv.norm_map]
      simpa [mem_closedBall, dist_eq_norm] using hx
    · intro hy
      refine ⟨e.symm y, ⟨e.symm y + x₀, ?_, by simp⟩, by simp⟩
      simpa [mem_closedBall, dist_eq_norm] using hy
  have himg_inter :
      e '' ((· + (-x₀)) '' (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))) =
        (T '' Ω)ᶜ ∩ closedBall (0 : F) ((2 : ℝ)⁻¹ ^ k) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, ⟨hxΩ, hxB⟩, rfl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hzΩ, hz⟩
        have hzx : z = x := by
          have hsub : z - x₀ = x + -x₀ := e.injective hz
          rw [← sub_eq_add_neg] at hsub
          exact sub_left_inj.mp hsub
        exact hxΩ (hzx ▸ hzΩ)
      · rw [mem_closedBall_zero_iff]
        dsimp only
        rw [← sub_eq_add_neg, LinearIsometryEquiv.norm_map]
        simpa [mem_closedBall, dist_eq_norm] using hxB
    · rintro ⟨hyΩ, hyB⟩
      refine ⟨e.symm y, ⟨e.symm y + x₀, ⟨?_, ?_⟩, by simp⟩, by simp⟩
      · intro hmem
        exact hyΩ ⟨e.symm y + x₀, hmem, by simp [T]⟩
      · simpa [mem_closedBall, dist_eq_norm] using hyB
  let W₁ : Opens E :=
    ⟨(· + (-x₀)) '' ball x₀ (2 * (2 : ℝ)⁻¹ ^ k),
      (Homeomorph.addRight (-x₀)).isOpenMap _ isOpen_ball⟩
  let W₂ : Opens F := ⟨e '' (W₁ : Set E), e.toHomeomorph.isOpenMap _ W₁.isOpen⟩
  have h1 := (dirichletCapacity_linearIsometryEquiv mu e
    ((· + (-x₀)) '' (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))) W₁).trans
    (dirichletCapacity_image_add_right mu (-x₀) (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
      ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩)
  have h2 := (dirichletCapacity_linearIsometryEquiv mu e
    ((· + (-x₀)) '' closedBall x₀ ((2 : ℝ)⁻¹ ^ k)) W₁).trans
    (dirichletCapacity_image_add_right mu (-x₀) (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
      ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩)
  have hUeq : W₂ = ⟨ball (0 : F) (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ := by
    ext y
    exact Set.ext_iff.mp (himg_ball (2 * (2 : ℝ)⁻¹ ^ k)) y
  change MeasureTheory.dirichletCapacity (mu.map e) _ W₂ = _ at h1 h2
  rw [himg_inter, hUeq] at h1
  rw [himg_cball, hUeq] at h2
  rw [h1, h2]

/-- Dilation scaling of `dirichletCapacity` with respect to `volume` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem dirichletCapacity_smul_set {n : ℕ} {r : ℝ} (hr : 0 < r)
    (K : Set (EuclideanSpace ℝ (Fin n))) (U : Opens (EuclideanSpace ℝ (Fin n))) :
    MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin n)))
        ((r • ·) '' K)
        ⟨(r • ·) '' (U : Set _), (Homeomorph.smulOfNeZero r hr.ne').isOpenMap _ U.isOpen⟩ =
      ENNReal.ofReal (r ^ ((n : ℝ) - 2)) *
        MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin n))) K U := by
  have hle : ∀ {s : ℝ} (hs : 0 < s) (L : Set (EuclideanSpace ℝ (Fin n)))
      (V : Opens (EuclideanSpace ℝ (Fin n))),
      MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin n)))
          ((s • ·) '' L)
          ⟨(s • ·) '' (V : Set _), (Homeomorph.smulOfNeZero s hs.ne').isOpenMap _ V.isOpen⟩ ≤
        ENNReal.ofReal (s ^ ((n : ℝ) - 2)) *
          MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin n))) L V := by
    intro s hs L V
    let V' : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨(s • ·) '' (V : Set _), (Homeomorph.smulOfNeZero s hs.ne').isOpenMap _ V.isOpen⟩
    rw [MeasureTheory.dirichletCapacity_def (K := L) (U := V),
      ← sInf_mul_image (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne'
        ENNReal.ofReal_ne_top]
    refine le_sInf ?_
    rintro _ ⟨c, ⟨φ, hφ, rfl⟩, rfl⟩
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ (s⁻¹ • y)
    have hcomp : g = (φ : _ → ℝ) ∘ (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne')) := rfl
    have hts : tsupport g ⊆ (V' : Set _) := by
      have hsupp : Function.support g =
          (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne')) ⁻¹' Function.support (φ : _ → ℝ) := rfl
      rw [tsupport, hsupp, ← (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne')).preimage_closure]
      intro y hy
      exact ⟨s⁻¹ • y, φ.tsupport_subset hy, smul_inv_smul₀ hs.ne' y⟩
    have hgc : HasCompactSupport g := by
      rw [hcomp]
      exact φ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne'))
    let ψ : 𝓓(V', ℝ) := ⟨g, φ.contDiff.comp (contDiff_id.const_smul s⁻¹), hgc, hts⟩
    refine (MeasureTheory.dirichletCapacity_le_of_testFunction ψ ?_).trans_eq ?_
    · rintro _ ⟨x, hx, rfl⟩
      simpa [ψ, g, inv_smul_smul₀ hs.ne'] using hφ x hx
    · dsimp only
      rw [setLIntegral_enorm_fderiv_sq_eq_ofReal_integral volume ψ,
        setLIntegral_enorm_fderiv_sq_eq_ofReal_integral volume φ,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
      congr 1
      have hfd : ∀ y, ‖fderiv ℝ (ψ : _ → ℝ) y‖ ^ 2 =
          (s⁻¹) ^ 2 * ‖fderiv ℝ (φ : _ → ℝ) (s⁻¹ • y)‖ ^ 2 := by
        intro y
        have h1 : HasFDerivAt (ψ : _ → ℝ) (s⁻¹ • fderiv ℝ (φ : _ → ℝ) (s⁻¹ • y)) y := by
          have h2 : HasFDerivAt (fun v => φ (s⁻¹ • v))
              ((fderiv ℝ (φ : _ → ℝ) (s⁻¹ • y)).comp
                (s⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
            ((φ.contDiff.differentiable (by simp) (s⁻¹ • y)).hasFDerivAt).comp y
              ((hasFDerivAt_id y).const_smul s⁻¹)
          have hclm : (fderiv ℝ (φ : _ → ℝ) (s⁻¹ • y)).comp
              (s⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) =
              s⁻¹ • fderiv ℝ (φ : _ → ℝ) (s⁻¹ • y) := by
            ext v
            simp
          rw [hclm] at h2
          exact h2
        rw [h1.fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), mul_pow]
      simp_rw [hfd]
      rw [integral_const_mul,
        Measure.integral_comp_smul volume (fun z => ‖fderiv ℝ (φ : _ → ℝ) z‖ ^ 2) s⁻¹,
        finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_pow, inv_inv,
        abs_of_pos (pow_pos hs n), Real.rpow_sub hs, Real.rpow_natCast, Real.rpow_two]
      field_simp [hs.ne']
  refine le_antisymm (hle hr K U) ?_
  let U' : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(r • ·) '' (U : Set _), (Homeomorph.smulOfNeZero r hr.ne').isOpenMap _ U.isOpen⟩
  have hback := hle (inv_pos.mpr hr) ((r • ·) '' K) U'
  have hK : (r⁻¹ • ·) '' ((r • ·) '' K) = K := by
    ext x
    simp [inv_smul_smul₀ hr.ne']
  have hUeq :
      (⟨(r⁻¹ • ·) '' (U' : Set _),
        (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')).isOpenMap _ U'.isOpen⟩ :
        Opens (EuclideanSpace ℝ (Fin n))) = U := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa [inv_smul_smul₀ hr.ne'] using hy
    · intro hx
      exact ⟨r • x, ⟨x, hx, rfl⟩, inv_smul_smul₀ hr.ne' x⟩
  rw [hK, hUeq] at hback
  have hmul : ENNReal.ofReal (r ^ ((n : ℝ) - 2)) *
      MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin n))) K U ≤
      ENNReal.ofReal (r ^ ((n : ℝ) - 2)) *
        (ENNReal.ofReal (r⁻¹ ^ ((n : ℝ) - 2)) *
          MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin n)))
            ((r • ·) '' K) U') := by
    gcongr
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.mul_rpow hr.le
    (inv_nonneg.2 hr.le), mul_inv_cancel₀ hr.ne', Real.one_rpow, ENNReal.ofReal_one,
    one_mul] at hmul
  exact hmul

/-- Each dyadic term of `wienerSeries volume Ω 0` equals the normalized unit-ball capacity of the
rescaled complement slice `((2⁻¹ * 2 ^ k) • ·) '' (Ωᶜ ∩ closedBall 0 (2⁻¹ ^ k))`. -/
theorem wienerSeries_term_eq_unitBall {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (Ωᶜ ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ)⁻¹ ^ k))
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
      MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ)⁻¹ ^ k))
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ =
    MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin n)))
        ((((2 : ℝ)⁻¹ * (2 : ℝ) ^ k) • ·) ''
          (Ωᶜ ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ)⁻¹ ^ k)))
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) 1, isOpen_ball⟩ /
      MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) 1, isOpen_ball⟩ := by
  set s : ℝ := (2 : ℝ)⁻¹ * (2 : ℝ) ^ k
  have hs : 0 < s := by positivity
  have hsmul_ball : (s • ·) '' ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (2 : ℝ)⁻¹ ^ k) =
      ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
      rw [mem_ball_zero_iff] at hx
      have hsr : s * (2 * (2 : ℝ)⁻¹ ^ k) = 1 := by
        dsimp [s]
        rw [inv_pow]
        field_simp
      nlinarith
    · intro hy
      refine ⟨s⁻¹ • y, ?_, smul_inv_smul₀ hs.ne' y⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
      rw [mem_ball_zero_iff] at hy
      have hsr : s⁻¹ = 2 * (2 : ℝ)⁻¹ ^ k := by
        dsimp [s]
        rw [inv_pow]
        field_simp
      have hpos : 0 < 2 * (2 : ℝ)⁻¹ ^ k := by positivity
      rw [hsr]
      nlinarith
  have hsmul_cball : (s • ·) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ)⁻¹ ^ k) =
      closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
      rw [mem_closedBall_zero_iff] at hx
      have hsr : s * (2 : ℝ)⁻¹ ^ k = 1 / 2 := by
        dsimp [s]
        rw [inv_pow]
        field_simp
      nlinarith
    · intro hy
      refine ⟨s⁻¹ • y, ?_, smul_inv_smul₀ hs.ne' y⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
      rw [mem_closedBall_zero_iff] at hy
      have hsr : s⁻¹ * (1 / 2) = (2 : ℝ)⁻¹ ^ k := by
        dsimp [s]
        rw [inv_pow]
        field_simp
      have hsinv : 0 < s⁻¹ := inv_pos.mpr hs
      nlinarith [hsr, hsinv]
  let B₀ : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩
  let Bs : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(s • ·) '' (B₀ : Set _), (Homeomorph.smulOfNeZero s hs.ne').isOpenMap _ B₀.isOpen⟩
  have hU : Bs = ⟨ball 0 1, isOpen_ball⟩ := by
    ext y
    exact Set.ext_iff.mp hsmul_ball y
  have h1 := dirichletCapacity_smul_set (n := n) hs (Ωᶜ ∩ closedBall 0 ((2 : ℝ)⁻¹ ^ k)) B₀
  have h2 := dirichletCapacity_smul_set (n := n) hs (closedBall 0 ((2 : ℝ)⁻¹ ^ k)) B₀
  change MeasureTheory.dirichletCapacity _ _ Bs = _ at h1 h2
  rw [hU] at h1 h2
  rw [hsmul_cball] at h2
  rw [h1, h2, ENNReal.mul_div_mul_left _ _
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne' ENNReal.ofReal_ne_top]

/-- Exact scaling formula for closed-ball capacity:
`cap_2(closedBall 0 r, ball 0 (2*r)) = r^(n-2) * cap_2(closedBall 0 1, ball 0 2)`. -/
theorem dirichletCapacity_closedBall_eq_rpow_mul {n : ℕ} {r : ℝ} (hr : 0 < r) :
    MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r), isOpen_ball⟩ =
      ENNReal.ofReal (r ^ ((n : ℝ) - 2)) *
        MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
          ⟨ball (0 : EuclideanSpace ℝ (Fin n)) 2, isOpen_ball⟩ := by
  have hcball : (r • ·) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
      closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      rw [mem_closedBall_zero_iff] at hx
      nlinarith
    · intro hy
      refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr.ne' y⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
        inv_mul_le_iff₀ hr, mul_one]
      exact mem_closedBall_zero_iff.mp hy
  have hball : (r • ·) '' ball (0 : EuclideanSpace ℝ (Fin n)) 2 =
      ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      rw [mem_ball_zero_iff] at hx
      nlinarith
    · intro hy
      refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr.ne' y⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
        inv_mul_lt_iff₀ hr]
      have : ‖y‖ < 2 * r := mem_ball_zero_iff.mp hy
      linarith
  let B₂ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 2, isOpen_ball⟩
  let Br : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(r • ·) '' (B₂ : Set _), (Homeomorph.smulOfNeZero r hr.ne').isOpenMap _ B₂.isOpen⟩
  have hU : Br = ⟨ball 0 (2 * r), isOpen_ball⟩ := by
    ext y
    exact Set.ext_iff.mp hball y
  have h := dirichletCapacity_smul_set (n := n) hr
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) B₂
  change MeasureTheory.dirichletCapacity _ _ Br = _ at h
  rw [hcball, hU] at h
  exact h

/-- Transfer of `SubharmonicOn` across `T x = e (x - x₀)` for a linear isometry equivalence `e`. -/
theorem subharmonicOn_comp_linearIsometryEquiv_sub [FiniteDimensional ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ F] [BorelSpace F] (e : E ≃ₗᵢ[ℝ] F) (x₀ : E) {u : F → ℝ} {U : Set E}
    (hu : TauCeti.SubharmonicOn u ((fun x => e (x - x₀)) '' U)) :
    TauCeti.SubharmonicOn (fun x => u (e (x - x₀))) U := by
  let T : E ≃ₜ F := (Homeomorph.subRight x₀).trans e.toHomeomorph
  have hT : ∀ x, T x = e (x - x₀) := fun _ => rfl
  refine ⟨hu.continuousOn.comp T.continuous.continuousOn (fun x hx => ⟨x, hx, rfl⟩), fun x hx => ?_⟩
  have hmeas_eq : ∃ c : ℝ≥0, c ≠ 0 ∧
      (volume : Measure F) = (c : ℝ≥0∞) • (volume : Measure E).map T := by
    have hmap_haar : ((volume : Measure E).map T).IsAddHaarMeasure := by
      have hsub_eq : (volume : Measure E).map (fun z => z + (-x₀)) = volume :=
        map_add_right_eq_self volume (-x₀)
      have hcomp : (volume : Measure E).map T =
          ((volume : Measure E).map (fun z => z + (-x₀))).map e := by
        rw [Measure.map_map e.continuous.measurable (measurable_add_const (-x₀))]
        congr 1
        ext z
        simp [T, sub_eq_add_neg]
      rw [hcomp, hsub_eq]
      exact e.toAddEquiv.isAddHaarMeasure_map volume e.continuous e.symm.continuous
    refine ⟨Measure.addHaarScalarFactor volume ((volume : Measure E).map T), ?_,
      Measure.isAddLeftInvariant_eq_smul volume ((volume : Measure E).map T)⟩
    intro h0
    have hsmul := Measure.isAddLeftInvariant_eq_smul volume ((volume : Measure E).map T)
    rw [h0, zero_smul] at hsmul
    have hpos : 0 < (volume : Measure F) (ball 0 1) := measure_ball_pos volume 0 zero_lt_one
    rw [hsmul] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨c, hc0, hc⟩ := hmeas_eq
  refine (hu.frequently_le_setAverage (T x) ⟨x, hx, rfl⟩).mono fun r hr => ?_
  have hball_pre : T ⁻¹' ball (T x) r = ball x r := by
    ext y
    simp only [mem_preimage, mem_ball, dist_eq_norm, hT, ← map_sub,
      LinearIsometryEquiv.norm_map, sub_sub_sub_cancel_right]
  have havg : ⨍ y in ball (T x) r, u y ∂volume = ⨍ z in ball x r, u (T z) ∂volume := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
    have hmeas_ball : MeasurableSet (ball (T x) r) := isOpen_ball.measurableSet
    rw [hc, setAverage_eq, setAverage_eq, Measure.restrict_smul, integral_smul_measure,
      measureReal_def, measureReal_def, FunLike.coe_smul, Pi.smul_apply,
      Measure.map_apply T.continuous.measurable hmeas_ball, hball_pre,
      T.measurableEmbedding.setIntegral_map, hball_pre]
    simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_inv_rev]
    field_simp [hc_pos.ne']
  rw [← hT x]
  exact hr.trans_eq havg

/-- Transfer of `∃ w, IsBarrier Ω x₀ w` across `T x = e (x - x₀)`. -/
theorem exists_isBarrier_iff_linearIsometryEquiv_sub [FiniteDimensional ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ F] [BorelSpace F] (e : E ≃ₗᵢ[ℝ] F) (Ω : Set E) (x₀ : E) :
    (∃ w : E → ℝ, TauCeti.IsBarrier Ω x₀ w) ↔
      (∃ w' : F → ℝ, TauCeti.IsBarrier ((fun x => e (x - x₀)) '' Ω) 0 w') := by
  let T : E ≃ₜ F := (Homeomorph.subRight x₀).trans e.toHomeomorph
  have hT_fun : (fun x => e (x - x₀)) = T := rfl
  have hT : ∀ x, T x = e (x - x₀) := fun _ => rfl
  have hT_symm : ∀ y, T.symm y = e.symm y + x₀ := fun _ => rfl
  have hcl : closure (T '' Ω) = T '' closure Ω := T.image_closure Ω |>.symm
  rw [hT_fun]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun y => w (T.symm y), ?_, ?_, ?_, ?_⟩
    · have hsub : TauCeti.SubharmonicOn (-fun y => w (e.symm (y - 0) + x₀)) (T '' Ω) := by
        have hcomp := subharmonicOn_comp_linearIsometryEquiv_sub e.symm (-e x₀) (u := -w)
          (U := T '' Ω)
        have himg : (fun y => e.symm (y - -e x₀)) '' (T '' Ω) = Ω := by
          ext z
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            simpa [T, sub_neg_eq_add, map_sub] using hx
          · intro hz
            refine ⟨T z, ⟨z, hz, rfl⟩, ?_⟩
            simp [T, sub_neg_eq_add, map_sub]
        rw [himg] at hcomp
        convert hcomp hw.subharmonicOn_neg using 1
        ext y
        simp [sub_neg_eq_add, map_add]
      convert hsub using 1
      ext y
      simp [hT_symm]
    · rw [hcl]
      exact hw.continuousOn.comp T.symm.continuous.continuousOn
        (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)
    · simpa [hT_symm] using hw.apply_self
    · intro y hy hy0
      rw [hcl] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hx0 : x ≠ x₀ := by
        intro h
        exact hy0 (by simp [hT, h])
      simpa using hw.pos x hx hx0
  · rintro ⟨w', hw'⟩
    refine ⟨fun x => w' (T x), ?_, ?_, ?_, ?_⟩
    · exact subharmonicOn_comp_linearIsometryEquiv_sub e x₀ hw'.subharmonicOn_neg
    · exact hw'.continuousOn.comp T.continuous.continuousOn
        (fun x hx => by rw [hcl]; exact ⟨x, hx, rfl⟩)
    · simpa [hT] using hw'.apply_self
    · intro x hx hx0
      have hTx0 : T x ≠ 0 := by
        intro h
        exact hx0 (sub_eq_zero.mp (e.injective (by simpa [hT] using h)))
      exact hw'.pos (T x) (by rw [hcl]; exact ⟨x, hx, rfl⟩) hTx0

end Scaling

/-! ### Section 2: Outer Regularity by Finite Unions of Closed Balls -/

section OuterRegularity

/-- A finite union of positive-radius closed balls inside `U`. -/
@[expose] def isFiniteClosedBallUnionIn {E : Type*} [PseudoMetricSpace E]
    (s : Finset (E × ℝ)) (U : Set E) : Prop :=
  ∀ p ∈ s, 0 < p.2 ∧ closedBall p.1 p.2 ⊆ U

/-- The union of closed balls indexed by `s`. -/
@[expose] def closedBallUnion {E : Type*} [PseudoMetricSpace E] (s : Finset (E × ℝ)) : Set E :=
  ⋃ p ∈ s, closedBall p.1 p.2

@[simp] theorem mem_closedBallUnion {E : Type*} [PseudoMetricSpace E] {s : Finset (E × ℝ)}
    {x : E} : x ∈ closedBallUnion s ↔ ∃ p ∈ s, x ∈ closedBall p.1 p.2 := by
  simp [closedBallUnion]

theorem closedBallUnion_singleton {E : Type*} [PseudoMetricSpace E] (p : E × ℝ) :
    closedBallUnion ({p} : Finset (E × ℝ)) = closedBall p.1 p.2 := by
  ext x
  simp [mem_closedBallUnion]

theorem isCompact_closedBallUnion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Finset (E × ℝ)) :
    IsCompact (closedBallUnion s) :=
  s.isCompact_biUnion fun p _ => isCompact_closedBall p.1 p.2

theorem closedBallUnion_subset {E : Type*} [PseudoMetricSpace E] {s : Finset (E × ℝ)} {U : Set E}
    (hs : isFiniteClosedBallUnionIn s U) :
    closedBallUnion s ⊆ U := by
  rintro x hx
  simp only [closedBallUnion, mem_iUnion] at hx
  obtain ⟨p, hp, hxp⟩ := hx
  exact (hs p hp).2 hxp

/-- **Outer regularity of `dirichletCapacity` by finite unions of closed balls.** For any compact
`K ⊆ V` with `V` open and any threshold `c > cap_2(K, U)`, there is a finite union `F` of
positive-radius closed balls inside `V` with `K ⊆ interior F` and `cap_2(F, U) < c`. -/
theorem exists_finiteClosedBallUnion_dirichletCapacity_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (mu : Measure E)
    {K V : Set E} {U : Opens E} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    {c : ℝ≥0∞} (hc : MeasureTheory.dirichletCapacity mu K U < c) :
    ∃ s : Finset (E × ℝ), isFiniteClosedBallUnionIn s V ∧
      K ⊆ interior (closedBallUnion s) ∧
      MeasureTheory.dirichletCapacity mu (closedBallUnion s) U < c := by
  classical
  rw [MeasureTheory.dirichletCapacity_def] at hc
  obtain ⟨a, ⟨φ, hφ, rfl⟩, hac⟩ := sInf_lt_iff.mp hc
  have hfin : (∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu) < ⊤ :=
    hac.trans_le le_top
  -- Pick `δ > 0` so that `(1 + δ) ^ 2 * a < c`.
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧
      ENNReal.ofReal ((1 + δ) ^ 2) *
        (∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu) < c := by
    have htend : Tendsto (fun δ : ℝ => ENNReal.ofReal ((1 + δ) ^ 2) *
        (∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu)) (𝓝[>] (0 : ℝ))
        (𝓝 (ENNReal.ofReal ((1 + 0) ^ 2) *
          (∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu))) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr hfin.ne)
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (((continuous_const.add continuous_id).pow 2).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    simp only [add_zero, one_pow, ENNReal.ofReal_one, one_mul] at htend
    obtain ⟨δ, hδc, hδ0⟩ := ((htend.eventually (gt_mem_nhds hac)).and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ0, hδc⟩
  obtain ⟨δ, hδ, hδc⟩ := hδ_exists
  let W : Set E := V ∩ {x : E | 1 < (1 + δ) * φ x}
  have hW : IsOpen W :=
    hV.inter (isOpen_lt continuous_const (continuous_const.mul φ.contDiff.continuous))
  have hKW : K ⊆ W := fun x hx => ⟨hKV hx, by
    change 1 < (1 + δ) * φ x
    calc (1 : ℝ) < 1 + δ := by linarith
      _ = (1 + δ) * 1 := (mul_one _).symm
      _ ≤ (1 + δ) * φ x := mul_le_mul_of_nonneg_left (hφ x hx) (by linarith)⟩
  have hrad : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ W := fun x hx =>
    nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds (hKW hx))
  choose r hr_pos hrW using hrad
  -- Cover `K` by finitely many open balls `ball x (r x)`.
  have hcov : K ⊆ ⋃ x : K, ball (x : E) (r x.val x.property) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos x hx)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : E) (r x.val x.property))
    (fun _ => isOpen_ball) hcov
  let s : Finset (E × ℝ) := t.image fun x => (x.val, r x.val x.property)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨x, _, rfl⟩ := hp
    exact ⟨hr_pos x.val x.property, (hrW x.val x.property).trans inter_subset_left⟩
  · have hopen : IsOpen (⋃ p ∈ s, ball p.1 p.2) := isOpen_biUnion fun _ _ => isOpen_ball
    have hsub1 : K ⊆ ⋃ p ∈ s, ball p.1 p.2 := fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion₂.mpr ⟨(y.val, r y.val y.property), Finset.mem_image_of_mem _ hy, hxy⟩
    have hsub2 : (⋃ p ∈ s, ball p.1 p.2) ⊆ closedBallUnion s :=
      iUnion₂_mono fun _ _ => ball_subset_closedBall
    exact hsub1.trans (interior_maximal hsub2 hopen)
  · let ψ : 𝓓(U, ℝ) := (1 + δ) • φ
    have hψ_ge : ∀ x ∈ closedBallUnion s, 1 ≤ ψ x := by
      intro x hx
      simp only [closedBallUnion, mem_iUnion] at hx
      obtain ⟨p, hp, hxp⟩ := hx
      rw [Finset.mem_image] at hp
      obtain ⟨y, _, rfl⟩ := hp
      have hxW := hrW y.val y.property hxp
      exact hxW.2.le
    refine (MeasureTheory.dirichletCapacity_le_of_testFunction ψ hψ_ge).trans_lt ?_
    have hfd : ∀ x, ‖fderiv ℝ (ψ : E → ℝ) x‖ₑ ^ 2 =
        ENNReal.ofReal ((1 + δ) ^ 2) * ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 := by
      intro x
      have hψeq : (ψ : E → ℝ) = (1 + δ) • (φ : E → ℝ) := rfl
      rw [hψeq, fderiv_const_smul (φ.contDiff.differentiable (by simp) x),
        eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (by linarith),
        ← ENNReal.ofReal_pow (by linarith)]
    simp_rw [hfd, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact hδc

end OuterRegularity

end TauCeti.Wiener

end
