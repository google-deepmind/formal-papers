/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.CauchyKernel
public import PaperLib.Analysis.Complex.DiskSpace.HardyMultiplier
public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
public import TauCeti.Analysis.Fourier.Hardy.Multiplier

import PaperLib.Analysis.Complex.HardySpace.Beurling
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Toeplitz Operators on Disc Hardy Spaces $H^p(\mathbb{D})$ ($1 < p < \infty$)

Constructs the isometric radial-boundary $H^\infty$ homomorphism
`Complex.HInftyBanachAlg.toHardyMultiplierLp` into `Lp ℂ ∞ unitCircleMeasure` (and
`Complex.HInftyBanachAlg.toHardyMultiplier` into `TauCeti.hardyMultiplierAlgebra`), the bounded
Toeplitz operator `Complex.DiskHardySpace.toeplitz p hp φ : DiskHardySpace p →L[ℂ]
DiskHardySpace p` for $1 < p < \infty$ via the M. Riesz projection `rieszProj p hp`, and the
canonical Hilbert-space equivalence `Complex.DiskHardySpace.toHardySpace : DiskHardySpace 2 ≃ₗᵢ[ℂ]
TauCeti.HardySpace`.

## Main declarations

- `Complex.HInftyBanachAlg.toHardyMultiplierLp`,
  `Complex.HInftyBanachAlg.coeFn_toHardyMultiplierLp`,
  `Complex.HInftyBanachAlg.norm_toHardyMultiplierLp`,
  `Complex.HInftyBanachAlg.isometry_toHardyMultiplierLp`,
  `Complex.HInftyBanachAlg.toHardyMultiplierLp_hInftyCoord`,
  `Complex.HInftyBanachAlg.toHardyMultiplier`,
  `Complex.HInftyBanachAlg.coeFn_toHardyMultiplier`: radial-boundary embedding
  $H^\infty_b(\mathbb{D}) \hookrightarrow H^\infty(\mathbb{T}) \subset L^\infty(\mathbb{T})$.
- `Complex.DiskHardySpace.toeplitz`, `Complex.DiskHardySpace.toeplitz_apply`,
  `Complex.DiskHardySpace.norm_toeplitz_apply_le`, `Complex.DiskHardySpace.norm_toeplitz_le`,
  `Complex.DiskHardySpace.toeplitz_one`, `Complex.DiskHardySpace.toeplitz_const`: Toeplitz
  operators $T_\varphi f = P_+(\varphi f)$ on `DiskHardySpace p` for $1 < p < \infty$.
- `Complex.DiskHardySpace.toeplitz_toHardyMultiplierLp`,
  `Complex.DiskHardySpace.toeplitz_star_cauchyKernel`,
  `Complex.DiskHardySpace.toeplitz_star_comp_star`: analytic Toeplitz action $T_b f = M_b f$,
  co-analytic eigenvector identity $T_{\overline{b}} k_w = \overline{b(w)} k_w$, and co-analytic
  multiplicativity $T_{\overline{b_1}} T_{\overline{b_2}} = T_{\overline{b_1 b_2}}$.
- `Complex.DiskHardySpace.toHardySpace`, `Complex.DiskHardySpace.toHardySpace_monomial`,
  `Complex.DiskHardySpace.coeFn_toHardySpace`,
  `Complex.DiskHardySpace.diskFunction_toHardySpace`,
  `Complex.DiskHardySpace.toHardySpace_toeplitz`,
  `Complex.DiskHardySpace.norm_toeplitz_two_le`,
  `Complex.DiskHardySpace.inner_toHardySpace_toeplitz`: unitary identification $H^2(\mathbb{D})
  \simeq H^2(\mathbb{T})$ intertwining Toeplitz operators and adjoints.

## References

* Javad Mashreghi, William Verreault, *Nonlinear expansions in reproducing kernel Hilbert
  spaces*, arXiv:2310.01269 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Complex

section HInftyBoundary

local instance instHInftyZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma volume_unitAddCircle_eq_unitCircleMeasure :
    (volume : Measure UnitAddCircle) = unitCircleMeasure := by
  rw [unitCircleMeasure_def]
  change (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle (T := 1)
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma volume_unitAddCircle_eq_haarAddCircle :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle (T := 1) := by
  rw [volume_unitAddCircle_eq_unitCircleMeasure, unitCircleMeasure_def]

private lemma ae_unitCircle_iff {P : AddCircle (1 : ℝ) → Prop} :
    (∀ᵐ θ ∂unitCircleMeasure, P θ) ↔
      (∀ᵐ θ ∂AddCircle.haarAddCircle (T := 1), P θ) := by
  rw [unitCircleMeasure_def]

private lemma memLp_radialBoundaryValue (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    MemLp (radialBoundaryValue b) ∞ unitCircleMeasure := by
  rw [← volume_unitAddCircle_eq_unitCircleMeasure]
  exact memLp_top_of_bound (integrable_radialBoundaryValue b).aestronglyMeasurable ‖b‖
    (Eventually.of_forall fun t ↦ norm_radialBoundaryValue_le_norm b t)

private lemma memLp_radialBoundaryValue_haar (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    MemLp (radialBoundaryValue b) ∞ (AddCircle.haarAddCircle (T := 1)) := by
  rw [← volume_unitAddCircle_eq_haarAddCircle]
  exact memLp_top_of_bound (integrable_radialBoundaryValue b).aestronglyMeasurable ‖b‖
    (Eventually.of_forall fun t ↦ norm_radialBoundaryValue_le_norm b t)

private lemma ae_hasRadialBoundaryLimitAt_unitCircle (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    ∀ᵐ t : UnitAddCircle ∂unitCircleMeasure,
      HasRadialBoundaryLimitAt b t (radialBoundaryValue b t) := by
  rw [← volume_unitAddCircle_eq_unitCircleMeasure]
  exact (fatouRadialLimitProperty b).mono fun _ ⟨_, hL⟩ ↦ hL.radialBoundaryValue_eq ▸ hL

private lemma ae_hasRadialBoundaryLimitAt_haar (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle (T := 1),
      HasRadialBoundaryLimitAt b t (radialBoundaryValue b t) := by
  rw [← volume_unitAddCircle_eq_haarAddCircle]
  exact (fatouRadialLimitProperty b).mono fun _ ⟨_, hL⟩ ↦ hL.radialBoundaryValue_eq ▸ hL

/-- Canonical radial-boundary $\mathbb{C}$-algebra homomorphism embedding
`HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` into `Lp ℂ ∞ unitCircleMeasure`. -/
def HInftyBanachAlg.toHardyMultiplierLp :
    HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →ₐ[ℂ] Lp ℂ ∞ unitCircleMeasure where
  toFun b := (memLp_radialBoundaryValue b).toLp (radialBoundaryValue b)
  map_one' := Lp.ext <| by
    filter_upwards [(memLp_radialBoundaryValue 1).coeFn_toLp,
      Lp.coeFn_one (E := ℂ) (μ := unitCircleMeasure)] with t ht h1
    rw [ht, radialBoundaryValue_one, h1]; rfl
  map_mul' b₁ b₂ := Lp.ext <| by
    have h1 := (memLp_radialBoundaryValue b₁).coeFn_toLp
    have h2 := (memLp_radialBoundaryValue b₂).coeFn_toLp
    have h12 := (memLp_radialBoundaryValue (b₁ * b₂)).coeFn_toLp
    filter_upwards [h1, h2, h12, ae_hasRadialBoundaryLimitAt_unitCircle b₁,
      ae_hasRadialBoundaryLimitAt_unitCircle b₂,
      Lp.coeFn_mul ((memLp_radialBoundaryValue b₁).toLp (radialBoundaryValue b₁))
        ((memLp_radialBoundaryValue b₂).toLp (radialBoundaryValue b₂))] with
        t ht1 ht2 ht12 hL1 hL2 hmul
    rw [ht12, (hL1.mul hL2).radialBoundaryValue_eq, hmul, Pi.mul_apply, ht1, ht2]
  map_zero' := Lp.ext <| by
    filter_upwards [(memLp_radialBoundaryValue 0).coeFn_toLp,
      Lp.coeFn_zero ℂ ∞ unitCircleMeasure] with t ht h0
    rw [ht, radialBoundaryValue_zero, h0]; rfl
  map_add' b₁ b₂ := Lp.ext <| by
    have h1 := (memLp_radialBoundaryValue b₁).coeFn_toLp
    have h2 := (memLp_radialBoundaryValue b₂).coeFn_toLp
    have h12 := (memLp_radialBoundaryValue (b₁ + b₂)).coeFn_toLp
    filter_upwards [h1, h2, h12, ae_hasRadialBoundaryLimitAt_unitCircle b₁,
      ae_hasRadialBoundaryLimitAt_unitCircle b₂,
      Lp.coeFn_add ((memLp_radialBoundaryValue b₁).toLp (radialBoundaryValue b₁))
        ((memLp_radialBoundaryValue b₂).toLp (radialBoundaryValue b₂))] with
        t ht1 ht2 ht12 hL1 hL2 hadd
    rw [ht12, (hL1.add hL2).radialBoundaryValue_eq, hadd, Pi.add_apply, ht1, ht2]
  commutes' c := Lp.ext <| by
    filter_upwards [(memLp_radialBoundaryValue
        (algebraMap ℂ (HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) c)).coeFn_toLp,
      Lp.coeFn_algebraMap (R := ℂ) (μ := unitCircleMeasure) c] with t ht ha
    rw [ht, radialBoundaryValue_algebraMap, ha, Algebra.algebraMap_self_apply]

/-- Almost-everywhere evaluation of `HInftyBanachAlg.toHardyMultiplierLp`. -/
theorem HInftyBanachAlg.coeFn_toHardyMultiplierLp
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    (HInftyBanachAlg.toHardyMultiplierLp b : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      radialBoundaryValue b :=
  (memLp_radialBoundaryValue b).coeFn_toLp

/-- `HInftyBanachAlg.toHardyMultiplierLp` preserves norms:
`‖HInftyBanachAlg.toHardyMultiplierLp b‖ = ‖b‖`. -/
@[simp]
theorem HInftyBanachAlg.norm_toHardyMultiplierLp
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    ‖HInftyBanachAlg.toHardyMultiplierLp b‖ = ‖b‖ := by
  let _ : IsFiniteMeasure unitCircleMeasure := by
    rw [unitCircleMeasure_def]; infer_instance
  refine le_antisymm ?_ ?_
  · refine (Lp.norm_le_of_ae_bound (f := HInftyBanachAlg.toHardyMultiplierLp b)
        (norm_nonneg b) ?_).trans_eq ?_
    · filter_upwards [HInftyBanachAlg.coeFn_toHardyMultiplierLp b] with t ht
      rw [ht]
      exact norm_radialBoundaryValue_le_norm b t
    · rw [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul]
  · refine norm_hInfty_le_of_ae_norm_radialBoundaryValue_le
        (norm_nonneg (HInftyBanachAlg.toHardyMultiplierLp b)) ?_
    rw [volume_unitAddCircle_eq_unitCircleMeasure]
    have hae_ess : ∀ᵐ t : AddCircle (1 : ℝ) ∂unitCircleMeasure,
        ‖(HInftyBanachAlg.toHardyMultiplierLp b : AddCircle (1 : ℝ) → ℂ) t‖ₑ ≤
          eLpNorm (HInftyBanachAlg.toHardyMultiplierLp b : AddCircle (1 : ℝ) → ℂ) ∞
            unitCircleMeasure :=
      (ae_le_eLpNormEssSup
        (f := (HInftyBanachAlg.toHardyMultiplierLp b : AddCircle (1 : ℝ) → ℂ))
        (μ := unitCircleMeasure)).mono fun t ht ↦ ht.trans eLpNormEssSup_le_eLpNorm_top
    filter_upwards [HInftyBanachAlg.coeFn_toHardyMultiplierLp b, hae_ess] with t ht hess
    rw [← ht, ← ENNReal.ofReal_le_ofReal_iff (norm_nonneg (HInftyBanachAlg.toHardyMultiplierLp b)),
      ofReal_norm, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp (HInftyBanachAlg.toHardyMultiplierLp b)).eLpNorm_ne_top]
    exact hess

/-- `HInftyBanachAlg.toHardyMultiplierLp` is a linear isometry into `Lp ℂ ∞ unitCircleMeasure`. -/
theorem HInftyBanachAlg.isometry_toHardyMultiplierLp :
    Isometry HInftyBanachAlg.toHardyMultiplierLp :=
  AddMonoidHomClass.isometry_of_norm HInftyBanachAlg.toHardyMultiplierLp
    HInftyBanachAlg.norm_toHardyMultiplierLp

/-- The coordinate function `hInftyCoord` maps under `toHardyMultiplierLp` to
the $L^\infty$ class of `fourier (T := 1) 1`. -/
@[simp]
theorem HInftyBanachAlg.toHardyMultiplierLp_hInftyCoord :
    HInftyBanachAlg.toHardyMultiplierLp hInftyCoord =
      ContinuousMap.toLp (E := ℂ) ∞ unitCircleMeasure ℂ (AddCircle.fourier (T := 1) 1) := by
  apply Lp.ext
  filter_upwards [HInftyBanachAlg.coeFn_toHardyMultiplierLp hInftyCoord,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) unitCircleMeasure (AddCircle.fourier (T :=
        1) 1)] with
      t ht hf
  rw [ht, hf, radialBoundaryValue_hInftyCoord, AddCircle.fourier_one]

private def toHaarLpInfAlgHom :
    HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →ₐ[ℂ]
      Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) where
  toFun b := (memLp_radialBoundaryValue_haar b).toLp (radialBoundaryValue b)
  map_one' := Lp.ext <| by
    filter_upwards [(memLp_radialBoundaryValue_haar 1).coeFn_toLp,
      Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := 1))] with t ht h1
    rw [ht, radialBoundaryValue_one, h1]; rfl
  map_mul' b₁ b₂ := Lp.ext <| by
    have h1 := (memLp_radialBoundaryValue_haar b₁).coeFn_toLp
    have h2 := (memLp_radialBoundaryValue_haar b₂).coeFn_toLp
    have h12 := (memLp_radialBoundaryValue_haar (b₁ * b₂)).coeFn_toLp
    filter_upwards [h1, h2, h12, ae_hasRadialBoundaryLimitAt_haar b₁,
      ae_hasRadialBoundaryLimitAt_haar b₂,
      Lp.coeFn_mul ((memLp_radialBoundaryValue_haar b₁).toLp (radialBoundaryValue b₁))
        ((memLp_radialBoundaryValue_haar b₂).toLp (radialBoundaryValue b₂))] with
        t ht1 ht2 ht12 hL1 hL2 hmul
    rw [ht12, (hL1.mul hL2).radialBoundaryValue_eq, hmul, Pi.mul_apply, ht1, ht2]
  map_zero' := Lp.ext <| by
    filter_upwards [(memLp_radialBoundaryValue_haar 0).coeFn_toLp,
      Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t ht h0
    rw [ht, radialBoundaryValue_zero, h0]; rfl
  map_add' b₁ b₂ := Lp.ext <| by
    have h1 := (memLp_radialBoundaryValue_haar b₁).coeFn_toLp
    have h2 := (memLp_radialBoundaryValue_haar b₂).coeFn_toLp
    have h12 := (memLp_radialBoundaryValue_haar (b₁ + b₂)).coeFn_toLp
    filter_upwards [h1, h2, h12, ae_hasRadialBoundaryLimitAt_haar b₁,
      ae_hasRadialBoundaryLimitAt_haar b₂,
      Lp.coeFn_add ((memLp_radialBoundaryValue_haar b₁).toLp (radialBoundaryValue b₁))
        ((memLp_radialBoundaryValue_haar b₂).toLp (radialBoundaryValue b₂))] with
        t ht1 ht2 ht12 hL1 hL2 hadd
    rw [ht12, (hL1.add hL2).radialBoundaryValue_eq, hadd, Pi.add_apply, ht1, ht2]
  commutes' c := Lp.ext <| by
    filter_upwards [(memLp_radialBoundaryValue_haar
        (algebraMap ℂ (HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) c)).coeFn_toLp,
      Lp.coeFn_algebraMap (R := ℂ) (μ := AddCircle.haarAddCircle (T := 1)) c] with t ht ha
    rw [ht, radialBoundaryValue_algebraMap, ha, Algebra.algebraMap_self_apply]

private lemma mem_hardyMultiplierAlgebra_toHaar (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    toHaarLpInfAlgHom b ∈ TauCeti.hardyMultiplierAlgebra := by
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n : ℕ, 0 < r n := fun n ↦ by
    dsimp [r]; have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [sub_pos, div_lt_one (by positivity)]; exact this
  have hr1 : ∀ n : ℕ, r n < 1 := fun n ↦ by
    dsimp [r]; rw [sub_lt_self_iff]; positivity
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub h0
  have hr_lt : Tendsto r atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr_lim, Eventually.of_forall hr1⟩
  have hae : ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
      Tendsto (fun n ↦ bcfZeroExtend b.val ((r n : ℂ) * (AddCircle.toCircle t : ℂ)))
        atTop (𝓝 ((toHaarLpInfAlgHom b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t)) := by
    have hcoe : (toHaarLpInfAlgHom b : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        radialBoundaryValue b :=
      (memLp_radialBoundaryValue_haar b).coeFn_toLp
    filter_upwards [hcoe, ae_hasRadialBoundaryLimitAt_haar b] with t ht hL
    rw [ht]
    exact (hasRadialBoundaryLimitAt_iff.mp hL).comp hr_lt
  exact (TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (isBoundedHolomorphicOn_bcfZeroExtend b).differentiableOn
    (fun w _ ↦ norm_bcfZeroExtend_le_norm b w) hr0 hr1 hr_lim hae).1

/-- Isometric $\mathbb{C}$-algebra embedding
`HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →ₐ[ℂ] TauCeti.hardyMultiplierAlgebra`. -/
def HInftyBanachAlg.toHardyMultiplier :
    HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →ₐ[ℂ] TauCeti.hardyMultiplierAlgebra :=
  toHaarLpInfAlgHom.codRestrict TauCeti.hardyMultiplierAlgebra mem_hardyMultiplierAlgebra_toHaar

/-- Almost-everywhere evaluation of `HInftyBanachAlg.toHardyMultiplier`. -/
theorem HInftyBanachAlg.coeFn_toHardyMultiplier
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    ((HInftyBanachAlg.toHardyMultiplier b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      radialBoundaryValue b :=
  ae_unitCircle_iff.mpr (memLp_radialBoundaryValue_haar b).coeFn_toLp

end HInftyBoundary

namespace DiskHardySpace

/-! ### Section 1: Toeplitz Operators on $H^p(\mathbb{D})$ ($1 < p < \infty$) -/

section ToeplitzOps

local instance instDiskToeplitzZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def mulLpCLM (p : ℝ) [Fact (1 ≤ p)] (φ : Lp ℂ ∞ unitCircleMeasure) :
    Lp ℂ (ENNReal.ofReal p) unitCircleMeasure →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL
    unitCircleMeasure ∞ (ENNReal.ofReal p) (ENNReal.ofReal p) φ

private lemma mulLpCLM_apply (p : ℝ) [Fact (1 ≤ p)] (φ : Lp ℂ ∞ unitCircleMeasure)
    (g : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
    mulLpCLM p φ g = φ • g := by
  apply Lp.ext
  have h1 : (mulLpCLM p φ g : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ φ θ • g θ := by
    simpa only [mulLpCLM, ContinuousLinearMap.holderL_apply_apply,
      ContinuousLinearMap.lsmul_apply] using
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder
        (r := ENNReal.ofReal p) φ g
  exact h1.trans (Lp.coeFn_lpSMul (r := ENNReal.ofReal p) φ g).symm

/-- The bounded Toeplitz operator map
`T_φ f = P_+(φ f)` from `Lp ℂ ∞ unitCircleMeasure` into `DiskHardySpace p →L[ℂ] DiskHardySpace p`
for `1 < p < ∞`. -/
def toeplitz (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    Lp ℂ ∞ unitCircleMeasure →L[ℂ] DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        (rieszProj p hp).comp ((mulLpCLM p φ).comp (boundaryLp p).toContinuousLinearMap)
      map_add' := fun φ₁ φ₂ ↦ by
        ext1 f
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          _root_.add_apply, mulLpCLM_apply, Lp.smul_add, map_add]
      map_smul' := fun c φ ↦ by
        ext1 f
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          _root_.smul_apply, mulLpCLM_apply, Lp.smul_assoc, map_smul, RingHom.id_apply] }
    (rieszProjConst p) fun φ ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg φ)) fun f ↦ by
      change ‖rieszProj p hp (mulLpCLM p φ (boundaryLp p f))‖ ≤
        (rieszProjConst p : ℝ) * ‖φ‖ * ‖f‖
      rw [mulLpCLM_apply]
      calc ‖rieszProj p hp (φ • boundaryLp p f)‖
          ≤ ‖rieszProj p hp‖ * ‖φ • boundaryLp p f‖ := (rieszProj p hp).le_opNorm _
        _ ≤ (rieszProjConst p : ℝ) * (‖φ‖ * ‖boundaryLp p f‖) :=
            mul_le_mul (norm_rieszProj_le p hp) (Lp.norm_smul_le φ (boundaryLp p f))
              (norm_nonneg _) (NNReal.coe_nonneg _)
        _ = (rieszProjConst p : ℝ) * ‖φ‖ * ‖f‖ := by rw [(boundaryLp p).norm_map]; ring

/-- Pointwise evaluation of `toeplitz p hp φ f` in terms of `rieszProj` and `boundaryLp`. -/
@[simp]
theorem toeplitz_apply (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (φ : Lp ℂ ∞ unitCircleMeasure)
    (f : DiskHardySpace p) :
    toeplitz p hp φ f = rieszProj p hp (φ • boundaryLp p f) := by
  change rieszProj p hp (mulLpCLM p φ (boundaryLp p f)) = _
  rw [mulLpCLM_apply]

/-- Operator-norm bound `‖toeplitz p hp φ‖ ≤ rieszProjConst p * ‖φ‖`. -/
theorem norm_toeplitz_le (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (φ : Lp ℂ ∞ unitCircleMeasure) :
    ‖toeplitz p hp φ‖ ≤ rieszProjConst p * ‖φ‖ :=
  ((toeplitz p hp).le_opNorm φ).trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (NNReal.coe_nonneg _) _) (norm_nonneg φ))

/-- Norm estimate `‖toeplitz p hp φ f‖ ≤ rieszProjConst p * ‖φ‖ * ‖f‖`. -/
theorem norm_toeplitz_apply_le (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (φ : Lp ℂ ∞ unitCircleMeasure) (f : DiskHardySpace p) :
    ‖toeplitz p hp φ f‖ ≤ rieszProjConst p * ‖φ‖ * ‖f‖ :=
  ((toeplitz p hp φ).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_toeplitz_le p hp φ) (norm_nonneg f))

/-- The Toeplitz operator of symbol `1` is the identity operator on `DiskHardySpace p`. -/
@[simp]
theorem toeplitz_one (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    toeplitz p hp 1 = ContinuousLinearMap.id ℂ (DiskHardySpace p) := by
  ext1 f
  rw [toeplitz_apply, ContinuousLinearMap.id_apply]
  have h1 : (1 : Lp ℂ ∞ unitCircleMeasure) • boundaryLp p f = boundaryLp p f := Lp.ext <| by
    filter_upwards [Lp.coeFn_lpSMul (r := ENNReal.ofReal p)
        (1 : Lp ℂ ∞ unitCircleMeasure) (boundaryLp p f),
      Lp.coeFn_one (E := ℂ) (μ := unitCircleMeasure)] with θ h1 h2
    rw [h1, Pi.smul_apply', h2, Pi.one_apply, one_smul]
  rw [h1, rieszProj_boundaryLp]

/-- A scalar symbol acts on `DiskHardySpace p` by scalar multiplication. -/
@[simp]
theorem toeplitz_const (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (c : ℂ) :
    toeplitz p hp (algebraMap ℂ (Lp ℂ ∞ unitCircleMeasure) c) =
      c • ContinuousLinearMap.id ℂ (DiskHardySpace p) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, toeplitz_one]

private lemma bddAbove_norm_bcfZeroExtend (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    BddAbove ((fun z ↦ ‖bcfZeroExtend b.val z‖) '' Metric.ball (0 : ℂ) 1) :=
  ⟨‖b‖, fun _ ⟨z, _, hz⟩ ↦ hz ▸ norm_bcfZeroExtend_le_norm b z⟩

private lemma boundaryLp_mulOp_monomial (p : ℝ) [Fact (1 ≤ p)]
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (n : ℕ)
    (hdiff : DifferentiableOn ℂ (bcfZeroExtend b.val) (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove ((fun z ↦ ‖bcfZeroExtend b.val z‖) '' Metric.ball (0 : ℂ) 1)) :
    boundaryLp p (mulOp p (bcfZeroExtend b.val) hdiff hbdd (monomial p n)) =
      HInftyBanachAlg.toHardyMultiplierLp b • boundaryLp p (monomial p n) := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out
  set mb : DiskHardySpace p := mulOp p (bcfZeroExtend b.val) hdiff hbdd (monomial p n)
  set gLp : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
    HInftyBanachAlg.toHardyMultiplierLp b • boundaryLp p (monomial p n)
  have hg_ae : (gLp : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ radialBoundaryValue b θ * circleChar θ ^ n := by
    have hfour : (AddCircle.fourierLp (T :=
        1) (ENNReal.ofReal p) (n : ℤ) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
        unitCircleMeasure] ⇑(AddCircle.fourier (T := 1) (n : ℤ)) :=
      ae_unitCircle_iff.mpr (AddCircle.coeFn_fourierLp (T := 1) (ENNReal.ofReal p) (n : ℤ))
    filter_upwards [Lp.coeFn_lpSMul (r := ENNReal.ofReal p)
        (HInftyBanachAlg.toHardyMultiplierLp b) (boundaryLp p (monomial p n)),
      HInftyBanachAlg.coeFn_toHardyMultiplierLp b,
      show (boundaryLp p (monomial p n) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        ⇑(AddCircle.fourier (T :=
            1) (n : ℤ)) by rw [boundaryLp_monomial]; exact hfour] with θ h1 h2 h3
    rw [h1, Pi.smul_apply', h2, h3, smul_eq_mul, circleChar_pow]
  have hrpow_lim : Tendsto
      (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        ‖radialSliceLp p r hr.1 hr.2 mb - gLp‖ ^ p else (0 : ℝ))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    let F : ℝ → AddCircle (1 : ℝ) → ℝ := fun r θ ↦
      ‖bcfZeroExtend b.val ((r : ℂ) * circleChar θ) * ((r : ℂ) * circleChar θ) ^ n -
        radialBoundaryValue b θ * circleChar θ ^ n‖ ^ p
    have hmeas_F : ∀ r : ℝ, 0 ≤ r → r < 1 → AEStronglyMeasurable (F r) unitCircleMeasure :=
      fun r hr0 hr1 ↦ by
        have hcont_r : Continuous (fun θ : AddCircle (1 : ℝ) ↦
            bcfZeroExtend b.val ((r : ℂ) * circleChar θ) * ((r : ℂ) * circleChar θ) ^ n) := by
          refine Continuous.mul ?_ ((continuous_const.mul continuous_circleChar).pow n)
          refine (hdiff.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
            fun θ ↦ ?_).congr fun θ ↦ rfl
          change (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
            norm_circleChar, mul_one]; exact hr1
        have haesm_g : AEStronglyMeasurable (fun θ : AddCircle (1 : ℝ) ↦
            radialBoundaryValue b θ * circleChar θ ^ n) unitCircleMeasure :=
          (Lp.aestronglyMeasurable gLp).congr hg_ae
        exact ((hcont_r.aestronglyMeasurable.sub haesm_g).norm.aemeasurable.pow_const
          p).aestronglyMeasurable
    have hbound_F : ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ θ : AddCircle (1 : ℝ),
        ‖F r θ‖ ≤ (2 * ‖b‖) ^ p := fun r hr0 hr1 θ ↦ by
      have h_nonneg : 0 ≤ F r θ := Real.rpow_nonneg (_root_.norm_nonneg _) p
      rw [Real.norm_of_nonneg h_nonneg]
      refine Real.rpow_le_rpow (_root_.norm_nonneg _) ?_ hp0.le
      have h1 : ‖bcfZeroExtend b.val ((r : ℂ) * circleChar θ) *
          ((r : ℂ) * circleChar θ) ^ n‖ ≤ ‖b‖ := by
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          norm_circleChar, mul_one]
        exact (mul_le_mul_of_nonneg_right (norm_bcfZeroExtend_le_norm b _)
            (pow_nonneg hr0 n)).trans
          (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr1.le))
      have h2 : ‖radialBoundaryValue b θ * circleChar θ ^ n‖ ≤ ‖b‖ := by
        rw [norm_mul, norm_pow, norm_circleChar, one_pow, mul_one]
        exact norm_radialBoundaryValue_le_norm b θ
      calc ‖bcfZeroExtend b.val ((r : ℂ) * circleChar θ) * ((r : ℂ) * circleChar θ) ^ n -
              radialBoundaryValue b θ * circleChar θ ^ n‖
          ≤ ‖bcfZeroExtend b.val ((r : ℂ) * circleChar θ) * ((r : ℂ) * circleChar θ) ^ n‖ +
              ‖radialBoundaryValue b θ * circleChar θ ^ n‖ := norm_sub_le _ _
        _ ≤ ‖b‖ + ‖b‖ := add_le_add h1 h2
        _ = 2 * ‖b‖ := by ring
    have hcongr_int :
        (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then
          ‖radialSliceLp p r hr.1 hr.2 mb - gLp‖ ^ p else (0 : ℝ)) =ᶠ[𝓝[<] (1 : ℝ)]
        fun r : ℝ ↦ ∫ θ, F r θ ∂unitCircleMeasure := by
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      rcases hr with ⟨hr0, hr1⟩
      rw [dite_eq_left ⟨hr0, hr1⟩]
      have hae_sub :
          ((radialSliceLp p r hr0 hr1 mb - gLp :
            Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
            unitCircleMeasure]
          fun θ ↦ bcfZeroExtend b.val ((r : ℂ) * circleChar θ) * ((r : ℂ) * circleChar θ) ^ n -
            radialBoundaryValue b θ * circleChar θ ^ n := by
        filter_upwards [Lp.coeFn_sub (radialSliceLp p r hr0 hr1 mb) gLp,
          radialSliceLp_ae_eq r hr0 hr1 mb, hg_ae] with θ hs hr_ae hg_a
        have hz : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
            norm_circleChar, mul_one]; exact hr1
        rw [hs, Pi.sub_apply, hr_ae, hg_a, mulOp_apply_of_mem hdiff hbdd (monomial p n) hz,
          monomial_apply_of_mem n hz]
      rw [Lp.norm_def, eLpNorm_congr_ae hae_sub,
        eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
          ((Lp.aestronglyMeasurable _).congr hae_sub),
        eLpNorm', ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow,
        ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hint_sub : Integrable (fun θ ↦ F r θ) unitCircleMeasure :=
        (integrable_const ((2 * ‖b‖) ^ p)).mono' (hmeas_F r hr0 hr1)
          (Eventually.of_forall (hbound_F r hr0 hr1))
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)
        hint_sub.aestronglyMeasurable]
      refine congrArg ENNReal.toReal (lintegral_congr fun θ ↦ ?_)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
    have hdct : Tendsto (fun r : ℝ ↦ ∫ θ, F r θ ∂unitCircleMeasure) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hzero : (0 : ℝ) = ∫ θ : AddCircle (1 : ℝ), (0 : ℝ) ∂unitCircleMeasure := by simp
      rw [hzero]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 * ‖b‖) ^ p) ?_ ?_
        (integrable_const _) ?_
      · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        exact hmeas_F r hr.1 hr.2
      · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        exact Eventually.of_forall (hbound_F r hr.1 hr.2)
      · filter_upwards [ae_hasRadialBoundaryLimitAt_unitCircle b] with θ hL
        have hb_lim : Tendsto (fun r : ℝ ↦ bcfZeroExtend b.val ((r : ℂ) * circleChar θ))
            (𝓝[<] (1 : ℝ)) (𝓝 (radialBoundaryValue b θ)) := by
          have h := hasRadialBoundaryLimitAt_iff.mp hL
          simpa [circleChar_def, AddCircle.fourier_one] using h
        have hp_lim : Tendsto (fun r : ℝ ↦ ((r : ℂ) * circleChar θ) ^ n)
            (𝓝[<] (1 : ℝ)) (𝓝 (circleChar θ ^ n)) := by
          have hc : Continuous fun r : ℝ ↦ ((r : ℂ) * circleChar θ) ^ n := by fun_prop
          simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        have hsub : Tendsto (fun r : ℝ ↦
            bcfZeroExtend b.val ((r : ℂ) * circleChar θ) * ((r : ℂ) * circleChar θ) ^ n -
              radialBoundaryValue b θ * circleChar θ ^ n)
            (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          simpa [sub_self] using (hb_lim.mul hp_lim).sub_const
            (radialBoundaryValue b θ * circleChar θ ^ n)
        have hnorm : Tendsto (fun r : ℝ ↦
            ‖bcfZeroExtend b.val ((r : ℂ) * circleChar θ) * ((r : ℂ) * circleChar θ) ^ n -
              radialBoundaryValue b θ * circleChar θ ^ n‖)
            (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          simpa only [Function.comp_def, norm_zero] using
            (continuous_norm.tendsto (0 : ℂ)).comp hsub
        simpa only [F, Function.comp_def, Real.zero_rpow hp0.ne'] using
          ((Real.continuous_rpow_const hp0.le).tendsto 0).comp hnorm
    exact hdct.congr' hcongr_int.symm
  have hnorm_lim : Tendsto
      (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        ‖radialSliceLp p r hr.1 hr.2 mb - gLp‖ else (0 : ℝ))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hrpow_inv := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).tendsto 0).comp
      hrpow_lim
    have hzero_rpow : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (by positivity)
    rw [hzero_rpow] at hrpow_inv
    refine hrpow_inv.congr fun r ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs
    · rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    · exact hzero_rpow
  have htend_g : Tendsto
      (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 mb else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 gLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hnorm_lim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    rw [dite_eq_left hr, dite_eq_left hr]
  exact tendsto_nhds_unique (tendsto_radialSliceLp_boundaryLp p mb) htend_g

/-- **Analytic Toeplitz action**: for $b \in H^\infty_b(\mathbb{D})$, the Toeplitz operator
`toeplitz p hp (HInftyBanachAlg.toHardyMultiplierLp b)` equals the analytic multiplication
operator `mulOp p`. -/
theorem toeplitz_toHardyMultiplierLp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    {hdiff : DifferentiableOn ℂ (bcfZeroExtend b.val) (Metric.ball (0 : ℂ) 1)}
    {hbdd : BddAbove ((fun z ↦ ‖bcfZeroExtend b.val z‖) '' Metric.ball (0 : ℂ) 1)} :
    toeplitz p hp (HInftyBanachAlg.toHardyMultiplierLp b) =
      mulOp p (bcfZeroExtend b.val) hdiff hbdd := by
  set M := mulOp p (bcfZeroExtend b.val) hdiff hbdd
  refine ContinuousLinearMap.ext fun f ↦
    congrFun (Continuous.ext_on (dense_span_monomial p)
      (toeplitz p hp (HInftyBanachAlg.toHardyMultiplierLp b)).continuous M.continuous
      fun x hx ↦ ?_) f
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨n, rfl⟩ := hm
    rw [toeplitz_apply, ← boundaryLp_mulOp_monomial p b n hdiff hbdd, rieszProj_boundaryLp]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

/-- **Co-analytic eigenvector identity**: for every $b \in H^\infty_b(\mathbb{D})$ and
$w \in \mathbb{D}$, $T_{\overline{b}} k_w = \overline{b(w)}\, k_w$ in `DiskHardySpace p`
($1 < p < \infty$). -/
theorem toeplitz_star_cauchyKernel (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    toeplitz p hp (star (HInftyBanachAlg.toHardyMultiplierLp b)) (cauchyKernel p w hw) =
      star (bcfZeroExtend b.val w) • cauchyKernel p w hw := by
  refine ext_of_taylorCoeffCLM_eq fun n ↦ ?_
  rw [toeplitz_apply, taylorCoeffCLM_rieszProj, map_smul, taylorCoeffCLM_cauchyKernel, smul_eq_mul]
  have hdiff := (isBoundedHolomorphicOn_bcfZeroExtend b).differentiableOn
  have hbdd := bddAbove_norm_bcfZeroExtend b
  have hL :
      AddCircle.fourierCoeff ((star (HInftyBanachAlg.toHardyMultiplierLp b) •
          boundaryLp p (cauchyKernel p w hw) :
          Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) (n : ℤ) =
        star (∫ θ : AddCircle (1 : ℝ),
          star ((boundaryLp 2 (cauchyKernel 2 w hw) : AddCircle (1 : ℝ) → ℂ) θ) *
            ((boundaryLp 2 (mulOp 2 (bcfZeroExtend b.val) hdiff hbdd (monomial 2 n)) :
              AddCircle (1 : ℝ) → ℂ) θ) ∂unitCircleMeasure) := by
    rw [AddCircle.fourierCoeff, ← unitCircleMeasure_def, Complex.star_def, ← integral_conj]
    refine integral_congr_ae ?_
    have hfour2 : (AddCircle.fourierLp (T := 1) (ENNReal.ofReal 2) (n : ℤ) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] ⇑(AddCircle.fourier (T := 1) (n : ℤ)) :=
      ae_unitCircle_iff.mpr (AddCircle.coeFn_fourierLp (T := 1) (ENNReal.ofReal 2) (n : ℤ))
    have h_m : (boundaryLp 2 (mulOp 2 (bcfZeroExtend b.val) hdiff hbdd (monomial 2 n)) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        fun θ ↦ radialBoundaryValue b θ * (AddCircle.fourier (T := 1) (n : ℤ) θ : ℂ) := by
      rw [boundaryLp_mulOp_monomial 2 b n hdiff hbdd]
      filter_upwards [Lp.coeFn_lpSMul (r := ENNReal.ofReal 2)
          (HInftyBanachAlg.toHardyMultiplierLp b) (boundaryLp 2 (monomial 2 n)),
        HInftyBanachAlg.coeFn_toHardyMultiplierLp b,
        show (boundaryLp 2 (monomial 2 n) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
          ⇑(AddCircle.fourier (T := 1) (n : ℤ)) by rw [boundaryLp_monomial]; exact hfour2] with
          θ h1 h2 h3
      rw [h1, Pi.smul_apply', h2, h3, smul_eq_mul]
    filter_upwards [Lp.coeFn_lpSMul (r := ENNReal.ofReal p)
        (star (HInftyBanachAlg.toHardyMultiplierLp b)) (boundaryLp p (cauchyKernel p w hw)),
      Lp.coeFn_star (HInftyBanachAlg.toHardyMultiplierLp b),
      HInftyBanachAlg.coeFn_toHardyMultiplierLp b,
      boundaryLp_cauchyKernel_ae p hw, boundaryLp_cauchyKernel_ae 2 hw, h_m] with
        θ hs hstar hb hk_p hk_2 hm_2
    rw [hs, Pi.smul_apply', hstar, Pi.star_apply, hb, hk_p, hk_2, hm_2, smul_eq_mul, smul_eq_mul,
      AddCircle.fourier_neg, Complex.star_def, map_mul, map_mul, starRingEnd_self_apply]
    ring
  rw [hL, integral_star_boundaryLp_cauchyKernel_two hw _,
    mulOp_apply_of_mem hdiff hbdd (monomial 2 n) hw, monomial_apply_of_mem n hw,
    star_mul, star_pow, mul_comm]

/-- **Co-analytic Toeplitz multiplicativity**: for $b_1, b_2 \in H^\infty_b(\mathbb{D})$,
$T_{\overline{b_1}} \circ T_{\overline{b_2}} = T_{\overline{b_1 b_2}}$ on `DiskHardySpace p`
($1 < p < \infty$). -/
theorem toeplitz_star_comp_star (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b₁ b₂ : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    (toeplitz p hp (star (HInftyBanachAlg.toHardyMultiplierLp b₁))).comp
        (toeplitz p hp (star (HInftyBanachAlg.toHardyMultiplierLp b₂))) =
      toeplitz p hp (star (HInftyBanachAlg.toHardyMultiplierLp (b₁ * b₂))) := by
  refine ContinuousLinearMap.ext fun f ↦
    congrFun (Continuous.ext_on (dense_span_cauchyKernel p)
      ((toeplitz p hp (star (HInftyBanachAlg.toHardyMultiplierLp b₁))).comp
        (toeplitz p hp (star (HInftyBanachAlg.toHardyMultiplierLp b₂)))).continuous
      (toeplitz p hp (star (HInftyBanachAlg.toHardyMultiplierLp (b₁ * b₂)))).continuous
      fun x hx ↦ ?_) f
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨w, hw, rfl⟩ := hm
    rw [ContinuousLinearMap.comp_apply, toeplitz_star_cauchyKernel p hp b₂ hw, map_smul,
      toeplitz_star_cauchyKernel p hp b₁ hw, toeplitz_star_cauchyKernel p hp (b₁ * b₂) hw,
      smul_smul, bcfZeroExtend_mul_of_mem b₁ b₂ hw, star_mul]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

end ToeplitzOps

/-! ### Section 2: Unitary Identification $H^2(\mathbb{D}) \simeq H^2(\mathbb{T})$ -/

section HardyTwoEquiv

local instance instDiskHardyTwoZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma memℓp_taylorCoeff_two (f : DiskHardySpace 2) :
    Memℓp (fun n : ℕ ↦ taylorCoeffCLM 2 n f) 2 :=
  memℓp_gen <| by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (parseval_diskHardySpace_two f).summable

private def toHardySpaceIsometry : DiskHardySpace 2 →ₗᵢ[ℂ] TauCeti.HardySpace where
  toFun f := TauCeti.hardyBasis.repr.symm
    ⟨fun n : ℕ ↦ taylorCoeffCLM 2 n f, memℓp_taylorCoeff_two f⟩
  map_add' f₁ f₂ := by
    apply TauCeti.hardyBasis.repr.injective
    simp only [LinearIsometryEquiv.apply_symm_apply, map_add]
    ext n; rfl
  map_smul' c f := by
    apply TauCeti.hardyBasis.repr.injective
    simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, RingHom.id_apply]
    ext n; rfl
  norm_map' f := by
    let c : lp (fun _ : ℕ ↦ ℂ) 2 :=
      ⟨fun n : ℕ ↦ taylorCoeffCLM 2 n f, memℓp_taylorCoeff_two f⟩
    change ‖TauCeti.hardyBasis.repr.symm c‖ = ‖f‖
    have hsq : ‖TauCeti.hardyBasis.repr.symm c‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map]
      have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) c
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
      exact hlp.trans (parseval_diskHardySpace_two f).tsum_eq
    nlinarith [norm_nonneg (TauCeti.hardyBasis.repr.symm c), norm_nonneg f]

private lemma toHardySpaceIsometry_monomial (n : ℕ) :
    toHardySpaceIsometry (monomial 2 n) = TauCeti.hardyBasis n := by
  apply TauCeti.hardyBasis.repr.injective
  dsimp [toHardySpaceIsometry]
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext k
  change taylorCoeffCLM 2 k (monomial 2 n) = (TauCeti.hardyBasis.repr (TauCeti.hardyBasis n)) k
  rw [taylorCoeffCLM_monomial, HilbertBasis.repr_self, lp.single_apply]
  by_cases hkn : k = n <;> simp [hkn]

private lemma surjective_toHardySpaceIsometry :
    Function.Surjective toHardySpaceIsometry := by
  intro y
  have hclosed : IsClosed (Set.range toHardySpaceIsometry) :=
    toHardySpaceIsometry.isometry.isClosedEmbedding.isClosed_range
  have hspan : (Submodule.span ℂ (Set.range TauCeti.hardyBasis) : Set TauCeti.HardySpace) ⊆
      Set.range toHardySpaceIsometry := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hm => obtain ⟨n, rfl⟩ := hm; exact ⟨monomial 2 n, toHardySpaceIsometry_monomial n⟩
    | zero => exact ⟨0, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨fa, rfl⟩ := ha; obtain ⟨fb, rfl⟩ := hb; exact ⟨fa + fb, map_add _ _ _⟩
    | smul c a _ ha =>
      obtain ⟨fa, rfl⟩ := ha; exact ⟨c • fa, map_smul _ _ _⟩
  have hdense : Dense (Submodule.span ℂ (Set.range TauCeti.hardyBasis) : Set TauCeti.HardySpace) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 TauCeti.hardyBasis.dense_span
  have htop : Set.univ ⊆ Set.range toHardySpaceIsometry := by
    rw [← hclosed.closure_eq, ← hdense.closure_eq]
    exact closure_mono hspan
  exact htop (Set.mem_univ y)

/-- Canonical linear isometry equivalence `DiskHardySpace 2 ≃ₗᵢ[ℂ] TauCeti.HardySpace`. -/
def toHardySpace : DiskHardySpace 2 ≃ₗᵢ[ℂ] TauCeti.HardySpace :=
  LinearIsometryEquiv.ofSurjective toHardySpaceIsometry surjective_toHardySpaceIsometry

@[simp]
theorem toHardySpace_monomial (n : ℕ) :
    toHardySpace (monomial 2 n) = TauCeti.hardyBasis n :=
  toHardySpaceIsometry_monomial n

private lemma memLp_haar_of_unitCircle {q : ℝ≥0∞} {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f q unitCircleMeasure) :
    MemLp f q (AddCircle.haarAddCircle (T := 1)) := by
  rw [← unitCircleMeasure_def]; exact hf

private def toHaar2CLM :
    Lp ℂ (ENNReal.ofReal (2 : ℝ)) unitCircleMeasure →L[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  have heq : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := (ENNReal.ofReal_ofNat (n := 2)).symm
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_haar_of_unitCircle ((Lp.memLp g).mono_exponent heq.le)).toLp g
      map_add' := fun g₁ g₂ ↦ Lp.ext <| by
        have h1 := MemLp.coeFn_toLp
          (memLp_haar_of_unitCircle ((Lp.memLp (g₁ + g₂)).mono_exponent heq.le))
        have h2 := MemLp.coeFn_toLp (memLp_haar_of_unitCircle ((Lp.memLp g₁).mono_exponent heq.le))
        have h3 := MemLp.coeFn_toLp (memLp_haar_of_unitCircle ((Lp.memLp g₂).mono_exponent heq.le))
        have hadd1 := Lp.coeFn_add
          ((memLp_haar_of_unitCircle ((Lp.memLp g₁).mono_exponent heq.le)).toLp g₁)
          ((memLp_haar_of_unitCircle ((Lp.memLp g₂).mono_exponent heq.le)).toLp g₂)
        have hadd2 : ((g₁ + g₂ : Lp ℂ (ENNReal.ofReal (2 : ℝ)) unitCircleMeasure) :
            AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
            ((g₁ : AddCircle (1 : ℝ) → ℂ) + (g₂ : AddCircle (1 : ℝ) → ℂ)) :=
          ae_unitCircle_iff.mp (Lp.coeFn_add g₁ g₂)
        filter_upwards [h1, h2, h3, hadd1, hadd2] with θ a1 a2 a3 a4 a5
        rw [a1, a4, Pi.add_apply, a2, a3, a5, Pi.add_apply]
      map_smul' := fun c g ↦ Lp.ext <| by
        have h1 := MemLp.coeFn_toLp
          (memLp_haar_of_unitCircle ((Lp.memLp (c • g)).mono_exponent heq.le))
        have h2 := MemLp.coeFn_toLp (memLp_haar_of_unitCircle ((Lp.memLp g).mono_exponent heq.le))
        have hsmul1 := Lp.coeFn_smul c
          ((memLp_haar_of_unitCircle ((Lp.memLp g).mono_exponent heq.le)).toLp g)
        have hsmul2 : ((c • g : Lp ℂ (ENNReal.ofReal (2 : ℝ)) unitCircleMeasure) :
            AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
            (c • (g : AddCircle (1 : ℝ) → ℂ)) :=
          ae_unitCircle_iff.mp (Lp.coeFn_smul c g)
        filter_upwards [h1, h2, hsmul1, hsmul2] with θ a1 a2 a3 a4
        rw [RingHom.id_apply, a1, a3, Pi.smul_apply, a2, a4, Pi.smul_apply] }
    1 fun g ↦ by
      have hm := memLp_haar_of_unitCircle ((Lp.memLp g).mono_exponent heq.le)
      change ‖hm.toLp g‖ ≤ 1 * ‖g‖
      rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hm),
        ← unitCircleMeasure_def]
      conv_lhs => rw [heq]

private lemma toHaar2CLM_boundaryLp (f : DiskHardySpace 2) :
    toHaar2CLM (boundaryLp 2 f) =
      (toHardySpace f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  have heq : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := (ENNReal.ofReal_ofNat (n := 2)).symm
  let L1 : DiskHardySpace 2 →L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    toHaar2CLM.comp (boundaryLp 2).toContinuousLinearMap
  let L2 : DiskHardySpace 2 →L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    TauCeti.hardySubmodule.subtypeL.comp toHardySpace.toLinearIsometry.toContinuousLinearMap
  have hclm : L1 = L2 := by
    refine ContinuousLinearMap.ext fun g ↦
      congrFun (Continuous.ext_on (dense_span_monomial 2) L1.continuous L2.continuous
        fun x hx ↦ ?_) g
    induction hx using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨n, rfl⟩ := hm
      apply Lp.ext
      have hm_b := memLp_haar_of_unitCircle
        ((Lp.memLp (boundaryLp 2 (monomial 2 n))).mono_exponent heq.le)
      have h1 : (toHaar2CLM (boundaryLp 2 (monomial 2 n)) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
          AddCircle.haarAddCircle (T := 1)]
          (boundaryLp 2 (monomial 2 n) : AddCircle (1 : ℝ) → ℂ) :=
        MemLp.coeFn_toLp hm_b
      have hfour : ((boundaryLp 2 (monomial 2 n) :
          Lp ℂ (ENNReal.ofReal 2) unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
          AddCircle.haarAddCircle (T := 1)] ⇑(AddCircle.fourier (T := 1) (n : ℤ)) := by
        rw [boundaryLp_monomial]
        exact AddCircle.coeFn_fourierLp (T := 1) (ENNReal.ofReal 2) (n : ℤ)
      have hfour2 : (AddCircle.fourierLp (T := 1) 2 (n : ℤ) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
          AddCircle.haarAddCircle (T := 1)] ⇑(AddCircle.fourier (T := 1) (n : ℤ)) :=
        AddCircle.coeFn_fourierLp (T := 1) 2 (n : ℤ)
      filter_upwards [h1, hfour, hfour2] with θ a1 a2 a3
      change (toHaar2CLM (boundaryLp 2 (monomial 2 n)) : AddCircle (1 : ℝ) → ℂ) θ =
        ((toHardySpace (monomial 2 n) : TauCeti.HardySpace) :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ
      rw [a1, a2, toHardySpace_monomial, TauCeti.coe_hardyBasis, AddCircle.coe_fourierBasis, a3]
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | smul c a _ ha => simp only [map_smul, ha]
  exact DFunLike.congr_fun hclm f

/-- Boundary almost-everywhere identification between `toHardySpace f` and `boundaryLp 2 f`. -/
theorem coeFn_toHardySpace (f : DiskHardySpace 2) :
    ((toHardySpace f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      (boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) := by
  have heq : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := (ENNReal.ofReal_ofNat (n := 2)).symm
  have hm_f := memLp_haar_of_unitCircle ((Lp.memLp (boundaryLp 2 f)).mono_exponent heq.le)
  have h1 : (toHaar2CLM (boundaryLp 2 f) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      AddCircle.haarAddCircle (T := 1)] (boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) :=
    MemLp.coeFn_toLp hm_f
  rw [toHaar2CLM_boundaryLp f] at h1
  exact ae_unitCircle_iff.mpr h1

/-- The Hardy disk function of `toHardySpace f` reproduces `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem diskFunction_toHardySpace (f : DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.HardySpace.diskFunction (toHardySpace f) z = f z := by
  rw [TauCeti.HardySpace.diskFunction_def]
  have hc : ∀ n : ℕ, AddCircle.fourierCoeff ((toHardySpace f : TauCeti.HardySpace) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) = taylorCoeffCLM 2 n f := fun n ↦ by
    rw [← TauCeti.hardyBasis_repr]
    change TauCeti.hardyBasis.repr (toHardySpaceIsometry f) n = _
    dsimp [toHardySpaceIsometry]
    rw [LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
  simp_rw [hc]
  exact (hasSum_taylorCoeffCLM_mul_pow f hz).tsum_eq

/-- `toHardySpace` intertwines `DiskHardySpace.toeplitz 2` with `TauCeti.toeplitz` whenever the
boundary symbols agree almost everywhere. -/
theorem toHardySpace_toeplitz (φ : Lp ℂ ∞ unitCircleMeasure)
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hφψ : (φ : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] ψ) (f : DiskHardySpace 2) :
    toHardySpace (toeplitz 2 (by norm_num) φ f) = TauCeti.toeplitz ψ (toHardySpace f) := by
  apply TauCeti.hardyBasis.repr.injective
  ext n
  have hlhs : TauCeti.hardyBasis.repr (toHardySpace (toeplitz 2 (by norm_num) φ f)) n =
      taylorCoeffCLM 2 n (toeplitz 2 (by norm_num) φ f) := by
    change TauCeti.hardyBasis.repr (toHardySpaceIsometry _) n = _
    dsimp [toHardySpaceIsometry]; rw [LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
  rw [hlhs, toeplitz_apply, taylorCoeffCLM_rieszProj, TauCeti.hardyBasis_repr_toeplitz_apply]
  refine congrFun (AddCircle.fourierCoeff_congr_ae ?_) (n : ℤ)
  have hs1 : ((φ • boundaryLp 2 f :
      Lp ℂ (ENNReal.ofReal 2) unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      AddCircle.haarAddCircle (T := 1)]
      fun θ ↦ φ θ • (boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) θ :=
    ae_unitCircle_iff.mp (Lp.coeFn_lpSMul (r := ENNReal.ofReal 2) φ (boundaryLp 2 f))
  have hs2 : ((ψ • (toHardySpace f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      AddCircle.haarAddCircle (T := 1)]
      fun θ ↦ ψ θ • (toHardySpace f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) θ :=
    Lp.coeFn_lpSMul (r := 2) ψ (toHardySpace f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
  have hφψ' : (φ : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)] ψ :=
    ae_unitCircle_iff.mp hφψ
  have hf' : ((toHardySpace f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
      AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      (boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) :=
    ae_unitCircle_iff.mp (coeFn_toHardySpace f)
  filter_upwards [hs1, hs2, hφψ', hf'] with θ h1 h2 h3 h4
  rw [h1, h2, h3, h4]

private lemma toHaarInf_exists (φ : Lp ℂ ∞ unitCircleMeasure) :
    ∃ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      (φ : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] ψ ∧ ‖ψ‖ = ‖φ‖ := by
  have hm := memLp_haar_of_unitCircle (Lp.memLp φ)
  refine ⟨hm.toLp φ, ?_, ?_⟩
  · exact ae_unitCircle_iff.mpr (MemLp.coeFn_toLp hm).symm
  · rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hm), ← unitCircleMeasure_def]

/-- Sharp operator-norm bound `‖toeplitz 2 _ φ‖ ≤ ‖φ‖` on `DiskHardySpace 2`. -/
theorem norm_toeplitz_two_le (φ : Lp ℂ ∞ unitCircleMeasure) :
    ‖toeplitz 2 (by norm_num) φ‖ ≤ ‖φ‖ := by
  obtain ⟨ψ, hφψ, hnorm⟩ := toHaarInf_exists φ
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun f ↦ ?_
  rw [← toHardySpace.norm_map, toHardySpace_toeplitz φ ψ hφψ, ← hnorm]
  exact ((TauCeti.toeplitz ψ).le_opNorm (toHardySpace f)).trans
    (mul_le_mul (TauCeti.norm_toeplitz_le ψ) (toHardySpace.norm_map f).le
      (norm_nonneg _) (norm_nonneg ψ))

/-- Adjoint identity on `DiskHardySpace 2` transferred via `toHardySpace`:
`⟪toHardySpace f, toHardySpace (T_φ g)⟫ = ⟪toHardySpace (T_{star φ} f), toHardySpace g⟫`. -/
theorem inner_toHardySpace_toeplitz (φ : Lp ℂ ∞ unitCircleMeasure)
    (f g : DiskHardySpace 2) :
    ⟪toHardySpace f, toHardySpace (toeplitz 2 (by norm_num) φ g)⟫_ℂ =
      ⟪toHardySpace (toeplitz 2 (by norm_num) (star φ) f), toHardySpace g⟫_ℂ := by
  obtain ⟨ψ, hφψ, _⟩ := toHaarInf_exists φ
  have hstar : ((star φ : Lp ℂ ∞ unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      unitCircleMeasure] ((star ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
        AddCircle (1 : ℝ) → ℂ) := by
    have h1 := Lp.coeFn_star φ
    have h2 : ((star ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        (star (ψ : AddCircle (1 : ℝ) → ℂ) : AddCircle (1 : ℝ) → ℂ) :=
      ae_unitCircle_iff.mpr (Lp.coeFn_star ψ)
    filter_upwards [h1, h2, hφψ] with θ a1 a2 a3
    rw [a1, a2, Pi.star_apply, Pi.star_apply, a3]
  rw [toHardySpace_toeplitz φ ψ hφψ g, toHardySpace_toeplitz (star φ) (star ψ) hstar f,
    ← TauCeti.adjoint_toeplitz, ContinuousLinearMap.adjoint_inner_left]

end HardyTwoEquiv

end DiskHardySpace

end Complex
