module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Whole-Line Sobolev Calculus on `W^{k,2}(ℝ)`

This module develops the canonical one-dimensional whole-line Sobolev calculus directly on
`TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 k` without introducing proxy carriers:

1. **Spatial weak derivatives and norm-squared decomposition**:
   - `TauCeti.wkpValue1D`: continuous linear map `W^{k,2}(ℝ) →L[ℝ] L²(ℝ)` casting
     `volume.restrict ⊤` to `volume`.
   - `TauCeti.wkpDeriv1D`: spatial weak derivative `W^{k+1,2}(ℝ) →L[ℝ] W^{k,2}(ℝ)`.
   - `TauCeti.wkpIterDeriv1D`: `j`-th spatial derivative `W^{k,2}(ℝ) →L[ℝ] L²(ℝ)` for `j ≤ k`.
   - `TauCeti.norm_sq_wkp_eq_sum_iterDeriv1D` and explicit specializations for `k = 1, 2, 3, 4`.
   - `TauCeti.wkpEval1D`, `TauCeti.hasDerivAt_wkpEval1D`, `TauCeti.contDiff_two_wkpEval1D`:
     canonical `C₀(ℝ, ℝ)` representative for `1 ≤ k` and classical derivative compatibility.

2. **Exact Plancherel / Fourier characterization & Hermitian Fourier multipliers**:
   - `TauCeti.wkpFourier1D`, `TauCeti.wkpFourier1D_wkpDeriv1D_ae`,
     `TauCeti.norm_sq_wkpIterDeriv1D_eq_integral`.
   - `TauCeti.existsUnique_wkp_of_memLp_fourier_weight`,
     `TauCeti.existsUnique_wkp_of_forall_integrable_fourier`: Fourier reconstruction of
     `W^{k,2}(ℝ)`.
   - `TauCeti.wkpFourierMultiplier`: bounded real-linear Fourier multiplier
     `W^{k,2}(ℝ) →L[ℝ] W^{k',2}(ℝ)` for Hermitian-symmetric symbols of polynomial growth order `d`,
     with explicit operator norm bound.

3. **Sharp 1D Gagliardo–Nirenberg interpolation chains**:
   - `TauCeti.abs_wkpEval1D_sq_le_mul`, `TauCeti.norm_wkpEval1D_le_sqrt_two_mul`,
     `TauCeti.norm_wkpEval1D_le_norm`, `TauCeti.norm_wkpIterDeriv1D_one_sq_le`.
   - `TauCeti.norm_wkpEval1D_wkp2_le`, `TauCeti.norm_wkpEval1D_wkp3_le`,
     `TauCeti.norm_wkpEval1D_wkp4_le`.

## Main declarations

* `TauCeti.wkpValue1D`, `TauCeti.wkpDeriv1D`, `TauCeti.wkpIterDeriv1D`, `TauCeti.wkpEval1D`
* `TauCeti.norm_sq_wkp_eq_sum_iterDeriv1D`, `TauCeti.hasDerivAt_wkpEval1D`,
  `TauCeti.contDiff_two_wkpEval1D`
* `TauCeti.wkpFourier1D`, `TauCeti.wkpFourier1D_wkpDeriv1D_ae`,
  `TauCeti.norm_sq_wkpIterDeriv1D_eq_integral`, `TauCeti.existsUnique_wkp_of_memLp_fourier_weight`,
  `TauCeti.wkpFourierMultiplier`
* `TauCeti.abs_wkpEval1D_sq_le_mul`, `TauCeti.norm_wkpEval1D_le_sqrt_two_mul`,
  `TauCeti.norm_wkpIterDeriv1D_one_sq_le`, `TauCeti.norm_wkpEval1D_wkp2_le`,
  `TauCeti.norm_wkpEval1D_wkp3_le`, `TauCeti.norm_wkpEval1D_wkp4_le`
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv SchwartzMap
  Topology ZeroAtInfty

private lemma volume_restrict_top_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by simp

private def castTopToVol :
    Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
  castLpₗᵢ (𝕜 := ℝ) volume_restrict_top_eq

private lemma norm_compLp_lie {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ}
    (e : E ≃ₗᵢ[ℝ] F) (f : Lp E 2 μ) :
    ‖e.toLinearIsometry.toContinuousLinearMap.compLp f‖ = ‖f‖ := by
  simp

/-! ### 1. Spatial Weak Derivatives and Norm Decomposition on `W^{k,2}(ℝ)` -/

/-- The canonical `L²(ℝ)` value map `W^{k,2}(ℝ) →L[ℝ] L²(ℝ)` casting `volume.restrict ⊤` to
`volume`. -/
def wkpValue1D (k : ℕ) : Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  castTopToVol.toLinearIsometry.toContinuousLinearMap.comp (Wkp.valueL k)

theorem wkpValue1D_def (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpValue1D k u = castLpₗᵢ (𝕜 := ℝ) (by simp) (Wkp.value k u) := by
  simp only [wkpValue1D, castTopToVol, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    Wkp.valueL_apply]

@[simp]
theorem coeFn_wkpValue1D (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) (x : ℝ) :
    wkpValue1D k u x = Wkp.value k u x := by
  rw [wkpValue1D_def]; exact coeFn_castLpₗᵢ volume_restrict_top_eq (Wkp.value k u) x

@[simp]
theorem norm_wkpValue1D (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖wkpValue1D k u‖ = ‖Wkp.value k u‖ := by
  rw [wkpValue1D_def]; exact (castLpₗᵢ (𝕜 := ℝ) volume_restrict_top_eq).norm_map (Wkp.value k u)

theorem wkpValue1D_injective (k : ℕ) : Function.Injective (wkpValue1D k) := fun u v h ↦ by
  rw [wkpValue1D_def, wkpValue1D_def] at h
  exact Wkp.ext k ((castLpₗᵢ (𝕜 := ℝ) volume_restrict_top_eq).injective h)

@[simp]
theorem wkpValue1D_lowerOrder (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    wkpValue1D k (Wkp.lowerOrder k u) = wkpValue1D (k + 1) u :=
  Lp.ext (.of_forall fun x ↦ by rw [coeFn_wkpValue1D, coeFn_wkpValue1D, Wkp.value_succ])

private def iterGradStepLIE (j : ℕ) :
    IteratedGradient ℝ (j + 1) ≃ₗᵢ[ℝ] IteratedGradient ℝ j where
  toFun A := A 1
  invFun v := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext; simp
  right_inv v := by change ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 1 = v; simp
  norm_map' A := by
    change ‖A 1‖ = ‖A‖
    refine le_antisymm (by simpa using A.le_opNorm 1)
      (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦ ?_)
    rw [show A x = x • A 1 by simpa using A.map_smul x (1 : ℝ), norm_smul, mul_comm]

private def iterGradInnerStepLIE : (j : ℕ) → IteratedGradient ℝ (j + 1) ≃ₗᵢ[ℝ] IteratedGradient ℝ j
  | 0 => iterGradStepLIE 0
  | j + 1 =>
    { toFun := fun A ↦ (iterGradInnerStepLIE j).toLinearIsometry.toContinuousLinearMap.comp A
      invFun := fun B ↦ (iterGradInnerStepLIE j).symm.toLinearIsometry.toContinuousLinearMap.comp B
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp
      norm_map' := fun A ↦ le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
          simpa using A.le_opNorm x)
        (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦ by
          simpa using ((iterGradInnerStepLIE j).toLinearIsometry.toContinuousLinearMap.comp
            A).le_opNorm x) }

private def wkpDeriv1DSpec :
    (k : ℕ) → (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) →
      { d : Wkp (volume : Measure ℝ) ⊤ 2 k //
        Wkp.value k d = W1p.gradient (Wkp.firstOrder k u) ∧
        (match k, d, u with
        | 0, _, _ => True
        | m + 1, d, u =>
            Wkp.iteratedGradient m d =
              (iterGradInnerStepLIE m).toLinearIsometry.toContinuousLinearMap.compLp
                (Wkp.iteratedGradient (m + 1) u)) }
  | 0, u => ⟨Wkp.iteratedGradient 0 u, ⟨by rw [Wkp.value_zero, Wkp.firstOrder_zero,
      Wkp.iteratedGradient_zero], trivial⟩⟩
  | 1, u =>
    let L := (iterGradInnerStepLIE 0).toLinearIsometry.toContinuousLinearMap
    let D := L.compLp (Wkp.iteratedGradient 1 u)
    have hD : HasWeakFDerivOn (volume : Measure ℝ) ⊤
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) (fun x ↦ innerSL ℝ (D x)) :=
      (Wkp.hasWeakFDerivOn_iteratedGradient 0 u).congr_ae_deriv
        ((L.coeFn_compLp (Wkp.iteratedGradient 1 u)).mono fun x hx ↦ by
          ext; have hLx : D x = (Wkp.iteratedGradient 1 u x) 1 := hx; simp [hLx])
    let d : Wkp (volume : Measure ℝ) ⊤ 2 1 :=
      W1p.mk (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) D hD
    ⟨d, ⟨by rw [Wkp.value_one, W1p.value_mk, Wkp.firstOrder_one, Wkp.iteratedGradient_zero],
      by change Wkp.iteratedGradient 0 d = D; rw [Wkp.iteratedGradient_zero, W1p.gradient_mk]⟩⟩
  | k + 2, u =>
    let prev := wkpDeriv1DSpec (k + 1) (Wkp.lowerOrder (k + 2) u)
    let Lk := (iterGradInnerStepLIE k).toLinearIsometry.toContinuousLinearMap
    let L := (iterGradInnerStepLIE (k + 1)).toLinearIsometry.toContinuousLinearMap
    let D := L.compLp (Wkp.iteratedGradient (k + 2) u)
    have hD : HasWeakFDerivOn (volume : Measure ℝ) ⊤ (Wkp.iteratedGradient k prev.val) D := by
      have hprev : Wkp.iteratedGradient k prev.val =
          Lk.compLp (Wkp.iteratedGradient (k + 1) (Wkp.lowerOrder (k + 2) u)) := prev.property.2
      rw [hprev]
      refine (((Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u).clm_comp Lk).congr_ae
        (EventuallyEq.symm
          (Lk.coeFn_compLp (Wkp.iteratedGradient (k + 1) (Wkp.lowerOrder (k + 2) u))))
        ).congr_ae_deriv ((L.coeFn_compLp _).mono fun x hx ↦ by rw [hx]; rfl)
    ⟨Wkp.mk k prev.val D hD, ⟨by rw [Wkp.value_mk, prev.property.1, ← Wkp.firstOrder_succ],
      Wkp.iteratedGradient_mk k prev.val D hD⟩⟩

private def wkpDeriv1DAux (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    Wkp (volume : Measure ℝ) ⊤ 2 k := (wkpDeriv1DSpec k u).val

private lemma value_wkpDeriv1DAux (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    Wkp.value k (wkpDeriv1DAux k u) = W1p.gradient (Wkp.firstOrder k u) :=
      (wkpDeriv1DSpec k u).property.1

private lemma iteratedGradient_wkpDeriv1DAux (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)) :
    Wkp.iteratedGradient k (wkpDeriv1DAux (k + 1) u) =
      (iterGradInnerStepLIE k).toLinearIsometry.toContinuousLinearMap.compLp
        (Wkp.iteratedGradient (k + 1) u) := (wkpDeriv1DSpec (k + 1) u).property.2

private lemma hasWeakLineDerivOn_wkpDeriv1DAux (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (Wkp.value (k + 1) u)
      (Wkp.value k (wkpDeriv1DAux k u)) (1 : ℝ) := by
  rw [value_wkpDeriv1DAux, ← Wkp.value_firstOrder k u]
  simpa using (W1p.hasWeakFDerivOn (Wkp.firstOrder k u)).hasWeakLineDerivOn (1 : ℝ)

private lemma lowerOrder_wkpDeriv1DAux (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)) :
    Wkp.lowerOrder k (wkpDeriv1DAux (k + 1) u) = wkpDeriv1DAux k (Wkp.lowerOrder (k + 1) u) :=
  Wkp.ext k (by
    rw [← Wkp.value_succ, value_wkpDeriv1DAux, value_wkpDeriv1DAux, Wkp.firstOrder_succ])

private lemma norm_wkpDeriv1DAux_le :
    ∀ (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)), ‖wkpDeriv1DAux k u‖ ≤ ‖u‖
  | 0, u => by simpa [wkpDeriv1DAux, wkpDeriv1DSpec] using Wkp.norm_iteratedGradient_le 0 u
  | k + 1, u => by
      have hsq : ‖wkpDeriv1DAux (k + 1) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k
            (wkpDeriv1DAux (k + 1) u),
          lowerOrder_wkpDeriv1DAux, iteratedGradient_wkpDeriv1DAux,
          norm_compLp_lie (iterGradInnerStepLIE k),
          Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 1) u]
        nlinarith [norm_wkpDeriv1DAux_le k (Wkp.lowerOrder (k + 1) u),
          norm_nonneg (wkpDeriv1DAux k (Wkp.lowerOrder (k + 1) u)),
          norm_nonneg (Wkp.lowerOrder (k + 1) u)]
      nlinarith [norm_nonneg (wkpDeriv1DAux (k + 1) u), norm_nonneg u]

private def wkpDeriv1DLinear (k : ℕ) :
    Wkp (volume : Measure ℝ) ⊤ 2 (k + 1) →ₗ[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k where
  toFun := wkpDeriv1DAux k
  map_add' u v := by
    apply Wkp.ext k
    have h1 := hasWeakLineDerivOn_wkpDeriv1DAux k (u + v)
    have h2 := (hasWeakLineDerivOn_wkpDeriv1DAux k u).add (hasWeakLineDerivOn_wkpDeriv1DAux k v)
    rw [Wkp.value_add] at h1 ⊢
    apply Lp.ext
    exact ((h1.congr_ae (Lp.coeFn_add (Wkp.value (k + 1) u) (Wkp.value (k + 1) v))).ae_eq h2).trans
      (Lp.coeFn_add (Wkp.value k (wkpDeriv1DAux k u)) (Wkp.value k (wkpDeriv1DAux k v))).symm
  map_smul' c u := by
    apply Wkp.ext k
    have h1 := hasWeakLineDerivOn_wkpDeriv1DAux k (c • u)
    have h2 := (hasWeakLineDerivOn_wkpDeriv1DAux k u).const_smul c
    rw [Wkp.value_smul] at h1
    rw [RingHom.id_apply, Wkp.value_smul]
    apply Lp.ext
    exact ((h1.congr_ae (Lp.coeFn_smul c (Wkp.value (k + 1) u))).ae_eq h2).trans
      (Lp.coeFn_smul c (Wkp.value k (wkpDeriv1DAux k u))).symm

/-- The one-dimensional spatial weak derivative `∂_x : W^{k+1,2}(ℝ) →L[ℝ] W^{k,2}(ℝ)`. -/
def wkpDeriv1D (k : ℕ) :
    Wkp (volume : Measure ℝ) ⊤ 2 (k + 1) →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k :=
  (wkpDeriv1DLinear k).mkContinuous 1 fun u ↦ by
    simpa [wkpDeriv1DLinear] using norm_wkpDeriv1DAux_le k u

theorem hasWeakLineDerivOn_wkpDeriv1D (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (Wkp.value (k + 1) u)
      (Wkp.value k (wkpDeriv1D k u)) (1 : ℝ) :=
  hasWeakLineDerivOn_wkpDeriv1DAux k u

theorem hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (wkpValue1D (k + 1) u)
      (wkpValue1D k (wkpDeriv1D k u)) (1 : ℝ) :=
  ((hasWeakLineDerivOn_wkpDeriv1D k u).congr_ae
    (Eventually.of_forall fun x ↦ (coeFn_wkpValue1D (k + 1) u x).symm)).congr_ae_deriv
    (Eventually.of_forall fun x ↦ (coeFn_wkpValue1D k (wkpDeriv1D k u) x).symm)

theorem opNorm_wkpDeriv1D_le (k : ℕ) : ‖wkpDeriv1D k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_wkpDeriv1D_le (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    ‖wkpDeriv1D k u‖ ≤ ‖u‖ :=
  norm_wkpDeriv1DAux_le k u

theorem lowerOrder_wkpDeriv1D (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)) :
    Wkp.lowerOrder k (wkpDeriv1D (k + 1) u) = wkpDeriv1D k (Wkp.lowerOrder (k + 1) u) :=
  lowerOrder_wkpDeriv1DAux k u

theorem value_wkpDeriv1D (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    Wkp.value k (wkpDeriv1D k u) = W1p.gradient (Wkp.firstOrder k u) :=
  value_wkpDeriv1DAux k u

theorem wkpDeriv1D_eq_of_hasWeakLineDerivOn (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1))
    (d : Wkp (volume : Measure ℝ) ⊤ 2 k)
    (hd : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (Wkp.value (k + 1) u) (Wkp.value k d) 1) :
    wkpDeriv1D k u = d :=
  Wkp.ext k (Lp.ext ((hasWeakLineDerivOn_wkpDeriv1D k u).ae_eq hd))

/-- The `j`-th spatial weak derivative `∂_x^j : W^{k,2}(ℝ) →L[ℝ] L²(ℝ)` for `j ≤ k`. -/
def wkpIterDeriv1D : (j k : ℕ) → j ≤ k →
    Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)
  | 0, k, _ => wkpValue1D k
  | j + 1, k + 1, hjk => (wkpIterDeriv1D j k (Nat.le_of_succ_le_succ hjk)).comp (wkpDeriv1D k)

@[simp]
theorem wkpIterDeriv1D_zero (k : ℕ) (h0 : 0 ≤ k) :
    wkpIterDeriv1D 0 k h0 = wkpValue1D k := by
  simp [wkpIterDeriv1D]

theorem wkpIterDeriv1D_succ (j k : ℕ) (hjk : j + 1 ≤ k + 1) :
    wkpIterDeriv1D (j + 1) (k + 1) hjk =
      (wkpIterDeriv1D j k (Nat.le_of_succ_le_succ hjk)).comp (wkpDeriv1D k) := by
  simp [wkpIterDeriv1D]

theorem wkpIterDeriv1D_succ_apply (j k : ℕ) (hjk : j + 1 ≤ k + 1)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    wkpIterDeriv1D (j + 1) (k + 1) hjk u =
      wkpIterDeriv1D j k (Nat.le_of_succ_le_succ hjk) (wkpDeriv1D k u) := by
  simp [wkpIterDeriv1D]

theorem wkpIterDeriv1D_lowerOrder :
    ∀ (j k : ℕ) (hjk : j ≤ k) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)),
      wkpIterDeriv1D j k hjk (Wkp.lowerOrder k u) =
        wkpIterDeriv1D j (k + 1) (Nat.le_succ_of_le hjk) u
  | 0, k, _, u => by
      simp only [wkpIterDeriv1D_zero, wkpValue1D_lowerOrder]
  | j + 1, k + 1, hjk, u => by
      rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_succ_apply, ← lowerOrder_wkpDeriv1D]
      exact wkpIterDeriv1D_lowerOrder j k (Nat.le_of_succ_le_succ hjk) (wkpDeriv1D (k + 1) u)

theorem norm_wkpIterDeriv1D_self_eq_norm_iteratedGradient :
    ∀ (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)),
      ‖wkpIterDeriv1D (k + 1) (k + 1) le_rfl u‖ = ‖Wkp.iteratedGradient k u‖
  | 0, u => by
      rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero, norm_wkpValue1D, value_wkpDeriv1D,
        Wkp.firstOrder_zero, Wkp.iteratedGradient_zero]
  | k + 1, u => by
      rw [wkpIterDeriv1D_succ_apply,
        norm_wkpIterDeriv1D_self_eq_norm_iteratedGradient k (wkpDeriv1D (k + 1) u),
        show Wkp.iteratedGradient k (wkpDeriv1D (k + 1) u) =
          (iterGradInnerStepLIE k).toLinearIsometry.toContinuousLinearMap.compLp
            (Wkp.iteratedGradient (k + 1) u) from iteratedGradient_wkpDeriv1DAux k u,
        norm_compLp_lie (iterGradInnerStepLIE k)]

/-- **Exact squared-norm decomposition on `W^{k,2}(ℝ)`**:
`‖u‖² = ∑_{j : Fin (k + 1)} ‖∂_x^j u‖_{L²}²`. -/
theorem norm_sq_wkp_eq_sum_iterDeriv1D :
    ∀ (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k),
      ‖u‖ ^ 2 = ∑ j : Fin (k + 1), ‖wkpIterDeriv1D j.val k (Nat.lt_succ_iff.mp j.isLt) u‖ ^ 2
  | 0, u => by
      rw [Fin.sum_univ_one]
      change ‖u‖ ^ 2 = ‖wkpIterDeriv1D 0 0 le_rfl u‖ ^ 2
      rw [wkpIterDeriv1D_zero, norm_wkpValue1D, Wkp.value_zero]
  | k + 1, u => by
      rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u,
        norm_sq_wkp_eq_sum_iterDeriv1D k (Wkp.lowerOrder k u),
        ← norm_wkpIterDeriv1D_self_eq_norm_iteratedGradient k u]
      symm
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖wkpIterDeriv1D j.val (k + 1) (Nat.le_succ_of_le (Nat.lt_succ_iff.mp j.isLt)) u‖ ^ 2 =
        _
      rw [wkpIterDeriv1D_lowerOrder]

/-- Range-sum form of the exact squared-norm decomposition on `W^{k,2}(ℝ)`. -/
theorem norm_sq_wkp_eq_sum_range_iterDeriv1D (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖u‖ ^ 2 = ∑ j ∈ Finset.range (k + 1),
      if h : j ≤ k then ‖wkpIterDeriv1D j k h u‖ ^ 2 else 0 := by
  rw [norm_sq_wkp_eq_sum_iterDeriv1D k u, ← Fin.sum_univ_eq_sum_range
    (fun j ↦ if h : j ≤ k then ‖wkpIterDeriv1D j k h u‖ ^ 2 else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
  simp [hle]

/-- Norm-squared decomposition on `W^{1,2}(ℝ)`. -/
theorem norm_sq_wkp1_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    ‖u‖ ^ 2 = ‖wkpValue1D 1 u‖ ^ 2 + ‖wkpIterDeriv1D 1 1 le_rfl u‖ ^ 2 := by
  simpa [Fin.sum_univ_two] using norm_sq_wkp_eq_sum_iterDeriv1D 1 u

/-- Norm-squared decomposition on `W^{2,2}(ℝ)`. -/
theorem norm_sq_wkp2_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ‖u‖ ^ 2 = ‖wkpValue1D 2 u‖ ^ 2 + ‖wkpIterDeriv1D 1 2 (by omega) u‖ ^ 2 +
      ‖wkpIterDeriv1D 2 2 le_rfl u‖ ^ 2 := by
  simpa [Fin.sum_univ_three] using norm_sq_wkp_eq_sum_iterDeriv1D 2 u

/-- Norm-squared decomposition on `W^{3,2}(ℝ)`. -/
theorem norm_sq_wkp3_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    ‖u‖ ^ 2 = ‖wkpValue1D 3 u‖ ^ 2 + ‖wkpIterDeriv1D 1 3 (by omega) u‖ ^ 2 +
      ‖wkpIterDeriv1D 2 3 (by omega) u‖ ^ 2 + ‖wkpIterDeriv1D 3 3 le_rfl u‖ ^ 2 := by
  simpa [Fin.sum_univ_four] using norm_sq_wkp_eq_sum_iterDeriv1D 3 u

/-- Norm-squared decomposition on `W^{4,2}(ℝ)`. -/
theorem norm_sq_wkp4_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    ‖u‖ ^ 2 = ‖wkpValue1D 4 u‖ ^ 2 + ‖wkpIterDeriv1D 1 4 (by omega) u‖ ^ 2 +
      ‖wkpIterDeriv1D 2 4 (by omega) u‖ ^ 2 + ‖wkpIterDeriv1D 3 4 (by omega) u‖ ^ 2 +
      ‖wkpIterDeriv1D 4 4 le_rfl u‖ ^ 2 := by
  simpa [Fin.sum_univ_five] using norm_sq_wkp_eq_sum_iterDeriv1D 4 u

theorem norm_wkpIterDeriv1D_le :
    ∀ (j k : ℕ) (hjk : j ≤ k) (u : Wkp (volume : Measure ℝ) ⊤ 2 k),
      ‖wkpIterDeriv1D j k hjk u‖ ≤ ‖u‖
  | 0, k, _, u => by
      rw [wkpIterDeriv1D_zero, norm_wkpValue1D]
      exact Wkp.norm_value_le k u
  | j + 1, k + 1, hjk, u => by
      rw [wkpIterDeriv1D_succ_apply]
      exact (norm_wkpIterDeriv1D_le j k (Nat.le_of_succ_le_succ hjk) (wkpDeriv1D k u)).trans
        (norm_wkpDeriv1D_le k u)

/-! ### 2. Continuous Representative and Classical Differentiability -/

/-- Canonical `C₀(ℝ, ℝ)` representative of `u ∈ W^{k,2}(ℝ)` for `1 ≤ k`, wrapping
`TauCeti.Wkp.toZeroAtInfty`. -/
def wkpEval1D (k : ℕ) (hk : 1 ≤ k) :
    Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] C₀(ℝ, ℝ) :=
  Wkp.toZeroAtInfty (E := ℝ) (k := k) (by rw [Module.finrank_self]; omega)

theorem wkpEval1D_def (k : ℕ) (hk : 1 ≤ k) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpEval1D k hk u =
      Wkp.toZeroAtInfty (E := ℝ) (k := k) (by rw [Module.finrank_self]; omega) u := by
  simp [wkpEval1D]

theorem wkpValue1D_ae_eq_wkpEval1D (k : ℕ) (hk : 1 ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    (wkpValue1D k u : ℝ → ℝ) =ᵐ[volume] wkpEval1D k hk u := by
  filter_upwards [Wkp.value_ae_eq_toZeroAtInfty (E := ℝ) (k := k)
    (by rw [Module.finrank_self]; omega) u] with x hx
  rw [coeFn_wkpValue1D, hx, wkpEval1D_def]

theorem wkpEval1D_eq_iff (k : ℕ) (hk : 1 ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) (g : C₀(ℝ, ℝ)) :
    wkpEval1D k hk u = g ↔ (wkpValue1D k u : ℝ → ℝ) =ᵐ[volume] g := by
  rw [wkpEval1D, Wkp.toZeroAtInfty_eq_iff]
  have heq : (wkpValue1D k u : ℝ → ℝ) =ᵐ[volume] Wkp.value k u :=
    Eventually.of_forall fun x ↦ coeFn_wkpValue1D k u x
  exact ⟨fun h ↦ heq.trans h, fun h ↦ heq.symm.trans h⟩

theorem wkpEval1D_injective (k : ℕ) (hk : 1 ≤ k) :
    Function.Injective (wkpEval1D k hk) :=
  Wkp.toZeroAtInfty_injective (E := ℝ) (k := k) (by rw [Module.finrank_self]; omega)

@[simp]
theorem wkpEval1D_lowerOrder (k : ℕ) (hk : 1 ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    wkpEval1D k hk (Wkp.lowerOrder k u) = wkpEval1D (k + 1) (by omega) u := by
  rw [wkpEval1D_eq_iff, wkpValue1D_lowerOrder]
  exact wkpValue1D_ae_eq_wkpEval1D (k + 1) (by omega) u

/-- Fundamental theorem of calculus for the continuous representative of `u ∈ W^{k+1,2}(ℝ)`:
for all `s, t ∈ ℝ`, `∫ r in s..t, (∂_x u)(r) = u(t) - u(s)`. -/
theorem intervalIntegral_wkpIterDeriv1D_one_eq_sub (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) (s t : ℝ) :
    ∫ r in s..t, wkpIterDeriv1D 1 (k + 1) (by omega) u r =
      wkpEval1D (k + 1) (by omega) u t - wkpEval1D (k + 1) (by omega) u s := by
  obtain ⟨a, b, _, hs, ht⟩ : ∃ a b : ℝ, a < b ∧ s ∈ Set.Icc a b ∧ t ∈ Set.Icc a b :=
    ⟨min s t - 1, max s t + 1, by linarith [min_le_max (a := s) (b := t)],
      ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩,
      ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩⟩
  have h1 : wkpIterDeriv1D 1 (k + 1) (by omega) u = wkpValue1D k (wkpDeriv1D k u) := by
    rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]
  have hline : HasWeakLineDerivOn (volume : Measure ℝ) ⟨Set.Ioo a b, isOpen_Ioo⟩
      (wkpValue1D (k + 1) u) (wkpIterDeriv1D 1 (k + 1) (by omega) u) 1 := by
    rw [h1]
    exact (hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D k u).mono
      (Ω' := ⟨Set.Ioo a b, isOpen_Ioo⟩) le_top
  have hdI : IntegrableOn (wkpIterDeriv1D 1 (k + 1) (by omega) u : ℝ → ℝ) (Set.Ioo a b) volume :=
    (((Lp.memLp _).locallyIntegrable (by norm_num)).integrableOn_isCompact
      isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  exact hline.integral_eq_sub hdI (wkpEval1D (k + 1) (by omega) u).continuous.continuousOn
    (ae_restrict_of_ae (wkpValue1D_ae_eq_wkpEval1D (k + 1) (by omega) u)) hs ht

/-- Classical derivative compatibility: for `1 ≤ k` and `u ∈ W^{k+1,2}(ℝ)`, the continuous
representative `wkpEval1D (k + 1) _ u` is everywhere differentiable with derivative
`wkpEval1D k hk (wkpDeriv1D k u)`. -/
theorem hasDerivAt_wkpEval1D (k : ℕ) (hk : 1 ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) (x : ℝ) :
    HasDerivAt (fun y ↦ wkpEval1D (k + 1) (by omega) u y)
      (wkpEval1D k hk (wkpDeriv1D k u) x) x := by
  have heq : (fun y ↦ wkpEval1D (k + 1) (by omega) u y) =
      fun y ↦ wkpEval1D (k + 1) (by omega) u 0 +
        ∫ r in (0 : ℝ)..y, wkpEval1D k hk (wkpDeriv1D k u) r := by
    ext y
    have hcongr : ∫ r in (0 : ℝ)..y, wkpEval1D k hk (wkpDeriv1D k u) r =
        ∫ r in (0 : ℝ)..y, wkpIterDeriv1D 1 (k + 1) (by omega) u r := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [wkpValue1D_ae_eq_wkpEval1D k hk (wkpDeriv1D k u)] with r hr _
      rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero, hr]
    rw [hcongr, intervalIntegral_wkpIterDeriv1D_one_eq_sub k u 0 y]
    ring
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right
    ((wkpEval1D k hk (wkpDeriv1D k u)).continuous.intervalIntegrable 0 x)
    ((wkpEval1D k hk (wkpDeriv1D k u)).continuous.stronglyMeasurableAtFilter _ _)
    (wkpEval1D k hk (wkpDeriv1D k u)).continuous.continuousAt).const_add _

theorem deriv_wkpEval1D (k : ℕ) (hk : 1 ≤ k) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    deriv (fun y ↦ wkpEval1D (k + 1) (by omega) u y) =
      fun x ↦ wkpEval1D k hk (wkpDeriv1D k u) x := by
  ext x
  exact (hasDerivAt_wkpEval1D k hk u x).deriv

/-- Every `u ∈ W^{2,2}(ℝ)` has a `C¹` continuous representative. -/
theorem contDiff_one_wkpEval1D (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ContDiff ℝ 1 (fun x ↦ wkpEval1D 2 (by omega) u x) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_wkpEval1D 1 le_rfl u x).differentiableAt, ?_⟩
  rw [deriv_wkpEval1D 1 le_rfl u]
  exact (wkpEval1D 1 le_rfl (wkpDeriv1D 1 u)).continuous

/-- Every `u ∈ W^{3,2}(ℝ)` has a `C²` continuous representative. -/
theorem contDiff_two_wkpEval1D (u : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    ContDiff ℝ 2 (fun x ↦ wkpEval1D 3 (by omega) u x) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_wkpEval1D 2 (by omega) u x).differentiableAt, by simp, ?_⟩
  rw [deriv_wkpEval1D 2 (by omega) u]
  exact contDiff_one_wkpEval1D (wkpDeriv1D 2 u)

/-! ### 3. Plancherel / Fourier Characterization and Hermitian Fourier Multipliers -/

/-- The `L²(ℝ, ℂ)` Fourier transform of a real Sobolev function `u ∈ W^{k,2}(ℝ)`. -/
def wkpFourier1D (k : ℕ) : Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
    ((Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)).comp (wkpValue1D k))

theorem wkpFourier1D_def (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpFourier1D k u = Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (wkpValue1D k u)) := by
  change Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLpL 2 volume (wkpValue1D k u)) = _
  rfl

@[simp]
theorem norm_wkpFourier1D (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖wkpFourier1D k u‖ = ‖wkpValue1D k u‖ := by
  rw [wkpFourier1D_def, LinearIsometryEquiv.norm_map]
  have hsq : ‖Complex.ofRealCLM.compLp (wkpValue1D k u)‖ ^ 2 = ‖wkpValue1D k u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (wkpValue1D k u)] with x hx
    simp [hx]
  nlinarith [norm_nonneg (Complex.ofRealCLM.compLp (wkpValue1D k u)), norm_nonneg (wkpValue1D k u)]

/-- Exact Fourier derivative law: `𝓕(∂_x u)(ξ) = (2πiξ) 𝓕u(ξ)` almost everywhere. -/
theorem wkpFourier1D_wkpDeriv1D_ae (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    (wkpFourier1D k (wkpDeriv1D k u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * Complex.I * ξ) * (wkpFourier1D (k + 1) u ξ) := by
  have hline : ∂_{(1 : ℝ)} (Lp.toTemperedDistribution
      (Complex.ofRealCLM.compLp (wkpValue1D (k + 1) u))) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (wkpValue1D k (wkpDeriv1D k u))) :=
    (hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq
      (wkpValue1D (k + 1) u) (wkpValue1D k (wkpDeriv1D k u)) 1).mp
      (hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D k u)
  have hloc : LocallyIntegrable
      (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * ξ) * (wkpFourier1D (k + 1) u ξ)) volume := by
    refine locallyIntegrable_iff.2 fun K hK ↦ ?_
    have hcont : Continuous fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) := by fun_prop
    exact (((Lp.memLp (wkpFourier1D (k + 1) u)).locallyIntegrable
      (by norm_num)).integrableOn_isCompact hK).continuousOn_mul hcont.continuousOn hK
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (wkpFourier1D k (wkpDeriv1D k u)) hloc
    fun φ ↦ ?_
  have hF : (wkpFourier1D k (wkpDeriv1D k u) : 𝓢'(ℝ, ℂ)) =
      (2 * Real.pi * Complex.I) • TemperedDistribution.smulLeftCLM ℂ (inner ℝ · (1 : ℝ))
        (wkpFourier1D (k + 1) u : 𝓢'(ℝ, ℂ)) := by
    rw [wkpFourier1D_def, wkpFourier1D_def]
    have h1 := (Lp.fourier_toTemperedDistribution_eq
      (Complex.ofRealCLM.compLp (wkpValue1D k (wkpDeriv1D k u)))).symm
    have h2 := Lp.fourier_toTemperedDistribution_eq
      (Complex.ofRealCLM.compLp (wkpValue1D (k + 1) u))
    exact h1.trans (by rw [← hline, TemperedDistribution.fourier_lineDerivOp_eq, h2]; rfl)
  rw [hF, smul_apply,
    Lp.smulLeftCLM_toTemperedDistribution_apply (by fun_prop :
      (fun x : ℝ ↦ ((inner ℝ x (1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth),
    ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul]
  ring

/-- Iterated Fourier derivative law:
`𝓕(∂_x^j u)(ξ) = (2πiξ)^j 𝓕u(ξ)` almost everywhere for `j ≤ k`. -/
theorem fourier_wkpIterDeriv1D_ae :
    ∀ (j k : ℕ) (hjk : j ≤ k) (u : Wkp (volume : Measure ℝ) ⊤ 2 k),
      (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (wkpIterDeriv1D j k hjk u)) : ℝ → ℂ)
        =ᵐ[volume] fun ξ ↦ (2 * Real.pi * Complex.I * ξ) ^ j * (wkpFourier1D k u ξ)
  | 0, k, _, u => by
      filter_upwards with ξ
      simp [wkpFourier1D_def]
  | j + 1, k + 1, hjk, u => by
      have ih := fourier_wkpIterDeriv1D_ae j k (Nat.le_of_succ_le_succ hjk) (wkpDeriv1D k u)
      have h1 := wkpFourier1D_wkpDeriv1D_ae k u
      filter_upwards [ih, h1] with ξ hξ hξ1
      rw [wkpIterDeriv1D_succ_apply, hξ, hξ1, pow_succ]
      ring

private lemma norm_two_pi_I_mul (ξ : ℝ) :
    ‖(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = |2 * Real.pi * ξ| := by
  rw [show (2 * Real.pi * Complex.I * (ξ : ℂ)) = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Exact Plancherel formula for `j`-th spatial derivatives:
`‖∂_x^j u‖_{L²}² = ∫ ξ, (2πξ)^{2j} ‖𝓕u(ξ)‖²`. -/
theorem norm_sq_wkpIterDeriv1D_eq_integral (j k : ℕ) (hjk : j ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖wkpIterDeriv1D j k hjk u‖ ^ 2 =
      ∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * j) * ‖wkpFourier1D k u ξ‖ ^ 2 := by
  have hnorm : ‖wkpIterDeriv1D j k hjk u‖ ^ 2 =
      ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (wkpIterDeriv1D j k hjk u))‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map, ← Lp.integral_norm_sq_eq_norm_sq,
      ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (wkpIterDeriv1D j k hjk u)] with x hx
    simp [hx]
  rw [hnorm, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [fourier_wkpIterDeriv1D_ae j k hjk u] with ξ hξ
  rw [hξ, norm_mul, norm_pow, mul_pow, norm_two_pi_I_mul, ← pow_mul, mul_comm j 2, pow_mul, sq_abs,
    ← pow_mul]

private def conjLpCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)

private lemma coeFn_conjLpCLM (h : Lp ℂ 2 (volume : Measure ℝ)) :
    (conjLpCLM h : ℝ → ℂ) =ᵐ[volume] fun x ↦ star (h x) :=
  (Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL h).mono fun _ hx ↦ by
    simpa [conjLpCLM, Complex.star_def] using hx

private def negLpCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (Neg.neg : ℝ → ℝ)
    (Measure.measurePreserving_neg volume)).toContinuousLinearMap.restrictScalars ℝ

private lemma coeFn_negLpCLM (h : Lp ℂ 2 (volume : Measure ℝ)) :
    (negLpCLM h : ℝ → ℂ) =ᵐ[volume] fun x ↦ h (-x) :=
  Lp.coeFn_compMeasurePreserving h (Measure.measurePreserving_neg volume)

private theorem fourier_ofReal_neg_ae (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (fun ξ : ℝ ↦ Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) (-ξ)) =ᵐ[volume]
      fun ξ : ℝ ↦ star (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ) := by
  let F : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    ((Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ))
  have heq : negLpCLM.comp F f = conjLpCLM.comp F f := by
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top) f
      (isClosed_eq (negLpCLM.comp F).continuous (conjLpCLM.comp F).continuous) fun g ↦ ?_
    let gC : 𝓢(ℝ, ℂ) := g.postcompCLM Complex.ofRealCLM
    have hcomp : Complex.ofRealCLM.compLp (g.toLp 2) = gC.toLp 2 := Lp.ext (by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (g.toLp 2),
        g.coeFn_toLp (p := 2) (by norm_num) volume,
        gC.coeFn_toLp (p := 2) (by norm_num) volume] with x h1 h2 h3
      rw [h1, Complex.ofRealCLM_apply, h2, h3]; rfl)
    have hFg_eq : F (g.toLp 2) = (𝓕 gC).toLp 2 := by
      change 𝓕 (Complex.ofRealCLM.compLp (g.toLp 2)) = (𝓕 gC).toLp 2
      rw [hcomp, SchwartzMap.toLp_fourier_eq]
    have hFg : (F (g.toLp 2) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ (𝓕 gC : 𝓢(ℝ, ℂ)) ξ := by
      rw [hFg_eq]; exact (𝓕 gC : 𝓢(ℝ, ℂ)).coeFn_toLp (p := 2) (by norm_num) volume
    apply Lp.ext
    filter_upwards [coeFn_negLpCLM (F (g.toLp 2)), coeFn_conjLpCLM (F (g.toLp 2)),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hFg, hFg]
      with ξ h1 h2 h3 h4
    change negLpCLM (F (g.toLp 2)) ξ = conjLpCLM (F (g.toLp 2)) ξ
    have h3' : F (g.toLp 2) (-ξ) = (𝓕 gC : 𝓢(ℝ, ℂ)) (-ξ) := h3
    rw [h1, h2, h3', h4]
    change 𝓕 (fun x : ℝ ↦ (g x : ℂ)) (-ξ) = star (𝓕 (fun x : ℝ ↦ (g x : ℂ)) ξ)
    simp only [Real.fourier_eq, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_neg_right, neg_neg, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
      map_mul, Complex.conj_ofReal, Real.fourierChar_apply, Real.fourierChar_apply,
      ← Complex.exp_conj]
    congr 2; simp [map_ofNat]
  filter_upwards [coeFn_negLpCLM (F f), coeFn_conjLpCLM (F f),
    EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ)) heq)] with ξ ha hb hc
  change F f (-ξ) = star (F f ξ); rw [← ha, ← hb]; exact hc

private theorem fourierInv_im_eq_zero_of_hermitian {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : (fun ξ : ℝ ↦ g (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ star (g ξ)) :
    Complex.ofRealCLM.compLp (Complex.reCLM.compLp ((Lp.fourierTransformₗᵢ ℝ ℂ).symm g)) =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm g := by
  have hFconj : ∀ h : Lp ℂ 2 (volume : Measure ℝ),
      Lp.fourierTransformₗᵢ ℝ ℂ (conjLpCLM h) =
        conjLpCLM (negLpCLM (Lp.fourierTransformₗᵢ ℝ ℂ h)) := fun h ↦ by
    let FL : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    change (FL.comp conjLpCLM) h = (conjLpCLM.comp (negLpCLM.comp FL)) h
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) h
      (isClosed_eq (FL.comp conjLpCLM).continuous (conjLpCLM.comp (negLpCLM.comp FL)).continuous)
      fun φ ↦ ?_
    let φC : 𝓢(ℝ, ℂ) := φ.postcompCLM Complex.conjCLE.toContinuousLinearMap
    have hconjφ : conjLpCLM (φ.toLp 2) = φC.toLp 2 := Lp.ext (by
      filter_upwards [coeFn_conjLpCLM (φ.toLp 2), φ.coeFn_toLp (p := 2) (by norm_num) volume,
        φC.coeFn_toLp (p := 2) (by norm_num) volume] with x h1 h2 h3; rw [h1, h2, h3]; rfl)
    have hL1 : (FL.comp conjLpCLM) (φ.toLp 2) = (𝓕 φC).toLp 2 := by
      change 𝓕 (conjLpCLM (φ.toLp 2)) = (𝓕 φC).toLp 2; rw [hconjφ, SchwartzMap.toLp_fourier_eq]
    have hFφ : (FL (φ.toLp 2) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ (𝓕 φ : 𝓢(ℝ, ℂ)) ξ := by
      have h1 : FL (φ.toLp 2) = (𝓕 φ).toLp 2 := SchwartzMap.toLp_fourier_eq φ
      rw [h1]; exact (𝓕 φ : 𝓢(ℝ, ℂ)).coeFn_toLp (p := 2) (by norm_num) volume
    apply Lp.ext
    filter_upwards [EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ)) hL1),
      (𝓕 φC : 𝓢(ℝ, ℂ)).coeFn_toLp (p := 2) (by norm_num) volume,
      coeFn_conjLpCLM (negLpCLM (FL (φ.toLp 2))),
      coeFn_negLpCLM (FL (φ.toLp 2)),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hFφ]
      with ξ h0 h1 h2 h3 h4
    have h4' : FL (φ.toLp 2) (-ξ) = (𝓕 φ : 𝓢(ℝ, ℂ)) (-ξ) := h4
    change (FL.comp conjLpCLM) (φ.toLp 2) ξ = conjLpCLM (negLpCLM (FL (φ.toLp 2))) ξ
    rw [h0, h1, h2, h3, h4']
    change 𝓕 (fun x : ℝ ↦ star (φ x)) ξ = star (𝓕 (φ : ℝ → ℂ) (-ξ))
    simp only [Real.fourier_eq, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_neg_right, neg_neg, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
      map_mul, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
    congr 3; simp [map_ofNat]
  have hconj_eq : conjLpCLM ((Lp.fourierTransformₗᵢ ℝ ℂ).symm g) =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm g :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).injective (by
      rw [hFconj, LinearIsometryEquiv.apply_symm_apply]; apply Lp.ext
      filter_upwards [coeFn_conjLpCLM (negLpCLM g), coeFn_negLpCLM g, hg] with ξ h1 h2 h3
      rw [h1, h2, h3, star_star])
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp
      (Complex.reCLM.compLp ((Lp.fourierTransformₗᵢ ℝ ℂ).symm g)),
    Complex.reCLM.coeFn_compLp ((Lp.fourierTransformₗᵢ ℝ ℂ).symm g),
    coeFn_conjLpCLM ((Lp.fourierTransformₗᵢ ℝ ℂ).symm g),
    EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ)) hconj_eq)]
    with x h1 h2 h3 h4
  rw [h1, Complex.ofRealCLM_apply, h2, Complex.reCLM_apply]
  exact Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def, ← h3, h4])

/-- **Fourier reconstruction on `W^{k,2}(ℝ)`**: a real `L²` function `f` whose Fourier transform
satisfies `(1 + (2πξ)²)^{k/2} 𝓕f(ξ) ∈ L²(ℝ)` is represented by a unique `u ∈ W^{k,2}(ℝ)`. -/
theorem existsUnique_wkp_of_memLp_fourier_weight (k : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : MemLp (fun ξ : ℝ ↦
      ((1 + (2 * Real.pi * ξ) ^ 2) ^ ((k : ℝ) / 2) : ℝ) •
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ)) 2 (volume : Measure ℝ)) :
    ∃! u : Wkp (volume : Measure ℝ) ⊤ 2 k, wkpValue1D k u = f := by
  have hmem : MemLp (fun ξ : ℝ ↦
      ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) •
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ)) 2 (volume : Measure ℝ) :=
    hf.mono (((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
      ).aestronglyMeasurable).smul (Lp.aestronglyMeasurable _)) (.of_forall fun ξ ↦ by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
          (norm_nonneg _)
        rw [Real.norm_eq_abs, sq_abs, mul_pow]
        nlinarith [sq_nonneg ξ, show (1 : ℝ) ≤ (2 * Real.pi) ^ 2 by nlinarith [Real.pi_gt_three]])
  have hSob : TemperedDistribution.MemSobolev (k : ℝ) 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f)) := by
    rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
    refine ⟨hmem.toLp _, ?_⟩
    ext φ
    rw [Lp.fourier_toTemperedDistribution_eq,
      Lp.smulLeftCLM_toTemperedDistribution_apply (by fun_prop), Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with ξ hξ
    rw [hξ, Complex.coe_smul]; rfl
  obtain ⟨u, hu⟩ := (Lp.memSobolev_natCast_iff_exists_wkp_value_eq ENNReal.one_lt_two
    ENNReal.ofNat_ne_top k f).mp hSob
  have huf : wkpValue1D k u = f := Lp.ext (hu.mono fun x hx ↦ by rw [coeFn_wkpValue1D, hx])
  exact ⟨u, huf, fun v hv ↦ wkpValue1D_injective k (hv.trans huf.symm)⟩

private lemma one_add_pow_le_two_pow_mul {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := by
  rcases le_total 1 x with h | h
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + x ≤ 2 * x) k).trans
      (by rw [mul_pow]; gcongr; linarith)
  · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1 + x ≤ 2 * 1) k).trans ?_
    rw [mul_one]
    exact le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hx k])

/-- Fourier reconstruction from derivative-weight integrability for `j ≤ k`. -/
theorem existsUnique_wkp_of_forall_integrable_fourier (k : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : ∀ j ≤ k, Integrable (fun ξ : ℝ ↦
      (2 * Real.pi * ξ) ^ (2 * j) *
        ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ‖ ^ 2) volume) :
    ∃! u : Wkp (volume : Measure ℝ) ⊤ 2 k, wkpValue1D k u = f := by
  refine existsUnique_wkp_of_memLp_fourier_weight k f ?_
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦
      ((1 + (2 * Real.pi * ξ) ^ 2) ^ ((k : ℝ) / 2) : ℝ) •
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ)) volume :=
    ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).aestronglyMeasurable
      ).smul (Lp.aestronglyMeasurable _)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom : Integrable (fun ξ : ℝ ↦
      (2 : ℝ) ^ k * ((1 + (2 * Real.pi * ξ) ^ (2 * k)) *
        ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ‖ ^ 2)) volume :=
    (((hf 0 (Nat.zero_le k)).add (hf k le_rfl)).const_mul ((2 : ℝ) ^ k)).congr
      (.of_forall fun ξ ↦ by simp only [Pi.add_apply, mul_zero, pow_zero, one_mul]; ring)
  refine hdom.mono' (hmeas.norm.pow 2) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
    show (k : ℝ) / 2 * (2 : ℕ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hpow : (1 + (2 * Real.pi * ξ) ^ 2) ^ k ≤ 2 ^ k * (1 + (2 * Real.pi * ξ) ^ (2 * k)) := by
    simpa [← pow_mul] using one_add_pow_le_two_pow_mul (sq_nonneg (2 * Real.pi * ξ)) k
  nlinarith [mul_le_mul_of_nonneg_right hpow
    (sq_nonneg ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ‖)]

private lemma rpow_half_sq_eq_zpow {y : ℝ} (hy : 0 < y) (d : ℤ) :
    (y ^ ((d : ℝ) / 2)) ^ 2 = y ^ d := by
  rw [← Real.rpow_natCast (y ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hy.le,
    show (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) by push_cast; ring, Real.rpow_intCast]

private lemma one_add_pow_le_two_pow_sum {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ k ≤ 2 ^ k * ∑ j : Fin (k + 1), x ^ j.val := by
  have h0 : (1 : ℝ) ≤ ∑ j : Fin (k + 1), x ^ j.val := by
    simpa using Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ x ^ j.val)
      (fun _ _ ↦ pow_nonneg hx _) (Finset.mem_univ ⟨0, Nat.zero_lt_succ k⟩)
  have hk_le : x ^ k ≤ ∑ j : Fin (k + 1), x ^ j.val :=
    Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ x ^ j.val)
      (fun _ _ ↦ pow_nonneg hx _) (Finset.mem_univ ⟨k, Nat.lt_succ_self k⟩)
  rcases le_total 1 x with h | h
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + x ≤ 2 * x) k).trans
      (by rw [mul_pow]; gcongr)
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + x ≤ 2 * 1) k).trans
      (by rw [mul_one]; exact le_mul_of_one_le_right (by positivity) h0)

private lemma sum_pow_mul_zpow_le {k k' : ℕ} {d : ℤ} (hkk' : (k' : ℤ) + d ≤ (k : ℤ))
    {C x : ℝ} (hx : 0 ≤ x) :
    (∑ j : Fin (k' + 1), x ^ j.val) * (C ^ 2 * (1 + x) ^ d) ≤
      (C ^ 2 * ((k' + 1 : ℝ) * 2 ^ k)) * ∑ j : Fin (k + 1), x ^ j.val := by
  have hsum_k' : ∑ j : Fin (k' + 1), x ^ j.val ≤ (k' + 1 : ℝ) * (1 + x) ^ k' := by
    calc ∑ j : Fin (k' + 1), x ^ j.val
        ≤ ∑ _j : Fin (k' + 1), (1 + x) ^ k' := Finset.sum_le_sum fun j _ ↦
          (pow_le_pow_left₀ hx (by linarith) _).trans
            (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp j.isLt))
      _ = (k' + 1 : ℝ) * (1 + x) ^ k' := by simp
  have hpow_zpow : (1 + x) ^ k' * (1 + x) ^ d ≤ (1 + x) ^ k := by
    rw [← zpow_natCast (1 + x) k', ← zpow_add₀ (by positivity), ← zpow_natCast (1 + x) k]
    exact zpow_le_zpow_right₀ (by linarith) hkk'
  have h1x_le := one_add_pow_le_two_pow_sum hx k
  calc (∑ j : Fin (k' + 1), x ^ j.val) * (C ^ 2 * (1 + x) ^ d)
      ≤ ((k' + 1 : ℝ) * (1 + x) ^ k') * (C ^ 2 * (1 + x) ^ d) := by gcongr
    _ = C ^ 2 * (k' + 1 : ℝ) * ((1 + x) ^ k' * (1 + x) ^ d) := by ring
    _ ≤ C ^ 2 * (k' + 1 : ℝ) * (1 + x) ^ k := by gcongr
    _ ≤ C ^ 2 * (k' + 1 : ℝ) * (2 ^ k * ∑ j : Fin (k + 1), x ^ j.val) := by gcongr
    _ = (C ^ 2 * ((k' + 1 : ℝ) * 2 ^ k)) * ∑ j : Fin (k + 1), x ^ j.val := by ring

private lemma integrable_sum_pow_mul_norm_wkpFourier1D_sq (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    Integrable (fun ξ : ℝ ↦
      (∑ j : Fin (k + 1), ((2 * Real.pi * ξ) ^ 2) ^ j.val) * ‖wkpFourier1D k u ξ‖ ^ 2) volume ∧
    ∫ ξ : ℝ, (∑ j : Fin (k + 1), ((2 * Real.pi * ξ) ^ 2) ^ j.val) * ‖wkpFourier1D k u ξ‖ ^ 2 =
      ‖u‖ ^ 2 := by
  have hint : ∀ j : Fin (k + 1), Integrable (fun ξ : ℝ ↦
      ((2 * Real.pi * ξ) ^ 2) ^ j.val * ‖wkpFourier1D k u ξ‖ ^ 2) volume := fun j ↦ by
    have hL2 := Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ
      (Complex.ofRealCLM.compLp (wkpIterDeriv1D j.val k (Nat.lt_succ_iff.mp j.isLt) u)))
    refine ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2).congr ?_
    filter_upwards [fourier_wkpIterDeriv1D_ae j.val k (Nat.lt_succ_iff.mp j.isLt) u] with ξ hξ
    rw [hξ, norm_mul, norm_pow, mul_pow, norm_two_pi_I_mul, ← pow_mul, mul_comm j.val 2,
      pow_mul, sq_abs]
  refine ⟨(integrable_finsetSum _ fun j _ ↦ hint j).congr
    (.of_forall fun _ ↦ (Finset.sum_mul ..).symm), ?_⟩
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ ↦ hint j, norm_sq_wkp_eq_sum_iterDeriv1D k u]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_sq_wkpIterDeriv1D_eq_integral j.val k (Nat.lt_succ_iff.mp j.isLt) u]
  exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [← pow_mul])

private lemma sq_norm_symbol_le_ae {m : ℝ → ℂ} {C : ℝ} {d : ℤ}
    (hm : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ C * (1 + (2 * Real.pi * ξ) ^ 2) ^ ((d : ℝ) / 2)) :
    ∀ᵐ ξ ∂volume, ‖m ξ‖ ^ 2 ≤ C ^ 2 * (1 + (2 * Real.pi * ξ) ^ 2) ^ d :=
  hm.mono fun ξ hξ ↦ (pow_le_pow_left₀ (norm_nonneg _) hξ 2).trans
    (by rw [mul_pow, rpow_half_sq_eq_zpow (by positivity)])

private theorem existsUnique_wkpFourierMultiplier_apply {k k' : ℕ} {d : ℤ}
    (hkk' : (k' : ℤ) + d ≤ (k : ℤ)) {m : ℝ → ℂ} (hm_meas : AEStronglyMeasurable m volume)
    (hm_sym : (fun ξ : ℝ ↦ m (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ star (m ξ)) {C : ℝ}
    (hm_bound : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ C * (1 + (2 * Real.pi * ξ) ^ 2) ^ ((d : ℝ) / 2))
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ∃! v : Wkp (volume : Measure ℝ) ⊤ 2 k',
      (wkpFourier1D k' v : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ m ξ * wkpFourier1D k u ξ := by
  have hu_int := (integrable_sum_pow_mul_norm_wkpFourier1D_sq k u).1
  have hm_sq_ae := sq_norm_symbol_le_ae hm_bound
  have hprod_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ m ξ * wkpFourier1D k u ξ) volume :=
    hm_meas.mul (Lp.aestronglyMeasurable _)
  have hprod_memLp : MemLp (fun ξ : ℝ ↦ m ξ * wkpFourier1D k u ξ) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hprod_meas]
    refine (hu_int.const_mul (C ^ 2 * ((k' + 1 : ℝ) * 2 ^ k))).mono' (hprod_meas.norm.pow 2)
      (hm_sq_ae.mono fun ξ hmsq ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have h1 : (1 : ℝ) ≤ ∑ j : Fin (k' + 1), ((2 * Real.pi * ξ) ^ 2) ^ j.val := by
      have h0 := Finset.single_le_sum
        (f := fun j : Fin (k' + 1) ↦ ((2 * Real.pi * ξ) ^ 2) ^ j.val)
        (fun _ _ ↦ pow_nonneg (sq_nonneg _) _) (Finset.mem_univ ⟨0, Nat.zero_lt_succ k'⟩)
      simpa only [pow_zero] using h0
    have hstep := (le_mul_of_one_le_left (by positivity : 0 ≤ C ^ 2 *
      (1 + (2 * Real.pi * ξ) ^ 2) ^ d) h1).trans
      (sum_pow_mul_zpow_le hkk' (C := C) (sq_nonneg (2 * Real.pi * ξ)))
    calc ‖m ξ‖ ^ 2 * ‖wkpFourier1D k u ξ‖ ^ 2
        ≤ (C ^ 2 * (1 + (2 * Real.pi * ξ) ^ 2) ^ d) * ‖wkpFourier1D k u ξ‖ ^ 2 := by gcongr
      _ ≤ ((C ^ 2 * ((k' + 1 : ℝ) * 2 ^ k)) *
            ∑ j : Fin (k + 1), ((2 * Real.pi * ξ) ^ 2) ^ j.val) * ‖wkpFourier1D k u ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
      _ = _ := by ring
  set g : Lp ℂ 2 (volume : Measure ℝ) := hprod_memLp.toLp _
  have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ m ξ * wkpFourier1D k u ξ := hprod_memLp.coeFn_toLp
  have hg_herm : (fun ξ : ℝ ↦ g (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ star (g ξ) := by
    filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hg_ae,
      hg_ae, hm_sym, fourier_ofReal_neg_ae (wkpValue1D k u)] with ξ h1 h2 h3 h4
    rw [show g (-ξ) = m (-ξ) * wkpFourier1D k u (-ξ) from h1, h2, h3, star_mul', wkpFourier1D_def]
    simpa [mul_comm] using congrArg (star (m ξ) * ·) h4
  set f : Lp ℝ 2 (volume : Measure ℝ) := Complex.reCLM.compLp ((Lp.fourierTransformₗᵢ ℝ ℂ).symm g)
  have hf_fourier : Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) = g := by
    rw [fourierInv_im_eq_zero_of_hermitian hg_herm, LinearIsometryEquiv.apply_symm_apply]
  have hf_weight : MemLp (fun ξ : ℝ ↦
      ((1 + (2 * Real.pi * ξ) ^ 2) ^ ((k' : ℝ) / 2) : ℝ) •
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ)) 2 volume := by
    rw [hf_fourier]
    have hwm : AEStronglyMeasurable (fun ξ : ℝ ↦
        ((1 + (2 * Real.pi * ξ) ^ 2) ^ ((k' : ℝ) / 2) : ℝ) • g ξ) volume :=
      ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).aestronglyMeasurable
        ).smul (Lp.aestronglyMeasurable _)
    rw [memLp_two_iff_integrable_sq_norm hwm]
    refine (hu_int.const_mul (C ^ 2 * 2 ^ k)).mono' (hwm.norm.pow 2) ?_
    filter_upwards [hg_ae, hm_sq_ae] with ξ hξ hmsq
    have hlhs : ‖((1 + (2 * Real.pi * ξ) ^ 2) ^ ((k' : ℝ) / 2) : ℝ) • g ξ‖ ^ 2 =
        (1 + (2 * Real.pi * ξ) ^ 2) ^ k' * (‖m ξ‖ ^ 2 * ‖wkpFourier1D k u ξ‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show (k' : ℝ) / 2 * (2 : ℕ) = (k' : ℝ) by push_cast; ring, Real.rpow_natCast, hξ, norm_mul,
        mul_pow ‖m ξ‖]
    rw [Real.norm_of_nonneg (sq_nonneg _), hlhs]
    have hpow_zpow : (1 + (2 * Real.pi * ξ) ^ 2) ^ k' * (1 + (2 * Real.pi * ξ) ^ 2) ^ d ≤
        (1 + (2 * Real.pi * ξ) ^ 2) ^ k := by
      rw [← zpow_natCast _ k', ← zpow_add₀ (by positivity), ← zpow_natCast _ k]
      exact zpow_le_zpow_right₀ (by linarith [sq_nonneg (2 * Real.pi * ξ)]) hkk'
    have h1x_le := one_add_pow_le_two_pow_sum (sq_nonneg (2 * Real.pi * ξ)) k
    calc (1 + (2 * Real.pi * ξ) ^ 2) ^ k' * (‖m ξ‖ ^ 2 * ‖wkpFourier1D k u ξ‖ ^ 2)
        ≤ (1 + (2 * Real.pi * ξ) ^ 2) ^ k' *
            ((C ^ 2 * (1 + (2 * Real.pi * ξ) ^ 2) ^ d) * ‖wkpFourier1D k u ξ‖ ^ 2) := by gcongr
      _ = C ^ 2 * ((1 + (2 * Real.pi * ξ) ^ 2) ^ k' * (1 + (2 * Real.pi * ξ) ^ 2) ^ d) *
            ‖wkpFourier1D k u ξ‖ ^ 2 := by ring
      _ ≤ C ^ 2 * (1 + (2 * Real.pi * ξ) ^ 2) ^ k * ‖wkpFourier1D k u ξ‖ ^ 2 := by gcongr
      _ ≤ C ^ 2 * (2 ^ k * ∑ j : Fin (k + 1), ((2 * Real.pi * ξ) ^ 2) ^ j.val) *
            ‖wkpFourier1D k u ξ‖ ^ 2 := by gcongr
      _ = C ^ 2 * 2 ^ k * ((∑ j : Fin (k + 1), ((2 * Real.pi * ξ) ^ 2) ^ j.val) *
            ‖wkpFourier1D k u ξ‖ ^ 2) := by ring
  obtain ⟨v, hv, hv_uniq⟩ := existsUnique_wkp_of_memLp_fourier_weight k' f hf_weight
  refine ⟨v, ?_, fun w hw ↦ hv_uniq w ?_⟩
  · change (wkpFourier1D k' v : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ m ξ * wkpFourier1D k u ξ
    rw [wkpFourier1D_def, hv, hf_fourier]; exact hg_ae
  · have hw' : (Lp.fourierTransformₗᵢ ℝ ℂ
        (Complex.ofRealCLM.compLp (wkpValue1D k' w)) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ m ξ * wkpFourier1D k u ξ := by
      simpa only [wkpFourier1D_def] using hw
    have hcomp := (Lp.fourierTransformₗᵢ ℝ ℂ).injective
      (a₁ := Complex.ofRealCLM.compLp (wkpValue1D k' w)) (a₂ := Complex.ofRealCLM.compLp f)
      (by rw [hf_fourier]; exact Lp.ext (hw'.trans hg_ae.symm))
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (wkpValue1D k' w),
      Complex.ofRealCLM.coeFn_compLp f,
      EventuallyEq.of_eq (congrArg (fun z : Lp ℂ 2 volume ↦ (z : ℝ → ℂ)) hcomp)] with x h1 h2 h3
    exact Complex.ofReal_injective (by simpa [h1, h2] using h3)

private def wkpFourierMultiplierFun {k k' : ℕ} {d : ℤ} (hkk' : (k' : ℤ) + d ≤ (k : ℤ))
    {m : ℝ → ℂ} (hm_meas : AEStronglyMeasurable m volume)
    (hm_sym : (fun ξ : ℝ ↦ m (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ star (m ξ)) {C : ℝ}
    (hm_bound : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ C * (1 + (2 * Real.pi * ξ) ^ 2) ^ ((d : ℝ) / 2))
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) : Wkp (volume : Measure ℝ) ⊤ 2 k' :=
  (existsUnique_wkpFourierMultiplier_apply hkk' hm_meas hm_sym hm_bound u).exists.choose

private lemma wkpFourier1D_wkpFourierMultiplierFun_ae {k k' : ℕ} {d : ℤ}
    (hkk' : (k' : ℤ) + d ≤ (k : ℤ)) {m : ℝ → ℂ} (hm_meas : AEStronglyMeasurable m volume)
    (hm_sym : (fun ξ : ℝ ↦ m (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ star (m ξ)) {C : ℝ}
    (hm_bound : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ C * (1 + (2 * Real.pi * ξ) ^ 2) ^ ((d : ℝ) / 2))
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    (wkpFourier1D k' (wkpFourierMultiplierFun hkk' hm_meas hm_sym hm_bound u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * wkpFourier1D k u ξ :=
  (existsUnique_wkpFourierMultiplier_apply hkk' hm_meas hm_sym hm_bound u).exists.choose_spec

private def wkpFourierMultiplierLinear {k k' : ℕ} {d : ℤ} (hkk' : (k' : ℤ) + d ≤ (k : ℤ))
    {m : ℝ → ℂ} (hm_meas : AEStronglyMeasurable m volume)
    (hm_sym : (fun ξ : ℝ ↦ m (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ star (m ξ)) {C : ℝ}
    (hm_bound : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ C * (1 + (2 * Real.pi * ξ) ^ 2) ^ ((d : ℝ) / 2)) :
    Wkp (volume : Measure ℝ) ⊤ 2 k →ₗ[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k' where
  toFun := wkpFourierMultiplierFun hkk' hm_meas hm_sym hm_bound
  map_add' u v := ((existsUnique_wkpFourierMultiplier_apply hkk' hm_meas hm_sym hm_bound (u + v)
    ).unique (by
      rw [map_add, map_add]
      filter_upwards [Lp.coeFn_add (wkpFourier1D k' _) (wkpFourier1D k' _),
        Lp.coeFn_add (wkpFourier1D k u) (wkpFourier1D k v),
        wkpFourier1D_wkpFourierMultiplierFun_ae hkk' hm_meas hm_sym hm_bound u,
        wkpFourier1D_wkpFourierMultiplierFun_ae hkk' hm_meas hm_sym hm_bound v] with ξ h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, mul_add])
    (wkpFourier1D_wkpFourierMultiplierFun_ae hkk' hm_meas hm_sym hm_bound (u + v))).symm
  map_smul' c u := ((existsUnique_wkpFourierMultiplier_apply hkk' hm_meas hm_sym hm_bound (c • u)
    ).unique (by
      change (wkpFourier1D k' (c • wkpFourierMultiplierFun hkk' hm_meas hm_sym hm_bound u) : ℝ → ℂ)
        =ᵐ[volume] _
      rw [map_smul, map_smul]
      filter_upwards [Lp.coeFn_smul c (wkpFourier1D k' _), Lp.coeFn_smul c (wkpFourier1D k u),
        wkpFourier1D_wkpFourierMultiplierFun_ae hkk' hm_meas hm_sym hm_bound u] with ξ h1 h2 h3
      rw [h1, Pi.smul_apply, h2, Pi.smul_apply, h3, Complex.real_smul, Complex.real_smul]; ring)
    (wkpFourier1D_wkpFourierMultiplierFun_ae hkk' hm_meas hm_sym hm_bound (c • u))).symm

private lemma norm_wkpFourierMultiplierFun_le {k k' : ℕ} {d : ℤ} (hkk' : (k' : ℤ) + d ≤ (k : ℤ))
    {m : ℝ → ℂ} (hm_meas : AEStronglyMeasurable m volume)
    (hm_sym : (fun ξ : ℝ ↦ m (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ star (m ξ)) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ C * (1 + (2 * Real.pi * ξ) ^ 2) ^ ((d : ℝ) / 2))
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖wkpFourierMultiplierFun hkk' hm_meas hm_sym hm_bound u‖ ≤
      C * Real.sqrt ((k' + 1 : ℝ) * 2 ^ k) * ‖u‖ := by
  set v := wkpFourierMultiplierFun hkk' hm_meas hm_sym hm_bound u
  have hv := integrable_sum_pow_mul_norm_wkpFourier1D_sq k' v
  have hu := integrable_sum_pow_mul_norm_wkpFourier1D_sq k u
  have hsq : ‖v‖ ^ 2 ≤ (C * Real.sqrt ((k' + 1 : ℝ) * 2 ^ k) * ‖u‖) ^ 2 := by
    rw [← hv.2, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← hu.2, ← integral_const_mul]
    refine integral_mono_ae hv.1 (hu.1.const_mul _) ?_
    filter_upwards [wkpFourier1D_wkpFourierMultiplierFun_ae hkk' hm_meas hm_sym hm_bound u,
      sq_norm_symbol_le_ae hm_bound] with ξ hξ hmsq
    have hvn : ‖wkpFourier1D k' v ξ‖ ^ 2 = ‖m ξ‖ ^ 2 * ‖wkpFourier1D k u ξ‖ ^ 2 := by
      rw [hξ, norm_mul, mul_pow]
    rw [hvn]
    have hle := sum_pow_mul_zpow_le hkk' (C := C) (sq_nonneg (2 * Real.pi * ξ))
    calc (∑ j : Fin (k' + 1), ((2 * Real.pi * ξ) ^ 2) ^ j.val) *
            (‖m ξ‖ ^ 2 * ‖wkpFourier1D k u ξ‖ ^ 2)
        ≤ (∑ j : Fin (k' + 1), ((2 * Real.pi * ξ) ^ 2) ^ j.val) *
            ((C ^ 2 * (1 + (2 * Real.pi * ξ) ^ 2) ^ d) * ‖wkpFourier1D k u ξ‖ ^ 2) := by gcongr
      _ = ((∑ j : Fin (k' + 1), ((2 * Real.pi * ξ) ^ 2) ^ j.val) *
            (C ^ 2 * (1 + (2 * Real.pi * ξ) ^ 2) ^ d)) * ‖wkpFourier1D k u ξ‖ ^ 2 := by ring
      _ ≤ ((C ^ 2 * ((k' + 1 : ℝ) * 2 ^ k)) *
            ∑ j : Fin (k + 1), ((2 * Real.pi * ξ) ^ 2) ^ j.val) * ‖wkpFourier1D k u ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = C ^ 2 * ((k' + 1 : ℝ) * 2 ^ k) *
            ((∑ j : Fin (k + 1), ((2 * Real.pi * ξ) ^ 2) ^ j.val) * ‖wkpFourier1D k u ξ‖ ^ 2) := by
          ring
  nlinarith [norm_nonneg v, show 0 ≤ C * Real.sqrt ((k' + 1 : ℝ) * 2 ^ k) * ‖u‖ by positivity]

/-- **Hermitian-symmetric Fourier multiplier constructor on `W^{k,2}(ℝ)`**: given a measurable
Hermitian-symmetric symbol `m : ℝ → ℂ` with `‖m ξ‖ ≤ C (1 + (2πξ)²)^{d/2}` a.e. and
`k' + d ≤ k`, builds the bounded real-linear operator `W^{k,2}(ℝ) →L[ℝ] W^{k',2}(ℝ)` satisfying
`𝓕(T u)(ξ) = m(ξ) 𝓕u(ξ)` almost everywhere and `‖T‖ ≤ C * √((k' + 1) * 2^k)`. -/
def wkpFourierMultiplier {k k' : ℕ} {d : ℤ} (hkk' : (k' : ℤ) + d ≤ (k : ℤ))
    {m : ℝ → ℂ} (hm_meas : AEStronglyMeasurable m volume)
    (hm_sym : (fun ξ : ℝ ↦ m (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ star (m ξ))
    {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ C * (1 + (2 * Real.pi * ξ) ^ 2) ^ ((d : ℝ) / 2)) :
    Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k' :=
  (wkpFourierMultiplierLinear hkk' hm_meas hm_sym hm_bound).mkContinuous
    (C * Real.sqrt ((k' + 1 : ℝ) * 2 ^ k))
    (norm_wkpFourierMultiplierFun_le hkk' hm_meas hm_sym hC hm_bound)

/-- Fourier characterization of `TauCeti.wkpFourierMultiplier`:
`𝓕(T_m u)(ξ) = m(ξ) 𝓕u(ξ)` almost everywhere. -/
theorem wkpFourier1D_wkpFourierMultiplier_ae {k k' : ℕ} {d : ℤ}
    (hkk' : (k' : ℤ) + d ≤ (k : ℤ)) {m : ℝ → ℂ} (hm_meas : AEStronglyMeasurable m volume)
    (hm_sym : (fun ξ : ℝ ↦ m (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ star (m ξ))
    {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ C * (1 + (2 * Real.pi * ξ) ^ 2) ^ ((d : ℝ) / 2))
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    (wkpFourier1D k' (wkpFourierMultiplier hkk' hm_meas hm_sym hC hm_bound u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * wkpFourier1D k u ξ :=
  wkpFourier1D_wkpFourierMultiplierFun_ae hkk' hm_meas hm_sym hm_bound u

/-- Explicit operator-norm bound for `TauCeti.wkpFourierMultiplier`. -/
theorem opNorm_wkpFourierMultiplier_le {k k' : ℕ} {d : ℤ}
    (hkk' : (k' : ℤ) + d ≤ (k : ℤ)) {m : ℝ → ℂ} (hm_meas : AEStronglyMeasurable m volume)
    (hm_sym : (fun ξ : ℝ ↦ m (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ star (m ξ))
    {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ C * (1 + (2 * Real.pi * ξ) ^ 2) ^ ((d : ℝ) / 2)) :
    ‖wkpFourierMultiplier hkk' hm_meas hm_sym hC hm_bound‖ ≤
      C * Real.sqrt ((k' + 1 : ℝ) * 2 ^ k) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-! ### 4. Sharp 1D Gagliardo–Nirenberg Interpolation and Higher-Order Chains -/

private lemma wkpEval1D_sq_sub_eq_of_le (u : Wkp (volume : Measure ℝ) ⊤ 2 1) {a b : ℝ}
    (hab : a ≤ b) :
    wkpEval1D 1 le_rfl u b ^ 2 - wkpEval1D 1 le_rfl u a ^ 2 =
      2 * ∫ r in a..b, wkpEval1D 1 le_rfl u r * wkpIterDeriv1D 1 1 le_rfl u r := by
  have hline : HasWeakLineDerivOn (volume : Measure ℝ) ⟨Set.Ioo (a - 1) (b + 1), isOpen_Ioo⟩
      (wkpValue1D 1 u) (wkpIterDeriv1D 1 1 le_rfl u) 1 := by
    rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]
    exact (hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D 0 u).mono
      (Ω' := ⟨Set.Ioo (a - 1) (b + 1), isOpen_Ioo⟩) le_top
  have hgi : IntegrableOn (wkpIterDeriv1D 1 1 le_rfl u : ℝ → ℝ) (Set.Ioo (a - 1) (b + 1)) volume :=
    (((Lp.memLp _).locallyIntegrable (by norm_num)).integrableOn_isCompact
      isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hsub : Set.uIcc a b ⊆ Set.uIcc (a - 1) (b + 1) := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have hsub_oc : Set.uIoc a b ⊆ Set.uIoc (a - 1) (b + 1) := by
    rw [Set.uIoc_of_le hab, Set.uIoc_of_le (by linarith)]
    exact Set.Ioc_subset_Ioc (by linarith) (by linarith)
  have hac := (hline.absolutelyContinuousOnInterval hgi
    (wkpEval1D 1 le_rfl u).continuous.continuousOn
    (ae_restrict_of_ae (wkpValue1D_ae_eq_wkpEval1D 1 le_rfl u)) (by linarith)).mono hsub
  have hae := (hline.ae_hasDerivAt (wkpEval1D 1 le_rfl u).continuous.continuousOn
    (ae_restrict_of_ae (wkpValue1D_ae_eq_wkpEval1D 1 le_rfl u)) (by linarith)).mono
    fun t ht hm ↦ ht (hsub_oc hm)
  have hibp := hac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hac hae hae
  rw [intervalIntegral.integral_congr (a := a) (b := b) fun t _ ↦ mul_comm
    (wkpIterDeriv1D 1 1 le_rfl u t) ((wkpEval1D 1 le_rfl u).toContinuousMap t)] at hibp
  change (wkpEval1D 1 le_rfl u).toContinuousMap b ^ 2 -
      (wkpEval1D 1 le_rfl u).toContinuousMap a ^ 2 =
    2 * ∫ r in a..b, (wkpEval1D 1 le_rfl u).toContinuousMap r * wkpIterDeriv1D 1 1 le_rfl u r
  linarith

/-- **Sharp 1D Agmon / Gagliardo–Nirenberg inequality**: for `u ∈ W^{1,2}(ℝ)` and `x ∈ ℝ`,
`|u(x)|² ≤ ‖u‖_{L²} ‖u'‖_{L²}`. -/
theorem abs_wkpEval1D_sq_le_mul (u : Wkp (volume : Measure ℝ) ⊤ 2 1) (x : ℝ) :
    |wkpEval1D 1 le_rfl u x| ^ 2 ≤ ‖wkpValue1D 1 u‖ * ‖wkpIterDeriv1D 1 1 le_rfl u‖ := by
  set f : ℝ → ℝ := fun r ↦ wkpEval1D 1 le_rfl u r
  set g : ℝ → ℝ := fun r ↦ wkpIterDeriv1D 1 1 le_rfl u r
  have hfg_int : Integrable (fun r ↦ f r * g r) volume :=
    ((Lp.memLp (wkpValue1D 1 u)).ae_eq (wkpValue1D_ae_eq_wkpEval1D 1 le_rfl u)).integrable_mul
      (Lp.memLp (wkpIterDeriv1D 1 1 le_rfl u))
  have hftc : ∀ a b : ℝ, f b ^ 2 - f a ^ 2 = 2 * ∫ r in a..b, f r * g r := fun a b ↦ by
    rcases le_or_gt a b with hab | hba
    · exact wkpEval1D_sq_sub_eq_of_le u hab
    · rw [intervalIntegral.integral_symm b a]; linarith [wkpEval1D_sq_sub_eq_of_le u hba.le]
  have hzero_bot : Tendsto (fun a : ℝ ↦ f a ^ 2) atBot (𝓝 0) := by
    simpa using ((wkpEval1D 1 le_rfl u).zero_at_infty'.comp
      (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)).pow 2
  have hzero_top : Tendsto (fun b : ℝ ↦ f b ^ 2) atTop (𝓝 0) := by
    simpa using ((wkpEval1D 1 le_rfl u).zero_at_infty'.comp
      (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)).pow 2
  have hleft : f x ^ 2 = 2 * ∫ r in Set.Iic x, f r * g r :=
    tendsto_nhds_unique ((by simpa using tendsto_const_nhds.sub hzero_bot :
        Tendsto (fun a : ℝ ↦ f x ^ 2 - f a ^ 2) atBot (𝓝 (f x ^ 2))).congr fun a ↦ hftc a x)
      ((MeasureTheory.intervalIntegral_tendsto_integral_Iic x hfg_int.integrableOn
        tendsto_id).const_mul 2)
  have hright : -(f x ^ 2) = 2 * ∫ r in Set.Ioi x, f r * g r :=
    tendsto_nhds_unique ((by simpa using hzero_top.sub tendsto_const_nhds :
        Tendsto (fun b : ℝ ↦ f b ^ 2 - f x ^ 2) atTop (𝓝 (-(f x ^ 2)))).congr fun b ↦ hftc x b)
      ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi x hfg_int.integrableOn
        tendsto_id).const_mul 2)
  have h1 : |f x| ^ 2 ≤ 2 * ∫ r in Set.Iic x, |f r * g r| := by
    have hni := norm_integral_le_integral_norm (f := fun r ↦ f r * g r)
      (μ := volume.restrict (Set.Iic x))
    simp only [Real.norm_eq_abs] at hni; rw [sq_abs, hleft]
    linarith [le_abs_self (∫ r in Set.Iic x, f r * g r)]
  have h2 : |f x| ^ 2 ≤ 2 * ∫ r in Set.Ioi x, |f r * g r| := by
    have hni := norm_integral_le_integral_norm (f := fun r ↦ f r * g r)
      (μ := volume.restrict (Set.Ioi x))
    simp only [Real.norm_eq_abs] at hni; rw [sq_abs]
    linarith [neg_le_abs (∫ r in Set.Ioi x, f r * g r)]
  have hadd : (∫ r in Set.Iic x, |f r * g r|) + (∫ r in Set.Ioi x, |f r * g r|) =
      ∫ r : ℝ, |f r * g r| := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hfg_int.abs.integrableOn hfg_int.abs.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hnorm_abs (z : Lp ℝ 2 (volume : Measure ℝ)) : ‖(Lp.memLp z).abs.toLp _‖ = ‖z‖ := by
    have hsq : ‖(Lp.memLp z).abs.toLp _‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae ((Lp.memLp z).abs.coeFn_toLp.mono fun r hr ↦ by simp [hr])
    nlinarith [norm_nonneg ((Lp.memLp z).abs.toLp _), norm_nonneg z]
  have hL2u := (Lp.memLp (wkpValue1D 1 u)).abs
  have hL2g := (Lp.memLp (wkpIterDeriv1D 1 1 le_rfl u)).abs
  have hCS : ∫ r : ℝ, |f r * g r| ≤ ‖wkpValue1D 1 u‖ * ‖wkpIterDeriv1D 1 1 le_rfl u‖ := by
    have heq : ∫ r : ℝ, |f r * g r| = ⟪hL2u.toLp _, hL2g.toLp _⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [wkpValue1D_ae_eq_wkpEval1D 1 le_rfl u, hL2u.coeFn_toLp, hL2g.coeFn_toLp]
        with r hr hru hrg
      dsimp only [f, g]
      rw [abs_mul, ← hr, hru, hrg, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
    calc ∫ r : ℝ, |f r * g r| ≤ |⟪hL2u.toLp _, hL2g.toLp _⟫_ℝ| := heq ▸ le_abs_self _
      _ ≤ ‖hL2u.toLp _‖ * ‖hL2g.toLp _‖ := abs_real_inner_le_norm _ _
      _ = ‖wkpValue1D 1 u‖ * ‖wkpIterDeriv1D 1 1 le_rfl u‖ := by rw [hnorm_abs, hnorm_abs]
  linarith

/-- Sharp `L^∞` Gagliardo–Nirenberg bound on `W^{1,2}(ℝ)`:
`‖u‖_{L^∞} ≤ ‖u‖_{L²}^{1/2} ‖u'‖_{L²}^{1/2}`. -/
theorem norm_wkpEval1D_le_rpow_half (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    ‖wkpEval1D 1 le_rfl u‖ ≤
      ‖wkpValue1D 1 u‖ ^ ((1 : ℝ) / 2) * ‖wkpIterDeriv1D 1 1 le_rfl u‖ ^ ((1 : ℝ) / 2) := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
  have hrhs : (‖wkpValue1D 1 u‖ ^ ((1 : ℝ) / 2) *
      ‖wkpIterDeriv1D 1 1 le_rfl u‖ ^ ((1 : ℝ) / 2)) ^ 2 =
      ‖wkpValue1D 1 u‖ * ‖wkpIterDeriv1D 1 1 le_rfl u‖ := by
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hpt : ‖(wkpEval1D 1 le_rfl u).toBCF x‖ ^ 2 ≤
      (‖wkpValue1D 1 u‖ ^ ((1 : ℝ) / 2) * ‖wkpIterDeriv1D 1 1 le_rfl u‖ ^ ((1 : ℝ) / 2)) ^ 2 := by
    rw [hrhs]; simpa [Real.norm_eq_abs] using abs_wkpEval1D_sq_le_mul u x
  nlinarith [norm_nonneg ((wkpEval1D 1 le_rfl u).toBCF x),
    mul_nonneg (Real.rpow_nonneg (norm_nonneg (wkpValue1D 1 u)) ((1 : ℝ) / 2))
      (Real.rpow_nonneg (norm_nonneg (wkpIterDeriv1D 1 1 le_rfl u)) ((1 : ℝ) / 2))]

/-- Standard `√2` Gagliardo–Nirenberg bound on `W^{1,2}(ℝ)`:
`‖u‖_{L^∞} ≤ √2 ‖u‖_{L²}^{1/2} ‖u'‖_{L²}^{1/2}`. -/
theorem norm_wkpEval1D_le_sqrt_two_mul (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    ‖wkpEval1D 1 le_rfl u‖ ≤
      Real.sqrt 2 * ‖wkpValue1D 1 u‖ ^ ((1 : ℝ) / 2) *
        ‖wkpIterDeriv1D 1 1 le_rfl u‖ ^ ((1 : ℝ) / 2) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rw [mul_assoc]
  exact (norm_wkpEval1D_le_rpow_half u).trans (le_mul_of_one_le_left (by positivity) h1)

/-- Uniform bound by the full `W^{1,2}(ℝ)` norm: `‖u‖_{L^∞} ≤ ‖u‖_{W^{1,2}}`. -/
theorem norm_wkpEval1D_le_norm (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    ‖wkpEval1D 1 le_rfl u‖ ≤ ‖u‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg u)).2 fun x ↦ ?_
  have hsq : ‖(wkpEval1D 1 le_rfl u).toBCF x‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 := abs_wkpEval1D_sq_le_mul u x; have h2 := norm_sq_wkp1_eq u
    change |wkpEval1D 1 le_rfl u x| ^ 2 ≤ ‖u‖ ^ 2
    nlinarith [sq_nonneg (‖wkpValue1D 1 u‖ - ‖wkpIterDeriv1D 1 1 le_rfl u‖)]
  nlinarith [norm_nonneg ((wkpEval1D 1 le_rfl u).toBCF x), norm_nonneg u]

/-- **First-derivative Fourier interpolation on `W^{2,2}(ℝ)`**:
`‖u'‖_{L²}² ≤ ‖u‖_{L²} ‖u''‖_{L²}`. -/
theorem norm_wkpIterDeriv1D_one_sq_le (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ‖wkpIterDeriv1D 1 2 (by omega) u‖ ^ 2 ≤
      ‖wkpValue1D 2 u‖ * ‖wkpIterDeriv1D 2 2 le_rfl u‖ := by
  set a : ℝ → ℝ := fun ξ ↦ ‖wkpFourier1D 2 u ξ‖
  set b : ℝ → ℝ := fun ξ ↦ (2 * Real.pi * ξ) ^ 2 * ‖wkpFourier1D 2 u ξ‖
  have ha_mem : MemLp a 2 volume := (Lp.memLp (wkpFourier1D 2 u)).norm
  have hb_mem : MemLp b 2 volume := by
    refine (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ
      (Complex.ofRealCLM.compLp (wkpIterDeriv1D 2 2 le_rfl u)))).norm.ae_eq ?_
    filter_upwards [fourier_wkpIterDeriv1D_ae 2 2 le_rfl u] with ξ hξ
    rw [hξ, norm_mul, norm_pow, norm_two_pi_I_mul, sq_abs]
  have hna : ‖ha_mem.toLp a‖ = ‖wkpValue1D 2 u‖ := by
    have hsq : ‖ha_mem.toLp a‖ ^ 2 = ‖wkpValue1D 2 u‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← norm_wkpFourier1D 2 u,
        ← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (ha_mem.coeFn_toLp.mono fun ξ hξ ↦ by simp [hξ, a])
    nlinarith [norm_nonneg (ha_mem.toLp a), norm_nonneg (wkpValue1D 2 u)]
  have hnb : ‖hb_mem.toLp b‖ = ‖wkpIterDeriv1D 2 2 le_rfl u‖ := by
    have hsq : ‖hb_mem.toLp b‖ ^ 2 = ‖wkpIterDeriv1D 2 2 le_rfl u‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, norm_sq_wkpIterDeriv1D_eq_integral 2 2 le_rfl u]
      exact integral_congr_ae (hb_mem.coeFn_toLp.mono fun ξ hξ ↦ by
        dsimp only; rw [hξ, Real.norm_of_nonneg (by positivity)]; dsimp only [b]; ring)
    nlinarith [norm_nonneg (hb_mem.toLp b), norm_nonneg (wkpIterDeriv1D 2 2 le_rfl u)]
  have hinner_eq : ⟪ha_mem.toLp a, hb_mem.toLp b⟫_ℝ = ‖wkpIterDeriv1D 1 2 (by omega) u‖ ^ 2 := by
    rw [L2.inner_def, norm_sq_wkpIterDeriv1D_eq_integral 1 2 (by omega) u]
    refine integral_congr_ae ?_
    filter_upwards [ha_mem.coeFn_toLp, hb_mem.coeFn_toLp] with ξ hξa hξb
    rw [hξa, hξb, RCLike.inner_apply, conj_trivial]; dsimp only [a, b]; ring
  calc ‖wkpIterDeriv1D 1 2 (by omega) u‖ ^ 2
      = ⟪ha_mem.toLp a, hb_mem.toLp b⟫_ℝ := hinner_eq.symm
    _ ≤ |⟪ha_mem.toLp a, hb_mem.toLp b⟫_ℝ| := le_abs_self _
    _ ≤ ‖ha_mem.toLp a‖ * ‖hb_mem.toLp b‖ := abs_real_inner_le_norm _ _
    _ = ‖wkpValue1D 2 u‖ * ‖wkpIterDeriv1D 2 2 le_rfl u‖ := by rw [hna, hnb]

private lemma rpow_interp_step {p : ℝ} (hp : 0 ≤ p) (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ‖wkpIterDeriv1D 1 2 (by omega) u‖ ^ (2 * p) ≤
      ‖wkpValue1D 2 u‖ ^ p * ‖wkpIterDeriv1D 2 2 le_rfl u‖ ^ p := by
  have h := Real.rpow_le_rpow (sq_nonneg _) (norm_wkpIterDeriv1D_one_sq_le u) hp
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at h
  simpa [Nat.cast_ofNat] using h

/-- **One-dimensional `W^{2,2}` Gagliardo–Nirenberg interpolation inequality**:
for `u ∈ W^{2,2}(ℝ)`,
`‖u‖_{L^∞} ≤ √2 ‖u‖_{L²}^{3/4} ‖∂_x² u‖_{L²}^{1/4}`. -/
theorem norm_wkpEval1D_wkp2_le (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ‖wkpEval1D 2 (by omega) u‖ ≤
      Real.sqrt 2 * ‖wkpValue1D 2 u‖ ^ ((3 : ℝ) / 4) *
        ‖wkpIterDeriv1D 2 2 le_rfl u‖ ^ ((1 : ℝ) / 4) := by
  have h1 := norm_wkpEval1D_le_sqrt_two_mul (Wkp.lowerOrder 1 u)
  rw [wkpEval1D_lowerOrder, wkpValue1D_lowerOrder, wkpIterDeriv1D_lowerOrder 1 1 le_rfl u] at h1
  have h2 : ‖wkpIterDeriv1D 1 2 (by omega) u‖ ^ ((1 : ℝ) / 2) ≤
      ‖wkpValue1D 2 u‖ ^ ((1 : ℝ) / 4) * ‖wkpIterDeriv1D 2 2 le_rfl u‖ ^ ((1 : ℝ) / 4) := by
    have h := rpow_interp_step (by norm_num : (0 : ℝ) ≤ 1 / 4) u
    rw [show (2 : ℝ) * ((1 : ℝ) / 4) = 1 / 2 by norm_num] at h
    exact h
  calc ‖wkpEval1D 2 (by omega) u‖
      ≤ Real.sqrt 2 * ‖wkpValue1D 2 u‖ ^ ((1 : ℝ) / 2) *
          (‖wkpValue1D 2 u‖ ^ ((1 : ℝ) / 4) * ‖wkpIterDeriv1D 2 2 le_rfl u‖ ^ ((1 : ℝ) / 4)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = Real.sqrt 2 * (‖wkpValue1D 2 u‖ ^ ((1 : ℝ) / 2) * ‖wkpValue1D 2 u‖ ^ ((1 : ℝ) / 4)) *
          ‖wkpIterDeriv1D 2 2 le_rfl u‖ ^ ((1 : ℝ) / 4) := by ring
    _ = Real.sqrt 2 * ‖wkpValue1D 2 u‖ ^ ((3 : ℝ) / 4) *
          ‖wkpIterDeriv1D 2 2 le_rfl u‖ ^ ((1 : ℝ) / 4) := by
        congr 2; rcases eq_or_lt_of_le (norm_nonneg (wkpValue1D 2 u)) with h0 | hpos
        · rw [← h0]; norm_num
        · rw [← Real.rpow_add hpos]; norm_num

/-- **One-dimensional `W^{3,2}` Gagliardo–Nirenberg interpolation inequality**:
for `u ∈ W^{3,2}(ℝ)`,
`‖u‖_{L^∞} ≤ √2 ‖u‖_{L²}^{3/4} ‖∂_x u‖_{L²}^{1/8} ‖∂_x³ u‖_{L²}^{1/8}`. -/
theorem norm_wkpEval1D_wkp3_le (u : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    ‖wkpEval1D 3 (by omega) u‖ ≤
      Real.sqrt 2 * ‖wkpValue1D 3 u‖ ^ ((3 : ℝ) / 4) *
        ‖wkpIterDeriv1D 1 3 (by omega) u‖ ^ ((1 : ℝ) / 8) *
        ‖wkpIterDeriv1D 3 3 le_rfl u‖ ^ ((1 : ℝ) / 8) := by
  have h2 := norm_wkpEval1D_wkp2_le (Wkp.lowerOrder 2 u)
  rw [wkpEval1D_lowerOrder, wkpValue1D_lowerOrder, wkpIterDeriv1D_lowerOrder 2 2 le_rfl u] at h2
  have h3 : ‖wkpIterDeriv1D 2 3 (by omega) u‖ ^ ((1 : ℝ) / 4) ≤
      ‖wkpIterDeriv1D 1 3 (by omega) u‖ ^ ((1 : ℝ) / 8) *
        ‖wkpIterDeriv1D 3 3 le_rfl u‖ ^ ((1 : ℝ) / 8) := by
    have h := rpow_interp_step (by norm_num : (0 : ℝ) ≤ 1 / 8) (wkpDeriv1D 2 u)
    rw [show (2 : ℝ) * ((1 : ℝ) / 8) = 1 / 4 by norm_num,
      show wkpValue1D 2 (wkpDeriv1D 2 u) = wkpIterDeriv1D 1 3 (by omega) u by
        rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]] at h
    exact h
  exact (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))).trans_eq (by ring)

/-- **One-dimensional `W^{4,2}` Gagliardo–Nirenberg interpolation inequality**:
for `u ∈ W^{4,2}(ℝ)`,
`‖u‖_{L^∞} ≤ √2 ‖u‖_{L²}^{3/4} ‖∂_x u‖_{L²}^{1/8} ‖∂_x² u‖_{L²}^{1/16} ‖∂_x⁴ u‖_{L²}^{1/16}`. -/
theorem norm_wkpEval1D_wkp4_le (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    ‖wkpEval1D 4 (by omega) u‖ ≤
      Real.sqrt 2 * ‖wkpValue1D 4 u‖ ^ ((3 : ℝ) / 4) *
        ‖wkpIterDeriv1D 1 4 (by omega) u‖ ^ ((1 : ℝ) / 8) *
        ‖wkpIterDeriv1D 2 4 (by omega) u‖ ^ ((1 : ℝ) / 16) *
        ‖wkpIterDeriv1D 4 4 le_rfl u‖ ^ ((1 : ℝ) / 16) := by
  have h3 := norm_wkpEval1D_wkp3_le (Wkp.lowerOrder 3 u)
  rw [wkpEval1D_lowerOrder, wkpValue1D_lowerOrder, wkpIterDeriv1D_lowerOrder 1 3 (by omega) u,
    wkpIterDeriv1D_lowerOrder 3 3 le_rfl u] at h3
  have h4 : ‖wkpIterDeriv1D 3 4 (by omega) u‖ ^ ((1 : ℝ) / 8) ≤
      ‖wkpIterDeriv1D 2 4 (by omega) u‖ ^ ((1 : ℝ) / 16) *
        ‖wkpIterDeriv1D 4 4 le_rfl u‖ ^ ((1 : ℝ) / 16) := by
    have h := rpow_interp_step (by norm_num : (0 : ℝ) ≤ 1 / 16) (wkpDeriv1D 2 (wkpDeriv1D 3 u))
    rw [show (2 : ℝ) * ((1 : ℝ) / 16) = 1 / 8 by norm_num,
      show wkpValue1D 2 (wkpDeriv1D 2 (wkpDeriv1D 3 u)) = wkpIterDeriv1D 2 4 (by omega) u by
        rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]] at h
    exact h
  exact (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))).trans_eq (by ring)

end TauCeti
