module

public import PaperLib.Analysis.FractionalSobolev.RealSpace
public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Mixed Local-Nonlocal Operator $-\Delta + \alpha (-\Delta)^s$ on $H^1(E)$

Bridges `TauCeti.W1p volume ⊤ 2` (`H¹(E)`) and `PaperLib.RealFracSobolev E s` (`H^s(E)`), and
develops the variational theory of $-\Delta + \alpha (-\Delta)^s$ (`0 ≤ s ≤ 1`, `α ∈ ℝ`).

## Main declarations

* `TauCeti.W1p.toRealFracSobolevOne`: isometry `H¹(E) ≃ₗᵢ[ℝ] RealFracSobolev E 1` matching
  `.value`/`.toLp`, `‖∇u‖²`/`fracSeminormSq`, and `⟪∇u, ∇v⟫_ℝ`/`fracDirichletForm`.
* `TauCeti.W1p.toRealFracSobolev`: continuous embedding `H¹(E) →L[ℝ] RealFracSobolev E s`.
* `TauCeti.mixedDirichletForm`, `TauCeti.mixedSeminormSq`: mixed form and quadratic seminorm.
* `TauCeti.mixedAlphaThreshold`, `TauCeti.mixedAlphaThreshold_mul_fracSeminormSq_le`,
  `TauCeti.fracSeminormSq_le_mixedAlphaThreshold_inv_mul`: sharp Fourier-Young interpolation.
* `TauCeti.mixedCoercivityConst`, `TauCeti.mixedCoercivityConst_mul_norm_sq_le`,
  `TauCeti.mixedSeminormSq_add_mul_norm_sq_le`, `TauCeti.convexOn_mixedSeminormSq_add`,
  `TauCeti.isWeakSeqLowerSemicontinuous_mixedSeminormSq_add`,
  `TauCeti.mixedSeminormSq_add_le_liminf_of_tendsto_weak`: coercivity, convexity, and weak LSC.
* `TauCeti.mixedEnergy`, `TauCeti.mixedEnergyDeriv`, `TauCeti.hasFDerivAt_mixedEnergy`:
  Fréchet differentiability of the mixed quadratic energy functional.
* `TauCeti.RealFracSobolev.compLinearIsometry`,
  `TauCeti.W1p.fracDirichletForm_compAffineIsometryEquivL`,
  `TauCeti.mixedDirichletForm_compAffineIsometryEquivL`: orthogonal `O(E)` invariance.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti

open Filter MeasureTheory Set TemperedDistribution TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace LineDeriv NNReal Real SchwartzMap Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local instance instFactOneLeTwoMixedOperator : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Volume restricted to the top open set `⊤ : Opens E` equals `volume`. -/
theorem W1p.volume_restrict_top :
    (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = (volume : Measure E) := by simp

section Identification

private lemma integrable_fourierLp_sq {s : ℝ} (u : RealFracSobolev E s) :
    Integrable (fun ξ : E ↦ ‖u.fourierLp ξ‖ ^ 2) volume := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    (Lp.memLp u.fourierLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private lemma integrable_weighted_sq {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2)
      (volume : Measure E) :=
  ((Lp.memLp u.weightedFourier).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr <|
    (RealFracSobolev.weightedFourier_ae hs u).mono fun ξ hξ ↦ by
      dsimp only
      rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg (by positivity),
        mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 2; ring

private lemma w1p_lineDeriv_dist_eq (u : W1p (volume : Measure E) ⊤ 2) (m : E) :
    ∂_{m} (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
        (castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E)) (W1p.value u)))) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp ((innerSL ℝ m).compLp
        (castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E)) (W1p.gradient u)))) := by
  rw [← hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq]
  refine (((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn m).congr_ae (.of_forall fun x ↦
    (coeFn_castLpₗᵢ (W1p.volume_restrict_top (E := E)) (W1p.value u) x).symm)).congr_ae_deriv
    (ae_restrict_of_ae (((innerSL ℝ m).coeFn_compLp _).mono fun x hx ↦ by
      dsimp only; rw [hx, innerSL_apply_apply, innerSL_apply_apply, coeFn_castLpₗᵢ,
        real_inner_comm]))

/-- Every element of `W1p volume ⊤ 2` has complexified `L²` value in `H^{1,2}(E, ℂ)`. -/
theorem W1p.memSobolev_one (u : W1p (volume : Measure E) ⊤ 2) :
    TemperedDistribution.MemSobolev 1 2 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
      (castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E)) (W1p.value u)))) := by
  rw [← zero_add (1 : ℝ)]
  refine (memSobolev_add_one_iff (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top).2
    ⟨memSobolev_zero_iff.2 ⟨_, rfl⟩, fun m ↦ ?_⟩
  rw [w1p_lineDeriv_dist_eq u m]; exact memSobolev_zero_iff.2 ⟨_, rfl⟩

private lemma fourier_inner_gradient_ae (u : W1p (volume : Measure E) ⊤ 2) (m : E) :
    (𝓕 (Complex.ofRealCLM.compLp ((innerSL ℝ m).compLp
        (castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E)) (W1p.gradient u)))) :
        Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ ((2 * π * Complex.I) * (⟪ξ, m⟫_ℝ : ℂ)) •
        (⟨castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E)) (W1p.value u),
          W1p.memSobolev_one u⟩ : RealFracSobolev E 1).fourierLp ξ := by
  set uF : RealFracSobolev E 1 := ⟨castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E))
    (W1p.value u), W1p.memSobolev_one u⟩
  set G : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp ((innerSL ℝ m).compLp
    (castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E)) (W1p.gradient u))))
  have hw : Function.HasTemperateGrowth
      (fun ξ : E ↦ (2 * π * Complex.I) * (⟪ξ, m⟫_ℝ : ℂ)) := by fun_prop
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq G
    (((Lp.memLp uF.fourierLp).locallyIntegrable one_le_two).continuous_smul hw.1.continuous)
    fun φ ↦ ?_
  have hdist : (G : 𝓢'(E, ℂ)) =
      (2 * π * Complex.I) • smulLeftCLM ℂ (inner ℝ · m) (uF.fourierLp : 𝓢'(E, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, ← w1p_lineDeriv_dist_eq u m,
      TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
      RealFracSobolev.fourierLp_def]
  rw [hdist, smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, ← integral_smul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop :
    (fun x : E ↦ (⟪x, m⟫_ℝ : ℂ)).HasTemperateGrowth)]
  simp only [smul_eq_mul]; ring

private lemma fracSeminormSq_one_mk (u : W1p (volume : Measure E) ⊤ 2) :
    (⟨castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E)) (W1p.value u),
        W1p.memSobolev_one u⟩ : RealFracSobolev E 1).fracSeminormSq =
      ‖W1p.gradient u‖ ^ 2 := by
  set uF : RealFracSobolev E 1 := ⟨castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E))
    (W1p.value u), W1p.memSobolev_one u⟩
  let b := stdOrthonormalBasis ℝ E
  let gLp := castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E)) (W1p.gradient u)
  let fLp : Fin (Module.finrank ℝ E) → Lp ℝ 2 (volume : Measure E) :=
    fun i ↦ (innerSL ℝ (b i)).compLp gLp
  have hpt : ∀ (ξ : E) (i : Fin (Module.finrank ℝ E)),
      ‖((2 * π * Complex.I) * (⟪ξ, b i⟫_ℝ : ℂ)) • uF.fourierLp ξ‖ ^ 2 =
        (2 * π) ^ 2 * ⟪ξ, b i⟫_ℝ ^ 2 * ‖uF.fourierLp ξ‖ ^ 2 := fun ξ i ↦ by
    simp only [norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, mul_pow, sq_abs]
  have hterm : ∀ i, ∫ ξ : E, (2 * π) ^ 2 * ⟪ξ, b i⟫_ℝ ^ 2 * ‖uF.fourierLp ξ‖ ^ 2 =
      ∫ x : E, ⟪gLp x, b i⟫_ℝ ^ 2 := fun i ↦ by
    have hnorm :
        ‖(𝓕 (Complex.ofRealCLM.compLp (fLp i)) : Lp ℂ 2 (volume : Measure E))‖ ^ 2 =
          ‖fLp i‖ ^ 2 := by
      rw [Lp.norm_fourier_eq, Lp.norm_def, Lp.norm_def]; congr 2
      exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
        ((Complex.ofRealCLM.coeFn_compLp (fLp i)).mono fun x hx ↦ by simp [hx])
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq] at hnorm
    have hlhs : ∫ ξ : E, ‖(𝓕 (Complex.ofRealCLM.compLp (fLp i)) :
        Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
        ∫ ξ : E, (2 * π) ^ 2 * ⟪ξ, b i⟫_ℝ ^ 2 * ‖uF.fourierLp ξ‖ ^ 2 :=
      integral_congr_ae ((fourier_inner_gradient_ae u (b i)).mono fun ξ hξ ↦ by
        dsimp only [fLp, gLp]; rw [hξ, hpt])
    have hrhs : ∫ x : E, ‖fLp i x‖ ^ 2 = ∫ x : E, ⟪gLp x, b i⟫_ℝ ^ 2 :=
      integral_congr_ae (((innerSL ℝ (b i)).coeFn_compLp gLp).mono fun x hx ↦ by
        dsimp only [fLp]; rw [hx, innerSL_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs])
    rwa [hlhs, hrhs] at hnorm
  have hintL : ∀ i, Integrable
      (fun ξ : E ↦ (2 * π) ^ 2 * ⟪ξ, b i⟫_ℝ ^ 2 * ‖uF.fourierLp ξ‖ ^ 2)
      (volume : Measure E) := fun i ↦
    ((Lp.memLp (𝓕 (Complex.ofRealCLM.compLp (fLp i)))).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).congr ((fourier_inner_gradient_ae u (b i)).mono fun ξ hξ ↦ by
        dsimp only [fLp, gLp]; rw [ENNReal.toReal_ofNat, Real.rpow_two, hξ, hpt])
  have hintR : ∀ i, Integrable (fun x : E ↦ ⟪gLp x, b i⟫_ℝ ^ 2) volume := fun i ↦
    (Lp.memLp (fLp i)).integrable_sq.congr (((innerSL ℝ (b i)).coeFn_compLp gLp).mono
      fun x hx ↦ by dsimp only [fLp]; rw [hx, innerSL_apply_apply, real_inner_comm])
  have hsum := congrArg (Finset.univ.sum ·) (funext hterm)
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hintL i),
    ← integral_finsetSum Finset.univ (fun i _ ↦ hintR i)] at hsum
  have hL : ∫ ξ : E, ∑ i, (2 * π) ^ 2 * ⟪ξ, b i⟫_ℝ ^ 2 * ‖uF.fourierLp ξ‖ ^ 2 =
      uF.fracSeminormSq := by
    rw [RealFracSobolev.fracSeminormSq_eq_integral zero_le_one]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, b.sum_sq_inner_left ξ, mul_one, Real.rpow_two]
    ring
  have hR : ∫ x : E, ∑ i, ⟪gLp x, b i⟫_ℝ ^ 2 = ‖W1p.gradient u‖ ^ 2 := by
    rw [← (castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E))).norm_map
      (W1p.gradient u), ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (.of_forall fun x ↦ b.sum_sq_inner_left (gLp x))
  rwa [hL, hR] at hsum

/-- Exact isometric identification `H¹(E) ≃ₗᵢ[ℝ] RealFracSobolev E 1`. -/
@[expose] def W1p.toRealFracSobolevOne :
    W1p (volume : Measure E) (⊤ : Opens E) 2 ≃ₗᵢ[ℝ] RealFracSobolev E 1 :=
  LinearIsometryEquiv.ofSurjective
    { toFun u := ⟨castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E)) (W1p.value u),
        W1p.memSobolev_one u⟩
      map_add' u v := RealFracSobolev.ext <| by
        simp only [RealFracSobolev.toLp_add, map_add]
      map_smul' c u := RealFracSobolev.ext <| by
        simp only [RingHom.id_apply, RealFracSobolev.toLp_smul, map_smul]
      norm_map' u := by
        have hsq :
            ‖(⟨castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E)) (W1p.value u),
              W1p.memSobolev_one u⟩ : RealFracSobolev E 1)‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [RealFracSobolev.norm_sq_eq, fracSeminormSq_one_mk,
            W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, add_comm]
          simp only [LinearIsometryEquiv.norm_map]
        exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg u))
          (le_of_sq_le_sq hsq.ge (norm_nonneg _)) }
    (fun v ↦ by
      obtain ⟨w, hw⟩ := (MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq (E := E)
        (p := 2) (by norm_num) ENNReal.ofNat_ne_top 1 v.toLp).mp (by simpa using v.mem_sobolev)
      exact ⟨w, RealFracSobolev.ext (Lp.ext (hw.mono fun x hx ↦ by
        change (castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E)) (W1p.value w) :
          E → ℝ) x = v.toLp x
        rw [coeFn_castLpₗᵢ, ← Wkp.value_one w]; exact hx))⟩)

variable (u v : W1p (volume : Measure E) (⊤ : Opens E) 2)

theorem W1p.toLp_toRealFracSobolevOne :
    (W1p.toRealFracSobolevOne u).toLp =
      castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E)) (W1p.value u) := rfl

theorem W1p.toLp_toRealFracSobolevOne_apply (x : E) :
    (W1p.toRealFracSobolevOne u).toLp x = W1p.value u x := coeFn_castLpₗᵢ _ (W1p.value u) x

theorem W1p.toLp_toRealFracSobolevOne_ae :
    ((W1p.toRealFracSobolevOne u).toLp : E → ℝ) =ᵐ[volume] W1p.value u :=
  .of_forall (W1p.toLp_toRealFracSobolevOne_apply u)

theorem W1p.norm_toLp_toRealFracSobolevOne :
    ‖(W1p.toRealFracSobolevOne u).toLp‖ = ‖W1p.value u‖ := by
  rw [W1p.toLp_toRealFracSobolevOne, LinearIsometryEquiv.norm_map]

theorem W1p.inner_toLp_toRealFracSobolevOne :
    ⟪(W1p.toRealFracSobolevOne u).toLp, (W1p.toRealFracSobolevOne v).toLp⟫_ℝ =
      ⟪W1p.value u, W1p.value v⟫_ℝ := by
  rw [W1p.toLp_toRealFracSobolevOne, W1p.toLp_toRealFracSobolevOne,
    LinearIsometryEquiv.inner_map_map]

/-- The order-`1` fractional seminorm squared equals `‖W1p.gradient u‖ ^ 2`. -/
theorem W1p.fracSeminormSq_toRealFracSobolevOne :
    (W1p.toRealFracSobolevOne u).fracSeminormSq = ‖W1p.gradient u‖ ^ 2 :=
  fracSeminormSq_one_mk u

/-- The order-`1` fractional Dirichlet form equals `⟪W1p.gradient u, W1p.gradient v⟫_ℝ`. -/
theorem W1p.fracDirichletForm_toRealFracSobolevOne :
    (W1p.toRealFracSobolevOne u).fracDirichletForm (W1p.toRealFracSobolevOne v) =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  have hadd := W1p.fracSeminormSq_toRealFracSobolevOne (u + v)
  rw [map_add, RealFracSobolev.fracSeminormSq_def, RealFracSobolev.fracDirichletForm_add_left,
    RealFracSobolev.fracDirichletForm_add_right, RealFracSobolev.fracDirichletForm_add_right,
    RealFracSobolev.fracDirichletForm_symm (W1p.toRealFracSobolevOne v) _,
    ← RealFracSobolev.fracSeminormSq_def, ← RealFracSobolev.fracSeminormSq_def,
    W1p.fracSeminormSq_toRealFracSobolevOne, W1p.fracSeminormSq_toRealFracSobolevOne,
    map_add, norm_add_sq_real] at hadd
  linarith

theorem W1p.value_toRealFracSobolevOne_symm (w : RealFracSobolev E 1) :
    W1p.value (W1p.toRealFracSobolevOne.symm w) =
      (castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E))).symm w.toLp := by
  have h := congrArg (castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E))).symm
    (W1p.toLp_toRealFracSobolevOne (W1p.toRealFracSobolevOne.symm w))
  simpa using h.symm

theorem W1p.norm_gradient_toRealFracSobolevOne_symm (w : RealFracSobolev E 1) :
    ‖W1p.gradient (W1p.toRealFracSobolevOne.symm w)‖ ^ 2 = w.fracSeminormSq := by
  simpa using (W1p.fracSeminormSq_toRealFracSobolevOne (W1p.toRealFracSobolevOne.symm w)).symm

end Identification

section Embedding

private lemma fracSeminormSq_mono_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : W1p (volume : Measure E) ⊤ 2) :
    (⟨(W1p.toRealFracSobolevOne u).toLp, (W1p.toRealFracSobolevOne u).mem_sobolev.mono hs1⟩ :
      RealFracSobolev E s).fracSeminormSq ≤ ‖u‖ ^ 2 := by
  set u₁ := W1p.toRealFracSobolevOne u
  set uₛ : RealFracSobolev E s := ⟨u₁.toLp, u₁.mem_sobolev.mono hs1⟩
  have hfour : uₛ.fourierLp = u₁.fourierLp := by
    rw [RealFracSobolev.fourierLp_def, RealFracSobolev.fourierLp_def]
  rw [RealFracSobolev.fracSeminormSq_eq_integral hs0,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← W1p.fracSeminormSq_toRealFracSobolevOne,
    RealFracSobolev.fracSeminormSq_eq_integral zero_le_one, ← W1p.norm_toLp_toRealFracSobolevOne,
    ← u₁.norm_fourierLp, ← Lp.integral_norm_sq_eq_norm_sq, add_comm,
    ← integral_add (integrable_weighted_sq zero_le_one u₁) (integrable_fourierLp_sq u₁)]
  refine integral_mono (integrable_weighted_sq hs0 uₛ)
    ((integrable_weighted_sq zero_le_one u₁).add (integrable_fourierLp_sq u₁)) fun ξ ↦ ?_
  rw [hfour, mul_one, Real.rpow_two]
  have hpt : (2 * π * ‖ξ‖) ^ (2 * s) ≤ (2 * π * ‖ξ‖) ^ 2 + 1 := by
    by_cases h1 : 2 * π * ‖ξ‖ ≤ 1
    · linarith [Real.rpow_le_one (by positivity) h1 (by linarith : 0 ≤ 2 * s),
        sq_nonneg (2 * π * ‖ξ‖)]
    · have h2 := Real.rpow_le_rpow_of_exponent_le (not_le.mp h1).le
        (by linarith : 2 * s ≤ (2 : ℝ))
      rw [Real.rpow_two] at h2; linarith
  linarith [mul_le_mul_of_nonneg_right hpt (sq_nonneg ‖u₁.fourierLp ξ‖)]

/-- Continuous linear embedding `H¹(E) →L[ℝ] RealFracSobolev E s` for `0 ≤ s ≤ 1`. -/
@[expose] def W1p.toRealFracSobolev {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    W1p (volume : Measure E) (⊤ : Opens E) 2 →L[ℝ] RealFracSobolev E s :=
  LinearMap.mkContinuous
    { toFun u := ⟨(W1p.toRealFracSobolevOne u).toLp,
        (W1p.toRealFracSobolevOne u).mem_sobolev.mono hs1⟩
      map_add' _ _ := RealFracSobolev.ext (by simp)
      map_smul' _ _ := RealFracSobolev.ext (by simp) }
    (Real.sqrt 2)
    (fun u ↦ by
      have hsemi := fracSeminormSq_mono_le hs0 hs1 u
      have hval : ‖(W1p.toRealFracSobolevOne u).toLp‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [W1p.norm_toLp_toRealFracSobolevOne, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
        linarith [sq_nonneg ‖W1p.gradient u‖]
      have hnorm : ‖(⟨(W1p.toRealFracSobolevOne u).toLp,
          (W1p.toRealFracSobolevOne u).mem_sobolev.mono hs1⟩ : RealFracSobolev E s)‖ ^ 2 ≤
          (Real.sqrt 2 * ‖u‖) ^ 2 := by
        rw [RealFracSobolev.norm_sq_eq, mul_pow, Real.sq_sqrt zero_le_two]; linarith
      exact le_of_sq_le_sq hnorm (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u)))

variable {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
  (u v : W1p (volume : Measure E) (⊤ : Opens E) 2)

theorem W1p.toLp_toRealFracSobolev :
    (W1p.toRealFracSobolev hs0 hs1 u).toLp =
      castLpₗᵢ (𝕜 := ℝ) (W1p.volume_restrict_top (E := E)) (W1p.value u) := rfl

theorem W1p.toLp_toRealFracSobolev_apply (x : E) :
    (W1p.toRealFracSobolev hs0 hs1 u).toLp x = W1p.value u x := coeFn_castLpₗᵢ _ (W1p.value u) x

theorem W1p.toLp_toRealFracSobolev_ae :
    ((W1p.toRealFracSobolev hs0 hs1 u).toLp : E → ℝ) =ᵐ[volume] W1p.value u :=
  .of_forall (W1p.toLp_toRealFracSobolev_apply hs0 hs1 u)

theorem W1p.norm_toLp_toRealFracSobolev :
    ‖(W1p.toRealFracSobolev hs0 hs1 u).toLp‖ = ‖W1p.value u‖ := by
  rw [W1p.toLp_toRealFracSobolev, LinearIsometryEquiv.norm_map]

theorem W1p.inner_toLp_toRealFracSobolev :
    ⟪(W1p.toRealFracSobolev hs0 hs1 u).toLp, (W1p.toRealFracSobolev hs0 hs1 v).toLp⟫_ℝ =
      ⟪W1p.value u, W1p.value v⟫_ℝ := by
  rw [W1p.toLp_toRealFracSobolev, W1p.toLp_toRealFracSobolev, LinearIsometryEquiv.inner_map_map]

theorem W1p.fourierLp_toRealFracSobolev :
    (W1p.toRealFracSobolev hs0 hs1 u).fourierLp = (W1p.toRealFracSobolevOne u).fourierLp := by
  rw [RealFracSobolev.fourierLp_def, RealFracSobolev.fourierLp_def,
    W1p.toLp_toRealFracSobolev, W1p.toLp_toRealFracSobolevOne]

theorem W1p.toRealFracSobolev_one :
    W1p.toRealFracSobolev zero_le_one le_rfl u = W1p.toRealFracSobolevOne u :=
  RealFracSobolev.ext ((W1p.toLp_toRealFracSobolev zero_le_one le_rfl u).trans
    (W1p.toLp_toRealFracSobolevOne u).symm)

theorem W1p.fracSeminormSq_toRealFracSobolev_le :
    (W1p.toRealFracSobolev hs0 hs1 u).fracSeminormSq ≤ ‖u‖ ^ 2 :=
  fracSeminormSq_mono_le hs0 hs1 u

end Embedding

section MixedForm

variable {s : ℝ} (α : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (c : ℝ)
  (u u₁ u₂ v v₁ v₂ : W1p (volume : Measure E) (⊤ : Opens E) 2)

/-- Mixed local-nonlocal Dirichlet form `⟪∇u, ∇v⟫_ℝ + α * B_s(u, v)` on `H¹(E)`. -/
@[expose] def mixedDirichletForm : ℝ :=
  ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
    α * (W1p.toRealFracSobolev hs0 hs1 u).fracDirichletForm (W1p.toRealFracSobolev hs0 hs1 v)

theorem mixedDirichletForm_def :
    mixedDirichletForm α hs0 hs1 u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
      α * (W1p.toRealFracSobolev hs0 hs1 u).fracDirichletForm (W1p.toRealFracSobolev hs0 hs1 v) :=
  rfl

/-- Mixed local-nonlocal quadratic seminorm squared `mixedDirichletForm α hs0 hs1 u u`. -/
@[expose] def mixedSeminormSq : ℝ := mixedDirichletForm α hs0 hs1 u u

theorem mixedSeminormSq_def :
    mixedSeminormSq α hs0 hs1 u = mixedDirichletForm α hs0 hs1 u u := rfl

theorem mixedSeminormSq_eq :
    mixedSeminormSq α hs0 hs1 u =
      ‖W1p.gradient u‖ ^ 2 + α * (W1p.toRealFracSobolev hs0 hs1 u).fracSeminormSq := by
  rw [mixedSeminormSq_def, mixedDirichletForm_def, real_inner_self_eq_norm_sq,
    RealFracSobolev.fracSeminormSq_def]

theorem mixedDirichletForm_symm :
    mixedDirichletForm α hs0 hs1 u v = mixedDirichletForm α hs0 hs1 v u := by
  rw [mixedDirichletForm_def, mixedDirichletForm_def, real_inner_comm,
    RealFracSobolev.fracDirichletForm_symm]

@[simp] theorem mixedDirichletForm_zero_left : mixedDirichletForm α hs0 hs1 0 v = 0 := by
  rw [mixedDirichletForm_def, map_zero, inner_zero_left, map_zero,
    RealFracSobolev.fracDirichletForm_zero_left, mul_zero, add_zero]

@[simp] theorem mixedDirichletForm_zero_right : mixedDirichletForm α hs0 hs1 u 0 = 0 := by
  rw [mixedDirichletForm_symm, mixedDirichletForm_zero_left]

theorem mixedDirichletForm_add_left :
    mixedDirichletForm α hs0 hs1 (u₁ + u₂) v =
      mixedDirichletForm α hs0 hs1 u₁ v + mixedDirichletForm α hs0 hs1 u₂ v := by
  rw [mixedDirichletForm_def, mixedDirichletForm_def, mixedDirichletForm_def,
    map_add, inner_add_left, map_add, RealFracSobolev.fracDirichletForm_add_left]; ring

theorem mixedDirichletForm_add_right :
    mixedDirichletForm α hs0 hs1 u (v₁ + v₂) =
      mixedDirichletForm α hs0 hs1 u v₁ + mixedDirichletForm α hs0 hs1 u v₂ := by
  rw [mixedDirichletForm_symm, mixedDirichletForm_add_left,
    mixedDirichletForm_symm α hs0 hs1 v₁ u, mixedDirichletForm_symm α hs0 hs1 v₂ u]

theorem mixedDirichletForm_neg_left :
    mixedDirichletForm α hs0 hs1 (-u) v = -mixedDirichletForm α hs0 hs1 u v := by
  rw [mixedDirichletForm_def, mixedDirichletForm_def, map_neg, inner_neg_left, map_neg,
    RealFracSobolev.fracDirichletForm_neg_left]; ring

theorem mixedDirichletForm_neg_right :
    mixedDirichletForm α hs0 hs1 u (-v) = -mixedDirichletForm α hs0 hs1 u v := by
  rw [mixedDirichletForm_symm, mixedDirichletForm_neg_left, mixedDirichletForm_symm]

theorem mixedDirichletForm_sub_left :
    mixedDirichletForm α hs0 hs1 (u₁ - u₂) v =
      mixedDirichletForm α hs0 hs1 u₁ v - mixedDirichletForm α hs0 hs1 u₂ v := by
  rw [sub_eq_add_neg, mixedDirichletForm_add_left, mixedDirichletForm_neg_left, ← sub_eq_add_neg]

theorem mixedDirichletForm_sub_right :
    mixedDirichletForm α hs0 hs1 u (v₁ - v₂) =
      mixedDirichletForm α hs0 hs1 u v₁ - mixedDirichletForm α hs0 hs1 u v₂ := by
  rw [sub_eq_add_neg, mixedDirichletForm_add_right, mixedDirichletForm_neg_right,
    ← sub_eq_add_neg]

theorem mixedDirichletForm_smul_left :
    mixedDirichletForm α hs0 hs1 (c • u) v = c * mixedDirichletForm α hs0 hs1 u v := by
  rw [mixedDirichletForm_def, mixedDirichletForm_def, map_smul, inner_smul_left, conj_trivial,
    map_smul, RealFracSobolev.fracDirichletForm_smul_left]; ring

theorem mixedDirichletForm_smul_right :
    mixedDirichletForm α hs0 hs1 u (c • v) = c * mixedDirichletForm α hs0 hs1 u v := by
  rw [mixedDirichletForm_symm, mixedDirichletForm_smul_left, mixedDirichletForm_symm]

@[simp] theorem mixedSeminormSq_zero : mixedSeminormSq (E := E) α hs0 hs1 0 = 0 := by
  rw [mixedSeminormSq_def, mixedDirichletForm_zero_left]

@[simp] theorem mixedSeminormSq_neg :
    mixedSeminormSq α hs0 hs1 (-u) = mixedSeminormSq α hs0 hs1 u := by
  rw [mixedSeminormSq_def, mixedDirichletForm_neg_left, mixedDirichletForm_neg_right, neg_neg,
    mixedSeminormSq_def]

theorem mixedSeminormSq_smul :
    mixedSeminormSq α hs0 hs1 (c • u) = c ^ 2 * mixedSeminormSq α hs0 hs1 u := by
  rw [mixedSeminormSq_def, mixedDirichletForm_smul_left, mixedDirichletForm_smul_right,
    ← mul_assoc, sq, mixedSeminormSq_def]

/-- Boundedness of `mixedDirichletForm` on `H¹(E)`. -/
theorem abs_mixedDirichletForm_le :
    |mixedDirichletForm α hs0 hs1 u v| ≤ (1 + |α|) * ‖u‖ * ‖v‖ := by
  have h1 : |⟪W1p.gradient u, W1p.gradient v⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (W1p.norm_gradient_le u)
      (W1p.norm_gradient_le v) (norm_nonneg _) (norm_nonneg _))
  have h2 : |α * (W1p.toRealFracSobolev hs0 hs1 u).fracDirichletForm
      (W1p.toRealFracSobolev hs0 hs1 v)| ≤ |α| * ‖u‖ * ‖v‖ := by
    rw [abs_mul, mul_assoc]
    have hsu := Real.sqrt_le_iff.mpr
      ⟨norm_nonneg u, W1p.fracSeminormSq_toRealFracSobolev_le hs0 hs1 u⟩
    have hsv := Real.sqrt_le_iff.mpr
      ⟨norm_nonneg v, W1p.fracSeminormSq_toRealFracSobolev_le hs0 hs1 v⟩
    exact mul_le_mul_of_nonneg_left ((RealFracSobolev.abs_fracDirichletForm_le _ _).trans
      (mul_le_mul hsu hsv (Real.sqrt_nonneg _) (norm_nonneg _))) (abs_nonneg α)
  rw [mixedDirichletForm_def]
  linarith [abs_add_le ⟪W1p.gradient u, W1p.gradient v⟫_ℝ
    (α * (W1p.toRealFracSobolev hs0 hs1 u).fracDirichletForm (W1p.toRealFracSobolev hs0 hs1 v))]

/-- Joint continuity of `mixedDirichletForm`. -/
theorem continuous_mixedDirichletForm :
    Continuous (fun p : W1p (volume : Measure E) ⊤ 2 × W1p (volume : Measure E) ⊤ 2 ↦
      mixedDirichletForm α hs0 hs1 p.1 p.2) := by
  have hG : Continuous (fun u : W1p (volume : Measure E) ⊤ 2 ↦ W1p.gradient u) :=
    (W1p.gradient (E := E) (mu := volume) (Omega := ⊤) (p := 2)).continuous
  have hW : Continuous (fun u : W1p (volume : Measure E) ⊤ 2 ↦
      (W1p.toRealFracSobolev hs0 hs1 u).weightedFourier) :=
    (RealFracSobolev.weightedFourierCLM.continuous.comp
      (W1p.toRealFracSobolev hs0 hs1).continuous).congr fun _ ↦
      RealFracSobolev.weightedFourierCLM_apply _
  exact ((hG.comp continuous_fst).inner (hG.comp continuous_snd)).add <| continuous_const.mul <|
    ((RCLike.continuous_re (K := ℂ)).comp
      ((hW.comp continuous_fst).inner (hW.comp continuous_snd))).congr fun _ ↦
      (RealFracSobolev.fracDirichletForm_def _ _).symm

/-- Continuity of `mixedSeminormSq`. -/
theorem continuous_mixedSeminormSq : Continuous (mixedSeminormSq (E := E) α hs0 hs1) :=
  (continuous_mixedDirichletForm α hs0 hs1).comp (continuous_id.prodMk continuous_id)

end MixedForm

section SharpInterpolation

/-- Sharp threshold constant `C_{s, t} = s^(-s) * (1 - s)^(s - 1) * t^(1 - s)`. -/
@[expose] def mixedAlphaThreshold (s t : ℝ) : ℝ := s ^ (-s) * (1 - s) ^ (s - 1) * t ^ (1 - s)

theorem mixedAlphaThreshold_def (s t : ℝ) :
    mixedAlphaThreshold s t = s ^ (-s) * (1 - s) ^ (s - 1) * t ^ (1 - s) := rfl

theorem mixedAlphaThreshold_pos {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht : 0 < t) :
    0 < mixedAlphaThreshold s t := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  rw [mixedAlphaThreshold_def]; positivity

private lemma mixedAlphaThreshold_mul_rpow_le {s t ω : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (hω : 0 ≤ ω) : mixedAlphaThreshold s t * ω ^ (2 * s) ≤ ω ^ 2 + t := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hpq : Real.HolderConjugate s⁻¹ (1 - s)⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ hs0).mpr hs1, by rw [inv_inv, inv_inv]; ring⟩
  have hy := Real.young_inequality_of_nonneg (a := (s⁻¹ * ω ^ 2) ^ s)
    (b := ((1 - s)⁻¹ * t) ^ (1 - s))
    (Real.rpow_nonneg (by positivity) s) (Real.rpow_nonneg (by positivity) (1 - s)) hpq
  have ha : ((s⁻¹ * ω ^ 2) ^ s) ^ s⁻¹ / s⁻¹ = ω ^ 2 := by
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hs0.ne', Real.rpow_one, div_inv_eq_mul,
      mul_comm (s⁻¹ * ω ^ 2) s, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
  have hb : (((1 - s)⁻¹ * t) ^ (1 - s)) ^ (1 - s)⁻¹ / (1 - s)⁻¹ = t := by
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ h1s.ne', Real.rpow_one, div_inv_eq_mul,
      mul_comm ((1 - s)⁻¹ * t) (1 - s), ← mul_assoc, mul_inv_cancel₀ h1s.ne', one_mul]
  have hab : (s⁻¹ * ω ^ 2) ^ s * ((1 - s)⁻¹ * t) ^ (1 - s) =
      mixedAlphaThreshold s t * ω ^ (2 * s) := by
    rw [Real.mul_rpow (by positivity) (sq_nonneg ω), Real.mul_rpow (by positivity) ht.le,
      Real.inv_rpow hs0.le, Real.inv_rpow h1s.le, ← Real.rpow_neg hs0.le,
      ← Real.rpow_neg h1s.le, ← Real.rpow_two, ← Real.rpow_mul hω, neg_sub,
      mixedAlphaThreshold_def]; ring
  rwa [ha, hb, hab] at hy

/-- Sharp interpolation inequality (`eq:Deltas`):
`mixedAlphaThreshold s t * [u]_{H^s}² ≤ ‖∇u‖² + t * ‖u‖²`. -/
theorem mixedAlphaThreshold_mul_fracSeminormSq_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {t : ℝ} (ht : 0 < t) (u : W1p (volume : Measure E) ⊤ 2) :
    mixedAlphaThreshold s t * (W1p.toRealFracSobolev hs0.le hs1.le u).fracSeminormSq ≤
      ‖W1p.gradient u‖ ^ 2 + t * ‖W1p.value u‖ ^ 2 := by
  set u₁ := W1p.toRealFracSobolevOne u
  set uₛ := W1p.toRealFracSobolev hs0.le hs1.le u
  rw [RealFracSobolev.fracSeminormSq_eq_integral hs0.le, ← integral_const_mul,
    ← W1p.fracSeminormSq_toRealFracSobolevOne,
    RealFracSobolev.fracSeminormSq_eq_integral zero_le_one, ← W1p.norm_toLp_toRealFracSobolevOne,
    ← u₁.norm_fourierLp, ← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul,
    ← integral_add (integrable_weighted_sq zero_le_one u₁)
      ((integrable_fourierLp_sq u₁).const_mul t)]
  refine integral_mono ((integrable_weighted_sq hs0.le uₛ).const_mul _)
    ((integrable_weighted_sq zero_le_one u₁).add ((integrable_fourierLp_sq u₁).const_mul t))
    fun ξ ↦ ?_
  rw [W1p.fourierLp_toRealFracSobolev, mul_one, Real.rpow_two]
  have hpt := mixedAlphaThreshold_mul_rpow_le hs0 hs1 ht (by positivity : 0 ≤ 2 * π * ‖ξ‖)
  linarith [mul_le_mul_of_nonneg_right hpt (sq_nonneg ‖u₁.fourierLp ξ‖)]

/-- Inverted sharp interpolation inequality:
`[u]_{H^s}² ≤ (mixedAlphaThreshold s t)⁻¹ * (‖∇u‖² + t * ‖u‖²)`. -/
theorem fracSeminormSq_le_mixedAlphaThreshold_inv_mul {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {t : ℝ} (ht : 0 < t) (u : W1p (volume : Measure E) ⊤ 2) :
    (W1p.toRealFracSobolev hs0.le hs1.le u).fracSeminormSq ≤
      (mixedAlphaThreshold s t)⁻¹ * (‖W1p.gradient u‖ ^ 2 + t * ‖W1p.value u‖ ^ 2) := by
  rw [inv_mul_eq_div, le_div_iff₀' (mixedAlphaThreshold_pos hs0 hs1 ht)]
  exact mixedAlphaThreshold_mul_fracSeminormSq_le hs0 hs1 ht u

end SharpInterpolation

section CoercivityAndWeakLSC

/-- Explicit lower coercivity constant `min 1 t * min 1 (1 + α / mixedAlphaThreshold s t)`. -/
@[expose]
def mixedCoercivityConst (s α t : ℝ) : ℝ := min 1 t * min 1 (1 + α / mixedAlphaThreshold s t)

theorem mixedCoercivityConst_def (s α t : ℝ) :
    mixedCoercivityConst s α t = min 1 t * min 1 (1 + α / mixedAlphaThreshold s t) := rfl

theorem mixedCoercivityConst_pos {s α t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht : 0 < t)
    (hα : -mixedAlphaThreshold s t < α) : 0 < mixedCoercivityConst s α t := by
  have hA := mixedAlphaThreshold_pos hs0 hs1 ht
  exact mul_pos (lt_min zero_lt_one ht) (lt_min zero_lt_one (by
    rw [← mul_lt_mul_iff_left₀ hA]; linarith [mul_div_cancel₀ α hA.ne']))

/-- Lower coercivity bound (`eq:interp`) for `α > -mixedAlphaThreshold s t`. -/
theorem mixedCoercivityConst_mul_norm_sq_le {s α t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (hα : -mixedAlphaThreshold s t < α) (u : W1p (volume : Measure E) ⊤ 2) :
    mixedCoercivityConst s α t * ‖u‖ ^ 2 ≤
      mixedSeminormSq α hs0.le hs1.le u + t * ‖W1p.value u‖ ^ 2 := by
  have hA := mixedAlphaThreshold_pos hs0 hs1 ht
  have hmin : min 1 t * ‖u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 + t * ‖W1p.value u‖ ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_add, add_comm (min 1 t * _)]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (min_le_left 1 t))
      (mul_le_mul_of_nonneg_right (min_le_right 1 t) (sq_nonneg ‖W1p.value u‖))
  have hθ : 0 ≤ min 1 (1 + α / mixedAlphaThreshold s t) := le_min zero_le_one
    (by rw [← mul_le_mul_iff_right₀ hA]; linarith [div_mul_cancel₀ α hA.ne'])
  have hQ : 0 ≤ ‖W1p.gradient u‖ ^ 2 + t * ‖W1p.value u‖ ^ 2 := by positivity
  have hstep : min 1 (1 + α / mixedAlphaThreshold s t) *
      (‖W1p.gradient u‖ ^ 2 + t * ‖W1p.value u‖ ^ 2) ≤
      mixedSeminormSq α hs0.le hs1.le u + t * ‖W1p.value u‖ ^ 2 := by
    rw [mixedSeminormSq_eq]
    by_cases hα0 : 0 ≤ α
    · linarith [mul_le_mul_of_nonneg_right (min_le_left 1 (1 + α / mixedAlphaThreshold s t)) hQ,
        mul_nonneg hα0 (RealFracSobolev.fracSeminormSq_nonneg
          (W1p.toRealFracSobolev hs0.le hs1.le u))]
    · have hscale := mul_le_mul_of_nonneg_left
        (mixedAlphaThreshold_mul_fracSeminormSq_le hs0 hs1 ht u)
        (div_nonneg (neg_pos.mpr (not_le.mp hα0)).le hA.le)
      have hcancel : (-α / mixedAlphaThreshold s t) *
          (mixedAlphaThreshold s t * (W1p.toRealFracSobolev hs0.le hs1.le u).fracSeminormSq) =
          -(α * (W1p.toRealFracSobolev hs0.le hs1.le u).fracSeminormSq) := by field_simp [hA.ne']
      rw [hcancel] at hscale
      have hring : (1 + α / mixedAlphaThreshold s t) *
          (‖W1p.gradient u‖ ^ 2 + t * ‖W1p.value u‖ ^ 2) =
          (‖W1p.gradient u‖ ^ 2 + t * ‖W1p.value u‖ ^ 2) - (-α / mixedAlphaThreshold s t) *
            (‖W1p.gradient u‖ ^ 2 + t * ‖W1p.value u‖ ^ 2) := by ring
      linarith [mul_le_mul_of_nonneg_right (min_le_right 1 (1 + α / mixedAlphaThreshold s t)) hQ]
  have heq : mixedCoercivityConst s α t * ‖u‖ ^ 2 =
      min 1 (1 + α / mixedAlphaThreshold s t) * (min 1 t * ‖u‖ ^ 2) := by
    rw [mixedCoercivityConst_def]; ring
  exact heq.le.trans ((mul_le_mul_of_nonneg_left hmin hθ).trans hstep)

/-- Explicit upper norm bound with positive constant `max 1 t + max α 0`. -/
theorem mixedSeminormSq_add_mul_norm_sq_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (α t : ℝ)
    (u : W1p (volume : Measure E) ⊤ 2) :
    mixedSeminormSq α hs0 hs1 u + t * ‖W1p.value u‖ ^ 2 ≤
      (max 1 t + max α 0) * ‖u‖ ^ 2 := by
  have h1 : ‖W1p.gradient u‖ ^ 2 + t * ‖W1p.value u‖ ^ 2 ≤ max 1 t * ‖u‖ ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_add, add_comm (max 1 t * _)]
    exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (le_max_left 1 t))
      (mul_le_mul_of_nonneg_right (le_max_right 1 t) (sq_nonneg ‖W1p.value u‖))
  have h2 : α * (W1p.toRealFracSobolev hs0 hs1 u).fracSeminormSq ≤ max α 0 * ‖u‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left α 0) (RealFracSobolev.fracSeminormSq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (W1p.fracSeminormSq_toRealFracSobolev_le hs0 hs1 u)
        (le_max_right α 0))
  rw [mixedSeminormSq_eq]; linarith

/-- Convexity of `u ↦ mixedSeminormSq α u + t * ‖W1p.value u‖²` for
`α > -mixedAlphaThreshold s t`. -/
theorem convexOn_mixedSeminormSq_add {s α t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht : 0 < t)
    (hα : -mixedAlphaThreshold s t < α) :
    ConvexOn ℝ univ (fun u : W1p (volume : Measure E) ⊤ 2 ↦
      mixedSeminormSq α hs0.le hs1.le u + t * ‖W1p.value u‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hprod : 0 ≤ a * b *
      (mixedSeminormSq α hs0.le hs1.le (u - v) + t * ‖W1p.value (u - v)‖ ^ 2) :=
    mul_nonneg (mul_nonneg ha hb) <|
      (mul_nonneg (mixedCoercivityConst_pos hs0 hs1 ht hα).le (sq_nonneg ‖u - v‖)).trans
        (mixedCoercivityConst_mul_norm_sq_le hs0 hs1 ht hα (u - v))
  have hb' : b = 1 - a := by linarith
  simp only [smul_eq_mul, mixedSeminormSq_def, mixedDirichletForm_add_left,
    mixedDirichletForm_add_right, mixedDirichletForm_sub_left, mixedDirichletForm_sub_right,
    mixedDirichletForm_smul_left, mixedDirichletForm_smul_right,
    mixedDirichletForm_symm α hs0.le hs1.le v u, map_add, map_sub, map_smul,
    norm_add_sq_real, norm_sub_sq_real, norm_smul, inner_smul_left, inner_smul_right, conj_trivial,
    Real.norm_eq_abs, mul_pow, sq_abs] at hprod ⊢
  subst hb'; linarith

private lemma continuous_mixedSeminormSq_add {s : ℝ} (α : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (t : ℝ) :
    Continuous (fun u : W1p (volume : Measure E) ⊤ 2 ↦
      mixedSeminormSq α hs0 hs1 u + t * ‖W1p.value u‖ ^ 2) :=
  (continuous_mixedSeminormSq α hs0 hs1).add <| continuous_const.mul <|
    (W1p.value (E := E) (mu := volume) (Omega := ⊤) (p := 2)).continuous.norm.pow 2

/-- Weak sequential lower semicontinuity (in `EReal`) for `α > -mixedAlphaThreshold s t`. -/
theorem isWeakSeqLowerSemicontinuous_mixedSeminormSq_add {s α t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (hα : -mixedAlphaThreshold s t < α) :
    SeqLowerSemicontinuous
      (fun w : WeakSpace ℝ (W1p (volume : Measure E) ⊤ 2) ↦
        ((mixedSeminormSq α hs0.le hs1.le
            ((toWeakSpace ℝ (W1p (volume : Measure E) ⊤ 2)).symm w) +
          t * ‖W1p.value ((toWeakSpace ℝ (W1p (volume : Measure E) ⊤ 2)).symm w)‖ ^ 2 : ℝ) :
          EReal)) :=
  continuous_coe_real_ereal.comp_seqLowerSemicontinuous
    ((convexOn_mixedSeminormSq_add (E := E) hs0 hs1 ht hα).quasiconvexOn
      |>.lowerSemicontinuous_comp_toWeakSpace_symm (𝕜 := ℝ)
      (continuous_mixedSeminormSq_add (E := E) α hs0.le hs1.le t).lowerSemicontinuous
      |>.seqLowerSemicontinuous)
    EReal.coe_strictMono.monotone

/-- Real-valued sequential weak lower semicontinuity for `α > -mixedAlphaThreshold s t`. -/
theorem mixedSeminormSq_add_le_liminf_of_tendsto_weak {s α t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (hα : -mixedAlphaThreshold s t < α)
    {u : ℕ → W1p (volume : Measure E) ⊤ 2} {u₀ : W1p (volume : Measure E) ⊤ 2}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀))) :
    mixedSeminormSq α hs0.le hs1.le u₀ + t * ‖W1p.value u₀‖ ^ 2 ≤
      liminf (fun n ↦ mixedSeminormSq α hs0.le hs1.le (u n) +
        t * ‖W1p.value (u n)‖ ^ 2) atTop := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  refine (convexOn_mixedSeminormSq_add (E := E) hs0 hs1 ht hα).le_liminf_of_tendsto_toWeakSpace
    ((continuous_mixedSeminormSq_add (E := E) α hs0.le hs1.le t).lowerSemicontinuous
      |>.lowerSemicontinuousOn univ)
    (mem_univ u₀) (fun _ ↦ mem_univ _) hw
    (IsCoboundedUnder.of_frequently_le (a := (max 1 t + max α 0) * M ^ 2)
      (Frequently.of_forall fun n ↦ (mixedSeminormSq_add_mul_norm_sq_le hs0.le hs1.le α t
        (u n)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hM (u n) (mem_range_self n)) 2) (by positivity))))

end CoercivityAndWeakLSC

section FrechetDerivative

variable {s : ℝ} (α : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ)
  (u v : W1p (volume : Measure E) (⊤ : Opens E) 2)

/-- Mixed quadratic energy `E_mix(u) = (1/2) * (mixedSeminormSq α u + t * ‖W1p.value u‖²)`. -/
@[expose]
def mixedEnergy : ℝ := (1 / 2 : ℝ) * (mixedSeminormSq α hs0 hs1 u + t * ‖W1p.value u‖ ^ 2)

theorem mixedEnergy_def :
    mixedEnergy α hs0 hs1 t u =
      (1 / 2 : ℝ) * (mixedSeminormSq α hs0 hs1 u + t * ‖W1p.value u‖ ^ 2) := rfl

/-- Fréchet derivative of `mixedEnergy` at `u`. -/
@[expose] def mixedEnergyDeriv : W1p (volume : Measure E) (⊤ : Opens E) 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun w := mixedDirichletForm α hs0 hs1 u w + t * ⟪W1p.value u, W1p.value w⟫_ℝ
      map_add' _ _ := by
        simp only [mixedDirichletForm_add_right, map_add, inner_add_right]
        ring
      map_smul' _ _ := by
        simp only [mixedDirichletForm_smul_right, map_smul, inner_smul_right,
          RingHom.id_apply, smul_eq_mul]; ring }
    ((1 + |α| + |t|) * ‖u‖)
    (fun w ↦ by
      have h1 := abs_mixedDirichletForm_le α hs0 hs1 u w
      have h2 : |t * ⟪W1p.value u, W1p.value w⟫_ℝ| ≤ |t| * ‖u‖ * ‖w‖ := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (W1p.norm_value_le u) (W1p.norm_value_le w) (norm_nonneg _) (norm_nonneg _)))
          (abs_nonneg t)
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      linarith [abs_add_le (mixedDirichletForm α hs0 hs1 u w)
        (t * ⟪W1p.value u, W1p.value w⟫_ℝ)])

theorem mixedEnergyDeriv_apply :
    mixedEnergyDeriv α hs0 hs1 t u v =
      mixedDirichletForm α hs0 hs1 u v + t * ⟪W1p.value u, W1p.value v⟫_ℝ := rfl

/-- Exact Fréchet differentiability of `mixedEnergy`. -/
theorem hasFDerivAt_mixedEnergy :
    HasFDerivAt (mixedEnergy (E := E) α hs0 hs1 t) (mixedEnergyDeriv α hs0 hs1 t u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h : W1p (volume : Measure E) ⊤ 2 ↦
      mixedEnergy α hs0 hs1 t (u + h) - mixedEnergy α hs0 hs1 t u -
        mixedEnergyDeriv α hs0 hs1 t u h) = mixedEnergy α hs0 hs1 t := funext fun h ↦ by
    simp only [mixedEnergy_def, mixedEnergyDeriv_apply, mixedSeminormSq_def,
      mixedDirichletForm_add_left, mixedDirichletForm_add_right,
      mixedDirichletForm_symm α hs0 hs1 h u, map_add, norm_add_sq_real]; ring
  rw [hrem, Asymptotics.isLittleO_iff]
  intro c hc
  set C : ℝ := (1 + |α| + |t|) / 2
  have hC : 0 ≤ C := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨c / (C + 1), by positivity, fun {h} hh ↦ ?_⟩
  have hbd : ‖mixedEnergy α hs0 hs1 t h‖ ≤ C * ‖h‖ ^ 2 := by
    rw [mixedEnergy_def, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
      mixedSeminormSq_def]
    have h1 := abs_mixedDirichletForm_le α hs0 hs1 h h
    have h2 : |t * ‖W1p.value h‖ ^ 2| ≤ |t| * ‖h‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (a := ‖W1p.value h‖ ^ 2) (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_value_le h) 2) (abs_nonneg t)
    have h12 := abs_add_le (mixedDirichletForm α hs0 hs1 h h) (t * ‖W1p.value h‖ ^ 2)
    have hmul : (1 + |α|) * ‖h‖ * ‖h‖ = (1 + |α|) * ‖h‖ ^ 2 := by ring
    dsimp only [C]; linarith
  have hh' : ‖h‖ ≤ c / (C + 1) := by simpa [dist_zero_right] using hh.le
  have hCc : C * (c / (C + 1)) ≤ c := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  nlinarith [norm_nonneg h, hbd, mul_le_mul_of_nonneg_left hh' hC]

end FrechetDerivative

section OrthogonalInvariance

private lemma fourier_compMeasurePreserving_linearIsometry (Q : E ≃ₗᵢ[ℝ] E)
    (f : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (Lp.compMeasurePreserving Q Q.measurePreserving f) =
      Lp.compMeasurePreserving Q Q.measurePreserving (𝓕 f) := by
  have hF : Continuous (fun g : Lp ℂ 2 (volume : Measure E) ↦
      (𝓕 g : Lp ℂ 2 (volume : Measure E))) := (Lp.fourierTransformₗᵢ E ℂ).continuous
  have hQ := (Lp.isometry_compMeasurePreserving (E := ℂ) (p := 2) Q.measurePreserving).continuous
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    f (isClosed_eq (hF.comp hQ) (hQ.comp hF)) fun φ ↦ ?_
  let ψ : 𝓢(E, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Q.toContinuousLinearEquiv φ
  have hcomp : Lp.compMeasurePreserving Q Q.measurePreserving (φ.toLp 2 volume) =
      ψ.toLp 2 volume := Lp.ext <| by
    filter_upwards [Lp.coeFn_compMeasurePreserving (φ.toLp 2 volume) Q.measurePreserving,
      Q.measurePreserving.quasiMeasurePreserving.ae (φ.coeFn_toLp (p := 2) two_ne_zero volume),
      ψ.coeFn_toLp (p := 2) two_ne_zero volume] with x h1 h2 h3
    rw [h1, Function.comp_apply, h2, h3]; rfl
  change 𝓕 (Lp.compMeasurePreserving Q Q.measurePreserving (φ.toLp 2 volume)) =
    Lp.compMeasurePreserving Q Q.measurePreserving (𝓕 (φ.toLp 2 volume))
  rw [hcomp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [(𝓕 ψ).coeFn_toLp (p := 2) two_ne_zero volume,
    Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2 volume) Q.measurePreserving,
    Q.measurePreserving.quasiMeasurePreserving.ae
      ((𝓕 φ).coeFn_toLp (p := 2) two_ne_zero volume)] with ξ h1 h2 h3
  rw [h1, h2, Function.comp_apply, h3, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact Real.fourier_comp_linearIsometry Q (φ : E → ℂ) ξ

private lemma ofReal_compLp_compMeasurePreserving (Q : E ≃ₗᵢ[ℝ] E)
    (u : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp (Lp.compMeasurePreserving Q Q.measurePreserving u) =
      Lp.compMeasurePreserving Q Q.measurePreserving (Complex.ofRealCLM.compLp u) := Lp.ext <| by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp _,
    Lp.coeFn_compMeasurePreserving u Q.measurePreserving,
    Lp.coeFn_compMeasurePreserving (Complex.ofRealCLM.compLp u) Q.measurePreserving,
    Q.measurePreserving.quasiMeasurePreserving.ae (Complex.ofRealCLM.coeFn_compLp u)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, Function.comp_apply, Function.comp_apply, h4]

/-- Action of `Q : E ≃ₗᵢ[ℝ] E` on `RealFracSobolev E s` by precomposition. -/
@[expose] def RealFracSobolev.compLinearIsometry {s : ℝ} (Q : E ≃ₗᵢ[ℝ] E)
    (u : RealFracSobolev E s) : RealFracSobolev E s where
  toLp := Lp.compMeasurePreserving Q Q.measurePreserving u.toLp
  mem_sobolev := by
    rw [RealFracSobolev.memSobolev_iff_memLp_japaneseBracket_smul_fourier,
      ofReal_compLp_compMeasurePreserving, fourier_compMeasurePreserving_linearIsometry]
    refine (((RealFracSobolev.memSobolev_iff_memLp_japaneseBracket_smul_fourier u.toLp).mp
      u.mem_sobolev).comp_measurePreserving Q.measurePreserving).ae_eq ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving
      (𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E))
      Q.measurePreserving] with ξ hξ
    rw [Function.comp_apply, Q.norm_map ξ, hξ, Function.comp_apply]

@[simp] theorem RealFracSobolev.toLp_compLinearIsometry {s : ℝ} (Q : E ≃ₗᵢ[ℝ] E)
    (u : RealFracSobolev E s) :
    (RealFracSobolev.compLinearIsometry Q u).toLp =
      Lp.compMeasurePreserving Q Q.measurePreserving u.toLp := rfl

private lemma weightedFourier_compLinearIsometry {s : ℝ} (hs : 0 ≤ s) (Q : E ≃ₗᵢ[ℝ] E)
    (u : RealFracSobolev E s) :
    (RealFracSobolev.compLinearIsometry Q u).weightedFourier =
      Lp.compMeasurePreserving Q Q.measurePreserving u.weightedFourier := Lp.ext <| by
  have hfour : (RealFracSobolev.compLinearIsometry Q u).fourierLp =
      Lp.compMeasurePreserving Q Q.measurePreserving u.fourierLp := by
    rw [RealFracSobolev.fourierLp_def, RealFracSobolev.toLp_compLinearIsometry,
      ofReal_compLp_compMeasurePreserving, fourier_compMeasurePreserving_linearIsometry,
      RealFracSobolev.fourierLp_def]
  filter_upwards [RealFracSobolev.weightedFourier_ae hs (RealFracSobolev.compLinearIsometry Q u),
    Lp.coeFn_compMeasurePreserving u.weightedFourier Q.measurePreserving,
    Q.measurePreserving.quasiMeasurePreserving.ae (RealFracSobolev.weightedFourier_ae hs u),
    Lp.coeFn_compMeasurePreserving u.fourierLp Q.measurePreserving] with ξ h1 h2 h3 h4
  rw [h1, hfour, h4, h2, Function.comp_apply, Function.comp_apply, h3, Q.norm_map ξ]

/-- Orthogonal `O(E)`-invariance of `RealFracSobolev.fracDirichletForm`. -/
theorem RealFracSobolev.fracDirichletForm_compLinearIsometry {s : ℝ} (Q : E ≃ₗᵢ[ℝ] E)
    (u v : RealFracSobolev E s) :
    (RealFracSobolev.compLinearIsometry Q u).fracDirichletForm
        (RealFracSobolev.compLinearIsometry Q v) = u.fracDirichletForm v := by
  by_cases hs : 0 ≤ s
  · rw [RealFracSobolev.fracDirichletForm_def, RealFracSobolev.fracDirichletForm_def,
      weightedFourier_compLinearIsometry hs Q u, weightedFourier_compLinearIsometry hs Q v,
      L2.inner_def, L2.inner_def]
    congr 1
    rw [← Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding
      (fun ξ ↦ ⟪u.weightedFourier ξ, v.weightedFourier ξ⟫_ℂ)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving u.weightedFourier Q.measurePreserving,
      Lp.coeFn_compMeasurePreserving v.weightedFourier Q.measurePreserving] with ξ h1 h2
    rw [h1, h2]; rfl
  · simp [RealFracSobolev.fracDirichletForm_def,
      RealFracSobolev.weightedFourier_of_neg (not_le.mp hs)]

/-- Orthogonal `O(E)`-invariance of `RealFracSobolev.fracSeminormSq`. -/
theorem RealFracSobolev.fracSeminormSq_compLinearIsometry {s : ℝ} (Q : E ≃ₗᵢ[ℝ] E)
    (u : RealFracSobolev E s) :
    (RealFracSobolev.compLinearIsometry Q u).fracSeminormSq = u.fracSeminormSq := by
  rw [RealFracSobolev.fracSeminormSq_def, RealFracSobolev.fracSeminormSq_def]
  exact RealFracSobolev.fracDirichletForm_compLinearIsometry Q u u

variable {s : ℝ} (α : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (Q : E ≃ₗᵢ[ℝ] E)
  (u v : W1p (volume : Measure E) (⊤ : Opens E) 2)

/-- Compatibility of `W1p.toRealFracSobolev` with orthogonal precomposition. -/
theorem W1p.toRealFracSobolev_compAffineIsometryEquivL :
    W1p.toRealFracSobolev hs0 hs1
        (W1p.compAffineIsometryEquivL Q.toAffineIsometryEquiv (by simp) u) =
      RealFracSobolev.compLinearIsometry Q (W1p.toRealFracSobolev hs0 hs1 u) := by
  refine RealFracSobolev.ext (Lp.ext ?_)
  have hval := (ae_restrict_iff' (⊤ : Opens E).isOpen.measurableSet).mp
    (W1p.value_compAffineIsometryEquivL_ae (p := 2) (U := (⊤ : Opens E)) (V := (⊤ : Opens E))
      Q.toAffineIsometryEquiv (by simp) u)
  filter_upwards [hval,
    Lp.coeFn_compMeasurePreserving (W1p.toRealFracSobolev hs0 hs1 u).toLp Q.measurePreserving]
    with x hx1 hx2
  rw [W1p.toLp_toRealFracSobolev_apply, RealFracSobolev.toLp_compLinearIsometry, hx2,
    Function.comp_apply, W1p.toLp_toRealFracSobolev_apply]
  exact hx1 (Set.mem_univ x)

/-- Orthogonal `O(E)`-invariance of `fracDirichletForm` on `W1p volume ⊤ 2`. -/
theorem W1p.fracDirichletForm_compAffineIsometryEquivL :
    (W1p.toRealFracSobolev hs0 hs1
        (W1p.compAffineIsometryEquivL Q.toAffineIsometryEquiv (by simp) u)).fracDirichletForm
      (W1p.toRealFracSobolev hs0 hs1
        (W1p.compAffineIsometryEquivL Q.toAffineIsometryEquiv (by simp) v)) =
      (W1p.toRealFracSobolev hs0 hs1 u).fracDirichletForm (W1p.toRealFracSobolev hs0 hs1 v) := by
  rw [W1p.toRealFracSobolev_compAffineIsometryEquivL,
    W1p.toRealFracSobolev_compAffineIsometryEquivL,
    RealFracSobolev.fracDirichletForm_compLinearIsometry]

/-- Orthogonal `O(E)`-invariance of `fracSeminormSq` on `W1p volume ⊤ 2`. -/
theorem W1p.fracSeminormSq_compAffineIsometryEquivL :
    (W1p.toRealFracSobolev hs0 hs1
        (W1p.compAffineIsometryEquivL Q.toAffineIsometryEquiv (by simp) u)).fracSeminormSq =
      (W1p.toRealFracSobolev hs0 hs1 u).fracSeminormSq := by
  rw [RealFracSobolev.fracSeminormSq_def, RealFracSobolev.fracSeminormSq_def]
  exact W1p.fracDirichletForm_compAffineIsometryEquivL hs0 hs1 Q u u

private lemma inner_gradient_compAffineIsometryEquivL :
    ⟪W1p.gradient (W1p.compAffineIsometryEquivL (U := (⊤ : Opens E)) (V := (⊤ : Opens E))
        Q.toAffineIsometryEquiv (by simp) u),
      W1p.gradient (W1p.compAffineIsometryEquivL (U := (⊤ : Opens E)) (V := (⊤ : Opens E))
        Q.toAffineIsometryEquiv (by simp) v)⟫_ℝ = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  set T := W1p.compAffineIsometryEquivL (p := 2) (U := (⊤ : Opens E)) (V := (⊤ : Opens E))
    Q.toAffineIsometryEquiv (by simp)
  rw [L2.inner_def, L2.inner_def]; simp only [Opens.coe_top, Measure.restrict_univ]
  have hu := (ae_restrict_iff' (⊤ : Opens E).isOpen.measurableSet).mp
    (W1p.gradient_compAffineIsometryEquivL_ae (p := 2) (U := (⊤ : Opens E)) (V := (⊤ : Opens E))
      Q.toAffineIsometryEquiv (by simp) u)
  have hv := (ae_restrict_iff' (⊤ : Opens E).isOpen.measurableSet).mp
    (W1p.gradient_compAffineIsometryEquivL_ae (p := 2) (U := (⊤ : Opens E)) (V := (⊤ : Opens E))
      Q.toAffineIsometryEquiv (by simp) v)
  have h1 : ∫ x : E, ⟪W1p.gradient (T u) x, W1p.gradient (T v) x⟫_ℝ =
      ∫ x : E, ⟪W1p.gradient u (Q x), W1p.gradient v (Q x)⟫_ℝ :=
    integral_congr_ae (hu.mp (hv.mono fun x hxv hxu ↦ by
      dsimp only [T]; rw [hxu (Set.mem_univ x), hxv (Set.mem_univ x)]; simp))
  rw [h1]
  exact Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding
    (fun x ↦ ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ)

/-- Orthogonal `O(E)`-invariance of `mixedDirichletForm`. -/
theorem mixedDirichletForm_compAffineIsometryEquivL :
    mixedDirichletForm α hs0 hs1
        (W1p.compAffineIsometryEquivL Q.toAffineIsometryEquiv (by simp) u)
        (W1p.compAffineIsometryEquivL Q.toAffineIsometryEquiv (by simp) v) =
      mixedDirichletForm α hs0 hs1 u v := by
  rw [mixedDirichletForm_def, mixedDirichletForm_def, inner_gradient_compAffineIsometryEquivL,
    W1p.fracDirichletForm_compAffineIsometryEquivL]

/-- Orthogonal `O(E)`-invariance of `mixedSeminormSq`. -/
theorem mixedSeminormSq_compAffineIsometryEquivL :
    mixedSeminormSq α hs0 hs1
        (W1p.compAffineIsometryEquivL Q.toAffineIsometryEquiv (by simp) u) =
      mixedSeminormSq α hs0 hs1 u :=
  mixedDirichletForm_compAffineIsometryEquivL α hs0 hs1 Q u u

end OrthogonalInvariance

end TauCeti
