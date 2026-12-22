module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatKernelHormander
public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatResolventKernel
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCalderonZygmund
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform `Lᵖ` Boundedness for the Heat Resolvent Hessian Multiplier

Combines the parabolic Calderón–Zygmund theorem (`ParabolicCalderonZygmund`), the uniform-in-`λ`
parabolic Hörmander condition (`HeatKernelHormander`), and the space-time `L²` Fourier multiplier
representation (`HeatResolventKernel`) via time-reflection adjoint duality to establish
uniform-in-`λ` `Lᵖ` boundedness (`1 < p < ∞`) of `∂_v ∂_w (∂_t + λ - Δ)^{-1}`
(`exists_heatResolventHessOp_lp`).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set TauCeti Real
open scoped Convolution ENNReal FourierTransform InnerProductSpace NNReal Topology

/-! ### Time reflection, adjoint cancellation, and uniform `Lᵖ` boundedness -/

section ParabolicStrongTypeOp

variable {N : ℕ}

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private abbrev ST (N : ℕ) := WithLp 2 (Euc N × ℝ)

/-- Measure-preserving bijection `ParabolicPoint (Fin N) → WithLp 2 (Euc N × ℝ)`. -/
private def parabolicToST (N : ℕ) (p : ParabolicPoint (Fin N)) : ST N :=
  WithLp.toLp 2 (WithLp.toLp 2 p.space, p.time)

/-- Inverse bijection `WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) → ParabolicPoint (Fin N)`. -/
private def stToParabolic (N : ℕ) (z : ST N) : ParabolicPoint (Fin N) :=
  ⟨WithLp.ofLp (WithLp.ofLp z).1, (WithLp.ofLp z).2⟩

private lemma measurePreserving_parabolicToST (N : ℕ) :
    MeasurePreserving (parabolicToST N) (volume : Measure (ParabolicPoint (Fin N)))
      (volume : Measure (ST N)) := by
  have h1 : MeasurePreserving (fun p : (Fin N → ℝ) × ℝ => (WithLp.toLp 2 p.1, p.2))
      (volume : Measure ((Fin N → ℝ) × ℝ)) (volume : Measure (Euc N × ℝ)) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (PiLp.volume_preserving_toLp (Fin N)).prod (MeasurePreserving.id volume)
  exact (WithLp.volume_preserving_toLp (U := Euc N) (V := ℝ)).comp
    (h1.comp (ParabolicPoint.measurePreserving_toProd (ι := Fin N)))

private lemma measurePreserving_stToParabolic (N : ℕ) :
    MeasurePreserving (stToParabolic N) (volume : Measure (ST N))
      (volume : Measure (ParabolicPoint (Fin N))) := by
  have h1 : MeasurePreserving (fun p : Euc N × ℝ => (WithLp.ofLp p.1, p.2))
      (volume : Measure (Euc N × ℝ)) (volume : Measure ((Fin N → ℝ) × ℝ)) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (PiLp.volume_preserving_ofLp (Fin N)).prod (MeasurePreserving.id volume)
  exact (ParabolicPoint.measurePreserving_symm_toProd (ι := Fin N)).comp
    (h1.comp (WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)))

/-- Transport isometric equivalence `Lp F p (ParabolicPoint (Fin N)) ≃ₗᵢ[𝕜] Lp F p (ST N)`. -/
private def lpParabolicEquivST (N : ℕ) (𝕜 F : Type*) [NormedRing 𝕜] [NormedAddCommGroup F]
    [Module 𝕜 F] [IsBoundedSMul 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp F p (volume : Measure (ParabolicPoint (Fin N))) ≃ₗᵢ[𝕜]
      Lp F p (volume : Measure (ST N)) :=
  Lp.compMeasurePreservingₗᵢEquiv 𝕜 (measurePreserving_stToParabolic N)
    (measurePreserving_parabolicToST N) (Eventually.of_forall fun _ => rfl)

/-- Transport isometric equivalence `Lp F p (Euc N × ℝ) ≃ₗᵢ[𝕜] Lp F p (ST N)`. -/
private def lpProdEquivST (N : ℕ) (𝕜 F : Type*) [NormedRing 𝕜] [NormedAddCommGroup F]
    [Module 𝕜 F] [IsBoundedSMul 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp F p (volume : Measure (Euc N × ℝ)) ≃ₗᵢ[𝕜] Lp F p (volume : Measure (ST N)) :=
  Lp.compMeasurePreservingₗᵢEquiv 𝕜 (WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ))
    (WithLp.volume_preserving_toLp (U := Euc N) (V := ℝ)) (Eventually.of_forall fun _ => rfl)

private lemma coeFn_lpParabolicEquivST (N : ℕ) (𝕜 F : Type*) [NormedRing 𝕜]
    [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp F p (volume : Measure (ParabolicPoint (Fin N)))) :
    (lpParabolicEquivST N 𝕜 F p f : ST N → F) =ᵐ[volume] fun z => f (stToParabolic N z) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 (measurePreserving_stToParabolic N)
    (measurePreserving_parabolicToST N) (Eventually.of_forall fun _ => rfl) f

private lemma coeFn_lpParabolicEquivST_symm (N : ℕ) (𝕜 F : Type*) [NormedRing 𝕜]
    [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp F p (volume : Measure (ST N))) :
    ((lpParabolicEquivST N 𝕜 F p).symm g : ParabolicPoint (Fin N) → F) =ᵐ[volume]
      fun q => g (parabolicToST N q) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm 𝕜 (measurePreserving_stToParabolic N)
    (measurePreserving_parabolicToST N) (Eventually.of_forall fun _ => rfl) g

private lemma coeFn_lpProdEquivST (N : ℕ) (𝕜 F : Type*) [NormedRing 𝕜]
    [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp F p (volume : Measure (Euc N × ℝ))) :
    (lpProdEquivST N 𝕜 F p f : ST N → F) =ᵐ[volume] fun z => f (WithLp.ofLp z) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 (WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ))
    (WithLp.volume_preserving_toLp (U := Euc N) (V := ℝ)) (Eventually.of_forall fun _ => rfl) f

private lemma coeFn_lpProdEquivST_symm (N : ℕ) (𝕜 F : Type*) [NormedRing 𝕜]
    [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp F p (volume : Measure (ST N))) :
    ((lpProdEquivST N 𝕜 F p).symm g : Euc N × ℝ → F) =ᵐ[volume]
      fun z => g (WithLp.toLp 2 z) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm 𝕜
    (WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ))
    (WithLp.volume_preserving_toLp (U := Euc N) (V := ℝ)) (Eventually.of_forall fun _ => rfl) g

/-- Real and complex adjoints agree on `Lp ℂ 2 μ` for any `ℂ`-linear bounded operator. -/
private lemma adjoint_restrictScalars_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    ContinuousLinearMap.adjoint (A.restrictScalars ℝ) =
      (ContinuousLinearMap.adjoint A).restrictScalars ℝ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f g => ?_).symm
  have hinner : ∀ u v : Lp ℂ 2 μ, inner ℝ u v = (inner ℂ u v).re := fun u v => by
    rw [L2.inner_def, L2.inner_def]
    change _ = Complex.reCLM (∫ a, inner ℂ (u a) (v a) ∂μ)
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u v)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [Complex.inner, RCLike.inner_apply]
  rw [hinner, hinner]
  exact congrArg Complex.re (ContinuousLinearMap.adjoint_inner_left A g f)

/-- Time reflection on `ST N = WithLp 2 (Euc N × ℝ)`. -/
private def timeReflectST (N : ℕ) (z : ST N) : ST N :=
  WithLp.toLp 2 ((WithLp.ofLp z).1, -(WithLp.ofLp z).2)

/-- Time reflection on `ParabolicPoint (Fin N)`. -/
private def timeReflectP (N : ℕ) (p : ParabolicPoint (Fin N)) : ParabolicPoint (Fin N) :=
  ⟨p.space, -p.time⟩

private lemma measurePreserving_timeReflectST (N : ℕ) :
    MeasurePreserving (timeReflectST N) (volume : Measure (ST N)) (volume : Measure (ST N)) := by
  have h1 : MeasurePreserving (fun p : Euc N × ℝ => (p.1, -p.2))
      (volume : Measure (Euc N × ℝ)) (volume : Measure (Euc N × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  exact (WithLp.volume_preserving_toLp (U := Euc N) (V := ℝ)).comp
    (h1.comp (WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)))

private lemma measurePreserving_timeReflectP (N : ℕ) :
    MeasurePreserving (timeReflectP N) (volume : Measure (ParabolicPoint (Fin N)))
      (volume : Measure (ParabolicPoint (Fin N))) := by
  have h1 : MeasurePreserving (fun p : (Fin N → ℝ) × ℝ => (p.1, -p.2))
      (volume : Measure ((Fin N → ℝ) × ℝ)) (volume : Measure ((Fin N → ℝ) × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  exact (ParabolicPoint.measurePreserving_symm_toProd (ι := Fin N)).comp
    (h1.comp (ParabolicPoint.measurePreserving_toProd (ι := Fin N)))

private lemma isometry_timeReflectP (N : ℕ) : Isometry (timeReflectP N) := by
  intro z w
  rw [edist_dist, edist_dist]
  congr 1
  simp only [ParabolicPoint.dist_eq, timeReflectP]
  congr 2; rw [neg_sub_neg, abs_sub_comm]

private lemma timeReflectST_invol (N : ℕ) (z : ST N) :
    timeReflectST N (timeReflectST N z) = z := by
  apply (WithLp.equiv 2 (Euc N × ℝ)).injective
  ext <;> simp [timeReflectST]

/-- Time reflection unitary operator on `Lp ℂ 2 (ST N)`. -/
private def timeReflectLpST (N : ℕ) :
    Lp ℂ 2 (volume : Measure (ST N)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ST N)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_timeReflectST N)
    (measurePreserving_timeReflectST N)
    (Eventually.of_forall fun z => timeReflectST_invol N z)

private lemma coeFn_timeReflectLpST (N : ℕ) (f : Lp ℂ 2 (volume : Measure (ST N))) :
    (timeReflectLpST N f : ST N → ℂ) =ᵐ[volume] fun z => f (timeReflectST N z) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_timeReflectST N)
    (measurePreserving_timeReflectST N) (Eventually.of_forall fun z => timeReflectST_invol N z) f

/-- Time reflection commutes with the `L²` Fourier transform on `ST N`. -/
private lemma fourier_timeReflectLpST (N : ℕ) (f : Lp ℂ 2 (volume : Measure (ST N))) :
    𝓕 (timeReflectLpST N f) = timeReflectLpST N (𝓕 f) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ST N) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) f ?_ fun φ => ?_
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ (ST N) ℂ).continuous.comp (timeReflectLpST N).continuous)
      ((timeReflectLpST N).continuous.comp (Lp.fourierTransformₗᵢ (ST N) ℂ).continuous)
  · have hJ_mp := measurePreserving_timeReflectST N
    have hJ_inv : ∀ z : ST N, timeReflectST N (timeReflectST N z) = z := timeReflectST_invol N
    have hinner : ∀ x ξ : ST N, inner ℝ (timeReflectST N x) ξ = inner ℝ x (timeReflectST N ξ) :=
      fun x ξ => by simp [timeReflectST, WithLp.prod_inner_apply]
    have hL1 : Integrable (fun z : ST N => φ (timeReflectST N z)) (volume : Measure (ST N)) :=
      hJ_mp.integrable_comp_of_integrable φ.integrable
    have hL2 : MemLp (fun z : ST N => φ (timeReflectST N z)) 2 (volume : Measure (ST N)) :=
      (φ.memLp 2 (by simp)).comp_measurePreserving hJ_mp
    have hclass : timeReflectLpST N (φ.toLp 2) = hL2.toLp (fun z => φ (timeReflectST N z)) := by
      apply Lp.ext
      filter_upwards [coeFn_timeReflectLpST N (φ.toLp 2),
        hJ_mp.quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp (p := 2) (by simp) volume),
        hL2.coeFn_toLp]
        with z h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
    change 𝓕 (timeReflectLpST N (φ.toLp 2)) = timeReflectLpST N (𝓕 (φ.toLp 2))
    rw [hclass, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [hL1.coeFn_fourier_toLp hL2,
      coeFn_timeReflectLpST N ((𝓕 φ).toLp 2 volume),
      hJ_mp.quasiMeasurePreserving.ae_eq_comp ((𝓕 φ).coeFn_toLp (p := 2) (by simp) volume)]
      with ξ h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, h2, h3, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    have hme : MeasurableEmbedding (timeReflectST N) :=
      MeasurableEquiv.measurableEmbedding
        { toFun := timeReflectST N
          invFun := timeReflectST N
          left_inv := hJ_inv
          right_inv := hJ_inv
          measurable_toFun := hJ_mp.measurable
          measurable_invFun := hJ_mp.measurable }
    rw [← hJ_mp.integral_comp hme (fun z => 𝐞 (-inner ℝ z (timeReflectST N ξ)) • φ z)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hinner, hJ_inv]

/-- Conjugating `heatResolventHessSymbolLp • ·` by time reflection yields `star m • ·`. -/
private lemma timeReflectLpST_lpSMul_eq_star {lam : ℝ} (hlam : 0 < lam) (v w : Euc N)
    (g : Lp ℂ 2 (volume : Measure (ST N))) :
    timeReflectLpST N (heatResolventHessSymbolLp hlam v w • timeReflectLpST N g) =
      star (heatResolventHessSymbolLp hlam v w) • g := by
  apply Lp.ext
  have hJ_mp := measurePreserving_timeReflectST N
  have hJ_inv : ∀ z : ST N, timeReflectST N (timeReflectST N z) = z := timeReflectST_invol N
  let m := heatResolventHessSymbolLp hlam v w
  filter_upwards [
    coeFn_timeReflectLpST N (m • timeReflectLpST N g),
    hJ_mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) m (timeReflectLpST N g)),
    hJ_mp.quasiMeasurePreserving.ae_eq_comp (coeFn_heatResolventHessSymbolLp hlam v w),
    Lp.coeFn_lpSMul (r := 2) (star m) g,
    Lp.coeFn_star m,
    coeFn_heatResolventHessSymbolLp hlam v w,
    hJ_mp.quasiMeasurePreserving.ae_eq_comp (coeFn_timeReflectLpST N g)]
    with ξ h1 h2 h3 h4 h5 h6 h7
  simp only [Function.comp_apply, Pi.smul_apply', Pi.mul_apply, Pi.star_apply,
    smul_eq_mul] at h2 h3 h4 h5 h7
  have h7' : (timeReflectLpST N g) (timeReflectST N ξ) = g ξ :=
    h7.trans (congrArg (g : ST N → ℂ) (hJ_inv ξ))
  have hsym : heatResolventHessSymbol lam v w (timeReflectST N ξ) =
      star (heatResolventHessSymbol lam v w ξ) := by
    rw [heatResolventHessSymbol_apply, heatResolventHessSymbol_apply]
    have hJ1 : (WithLp.ofLp (timeReflectST N ξ)).1 = (WithLp.ofLp ξ).1 := rfl
    have hJ2 : (WithLp.ofLp (timeReflectST N ξ)).2 = -(WithLp.ofLp ξ).2 := rfl
    rw [hJ1, hJ2]
    simp only [star_div₀, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  calc (timeReflectLpST N (m • timeReflectLpST N g)) ξ
      = (m • timeReflectLpST N g) (timeReflectST N ξ) := h1
    _ = m (timeReflectST N ξ) * (timeReflectLpST N g) (timeReflectST N ξ) := h2
    _ = heatResolventHessSymbol lam v w (timeReflectST N ξ) * g ξ := by rw [h3, h7']
    _ = star (heatResolventHessSymbol lam v w ξ) * g ξ := by rw [hsym]
    _ = (star m) ξ * g ξ := by rw [h5, h6]
    _ = (star m • g) ξ := h4.symm

/-- The `ℂ`-adjoint of `heatResolventHessOpL2` is its conjugate by time reflection `J`. -/
private lemma adjoint_heatResolventHessOpL2 {lam : ℝ} (hlam : 0 < lam) (v w : Euc N) :
    ContinuousLinearMap.adjoint (heatResolventHessOpL2 hlam v w) =
      (timeReflectLpST N).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        heatResolventHessOpL2 hlam v w ∘L
        (timeReflectLpST N).toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [heatResolventHessOpL2_eq, Lp.adjoint_fourierMultiplierCLM]
  refine (Lp.eq_fourierMultiplierCLM_iff.mpr fun f => ?_).symm
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe]
  rw [fourier_timeReflectLpST, Lp.fourier_fourierMultiplierCLM]
  refine Eq.trans (congrArg (timeReflectLpST N)
    (congrArg (heatResolventHessSymbolLp hlam v w • ·) (fourier_timeReflectLpST N f))) ?_
  exact timeReflectLpST_lpSMul_eq_star hlam v w (𝓕 f)

/-- Transported `L²` operator on `ParabolicPoint (Fin N)`. -/
private def heatResolventHessOpP {lam : ℝ} (hlam : 0 < lam) (v w : Euc N) :
    Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N))) :=
  (lpParabolicEquivST N ℂ ℂ 2).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    heatResolventHessOpL2 hlam v w ∘L
    (lpParabolicEquivST N ℂ ℂ 2).toContinuousLinearEquiv.toContinuousLinearMap

/-- Off-support kernel representation of `heatResolventHessOpP` on `ParabolicPoint (Fin N)`. -/
private lemma heatResolventHessOpP_kernel_rep {lam : ℝ} (hlam : 0 < lam) (v w : Euc N)
    (b : Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N))))
    (y : ParabolicPoint (Fin N)) (r : ℝ)
    (hsupp : ∀ᵐ z, z ∉ closedBall y r → b z = 0) :
    ∀ᵐ z, z ∉ closedBall y r →
      heatResolventHessOpP hlam v w b z =
        ∫ u, (heatResolventHessKernel lam v w
          (WithLp.toLp 2 (z.space - u.space), z.time - u.time) : ℝ) • b u := by
  set U := lpParabolicEquivST N ℂ ℂ 2
  set bZ : Lp ℂ 2 (volume : Measure (ST N)) := U b
  have hlim_Z := tendsto_convolutionLp_heatResolventHessKernelTrunc hlam v w bZ
  have hlim_P : Tendsto (fun n : ℕ =>
      U.symm (convolutionLp (F := ℂ) ENNReal.ofNat_ne_top
        (fun z : ST N =>
          heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp z))
        (volume : Measure (ST N)) bZ))
      atTop (𝓝 (heatResolventHessOpP hlam v w b)) :=
    (U.symm.continuous.tendsto _).comp hlim_Z
  obtain ⟨ns, hns, hae_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim_P).exists_seq_tendsto_ae
  have hb_L1 : Integrable (b : ParabolicPoint (Fin N) → ℂ) volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall y r)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    exact IntegrableOn.integrable_of_ae_notMem_eq_zero
      (((Lp.memLp b).restrict _).integrable one_le_two) hsupp
  -- Almost-everywhere convolution formula for each truncated operator on `ParabolicPoint`.
  have htrunc_ae : ∀ᵐ z ∂(volume : Measure (ParabolicPoint (Fin N))), ∀ n : ℕ,
      U.symm (convolutionLp (F := ℂ) ENNReal.ofNat_ne_top
        (fun q : ST N =>
          heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp q))
        (volume : Measure (ST N)) bZ) z =
      ∫ u, (heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w
        (WithLp.toLp 2 (z.space - u.space), z.time - u.time) : ℝ) • b u := by
    refine ae_all_iff.mpr fun n => ?_
    have hn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hk : Integrable (fun q : ST N =>
        heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp q))
        (volume : Measure (ST N)) :=
      (WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)).integrable_comp_of_integrable
        (integrable_heatResolventHessKernelTrunc hlam hn v w)
    have hconv := convolutionLp_ae_eq_convolution (F := ℂ) (p := 2) ENNReal.ofNat_ne_top hk
      (Lp.memLp bZ)
    rw [Lp.toLp_coeFn] at hconv
    have hmp_to := measurePreserving_parabolicToST N
    have hmp_of := measurePreserving_stToParabolic N
    have hme_to : MeasurableEmbedding (parabolicToST N) :=
      MeasurableEquiv.measurableEmbedding
        { toFun := parabolicToST N
          invFun := stToParabolic N
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          measurable_toFun := hmp_to.measurable
          measurable_invFun := hmp_of.measurable }
    filter_upwards [
      coeFn_lpParabolicEquivST_symm N ℂ ℂ 2
        (convolutionLp (F := ℂ) ENNReal.ofNat_ne_top
          (fun q : ST N =>
            heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp q))
          (volume : Measure (ST N)) bZ),
      hmp_to.quasiMeasurePreserving.ae_eq_comp hconv] with z h1 h2
    simp only [Function.comp_apply] at h2
    rw [h1, h2, convolution_eq_swap]
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [← hmp_to.integral_comp hme_to]
    refine integral_congr_ae ?_
    filter_upwards [hmp_to.quasiMeasurePreserving.ae_eq_comp
      (coeFn_lpParabolicEquivST N ℂ ℂ 2 b)] with u hu
    simp only [Function.comp_apply] at hu
    change _ • (lpParabolicEquivST N ℂ ℂ 2 b) (parabolicToST N u) = _
    rw [hu]
    congr 1
  obtain ⟨C_off, hC_off0, hC_off⟩ := exists_bound_heatResolventHessKernel_off_origin N
  filter_upwards [hae_lim, htrunc_ae] with z hz_lim hz_trunc hz_out
  have hδ : 0 < dist z y - r := by
    rw [mem_closedBall, not_le] at hz_out; linarith
  set δ := dist z y - r
  set M : ℝ := C_off * ‖v‖ * ‖w‖ * (δ ^ (-((N : ℝ) + 2)) + (2 * δ ^ 2) ^ (-((N : ℝ) + 2) / 2))
  -- Apply dominated convergence along the subsequence `ns`.
  have hdct : Tendsto (fun k : ℕ =>
      ∫ u, (heatResolventHessKernelTrunc lam ((ns k : ℝ) + 1)⁻¹ v w
        (WithLp.toLp 2 (z.space - u.space), z.time - u.time) : ℝ) • b u)
      atTop (𝓝 (∫ u, (heatResolventHessKernel lam v w
        (WithLp.toLp 2 (z.space - u.space), z.time - u.time) : ℝ) • b u)) := by
    refine tendsto_integral_of_dominated_convergence (fun u => M * ‖b u‖) ?_
      (hb_L1.norm.const_mul M) ?_ ?_
    · intro k
      have hmeas_k : Measurable (fun u : ParabolicPoint (Fin N) =>
          heatResolventHessKernelTrunc lam ((ns k : ℝ) + 1)⁻¹ v w
            (WithLp.toLp 2 (z.space - u.space), z.time - u.time)) := by
        refine (measurable_heatResolventHessKernelTrunc lam (by positivity) v w).comp ?_
        have hsp : Measurable (fun u : ParabolicPoint (Fin N) =>
            WithLp.toLp 2 (z.space - u.space)) :=
          (PiLp.volume_preserving_toLp (Fin N)).measurable.comp
            (measurable_const.sub
              (ParabolicPoint.measurePreserving_toProd (ι := Fin N)).measurable.fst)
        have htm : Measurable (fun u : ParabolicPoint (Fin N) => z.time - u.time) :=
          measurable_const.sub
            (ParabolicPoint.measurePreserving_toProd (ι := Fin N)).measurable.snd
        exact hsp.prodMk htm
      exact hmeas_k.aestronglyMeasurable.smul (Lp.aestronglyMeasurable b)
    · intro k
      filter_upwards [hsupp] with u hu
      by_cases hu_mem : u ∈ closedBall y r
      · have hdist_zu : δ ≤ dist z u := by
          have htri := dist_triangle z u y
          have huy : dist u y ≤ r := mem_closedBall.mp hu_mem
          linarith
        have hmax : δ ≤ max ‖WithLp.ofLp (WithLp.toLp 2 (z.space - u.space))‖
            (Real.sqrt (|z.time - u.time| / 2)) := by
          simpa [ParabolicPoint.dist_eq, dist_eq_norm] using hdist_zu
        have htrunc_le : ‖heatResolventHessKernelTrunc lam ((ns k : ℝ) + 1)⁻¹ v w
            (WithLp.toLp 2 (z.space - u.space), z.time - u.time)‖ ≤
            ‖heatResolventHessKernel lam v w
              (WithLp.toLp 2 (z.space - u.space), z.time - u.time)‖ := by
          simp only [heatResolventHessKernelTrunc_apply, heatResolventHessKernel_apply]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 (lt_trans (by positivity) h1)
          · rw [norm_zero]; exact norm_nonneg _
          · exact le_rfl
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right
          (htrunc_le.trans (hC_off hlam v w hδ _ _ hmax)) (norm_nonneg _)
      · rw [hu hu_mem, smul_zero, norm_zero, mul_zero]
    · filter_upwards with u
      by_cases ht : 0 < z.time - u.time
      · have hev : ∀ᶠ k in atTop, ((ns k : ℝ) + 1)⁻¹ < z.time - u.time := by
          have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
            simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have hlim0 : Tendsto (fun k : ℕ => ((ns k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            h0.comp hns.tendsto_atTop
          exact hlim0.eventually (gt_mem_nhds ht)
        refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
        simp only [heatResolventHessKernelTrunc_apply, heatResolventHessKernel_apply,
          hk, ht, ↓reduceIte]
      · refine tendsto_const_nhds.congr fun k => ?_
        have hnot : ¬ ((ns k : ℝ) + 1)⁻¹ < z.time - u.time := by
          have : (0 : ℝ) < ((ns k : ℝ) + 1)⁻¹ := by positivity
          linarith
        simp only [heatResolventHessKernelTrunc_apply, heatResolventHessKernel_apply,
          hnot, ht, ↓reduceIte]
  have hcomp : Tendsto (fun k : ℕ =>
      ∫ u, (heatResolventHessKernelTrunc lam ((ns k : ℝ) + 1)⁻¹ v w
        (WithLp.toLp 2 (z.space - u.space), z.time - u.time) : ℝ) • b u)
      atTop (𝓝 (heatResolventHessOpP hlam v w b z)) :=
    hz_lim.congr fun k => hz_trunc (ns k)
  exact tendsto_nhds_unique hcomp hdct

/-- Parabolic cancellation for `heatResolventHessOpP` when `‖v‖ ≤ 1` and `‖w‖ ≤ 1`. -/
private lemma heatResolventHessOpP_cancellation (N : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧
      ∀ {lam : ℝ} (hlam : 0 < lam) {v w : Euc N}, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        ∀ (b : Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N))))
          (y : ParabolicPoint (Fin N)) (r : ℝ),
          (∀ᵐ z, z ∉ closedBall y r → b z = 0) → ∫ z, b z = 0 →
            ∫⁻ z in (closedBall y (2 * r))ᶜ,
              ‖(heatResolventHessOpP hlam v w).restrictScalars ℝ b z‖ₑ ≤
              B * ∫⁻ z, ‖b z‖ₑ := by
  obtain ⟨B, hB_ne, hB⟩ := exists_heatResolventHessKernel_hormander N
  refine ⟨B, hB_ne, fun {lam} hlam {v w} hv hw b y r hsupp hmean => ?_⟩
  let ker : ParabolicPoint (Fin N) → ParabolicPoint (Fin N) → ℂ →L[ℝ] ℂ :=
    fun z u => (heatResolventHessKernel lam v w
      (WithLp.toLp 2 (z.space - u.space), z.time - u.time) : ℝ) •
        ContinuousLinearMap.id ℝ ℂ
  have hker_meas : StronglyMeasurable (Function.uncurry ker) := by
    have hscalar : Measurable (fun p : ParabolicPoint (Fin N) × ParabolicPoint (Fin N) =>
        heatResolventHessKernel lam v w
          (WithLp.toLp 2 (p.1.space - p.2.space), p.1.time - p.2.time)) := by
      refine (measurable_heatResolventHessKernel lam v w).comp ?_
      have hsp : Measurable (fun p : ParabolicPoint (Fin N) × ParabolicPoint (Fin N) =>
          WithLp.toLp 2 (p.1.space - p.2.space)) :=
        (PiLp.volume_preserving_toLp (Fin N)).measurable.comp
          ((((ParabolicPoint.measurePreserving_toProd (ι := Fin N)).measurable.fst).comp
              measurable_fst).sub
            (((ParabolicPoint.measurePreserving_toProd (ι := Fin N)).measurable.fst).comp
              measurable_snd))
      have htm : Measurable (fun p : ParabolicPoint (Fin N) × ParabolicPoint (Fin N) =>
          p.1.time - p.2.time) :=
        (((ParabolicPoint.measurePreserving_toProd (ι := Fin N)).measurable.snd).comp
            measurable_fst).sub
          (((ParabolicPoint.measurePreserving_toProd (ι := Fin N)).measurable.snd).comp
            measurable_snd)
      exact hsp.prodMk htm
    exact (hscalar.smul measurable_const).stronglyMeasurable
  have hBker : ∀ y₁ y₂ : ParabolicPoint (Fin N),
      ∫⁻ x in {x | 2 * dist y₁ y₂ < dist x y₂}, ‖ker x y₁ - ker x y₂‖ₑ ≤ B := by
    intro y₁ y₂
    refine (lintegral_mono fun x => ?_).trans (hB hlam hv hw y₁ y₂)
    have hsub : ker x y₁ - ker x y₂ =
        (heatResolventHessKernel lam v w
            (WithLp.toLp 2 (x.space - y₁.space), x.time - y₁.time) -
          heatResolventHessKernel lam v w
            (WithLp.toLp 2 (x.space - y₂.space), x.time - y₂.time)) •
          ContinuousLinearMap.id ℝ ℂ := by
      simp [ker, sub_smul]
    rw [hsub, eNorm_smul, show ‖ContinuousLinearMap.id ℝ ℂ‖ₑ = 1 by
      rw [← ofReal_norm, ContinuousLinearMap.norm_id, ENNReal.ofReal_one], mul_one]
  have hrep : ∀ (b' : Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N))))
      (y' : ParabolicPoint (Fin N)) (r' : ℝ),
      (∀ᵐ z, z ∉ closedBall y' r' → b' z = 0) →
        ∀ᵐ z, z ∉ closedBall y' r' →
          (heatResolventHessOpP hlam v w).restrictScalars ℝ b' z = ∫ u, ker z u (b' u) := by
    intro b' y' r' hs'
    refine (heatResolventHessOpP_kernel_rep hlam v w b' y' r' hs').mono fun z hz hz' => ?_
    exact hz hz'
  exact parabolic_cancellation_of_hormander
    ((heatResolventHessOpP hlam v w).restrictScalars ℝ) hker_meas hBker hrep b y r hsupp hmean

/-- Time reflection on `Lp ℂ 2 (ParabolicPoint (Fin N))`. -/
private def timeReflectLpP (N : ℕ) :
    Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_timeReflectP N)
    (measurePreserving_timeReflectP N)
    (Eventually.of_forall fun p => by ext <;> simp [timeReflectP])

private lemma coeFn_timeReflectLpP (N : ℕ)
    (f : Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N)))) :
    (timeReflectLpP N f : ParabolicPoint (Fin N) → ℂ) =ᵐ[volume] fun p => f (timeReflectP N p) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_timeReflectP N)
    (measurePreserving_timeReflectP N)
    (Eventually.of_forall fun p => by ext <;> simp [timeReflectP]) f

/-- The real adjoint of `heatResolventHessOpP` equals its conjugate by `timeReflectLpP`. -/
private lemma adjoint_heatResolventHessOpP_restrictScalars {lam : ℝ} (hlam : 0 < lam)
    (v w : Euc N) :
    ContinuousLinearMap.adjoint ((heatResolventHessOpP hlam v w).restrictScalars ℝ) =
      ((timeReflectLpP N).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        heatResolventHessOpP hlam v w ∘L
        (timeReflectLpP N).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ := by
  rw [adjoint_restrictScalars_eq]
  congr 1
  unfold heatResolventHessOpP
  set U := lpParabolicEquivST N ℂ ℂ 2
  set T := heatResolventHessOpL2 hlam v w
  have hU_adj : ContinuousLinearMap.adjoint U.toContinuousLinearEquiv.toContinuousLinearMap =
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    LinearIsometryEquiv.adjoint_eq_symm U
  have hUs_adj : ContinuousLinearMap.adjoint U.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      U.toContinuousLinearEquiv.toContinuousLinearMap :=
    LinearIsometryEquiv.adjoint_eq_symm U.symm
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hU_adj, hUs_adj,
    adjoint_heatResolventHessOpL2 hlam v w]
  have hconj :
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (timeReflectLpST N).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap =
      (timeReflectLpP N).toContinuousLinearEquiv.toContinuousLinearMap := by
    ext1 f
    apply Lp.ext
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
      ContinuousLinearEquiv.coe_coe]
    have hmp_to := measurePreserving_parabolicToST N
    have hmp_JS := measurePreserving_timeReflectST N
    filter_upwards [
      coeFn_lpParabolicEquivST_symm N ℂ ℂ 2 ((timeReflectLpST N) (U f)),
      hmp_to.quasiMeasurePreserving.ae_eq_comp (coeFn_timeReflectLpST N (U f)),
      (hmp_JS.comp hmp_to).quasiMeasurePreserving.ae_eq_comp
        (coeFn_lpParabolicEquivST N ℂ ℂ 2 f),
      coeFn_timeReflectLpP N f] with p h1 h2 h3 h4
    change ((lpParabolicEquivST N ℂ ℂ 2).symm ((timeReflectLpST N) (U f))) p =
      (timeReflectLpP N f) p
    rw [h1]
    simp only [Function.comp_apply] at h2 h3
    rw [h2]
    change (lpParabolicEquivST N ℂ ℂ 2 f) (timeReflectST N (parabolicToST N p)) = _
    rw [h3, h4]
    rfl
  ext1 f
  have hstep1 := congrFun (congrArg DFunLike.coe hconj) f
  have hstep2 := congrFun (congrArg DFunLike.coe hconj)
    (U.symm (T (U ((timeReflectLpP N) f))))
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe] at hstep1 hstep2 ⊢
  rw [← hstep2, ← hstep1]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Adjoint parabolic cancellation for `heatResolventHessOpP` when `‖v‖ ≤ 1` and `‖w‖ ≤ 1`. -/
private lemma heatResolventHessOpP_adj_cancellation {B : ℝ≥0∞}
    (hB : ∀ {lam : ℝ} (hlam : 0 < lam) {v w : Euc N}, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ∀ (b : Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N))))
        (y : ParabolicPoint (Fin N)) (r : ℝ),
        (∀ᵐ z, z ∉ closedBall y r → b z = 0) → ∫ z, b z = 0 →
          ∫⁻ z in (closedBall y (2 * r))ᶜ,
            ‖(heatResolventHessOpP hlam v w).restrictScalars ℝ b z‖ₑ ≤ B * ∫⁻ z, ‖b z‖ₑ)
    {lam : ℝ} (hlam : 0 < lam) {v w : Euc N} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (b : Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N))))
    (y : ParabolicPoint (Fin N)) (r : ℝ)
    (hsupp : ∀ᵐ z, z ∉ closedBall y r → b z = 0) (hmean : ∫ z, b z = 0) :
    ∫⁻ z in (closedBall y (2 * r))ᶜ,
      ‖ContinuousLinearMap.adjoint ((heatResolventHessOpP hlam v w).restrictScalars ℝ) b z‖ₑ ≤
        B * ∫⁻ z, ‖b z‖ₑ := by
  rw [adjoint_heatResolventHessOpP_restrictScalars hlam v w]
  set JP := timeReflectLpP N
  set b' := JP b
  have hmp_JP := measurePreserving_timeReflectP N
  have hiso_JP := isometry_timeReflectP N
  have hJP_inv : ∀ z : ParabolicPoint (Fin N), timeReflectP N (timeReflectP N z) = z :=
    fun z => by ext <;> simp [timeReflectP]
  have hme_JP : MeasurableEmbedding (timeReflectP N) :=
    MeasurableEquiv.measurableEmbedding
      { toFun := timeReflectP N
        invFun := timeReflectP N
        left_inv := hJP_inv
        right_inv := hJP_inv
        measurable_toFun := hmp_JP.measurable
        measurable_invFun := hmp_JP.measurable }
  have hb'_supp : ∀ᵐ z, z ∉ closedBall (timeReflectP N y) r → b' z = 0 := by
    filter_upwards [coeFn_timeReflectLpP N b,
      hmp_JP.quasiMeasurePreserving.ae hsupp] with z h1 h2 hz
    rw [h1]
    apply h2
    intro hmem
    apply hz
    rw [mem_closedBall] at hmem ⊢
    have := hiso_JP.dist_eq z (timeReflectP N y)
    rw [hJP_inv] at this
    rwa [← this]
  have hb'_mean : ∫ z, b' z = 0 := by
    rw [integral_congr_ae (coeFn_timeReflectLpP N b),
      hmp_JP.integral_comp hme_JP, hmean]
  have hb'_norm : ∫⁻ z, ‖b' z‖ₑ = ∫⁻ z, ‖b z‖ₑ := by
    rw [lintegral_congr_ae ((coeFn_timeReflectLpP N b).mono fun z hz => by rw [hz])]
    exact hmp_JP.lintegral_comp_emb hme_JP (fun z => ‖b z‖ₑ)
  have hcancel := hB hlam hv hw b' (timeReflectP N y) r hb'_supp hb'_mean
  rw [hb'_norm] at hcancel
  have hlhs : ∫⁻ z in (closedBall y (2 * r))ᶜ,
      ‖((JP.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        heatResolventHessOpP hlam v w ∘L
        JP.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ) b z‖ₑ =
      ∫⁻ q in (closedBall (timeReflectP N y) (2 * r))ᶜ,
        ‖(heatResolventHessOpP hlam v w).restrictScalars ℝ b' q‖ₑ := by
    have hpre : ∀ z : ParabolicPoint (Fin N),
        timeReflectP N z ∈ (closedBall y (2 * r))ᶜ ↔
          z ∈ (closedBall (timeReflectP N y) (2 * r))ᶜ := fun z => by
      simp only [mem_compl_iff, mem_closedBall]
      have hdist := hiso_JP.dist_eq (timeReflectP N z) y
      rw [hJP_inv] at hdist
      rw [← hdist]
    rw [← lintegral_indicator measurableSet_closedBall.compl,
      ← lintegral_indicator measurableSet_closedBall.compl,
      ← hmp_JP.lintegral_comp_emb hme_JP]
    refine lintegral_congr_ae ?_
    filter_upwards [hmp_JP.quasiMeasurePreserving.ae_eq_comp
      (coeFn_timeReflectLpP N (heatResolventHessOpP hlam v w b'))] with z hz
    simp only [Function.comp_apply] at hz
    by_cases h : z ∈ (closedBall (timeReflectP N y) (2 * r))ᶜ
    · rw [Set.indicator_of_mem ((hpre z).mpr h), Set.indicator_of_mem h]
      change ‖(timeReflectLpP N (heatResolventHessOpP hlam v w b')) (timeReflectP N z)‖ₑ = _
      rw [hz, hJP_inv]
      rfl
    · rw [Set.indicator_of_notMem (mt (hpre z).mp h), Set.indicator_of_notMem h]
  rw [hlhs]; exact hcancel

/-- Unit-vector case of `exists_heatResolventHessOp_lp`. -/
private lemma exists_heatResolventHessOp_lp_unit (N : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ} (hlam : 0 < lam) {v w : Euc N}, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        ∃ S : Lp ℝ p (volume : Measure (Euc N × ℝ)) →L[ℝ]
            Lp ℝ p (volume : Measure (Euc N × ℝ)),
          ‖S‖ ≤ C ∧
          ∀ {f : Euc N × ℝ → ℝ}
            (hf2 : MemLp (fun z : ST N => (f (WithLp.ofLp z) : ℂ)) 2 volume)
            (hfp : MemLp f p volume),
            (fun z : ST N => ((S (hfp.toLp f) (WithLp.ofLp z) : ℝ) : ℂ)) =ᵐ[volume]
              heatResolventHessOpL2 hlam v w (hf2.toLp _) := by
  obtain ⟨B, hB_ne, hB⟩ := heatResolventHessOpP_cancellation N
  obtain ⟨C₀, hC₀⟩ := exists_parabolic_eLpNorm_le_of_cancellation (ι := Fin N) (H := ℂ) (K := ℂ)
    2 (M := 1) (B := B) (B' := B) (p := p) (by simp) hB_ne hB_ne hp1 hpt.ne
  refine ⟨max (C₀ : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun {lam} hlam {v w} hv hw => ?_⟩
  let TP : Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N))) :=
    (heatResolventHessOpP hlam v w).restrictScalars ℝ
  have hTP_norm : ‖TP‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖TP‖ ≤ ‖heatResolventHessOpP hlam v w‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f =>
        (heatResolventHessOpP hlam v w).le_opNorm f
    have h2 : ‖heatResolventHessOpP hlam v w‖ ≤ ‖heatResolventHessOpL2 hlam v w‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
      change ‖(lpParabolicEquivST N ℂ ℂ 2).symm
        (heatResolventHessOpL2 hlam v w (lpParabolicEquivST N ℂ ℂ 2 f))‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact ((heatResolventHessOpL2 hlam v w).le_opNorm _).trans
        (by rw [LinearIsometryEquiv.norm_map])
    exact (h1.trans h2).trans ((norm_heatResolventHessOpL2_le hlam v w).trans
      (by nlinarith [norm_nonneg v, norm_nonneg w]))
  have hTp : ∀ f : Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N))), MemLp f p volume →
      eLpNorm (TP f) p volume ≤ C₀ * eLpNorm f p volume :=
    fun f _ => hC₀ TP hTP_norm (hB hlam hv hw)
      (heatResolventHessOpP_adj_cancellation hB hlam hv hw) f
  let SP : Lp ℂ p (volume : Measure (ParabolicPoint (Fin N))) →L[ℝ]
      Lp ℂ p (volume : Measure (ParabolicPoint (Fin N))) :=
    LinearMap.strongTypeExtension TP.toLinearMap C₀ hTp
  -- Transport `SP` from `ParabolicPoint (Fin N)` to `Euc N × ℝ` and restrict to `ℝ`.
  let E_PE : Lp ℂ p (volume : Measure (ParabolicPoint (Fin N))) ≃ₗᵢ[ℝ]
      Lp ℂ p (volume : Measure (Euc N × ℝ)) :=
    (lpParabolicEquivST N ℝ ℂ p).trans (lpProdEquivST N ℝ ℂ p).symm
  let S_C : Lp ℂ p (volume : Measure (Euc N × ℝ)) →L[ℝ]
      Lp ℂ p (volume : Measure (Euc N × ℝ)) :=
    E_PE.toContinuousLinearEquiv.toContinuousLinearMap ∘L SP ∘L
      E_PE.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let S : Lp ℝ p (volume : Measure (Euc N × ℝ)) →L[ℝ]
      Lp ℝ p (volume : Measure (Euc N × ℝ)) :=
    (Complex.reCLM.compLpL p (volume : Measure (Euc N × ℝ))) ∘L S_C ∘L
      (Complex.ofRealCLM.compLpL p (volume : Measure (Euc N × ℝ)))
  refine ⟨S, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _
      (le_trans zero_le_one (le_max_right _ _)) fun g => ?_
    have hre_le : ‖Complex.reCLM‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      simpa using Complex.abs_re_le_norm z
    have hof_le : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    have h1 : ‖S g‖ ≤ ‖S_C (Complex.ofRealCLM.compLpL p volume g)‖ := by
      refine (ContinuousLinearMap.norm_compLp_le Complex.reCLM _).trans ?_
      exact mul_le_of_le_one_left (norm_nonneg _) hre_le
    have h2 : ‖S_C (Complex.ofRealCLM.compLpL p volume g)‖ ≤
        (C₀ : ℝ) * ‖Complex.ofRealCLM.compLpL p volume g‖ := by
      change ‖E_PE (SP (E_PE.symm (Complex.ofRealCLM.compLpL p volume g)))‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      refine (SP.le_opNorm _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right
        (LinearMap.norm_strongTypeExtension_le TP.toLinearMap C₀ hTp) (norm_nonneg _)
    have h3 : ‖Complex.ofRealCLM.compLpL p volume g‖ ≤ ‖g‖ :=
      (ContinuousLinearMap.norm_compLp_le Complex.ofRealCLM g).trans
        (mul_le_of_le_one_left (norm_nonneg _) hof_le)
    calc ‖S g‖ ≤ (C₀ : ℝ) * ‖g‖ :=
          (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 C₀.coe_nonneg)
      _ ≤ max (C₀ : ℝ) 1 * ‖g‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · intro f hf2 hfp
    have hg_mem : MemLp (fun z : ST N => f (WithLp.ofLp z)) 2 volume := by
      have hre : (fun z : ST N => f (WithLp.ofLp z)) =
          Complex.reCLM ∘ (fun z : ST N => (f (WithLp.ofLp z) : ℂ)) := by
        ext z; simp
      rw [hre]
      exact Complex.reCLM.comp_memLp' hf2
    let g_ST : Lp ℝ 2 (volume : Measure (ST N)) := hg_mem.toLp _
    have hg_ST_ofReal :
        Complex.ofRealCLM.compLpL 2 (volume : Measure (ST N)) g_ST = hf2.toLp _ := by
      apply Lp.ext
      filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM g_ST,
        hg_mem.coeFn_toLp, hf2.coeFn_toLp] with z h1 h2 h3
      rw [h1, Complex.ofRealCLM_apply, h2, h3]
    let fC_P : Lp ℂ 2 (volume : Measure (ParabolicPoint (Fin N))) :=
      (lpParabolicEquivST N ℂ ℂ 2).symm (hf2.toLp _)
    have hfC_P_memp : MemLp fC_P p volume := by
      have hmp_to := measurePreserving_parabolicToST N
      have h1 : (fC_P : ParabolicPoint (Fin N) → ℂ) =ᵐ[volume]
          fun q => (f (WithLp.ofLp (parabolicToST N q)) : ℂ) := by
        filter_upwards [coeFn_lpParabolicEquivST_symm N ℂ ℂ 2 (hf2.toLp _),
          hmp_to.quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp] with q hq1 hq2
        rw [hq1]
        simpa only [Function.comp_apply] using hq2
      have hmem : MemLp (fun q : ParabolicPoint (Fin N) =>
          (f (WithLp.ofLp (parabolicToST N q)) : ℂ)) p volume :=
        Complex.ofRealCLM.comp_memLp'
          (hfp.comp_measurePreserving
            ((WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)).comp hmp_to))
      exact hmem.ae_eq h1.symm
    have hmatch_P : (SP (hfC_P_memp.toLp fC_P) : ParabolicPoint (Fin N) → ℂ) =ᵐ[volume] TP fC_P :=
      LinearMap.strongTypeExtension_apply_of_memLp TP.toLinearMap C₀ hTp hpt.ne fC_P hfC_P_memp
    have hE_in : E_PE.symm (Complex.ofRealCLM.compLpL p (volume : Measure (Euc N × ℝ))
        (hfp.toLp f)) = hfC_P_memp.toLp fC_P := by
      apply Lp.ext
      have hmp_to := measurePreserving_parabolicToST N
      have hmp_wl := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
      have h1 : (E_PE.symm (Complex.ofRealCLM.compLpL p volume (hfp.toLp f)) :
          ParabolicPoint (Fin N) → ℂ) =ᵐ[volume]
          fun q => (f (WithLp.ofLp (parabolicToST N q)) : ℂ) := by
        filter_upwards [
          coeFn_lpParabolicEquivST_symm N ℝ ℂ p
            (lpProdEquivST N ℝ ℂ p (Complex.ofRealCLM.compLpL p volume (hfp.toLp f))),
          hmp_to.quasiMeasurePreserving.ae_eq_comp
            (coeFn_lpProdEquivST N ℝ ℂ p (Complex.ofRealCLM.compLpL p volume (hfp.toLp f))),
          (hmp_wl.comp hmp_to).quasiMeasurePreserving.ae_eq_comp
            (ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (hfp.toLp f)),
          (hmp_wl.comp hmp_to).quasiMeasurePreserving.ae_eq_comp hfp.coeFn_toLp]
          with q hq1 hq2 hq3 hq4
        change ((lpParabolicEquivST N ℝ ℂ p).symm
          (lpProdEquivST N ℝ ℂ p (Complex.ofRealCLM.compLpL p volume (hfp.toLp f)))) q = _
        simp only [Function.comp_apply, Complex.ofRealCLM_apply] at hq2 hq3 hq4
        rw [hq1, hq2, hq3, hq4]
      have h2 : (hfC_P_memp.toLp fC_P : ParabolicPoint (Fin N) → ℂ) =ᵐ[volume]
          fun q => (f (WithLp.ofLp (parabolicToST N q)) : ℂ) := by
        filter_upwards [hfC_P_memp.coeFn_toLp,
          coeFn_lpParabolicEquivST_symm N ℂ ℂ 2 (hf2.toLp _),
          hmp_to.quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp] with q hq1 hq2 hq3
        simp only [Function.comp_apply] at hq3
        rw [hq1, hq2, hq3]
      exact h1.trans h2.symm
    -- Now transport `hmatch_P` back to `ST N` and use `im_heatResolventHessOpL2_ofReal`.
    have hSC_eq : (fun z : ST N =>
        S_C (Complex.ofRealCLM.compLpL p volume (hfp.toLp f)) (WithLp.ofLp z)) =ᵐ[volume]
        heatResolventHessOpL2 hlam v w (hf2.toLp _) := by
      have hmp_of := measurePreserving_stToParabolic N
      have hmp_wl := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
      have hS_def : S_C (Complex.ofRealCLM.compLpL p volume (hfp.toLp f)) =
          E_PE (SP (hfC_P_memp.toLp fC_P)) := by
        change E_PE (SP (E_PE.symm (Complex.ofRealCLM.compLpL p volume (hfp.toLp f)))) = _
        rw [hE_in]
      have hLHS : (fun z : ST N =>
          (E_PE (SP (hfC_P_memp.toLp fC_P))) (WithLp.ofLp z)) =ᵐ[volume]
          fun z : ST N => (SP (hfC_P_memp.toLp fC_P)) (stToParabolic N z) := by
        filter_upwards [hmp_wl.quasiMeasurePreserving.ae_eq_comp
          (coeFn_lpProdEquivST_symm N ℝ ℂ p
            (lpParabolicEquivST N ℝ ℂ p (SP (hfC_P_memp.toLp fC_P)))),
          coeFn_lpParabolicEquivST N ℝ ℂ p (SP (hfC_P_memp.toLp fC_P))] with z hz1 hz2
        change ((lpProdEquivST N ℝ ℂ p).symm
          (lpParabolicEquivST N ℝ ℂ p (SP (hfC_P_memp.toLp fC_P)))) (WithLp.ofLp z) = _
        simp only [Function.comp_apply] at hz1
        rw [hz1]
        have hto : WithLp.toLp 2 (WithLp.ofLp z) = z := rfl
        rw [hto, hz2]
      have hMID : (fun z : ST N => (SP (hfC_P_memp.toLp fC_P)) (stToParabolic N z)) =ᵐ[volume]
          fun z : ST N => (TP fC_P) (stToParabolic N z) :=
        hmp_of.quasiMeasurePreserving.ae_eq_comp hmatch_P
      have hRHS : (fun z : ST N => (TP fC_P) (stToParabolic N z)) =ᵐ[volume]
          heatResolventHessOpL2 hlam v w (hf2.toLp _) := by
        have hTP_eval : TP fC_P = (lpParabolicEquivST N ℂ ℂ 2).symm
            (heatResolventHessOpL2 hlam v w (hf2.toLp _)) := by
          change (lpParabolicEquivST N ℂ ℂ 2).symm
            (heatResolventHessOpL2 hlam v w
              ((lpParabolicEquivST N ℂ ℂ 2) ((lpParabolicEquivST N ℂ ℂ 2).symm (hf2.toLp _)))) = _
          simp
        rw [hTP_eval]
        filter_upwards [hmp_of.quasiMeasurePreserving.ae_eq_comp
          (coeFn_lpParabolicEquivST_symm N ℂ ℂ 2
            (heatResolventHessOpL2 hlam v w (hf2.toLp _)))] with z hz
        simp only [Function.comp_apply] at hz
        rw [hz]
        rfl
      rw [hS_def]
      exact hLHS.trans (hMID.trans hRHS)
    have him0 : ∀ᵐ z ∂(volume : Measure (ST N)),
        (heatResolventHessOpL2 hlam v w (hf2.toLp _) z).im = 0 := by
      have h0 : Complex.imCLM.compLpL 2 (volume : Measure (ST N))
          (heatResolventHessOpL2 hlam v w (hf2.toLp _)) = 0 := by
        rw [← hg_ST_ofReal]
        exact im_heatResolventHessOpL2_ofReal (E := Euc N) hlam v w g_ST
      filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.imCLM
          (heatResolventHessOpL2 hlam v w (hf2.toLp _)),
        Lp.coeFn_zero ℝ 2 (volume : Measure (ST N))] with z h1 h2
      have h3 : (Complex.imCLM.compLpL 2 (volume : Measure (ST N))
          (heatResolventHessOpL2 hlam v w (hf2.toLp _))) z = 0 := by
        rw [h0, h2]; rfl
      simpa [Complex.imCLM_apply] using h1.symm.trans h3
    have hmp_wl := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
    have hre_ae := hmp_wl.quasiMeasurePreserving.ae_eq_comp
      (ContinuousLinearMap.coeFn_compLpL Complex.reCLM
        (S_C (Complex.ofRealCLM.compLpL p volume (hfp.toLp f))))
    filter_upwards [hre_ae, hSC_eq, him0] with z hz_re hz_sc hz_im
    simp only [Function.comp_apply, Complex.reCLM_apply] at hz_re
    change ((Complex.reCLM.compLpL p volume
      (S_C (Complex.ofRealCLM.compLpL p volume (hfp.toLp f))) (WithLp.ofLp z) : ℝ) : ℂ) = _
    rw [hz_re, hz_sc]
    exact Complex.ext (by simp) (by simp [hz_im])

/-- **Uniform `Lᵖ` boundedness of `∂_v ∂_w (∂_t + λ - Δ)^{-1}`** (`1 < p < ∞`) on
`Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ))`, with operator norm
`≤ C(N, p) ‖v‖ ‖w‖` independent of `λ > 0`, agreeing on `L² ∩ Lᵖ` with the space-time
Fourier multiplier `heatResolventHessOpL2`. -/
theorem exists_heatResolventHessOp_lp (N : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ} (hlam : 0 < lam) (v w : EuclideanSpace ℝ (Fin N)),
        ∃ S : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) →L[ℝ]
            Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)),
          ‖S‖ ≤ C * ‖v‖ * ‖w‖ ∧
          ∀ {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
            (hf2 : MemLp (fun z : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) =>
              (f (WithLp.ofLp z) : ℂ)) 2 volume)
            (hfp : MemLp f p volume),
            (fun z : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) =>
                ((S (hfp.toLp f) (WithLp.ofLp z) : ℝ) : ℂ)) =ᵐ[volume]
              heatResolventHessOpL2 hlam v w (hf2.toLp _) := by
  obtain ⟨C, hC0, hC⟩ := exists_heatResolventHessOp_lp_unit N hp1 hpt
  refine ⟨C, hC0, fun {lam} hlam v w => ?_⟩
  by_cases hv : v = 0
  · subst hv
    refine ⟨0, by simp, fun {f} hf2 hfp => ?_⟩
    have hsym0 : heatResolventHessSymbolLp hlam (0 : Euc N) w = 0 := by
      apply Lp.ext
      filter_upwards [coeFn_heatResolventHessSymbolLp hlam (0 : Euc N) w,
        Lp.coeFn_zero ℂ ∞ (volume : Measure (ST N))] with z h1 h2
      rw [h1, h2]; simp [heatResolventHessSymbol_apply]
    have hOp0 : heatResolventHessOpL2 hlam (0 : Euc N) w = 0 := by
      rw [heatResolventHessOpL2_eq, hsym0, Lp.fourierMultiplierCLM_zero]
    rw [hOp0, zero_apply, zero_apply]
    have hmp_wl := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
    filter_upwards [hmp_wl.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_zero ℝ p (volume : Measure (Euc N × ℝ))),
      Lp.coeFn_zero ℂ 2 (volume : Measure (ST N))] with z h1 h2
    simp only [Function.comp_apply, Pi.zero_apply] at h1 h2
    rw [h1, h2, Complex.ofReal_zero]
  by_cases hw : w = 0
  · subst hw
    refine ⟨0, by simp, fun {f} hf2 hfp => ?_⟩
    have hsym0 : heatResolventHessSymbolLp hlam v (0 : Euc N) = 0 := by
      apply Lp.ext
      filter_upwards [coeFn_heatResolventHessSymbolLp hlam v (0 : Euc N),
        Lp.coeFn_zero ℂ ∞ (volume : Measure (ST N))] with z h1 h2
      rw [h1, h2]; simp [heatResolventHessSymbol_apply]
    have hOp0 : heatResolventHessOpL2 hlam v (0 : Euc N) = 0 := by
      rw [heatResolventHessOpL2_eq, hsym0, Lp.fourierMultiplierCLM_zero]
    rw [hOp0, zero_apply, zero_apply]
    have hmp_wl := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
    filter_upwards [hmp_wl.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_zero ℝ p (volume : Measure (Euc N × ℝ))),
      Lp.coeFn_zero ℂ 2 (volume : Measure (ST N))] with z h1 h2
    simp only [Function.comp_apply, Pi.zero_apply] at h1 h2
    rw [h1, h2, Complex.ofReal_zero]
  let v' : Euc N := ‖v‖⁻¹ • v
  let w' : Euc N := ‖w‖⁻¹ • w
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hv' : ‖v'‖ ≤ 1 := by
    simp [v', norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hw' : ‖w'‖ ≤ 1 := by
    simp [w', norm_smul, inv_mul_cancel₀ hw_pos.ne']
  obtain ⟨S', hS'_norm, hS'_eq⟩ := hC hlam hv' hw'
  refine ⟨(‖v‖ * ‖w‖) • S', ?_, fun {f} hf2 hfp => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hv_pos.le hw_pos.le)]
    calc ‖v‖ * ‖w‖ * ‖S'‖ ≤ ‖v‖ * ‖w‖ * C :=
          mul_le_mul_of_nonneg_left hS'_norm (mul_nonneg hv_pos.le hw_pos.le)
      _ = C * ‖v‖ * ‖w‖ := by ring
  · have hsym_scale : heatResolventHessSymbolLp hlam v w =
        ((‖v‖ * ‖w‖ : ℝ) : ℂ) • heatResolventHessSymbolLp hlam v' w' := by
      apply Lp.ext
      filter_upwards [coeFn_heatResolventHessSymbolLp hlam v w,
        Lp.coeFn_smul ((‖v‖ * ‖w‖ : ℝ) : ℂ) (heatResolventHessSymbolLp hlam v' w'),
        coeFn_heatResolventHessSymbolLp hlam v' w']
        with z h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
      simp only [heatResolventHessSymbol_apply]
      simp only [v', w', inner_smul_right]
      push_cast
      field_simp [hv_pos.ne', hw_pos.ne']
    have hOp_scale : heatResolventHessOpL2 hlam v w =
        ((‖v‖ * ‖w‖ : ℝ) : ℂ) • heatResolventHessOpL2 hlam v' w' := by
      calc heatResolventHessOpL2 hlam v w
          = Lp.fourierMultiplierCLM ℂ (heatResolventHessSymbolLp hlam v w) :=
              heatResolventHessOpL2_eq hlam v w
        _ = Lp.fourierMultiplierCLM ℂ
              (((‖v‖ * ‖w‖ : ℝ) : ℂ) • heatResolventHessSymbolLp hlam v' w') :=
              congrArg (Lp.fourierMultiplierCLM ℂ) hsym_scale
        _ = ((‖v‖ * ‖w‖ : ℝ) : ℂ) • Lp.fourierMultiplierCLM ℂ
              (heatResolventHessSymbolLp hlam v' w') :=
              Lp.fourierMultiplierCLM_smul (heatResolventHessSymbolLp hlam v' w')
                ((‖v‖ * ‖w‖ : ℝ) : ℂ)
        _ = ((‖v‖ * ‖w‖ : ℝ) : ℂ) • heatResolventHessOpL2 hlam v' w' :=
              congrArg (((‖v‖ * ‖w‖ : ℝ) : ℂ) • ·) (heatResolventHessOpL2_eq hlam v' w').symm
    rw [hOp_scale, smul_apply, smul_apply]
    have hmp_wl := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
    have hsmul1 := hmp_wl.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_smul (‖v‖ * ‖w‖) (S' (hfp.toLp f)))
    have hsmul2 := Lp.coeFn_smul ((‖v‖ * ‖w‖ : ℝ) : ℂ)
      (heatResolventHessOpL2 hlam v' w' (hf2.toLp _))
    filter_upwards [hsmul1, hS'_eq hf2 hfp, hsmul2] with z h1 h2 h3
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h1 h3
    calc (((‖v‖ * ‖w‖) • S' (hfp.toLp f)) (WithLp.ofLp z) : ℂ)
        = ((‖v‖ * ‖w‖ * S' (hfp.toLp f) (WithLp.ofLp z) : ℝ) : ℂ) := congrArg Complex.ofReal h1
      _ = ((‖v‖ * ‖w‖ : ℝ) : ℂ) * ((S' (hfp.toLp f) (WithLp.ofLp z) : ℝ) : ℂ) :=
            Complex.ofReal_mul _ _
      _ = ((‖v‖ * ‖w‖ : ℝ) : ℂ) * heatResolventHessOpL2 hlam v' w' (hf2.toLp _) z :=
            congrArg (((‖v‖ * ‖w‖ : ℝ) : ℂ) * ·) h2
      _ = (((‖v‖ * ‖w‖ : ℝ) : ℂ) • heatResolventHessOpL2 hlam v' w' (hf2.toLp _)) z := h3.symm

end ParabolicStrongTypeOp

end TauCeti.PDE
