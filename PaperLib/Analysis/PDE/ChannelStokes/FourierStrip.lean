module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.PDE.ChannelStokes.StripSobolev

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import PaperLib.Analysis.Normed.BanachTensor.BochnerLp

/-!
# Fubini–Currying and Partial Horizontal Bochner–Plancherel Transform

This module develops two general measure-theoretic and harmonic-analytic equivalences together with
their specialization to the infinite planar channel strip $S = \mathbb{R} \times (-1, 1)$:

1. **Fubini–currying isomorphism** (`prodLpCurryEquiv`): for any `RCLike` scalar field `𝕜`,
   exponent `1 ≤ p < ∞`, and `σ`-finite measure spaces `(α, μ)` and `(β, ν)`, a canonical
   `𝕜`-linear isometric equivalence `Lp 𝕜 p (μ.prod ν) ≃ₗᵢ[𝕜] Lp (Lp 𝕜 p ν) p μ` sending elementary
   tensors `x ↦ f x • g` to `(x, y) ↦ f x * g y`.
2. **Partial horizontal Bochner–Plancherel theory** (`partialFourierEquiv`,
   `partialRealFourierLI`, `realInvPartialFourier`): for an arbitrary `σ`-finite cross-sectional
   measure space `(Y, μY)`, the unitary partial horizontal Fourier transform
   `Lp ℂ 2 (volume.prod μY) ≃ₗᵢ[ℂ] Lp (α := ℝ) (Lp ℂ 2 μY) 2 volume`, together with real-to-complex
   and real-part bridges (`realToComplexLI`, `complexReCLM`), pointwise complex conjugation
   (`conjLpCLM`), Plancherel/Parseval identities, Hermitian symmetry, and real-valued inverse
   reconstruction.
3. **Channel strip specialization** (`CrossSectionL2`, `stripSectionEquiv`, `stripFourierEquiv`,
   `realStripToComplexLI`, `complexStripReCLM`, `stripRealFourierLI`, `conjCrossL2`,
   `realInvStripFourier`): lightweight specializations to $S = \mathbb{R} \times (-1, 1)$ and
   $\mathcal{H}_Y = L^2((-1, 1); \mathbb{C})$.

## Main Declarations

* `PaperLib.Analysis.PDE.ChannelStokes.prodLpCurryEquiv`,
  `PaperLib.Analysis.PDE.ChannelStokes.prodLpCurryEquiv_symm_smul`,
  `PaperLib.Analysis.PDE.ChannelStokes.inner_prodLpCurryEquiv_smul`: Fubini–currying linear
  isometric equivalence on arbitrary `σ`-finite product spaces.
* `PaperLib.Analysis.PDE.ChannelStokes.realToComplexLI`,
  `PaperLib.Analysis.PDE.ChannelStokes.complexReCLM`,
  `PaperLib.Analysis.PDE.ChannelStokes.conjLpCLM`: real-to-complex isometric embedding, real-part
  contraction, and pointwise complex conjugation on `L²(μ)`.
* `PaperLib.Analysis.PDE.ChannelStokes.partialFourierEquiv`,
  `PaperLib.Analysis.PDE.ChannelStokes.partialRealFourierLI`,
  `PaperLib.Analysis.PDE.ChannelStokes.norm_sq_partialRealFourierLI`,
  `PaperLib.Analysis.PDE.ChannelStokes.inner_partialRealFourierLI`,
  `PaperLib.Analysis.PDE.ChannelStokes.conjLpCLM_partialRealFourierLI_ae`,
  `PaperLib.Analysis.PDE.ChannelStokes.realInvPartialFourier`,
  `PaperLib.Analysis.PDE.ChannelStokes.partialRealFourierLI_realInvPartialFourier`: partial
  horizontal Bochner–Plancherel transform, Plancherel/Parseval identities, Hermitian symmetry, and
  real-valued inversion for arbitrary `σ`-finite cross-sectional measures `μY`.
* `PaperLib.Analysis.PDE.ChannelStokes.CrossSectionL2`,
  `PaperLib.Analysis.PDE.ChannelStokes.stripSectionEquiv`,
  `PaperLib.Analysis.PDE.ChannelStokes.stripFourierEquiv`,
  `PaperLib.Analysis.PDE.ChannelStokes.realStripToComplexLI`,
  `PaperLib.Analysis.PDE.ChannelStokes.stripRealFourierLI`,
  `PaperLib.Analysis.PDE.ChannelStokes.norm_sq_stripRealFourierLI`,
  `PaperLib.Analysis.PDE.ChannelStokes.inner_stripRealFourierLI`,
  `PaperLib.Analysis.PDE.ChannelStokes.conjCrossL2`,
  `PaperLib.Analysis.PDE.ChannelStokes.conjCrossL2_stripRealFourierLI_ae`,
  `PaperLib.Analysis.PDE.ChannelStokes.realInvStripFourier`,
  `PaperLib.Analysis.PDE.ChannelStokes.stripRealFourierLI_realInvStripFourier`: specializations to
  the planar channel strip $S = \mathbb{R} \times (-1, 1)$.

## References

* Giovanni P. Galdi, Filippo Gazzola, Mikhail V. Korobkov, Xiao Ren, Gianmarco Sperone, *On the
  uniqueness and structural stability of Couette-Poiseuille flow in a channel for arbitrary
  values of the flux*, arXiv:2602.16460 (2026) (source licensed under CC BY 4.0).
-/

noncomputable section

open _root_.MeasureTheory _root_.Filter _root_.Set _root_.TopologicalSpace _root_.Complex
open scoped _root_.ENNReal _root_.FourierTransform _root_.InnerProductSpace _root_.TensorProduct
  _root_.Topology

open TauCeti.PDE.ChannelStokes

namespace PaperLib.Analysis.PDE.ChannelStokes

/-! ### General Fubini–Currying Equivalence on `σ`-Finite Product Spaces -/

section FubiniCurrying

private theorem lp_norm_sq_eq_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f x))

private theorem lp_real_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hre : ‖f‖ ^ 2 = ⟪f, f⟫_ℝ := (real_inner_self_eq_norm_sq f).symm
  rw [hre, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))

private theorem smulConst_indicatorConstLp_one {𝕜 α X : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {p : ℝ≥0∞} {μ : Measure α} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (x : X) :
    PaperLib.MeasureTheory.Lp.smulConst (indicatorConstLp p hs hμs (1 : 𝕜)) x =
      indicatorConstLp p hs hμs x := by
  apply Lp.ext
  filter_upwards [PaperLib.MeasureTheory.Lp.coeFn_smulConst (indicatorConstLp p hs hμs (1 : 𝕜)) x,
    indicatorConstLp_coeFn (p := p) (μ := μ) (s := s) (c := (1 : 𝕜)),
    indicatorConstLp_coeFn (p := p) (μ := μ) (s := s) (c := x)] with a h1 h2 h3
  rw [h1, h2, h3]
  by_cases ha : a ∈ s <;> simp [ha]

private def completedDeltaPTensorToLpEquiv (𝕜 : Type*) {α : Type*} [RCLike 𝕜]
    [MeasurableSpace α] (p : ℝ≥0∞) (μ : Measure α) (X : Type*) [Fact (1 ≤ p)]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (hp_top : p ≠ ∞) :
    PaperLib.MeasureTheory.Lp.CompletedDeltaPTensor 𝕜 p μ X ≃ₗᵢ[𝕜] Lp X p μ := by
  let g := PaperLib.MeasureTheory.Lp.CompletedDeltaPTensor.toLp 𝕜 p μ X
  have hg_surj : Function.Surjective g := by
    let M : Submodule 𝕜 (Lp X p μ) := LinearMap.range g.toLinearMap
    have hM_closed : IsClosed (M : Set (Lp X p μ)) :=
      g.isometry.isUniformInducing.isComplete_range.isClosed
    intro F
    suffices hmem : F ∈ M from hmem
    refine Lp.induction hp_top (motive := fun K ↦ K ∈ M) ?_ ?_ hM_closed F
    · intro x s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst]
      refine ⟨(⟨indicatorConstLp p hs hμs.ne (1 : 𝕜) ⊗ₜ[𝕜] x⟩ :
        PaperLib.MeasureTheory.Lp.DeltaPTensor 𝕜 p μ X), ?_⟩
      change g (⟨indicatorConstLp p hs hμs.ne (1 : 𝕜) ⊗ₜ[𝕜] x⟩ :
        PaperLib.MeasureTheory.Lp.DeltaPTensor 𝕜 p μ X) = indicatorConstLp p hs hμs.ne x
      rw [PaperLib.MeasureTheory.Lp.CompletedDeltaPTensor.toLp_coe_tmul]
      exact smulConst_indicatorConstLp_one hs hμs.ne x
    · intro f₁ f₂ _ _ _ h1 h2
      exact M.add_mem h1 h2
  exact LinearIsometryEquiv.ofSurjective g hg_surj

private theorem completedDeltaPTensorToLpEquiv_symm_smulConst
    (𝕜 : Type*) {α : Type*} [RCLike 𝕜] [MeasurableSpace α]
    (p : ℝ≥0∞) (μ : Measure α) (X : Type*) [Fact (1 ≤ p)]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (hp_top : p ≠ ∞)
    (f : Lp 𝕜 p μ) (x : X) :
    (completedDeltaPTensorToLpEquiv 𝕜 p μ X hp_top).symm
        (PaperLib.MeasureTheory.Lp.smulConst f x) =
      (⟨f ⊗ₜ[𝕜] x⟩ : PaperLib.MeasureTheory.Lp.DeltaPTensor 𝕜 p μ X) := by
  apply (completedDeltaPTensorToLpEquiv 𝕜 p μ X hp_top).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (PaperLib.MeasureTheory.Lp.CompletedDeltaPTensor.toLp_coe_tmul f x).symm

/-- Fubini–currying linear isometric equivalence `Lᵖ(μ × ν; 𝕜) ≃ₗᵢ[𝕜] Lᵖ(μ; Lᵖ(ν; 𝕜))`
for `1 ≤ p < ∞` and `σ`-finite measures `μ` and `ν`. -/
public def prodLpCurryEquiv (𝕜 : Type*) {α β : Type*} [RCLike 𝕜]
    [MeasurableSpace α] [MeasurableSpace β]
    (p : ℝ≥0∞) (μ : Measure α) (ν : Measure β)
    [Fact (1 ≤ p)] [SigmaFinite μ] [SigmaFinite ν] (hp_top : p ≠ ∞) :
    Lp 𝕜 p (μ.prod ν) ≃ₗᵢ[𝕜] Lp (Lp 𝕜 p ν) p μ :=
  (PaperLib.MeasureTheory.Lp.CompletedDeltaPTensor.prodLpEquiv 𝕜 p μ ν hp_top).symm.trans
    (completedDeltaPTensorToLpEquiv 𝕜 p μ (Lp 𝕜 p ν) hp_top)

private theorem prodLpCurryEquiv_symm_smulConst {𝕜 α β : Type*} [RCLike 𝕜]
    [MeasurableSpace α] [MeasurableSpace β]
    {p : ℝ≥0∞} {μ : Measure α} {ν : Measure β}
    [Fact (1 ≤ p)] [SigmaFinite μ] [SigmaFinite ν] (hp_top : p ≠ ∞)
    (f : Lp 𝕜 p μ) (g : Lp 𝕜 p ν) :
    (prodLpCurryEquiv 𝕜 p μ ν hp_top).symm (PaperLib.MeasureTheory.Lp.smulConst f g) =
      PaperLib.MeasureTheory.Lp.prodMulBil 𝕜 p μ ν hp_top f g := by
  change (PaperLib.MeasureTheory.Lp.CompletedDeltaPTensor.prodLpEquiv 𝕜 p μ ν hp_top)
      ((completedDeltaPTensorToLpEquiv 𝕜 p μ (Lp 𝕜 p ν) hp_top).symm
        (PaperLib.MeasureTheory.Lp.smulConst f g)) = _
  rw [completedDeltaPTensorToLpEquiv_symm_smulConst,
    PaperLib.MeasureTheory.Lp.CompletedDeltaPTensor.prodLpEquiv_coe_tmul]

private theorem prodLpCurryEquiv_symm_indicator {𝕜 α β : Type*} [RCLike 𝕜]
    [MeasurableSpace α] [MeasurableSpace β]
    {p : ℝ≥0∞} {μ : Measure α} {ν : Measure β}
    [Fact (1 ≤ p)] [SigmaFinite μ] [SigmaFinite ν] (hp_top : p ≠ ∞)
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (g : Lp 𝕜 p ν) :
    (prodLpCurryEquiv 𝕜 p μ ν hp_top).symm (indicatorConstLp p hs hμs g) =
      PaperLib.MeasureTheory.Lp.prodMulBil 𝕜 p μ ν hp_top
        (indicatorConstLp p hs hμs (1 : 𝕜)) g := by
  rw [← smulConst_indicatorConstLp_one (𝕜 := 𝕜) hs hμs g, prodLpCurryEquiv_symm_smulConst]

/-- Action of `(prodLpCurryEquiv 𝕜 p μ ν hp_top).symm` on elementary tensor products
`x ↦ f x • g`. -/
public theorem prodLpCurryEquiv_symm_smul {𝕜 α β : Type*} [RCLike 𝕜]
    [MeasurableSpace α] [MeasurableSpace β]
    {p : ℝ≥0∞} {μ : Measure α} {ν : Measure β}
    [Fact (1 ≤ p)] [SigmaFinite μ] [SigmaFinite ν] (hp_top : p ≠ ∞)
    {f : α → 𝕜} (hf : MemLp f p μ) (g : Lp 𝕜 p ν) :
    ((prodLpCurryEquiv 𝕜 p μ ν hp_top).symm
        (((ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) g).comp_memLp' hf).toLp
          (fun x ↦ f x • g)) : α × β → 𝕜) =ᵐ[μ.prod ν]
      fun q ↦ f q.1 * (g : β → 𝕜) q.2 := by
  have hsmul_lp : MemLp (fun x ↦ f x • g) p μ :=
    (ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) g).comp_memLp' hf
  have hsmul : hsmul_lp.toLp (fun x ↦ f x • g) =
      PaperLib.MeasureTheory.Lp.smulConst (hf.toLp f) g := by
    apply Lp.ext
    filter_upwards [hsmul_lp.coeFn_toLp, PaperLib.MeasureTheory.Lp.coeFn_smulConst (hf.toLp f) g,
      hf.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
  rw [hsmul, prodLpCurryEquiv_symm_smulConst]
  filter_upwards [PaperLib.MeasureTheory.Lp.coeFn_prodMulBil hp_top (hf.toLp f) g,
    (Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).tendsto_ae.eventually hf.coeFn_toLp]
    with q h1 h2
  have h2' : hf.toLp f q.1 = f q.1 := h2
  rw [h1, h2']

/-- Pairing identity for `prodLpCurryEquiv ℂ 2 μ ν` against a product function `f q.1 * g q.2`. -/
public theorem inner_prodLpCurryEquiv_smul {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    (U : Lp ℂ 2 (μ.prod ν)) {f : α → ℂ} (hf : MemLp f 2 μ) (g : Lp ℂ 2 ν) :
    ∫ x : α, star (f x) * ⟪g, prodLpCurryEquiv ℂ 2 μ ν ENNReal.ofNat_ne_top U x⟫_ℂ ∂μ =
      ∫ q : α × β, star (f q.1 * (g : β → ℂ) q.2) * (U : α × β → ℂ) q ∂(μ.prod ν) := by
  have hG_lp : MemLp (fun x ↦ f x • g) 2 μ :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) g).comp_memLp' hf
  let G : Lp (Lp ℂ 2 ν) 2 μ := hG_lp.toLp (fun x ↦ f x • g)
  have hG_lhs : ∫ x : α, star (f x) * ⟪g, prodLpCurryEquiv ℂ 2 μ ν ENNReal.ofNat_ne_top U x⟫_ℂ ∂μ =
      ⟪G, prodLpCurryEquiv ℂ 2 μ ν ENNReal.ofNat_ne_top U⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG_lp.coeFn_toLp] with x hx
    change star (f x) * ⟪g, prodLpCurryEquiv ℂ 2 μ ν ENNReal.ofNat_ne_top U x⟫_ℂ =
      ⟪G x, prodLpCurryEquiv ℂ 2 μ ν ENNReal.ofNat_ne_top U x⟫_ℂ
    rw [hx, inner_smul_left]; rfl
  have hiso : ⟪G, prodLpCurryEquiv ℂ 2 μ ν ENNReal.ofNat_ne_top U⟫_ℂ =
      ⟪(prodLpCurryEquiv ℂ 2 μ ν ENNReal.ofNat_ne_top).symm G, U⟫_ℂ := by
    simpa using ((prodLpCurryEquiv ℂ 2 μ ν ENNReal.ofNat_ne_top).symm.inner_map_map G
      (prodLpCurryEquiv ℂ 2 μ ν ENNReal.ofNat_ne_top U)).symm
  rw [hG_lhs, hiso, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [prodLpCurryEquiv_symm_smul ENNReal.ofNat_ne_top hf g] with q hq
  rw [hq, RCLike.inner_apply', Complex.star_def]

end FubiniCurrying

/-! ### Real/Complex `L²` Bridges and Pointwise Conjugation -/

section RealComplexBridges

/-- Real-linear isometric inclusion `L²(μ; ℝ) →ₗᵢ[ℝ] L²(μ; ℂ)` on any measure space `(Ω, μ)`. -/
public def realToComplexLI {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℂ 2 μ where
  toLinearMap := (Complex.ofRealCLM.compLpL 2 μ).toLinearMap
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), lp_norm_sq_eq_integral,
      lp_real_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL u] with p hp
    change ‖((Complex.ofRealCLM.compLpL 2 μ) u : Ω → ℂ) p‖ ^ 2 = _
    rw [hp, Complex.ofRealCLM_apply, Complex.norm_real]

/-- Definitional unfolding of `realToComplexLI`. -/
public theorem realToComplexLI_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Lp ℝ 2 μ) :
    realToComplexLI μ u = (Complex.ofRealCLM.compLpL 2 μ) u := by
  unfold realToComplexLI; rfl

/-- Almost-everywhere pointwise formula for `realToComplexLI`. -/
public theorem coeFn_realToComplexLI {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Lp ℝ 2 μ) :
    (realToComplexLI μ u : Ω → ℂ) =ᵐ[μ] fun p ↦ ((u : Ω → ℝ) p : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL u

/-- Real-part projection `L²(μ; ℂ) →L[ℝ] L²(μ; ℝ)`, left inverse to `realToComplexLI μ`. -/
public def complexReCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  Complex.reCLM.compLpL 2 μ

/-- Definitional unfolding of `complexReCLM`. -/
public theorem complexReCLM_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Lp ℂ 2 μ) :
    complexReCLM μ U = Complex.reCLM.compLpL 2 μ U := by
  unfold complexReCLM; rfl

/-- `complexReCLM μ` is left inverse to `realToComplexLI μ`. -/
@[simp] public theorem complexReCLM_realToComplexLI {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u : Lp ℝ 2 μ) :
    complexReCLM μ (realToComplexLI μ u) = u := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (realToComplexLI μ u),
    coeFn_realToComplexLI μ u] with p h1 h2
  have h1' : (complexReCLM μ (realToComplexLI μ u) : Ω → ℝ) p =
      Complex.re ((realToComplexLI μ u : Ω → ℂ) p) := h1
  have h2' : (realToComplexLI μ u : Ω → ℂ) p = ((u : Ω → ℝ) p : ℂ) := h2
  rw [h1', h2', Complex.ofReal_re]

/-- `complexReCLM μ` is a contraction: `‖complexReCLM μ U‖ ≤ ‖U‖`. -/
public theorem norm_complexReCLM_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Lp ℂ 2 μ) :
    ‖complexReCLM μ U‖ ≤ ‖U‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), lp_real_norm_sq_eq_integral,
    lp_norm_sq_eq_integral]
  refine integral_mono_ae
    ((Lp.memLp (complexReCLM μ U)).integrable_norm_pow two_ne_zero)
    ((Lp.memLp U).integrable_norm_pow two_ne_zero) ?_
  filter_upwards [Complex.reCLM.coeFn_compLpL U] with p hp
  change ‖(complexReCLM μ U : Ω → ℝ) p‖ ^ 2 ≤ _
  rw [complexReCLM, hp, Complex.reCLM_apply, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (U p)) 2

/-- Pointwise complex conjugation on `L²(μ; ℂ)` as an `ℝ`-linear continuous map. -/
public def conjLpCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 μ

/-- Definitional unfolding of `conjLpCLM`. -/
public theorem conjLpCLM_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : Lp ℂ 2 μ) :
    conjLpCLM μ g = Complex.conjCLE.toContinuousLinearMap.compLpL 2 μ g := by
  unfold conjLpCLM; rfl

/-- Almost-everywhere evaluation formula for `conjLpCLM`. -/
public theorem coeFn_conjLpCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : Lp ℂ 2 μ) :
    (conjLpCLM μ g : Ω → ℂ) =ᵐ[μ] fun y ↦ star ((g : Ω → ℂ) y) := by
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL g] with y hy
  exact hy

/-- `conjLpCLM μ` is an involution. -/
@[simp] public theorem conjLpCLM_conjLpCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Lp ℂ 2 μ) :
    conjLpCLM μ (conjLpCLM μ g) = g := by
  apply Lp.ext
  filter_upwards [coeFn_conjLpCLM μ (conjLpCLM μ g), coeFn_conjLpCLM μ g] with y h1 h2
  rw [h1, h2, star_star]

/-- `conjLpCLM μ` is an isometry. -/
@[simp] public theorem norm_conjLpCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Lp ℂ 2 μ) :
    ‖conjLpCLM μ g‖ = ‖g‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjLpCLM μ g] with y hy
  rw [hy, norm_star]

private theorem conjLpCLM_smul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : ℂ) (g : Lp ℂ 2 μ) :
    conjLpCLM μ (z • g) = star z • conjLpCLM μ g := by
  apply Lp.ext
  filter_upwards [coeFn_conjLpCLM μ (z • g), Lp.coeFn_smul z g,
    Lp.coeFn_smul (star z) (conjLpCLM μ g), coeFn_conjLpCLM μ g] with y h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul, star_mul']

private theorem realToComplexLI_complexReCLM_of_conjLpCLM_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : Lp ℂ 2 μ} (hU : conjLpCLM μ U = U) :
    realToComplexLI μ (complexReCLM μ U) = U := by
  apply Lp.ext
  have hU_ae : (fun p ↦ star ((U : Ω → ℂ) p)) =ᵐ[μ] (U : Ω → ℂ) :=
    (coeFn_conjLpCLM μ U).symm.trans (Lp.ext_iff.1 hU)
  filter_upwards [coeFn_realToComplexLI μ (complexReCLM μ U),
    Complex.reCLM.coeFn_compLpL U, hU_ae] with p h1 h2 h3
  have h2' : (complexReCLM μ U : Ω → ℝ) p = (U p).re := h2
  have him : (U p).im = 0 := by
    have hre_im := congrArg Complex.im h3
    simp only [Complex.star_def, Complex.conj_im] at hre_im
    linarith
  rw [h1, h2']
  exact Complex.ext rfl (by simp [him])

end RealComplexBridges

/-! ### General Partial Horizontal Bochner–Plancherel Transform on `ℝ × Y` -/

section PartialHorizontalFourier

/-- Unitary partial horizontal Fourier transform on `L²(ℝ × Y; ℂ)` for an arbitrary `σ`-finite
cross-sectional measure space `(Y, μY)`, defined by composing `prodLpCurryEquiv` with the
Hilbert-space-valued Bochner–Plancherel equivalence
`MeasureTheory.Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY)`. -/
public def partialFourierEquiv {Y : Type*} [MeasurableSpace Y] (μY : Measure Y) [SigmaFinite μY] :
    Lp ℂ 2 ((volume : Measure ℝ).prod μY) ≃ₗᵢ[ℂ] Lp (α := ℝ) (Lp ℂ 2 μY) 2 volume :=
  (prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top).trans
    (Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY))

/-- Definitional unfolding of `partialFourierEquiv`. -/
public theorem partialFourierEquiv_def {Y : Type*} [MeasurableSpace Y] (μY : Measure Y)
    [SigmaFinite μY] :
    partialFourierEquiv μY =
      (prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top).trans
        (Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY)) := by
  unfold partialFourierEquiv; rfl

/-- Real-linear horizontal Bochner–Plancherel isometry
`L²(ℝ × Y; ℝ) →ₗᵢ[ℝ] L²(ℝ; L²(Y, μY; ℂ))` for an arbitrary `σ`-finite measure `μY`. -/
public def partialRealFourierLI {Y : Type*} [MeasurableSpace Y] (μY : Measure Y)
    [SigmaFinite μY] :
    Lp ℝ 2 ((volume : Measure ℝ).prod μY) →ₗᵢ[ℝ] Lp (α := ℝ) (Lp ℂ 2 μY) 2 volume where
  toLinearMap := ((partialFourierEquiv μY).toLinearIsometry.toLinearMap.restrictScalars ℝ).comp
    (realToComplexLI ((volume : Measure ℝ).prod μY)).toLinearMap
  norm_map' u := by
    change ‖partialFourierEquiv μY (realToComplexLI ((volume : Measure ℝ).prod μY) u)‖ = ‖u‖
    rw [(partialFourierEquiv μY).norm_map, (realToComplexLI _).norm_map]

/-- Definitional unfolding of `partialRealFourierLI`. -/
public theorem partialRealFourierLI_def {Y : Type*} [MeasurableSpace Y] (μY : Measure Y)
    [SigmaFinite μY] (u : Lp ℝ 2 ((volume : Measure ℝ).prod μY)) :
    partialRealFourierLI μY u =
      partialFourierEquiv μY (realToComplexLI ((volume : Measure ℝ).prod μY) u) := by
  unfold partialRealFourierLI; rfl

/-- Plancherel norm-square identity on `ℝ × Y`:
`‖u‖² = ∫ ξ : ℝ, ∫ y : Y, ‖partialRealFourierLI μY u ξ y‖² ∂μY`. -/
public theorem norm_sq_partialRealFourierLI {Y : Type*} [MeasurableSpace Y] (μY : Measure Y)
    [SigmaFinite μY] (u : Lp ℝ 2 ((volume : Measure ℝ).prod μY)) :
    ‖u‖ ^ 2 = ∫ ξ : ℝ, ∫ y : Y, ‖(partialRealFourierLI μY u ξ : Y → ℂ) y‖ ^ 2 ∂μY := by
  rw [← (partialRealFourierLI μY).norm_map u, lp_norm_sq_eq_integral]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  exact lp_norm_sq_eq_integral (partialRealFourierLI μY u ξ)

/-- Parseval inner-product identity for `partialRealFourierLI μY`:
`(⟪u, v⟫_ℝ : ℂ) = ⟪partialRealFourierLI μY u, partialRealFourierLI μY v⟫_ℂ`. -/
public theorem inner_partialRealFourierLI {Y : Type*} [MeasurableSpace Y] (μY : Measure Y)
    [SigmaFinite μY] (u v : Lp ℝ 2 ((volume : Measure ℝ).prod μY)) :
    (⟪u, v⟫_ℝ : ℂ) = ⟪partialRealFourierLI μY u, partialRealFourierLI μY v⟫_ℂ := by
  rw [partialRealFourierLI_def, partialRealFourierLI_def,
    (partialFourierEquiv μY).inner_map_map, L2.inner_def, L2.inner_def]
  refine (integral_ofReal (μ := (volume : Measure ℝ).prod μY)
      (f := fun p ↦ ⟪(u : ℝ × Y → ℝ) p, (v : ℝ × Y → ℝ) p⟫_ℝ)).symm.trans
    (integral_congr_ae ?_)
  filter_upwards [coeFn_realToComplexLI ((volume : Measure ℝ).prod μY) u,
    coeFn_realToComplexLI ((volume : Measure ℝ).prod μY) v] with p hu hv
  simp only [RCLike.inner_apply', hu, hv, conj_trivial, Complex.conj_ofReal]
  push_cast
  norm_cast

private theorem conjLpCLM_prodLpCurryEquiv_symm {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    (H : Lp (Lp ℂ 2 ν) 2 μ) :
    conjLpCLM (μ.prod ν) ((prodLpCurryEquiv ℂ 2 μ ν ENNReal.ofNat_ne_top).symm H) =
      (prodLpCurryEquiv ℂ 2 μ ν ENNReal.ofNat_ne_top).symm ((conjLpCLM ν).compLpL 2 μ H) := by
  let e := prodLpCurryEquiv ℂ 2 μ ν ENNReal.ofNat_ne_top
  let conjCrossLp : Lp (Lp ℂ 2 ν) 2 μ →L[ℝ] Lp (Lp ℂ 2 ν) 2 μ := (conjLpCLM ν).compLpL 2 μ
  let L₁ : Lp (Lp ℂ 2 ν) 2 μ →L[ℝ] Lp ℂ 2 (μ.prod ν) :=
    (conjLpCLM (μ.prod ν)).comp (e.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)
  let L₂ : Lp (Lp ℂ 2 ν) 2 μ →L[ℝ] Lp ℂ 2 (μ.prod ν) :=
    (e.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp conjCrossLp
  change L₁ H = L₂ H
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (motive := fun K ↦ L₁ K = L₂ K) ?_
    (fun u v _ _ _ ihu ihv ↦ by rw [map_add, map_add, ihu, ihv])
    (isClosed_eq L₁.continuous L₂.continuous) H
  intro g s hs hμs
  rw [Lp.simpleFunc.coe_indicatorConst]
  have hcc : conjCrossLp (indicatorConstLp 2 hs hμs.ne g) =
      indicatorConstLp 2 hs hμs.ne (conjLpCLM ν g) := by
    apply Lp.ext
    filter_upwards [(conjLpCLM ν).coeFn_compLpL (indicatorConstLp 2 hs hμs.ne g),
      indicatorConstLp_coeFn (p := 2) (μ := μ) (s := s) (c := g),
      indicatorConstLp_coeFn (p := 2) (μ := μ) (s := s) (c := conjLpCLM ν g)] with x h1 h2 h3
    dsimp only [conjCrossLp]
    rw [h1, h2, h3]
    by_cases hx : x ∈ s <;> simp [hx]
  change conjLpCLM (μ.prod ν) (e.symm (indicatorConstLp 2 hs hμs.ne g)) =
    e.symm (conjCrossLp (indicatorConstLp 2 hs hμs.ne g))
  rw [hcc, prodLpCurryEquiv_symm_indicator, prodLpCurryEquiv_symm_indicator]
  apply Lp.ext
  have hind : (indicatorConstLp 2 hs hμs.ne (1 : ℂ) : α → ℂ) =ᵐ[μ]
      s.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
  filter_upwards [coeFn_conjLpCLM (μ.prod ν)
      (PaperLib.MeasureTheory.Lp.prodMulBil ℂ 2 μ ν ENNReal.ofNat_ne_top
        (indicatorConstLp 2 hs hμs.ne (1 : ℂ)) g),
    PaperLib.MeasureTheory.Lp.coeFn_prodMulBil ENNReal.ofNat_ne_top
      (indicatorConstLp 2 hs hμs.ne (1 : ℂ)) g,
    PaperLib.MeasureTheory.Lp.coeFn_prodMulBil ENNReal.ofNat_ne_top
      (indicatorConstLp 2 hs hμs.ne (1 : ℂ)) (conjLpCLM ν g),
    (Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).tendsto_ae.eventually hind,
    (Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).tendsto_ae.eventually
      (coeFn_conjLpCLM ν g)] with q ha hb hc hd he
  have hd' : indicatorConstLp 2 hs hμs.ne (1 : ℂ) q.1 = s.indicator (fun _ ↦ (1 : ℂ)) q.1 := hd
  have he' : (conjLpCLM ν g : β → ℂ) q.2 = star ((g : β → ℂ) q.2) := he
  rw [ha, hb, hc, hd', he']
  by_cases hq : q.1 ∈ s <;> simp [hq]

private theorem bochnerPlancherel_conjLpCLM {Y : Type*} [MeasurableSpace Y] (μY : Measure Y)
    (H : Lp (α := ℝ) (Lp ℂ 2 μY) 2 volume) :
    Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY) ((conjLpCLM μY).compLpL 2 volume H) =
      Lp.dilateLinearIsometryEquiv ℝ (Lp ℂ 2 μY) (-1) (by norm_num)
        ((conjLpCLM μY).compLpL 2 volume (Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY) H)) := by
  let conjCrossLp : Lp (α := ℝ) (Lp ℂ 2 μY) 2 volume →L[ℝ] Lp (α := ℝ) (Lp ℂ 2 μY) 2 volume :=
    (conjLpCLM μY).compLpL 2 volume
  let bpR :=
    (Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY)).toLinearIsometry.toContinuousLinearMap
      |>.restrictScalars ℝ
  let dilR :=
    (Lp.dilateLinearIsometryEquiv ℝ (Lp ℂ 2 μY) (-1)
      (by norm_num)).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  let L₁ : Lp (α := ℝ) (Lp ℂ 2 μY) 2 volume →L[ℝ] Lp (α := ℝ) (Lp ℂ 2 μY) 2 volume :=
    bpR.comp conjCrossLp
  let L₂ : Lp (α := ℝ) (Lp ℂ 2 μY) 2 volume →L[ℝ] Lp (α := ℝ) (Lp ℂ 2 μY) 2 volume :=
    dilR.comp (conjCrossLp.comp bpR)
  change L₁ H = L₂ H
  refine congrFun (DenseRange.equalizer (SchwartzMap.denseRange_toLpCLM (E := ℝ)
    (F := Lp ℂ 2 μY) (p := 2) ENNReal.ofNat_ne_top) L₁.continuous L₂.continuous
    (funext fun Φ ↦ ?_)) H
  have hΦ_int : Integrable (Φ : ℝ → Lp ℂ 2 μY) volume := Φ.integrable
  have hΦ_lp : MemLp (Φ : ℝ → Lp ℂ 2 μY) 2 volume := Φ.memLp 2 (by norm_num) volume
  let cΦ : ℝ → Lp ℂ 2 μY := fun x ↦ conjLpCLM μY (Φ x)
  have hcΦ_int : Integrable cΦ volume := (conjLpCLM μY).integrable_comp hΦ_int
  have hcΦ_lp : MemLp cΦ 2 volume := (conjLpCLM μY).comp_memLp' hΦ_lp
  have hto : SchwartzMap.toLpCLM ℝ (Lp ℂ 2 μY) 2 volume Φ =
      hΦ_lp.toLp (Φ : ℝ → Lp ℂ 2 μY) :=
    Lp.ext ((Φ.coeFn_toLp (p := 2) (by norm_num) volume).trans hΦ_lp.coeFn_toLp.symm)
  have hconj_to : conjCrossLp (hΦ_lp.toLp (Φ : ℝ → Lp ℂ 2 μY)) = hcΦ_lp.toLp cΦ := by
    apply Lp.ext
    filter_upwards [(conjLpCLM μY).coeFn_compLpL (hΦ_lp.toLp (Φ : ℝ → Lp ℂ 2 μY)),
      hΦ_lp.coeFn_toLp, hcΦ_lp.coeFn_toLp] with x h1 h2 h3
    dsimp only [conjCrossLp]
    rw [h1, h2, h3]
  change Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY)
      (conjCrossLp (SchwartzMap.toLpCLM ℝ (Lp ℂ 2 μY) 2 volume Φ)) =
    Lp.dilateLinearIsometryEquiv ℝ (Lp ℂ 2 μY) (-1) (by norm_num)
      (conjCrossLp (Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY)
        (SchwartzMap.toLpCLM ℝ (Lp ℂ 2 μY) 2 volume Φ)))
  rw [hto, hconj_to]
  have hbf_eq (ξ : ℝ) :
      bochnerFourier cΦ ξ = conjLpCLM μY (bochnerFourier (Φ : ℝ → Lp ℂ 2 μY) (-ξ)) := by
    rw [bochnerFourier_def, bochnerFourier_def, map_smul]
    congr 1
    have hint : Integrable (fun x : ℝ ↦
        Complex.exp (-(⟪x, -ξ⟫_ℝ : ℂ) * I) • (Φ x : Lp ℂ 2 μY)) volume := by
      refine hΦ_int.norm.mono' ?_ ?_
      · exact (Continuous.aestronglyMeasurable
          (by fun_prop : Continuous fun x : ℝ ↦
            Complex.exp (-(⟪x, -ξ⟫_ℝ : ℂ) * I))).smul hΦ_int.aestronglyMeasurable
      · filter_upwards with x
        rw [norm_smul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
    trans (∫ x : ℝ, conjLpCLM μY (Complex.exp (-(⟪x, -ξ⟫_ℝ : ℂ) * I) • (Φ x : Lp ℂ 2 μY)))
    · refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [cΦ]
      rw [conjLpCLM_smul]
      congr 1
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp
    · exact ContinuousLinearMap.integral_comp_comm (conjLpCLM μY) hint
  apply Lp.ext
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
  let bpΦ := Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY) (hΦ_lp.toLp (Φ : ℝ → Lp ℂ 2 μY))
  filter_upwards [hcΦ_int.coeFn_bochnerPlancherelEquiv_toLp hcΦ_lp,
    Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num : (-1 : ℝ) ≠ 0) (conjCrossLp bpΦ),
    hqmp.ae_eq_comp ((conjLpCLM μY).coeFn_compLpL bpΦ),
    hqmp.ae_eq_comp (hΦ_int.coeFn_bochnerPlancherelEquiv_toLp hΦ_lp)] with ξ h1 h2 h3 h4
  have h3' : conjCrossLp bpΦ ((-1 : ℝ) • ξ) = conjLpCLM μY (bpΦ ((-1 : ℝ) • ξ)) := h3
  have h4' : bpΦ ((-1 : ℝ) • ξ) = bochnerFourier (Φ : ℝ → Lp ℂ 2 μY) ((-1 : ℝ) • ξ) := h4
  rw [h1, h2, h3', h4', Module.finrank_self ℝ]
  simp only [abs_neg, abs_one, Nat.cast_one, Real.one_rpow, smul_eq_mul, neg_mul, one_mul]
  exact (hbf_eq ξ).trans (one_smul ℝ _).symm

/-- Hermitian symmetry of the partial horizontal Fourier transform: for any real-valued
`u ∈ L²(ℝ × Y; ℝ)`, `conjLpCLM μY (partialRealFourierLI μY u (-ξ)) = partialRealFourierLI μY u ξ`
for almost every `ξ ∈ ℝ`. -/
public theorem conjLpCLM_partialRealFourierLI_ae {Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) [SigmaFinite μY]
    (u : Lp ℝ 2 ((volume : Measure ℝ).prod μY)) :
    ∀ᵐ ξ : ℝ ∂volume,
      conjLpCLM μY (partialRealFourierLI μY u (-ξ)) = partialRealFourierLI μY u ξ := by
  let U : Lp ℂ 2 ((volume : Measure ℝ).prod μY) :=
    realToComplexLI ((volume : Measure ℝ).prod μY) u
  have hconjU : conjLpCLM ((volume : Measure ℝ).prod μY) U = U := by
    apply Lp.ext
    filter_upwards [coeFn_conjLpCLM ((volume : Measure ℝ).prod μY) U,
      coeFn_realToComplexLI ((volume : Measure ℝ).prod μY) u] with p h1 h2
    have h2' : (U : ℝ × Y → ℂ) p = ((u : ℝ × Y → ℝ) p : ℂ) := h2
    rw [h1, h2', Complex.star_def, Complex.conj_ofReal]
  have hsec : (conjLpCLM μY).compLpL 2 volume
      (prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top U) =
      prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top U := by
    apply (prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top).symm.injective
    rw [← conjLpCLM_prodLpCurryEquiv_symm]
    simp [hconjU]
  have hF : Lp.dilateLinearIsometryEquiv ℝ (Lp ℂ 2 μY) (-1) (by norm_num)
      ((conjLpCLM μY).compLpL 2 volume (partialRealFourierLI μY u)) =
      partialRealFourierLI μY u := by
    change Lp.dilateLinearIsometryEquiv ℝ (Lp ℂ 2 μY) (-1) (by norm_num)
      ((conjLpCLM μY).compLpL 2 volume
        (Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY)
          (prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top U))) =
      Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY)
        (prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top U)
    rw [← bochnerPlancherel_conjLpCLM, hsec]
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num : (-1 : ℝ) ≠ 0)
      ((conjLpCLM μY).compLpL 2 volume (partialRealFourierLI μY u)),
    hqmp.ae_eq_comp ((conjLpCLM μY).coeFn_compLpL (partialRealFourierLI μY u)),
    Lp.ext_iff.1 hF] with ξ h1 h2 h3
  have h2' : ((conjLpCLM μY).compLpL 2 volume (partialRealFourierLI μY u)) ((-1 : ℝ) • ξ) =
      conjLpCLM μY ((partialRealFourierLI μY u) ((-1 : ℝ) • ξ)) := h2
  rw [← h3, h1, h2', Module.finrank_self ℝ]
  simp only [abs_neg, abs_one, Nat.cast_one, Real.one_rpow, smul_eq_mul, neg_mul, one_mul]
  exact (one_smul ℝ (conjLpCLM μY ((partialRealFourierLI μY u) (-ξ)))).symm

/-- Real-valued inverse partial horizontal Fourier transform
`L²(ℝ; L²(Y, μY; ℂ)) →L[ℝ] L²(ℝ × Y; ℝ)` taking the real part of `(partialFourierEquiv μY).symm`. -/
public def realInvPartialFourier {Y : Type*} [MeasurableSpace Y] (μY : Measure Y)
    [SigmaFinite μY] :
    Lp (α := ℝ) (Lp ℂ 2 μY) 2 volume →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod μY) :=
  (complexReCLM ((volume : Measure ℝ).prod μY)).comp
    ((partialFourierEquiv μY).symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)

/-- Definitional unfolding of `realInvPartialFourier`. -/
public theorem realInvPartialFourier_def {Y : Type*} [MeasurableSpace Y] (μY : Measure Y)
    [SigmaFinite μY] (F : Lp (α := ℝ) (Lp ℂ 2 μY) 2 volume) :
    realInvPartialFourier μY F =
      complexReCLM ((volume : Measure ℝ).prod μY) ((partialFourierEquiv μY).symm F) := by
  unfold realInvPartialFourier; rfl

/-- `realInvPartialFourier μY` is left inverse to `partialRealFourierLI μY`. -/
@[simp] public theorem realInvPartialFourier_partialRealFourierLI {Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) [SigmaFinite μY] (u : Lp ℝ 2 ((volume : Measure ℝ).prod μY)) :
    realInvPartialFourier μY (partialRealFourierLI μY u) = u := by
  rw [realInvPartialFourier_def, partialRealFourierLI_def,
    (partialFourierEquiv μY).symm_apply_apply, complexReCLM_realToComplexLI]

/-- `realInvPartialFourier μY` inverts `partialRealFourierLI μY` on every
`F ∈ L²(ℝ; L²(Y, μY; ℂ))` satisfying the Hermitian-symmetry condition
`conjLpCLM μY (F (-ξ)) = F ξ` almost everywhere. -/
public theorem partialRealFourierLI_realInvPartialFourier {Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) [SigmaFinite μY] (F : Lp (α := ℝ) (Lp ℂ 2 μY) 2 volume)
    (hconj : ∀ᵐ ξ : ℝ ∂volume, conjLpCLM μY (F (-ξ)) = F ξ) :
    partialRealFourierLI μY (realInvPartialFourier μY F) = F := by
  have hdil : Lp.dilateLinearIsometryEquiv ℝ (Lp ℂ 2 μY) (-1) (by norm_num)
      ((conjLpCLM μY).compLpL 2 volume F) = F := by
    apply Lp.ext
    have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) • ξ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num : (-1 : ℝ) ≠ 0)
        ((conjLpCLM μY).compLpL 2 volume F),
      hqmp.ae_eq_comp ((conjLpCLM μY).coeFn_compLpL F), hconj] with ξ h1 h2 h3
    have h2' : ((conjLpCLM μY).compLpL 2 volume F) ((-1 : ℝ) • ξ) =
        conjLpCLM μY (F ((-1 : ℝ) • ξ)) := h2
    rw [h1, h2', Module.finrank_self ℝ]
    simp only [abs_neg, abs_one, Nat.cast_one, Real.one_rpow, smul_eq_mul, neg_mul, one_mul]
    exact (one_smul ℝ _).trans h3
  have hpl : (conjLpCLM μY).compLpL 2 volume ((Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY)).symm F) =
      (Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY)).symm F := by
    apply (Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY)).injective
    rw [bochnerPlancherel_conjLpCLM,
      (Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY)).apply_symm_apply, hdil]
  have hconjU : conjLpCLM ((volume : Measure ℝ).prod μY) ((partialFourierEquiv μY).symm F) =
      (partialFourierEquiv μY).symm F := by
    have hsymm : (partialFourierEquiv μY).symm F =
        (prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top).symm
          ((Lp.bochnerPlancherelEquiv ℝ (Lp ℂ 2 μY)).symm F) := rfl
    rw [hsymm, conjLpCLM_prodLpCurryEquiv_symm, hpl]
  rw [partialRealFourierLI_def, realInvPartialFourier_def,
    realToComplexLI_complexReCLM_of_conjLpCLM_eq hconjU,
    (partialFourierEquiv μY).apply_symm_apply]

end PartialHorizontalFourier

/-! ### Channel Strip Specialization (`S = ℝ × (-1, 1)`) -/

section ChannelStripSpecialization

/-- Complex cross-sectional Hilbert space `L²((-1, 1); ℂ)`. -/
public abbrev CrossSectionL2 : Type := Lp ℂ 2 (volume.restrict (Ioo (-1 : ℝ) 1))

private abbrev μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private abbrev μProd : Measure (ℝ × ℝ) := volume.prod μY

private abbrev μStrip : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))

private def prodToStripEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem prodToStripEquiv_apply (q : ℝ × ℝ) : prodToStripEquiv q = pt2D q.1 q.2 := by
  ext i; fin_cases i <;> simp [prodToStripEquiv, pt2D_def]

private theorem prodToStripEquiv_symm_apply (p : EuclideanSpace ℝ (Fin 2)) :
    prodToStripEquiv.symm p = (p 0, p 1) := by
  apply prodToStripEquiv.injective
  rw [prodToStripEquiv.apply_symm_apply, prodToStripEquiv_apply, pt2D_coords]

private theorem measurePreserving_prodToStripEquiv :
    MeasurePreserving prodToStripEquiv μProd μStrip := by
  have hmp : MeasurePreserving prodToStripEquiv (volume.prod volume) volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have hpre : prodToStripEquiv ⁻¹' (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) =
      univ ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨x, y⟩; simp [prodToStripEquiv_apply, mem_channelStrip_iff]
  have hprod : μProd = (volume.prod volume).restrict (univ ×ˢ Ioo (-1 : ℝ) 1) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod]
  simpa only [hpre] using hmp.restrict_preimage measurableSet_channelStrip

private theorem measurePreserving_prodToStripEquiv_symm :
    MeasurePreserving prodToStripEquiv.symm μStrip μProd :=
  measurePreserving_prodToStripEquiv.symm prodToStripEquiv

private def stripProdEquiv : Lp ℂ 2 μStrip ≃ₗᵢ[ℂ] Lp ℂ 2 μProd :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ prodToStripEquiv measurePreserving_prodToStripEquiv)
    (Lp.compMeasurePreservingₗᵢ ℂ prodToStripEquiv.symm
      measurePreserving_prodToStripEquiv_symm).toLinearMap
    (by
      ext f : 1
      change (Lp.compMeasurePreserving prodToStripEquiv measurePreserving_prodToStripEquiv
        (Lp.compMeasurePreserving prodToStripEquiv.symm measurePreserving_prodToStripEquiv_symm
          f)) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hid : prodToStripEquiv.symm ∘ prodToStripEquiv = id :=
        funext prodToStripEquiv.symm_apply_apply
      simp [hid])
    (by
      ext f : 1
      change (Lp.compMeasurePreserving prodToStripEquiv.symm
        measurePreserving_prodToStripEquiv_symm
          (Lp.compMeasurePreserving prodToStripEquiv measurePreserving_prodToStripEquiv f)) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hid : prodToStripEquiv ∘ prodToStripEquiv.symm = id :=
        funext prodToStripEquiv.apply_symm_apply
      simp [hid])

private def stripProdEquivReal : Lp ℝ 2 μStrip ≃ₗᵢ[ℝ] Lp ℝ 2 μProd :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℝ prodToStripEquiv measurePreserving_prodToStripEquiv)
    (Lp.compMeasurePreservingₗᵢ ℝ prodToStripEquiv.symm
      measurePreserving_prodToStripEquiv_symm).toLinearMap
    (by
      ext f : 1
      change (Lp.compMeasurePreserving prodToStripEquiv measurePreserving_prodToStripEquiv
        (Lp.compMeasurePreserving prodToStripEquiv.symm measurePreserving_prodToStripEquiv_symm
          f)) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hid : prodToStripEquiv.symm ∘ prodToStripEquiv = id :=
        funext prodToStripEquiv.symm_apply_apply
      simp [hid])
    (by
      ext f : 1
      change (Lp.compMeasurePreserving prodToStripEquiv.symm
        measurePreserving_prodToStripEquiv_symm
          (Lp.compMeasurePreserving prodToStripEquiv measurePreserving_prodToStripEquiv f)) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hid : prodToStripEquiv ∘ prodToStripEquiv.symm = id :=
        funext prodToStripEquiv.apply_symm_apply
      simp [hid])

private theorem coeFn_stripProdEquiv (f : Lp ℂ 2 μStrip) :
    (stripProdEquiv f : ℝ × ℝ → ℂ) =ᵐ[μProd] fun q ↦ f (pt2D q.1 q.2) := by
  have h : stripProdEquiv f =
      Lp.compMeasurePreserving prodToStripEquiv measurePreserving_prodToStripEquiv f := rfl
  rw [h]
  filter_upwards [Lp.coeFn_compMeasurePreserving f measurePreserving_prodToStripEquiv] with q hq
  simpa [Function.comp_apply, prodToStripEquiv_apply] using hq

private theorem coeFn_stripProdEquiv_symm (g : Lp ℂ 2 μProd) :
    (stripProdEquiv.symm g : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[μStrip] fun p ↦ g (p 0, p 1) := by
  have h : stripProdEquiv.symm g =
      Lp.compMeasurePreserving prodToStripEquiv.symm measurePreserving_prodToStripEquiv_symm g :=
    rfl
  rw [h]
  filter_upwards [Lp.coeFn_compMeasurePreserving g measurePreserving_prodToStripEquiv_symm]
    with p hp
  simpa [Function.comp_apply, prodToStripEquiv_symm_apply] using hp

private theorem coeFn_stripProdEquivReal (f : Lp ℝ 2 μStrip) :
    (stripProdEquivReal f : ℝ × ℝ → ℝ) =ᵐ[μProd] fun q ↦ f (pt2D q.1 q.2) := by
  have h : stripProdEquivReal f =
      Lp.compMeasurePreserving prodToStripEquiv measurePreserving_prodToStripEquiv f := rfl
  rw [h]
  filter_upwards [Lp.coeFn_compMeasurePreserving f measurePreserving_prodToStripEquiv] with q hq
  simpa [Function.comp_apply, prodToStripEquiv_apply] using hq

private theorem coeFn_stripProdEquivReal_symm (g : Lp ℝ 2 μProd) :
    (stripProdEquivReal.symm g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μStrip]
      fun p ↦ g (p 0, p 1) := by
  have h : stripProdEquivReal.symm g =
      Lp.compMeasurePreserving prodToStripEquiv.symm measurePreserving_prodToStripEquiv_symm g :=
    rfl
  rw [h]
  filter_upwards [Lp.coeFn_compMeasurePreserving g measurePreserving_prodToStripEquiv_symm]
    with p hp
  simpa [Function.comp_apply, prodToStripEquiv_symm_apply] using hp

/-- Fubini–currying linear isometric equivalence identifying complex `L²` functions on the channel
strip `S = ℝ × (-1, 1)` with `L²` cross-sectional families `ℝ → CrossSectionL2`. -/
public def stripSectionEquiv :
    Lp ℂ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) ≃ₗᵢ[ℂ]
      Lp (α := ℝ) CrossSectionL2 2 volume :=
  stripProdEquiv.trans (prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top)

/-- Action of `stripSectionEquiv.symm` on elementary tensor products `f(x) • g`. -/
public theorem stripSectionEquiv_symm_smul {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (g : CrossSectionL2) :
    (stripSectionEquiv.symm
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) g).comp_memLp' hf).toLp
          (fun x ↦ f x • g)) : EuclideanSpace ℝ (Fin 2) → ℂ)
      =ᵐ[volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ f (p 0) * (g : ℝ → ℂ) (p 1) := by
  let G : Lp (α := ℝ) CrossSectionL2 2 volume :=
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) g).comp_memLp' hf).toLp (fun x ↦ f x • g)
  change (stripProdEquiv.symm
      ((prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top).symm G) :
      EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[μStrip] _
  filter_upwards [coeFn_stripProdEquiv_symm
      ((prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top).symm G),
    measurePreserving_prodToStripEquiv_symm.quasiMeasurePreserving.tendsto_ae.eventually
      (prodLpCurryEquiv_symm_smul ENNReal.ofNat_ne_top hf g)] with p h1 h2
  have h2' : ((prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top).symm G : ℝ × ℝ → ℂ)
      (p 0, p 1) = f (p 0) * (g : ℝ → ℂ) (p 1) := by
    simpa [prodToStripEquiv_symm_apply] using h2
  exact h1.trans h2'

/-- Pairing identity for `stripSectionEquiv` against a product function `f(p 0) * g(p 1)`. -/
public theorem inner_stripSectionEquiv_smul
    (U : Lp ℂ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))))
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) (g : CrossSectionL2) :
    ∫ x : ℝ, star (f x) * ⟪g, stripSectionEquiv U x⟫_ℂ =
      ∫ p, star (f (p 0) * (g : ℝ → ℂ) (p 1)) * (U : EuclideanSpace ℝ (Fin 2) → ℂ) p
        ∂(volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) := by
  change ∫ x : ℝ, star (f x) *
      ⟪g, prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top (stripProdEquiv U) x⟫_ℂ = _
  rw [inner_prodLpCurryEquiv_smul (stripProdEquiv U) hf g]
  rw [← measurePreserving_prodToStripEquiv.integral_comp' (g := fun p ↦
    star (f (p 0) * (g : ℝ → ℂ) (p 1)) * (U : EuclideanSpace ℝ (Fin 2) → ℂ) p)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_stripProdEquiv U] with q hq
  rw [hq, prodToStripEquiv_apply, pt2D_zero, pt2D_one]

/-- Unitary partial horizontal Fourier transform on `L²(S; ℂ)`, defined by composing
`stripSectionEquiv` with the Hilbert-space-valued Bochner–Plancherel equivalence
`MeasureTheory.Lp.bochnerPlancherelEquiv ℝ CrossSectionL2`. -/
public def stripFourierEquiv :
    Lp ℂ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) ≃ₗᵢ[ℂ]
      Lp (α := ℝ) CrossSectionL2 2 volume :=
  stripSectionEquiv.trans (Lp.bochnerPlancherelEquiv ℝ CrossSectionL2)

/-- Definitional unfolding of `stripFourierEquiv`. -/
public theorem stripFourierEquiv_def :
    stripFourierEquiv = stripSectionEquiv.trans (Lp.bochnerPlancherelEquiv ℝ CrossSectionL2) := by
  unfold stripFourierEquiv; rfl

/-- Real-linear isometric inclusion `L²(S; ℝ) →ₗᵢ[ℝ] L²(S; ℂ)`. -/
public def realStripToComplexLI :
    Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) →ₗᵢ[ℝ]
      Lp ℂ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) :=
  realToComplexLI μStrip

/-- Definitional unfolding of `realStripToComplexLI`. -/
public theorem realStripToComplexLI_def
    (u : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) :
    realStripToComplexLI u =
      (Complex.ofRealCLM.compLpL 2
        (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) u := by
  unfold realStripToComplexLI realToComplexLI; rfl

/-- Almost-everywhere pointwise formula for `realStripToComplexLI`. -/
public theorem coeFn_realStripToComplexLI
    (u : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) :
    (realStripToComplexLI u : EuclideanSpace ℝ (Fin 2) → ℂ)
      =ᵐ[volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ ((u : EuclideanSpace ℝ (Fin 2) → ℝ) p : ℂ) :=
  coeFn_realToComplexLI μStrip u

private theorem stripProdEquiv_realStripToComplexLI (u : Lp ℝ 2 μStrip) :
    stripProdEquiv (realStripToComplexLI u) = realToComplexLI μProd (stripProdEquivReal u) := by
  apply Lp.ext
  filter_upwards [coeFn_stripProdEquiv (realStripToComplexLI u),
    measurePreserving_prodToStripEquiv.quasiMeasurePreserving.tendsto_ae.eventually
      (coeFn_realStripToComplexLI u),
    coeFn_realToComplexLI μProd (stripProdEquivReal u),
    coeFn_stripProdEquivReal u] with q h1 h2 h3 h4
  have h2' : (realStripToComplexLI u : EuclideanSpace ℝ (Fin 2) → ℂ) (pt2D q.1 q.2) =
      ((u : EuclideanSpace ℝ (Fin 2) → ℝ) (pt2D q.1 q.2) : ℂ) := by
    simpa [prodToStripEquiv_apply] using h2
  rw [h1, h2', h3, h4]

/-- Real-linear horizontal Bochner–Plancherel isometry `L²(S; ℝ) →ₗᵢ[ℝ] L²(ℝ; L²(-1, 1; ℂ))`. -/
public def stripRealFourierLI :
    Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) →ₗᵢ[ℝ]
      Lp (α := ℝ) CrossSectionL2 2 volume where
  toLinearMap := (stripFourierEquiv.toLinearIsometry.toLinearMap.restrictScalars ℝ).comp
    realStripToComplexLI.toLinearMap
  norm_map' u := by
    change ‖stripFourierEquiv (realStripToComplexLI u)‖ = ‖u‖
    rw [stripFourierEquiv.norm_map, realStripToComplexLI.norm_map]

/-- Definitional unfolding of `stripRealFourierLI`. -/
public theorem stripRealFourierLI_def
    (u : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) :
    stripRealFourierLI u = stripFourierEquiv (realStripToComplexLI u) := by
  unfold stripRealFourierLI; rfl

private theorem stripRealFourierLI_eq_partialRealFourierLI (u : Lp ℝ 2 μStrip) :
    stripRealFourierLI u = partialRealFourierLI μY (stripProdEquivReal u) := by
  rw [stripRealFourierLI_def, partialRealFourierLI_def]
  change Lp.bochnerPlancherelEquiv ℝ CrossSectionL2
      (prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top
        (stripProdEquiv (realStripToComplexLI u))) =
    Lp.bochnerPlancherelEquiv ℝ CrossSectionL2
      (prodLpCurryEquiv ℂ 2 volume μY ENNReal.ofNat_ne_top
        (realToComplexLI μProd (stripProdEquivReal u)))
  rw [stripProdEquiv_realStripToComplexLI]

/-- Plancherel norm-square identity on the channel strip `S = ℝ × (-1, 1)`:
`‖u‖² = ∫ ξ : ℝ, ∫ y in (-1)..1, ‖stripRealFourierLI u ξ y‖²`. -/
public theorem norm_sq_stripRealFourierLI
    (u : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖u‖ ^ 2 = ∫ ξ : ℝ, ∫ y in (-1 : ℝ)..1, ‖(stripRealFourierLI u ξ : ℝ → ℂ) y‖ ^ 2 := by
  have hnorm : ‖u‖ ^ 2 = ‖stripProdEquivReal u‖ ^ 2 := by rw [stripProdEquivReal.norm_map]
  rw [hnorm, norm_sq_partialRealFourierLI μY (stripProdEquivReal u)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [← stripRealFourierLI_eq_partialRealFourierLI,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]

/-- Real-part projection `L²(S; ℂ) →L[ℝ] L²(S; ℝ)`, left inverse to `realStripToComplexLI`. -/
public def complexStripReCLM :
    Lp ℂ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) :=
  complexReCLM μStrip

/-- `complexStripReCLM` is left inverse to `realStripToComplexLI`. -/
@[simp] public theorem complexStripReCLM_realStripToComplexLI
    (u : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) :
    complexStripReCLM (realStripToComplexLI u) = u :=
  complexReCLM_realToComplexLI μStrip u

/-- `complexStripReCLM` is a contraction: `‖complexStripReCLM U‖ ≤ ‖U‖`. -/
public theorem norm_complexStripReCLM_le
    (U : Lp ℂ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖complexStripReCLM U‖ ≤ ‖U‖ :=
  norm_complexReCLM_le μStrip U

private theorem complexStripReCLM_stripProdEquiv_symm (U : Lp ℂ 2 μProd) :
    complexStripReCLM (stripProdEquiv.symm U) = stripProdEquivReal.symm (complexReCLM μProd U) := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (stripProdEquiv.symm U),
    coeFn_stripProdEquiv_symm U, coeFn_stripProdEquivReal_symm (complexReCLM μProd U),
    measurePreserving_prodToStripEquiv_symm.quasiMeasurePreserving.tendsto_ae.eventually
      (Complex.reCLM.coeFn_compLpL U)] with p h1 h2 h3 h4
  have h1' : (complexStripReCLM (stripProdEquiv.symm U) : EuclideanSpace ℝ (Fin 2) → ℝ) p =
      Complex.re ((stripProdEquiv.symm U : EuclideanSpace ℝ (Fin 2) → ℂ) p) := h1
  have h4' : (complexReCLM μProd U : ℝ × ℝ → ℝ) (p 0, p 1) =
      Complex.re ((U : ℝ × ℝ → ℂ) (p 0, p 1)) := by
    simpa [complexReCLM, prodToStripEquiv_symm_apply] using h4
  rw [h1', h2, h3, h4']

/-- Parseval inner-product identity for `stripRealFourierLI`:
`(⟪u, v⟫_ℝ : ℂ) = ⟪stripRealFourierLI u, stripRealFourierLI v⟫_ℂ`. -/
public theorem inner_stripRealFourierLI
    (u v : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) :
    (⟪u, v⟫_ℝ : ℂ) = ⟪stripRealFourierLI u, stripRealFourierLI v⟫_ℂ := by
  rw [stripRealFourierLI_eq_partialRealFourierLI, stripRealFourierLI_eq_partialRealFourierLI,
    ← inner_partialRealFourierLI μY, stripProdEquivReal.inner_map_map]

/-- Pointwise complex conjugation on `CrossSectionL2 = L²((-1, 1); ℂ)` as an `ℝ`-linear
continuous map. -/
public def conjCrossL2 : CrossSectionL2 →L[ℝ] CrossSectionL2 :=
  conjLpCLM μY

/-- Definitional unfolding of `conjCrossL2`. -/
public theorem conjCrossL2_def (g : CrossSectionL2) :
    conjCrossL2 g =
      Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume.restrict (Ioo (-1 : ℝ) 1)) g := by
  unfold conjCrossL2 conjLpCLM; rfl

/-- Almost-everywhere evaluation formula for `conjCrossL2`. -/
public theorem coeFn_conjCrossL2 (g : CrossSectionL2) :
    (conjCrossL2 g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun y ↦ star ((g : ℝ → ℂ) y) :=
  coeFn_conjLpCLM μY g

/-- `conjCrossL2` is an involution. -/
@[simp] public theorem conjCrossL2_conjCrossL2 (g : CrossSectionL2) :
    conjCrossL2 (conjCrossL2 g) = g :=
  conjLpCLM_conjLpCLM μY g

/-- `conjCrossL2` is an isometry. -/
@[simp] public theorem norm_conjCrossL2 (g : CrossSectionL2) : ‖conjCrossL2 g‖ = ‖g‖ :=
  norm_conjLpCLM μY g

/-- Real symmetry of the partial horizontal Fourier transform: for any real-valued `u ∈ L²(S; ℝ)`,
`conjCrossL2 (stripRealFourierLI u (-ξ)) = stripRealFourierLI u ξ` for almost every `ξ ∈ ℝ`. -/
public theorem conjCrossL2_stripRealFourierLI_ae
    (u : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∀ᵐ ξ : ℝ ∂volume,
      conjCrossL2 (stripRealFourierLI u (-ξ)) = stripRealFourierLI u ξ := by
  simpa only [conjCrossL2, stripRealFourierLI_eq_partialRealFourierLI] using
    conjLpCLM_partialRealFourierLI_ae μY (stripProdEquivReal u)

/-- Real-valued inverse partial horizontal Fourier transform
`L²(ℝ; L²(-1, 1; ℂ)) →L[ℝ] L²(S; ℝ)` taking the real part of `stripFourierEquiv.symm`. -/
public def realInvStripFourier :
    Lp (α := ℝ) CrossSectionL2 2 volume →L[ℝ]
      Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) :=
  complexStripReCLM.comp
    (stripFourierEquiv.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)

/-- Definitional unfolding of `realInvStripFourier`. -/
public theorem realInvStripFourier_def (F : Lp (α := ℝ) CrossSectionL2 2 volume) :
    realInvStripFourier F = complexStripReCLM (stripFourierEquiv.symm F) := by
  unfold realInvStripFourier; rfl

private theorem realInvStripFourier_eq_stripProdEquivReal_symm
    (F : Lp (α := ℝ) CrossSectionL2 2 volume) :
    realInvStripFourier F = stripProdEquivReal.symm (realInvPartialFourier μY F) := by
  rw [realInvStripFourier_def, realInvPartialFourier_def]
  exact complexStripReCLM_stripProdEquiv_symm ((partialFourierEquiv μY).symm F)

/-- `realInvStripFourier` is left inverse to `stripRealFourierLI`. -/
@[simp] public theorem realInvStripFourier_stripRealFourierLI
    (u : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) :
    realInvStripFourier (stripRealFourierLI u) = u := by
  rw [realInvStripFourier_def, stripRealFourierLI_def, stripFourierEquiv.symm_apply_apply,
    complexStripReCLM_realStripToComplexLI]

/-- `realInvStripFourier` inverts `stripRealFourierLI` on every `F ∈ L²(ℝ; L²(-1, 1; ℂ))` satisfying
the real-symmetry condition `conjCrossL2 (F (-ξ)) = F ξ` almost everywhere. -/
public theorem stripRealFourierLI_realInvStripFourier
    (F : Lp (α := ℝ) CrossSectionL2 2 volume)
    (hconj : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (F (-ξ)) = F ξ) :
    stripRealFourierLI (realInvStripFourier F) = F := by
  rw [stripRealFourierLI_eq_partialRealFourierLI, realInvStripFourier_eq_stripProdEquivReal_symm,
    stripProdEquivReal.apply_symm_apply]
  exact partialRealFourierLI_realInvPartialFourier μY F hconj

end ChannelStripSpecialization

end PaperLib.Analysis.PDE.ChannelStokes
