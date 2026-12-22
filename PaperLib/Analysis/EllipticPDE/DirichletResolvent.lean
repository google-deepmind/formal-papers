/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Trace.HalfSpace
public import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic
public import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.Trace.OddReflection
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Whole-Space and Half-Space Elliptic Resolvents and Neumann-Series Transfer

This file constructs bounded linear isomorphisms for the constant-coefficient resolvent operators
`u ↦ u - (2π)⁻² tr(A ∘ D²u)` on `W^{2,p}(E)` and on the zero-trace half-space Banach space
`W^{2,p}(H) ∩ W^{1,p}_0(H)` (`H = {x | 0 < x.fst}`), for every `1 < p < ∞`, together with
cross-exponent compatibility of their inverses across exponents `p, s ∈ (1, ∞)`.

It also provides an abstract two-Banach-space Neumann-series transfer theorem and the `Lᵖ`
convergence closure lemma for almost-everywhere equality, driving the local `W^{2,p} → W^{2,s}`
regularity bootstrap in `DirichletBootstrap`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter InnerProductSpace TemperedDistribution
open scoped ENNReal NNReal Real Distributions Laplacian LineDeriv SchwartzMap

namespace TauCeti.PDE.DirichletW2p

/-! ### Zero-trace `W^{2,p}` Banach space -/

section ZeroTrace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The closed subspace `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` of `W^{2,p}(Ω)`, consisting of functions
whose first-order part lies in `W^{1,p}_0(Ω)`. -/
def zeroTraceW2pSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : Submodule ℝ (Wkp mu Omega p 2) :=
  (w1p0Submodule mu Omega p).toSubmodule.comap (Wkp.firstOrderL 1).toLinearMap

/-- Bundled Banach space `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. -/
abbrev ZeroTraceW2p (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :=
  zeroTraceW2pSubmodule mu Omega p

variable {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem mem_zeroTraceW2pSubmodule {u : Wkp mu Omega p 2} :
    u ∈ zeroTraceW2pSubmodule mu Omega p ↔ Wkp.firstOrder 1 u ∈ w1p0Submodule mu Omega p := by
  rw [← Wkp.firstOrderL_apply]
  rfl

theorem isClosed_zeroTraceW2pSubmodule :
    IsClosed (zeroTraceW2pSubmodule mu Omega p : Set (Wkp mu Omega p 2)) :=
  (w1p0Submodule mu Omega p).isClosed.preimage (Wkp.firstOrderL 1).continuous

instance instCompleteSpaceZeroTraceW2p : CompleteSpace (ZeroTraceW2p mu Omega p) :=
  isClosed_zeroTraceW2pSubmodule.completeSpace_coe

/-- The continuous inclusion `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω) →L[ℝ] W^{2,p}(Ω)`. -/
def zeroTraceW2pSubtypeL : ZeroTraceW2p mu Omega p →L[ℝ] Wkp mu Omega p 2 :=
  (zeroTraceW2pSubmodule mu Omega p).subtypeL

theorem zeroTraceW2pSubtypeL_apply (u : ZeroTraceW2p mu Omega p) :
    zeroTraceW2pSubtypeL u = (u : Wkp mu Omega p 2) := by
  rfl

private lemma wkp_value_zero (k : ℕ) :
    Wkp.value k (0 : Wkp mu Omega p k) = 0 := by
  rw [← Wkp.valueL_apply]
  exact map_zero _

private lemma wkp_value_neg (k : ℕ) (u : Wkp mu Omega p k) :
    Wkp.value k (-u) = -Wkp.value k u := by
  rw [← Wkp.valueL_apply, ← Wkp.valueL_apply]
  exact map_neg _ u

omit [FiniteDimensional ℝ E] in
private lemma w1p_value_neg (u : W1p mu Omega p) :
    W1p.value (-u) = -W1p.value u :=
  map_neg W1p.value u

end ZeroTrace

/-! ### Whole-space Laplacian resolvent -/

section WholeSpaceLaplacian

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma ae_volume_of_restrict_top {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μ : Measure α} {P : α → Prop}
    (h : ∀ᵐ x ∂(μ.restrict ((⊤ : Opens α) : Set α)), P x) : ∀ᵐ x ∂μ, P x :=
  h.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))

private lemma ae_restrict_top_of_volume {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μ : Measure α} {P : α → Prop}
    (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂(μ.restrict ((⊤ : Opens α) : Set α)), P x :=
  h.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))

/-- The resolvent operator `w ↦ w - (2π)⁻² Δw` from `W^{2,p}(E)` to `Lᵖ(E)`. -/
def wholeSpaceLaplacianOp {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Wkp (volume : Measure E) ⊤ p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  Wkp.valueL 2 -
    (((2 * π) ^ 2)⁻¹ : ℝ) •
      (((traceCLM ℝ E).compLpL p _).comp (Wkp.iteratedGradientL 1))

theorem wholeSpaceLaplacianOp_apply_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (w : Wkp (volume : Measure E) ⊤ p 2) :
    (wholeSpaceLaplacianOp w : E → ℝ) =ᵐ[volume] fun x ↦
      Wkp.value 2 w x - ((2 * π) ^ 2)⁻¹ * traceCLM ℝ E (Wkp.iteratedGradient 1 w x) := by
  have h1 := ae_volume_of_restrict_top (Lp.coeFn_sub (Wkp.valueL 2 w)
    ((((2 * π) ^ 2)⁻¹ : ℝ) • ((traceCLM ℝ E).compLpL p _ (Wkp.iteratedGradientL 1 w))))
  have h2 := ae_volume_of_restrict_top (Lp.coeFn_smul (((2 * π) ^ 2)⁻¹ : ℝ)
    ((traceCLM ℝ E).compLpL p _ (Wkp.iteratedGradientL 1 w)))
  have h3 := ae_volume_of_restrict_top
    ((traceCLM ℝ E).coeFn_compLpL (p := p) (Wkp.iteratedGradient 1 w))
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change (Wkp.valueL 2 w - (((2 * π) ^ 2)⁻¹ : ℝ) •
    ((traceCLM ℝ E).compLpL p _ (Wkp.iteratedGradientL 1 w))) x = _
  rw [hx1, Pi.sub_apply, hx2, Pi.smul_apply, smul_eq_mul, Wkp.valueL_apply,
    Wkp.iteratedGradientL_apply, hx3]

private def toVolLp {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) ≃ₗᵢ[ℝ]
      Lp ℝ p (volume : Measure E) :=
  castLpₗᵢ (𝕜 := ℝ) (by simp)

private def ofRealVol {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    Lp ℂ p (volume : Measure E) :=
  Complex.ofRealCLM.compLp (toVolLp f)

private lemma ofRealVol_apply_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    (ofRealVol f : E → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (p := p) (toVolLp f)] with x hx
  change Complex.ofRealCLM.compLp (toVolLp f) x = _
  rw [hx, Complex.ofRealCLM_apply]
  exact congrArg Complex.ofReal (coeFn_castLpₗᵢ _ f x)

private lemma ofRealVol_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ofRealVol (E := E)
      (0 : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) = 0 := by
  refine Lp.ext ?_
  filter_upwards [ofRealVol_apply_ae (E := E) (p := p) 0,
    ae_volume_of_restrict_top (Lp.coeFn_zero ℝ p
      ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))),
    Lp.coeFn_zero ℂ p (volume : Measure E)] with x h1 h2 h3
  rw [h1, h2, Pi.zero_apply, Complex.ofReal_zero, h3, Pi.zero_apply]

private lemma laplacian_toTemperedDistribution_ofRealVol_wkp2 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (w : Wkp (volume : Measure E) ⊤ p 2) :
    Δ (Lp.toTemperedDistribution (ofRealVol (Wkp.value 2 w))) =
      Lp.toTemperedDistribution
        (ofRealVol ((traceCLM ℝ E).compLpL p _ (Wkp.iteratedGradient 1 w))) := by
  apply TemperedDistribution.ext_real
  intro φ hφ
  set ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, φ.smooth ⊤, hφ, subset_univ _⟩
  have hΔ : Δ (φ.postcompCLM Complex.ofRealCLM) =
      (Δ φ).postcompCLM Complex.ofRealCLM := by
    ext x
    simp only [SchwartzMap.laplacian_apply, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply]
    exact ((φ.smooth 2).contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  rw [TemperedDistribution.laplacian_apply_apply, hΔ, ofRealVol, ofRealVol,
    Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM,
    Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
  congr 1
  have hl : (∫ x, (Δ φ) x * toVolLp (Wkp.value 2 w) x ∂volume) =
      ∫ x, Δ (ψ : E → ℝ) x • Wkp.value 2 w x ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.laplacian_apply, toVolLp, coeFn_castLpₗᵢ, smul_eq_mul]
    rfl
  have hr : (∫ x, φ x * toVolLp ((traceCLM ℝ E).compLpL p _ (Wkp.iteratedGradient 1 w)) x
      ∂volume) =
      ∫ x, (ψ : E → ℝ) x •
        LinearMap.trace ℝ E (Wkp.iteratedGradient 1 w x) ∂volume := by
    have htr := ae_volume_of_restrict_top
      ((traceCLM ℝ E).coeFn_compLpL (p := p) (Wkp.iteratedGradient 1 w))
    refine integral_congr_ae (htr.mono fun x hx ↦ ?_)
    dsimp only
    rw [toVolLp, coeFn_castLpₗᵢ, hx]
    dsimp only
    rw [traceCLM_apply, smul_eq_mul]
    rfl
  rw [hl, hr]
  exact Wkp.integral_laplacian_smul_value_eq w ψ

private lemma besselPotential_two_ofRealVol_wkp2 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (w : Wkp (volume : Measure E) ⊤ p 2) :
    besselPotential E ℂ 2 (Lp.toTemperedDistribution (ofRealVol (Wkp.value 2 w))) =
      Lp.toTemperedDistribution (ofRealVol (wholeSpaceLaplacianOp w)) := by
  rw [besselPotential_two_eq_sub_laplacian, laplacian_toTemperedDistribution_ofRealVol_wkp2 w]
  have hlin : ofRealVol (wholeSpaceLaplacianOp w) =
      ofRealVol (Wkp.value 2 w) -
        ((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ) •
          ofRealVol ((traceCLM ℝ E).compLpL p _ (Wkp.iteratedGradient 1 w)) := by
    refine Lp.ext ?_
    have htr := ae_volume_of_restrict_top
      ((traceCLM ℝ E).coeFn_compLpL (p := p) (Wkp.iteratedGradient 1 w))
    filter_upwards [ofRealVol_apply_ae (wholeSpaceLaplacianOp w),
      wholeSpaceLaplacianOp_apply_ae w,
      Lp.coeFn_sub (ofRealVol (Wkp.value 2 w))
        (((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ) •
          ofRealVol ((traceCLM ℝ E).compLpL p _ (Wkp.iteratedGradient 1 w))),
      Lp.coeFn_smul ((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)
        (ofRealVol ((traceCLM ℝ E).compLpL p _ (Wkp.iteratedGradient 1 w))),
      ofRealVol_apply_ae (Wkp.value 2 w),
      ofRealVol_apply_ae ((traceCLM ℝ E).compLpL p _ (Wkp.iteratedGradient 1 w)),
      htr] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h3, Pi.sub_apply, h4, Pi.smul_apply, h5, h6, h7, smul_eq_mul]
    push_cast
    rfl
  rw [hlin, Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_smul]
  congr 1

private lemma wholeSpaceLaplacianOp_injective {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (wholeSpaceLaplacianOp (E := E) (p := p)) := by
  intro w₁ w₂ h
  have hsub : wholeSpaceLaplacianOp (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
  have hB : besselPotential E ℂ 2
      (Lp.toTemperedDistribution (ofRealVol (Wkp.value 2 (w₁ - w₂)))) = 0 := by
    rw [besselPotential_two_ofRealVol_wkp2, hsub, ofRealVol_zero, Lp.toTemperedDistribution_zero]
  have hT : Lp.toTemperedDistribution (ofRealVol (Wkp.value 2 (w₁ - w₂))) = 0 := by
    have := congrArg (besselPotential E ℂ (-2)) hB
    rw [besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
      ContinuousLinearMap.id_apply, map_zero] at this
    exact this
  have hae : (ofRealVol (Wkp.value 2 (w₁ - w₂)) : E → ℂ) =ᵐ[volume] (0 : E → ℂ) := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq
      (ofRealVol (Wkp.value 2 (w₁ - w₂))) (locallyIntegrable_const (0 : ℂ)) fun φ ↦ ?_
    rw [hT]
    simp
  have hv0 : Wkp.value 2 (w₁ - w₂) = 0 := by
    refine Lp.ext (ae_restrict_top_of_volume ?_)
    filter_upwards [hae, ofRealVol_apply_ae (Wkp.value 2 (w₁ - w₂)),
      ae_volume_of_restrict_top (Lp.coeFn_zero ℝ p
        ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))] with x h1 h2 h3
    have hre : (Wkp.value 2 (w₁ - w₂) x : ℂ) = 0 := h2.symm.trans h1
    rw [Complex.ofReal_eq_zero.1 hre]
    exact h3.symm
  exact sub_eq_zero.1 (Wkp.ext 2 (hv0.trans (wkp_value_zero 2).symm))

private lemma exists_wkp2_of_memSobolev_two_clm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (L : ℂ →L[ℝ] ℝ) {z : Lp ℂ p (volume : Measure E)}
    (hz : MemSobolev (2 : ℕ) p (z : 𝓢'(E, ℂ))) :
    ∃ w : Wkp (volume : Measure E) ⊤ p 2,
      (Wkp.value 2 w : E → ℝ) =ᵐ[volume] L.compLp z := by
  have hz' : MemSobolev (((1 : ℕ) : ℝ) + 1) p (z : 𝓢'(E, ℂ)) := by
    convert hz using 1; norm_num
  have h1 : ∀ v₁ : E, MemSobolev (1 : ℕ) p (∂_{v₁} (z : 𝓢'(E, ℂ))) := fun v₁ ↦
    ((memSobolev_natCast_add_one_iff hp hp_top (k := 1)).1 hz').2 v₁
  have h2 : ∀ v₁ v₂ : E,
      MemSobolev (0 : ℕ) p (∂_{v₂} (∂_{v₁} (z : 𝓢'(E, ℂ)))) := fun v₁ v₂ ↦ by
    have h1' : MemSobolev (((0 : ℕ) : ℝ) + 1) p (∂_{v₁} (z : 𝓢'(E, ℂ))) := by
      convert h1 v₁ using 1; norm_num
    exact ((memSobolev_natCast_add_one_iff hp hp_top (k := 0)).1 h1').2 v₂
  have hvol : (volume : Measure E) = (volume : Measure E).restrict ((⊤ : Opens E) : Set E) := by
    simp
  have h_wkp : ∃ w : Wkp (volume : Measure E) ⊤ p 2,
      Wkp.value 2 w = castLpₗᵢ (𝕜 := ℝ) hvol (L.compLp z) := by
    rw [Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn]
    intro v₁
    have h1_0 : MemSobolev (0 : ℝ) p (∂_{v₁} (z : 𝓢'(E, ℂ))) :=
      (h1 v₁).mono_of_one_lt hp hp_top (by norm_num)
    obtain ⟨z₁, hz₁⟩ := memSobolev_zero_iff.1 h1_0
    have hwd1 : HasWeakLineDerivOn (volume : Measure E) ⊤ z z₁ v₁ :=
      (hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_eq z z₁ v₁).2 hz₁
    have hwd1L : HasWeakLineDerivOn (volume : Measure E) ⊤ (L.compLp z) (L.compLp z₁) v₁ := by
      refine ((hwd1.clm_comp L).congr_ae ?_).congr_ae_deriv ?_
      · exact ae_restrict_top_of_volume (Filter.EventuallyEq.symm (L.coeFn_compLp z))
      · exact ae_restrict_top_of_volume (Filter.EventuallyEq.symm (L.coeFn_compLp z₁))
    have hd1 : ∃ d : Wkp (volume : Measure E) ⊤ p 1,
        Wkp.value 1 d = castLpₗᵢ (𝕜 := ℝ) hvol (L.compLp z₁) := by
      rw [Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn]
      intro v₂
      obtain ⟨z₂, hz₂⟩ := memSobolev_zero_iff.1 (by simpa [hz₁] using h2 v₁ v₂)
      have hwd2 : HasWeakLineDerivOn (volume : Measure E) ⊤ z₁ z₂ v₂ :=
        (hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_eq z₁ z₂ v₂).2 hz₂
      have hwd2L :
          HasWeakLineDerivOn (volume : Measure E) ⊤ (L.compLp z₁) (L.compLp z₂) v₂ := by
        refine ((hwd2.clm_comp L).congr_ae ?_).congr_ae_deriv ?_
        · exact ae_restrict_top_of_volume (Filter.EventuallyEq.symm (L.coeFn_compLp z₁))
        · exact ae_restrict_top_of_volume (Filter.EventuallyEq.symm (L.coeFn_compLp z₂))
      refine ⟨castLpₗᵢ (𝕜 := ℝ) hvol (L.compLp z₂), ?_⟩
      refine (hwd2L.congr_ae
        (.of_forall fun x ↦ (coeFn_castLpₗᵢ hvol _ x).symm)).congr_ae_deriv
        (.of_forall fun x ↦ ?_)
      rw [Wkp.value_zero]
      exact (coeFn_castLpₗᵢ hvol _ x).symm
    obtain ⟨d, hd⟩ := hd1
    refine ⟨d, ?_⟩
    exact (hwd1L.congr_ae (.of_forall fun x ↦ (coeFn_castLpₗᵢ hvol _ x).symm)).congr_ae_deriv
      (hd.symm ▸ .of_forall fun x ↦ (coeFn_castLpₗᵢ hvol _ x).symm)
  obtain ⟨w, hw⟩ := h_wkp
  refine ⟨w, ?_⟩
  rw [hw]
  exact Filter.Eventually.of_forall fun x ↦ coeFn_castLpₗᵢ hvol (L.compLp z) x

private lemma wholeSpaceLaplacianOp_surjective_with_bessel {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (f : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    ∃ w : Wkp (volume : Measure E) ⊤ p 2,
      wholeSpaceLaplacianOp w = f ∧
      Lp.toTemperedDistribution (ofRealVol (Wkp.value 2 w)) =
        besselPotential E ℂ (-2) (Lp.toTemperedDistribution (ofRealVol f)) := by
  set U : 𝓢'(E, ℂ) := besselPotential E ℂ (-2) (Lp.toTemperedDistribution (ofRealVol f))
  have hB2U : besselPotential E ℂ 2 U = Lp.toTemperedDistribution (ofRealVol f) := by
    rw [besselPotential_besselPotential_apply]
    norm_num
  have hU_mem : MemSobolev (2 : ℕ) p U := ⟨ofRealVol f, by simpa using hB2U⟩
  obtain ⟨z, hz⟩ := memSobolev_zero_iff.1 (hU_mem.mono_of_one_lt hp hp_top (by norm_num))
  have hz_mem : MemSobolev (2 : ℕ) p (z : 𝓢'(E, ℂ)) := hz ▸ hU_mem
  obtain ⟨w_re, hre⟩ := exists_wkp2_of_memSobolev_two_clm hp hp_top Complex.reCLM hz_mem
  obtain ⟨w_im, him⟩ := exists_wkp2_of_memSobolev_two_clm hp hp_top Complex.imCLM hz_mem
  have hz_eq : z = ofRealVol (Wkp.value 2 w_re) + Complex.I • ofRealVol (Wkp.value 2 w_im) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (ofRealVol (Wkp.value 2 w_re))
        (Complex.I • ofRealVol (Wkp.value 2 w_im)),
      Lp.coeFn_smul Complex.I (ofRealVol (Wkp.value 2 w_im)),
      ofRealVol_apply_ae (Wkp.value 2 w_re), ofRealVol_apply_ae (Wkp.value 2 w_im),
      hre, him, Complex.reCLM.coeFn_compLp z, Complex.imCLM.coeFn_compLp z]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6, h7, h8, smul_eq_mul, mul_comm]
    exact (Complex.re_add_im (z x)).symm
  let Lc : Lp ℂ p (volume : Measure E) :=
    ofRealVol (wholeSpaceLaplacianOp w_re) + Complex.I • ofRealVol (wholeSpaceLaplacianOp w_im)
  have hB2 : Lp.toTemperedDistribution Lc = Lp.toTemperedDistribution (ofRealVol f) := by
    rw [Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul,
      ← besselPotential_two_ofRealVol_wkp2 w_re, ← besselPotential_two_ofRealVol_wkp2 w_im,
      ← map_smul, ← map_add, ← Lp.toTemperedDistribution_smul,
      ← Lp.toTemperedDistribution_add, ← hz_eq, ← hz, hB2U]
  have hae : (Lc : E → ℂ) =ᵐ[volume] (ofRealVol f : E → ℂ) := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq Lc
      ((Lp.memLp (ofRealVol f)).locallyIntegrable Fact.out) fun φ ↦ ?_
    rw [hB2, Lp.toTemperedDistribution_apply]
  have hre_eq : wholeSpaceLaplacianOp w_re = f := by
    refine Lp.ext (ae_restrict_top_of_volume ?_)
    filter_upwards [hae,
      Lp.coeFn_add (ofRealVol (wholeSpaceLaplacianOp w_re))
        (Complex.I • ofRealVol (wholeSpaceLaplacianOp w_im)),
      Lp.coeFn_smul Complex.I (ofRealVol (wholeSpaceLaplacianOp w_im)),
      ofRealVol_apply_ae (wholeSpaceLaplacianOp w_re),
      ofRealVol_apply_ae (wholeSpaceLaplacianOp w_im),
      ofRealVol_apply_ae f] with x h0 h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, smul_eq_mul] at h0
    have := congrArg Complex.re h0
    simpa using this
  have him_eq : wholeSpaceLaplacianOp w_im = 0 := by
    refine Lp.ext (ae_restrict_top_of_volume ?_)
    filter_upwards [hae,
      Lp.coeFn_add (ofRealVol (wholeSpaceLaplacianOp w_re))
        (Complex.I • ofRealVol (wholeSpaceLaplacianOp w_im)),
      Lp.coeFn_smul Complex.I (ofRealVol (wholeSpaceLaplacianOp w_im)),
      ofRealVol_apply_ae (wholeSpaceLaplacianOp w_re),
      ofRealVol_apply_ae (wholeSpaceLaplacianOp w_im),
      ofRealVol_apply_ae f,
      ae_volume_of_restrict_top (Lp.coeFn_zero ℝ p
        ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))]
      with x h0 h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, smul_eq_mul] at h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add] at this
    exact this.trans h6.symm
  have hwim0 : w_im = 0 := wholeSpaceLaplacianOp_injective (him_eq.trans (map_zero _).symm)
  refine ⟨w_re, hre_eq, ?_⟩
  have hof0 : ofRealVol (Wkp.value 2 w_im) = 0 := by
    rw [hwim0, wkp_value_zero 2, ofRealVol_zero]
  rw [hof0, smul_zero, add_zero] at hz_eq
  rw [← hz_eq, ← hz]

/-- Bounded linear isomorphism `w ↦ w - (2π)⁻² Δw` from `W^{2,p}(E)` onto `Lᵖ(E)` for
`1 < p < ∞`. -/
def wholeSpaceLaplacianResolvent {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Wkp (volume : Measure E) ⊤ p 2 ≃L[ℝ]
      Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  ContinuousLinearEquiv.ofBijective (wholeSpaceLaplacianOp (E := E) (p := p))
    (LinearMap.ker_eq_bot.2 wholeSpaceLaplacianOp_injective)
    (LinearMap.range_eq_top.2 fun f ↦
      let ⟨w, hw, _⟩ := wholeSpaceLaplacianOp_surjective_with_bessel hp hp_top f
      ⟨w, hw⟩)

theorem wholeSpaceLaplacianResolvent_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (w : Wkp (volume : Measure E) ⊤ p 2) :
    wholeSpaceLaplacianResolvent hp hp_top w = wholeSpaceLaplacianOp w := by
  rfl

/-- Cross-exponent compatibility of the whole-space Laplacian resolvent: if `f₁ ∈ Lᵖ(E)` and
`f₂ ∈ Lˢ(E)` agree a.e., then their `W^{2,p}` and `W^{2,s}` resolvent images agree a.e. -/
theorem wholeSpaceLaplacianResolvent_symm_ae_eq {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hs : 1 < s) (hs_top : s ≠ ⊤)
    {f₁ : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    {f₂ : Lp ℝ s ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hf : (f₁ : E → ℝ) =ᵐ[volume] (f₂ : E → ℝ)) :
    (Wkp.value 2 ((wholeSpaceLaplacianResolvent hp hp_top).symm f₁) : E → ℝ) =ᵐ[volume]
      (Wkp.value 2 ((wholeSpaceLaplacianResolvent hs hs_top).symm f₂) : E → ℝ) := by
  obtain ⟨w₁, hw₁, hB₁⟩ := wholeSpaceLaplacianOp_surjective_with_bessel hp hp_top f₁
  obtain ⟨w₂, hw₂, hB₂⟩ := wholeSpaceLaplacianOp_surjective_with_bessel hs hs_top f₂
  have heq₁ : (wholeSpaceLaplacianResolvent hp hp_top).symm f₁ = w₁ := by
    rw [← hw₁]; exact (wholeSpaceLaplacianResolvent hp hp_top).symm_apply_apply w₁
  have heq₂ : (wholeSpaceLaplacianResolvent hs hs_top).symm f₂ = w₂ := by
    rw [← hw₂]; exact (wholeSpaceLaplacianResolvent hs hs_top).symm_apply_apply w₂
  rw [heq₁, heq₂]
  have hTf : Lp.toTemperedDistribution (ofRealVol f₁) =
      Lp.toTemperedDistribution (ofRealVol f₂) := by
    ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [ofRealVol_apply_ae f₁, ofRealVol_apply_ae f₂, hf] with x h1 h2 h3
    rw [h1, h2, h3]
  have hTw : Lp.toTemperedDistribution (ofRealVol (Wkp.value 2 w₁)) =
      Lp.toTemperedDistribution (ofRealVol (Wkp.value 2 w₂)) := by
    rw [hB₁, hB₂, hTf]
  have haeC : (ofRealVol (Wkp.value 2 w₁) : E → ℂ) =ᵐ[volume]
      (ofRealVol (Wkp.value 2 w₂) : E → ℂ) := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (ofRealVol (Wkp.value 2 w₁))
      ((Lp.memLp (ofRealVol (Wkp.value 2 w₂))).locallyIntegrable Fact.out) fun φ ↦ ?_
    rw [hTw, Lp.toTemperedDistribution_apply]
  filter_upwards [haeC, ofRealVol_apply_ae (Wkp.value 2 w₁),
    ofRealVol_apply_ae (Wkp.value 2 w₂)] with x h0 h1 h2
  exact Complex.ofReal_injective (h1.symm.trans (h0.trans h2))

end WholeSpaceLaplacian

/-! ### Whole-space constant-coefficient elliptic resolvent -/

section WholeSpaceConst

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The constant-coefficient resolvent `w ↦ w - (2π)⁻² tr(A ∘ D²w)` on `W^{2,p}(E)`. -/
def wholeSpaceConstOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : E →L[ℝ] E) :
    Wkp (volume : Measure E) ⊤ p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  Wkp.valueL 2 -
    (((2 * π) ^ 2)⁻¹ : ℝ) •
      ((((traceCLM ℝ E).comp (ContinuousLinearMap.compL ℝ E E E A)).compLpL p _).comp
        (Wkp.iteratedGradientL 1))

theorem wholeSpaceConstOp_apply_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : E →L[ℝ] E)
    (w : Wkp (volume : Measure E) ⊤ p 2) :
    (wholeSpaceConstOp A w : E → ℝ) =ᵐ[volume] fun x ↦
      Wkp.value 2 w x -
        ((2 * π) ^ 2)⁻¹ * traceCLM ℝ E (A ∘L Wkp.iteratedGradient 1 w x) := by
  set T : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (traceCLM ℝ E).comp (ContinuousLinearMap.compL ℝ E E E A)
  have h1 := ae_volume_of_restrict_top (Lp.coeFn_sub (Wkp.valueL 2 w)
    ((((2 * π) ^ 2)⁻¹ : ℝ) • (T.compLpL p _ (Wkp.iteratedGradientL 1 w))))
  have h2 := ae_volume_of_restrict_top
    (Lp.coeFn_smul (((2 * π) ^ 2)⁻¹ : ℝ) (T.compLpL p _ (Wkp.iteratedGradientL 1 w)))
  have h3 := ae_volume_of_restrict_top (T.coeFn_compLpL (p := p) (Wkp.iteratedGradient 1 w))
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change (Wkp.valueL 2 w -
    (((2 * π) ^ 2)⁻¹ : ℝ) • (T.compLpL p _ (Wkp.iteratedGradientL 1 w))) x = _
  rw [hx1, Pi.sub_apply, hx2, Pi.smul_apply, smul_eq_mul, Wkp.valueL_apply,
    Wkp.iteratedGradientL_apply, hx3]
  rfl

private lemma compLp_cle_exists {p : ℝ≥0∞} [Fact (1 ≤ p)] {U W : Opens E}
    (e : E ≃L[ℝ] E) (hUW : (U : Set E) = e ⁻¹' W)
    (f : Lp ℝ p ((volume : Measure E).restrict W)) :
    ∃ f' : Lp ℝ p ((volume : Measure E).restrict U),
      (f' : E → ℝ) =ᵐ[(volume : Measure E).restrict U] fun x ↦ f (e x) := by
  have habs : 0 < |(e : E →L[ℝ] E).det| :=
    abs_pos.2 (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  have hmaps : MapsTo e U W := fun x hx ↦ by rwa [hUW] at hx
  have hmap : ((volume : Measure E).restrict U).map e ≤
      (ENNReal.ofReal |(e : E →L[ℝ] E).det|)⁻¹ • (volume : Measure E).restrict W :=
    map_restrict_le_smul_restrict_of_differentiableOn volume U.isOpen
      e.differentiable.differentiableOn e.injective.injOn hmaps habs
      fun x _ ↦ by rw [e.fderiv]
  have hC' : (ENNReal.ofReal |(e : E →L[ℝ] E).det|)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 habs).ne'
  exact ⟨Lp.compOfMapLeSmul ℝ e.continuous.aemeasurable hC' hmap f,
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) e.continuous.aemeasurable hC' hmap f⟩

private lemma qmp_cle_top (e : E ≃L[ℝ] E) :
    QuasiMeasurePreserving e (volume : Measure E) (volume : Measure E) :=
  Measure.ContinuousLinearMap.quasiMeasurePreserving volume (e : E →L[ℝ] E)
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

private lemma qmp_cle_restrict {U W : Opens E}
    (e : E ≃L[ℝ] E) (hUW : (U : Set E) = e ⁻¹' W) :
    QuasiMeasurePreserving e ((volume : Measure E).restrict U) ((volume : Measure E).restrict W) :=
  (qmp_cle_top e).restrict fun x hx ↦ by rwa [hUW] at hx

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_cle_comp_adjoint_eq_symmPart [Nontrivial E]
    {A : E →L[ℝ] E} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ) :
    ∃ e : E ≃L[ℝ] E,
      (e : E →L[ℝ] E) ∘L (e : E →L[ℝ] E).adjoint =
        (2⁻¹ : ℝ) • (A + A.adjoint) := by
  have hS :
      (((2⁻¹ : ℝ) • (A + A.adjoint) : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
    fun x y ↦ by
      simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
      ring
  have hSA (ξ : E) :
      ⟪((2⁻¹ : ℝ) • (A + A.adjoint)) ξ, ξ⟫_ℝ = ⟪A ξ, ξ⟫_ℝ := by
    simp [inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm (A ξ) ξ]
    ring
  obtain ⟨e, hee, -, -⟩ :=
    ContinuousLinearMap.exists_continuousLinearEquiv_comp_adjoint_eq_of_isSymmetric
      (ν := (0 : E)) _ hS hlam (fun ξ ↦ (hSA ξ).symm ▸ hA ξ)
  exact ⟨e, hee⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma traceCLM_comp_adjoint_symm_comp {A : E →L[ℝ] E} (e : E ≃L[ℝ] E)
    (hee :
      (e : E →L[ℝ] E) ∘L (e : E →L[ℝ] E).adjoint = (2⁻¹ : ℝ) • (A + A.adjoint))
    (M : E →L[ℝ] E) (hM : M.adjoint = M) :
    traceCLM ℝ E
        (A ∘L ((e.symm : E →L[ℝ] E).adjoint ∘L M ∘L (e.symm : E →L[ℝ] E))) =
      traceCLM ℝ E M := by
  have hMsym : ((e.symm : E →L[ℝ] E).adjoint ∘L M ∘L (e.symm : E →L[ℝ] E)).adjoint =
      (e.symm : E →L[ℝ] E).adjoint ∘L M ∘L (e.symm : E →L[ℝ] E) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hM, ContinuousLinearMap.comp_assoc]
  have he_adj : (e : E →L[ℝ] E).adjoint ∘L (e.symm : E →L[ℝ] E).adjoint =
      ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp]
    have hcomp :
        (e.symm : E →L[ℝ] E) ∘L (e : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
      ext x; simp
    rw [hcomp, ContinuousLinearMap.adjoint_id]
  rw [← A.traceCLM_symmPart_comp _ hMsym, ← hee]
  have h1 : ((e : E →L[ℝ] E) ∘L (e : E →L[ℝ] E).adjoint) ∘L
      ((e.symm : E →L[ℝ] E).adjoint ∘L M ∘L (e.symm : E →L[ℝ] E)) =
      (e : E →L[ℝ] E) ∘L M ∘L (e.symm : E →L[ℝ] E) := by
    calc ((e : E →L[ℝ] E) ∘L (e : E →L[ℝ] E).adjoint) ∘L
          ((e.symm : E →L[ℝ] E).adjoint ∘L M ∘L (e.symm : E →L[ℝ] E))
        = (e : E →L[ℝ] E) ∘L
            (((e : E →L[ℝ] E).adjoint ∘L (e.symm : E →L[ℝ] E).adjoint) ∘L
              (M ∘L (e.symm : E →L[ℝ] E))) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (e : E →L[ℝ] E) ∘L M ∘L (e.symm : E →L[ℝ] E) := by
          rw [he_adj, ContinuousLinearMap.id_comp]
  rw [h1]
  exact e.traceCLM_comp_comp_symm M

private lemma wholeSpaceConstOp_eq_laplacian_of_subsingleton [Subsingleton E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : E →L[ℝ] E) :
    wholeSpaceConstOp (E := E) (p := p) A = wholeSpaceLaplacianOp := by
  apply ContinuousLinearMap.ext
  intro u
  refine Lp.ext (ae_restrict_top_of_volume ?_)
  filter_upwards [wholeSpaceConstOp_apply_ae A u, wholeSpaceLaplacianOp_apply_ae u]
    with x h1 h2
  have hD0 : Wkp.iteratedGradient 1 u x = 0 := Subsingleton.elim _ _
  rw [h1, h2, hD0, ContinuousLinearMap.comp_zero]

private lemma wholeSpaceConstOp_injective {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A : E →L[ℝ] E} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ) :
    Function.Injective (wholeSpaceConstOp (E := E) (p := p) A) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [wholeSpaceConstOp_eq_laplacian_of_subsingleton A]
    exact wholeSpaceLaplacianOp_injective
  · obtain ⟨e, hee⟩ := exists_cle_comp_adjoint_eq_symmPart hlam hA
    intro u₁ u₂ hu
    have hsub : wholeSpaceConstOp A (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
    obtain ⟨v, hv_val, hv_hess, -⟩ :=
      Wkp.exists_value_ae_eq_comp_continuousLinearEquiv (mu := volume) e
        (by simp : ((⊤ : Opens E) : Set E) = e ⁻¹' ((⊤ : Opens E) : Set E)) (u₁ - u₂)
    have hv_val' := ae_volume_of_restrict_top hv_val
    have hv_hess' := ae_volume_of_restrict_top hv_hess
    have hqmp := qmp_cle_top e
    have hv_zero : wholeSpaceLaplacianOp v = 0 := by
      refine Lp.ext (ae_restrict_top_of_volume ?_)
      have hzero : (wholeSpaceConstOp A (u₁ - u₂) : E → ℝ) =ᵐ[volume] 0 := by
        rw [hsub]
        exact ae_volume_of_restrict_top (Lp.coeFn_zero ℝ p
          ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
      have hadj := ae_volume_of_restrict_top (Wkp.adjoint_iteratedGradient_one_ae_eq (u₁ - u₂))
      filter_upwards [wholeSpaceLaplacianOp_apply_ae v, hv_val', hv_hess',
        hqmp.ae (wholeSpaceConstOp_apply_ae A (u₁ - u₂)), hqmp.ae hzero, hqmp.ae hadj,
        ae_volume_of_restrict_top (Lp.coeFn_zero ℝ p
          ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))]
        with x h1 h2 h3 h4 h5 h6 h7
      rw [h1, h2, h3, ContinuousLinearMap.traceCLM_comp_comm, ContinuousLinearMap.comp_assoc, hee,
        ContinuousLinearMap.traceCLM_comp_comm, A.traceCLM_symmPart_comp _ h6, ← h4, h5,
        Pi.zero_apply]
      exact h7.symm
    have hv0 : v = 0 := wholeSpaceLaplacianOp_injective (hv_zero.trans (map_zero _).symm)
    have hqmp_inv := qmp_cle_top e.symm
    have hu0 : Wkp.value 2 (u₁ - u₂) = 0 := by
      refine Lp.ext (ae_restrict_top_of_volume ?_)
      have hv_ae0 : (Wkp.value 2 v : E → ℝ) =ᵐ[volume] 0 := by
        rw [hv0, wkp_value_zero 2]
        exact ae_volume_of_restrict_top (Lp.coeFn_zero ℝ p
          ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
      filter_upwards [hqmp_inv.ae hv_val', hqmp_inv.ae hv_ae0,
        ae_volume_of_restrict_top (Lp.coeFn_zero ℝ p
          ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))] with x h1 h2 h3
      have : Wkp.value 2 (u₁ - u₂) x = Wkp.value 2 v (e.symm x) := by
        simpa using h1.symm
      rw [this, h2, Pi.zero_apply]
      exact h3.symm
    exact sub_eq_zero.1 (Wkp.ext 2 (hu0.trans (wkp_value_zero 2).symm))

private lemma wholeSpaceConstOp_surjective_via_cle {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {A : E →L[ℝ] E} (e : E ≃L[ℝ] E)
    (hee :
      (e : E →L[ℝ] E) ∘L (e : E →L[ℝ] E).adjoint = (2⁻¹ : ℝ) • (A + A.adjoint))
    (f : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    ∃ (f_e : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
      (u : Wkp (volume : Measure E) ⊤ p 2),
      (f_e : E → ℝ) =ᵐ[volume] (fun x ↦ f (e x)) ∧
      (Wkp.value 2 u : E → ℝ) =ᵐ[volume]
        (fun x ↦ Wkp.value 2 ((wholeSpaceLaplacianResolvent hp hp_top).symm f_e) (e.symm x)) ∧
      wholeSpaceConstOp A u = f := by
  obtain ⟨f_e, hf_e⟩ := compLp_cle_exists e
    (by simp : ((⊤ : Opens E) : Set E) = e ⁻¹' ((⊤ : Opens E) : Set E)) f
  set v := (wholeSpaceLaplacianResolvent hp hp_top).symm f_e
  obtain ⟨u, hu_val, hu_hess, -⟩ :=
    Wkp.exists_value_ae_eq_comp_continuousLinearEquiv (mu := volume) e.symm
      (by simp : ((⊤ : Opens E) : Set E) = e.symm ⁻¹' ((⊤ : Opens E) : Set E)) v
  have hf_e' := ae_volume_of_restrict_top hf_e
  have hu_val' := ae_volume_of_restrict_top hu_val
  have hu_hess' := ae_volume_of_restrict_top hu_hess
  have hqmp_inv := qmp_cle_top e.symm
  have hAv : wholeSpaceLaplacianOp v = f_e :=
    (wholeSpaceLaplacianResolvent hp hp_top).apply_symm_apply f_e
  have hAu : wholeSpaceConstOp A u = f := by
    refine Lp.ext (ae_restrict_top_of_volume ?_)
    have hv_adj := ae_volume_of_restrict_top (Wkp.adjoint_iteratedGradient_one_ae_eq v)
    have hv_eq := wholeSpaceLaplacianOp_apply_ae v
    rw [hAv] at hv_eq
    filter_upwards [wholeSpaceConstOp_apply_ae A u, hu_val', hu_hess',
      hqmp_inv.ae hv_adj, hqmp_inv.ae hv_eq, hqmp_inv.ae hf_e']
      with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, traceCLM_comp_adjoint_symm_comp e hee _ h4, ← h5, h6]
    simp
  exact ⟨f_e, u, hf_e', hu_val', hAu⟩

/-- Bounded linear isomorphism `w ↦ w - (2π)⁻² tr(A ∘ D²w)` from `W^{2,p}(E)` onto `Lᵖ(E)` for
`1 < p < ∞` and coercive `A : E →L[ℝ] E`. -/
def wholeSpaceConstResolvent {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {A : E →L[ℝ] E} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ) :
    Wkp (volume : Measure E) ⊤ p 2 ≃L[ℝ]
      Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  ContinuousLinearEquiv.ofBijective (wholeSpaceConstOp (E := E) (p := p) A)
    (LinearMap.ker_eq_bot.2 (wholeSpaceConstOp_injective hlam hA))
    (LinearMap.range_eq_top.2 fun f ↦ by
      rcases subsingleton_or_nontrivial E with hE | hE
      · refine ⟨(wholeSpaceLaplacianResolvent hp hp_top).symm f, ?_⟩
        rw [wholeSpaceConstOp_eq_laplacian_of_subsingleton A]
        exact (wholeSpaceLaplacianResolvent hp hp_top).apply_symm_apply f
      · obtain ⟨e, hee⟩ := exists_cle_comp_adjoint_eq_symmPart hlam hA
        obtain ⟨_, u, -, -, hAu⟩ := wholeSpaceConstOp_surjective_via_cle hp hp_top e hee f
        exact ⟨u, hAu⟩)

theorem wholeSpaceConstResolvent_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {A : E →L[ℝ] E} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ)
    (w : Wkp (volume : Measure E) ⊤ p 2) :
    wholeSpaceConstResolvent hp hp_top hlam hA w = wholeSpaceConstOp A w := by
  rfl

/-- Cross-exponent compatibility of `wholeSpaceConstResolvent`. -/
theorem wholeSpaceConstResolvent_symm_ae_eq {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hs : 1 < s) (hs_top : s ≠ ⊤)
    {A : E →L[ℝ] E} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ)
    {f₁ : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    {f₂ : Lp ℝ s ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hf : (f₁ : E → ℝ) =ᵐ[volume] (f₂ : E → ℝ)) :
    (Wkp.value 2 ((wholeSpaceConstResolvent hp hp_top hlam hA).symm f₁) : E → ℝ) =ᵐ[volume]
      (Wkp.value 2 ((wholeSpaceConstResolvent hs hs_top hlam hA).symm f₂) : E → ℝ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hEq : ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤)
        (g : Lp ℝ r ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))),
        (wholeSpaceConstResolvent hr hr_top hlam hA).symm g =
          (wholeSpaceLaplacianResolvent hr hr_top).symm g := fun {r} _ hr hr_top g ↦ by
      apply wholeSpaceConstOp_injective hlam hA
      have h1 : wholeSpaceConstOp A ((wholeSpaceConstResolvent hr hr_top hlam hA).symm g) = g :=
        (wholeSpaceConstResolvent hr hr_top hlam hA).apply_symm_apply g
      have h2 : wholeSpaceConstOp A ((wholeSpaceLaplacianResolvent hr hr_top).symm g) = g := by
        rw [wholeSpaceConstOp_eq_laplacian_of_subsingleton A]
        exact (wholeSpaceLaplacianResolvent hr hr_top).apply_symm_apply g
      rw [h1, h2]
    rw [hEq hp hp_top f₁, hEq hs hs_top f₂]
    exact wholeSpaceLaplacianResolvent_symm_ae_eq hp hp_top hs hs_top hf
  · obtain ⟨e, hee⟩ := exists_cle_comp_adjoint_eq_symmPart hlam hA
    obtain ⟨f₁_e, u₁, hf₁_e, hu₁_val, hAu₁⟩ :=
      wholeSpaceConstOp_surjective_via_cle hp hp_top e hee f₁
    obtain ⟨f₂_e, u₂, hf₂_e, hu₂_val, hAu₂⟩ :=
      wholeSpaceConstOp_surjective_via_cle hs hs_top e hee f₂
    have heq₁ : (wholeSpaceConstResolvent hp hp_top hlam hA).symm f₁ = u₁ := by
      rw [← hAu₁]; exact (wholeSpaceConstResolvent hp hp_top hlam hA).symm_apply_apply u₁
    have heq₂ : (wholeSpaceConstResolvent hs hs_top hlam hA).symm f₂ = u₂ := by
      rw [← hAu₂]; exact (wholeSpaceConstResolvent hs hs_top hlam hA).symm_apply_apply u₂
    rw [heq₁, heq₂]
    have hqmp := qmp_cle_top e
    have hqmp_inv := qmp_cle_top e.symm
    have hfe : (f₁_e : E → ℝ) =ᵐ[volume] (f₂_e : E → ℝ) := by
      filter_upwards [hf₁_e, hqmp.ae hf, hf₂_e] with x h1 h2 h3
      rw [h1, h2, ← h3]
    have hv := wholeSpaceLaplacianResolvent_symm_ae_eq hp hp_top hs hs_top hfe
    filter_upwards [hu₁_val, hqmp_inv.ae hv, hu₂_val] with x h1 h2 h3
    rw [h1, h2, ← h3]

end WholeSpaceConst

/-! ### Half-space Laplacian resolvent -/

section HalfSpaceLaplacian

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma eq_zero_of_neg_eq {G : Type*} [AddCommGroup G] [Module ℝ G] {x : G}
    (h : -x = x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    calc x + x = x + -x := by rw [h]
      _ = 0 := add_neg_cancel x
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num)

private lemma measurePreserving_normalLinearReflection :
    MeasurePreserving (normalLinearReflection E) volume volume := by
  have hlin : (normalLinearReflection E : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =
      normalReflection E 0 := funext fun x ↦ by simp [normalReflection_apply]
  exact hlin ▸ measurePreserving_normalReflection (E := E) 0

private lemma exists_normalReflectionW1p {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    ∃ SR : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p →L[ℝ]
      W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p,
      (∀ v, (W1p.value (SR v) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume]
        fun x ↦ W1p.value v (normalLinearReflection E x)) ∧
      (W1p.hyperplaneTrace hp_top 0).comp SR = W1p.hyperplaneTrace hp_top 0 := by
  let R : WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E) :=
    (normalLinearReflection E).toContinuousLinearEquiv
  have hdet : |(R : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).det| = 1 := by
    have hR2 : (R : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).comp
        (R : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) = ContinuousLinearMap.id ℝ _ := by
      ext x; exact normalLinearReflection_normalLinearReflection x
    have hd : ((R : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).det) ^ 2 = 1 := by
      have h1 := congrArg ContinuousLinearMap.det hR2
      rw [show (ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E))).det = 1 from LinearMap.det_id] at h1
      simpa only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp, sq] using h1
    nlinarith [sq_abs ((R : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).det),
      abs_nonneg ((R : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).det)]
  have hR_norm : ∀ x ∈ ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))),
      ‖fderiv ℝ R x‖ ≤ ‖(R : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))‖ :=
    fun x _ ↦ le_of_eq (by rw [R.fderiv])
  have hR_det : ∀ x ∈ ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))),
      (1 : ℝ) ≤ |(fderiv ℝ R x).det| := fun x _ ↦ le_of_eq (by rw [R.fderiv, hdet])
  obtain ⟨SR, hSR_val⟩ :
      ∃ SR : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p →L[ℝ]
        W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p,
        ∀ v, (W1p.value (SR v) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume]
          fun x ↦ W1p.value v (R x) :=
    ⟨W1p.compL (U := (⊤ : Opens (WithLp 2 (ℝ × E)))) (V := (⊤ : Opens (WithLp 2 (ℝ × E))))
        R hp_top R.differentiable.differentiableOn R.injective.injOn
        (mapsTo_univ _ _) hR_norm (by norm_num : (0 : ℝ) < 1) hR_det,
      fun v ↦ ae_volume_of_restrict_top (W1p.value_compL_ae
        (U := (⊤ : Opens (WithLp 2 (ℝ × E)))) (V := (⊤ : Opens (WithLp 2 (ℝ × E))))
        R hp_top R.differentiable.differentiableOn R.injective.injOn
        (mapsTo_univ _ _) hR_norm (by norm_num : (0 : ℝ) < 1) hR_det v)⟩
  refine ⟨SR, hSR_val, W1p.hyperplaneTrace_unique hp_top 0 _ fun φ ↦ ?_⟩
  let φR : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) :=
    ⟨fun x ↦ φ (R x), φ.contDiff.comp R.contDiff,
      φ.hasCompactSupport.comp_homeomorph R.toHomeomorph, subset_univ _⟩
  have hSR_test : SR (W1p.ofTestFunctionₗ volume ⊤ p φ) = W1p.ofTestFunctionₗ volume ⊤ p φR := by
    refine W1p.ext_value (Lp.ext (ae_restrict_top_of_volume ?_))
    have hφ1 := ae_volume_of_restrict_top (testFunctionLp_apply_ae (mu := volume) p φ)
    have hφ2 := ae_volume_of_restrict_top (testFunctionLp_apply_ae (mu := volume) p φR)
    filter_upwards [hSR_val (W1p.ofTestFunctionₗ volume ⊤ p φ), (qmp_cle_top R).ae hφ1, hφ2]
      with x hx1 hx2 hx3
    rw [hx1, W1p.value_ofTestFunctionₗ, W1p.value_ofTestFunctionₗ, hx2, hx3]; rfl
  rw [ContinuousLinearMap.comp_apply, hSR_test]
  filter_upwards [W1p.hyperplaneTrace_ofTestFunction_apply_ae hp_top 0 φR] with y hy
  rw [hy]; change φ (normalLinearReflection E (WithLp.toLp 2 ((0 : ℝ), y))) = _
  rw [normalLinearReflection_toLp_zero]

/-- An odd `W^{1,p}(ℝ × E)` function has zero trace on `{0} × E`, hence its restriction to
`H = {x | 0 < x.fst}` lies in `W^{1,p}_0(H)`. -/
theorem odd_restrictL_mem_w1p0Submodule {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p)
    (hodd : (W1p.value u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume]
      fun x ↦ -W1p.value u (normalLinearReflection E x)) :
    W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) u ∈
      w1p0Submodule volume (normalHalfSpace (E := E) 0) p := by
  obtain ⟨SR, hSR_val, htr_comp⟩ := exists_normalReflectionW1p (E := E) (p := p) hp_top
  have hSRu : SR u = -u := by
    have hneg : W1p.value (-u) = -W1p.value u := w1p_value_neg u
    refine W1p.ext_value (Lp.ext (ae_restrict_top_of_volume ?_))
    rw [hneg]
    filter_upwards [hSR_val u,
      measurePreserving_normalLinearReflection.quasiMeasurePreserving.ae hodd,
      ae_volume_of_restrict_top (Lp.coeFn_neg (W1p.value u))] with x h1 h2 h3
    rw [h1, h3, Pi.neg_apply]
    have h2' : W1p.value u (normalLinearReflection E x) =
        -W1p.value u (normalLinearReflection E (normalLinearReflection E x)) := h2
    rwa [normalLinearReflection_normalLinearReflection x] at h2'
  have htr0 : W1p.hyperplaneTrace hp_top 0 u = 0 := by
    have h1 : W1p.hyperplaneTrace hp_top 0 (SR u) = W1p.hyperplaneTrace hp_top 0 u :=
      congrArg (fun T ↦ T u) htr_comp
    rw [hSRu, (W1p.hyperplaneTrace hp_top 0).map_neg] at h1
    exact eq_zero_of_neg_eq h1
  rw [W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero hp_top 0,
    W1p.halfSpaceTrace_restrictL hp_top 0 u, htr0]

/-- The half-space Laplacian resolvent operator `u ↦ u - (2π)⁻² Δu` on
`W^{2,p}(H) ∩ W^{1,p}_0(H)` (`H = {x | 0 < x.fst}`). -/
def halfSpaceLaplacianOp {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p →L[ℝ]
      Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
  (Wkp.valueL 2 -
    (((2 * π) ^ 2)⁻¹ : ℝ) •
      (((traceCLM ℝ (WithLp 2 (ℝ × E))).compLpL p _).comp (Wkp.iteratedGradientL 1))).comp
    zeroTraceW2pSubtypeL

theorem halfSpaceLaplacianOp_apply_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p) :
    (halfSpaceLaplacianOp u : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ Wkp.value 2 u.val x -
        ((2 * π) ^ 2)⁻¹ *
          traceCLM ℝ (WithLp 2 (ℝ × E)) (Wkp.iteratedGradient 1 u.val x) := by
  have h1 := Lp.coeFn_sub (Wkp.valueL 2 u.val)
    ((((2 * π) ^ 2)⁻¹ : ℝ) •
      ((traceCLM ℝ (WithLp 2 (ℝ × E))).compLpL p _ (Wkp.iteratedGradientL 1 u.val)))
  have h2 := Lp.coeFn_smul (((2 * π) ^ 2)⁻¹ : ℝ)
    ((traceCLM ℝ (WithLp 2 (ℝ × E))).compLpL p _ (Wkp.iteratedGradientL 1 u.val))
  have h3 := (traceCLM ℝ (WithLp 2 (ℝ × E))).coeFn_compLpL (p := p)
    (Wkp.iteratedGradient 1 u.val)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change (Wkp.valueL 2 u.val - (((2 * π) ^ 2)⁻¹ : ℝ) •
    ((traceCLM ℝ (WithLp 2 (ℝ × E))).compLpL p _ (Wkp.iteratedGradientL 1 u.val))) x = _
  rw [hx1, Pi.sub_apply, hx2, Pi.smul_apply, smul_eq_mul, Wkp.valueL_apply,
    Wkp.iteratedGradientL_apply, hx3]

private lemma oddExtendLp {p : ℝ≥0∞}
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    ∃ f_odd : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
        ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))),
      (f_odd : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume] fun x ↦
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator f x -
          (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator f
            (normalLinearReflection E x) := by
  have hH : MeasurableSet (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (normalHalfSpace (E := E) 0).isOpen.measurableSet
  have h1 : MemLp ((normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator f) p volume :=
    (memLp_indicator_iff_restrict hH.nullMeasurableSet).2 (Lp.memLp f)
  have h2 : MemLp (fun x ↦ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator f
      (normalLinearReflection E x)) p volume :=
    h1.comp_measurePreserving measurePreserving_normalLinearReflection
  have hmem : MemLp (fun x ↦ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator f x -
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator f
        (normalLinearReflection E x)) p
      ((volume : Measure (WithLp 2 (ℝ × E))).restrict
        ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact h1.sub h2
  exact ⟨hmem.toLp _, ae_volume_of_restrict_top hmem.coeFn_toLp⟩

private lemma halfSpaceLaplacianOp_injective {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (halfSpaceLaplacianOp (E := E) (p := p)) := by
  intro u₁ u₂ hu
  have hsub : halfSpaceLaplacianOp (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
  set u := (u₁ - u₂ : ZeroTraceW2p volume (normalHalfSpace (E := E) 0) p)
  obtain ⟨w, hw_val, hw_hess⟩ :=
    Wkp.exists_value_ae_eq_sub_comp_normalReflection u.val (mem_zeroTraceW2pSubmodule.1 u.property)
  set H : Set (WithLp 2 (ℝ × E)) :=
    (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  have hH : MeasurableSet H := (normalHalfSpace (E := E) 0).isOpen.measurableSet
  have hzero :
      (halfSpaceLaplacianOp u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict H] 0 := by
    rw [hsub]; exact Lp.coeFn_zero ℝ p _
  have hEqH : (fun x ↦ Wkp.value 2 u.val x - ((2 * π) ^ 2)⁻¹ *
      traceCLM ℝ (WithLp 2 (ℝ × E)) (Wkp.iteratedGradient 1 u.val x))
      =ᵐ[volume.restrict H] 0 :=
    (halfSpaceLaplacianOp_apply_ae u).symm.trans hzero
  have hInd : H.indicator
      (fun x ↦ Wkp.value 2 u.val x - ((2 * π) ^ 2)⁻¹ *
        traceCLM ℝ (WithLp 2 (ℝ × E)) (Wkp.iteratedGradient 1 u.val x)) =ᵐ[volume] 0 := by
    simpa [indicator_zero] using (ae_eq_restrict_iff_indicator_ae_eq hH).1 hEqH
  have hmp : MeasurePreserving (normalReflection E 0) volume volume :=
    measurePreserving_normalReflection 0
  set μT : Measure (WithLp 2 (ℝ × E)) :=
    (volume : Measure (WithLp 2 (ℝ × E))).restrict
      ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))
  have hLp0 := ae_volume_of_restrict_top (Lp.coeFn_zero ℝ p μT)
  have hw0 : wholeSpaceLaplacianOp w = 0 := by
    refine Lp.ext (ae_restrict_top_of_volume ?_)
    filter_upwards [wholeSpaceLaplacianOp_apply_ae w, hw_val, hw_hess, hInd,
      hmp.quasiMeasurePreserving.ae hInd, hLp0] with x h1 h2 h3 h4 h5 h6
    have hR := (normalLinearReflection E).toContinuousLinearEquiv.traceCLM_comp_comp_symm
      (H.indicator (Wkp.iteratedGradient 1 u.val) (normalReflection E 0 x))
    rw [← LinearIsometryEquiv.toContinuousLinearEquiv_symm, normalLinearReflection_symm] at hR
    have htr_ind : ∀ y, traceCLM ℝ (WithLp 2 (ℝ × E))
        (H.indicator (Wkp.iteratedGradient 1 u.val) y) =
        H.indicator
          (fun z ↦ traceCLM ℝ (WithLp 2 (ℝ × E)) (Wkp.iteratedGradient 1 u.val z)) y :=
      fun y ↦ by
        by_cases hy : y ∈ H <;> simp [hy]
    rw [h1, h2, h3, map_sub, hR, htr_ind, htr_ind]
    have hcomb : ∀ y, H.indicator (Wkp.value 2 u.val) y -
        ((2 * π) ^ 2)⁻¹ * H.indicator
          (fun z ↦ traceCLM ℝ (WithLp 2 (ℝ × E)) (Wkp.iteratedGradient 1 u.val z)) y =
        H.indicator (fun z ↦ Wkp.value 2 u.val z - ((2 * π) ^ 2)⁻¹ *
          traceCLM ℝ (WithLp 2 (ℝ × E)) (Wkp.iteratedGradient 1 u.val z)) y := fun y ↦ by
      by_cases hy : y ∈ H <;> simp [hy]
    calc _ = (H.indicator (Wkp.value 2 u.val) x -
            ((2 * π) ^ 2)⁻¹ * H.indicator
              (fun z ↦ traceCLM ℝ (WithLp 2 (ℝ × E)) (Wkp.iteratedGradient 1 u.val z)) x) -
          (H.indicator (Wkp.value 2 u.val) (normalReflection E 0 x) -
            ((2 * π) ^ 2)⁻¹ * H.indicator
              (fun z ↦ traceCLM ℝ (WithLp 2 (ℝ × E)) (Wkp.iteratedGradient 1 u.val z))
              (normalReflection E 0 x)) := by ring
      _ = 0 := by rw [hcomb, hcomb, h4, h5]; simp
      _ = (0 : Lp ℝ p μT) x := h6.symm
  have hw_eq0 : w = 0 := wholeSpaceLaplacianOp_injective (hw0.trans (map_zero _).symm)
  have hu_val0 : Wkp.value 2 u.val = 0 := by
    refine Lp.ext ?_
    have hw_ae0 : (Wkp.value 2 w : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume] 0 := by
      rw [hw_eq0, wkp_value_zero 2]; exact hLp0
    filter_upwards [ae_restrict_of_ae hw_val, ae_restrict_of_ae hw_ae0, ae_restrict_mem hH,
      Lp.coeFn_zero ℝ p (volume.restrict H)] with x h1 h2 hxH h3
    have hρx : normalReflection E 0 x ∉ H := by
      rw [SetLike.mem_coe, normalReflection_mem_normalHalfSpace_iff]
      exact ((mem_normalHalfSpace 0 x).1 hxH).not_gt
    rw [indicator_of_mem hxH, indicator_of_notMem hρx, sub_zero] at h1
    rw [← h1, h2, Pi.zero_apply]
    exact h3.symm
  exact sub_eq_zero.1 (Subtype.ext (Wkp.ext 2 (hu_val0.trans (wkp_value_zero 2).symm)))

private lemma halfSpaceLaplacianOp_surjective_odd {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    ∃ (f_odd : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
        ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))))
      (u : ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p),
      (f_odd : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume] (fun x ↦
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator f x -
          (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator f
            (normalLinearReflection E x)) ∧
      u.val =
        Wkp.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) 2
          ((wholeSpaceLaplacianResolvent hp hp_top).symm f_odd) ∧
      halfSpaceLaplacianOp u = f := by
  obtain ⟨f_odd, hf_odd⟩ := oddExtendLp f
  obtain ⟨w, hAw, -⟩ := wholeSpaceLaplacianOp_surjective_with_bessel hp hp_top f_odd
  have hw_symm : (wholeSpaceLaplacianResolvent hp hp_top).symm f_odd = w := by
    rw [← hAw]; exact (wholeSpaceLaplacianResolvent hp hp_top).symm_apply_apply w
  let R : WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E) :=
    (normalLinearReflection E).toContinuousLinearEquiv
  obtain ⟨wR, hwR_val, hwR_hess, -⟩ :=
    Wkp.exists_value_ae_eq_comp_continuousLinearEquiv (mu := volume) R
      (by simp : ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set _) =
        R ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set _)) w
  have hwR_val' := ae_volume_of_restrict_top hwR_val
  have hwR_hess' := ae_volume_of_restrict_top hwR_hess
  have hqmp := qmp_cle_top R
  have hRadj : (R : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).adjoint =
      (R : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) := by
    ext x
    exact ext_inner_right ℝ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (inner_normalLinearReflection_left_eq_right x y).symm
  have hRsymm : (R.symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) =
      (R : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) := by
    ext y
    change (normalLinearReflection E).symm y = normalLinearReflection E y
    rw [normalLinearReflection_symm]
  have hAwR : wholeSpaceLaplacianOp wR = wholeSpaceLaplacianOp (-w) := by
    rw [map_neg, hAw]
    refine Lp.ext (ae_restrict_top_of_volume ?_)
    have hw_eq := wholeSpaceLaplacianOp_apply_ae w
    rw [hAw] at hw_eq
    filter_upwards [wholeSpaceLaplacianOp_apply_ae wR, hwR_val', hwR_hess', hqmp.ae hw_eq,
      hqmp.ae hf_odd, hf_odd, ae_volume_of_restrict_top (Lp.coeFn_neg f_odd)]
      with x h1 h2 h3 h4 h5 h6 h7
    have htrR : traceCLM ℝ (WithLp 2 (ℝ × E))
        ((R : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).adjoint ∘L
          Wkp.iteratedGradient 1 w (R x) ∘L
          (R : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))) =
        traceCLM ℝ (WithLp 2 (ℝ × E)) (Wkp.iteratedGradient 1 w (R x)) := by
      rw [hRadj]
      have hsymm := R.traceCLM_comp_comp_symm (Wkp.iteratedGradient 1 w (R x))
      rwa [hRsymm] at hsymm
    rw [h1, h2, h3, htrR, ← h4, h5, h7, Pi.neg_apply, h6]
    have hRx : R x = normalLinearReflection E x := rfl
    rw [hRx, normalLinearReflection_normalLinearReflection x]
    ring
  have hwR_eq : wR = -w := wholeSpaceLaplacianOp_injective hAwR
  have hodd : (W1p.value (Wkp.firstOrder 1 w) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume]
      fun x ↦ -W1p.value (Wkp.firstOrder 1 w) (normalLinearReflection E x) := by
    rw [Wkp.value_firstOrder]
    filter_upwards [hwR_val', ae_volume_of_restrict_top (Lp.coeFn_neg (Wkp.value 2 w))]
      with x h1 h2
    have h3 : Wkp.value 2 wR x = -Wkp.value 2 w x := by
      rw [hwR_eq, wkp_value_neg 2, h2, Pi.neg_apply]
    have h4 : -Wkp.value 2 w x = Wkp.value 2 w (normalLinearReflection E x) := h3.symm.trans h1
    linarith
  have hmem0 :
      Wkp.firstOrder 1 (Wkp.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) 2 w) ∈
        w1p0Submodule volume (normalHalfSpace (E := E) 0) p := by
    rw [Wkp.firstOrder_one, Wkp.lowerOrder_restrictL, Wkp.restrictL_one, ← Wkp.firstOrder_one]
    exact odd_restrictL_mem_w1p0Submodule hp_top (Wkp.firstOrder 1 w) hodd
  let u : ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p :=
    ⟨Wkp.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) 2 w,
      mem_zeroTraceW2pSubmodule.2 hmem0⟩
  have hAu : halfSpaceLaplacianOp u = f := by
    refine Lp.ext ?_
    have hH : MeasurableSet (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
      (normalHalfSpace (E := E) 0).isOpen.measurableSet
    have hw_eq := wholeSpaceLaplacianOp_apply_ae w
    rw [hAw] at hw_eq
    filter_upwards [halfSpaceLaplacianOp_apply_ae u,
      Wkp.value_restrictL_ae (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) 2 w,
      Wkp.iteratedGradient_restrictL_ae (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) 1 w,
      ae_restrict_of_ae hw_eq, ae_restrict_of_ae hf_odd, ae_restrict_mem hH]
      with x h1 h2 h3 h4 h5 hxH
    have hRx : normalLinearReflection E x ∉
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      have hxpos : 0 < x.fst := (mem_normalHalfSpace 0 x).1 hxH
      simp only [SetLike.mem_coe, mem_normalHalfSpace, normalLinearReflection_apply,
        WithLp.toLp_fst]
      linarith
    rw [h1, h2, h3, ← h4, h5, indicator_of_mem hxH, indicator_of_notMem hRx, sub_zero]
  exact ⟨f_odd, u, hf_odd, hw_symm.symm ▸ rfl, hAu⟩

/-- Bounded linear isomorphism `u ↦ u - (2π)⁻² Δu` from `W^{2,p}(H) ∩ W^{1,p}_0(H)` onto
`Lᵖ(H)` (`H = {x | 0 < x.fst}`) for `1 < p < ∞`. -/
def halfSpaceLaplacianResolvent {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p ≃L[ℝ]
      Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
  ContinuousLinearEquiv.ofBijective (halfSpaceLaplacianOp (E := E) (p := p))
    (LinearMap.ker_eq_bot.2 halfSpaceLaplacianOp_injective)
    (LinearMap.range_eq_top.2 fun f ↦ by
      obtain ⟨_, u, -, -, hAu⟩ := halfSpaceLaplacianOp_surjective_odd hp hp_top f
      exact ⟨u, hAu⟩)

theorem halfSpaceLaplacianResolvent_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (u : ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p) :
    halfSpaceLaplacianResolvent hp hp_top u = halfSpaceLaplacianOp u := by
  rfl

/-- Cross-exponent compatibility of `halfSpaceLaplacianResolvent`. -/
theorem halfSpaceLaplacianResolvent_symm_ae_eq {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hs : 1 < s) (hs_top : s ≠ ⊤)
    {f₁ : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))}
    {f₂ : Lp ℝ s ((volume : Measure (WithLp 2 (ℝ × E))).restrict
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))}
    (hf : (f₁ : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      (f₂ : WithLp 2 (ℝ × E) → ℝ)) :
    (Wkp.value 2 ((halfSpaceLaplacianResolvent hp hp_top).symm f₁).val :
        WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      (Wkp.value 2 ((halfSpaceLaplacianResolvent hs hs_top).symm f₂).val :
        WithLp 2 (ℝ × E) → ℝ) := by
  obtain ⟨f₁_odd, u₁, hf₁_odd, hu₁_eq, hAu₁⟩ :=
    halfSpaceLaplacianOp_surjective_odd hp hp_top f₁
  obtain ⟨f₂_odd, u₂, hf₂_odd, hu₂_eq, hAu₂⟩ :=
    halfSpaceLaplacianOp_surjective_odd hs hs_top f₂
  have heq₁ : (halfSpaceLaplacianResolvent hp hp_top).symm f₁ = u₁ := by
    rw [← hAu₁]; exact (halfSpaceLaplacianResolvent hp hp_top).symm_apply_apply u₁
  have heq₂ : (halfSpaceLaplacianResolvent hs hs_top).symm f₂ = u₂ := by
    rw [← hAu₂]; exact (halfSpaceLaplacianResolvent hs hs_top).symm_apply_apply u₂
  rw [heq₁, heq₂, hu₁_eq, hu₂_eq]
  have hH : MeasurableSet (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (normalHalfSpace (E := E) 0).isOpen.measurableSet
  have hI : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator f₁ =ᵐ[volume]
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator f₂ :=
    (ae_eq_restrict_iff_indicator_ae_eq hH).1 hf
  have hf_odd_eq : (f₁_odd : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume]
      (f₂_odd : WithLp 2 (ℝ × E) → ℝ) := by
    filter_upwards [hf₁_odd, hf₂_odd, hI,
      measurePreserving_normalLinearReflection.quasiMeasurePreserving.ae hI]
      with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have hw := wholeSpaceLaplacianResolvent_symm_ae_eq hp hp_top hs hs_top hf_odd_eq
  filter_upwards [Wkp.value_restrictL_ae (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) 2
      ((wholeSpaceLaplacianResolvent hp hp_top).symm f₁_odd),
    ae_restrict_of_ae hw,
    Wkp.value_restrictL_ae (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) 2
      ((wholeSpaceLaplacianResolvent hs hs_top).symm f₂_odd)] with x h1 h2 h3
  rw [h1, h2, ← h3]

end HalfSpaceLaplacian

/-! ### Half-space constant-coefficient elliptic resolvent -/

section HalfSpaceConst

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The half-space constant-coefficient resolvent `u ↦ u - (2π)⁻² tr(A ∘ D²u)` on
`W^{2,p}(H) ∩ W^{1,p}_0(H)`. -/
def halfSpaceConstOp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
    ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p →L[ℝ]
      Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
  (Wkp.valueL 2 -
    (((2 * π) ^ 2)⁻¹ : ℝ) •
      ((((traceCLM ℝ (WithLp 2 (ℝ × E))).comp
          (ContinuousLinearMap.compL ℝ _ _ _ A)).compLpL p _).comp
        (Wkp.iteratedGradientL 1))).comp
    zeroTraceW2pSubtypeL

theorem halfSpaceConstOp_apply_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))
    (u : ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p) :
    (halfSpaceConstOp A u : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ Wkp.value 2 u.val x -
        ((2 * π) ^ 2)⁻¹ *
          traceCLM ℝ (WithLp 2 (ℝ × E)) (A ∘L Wkp.iteratedGradient 1 u.val x) := by
  set T : (WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) →L[ℝ] ℝ :=
    (traceCLM ℝ (WithLp 2 (ℝ × E))).comp (ContinuousLinearMap.compL ℝ _ _ _ A)
  have h1 := Lp.coeFn_sub (Wkp.valueL 2 u.val)
    ((((2 * π) ^ 2)⁻¹ : ℝ) • (T.compLpL p _ (Wkp.iteratedGradientL 1 u.val)))
  have h2 := Lp.coeFn_smul (((2 * π) ^ 2)⁻¹ : ℝ)
    (T.compLpL p _ (Wkp.iteratedGradientL 1 u.val))
  have h3 := T.coeFn_compLpL (p := p) (Wkp.iteratedGradient 1 u.val)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change (Wkp.valueL 2 u.val -
    (((2 * π) ^ 2)⁻¹ : ℝ) • (T.compLpL p _ (Wkp.iteratedGradientL 1 u.val))) x = _
  rw [hx1, Pi.sub_apply, hx2, Pi.smul_apply, smul_eq_mul, Wkp.valueL_apply,
    Wkp.iteratedGradientL_apply, hx3]
  rfl

@[simp]
theorem halfSpaceConstOp_id {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    halfSpaceConstOp (E := E) (p := p) (ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E))) =
      halfSpaceLaplacianOp := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [halfSpaceConstOp_apply_ae (ContinuousLinearMap.id ℝ _) u,
    halfSpaceLaplacianOp_apply_ae u] with x h1 h2
  rw [h1, h2, ContinuousLinearMap.id_comp]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_cle_preserving_normalHalfSpace_zero
    {A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ) :
    ∃ e : WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E),
      (e : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L
        (e : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).adjoint =
        (2⁻¹ : ℝ) • (A + A.adjoint) ∧
      ((normalHalfSpace (E := E) 0 : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
        e ⁻¹' (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) ∧
      ((normalHalfSpace (E := E) 0 : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
        e.symm ⁻¹' (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
  have hS :
      (((2⁻¹ : ℝ) • (A + A.adjoint) : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
        WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)).IsSymmetric := fun x y ↦ by
    simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    ring
  have hSA (ξ : WithLp 2 (ℝ × E)) :
      ⟪((2⁻¹ : ℝ) • (A + A.adjoint)) ξ, ξ⟫_ℝ = ⟪A ξ, ξ⟫_ℝ := by
    simp [inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm (A ξ) ξ]
    ring
  set ν : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  obtain ⟨e, hee, ⟨c, hc, hcν⟩, -⟩ :=
    ContinuousLinearMap.exists_continuousLinearEquiv_comp_adjoint_eq_of_isSymmetric (ν := ν) _ hS
      hlam (fun ξ ↦ (hSA ξ).symm ▸ hA ξ)
  rw [RCLike.ofReal_real_eq_id, id_eq] at hcν
  have hinner (x : WithLp 2 (ℝ × E)) : ⟪x, ν⟫_ℝ = (WithLp.ofLp x).1 := by
    simp [ν, WithLp.prod_inner_apply]
  have hfst (y : WithLp 2 (ℝ × E)) : (WithLp.ofLp (e y)).1 = c * (WithLp.ofLp y).1 := by
    rw [← hinner, ← ContinuousLinearEquiv.coe_coe, ← ContinuousLinearMap.adjoint_inner_right,
      hcν, inner_smul_right, hinner]
  have hH :
      ((normalHalfSpace (E := E) 0 : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
        e ⁻¹' (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    ext y
    simp only [mem_preimage, SetLike.mem_coe, mem_normalHalfSpace, ← WithLp.ofLp_fst, hfst,
      mul_pos_iff_of_pos_left hc]
  have hH_symm :
      ((normalHalfSpace (E := E) 0 : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
        e.symm ⁻¹' (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    ext x
    have := congrArg (fun S : Set _ ↦ e.symm x ∈ S) hH
    simpa [mem_preimage] using this.symm
  exact ⟨e, hee, hH, hH_symm⟩

private lemma halfSpaceConstOp_injective {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ) :
    Function.Injective (halfSpaceConstOp (E := E) (p := p) A) := by
  obtain ⟨e, hee, hH, hH_symm⟩ := exists_cle_preserving_normalHalfSpace_zero hlam hA
  intro u₁ u₂ hu
  have hsub : halfSpaceConstOp A (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
  set u := (u₁ - u₂ : ZeroTraceW2p volume (normalHalfSpace (E := E) 0) p)
  obtain ⟨v, hv_val, hv_hess, hv0⟩ :=
    Wkp.exists_value_ae_eq_comp_continuousLinearEquiv (mu := volume) e hH u.val
  set vZ : ZeroTraceW2p volume (normalHalfSpace (E := E) 0) p :=
    ⟨v, mem_zeroTraceW2pSubmodule.2 (hv0 (mem_zeroTraceW2pSubmodule.1 u.property))⟩
  have hqmp := qmp_cle_restrict e hH
  have hqmp_inv := qmp_cle_restrict e.symm hH_symm
  set H : Set (WithLp 2 (ℝ × E)) := (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  have hLv : halfSpaceLaplacianOp vZ = 0 := by
    refine Lp.ext ?_
    have hzero :
        (halfSpaceConstOp A u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict H] 0 := by
      rw [hsub]; exact Lp.coeFn_zero ℝ p _
    filter_upwards [halfSpaceLaplacianOp_apply_ae vZ, hv_val, hv_hess,
      hqmp.ae (halfSpaceConstOp_apply_ae A u), hqmp.ae hzero,
      hqmp.ae (Wkp.adjoint_iteratedGradient_one_ae_eq u.val),
      Lp.coeFn_zero ℝ p (volume.restrict H)]
      with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h3, ContinuousLinearMap.traceCLM_comp_comm, ContinuousLinearMap.comp_assoc, hee,
      ContinuousLinearMap.traceCLM_comp_comm, A.traceCLM_symmPart_comp _ h6, ← h4, h5,
      Pi.zero_apply]
    exact h7.symm
  have hv_eq0 : vZ = 0 := halfSpaceLaplacianOp_injective (hLv.trans (map_zero _).symm)
  have hu_val0 : Wkp.value 2 u.val = 0 := by
    refine Lp.ext ?_
    have hv_ae0 : (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict H] 0 := by
      have hv0' : v = 0 := congrArg Subtype.val hv_eq0
      rw [hv0', wkp_value_zero 2]
      exact Lp.coeFn_zero ℝ p _
    filter_upwards [hqmp_inv.ae hv_val, hqmp_inv.ae hv_ae0,
      Lp.coeFn_zero ℝ p (volume.restrict H)] with x h1 h2 h3
    have : Wkp.value 2 u.val x = Wkp.value 2 v (e.symm x) := by simpa using h1.symm
    rw [this, h2, Pi.zero_apply]
    exact h3.symm
  exact sub_eq_zero.1 (Subtype.ext (Wkp.ext 2 (hu_val0.trans (wkp_value_zero 2).symm)))

private lemma halfSpaceConstOp_surjective_via_cle {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (e : WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E))
    (hee :
      (e : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L
        (e : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).adjoint =
        (2⁻¹ : ℝ) • (A + A.adjoint))
    (hH : ((normalHalfSpace (E := E) 0 : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
      e ⁻¹' (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
    (hH_symm :
      ((normalHalfSpace (E := E) 0 : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
        e.symm ⁻¹' (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    ∃ (f_e : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
      (u : ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p),
      (f_e : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
        (fun x ↦ f (e x)) ∧
      (Wkp.value 2 u.val : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
        (fun x ↦ Wkp.value 2 ((halfSpaceLaplacianResolvent hp hp_top).symm f_e).val (e.symm x)) ∧
      halfSpaceConstOp A u = f := by
  obtain ⟨f_e, hf_e⟩ := compLp_cle_exists e hH f
  set vZ := (halfSpaceLaplacianResolvent hp hp_top).symm f_e
  obtain ⟨u, hu_val, hu_hess, hu0⟩ :=
    Wkp.exists_value_ae_eq_comp_continuousLinearEquiv (mu := volume) e.symm hH_symm vZ.val
  set uZ : ZeroTraceW2p volume (normalHalfSpace (E := E) 0) p :=
    ⟨u, mem_zeroTraceW2pSubmodule.2 (hu0 (mem_zeroTraceW2pSubmodule.1 vZ.property))⟩
  have hqmp_inv := qmp_cle_restrict e.symm hH_symm
  have hLv : halfSpaceLaplacianOp vZ = f_e :=
    (halfSpaceLaplacianResolvent hp hp_top).apply_symm_apply f_e
  have hAu : halfSpaceConstOp A uZ = f := by
    refine Lp.ext ?_
    have hv_eq := halfSpaceLaplacianOp_apply_ae vZ
    rw [hLv] at hv_eq
    filter_upwards [halfSpaceConstOp_apply_ae A uZ, hu_val, hu_hess,
      hqmp_inv.ae (Wkp.adjoint_iteratedGradient_one_ae_eq vZ.val),
      hqmp_inv.ae hv_eq, hqmp_inv.ae hf_e] with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, traceCLM_comp_adjoint_symm_comp e hee _ h4, ← h5, h6]
    simp
  exact ⟨f_e, uZ, hf_e, hu_val, hAu⟩

/-- Bounded linear isomorphism `u ↦ u - (2π)⁻² tr(A ∘ D²u)` from `W^{2,p}(H) ∩ W^{1,p}_0(H)` onto
`Lᵖ(H)` (`H = {x | 0 < x.fst}`) for `1 < p < ∞` and coercive `A`. -/
def halfSpaceConstResolvent {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ) :
    ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p ≃L[ℝ]
      Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
  ContinuousLinearEquiv.ofBijective (halfSpaceConstOp (E := E) (p := p) A)
    (LinearMap.ker_eq_bot.2 (halfSpaceConstOp_injective hlam hA))
    (LinearMap.range_eq_top.2 fun f ↦ by
      obtain ⟨e, hee, hH, hH_symm⟩ := exists_cle_preserving_normalHalfSpace_zero hlam hA
      obtain ⟨_, u, -, -, hAu⟩ :=
        halfSpaceConstOp_surjective_via_cle hp hp_top e hee hH hH_symm f
      exact ⟨u, hAu⟩)

theorem halfSpaceConstResolvent_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ)
    (u : ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p) :
    halfSpaceConstResolvent hp hp_top hlam hA u = halfSpaceConstOp A u := by
  rfl

/-- Cross-exponent compatibility of `halfSpaceConstResolvent`. -/
theorem halfSpaceConstResolvent_symm_ae_eq {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hs : 1 < s) (hs_top : s ≠ ⊤)
    {A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ)
    {f₁ : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))}
    {f₂ : Lp ℝ s ((volume : Measure (WithLp 2 (ℝ × E))).restrict
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))}
    (hf : (f₁ : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      (f₂ : WithLp 2 (ℝ × E) → ℝ)) :
    (Wkp.value 2 ((halfSpaceConstResolvent hp hp_top hlam hA).symm f₁).val :
        WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      (Wkp.value 2 ((halfSpaceConstResolvent hs hs_top hlam hA).symm f₂).val :
        WithLp 2 (ℝ × E) → ℝ) := by
  obtain ⟨e, hee, hH, hH_symm⟩ := exists_cle_preserving_normalHalfSpace_zero hlam hA
  obtain ⟨f₁_e, u₁, hf₁_e, hu₁_val, hAu₁⟩ :=
    halfSpaceConstOp_surjective_via_cle hp hp_top e hee hH hH_symm f₁
  obtain ⟨f₂_e, u₂, hf₂_e, hu₂_val, hAu₂⟩ :=
    halfSpaceConstOp_surjective_via_cle hs hs_top e hee hH hH_symm f₂
  have heq₁ : (halfSpaceConstResolvent hp hp_top hlam hA).symm f₁ = u₁ := by
    rw [← hAu₁]; exact (halfSpaceConstResolvent hp hp_top hlam hA).symm_apply_apply u₁
  have heq₂ : (halfSpaceConstResolvent hs hs_top hlam hA).symm f₂ = u₂ := by
    rw [← hAu₂]; exact (halfSpaceConstResolvent hs hs_top hlam hA).symm_apply_apply u₂
  rw [heq₁, heq₂]
  have hqmp := qmp_cle_restrict e hH
  have hqmp_inv := qmp_cle_restrict e.symm hH_symm
  have hfe : (f₁_e : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      (f₂_e : WithLp 2 (ℝ × E) → ℝ) := by
    filter_upwards [hf₁_e, hqmp.ae hf, hf₂_e] with x h1 h2 h3
    rw [h1, h2, ← h3]
  have hv := halfSpaceLaplacianResolvent_symm_ae_eq hp hp_top hs hs_top hfe
  filter_upwards [hu₁_val, hqmp_inv.ae hv, hu₂_val] with x h1 h2 h3
  rw [h1, h2, ← h3]

end HalfSpaceConst

/-! ### Abstract two-Banach-space Neumann-series transfer -/

section NeumannTransfer

private lemma neumann_series_solve {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (K : X →L[ℝ] X) (hK : ‖K‖ < 1) (g : X) :
    ∃ x : X, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (K ^ k) g) atTop (nhds x) ∧
      x - K x = g := by
  have hpow_le : ∀ k : ℕ, ‖(K ^ k) g‖ ≤ ‖K‖ ^ k * ‖g‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖(K ^ (k + 1)) g‖ = ‖K ((K ^ k) g)‖ := by rw [pow_succ']; rfl
        _ ≤ ‖K‖ * ‖(K ^ k) g‖ := ContinuousLinearMap.le_opNorm K _
        _ ≤ ‖K‖ * (‖K‖ ^ k * ‖g‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg K)
        _ = ‖K‖ ^ (k + 1) * ‖g‖ := by rw [pow_succ', mul_assoc]
  have hsum : Summable (fun k : ℕ ↦ (K ^ k) g) :=
    Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖K‖ ^ k * ‖g‖)
      ((summable_geometric_of_lt_one (norm_nonneg K) hK).mul_right ‖g‖) hpow_le
  refine ⟨∑' k : ℕ, (K ^ k) g, hsum.hasSum.tendsto_sum_nat, ?_⟩
  have hshift : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1), (K ^ k) g) atTop
      (nhds (∑' k : ℕ, (K ^ k) g)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hK_tend : Tendsto (fun N ↦ K (∑ k ∈ Finset.range N, (K ^ k) g)) atTop
      (nhds (K (∑' k : ℕ, (K ^ k) g))) :=
    (K.continuous.tendsto _).comp hsum.hasSum.tendsto_sum_nat
  have hstep : ∀ N, ∑ k ∈ Finset.range (N + 1), (K ^ k) g -
      K (∑ k ∈ Finset.range N, (K ^ k) g) = g := fun N ↦ by
    rw [Finset.sum_range_succ', map_sum, pow_zero, one_apply_eq_self]
    have hterm : ∀ k, K ((K ^ k) g) = (K ^ (k + 1)) g := fun k ↦ by
      rw [pow_succ']; rfl
    simp_rw [hterm]
    abel
  have hsub_tend := hshift.sub hK_tend
  simp_rw [hstep] at hsub_tend
  exact tendsto_nhds_unique hsub_tend tendsto_const_nhds

/-- **Two-Banach-space Neumann-series transfer.** Let `K₁ : X₁ →L[ℝ] X₁`, `K₂ : X₂ →L[ℝ] X₂` be
strict contractions (`‖K₁‖ < 1`, `‖K₂‖ < 1`) on Banach spaces `X₁, X₂`, and let `R : X₁ → X₂ → Prop`
be closed under zero, addition, simultaneous limits, and `(K₁, K₂)`. If `w₁ - K₁ w₁ = g₁` and
`R g₁ g₂`, then the unique solution `w₂` of `w₂ - K₂ w₂ = g₂` satisfies `R w₁ w₂`. -/
theorem neumann_series_transfer
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    (K₁ : X₁ →L[ℝ] X₁) (K₂ : X₂ →L[ℝ] X₂)
    (hK₁ : ‖K₁‖ < 1) (hK₂ : ‖K₂‖ < 1)
    (R : X₁ → X₂ → Prop) (hR_zero : R 0 0)
    (hR_add : ∀ {x₁ y₁ x₂ y₂},
      R x₁ x₂ → R y₁ y₂ → R (x₁ + y₁) (x₂ + y₂))
    (hR_closed : ∀ {u₁ : ℕ → X₁} {u₂ : ℕ → X₂} {x₁ x₂},
      Tendsto u₁ atTop (nhds x₁) → Tendsto u₂ atTop (nhds x₂) →
      (∀ k, R (u₁ k) (u₂ k)) → R x₁ x₂)
    (hR_K : ∀ {x₁ x₂}, R x₁ x₂ → R (K₁ x₁) (K₂ x₂))
    {w₁ g₁ : X₁} {g₂ : X₂} (hw₁ : w₁ - K₁ w₁ = g₁) (hg : R g₁ g₂) :
    ∃ w₂ : X₂, w₂ - K₂ w₂ = g₂ ∧ R w₁ w₂ := by
  obtain ⟨x₁, hx₁_tend, hx₁_eq⟩ := neumann_series_solve K₁ hK₁ g₁
  obtain ⟨x₂, hx₂_tend, hx₂_eq⟩ := neumann_series_solve K₂ hK₂ g₂
  have hw₁_eq : w₁ = x₁ := by
    have hdiff : w₁ - x₁ = K₁ (w₁ - x₁) := by
      rw [map_sub, ← sub_eq_zero]
      calc (w₁ - x₁) - (K₁ w₁ - K₁ x₁) = (w₁ - K₁ w₁) - (x₁ - K₁ x₁) := by abel
        _ = 0 := by rw [hw₁, hx₁_eq, sub_self]
    have hnorm : ‖w₁ - x₁‖ ≤ ‖K₁‖ * ‖w₁ - x₁‖ := by
      simpa only [← hdiff] using ContinuousLinearMap.le_opNorm K₁ (w₁ - x₁)
    exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (w₁ - x₁)]))
  have hpow : ∀ k : ℕ, R ((K₁ ^ k) g₁) ((K₂ ^ k) g₂) := by
    intro k; induction k with
    | zero => simpa using hg
    | succ k ih => rw [pow_succ', pow_succ']; exact hR_K ih
  have hpart : ∀ N : ℕ,
      R (∑ k ∈ Finset.range N, (K₁ ^ k) g₁) (∑ k ∈ Finset.range N, (K₂ ^ k) g₂) := by
    intro N; induction N with
    | zero => simpa using hR_zero
    | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; exact hR_add ih (hpow N)
  exact ⟨x₂, hx₂_eq, hw₁_eq ▸ hR_closed hx₁_tend hx₂_tend hpart⟩

/-- Simultaneous `Lᵖ` and `Lˢ` convergence preserves almost-everywhere equality. -/
theorem ae_eq_of_tendsto_lp {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    {u₁ : ℕ → Lp F p μ} {u₂ : ℕ → Lp F s μ} {x₁ : Lp F p μ} {x₂ : Lp F s μ}
    (h₁ : Tendsto u₁ atTop (nhds x₁)) (h₂ : Tendsto u₂ atTop (nhds x₂))
    (heq : ∀ k, (u₁ k : α → F) =ᵐ[μ] (u₂ k : α → F)) :
    (x₁ : α → F) =ᵐ[μ] (x₂ : α → F) := by
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨ms, hms_mono, hms_ae⟩ :=
    ((tendstoInMeasure_of_tendsto_Lp h₂).comp hns_mono.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hns_ae, hms_ae, ae_all_iff.2 fun k ↦ heq (ns (ms k))] with x hx₁ hx₂ hkx
  exact tendsto_nhds_unique ((hx₁.comp hms_mono.tendsto_atTop).congr fun k ↦ hkx k) hx₂

end NeumannTransfer

end TauCeti.PDE.DirichletW2p
