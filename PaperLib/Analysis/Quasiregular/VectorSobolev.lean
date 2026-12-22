module

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
public import TauCeti.Analysis.Sobolev.GraphStep.Local
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.IntervalIndicator
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Invariant
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.RadonNikodym
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Vector-Valued Sobolev Calculus, Classical Adjugate Operators, and Piola Divergence Identities

This module develops vector-valued first-order Sobolev calculus for `TauCeti.MemWkp 1`
(`W^{1,p}(Ω; F)`) and `TauCeti.MemW1pLoc` (`W^{1,p}_loc(Ω; F)`) on open subsets `Ω` of
finite-dimensional real inner product spaces, the basis-independent classical adjugate operator
`ContinuousLinearMap.adjugate`, and the Piola divergence-free identity together with its smooth
and ball Gauss–Green cofactor pullback consequences.

## Main declarations

* `Sobolev.weakFDeriv`: canonical weak Fréchet derivative selector, together with supplementary
  calculus for `TauCeti.MemWkp 1` and `TauCeti.MemW1pLoc`
  (`Sobolev.memWkp_one_hasWeakFDerivOn_weakFDeriv`, `Sobolev.memWkp_one_memLp_weakFDeriv`,
  `Sobolev.memW1pLoc_hasWeakFDerivOn_weakFDeriv`, `Sobolev.memW1pLoc_memLp_weakFDeriv_on_compact`,
  `Sobolev.memWkp_one_mono_exponent`, `Sobolev.memWkp_one_zero`, `Sobolev.memWkp_one_add`,
  `Sobolev.memWkp_one_neg`, `Sobolev.memWkp_one_sub`, `Sobolev.memWkp_one_smul`,
  `Sobolev.memWkp_one_comp_affine`, `Sobolev.memW1pLoc_comp_affine`,
  `Sobolev.memWkp_one_comp_linearIsometryEquiv`, `Sobolev.memW1pLoc_comp_linearIsometryEquiv`),
  local Lipschitz weak-derivative identification (`LocallyLipschitzOn.weakFDeriv_ae_eq_fderiv`),
  and strong `L^p` limit closure (`Sobolev.memWkp_one_of_tendsto_lintegral`,
  `Sobolev.memW1pLoc_of_tendsto_lintegral`).
* `ContinuousLinearMap.adjugate`: the basis-independent classical adjugate operator on a
  finite-dimensional real inner product space, with basis invariance
  (`ContinuousLinearMap.adjugate_eq_toLin_matrix_adjugate`), algebraic identities
  (`adjugate_comp_self`, `comp_adjugate_self`, `adjugate_comp`, `adjugate_id`, `adjugate_smul`,
  `adjugate_of_finrank_eq_one`, `adjugate_linearIsometryEquiv`), smoothness
  (`continuous_adjugate`, `contDiff_adjugate`), sharp operator-norm and local Lipschitz bounds
  (`opNorm_adjugate_le`, `opNorm_adjugate_sub_le`), and local
  integrability for `W^{1,p}_loc` weak derivatives
  (`Sobolev.memW1pLoc_adjugate_weakFDeriv_memLpLoc`).
* `Sobolev.piola_divergence_zero`: Piola's divergence-free identity for `C²` maps.
* `Sobolev.trace_fderiv_adjugate_comp`: pointwise cofactor pullback divergence formula
  `div(adj(Df) (g ∘ f)) = ((div g) ∘ f) * det(Df)`.
* `Sobolev.setIntegral_sphere_adjugate_eq_ball_det`: ball boundary Gauss–Green cofactor pullback
  formula for `C¹` maps on an open neighborhood of `closedBall c R`.

## References

* Stanislav Hencl, Yi Ru-Ya Zhang, *Bounded continuous weak quasiregular mappings that fail to
  be quasiregular*, arXiv:2605.01535 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace Topology

/-! ### 1. Vector-Valued Sobolev Spaces (`TauCeti.MemWkp 1`, `TauCeti.MemW1pLoc`, `weakFDeriv`) -/

namespace Sobolev

section VectorSobolevDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical choice of a weak Fréchet derivative of `f` on `Ω`, defaulting to `0`. -/
def weakFDeriv (Ω : Opens E) (f : E → F) : E → E →L[ℝ] F := by
  classical exact if h : ∃ D : E → E →L[ℝ] F, HasWeakFDerivOn volume Ω f D then h.choose else 0

theorem hasWeakFDerivOn_weakFDeriv {Ω : Opens E} {f : E → F}
    (h : ∃ D : E → E →L[ℝ] F, HasWeakFDerivOn volume Ω f D) :
    HasWeakFDerivOn volume Ω f (weakFDeriv Ω f) := by
  classical simpa only [weakFDeriv, dite_eq_left h] using h.choose_spec

theorem ae_eq_weakFDeriv_of_hasWeakFDerivOn {Ω : Opens E} {f : E → F} {D : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn volume Ω f D) : D =ᵐ[volume.restrict (Ω : Set E)] weakFDeriv Ω f :=
  h.ae_eq (hasWeakFDerivOn_weakFDeriv ⟨D, h⟩)

theorem memWkp_one_hasWeakFDerivOn_weakFDeriv {p : ℝ≥0∞} {Ω : Opens E} {f : E → F}
    (hf : TauCeti.MemWkp 1 p Ω f volume) : HasWeakFDerivOn volume Ω f (weakFDeriv Ω f) :=
  let ⟨D, _, hD⟩ := hf.exists_memLp_hasWeakFDerivOn
  Sobolev.hasWeakFDerivOn_weakFDeriv ⟨D, hD⟩

theorem memWkp_one_memLp_weakFDeriv {p : ℝ≥0∞} {Ω : Opens E} {f : E → F}
    (hf : TauCeti.MemWkp 1 p Ω f volume) :
    MemLp (weakFDeriv Ω f) p (volume.restrict (Ω : Set E)) :=
  let ⟨_, hDp, hD⟩ := hf.exists_memLp_hasWeakFDerivOn
  hDp.ae_eq (ae_eq_weakFDeriv_of_hasWeakFDerivOn hD)

theorem memW1pLoc_hasWeakFDerivOn_weakFDeriv {p : ℝ≥0∞} {Ω : Opens E} {f : E → F}
    (hf : TauCeti.MemW1pLoc p Ω f volume) : HasWeakFDerivOn volume Ω f (weakFDeriv Ω f) :=
  let ⟨D, hD, _⟩ := hf.exists_hasWeakFDerivOn
  Sobolev.hasWeakFDerivOn_weakFDeriv ⟨D, hD⟩

theorem memW1pLoc_memLp_weakFDeriv_on_compact {p : ℝ≥0∞} {Ω : Opens E} {f : E → F}
    (hf : TauCeti.MemW1pLoc p Ω f volume)
    {K : Set E} (hKΩ : K ⊆ (Ω : Set E)) (hK : IsCompact K) :
    MemLp (weakFDeriv Ω f) p (volume.restrict K) :=
  TauCeti.memLpLoc_iff.1
    (hf.memLpLoc_of_hasWeakFDerivOn (memW1pLoc_hasWeakFDerivOn_weakFDeriv hf)) K hKΩ hK

theorem memWkp_one_mono_exponent {p q : ℝ≥0∞} {Ω : Opens E} {f : E → F}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] (hf : TauCeti.MemWkp 1 p Ω f volume)
    (hqp : q ≤ p) : TauCeti.MemWkp 1 q Ω f volume :=
  (memWkp_one_hasWeakFDerivOn_weakFDeriv hf).memWkp_one
    (hf.memLp.mono_exponent hqp) ((memWkp_one_memLp_weakFDeriv hf).mono_exponent hqp)

@[simp]
theorem memWkp_one_zero [CompleteSpace F] {p : ℝ≥0∞} {Ω : Opens E} :
    TauCeti.MemWkp 1 p Ω (0 : E → F) volume :=
  hasWeakFDerivOn_zero.memWkp_one MemLp.zero MemLp.zero

theorem memWkp_one_add {p : ℝ≥0∞} {Ω : Opens E} {f g : E → F}
    (hf : TauCeti.MemWkp 1 p Ω f volume) (hg : TauCeti.MemWkp 1 p Ω g volume) :
    TauCeti.MemWkp 1 p Ω (f + g) volume :=
  ((memWkp_one_hasWeakFDerivOn_weakFDeriv hf).add
    (memWkp_one_hasWeakFDerivOn_weakFDeriv hg)).memWkp_one
    (hf.memLp.add hg.memLp)
    ((memWkp_one_memLp_weakFDeriv hf).add (memWkp_one_memLp_weakFDeriv hg))

theorem memWkp_one_neg {p : ℝ≥0∞} {Ω : Opens E} {f : E → F}
    (hf : TauCeti.MemWkp 1 p Ω f volume) : TauCeti.MemWkp 1 p Ω (-f) volume :=
  (memWkp_one_hasWeakFDerivOn_weakFDeriv hf).neg.memWkp_one
    hf.memLp.neg (memWkp_one_memLp_weakFDeriv hf).neg

theorem memWkp_one_sub {p : ℝ≥0∞} {Ω : Opens E} {f g : E → F}
    (hf : TauCeti.MemWkp 1 p Ω f volume) (hg : TauCeti.MemWkp 1 p Ω g volume) :
    TauCeti.MemWkp 1 p Ω (f - g) volume :=
  ((memWkp_one_hasWeakFDerivOn_weakFDeriv hf).sub
    (memWkp_one_hasWeakFDerivOn_weakFDeriv hg)).memWkp_one
    (hf.memLp.sub hg.memLp)
    ((memWkp_one_memLp_weakFDeriv hf).sub (memWkp_one_memLp_weakFDeriv hg))

theorem memWkp_one_smul {p : ℝ≥0∞} {Ω : Opens E} {f : E → F}
    (hf : TauCeti.MemWkp 1 p Ω f volume) (c : ℝ) : TauCeti.MemWkp 1 p Ω (c • f) volume :=
  ((memWkp_one_hasWeakFDerivOn_weakFDeriv hf).const_smul c).memWkp_one
    (hf.memLp.const_smul c) ((memWkp_one_memLp_weakFDeriv hf).const_smul c)

/-- Helper: weak Fréchet derivative under nonzero scalar dilation `x ↦ r • x`. -/
private theorem hasWeakFDerivOn_comp_smul {Ω V : Opens E} {f : E → F} {D : E → E →L[ℝ] F}
    {r : ℝ} (hr : r ≠ 0) (hf : HasWeakFDerivOn volume Ω f D)
    (hVΩ : MapsTo (fun x : E ↦ r • x) V Ω) :
    HasWeakFDerivOn volume V (fun x ↦ f (r • x)) (fun x ↦ r • D (r • x)) := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)
  have hfn : (fun x : E ↦ f (r • x)) = f ∘ e := rfl
  have hder : (fun x ↦ r • D (r • x)) = fun x ↦ (D (e x)).comp (e : E →L[ℝ] E) := by
    funext x; exact ContinuousLinearMap.ext fun v ↦ by simp [e, ContinuousLinearEquiv.smulLeft]
  simpa only [hfn, hder] using hf.comp_continuousLinearEquiv_of_isAddHaarMeasure e hVΩ

/-- Helper: `MemLp` under affine map `x ↦ x₀ + r • x` for `r ≠ 0`. -/
private lemma memLp_comp_affine_restrict {H : Type*} [NormedAddCommGroup H] {p : ℝ≥0∞}
    {s t : Set E} {u : E → H} {x₀ : E} {r : ℝ} (hr : r ≠ 0)
    (hu : MemLp u p (volume.restrict t)) (hst : MapsTo (fun x : E ↦ x₀ + r • x) s t) :
    MemLp (fun x ↦ u (x₀ + r • x)) p (volume.restrict s) := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)
  have htr : MemLp (fun y ↦ u (x₀ + y)) p (volume.restrict ((x₀ + ·) ⁻¹' t)) := by
    have hemb := measurableEmbedding_addLeft x₀
    exact hu.comp_measurePreserving ⟨hemb.measurable, by
      rw [← hemb.restrict_map, (measurePreserving_add_left (volume : Measure E) x₀).map_eq]⟩
  exact (htr.comp_continuousLinearEquiv_restrict_preimage e).mono_measure
    (Measure.restrict_mono (fun x hx ↦ hst hx) le_rfl)

/-- **Affine rescaling of `W^{1,p}`.** -/
theorem memWkp_one_comp_affine {p : ℝ≥0∞} {Ω V : Opens E} {f : E → F}
    (hf : TauCeti.MemWkp 1 p Ω f volume) (x₀ : E) {r : ℝ} (hr : r ≠ 0)
    (hVΩ : MapsTo (fun x : E ↦ x₀ + r • x) V Ω) :
    TauCeti.MemWkp 1 p V (fun x ↦ f (x₀ + r • x)) volume ∧
      weakFDeriv V (fun x ↦ f (x₀ + r • x)) =ᵐ[volume.restrict (V : Set E)]
        fun x ↦ r • weakFDeriv Ω f (x₀ + r • x) := by
  let Ω₁ : Opens E := ⟨(x₀ + ·) ⁻¹' (Ω : Set E), Ω.isOpen.preimage (continuous_const_add x₀)⟩
  have htr : HasWeakFDerivOn volume Ω₁ (fun y ↦ f (x₀ + y)) (fun y ↦ weakFDeriv Ω f (x₀ + y)) := by
    simpa [add_comm] using
      (memWkp_one_hasWeakFDerivOn_weakFDeriv hf).comp_add_right (V := Ω₁) (h := x₀)
      fun y hy ↦ by simpa [Ω₁, add_comm] using hy
  have hsc := hasWeakFDerivOn_comp_smul hr htr fun x hx ↦ hVΩ hx
  exact ⟨hsc.memWkp_one (memLp_comp_affine_restrict hr hf.memLp hVΩ)
    ((memLp_comp_affine_restrict hr (memWkp_one_memLp_weakFDeriv hf) hVΩ).const_smul r),
    (ae_eq_weakFDeriv_of_hasWeakFDerivOn hsc).symm⟩

/-- **Affine rescaling of `W^{1,p}_loc`.** -/
theorem memW1pLoc_comp_affine {p : ℝ≥0∞} {Ω V : Opens E} {f : E → F}
    (hf : TauCeti.MemW1pLoc p Ω f volume)
    (x₀ : E) {r : ℝ} (hr : r ≠ 0) (hVΩ : MapsTo (fun x : E ↦ x₀ + r • x) V Ω) :
    TauCeti.MemW1pLoc p V (fun x ↦ f (x₀ + r • x)) volume ∧
      weakFDeriv V (fun x ↦ f (x₀ + r • x)) =ᵐ[volume.restrict (V : Set E)]
        fun x ↦ r • weakFDeriv Ω f (x₀ + r • x) := by
  let Ω₁ : Opens E := ⟨(x₀ + ·) ⁻¹' (Ω : Set E), Ω.isOpen.preimage (continuous_const_add x₀)⟩
  have htr : HasWeakFDerivOn volume Ω₁ (fun y ↦ f (x₀ + y)) (fun y ↦ weakFDeriv Ω f (x₀ + y)) := by
    simpa [add_comm] using
      (memW1pLoc_hasWeakFDerivOn_weakFDeriv hf).comp_add_right (V := Ω₁) (h := x₀)
      fun y hy ↦ by simpa [Ω₁, add_comm] using hy
  have hsc := hasWeakFDerivOn_comp_smul hr htr fun x hx ↦ hVΩ hx
  have hcont : Continuous (fun x : E ↦ x₀ + r • x) :=
    continuous_const.add (continuous_const.smul continuous_id)
  refine ⟨TauCeti.memW1pLoc_iff.2 ⟨TauCeti.memLpLoc_iff.2 fun K hKV hK ↦
      memLp_comp_affine_restrict hr
        (TauCeti.memLpLoc_iff.1 hf.memLpLoc _
          (image_subset_iff.2 fun x hx ↦ hVΩ (hKV hx)) (hK.image hcont))
        (mapsTo_image _ K),
      _, hsc, TauCeti.memLpLoc_iff.2 fun K hKV hK ↦
        (memLp_comp_affine_restrict hr (memW1pLoc_memLp_weakFDeriv_on_compact hf
          (image_subset_iff.2 fun x hx ↦ hVΩ (hKV hx)) (hK.image hcont))
          (mapsTo_image _ K)).const_smul r⟩,
    (ae_eq_weakFDeriv_of_hasWeakFDerivOn hsc).symm⟩

/-- **Linear isometry pullback of `W^{1,p}`.** -/
theorem memWkp_one_comp_linearIsometryEquiv {p : ℝ≥0∞} {Ω V : Opens E} {f : E → F}
    (hf : TauCeti.MemWkp 1 p Ω f volume) (e : E ≃ₗᵢ[ℝ] E) (hVΩ : MapsTo e V Ω) :
    TauCeti.MemWkp 1 p V (f ∘ e) volume ∧
      weakFDeriv V (f ∘ e) =ᵐ[volume.restrict (V : Set E)]
        fun x ↦ (weakFDeriv Ω f (e x)).comp (e : E →L[ℝ] E) := by
  have hwd := (memWkp_one_hasWeakFDerivOn_weakFDeriv hf).comp_continuousLinearEquiv
    e.toContinuousLinearEquiv e.measurePreserving hVΩ
  have hemb : MeasurableEmbedding (e : E → E) := e.toHomeomorph.measurableEmbedding
  have hmp_r : MeasurePreserving e (volume.restrict (e ⁻¹' (Ω : Set E)))
      (volume.restrict (Ω : Set E)) :=
    ⟨hemb.measurable, by rw [← hemb.restrict_map, e.measurePreserving.map_eq]⟩
  exact ⟨hwd.memWkp_one
    ((hf.memLp.comp_measurePreserving hmp_r).mono_measure
      (Measure.restrict_mono (fun x hx ↦ hVΩ hx) le_rfl))
    (((ContinuousLinearMap.compL ℝ E E F).flip (e : E →L[ℝ] E)).comp_memLp'
      (((memWkp_one_memLp_weakFDeriv hf).comp_measurePreserving hmp_r).mono_measure
        (Measure.restrict_mono (fun x hx ↦ hVΩ hx) le_rfl))),
    (ae_eq_weakFDeriv_of_hasWeakFDerivOn hwd).symm⟩

/-- **Linear isometry pullback of `W^{1,p}_loc`.** -/
theorem memW1pLoc_comp_linearIsometryEquiv {p : ℝ≥0∞} {Ω V : Opens E} {f : E → F}
    (hf : TauCeti.MemW1pLoc p Ω f volume) (e : E ≃ₗᵢ[ℝ] E) (hVΩ : MapsTo e V Ω) :
    TauCeti.MemW1pLoc p V (f ∘ e) volume ∧
      weakFDeriv V (f ∘ e) =ᵐ[volume.restrict (V : Set E)]
        fun x ↦ (weakFDeriv Ω f (e x)).comp (e : E →L[ℝ] E) :=
  ⟨hf.comp_continuousLinearEquiv e.toContinuousLinearEquiv hVΩ,
    (ae_eq_weakFDeriv_of_hasWeakFDerivOn
      ((memW1pLoc_hasWeakFDerivOn_weakFDeriv hf).comp_continuousLinearEquiv
        e.toContinuousLinearEquiv e.measurePreserving hVΩ)).symm⟩

end VectorSobolevDefs

end Sobolev

namespace LocallyLipschitzOn

open Sobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Weak derivative of a locally Lipschitz map:** the canonical weak Fréchet derivative
`Sobolev.weakFDeriv Ω f` agrees almost everywhere on `Ω` with `fderiv ℝ f`. -/
theorem weakFDeriv_ae_eq_fderiv [FiniteDimensional ℝ F] {Ω : Opens E}
    {f : E → F} (hf : LocallyLipschitzOn (Ω : Set E) f) :
    weakFDeriv Ω f =ᵐ[volume.restrict (Ω : Set E)] fderiv ℝ f :=
  (ae_eq_weakFDeriv_of_hasWeakFDerivOn hf.hasWeakFDerivOn_fderiv).symm

end LocallyLipschitzOn

namespace Sobolev

section VectorSobolevLimits

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Helper: `L^p` convergence on `Ω` implies `L^1` convergence on finite-measure `s ⊆ Ω`. -/
private lemma tendsto_setLIntegral_enorm_of_tendsto_rpow {H : Type*} [NormedAddCommGroup H]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {Ω s : Set E} (hsΩ : s ⊆ Ω)
    (hsfin : volume s < ∞) {u : ℕ → E → H} {w : E → H}
    (hmeas : ∀ k, AEStronglyMeasurable (fun x ↦ u k x - w x) (volume.restrict s))
    (hu : Tendsto (fun k ↦ ∫⁻ x in Ω, ‖u k x - w x‖ₑ ^ p.toReal) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x in s, ‖u k x - w x‖ₑ) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hp1' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
  have hmono : ∀ k, ∫⁻ x in s, ‖u k x - w x‖ₑ ≤
      (∫⁻ x in Ω, ‖u k x - w x‖ₑ ^ p.toReal) ^ (1 / p.toReal) *
        volume s ^ (1 - 1 / p.toReal) := fun k ↦ by
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict s)
      (f := fun x ↦ u k x - w x) hp1 (hmeas k)
    rw [eLpNorm_one_eq_lintegral_eNorm (hmeas k),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hmeas k),
      Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at hle
    exact hle.trans (mul_le_mul_left
      (ENNReal.rpow_le_rpow (lintegral_mono_set hsΩ) (one_div_nonneg.2 hp_pos.le)) _)
  have hrpow : Tendsto (fun k ↦ (∫⁻ x in Ω, ‖u k x - w x‖ₑ ^ p.toReal) ^ (1 / p.toReal))
      atTop (𝓝 0) := by
    have hc := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt (x := 0)
    have hc' := hc.tendsto
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hp_pos)] at hc'
    exact hc'.comp hu
  have hfin : volume s ^ (1 - 1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (div_le_one_of_le₀ hp1' hp_pos.le)) hsfin.ne
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.mul_const hrpow (Or.inr hfin)) (fun _ ↦ bot_le) hmono

/-- **Strong `W^{1,p}` limit closure (`1 ≤ p < ∞`).** -/
theorem memWkp_one_of_tendsto_lintegral {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {Ω : Opens E} {f : ℕ → E → F} {w : E → F} {G : E → E →L[ℝ] F}
    (hf : ∀ k, TauCeti.MemWkp 1 p Ω (f k) volume) (hw : MemLp w p (volume.restrict (Ω : Set E)))
    (hG : MemLp G p (volume.restrict (Ω : Set E)))
    (hf_lim : Tendsto (fun k ↦ ∫⁻ x in (Ω : Set E), ‖f k x - w x‖ₑ ^ p.toReal) atTop (𝓝 0))
    (hG_lim : Tendsto (fun k ↦ ∫⁻ x in (Ω : Set E),
      ‖weakFDeriv Ω (f k) x - G x‖ₑ ^ p.toReal) atTop (𝓝 0)) :
    TauCeti.MemWkp 1 p Ω w volume ∧ weakFDeriv Ω w =ᵐ[volume.restrict (Ω : Set E)] G := by
  have hwd : HasWeakFDerivOn volume Ω w G := by
    rw [hasWeakFDerivOn_iff_forall_isCompact_closure]
    intro W hWc hWΩ
    have hW_sub : (W : Set E) ⊆ (Ω : Set E) := subset_closure.trans hWΩ
    have hW_fin : volume (W : Set E) < ∞ :=
      lt_of_le_of_lt (measure_mono subset_closure) hWc.measure_lt_top
    have : IsFiniteMeasure (volume.restrict (W : Set E)) := ⟨by simpa using hW_fin⟩
    have hmono : volume.restrict (W : Set E) ≤ volume.restrict (Ω : Set E) :=
      Measure.restrict_mono hW_sub le_rfl
    exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
      (IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.1
        ((hw.mono_measure hmono).mono_exponent hp1)))
      (fun v ↦ IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.1
        (((ContinuousLinearMap.apply ℝ F v).comp_memLp' (hG.mono_measure hmono)).mono_exponent
          hp1)))
      (fun k ↦ (memWkp_one_hasWeakFDerivOn_weakFDeriv (hf k)).mono hW_sub)
      (tendsto_setLIntegral_enorm_of_tendsto_rpow hp1 hptop hW_sub hW_fin (fun k ↦
        ((hf k).memLp.aestronglyMeasurable.sub hw.aestronglyMeasurable).mono_measure hmono) hf_lim)
      (tendsto_setLIntegral_enorm_of_tendsto_rpow hp1 hptop hW_sub hW_fin (fun k ↦
        ((memWkp_one_memLp_weakFDeriv (hf k)).aestronglyMeasurable.sub
          hG.aestronglyMeasurable).mono_measure hmono) hG_lim)
  exact ⟨hwd.memWkp_one hw hG, (ae_eq_weakFDeriv_of_hasWeakFDerivOn hwd).symm⟩

/-- **Local strong `W^{1,p}_loc` limit closure (`1 ≤ p < ∞`).** -/
theorem memW1pLoc_of_tendsto_lintegral {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {Ω : Opens E} {f : ℕ → E → F} {w : E → F} {G : E → E →L[ℝ] F}
    (hf : ∀ k, TauCeti.MemW1pLoc p Ω (f k) volume)
    (hw : ∀ K : Set E, K ⊆ (Ω : Set E) → IsCompact K → MemLp w p (volume.restrict K))
    (hG : ∀ K : Set E, K ⊆ (Ω : Set E) → IsCompact K → MemLp G p (volume.restrict K))
    (hf_lim : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ (Ω : Set E) →
      Tendsto (fun k ↦ ∫⁻ x in (W : Set E), ‖f k x - w x‖ₑ ^ p.toReal) atTop (𝓝 0))
    (hG_lim : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ (Ω : Set E) →
      Tendsto (fun k ↦ ∫⁻ x in (W : Set E),
        ‖weakFDeriv Ω (f k) x - G x‖ₑ ^ p.toReal) atTop (𝓝 0)) :
    TauCeti.MemW1pLoc p Ω w volume ∧ weakFDeriv Ω w =ᵐ[volume.restrict (Ω : Set E)] G := by
  have hwd : HasWeakFDerivOn volume Ω w G := by
    rw [hasWeakFDerivOn_iff_forall_isCompact_closure]
    intro W hWc hWΩ
    have hW_fin : volume (W : Set E) < ∞ :=
      lt_of_le_of_lt (measure_mono subset_closure) hWc.measure_lt_top
    have : IsFiniteMeasure (volume.restrict (W : Set E)) := ⟨by simpa using hW_fin⟩
    have hmono : volume.restrict (W : Set E) ≤ volume.restrict (closure (W : Set E)) :=
      Measure.restrict_mono subset_closure le_rfl
    have hwW_Lp := (hw _ hWΩ hWc).mono_measure hmono
    have hGW_Lp := (hG _ hWΩ hWc).mono_measure hmono
    exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
      (IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.1 (hwW_Lp.mono_exponent hp1)))
      (fun v ↦ IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.1
        (((ContinuousLinearMap.apply ℝ F v).comp_memLp' hGW_Lp).mono_exponent hp1)))
      (fun k ↦ (memW1pLoc_hasWeakFDerivOn_weakFDeriv (hf k)).mono (subset_closure.trans hWΩ))
      (tendsto_setLIntegral_enorm_of_tendsto_rpow hp1 hptop subset_rfl hW_fin (fun k ↦
        ((TauCeti.memLpLoc_iff.1 (hf k).memLpLoc _ hWΩ hWc).mono_measure
          hmono).aestronglyMeasurable.sub hwW_Lp.aestronglyMeasurable) (hf_lim W hWc hWΩ))
      (tendsto_setLIntegral_enorm_of_tendsto_rpow hp1 hptop subset_rfl hW_fin (fun k ↦
        ((memW1pLoc_memLp_weakFDeriv_on_compact (hf k) hWΩ hWc).mono_measure
          hmono).aestronglyMeasurable.sub hGW_Lp.aestronglyMeasurable) (hG_lim W hWc hWΩ))
  exact ⟨TauCeti.memW1pLoc_iff.2 ⟨TauCeti.memLpLoc_iff.2 hw, G, hwd, TauCeti.memLpLoc_iff.2 hG⟩,
    (ae_eq_weakFDeriv_of_hasWeakFDerivOn hwd).symm⟩

end VectorSobolevLimits

end Sobolev

/-! ### 2. Classical Adjugate Operator `ContinuousLinearMap.adjugate` -/

namespace ContinuousLinearMap

section AdjugateDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **classical adjugate** `L.adjugate : E →L[ℝ] E`, defined via `Matrix.adjugate` in the
standard orthonormal basis. -/
def adjugate (L : E →L[ℝ] E) : E →L[ℝ] E :=
  let b := (stdOrthonormalBasis ℝ E).toBasis
  (Matrix.toLin b b (Matrix.adjugate (LinearMap.toMatrix b b L.toLinearMap))).toContinuousLinearMap

/-- Basis-independent matrix formula for `ContinuousLinearMap.adjugate` in **any** finite basis. -/
theorem toMatrix_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (L : E →L[ℝ] E) :
    LinearMap.toMatrix b b L.adjugate.toLinearMap =
      Matrix.adjugate (LinearMap.toMatrix b b L.toLinearMap) := by
  let b₀ := (stdOrthonormalBasis ℝ E).toBasis
  let e : ι ≃ Fin (finrank ℝ E) := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  let b₁ := b.reindex e
  let P := b₁.toMatrix b₀
  let Q := b₀.toMatrix b₁
  have hPQ : P * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b₁ b₀
  have hQP : Q * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b₀ b₁
  have hconj : ∀ T : E →ₗ[ℝ] E,
      LinearMap.toMatrix b₁ b₁ T = P * LinearMap.toMatrix b₀ b₀ T * Q := fun T ↦ by
    have hP : P = LinearMap.toMatrix b₀ b₁ LinearMap.id :=
      (LinearMap.toMatrix_id_eq_basis_toMatrix b₀ b₁).symm
    have hQ : Q = LinearMap.toMatrix b₁ b₀ LinearMap.id :=
      (LinearMap.toMatrix_id_eq_basis_toMatrix b₁ b₀).symm
    rw [hP, ← LinearMap.toMatrix_comp b₀ b₀ b₁ LinearMap.id T, hQ,
      ← LinearMap.toMatrix_comp b₁ b₀ b₁ _ LinearMap.id]; simp
  have hstep : LinearMap.toMatrix b₁ b₁ L.adjugate.toLinearMap =
      Matrix.adjugate (LinearMap.toMatrix b₁ b₁ L.toLinearMap) := by
    have h0 : LinearMap.toMatrix b₀ b₀ L.adjugate.toLinearMap =
        Matrix.adjugate (LinearMap.toMatrix b₀ b₀ L.toLinearMap) := by simp [adjugate, b₀]
    have hP_adj : P.adjugate = P.det • Q := by
      simpa [Matrix.mul_assoc, hPQ, Matrix.mul_one, smul_mul_assoc] using
        congrArg (· * Q) (Matrix.adjugate_mul P)
    have hQ_adj : Q.adjugate = Q.det • P := by
      simpa [Matrix.mul_assoc, hQP, Matrix.mul_one, smul_mul_assoc] using
        congrArg (· * P) (Matrix.adjugate_mul Q)
    have hdetQP : Q.det * P.det = 1 := by rw [← Matrix.det_mul, hQP, Matrix.det_one]
    rw [hconj L.adjugate.toLinearMap, hconj L.toLinearMap, h0, Matrix.adjugate_mul_distrib,
      Matrix.adjugate_mul_distrib, hP_adj, hQ_adj, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      smul_smul, hdetQP, one_smul, Matrix.mul_assoc]
  have hreindex : ∀ M : E →ₗ[ℝ] E,
      LinearMap.toMatrix b b M = (LinearMap.toMatrix b₁ b₁ M).submatrix e e := fun M ↦ by
    ext i j; simp [b₁, LinearMap.toMatrix_apply]
  rw [hreindex L.adjugate.toLinearMap, hstep, ← Matrix.adjugate_submatrix_equiv_self e,
    ← hreindex L.toLinearMap]

/-- `L.adjugate` equals `Matrix.toLin b b (Matrix.adjugate (LinearMap.toMatrix b b L))` in **any**
finite basis `b` of `E`. -/
theorem adjugate_eq_toLin_matrix_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (L : E →L[ℝ] E) :
    L.adjugate =
      (Matrix.toLin b b
        (Matrix.adjugate (LinearMap.toMatrix b b L.toLinearMap))).toContinuousLinearMap := by
  ext v; simpa using LinearMap.congr_fun (congrArg (Matrix.toLin b b) (toMatrix_adjugate b L)) v

/-- Matrix entry formula for `L.adjugate` in any orthonormal basis `b`. -/
theorem inner_adjugate_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] E) (i j : ι) :
    ⟪b i, L.adjugate (b j)⟫_ℝ = Matrix.adjugate (Matrix.of fun r c ↦ ⟪b r, L (b c)⟫_ℝ) i j := by
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap =
      Matrix.of fun r c ↦ ⟪b r, L (b c)⟫_ℝ := by
    ext r c; simp [LinearMap.toMatrix_apply, b.repr_apply_apply]
  simpa [LinearMap.toMatrix_apply, b.repr_apply_apply, hmat] using
    congrFun (congrFun (toMatrix_adjugate b.toBasis L) i) j

@[simp]
theorem adjugate_comp_self (L : E →L[ℝ] E) :
    L.adjugate.comp L = L.det • ContinuousLinearMap.id ℝ E := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  ext v
  have hmat : LinearMap.toMatrix b b (L.adjugate.comp L).toLinearMap =
      LinearMap.toMatrix b b (L.det • ContinuousLinearMap.id ℝ E).toLinearMap := by
    rw [toLinearMap_comp, LinearMap.toMatrix_comp b b b, toMatrix_adjugate b L,
      Matrix.adjugate_mul, LinearMap.det_toMatrix]; simp [ContinuousLinearMap.det]
  simpa using LinearMap.congr_fun (congrArg (Matrix.toLin b b) hmat) v

@[simp]
theorem comp_adjugate_self (L : E →L[ℝ] E) :
    L.comp L.adjugate = L.det • ContinuousLinearMap.id ℝ E := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  ext v
  have hmat : LinearMap.toMatrix b b (L.comp L.adjugate).toLinearMap =
      LinearMap.toMatrix b b (L.det • ContinuousLinearMap.id ℝ E).toLinearMap := by
    rw [toLinearMap_comp, LinearMap.toMatrix_comp b b b, toMatrix_adjugate b L,
      Matrix.mul_adjugate, LinearMap.det_toMatrix]; simp [ContinuousLinearMap.det]
  simpa using LinearMap.congr_fun (congrArg (Matrix.toLin b b) hmat) v

@[simp]
theorem adjugate_comp (L₁ L₂ : E →L[ℝ] E) :
    (L₁.comp L₂).adjugate = L₂.adjugate.comp L₁.adjugate := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  ext v
  have hmat : LinearMap.toMatrix b b (L₁.comp L₂).adjugate.toLinearMap =
      LinearMap.toMatrix b b (L₂.adjugate.comp L₁.adjugate).toLinearMap := by
    rw [toMatrix_adjugate b, toLinearMap_comp, LinearMap.toMatrix_comp b b b,
      Matrix.adjugate_mul_distrib, ← toMatrix_adjugate b L₂, ← toMatrix_adjugate b L₁,
      ← LinearMap.toMatrix_comp b b b, ← toLinearMap_comp]
  simpa using LinearMap.congr_fun (congrArg (Matrix.toLin b b) hmat) v

@[simp]
theorem adjugate_id : (ContinuousLinearMap.id ℝ E).adjugate = ContinuousLinearMap.id ℝ E := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  ext v
  have hmat : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ E).adjugate.toLinearMap =
      LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ E).toLinearMap := by
    rw [toMatrix_adjugate b]; simp [Matrix.adjugate_one]
  simpa using LinearMap.congr_fun (congrArg (Matrix.toLin b b) hmat) v

@[simp]
theorem adjugate_smul (c : ℝ) (L : E →L[ℝ] E) :
    (c • L).adjugate = c ^ (finrank ℝ E - 1) • L.adjugate := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  ext v
  have hmat : LinearMap.toMatrix b b (c • L).adjugate.toLinearMap =
      LinearMap.toMatrix b b (c ^ (finrank ℝ E - 1) • L.adjugate).toLinearMap := by
    rw [toMatrix_adjugate b]
    have h1 : (c • L).toLinearMap = c • L.toLinearMap := rfl
    have h2 : (c ^ (finrank ℝ E - 1) • L.adjugate).toLinearMap =
        c ^ (finrank ℝ E - 1) • L.adjugate.toLinearMap := rfl
    rw [h1, h2, map_smul, map_smul, Matrix.adjugate_smul]; simp [toMatrix_adjugate b L]
  simpa using LinearMap.congr_fun (congrArg (Matrix.toLin b b) hmat) v

theorem adjugate_of_finrank_eq_one (h1 : finrank ℝ E = 1) (L : E →L[ℝ] E) :
    L.adjugate = ContinuousLinearMap.id ℝ E := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  ext v
  have hmat : LinearMap.toMatrix b b L.adjugate.toLinearMap =
      LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ E).toLinearMap := by
    rw [toMatrix_adjugate b, Matrix.adjugate_eq_one_of_card_eq_one (by simpa using h1)]; simp
  simpa using LinearMap.congr_fun (congrArg (Matrix.toLin b b) hmat) v

theorem adjugate_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E) :
    (e : E →L[ℝ] E).adjugate = (e : E →L[ℝ] E).det • (e.symm : E →L[ℝ] E) := by
  have hee : (e : E →L[ℝ] E).comp (e.symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    ext v; simp
  simpa only [ContinuousLinearMap.comp_assoc, hee, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] using
    congrArg (fun T : E →L[ℝ] E ↦ T.comp (e.symm : E →L[ℝ] E)) (adjugate_comp_self (e : E →L[ℝ] E))

/-- `L ↦ L.adjugate` is `C^∞` on `E →L[ℝ] E`. -/
theorem contDiff_adjugate {k : WithTop ℕ∞} : ContDiff ℝ k (adjugate (E := E)) := by
  let b := stdOrthonormalBasis ℝ E
  let entry : Fin (finrank ℝ E) → Fin (finrank ℝ E) → (E →L[ℝ] E) →L[ℝ] ℝ := fun i j ↦
    (innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ E (b j))
  let basisOp : Fin (finrank ℝ E) → Fin (finrank ℝ E) → E →L[ℝ] E := fun i j ↦
    (innerSL ℝ (b j)).smulRight (b i)
  have hdecomp : adjugate (E := E) = fun L ↦
      ∑ i, ∑ j, (Matrix.adjugate (Matrix.of fun r c ↦ entry r c L) i j) • basisOp i j := by
    funext L; ext v
    conv_lhs => rw [(b.sum_repr' v).symm, map_sum]
    rw [← b.sum_repr' (∑ j, L.adjugate (⟪b j, v⟫_ℝ • b j))]
    simp only [sum_apply, smul_apply, basisOp, smulRight_apply, innerSL_apply_apply,
      map_smul, inner_sum, real_inner_smul_right, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_adjugate_orthonormalBasis b L i j, smul_smul, mul_comm]; rfl
  rw [hdecomp]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  have hentry : ContDiff ℝ k
      (fun L : E →L[ℝ] E ↦ Matrix.adjugate (Matrix.of fun r c ↦ entry r c L) i j) := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply']
    refine ContDiff.sum fun σ _ ↦ ContDiff.mul contDiff_const (contDiff_prod fun r _ ↦ ?_)
    by_cases h : σ r = j
    · simp [Matrix.updateRow_apply, h, contDiff_const]
    · simp only [Matrix.updateRow_apply, h, ↓reduceIte, Matrix.of_apply]
      exact (entry (σ r) r).contDiff
  exact hentry.smul contDiff_const

theorem continuous_adjugate : Continuous (adjugate (E := E)) :=
  (contDiff_adjugate (k := 0)).continuous

/-- Helper: **Hadamard's inequality** for an `m × m` real matrix: `|M.det| ≤ ∏ c, ‖col_c M‖₂`. -/
private lemma abs_det_matrix_le_prod_col_norm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    |M.det| ≤ ∏ c : Fin m, √(∑ r : Fin m, M r c ^ 2) := by
  let X := EuclideanSpace ℝ (Fin m)
  let bm := EuclideanSpace.basisFun (Fin m) ℝ
  let f : Fin m → X := fun c ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (fun r ↦ M r c)
  let gs : OrthonormalBasis (Fin m) ℝ X :=
    InnerProductSpace.gramSchmidtOrthonormalBasis (by simp [X]) f
  have hmat : gs.toBasis.toMatrix f = gs.toBasis.toMatrix bm.toBasis * M := by
    have h1 : LinearMap.toMatrix bm.toBasis gs.toBasis (Matrix.toLin bm.toBasis bm.toBasis M) =
        gs.toBasis.toMatrix bm.toBasis * M := by
      simpa [LinearMap.toMatrix_id_eq_basis_toMatrix] using
        LinearMap.toMatrix_comp bm.toBasis bm.toBasis gs.toBasis LinearMap.id
          (Matrix.toLin bm.toBasis bm.toBasis M)
    rw [← h1]; ext r c
    have hMc : Matrix.toLin bm.toBasis bm.toBasis M (bm c) = f c := by
      ext i
      have hself : Matrix.toLin bm.toBasis bm.toBasis M (bm c) =
          ∑ x : Fin m, M x c • bm x := Matrix.toLin_self bm.toBasis bm.toBasis M c
      rw [hself]; simp [bm, f, EuclideanSpace.basisFun_apply, Pi.single_apply]
    simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply, hMc]
  have hunit : |(gs.toBasis.toMatrix bm.toBasis).det| = 1 := by
    simpa [Module.Basis.det_apply, Real.norm_eq_abs] using gs.det_to_matrix_orthonormalBasis bm
  rw [show |M.det| = |gs.toBasis.det f| by
      rw [Module.Basis.det_apply, hmat, Matrix.det_mul, abs_mul, hunit, one_mul],
    InnerProductSpace.gramSchmidtOrthonormalBasis_det, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun c _ ↦ ?_
  calc |⟪gs c, f c⟫_ℝ| ≤ ‖gs c‖ * ‖f c‖ := abs_real_inner_le_norm _ _
    _ = ‖f c‖ := by rw [gs.orthonormal.1 c, one_mul]
    _ = √(∑ r : Fin m, M r c ^ 2) := by
        rw [EuclideanSpace.norm_eq]; simp [f, Real.norm_eq_abs, sq_abs]

omit [FiniteDimensional ℝ E] in
/-- Helper: operator norm bound of an endomorphism from an entrywise bound in an ONB. -/
private lemma opNorm_le_finrank_mul_of_entry_le {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (T : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i j : Fin n, |⟪b i, T (b j)⟫_ℝ| ≤ C) :
    ‖T‖ ≤ (n : ℝ) * C := by
  refine opNorm_le_bound T (mul_nonneg (Nat.cast_nonneg n) hC) fun w ↦ ?_
  have hw_sq : ∑ j : Fin n, ⟪b j, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right w
  have hcoord : ∀ i : Fin n, |⟪b i, T w⟫_ℝ| ^ 2 ≤ (n : ℝ) * C ^ 2 * ‖w‖ ^ 2 := fun i ↦ by
    have hinner : ⟪b i, T w⟫_ℝ = ∑ j : Fin n, ⟪b i, T (b j)⟫_ℝ * ⟪b j, w⟫_ℝ := by
      conv_lhs => rw [← b.sum_repr' w]
      simp [map_sum, inner_sum, real_inner_smul_right, mul_comm]
    rw [hinner, sq_abs]
    calc (∑ j : Fin n, ⟪b i, T (b j)⟫_ℝ * ⟪b j, w⟫_ℝ) ^ 2
        ≤ (∑ j : Fin n, ⟪b i, T (b j)⟫_ℝ ^ 2) * (∑ j : Fin n, ⟪b j, w⟫_ℝ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ (∑ _j : Fin n, C ^ 2) * ‖w‖ ^ 2 := by
          rw [hw_sq]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖w‖)
          exact Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs (⟪b i, T (b j)⟫_ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
      _ = (n : ℝ) * C ^ 2 * ‖w‖ ^ 2 := by simp
  have hTw_sq : ‖T w‖ ^ 2 ≤ ((n : ℝ) * C * ‖w‖) ^ 2 := by
    rw [show ‖T w‖ ^ 2 = ∑ i : Fin n, |⟪b i, T w⟫_ℝ| ^ 2 by
      simpa [Real.norm_eq_abs] using (b.sum_sq_norm_inner_right (T w)).symm]
    calc ∑ i : Fin n, |⟪b i, T w⟫_ℝ| ^ 2
        ≤ ∑ _i : Fin n, (n : ℝ) * C ^ 2 * ‖w‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ((n : ℝ) * C * ‖w‖) ^ 2 := by simp; ring
  exact le_of_sq_le_sq hTw_sq (by positivity)

omit [FiniteDimensional ℝ E] in
/-- Helper: Euclidean column norm of a compressed submatrix of `T` is at most `‖T‖`. -/
private lemma sqrt_sum_sq_submatrix_le {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ E)
    (T : E →L[ℝ] E) (i j : Fin (m + 1)) (c : Fin m) :
    √(∑ r : Fin m, ⟪b (j.succAbove r), T (b (i.succAbove c))⟫_ℝ ^ 2) ≤ ‖T‖ := by
  have hsq : ∑ r : Fin m, ⟪b (j.succAbove r), T (b (i.succAbove c))⟫_ℝ ^ 2 ≤
      ‖T (b (i.succAbove c))‖ ^ 2 := by
    rw [show ‖T (b (i.succAbove c))‖ ^ 2 =
        ∑ r : Fin (m + 1), ⟪b r, T (b (i.succAbove c))⟫_ℝ ^ 2 by
      simpa [Real.norm_eq_abs, sq_abs] using
        (b.sum_sq_norm_inner_right (T (b (i.succAbove c)))).symm,
      show ∑ r : Fin m, ⟪b (j.succAbove r), T (b (i.succAbove c))⟫_ℝ ^ 2 =
          ∑ r ∈ Finset.univ.image j.succAbove, ⟪b r, T (b (i.succAbove c))⟫_ℝ ^ 2 by
        rw [Finset.sum_image (fun a _ c' _ h ↦ Fin.succAbove_right_injective h)]]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  calc √(∑ r : Fin m, ⟪b (j.succAbove r), T (b (i.succAbove c))⟫_ℝ ^ 2)
      ≤ √(‖T (b (i.succAbove c))‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖T (b (i.succAbove c))‖ := Real.sqrt_sq (norm_nonneg _)
    _ ≤ ‖T‖ * ‖b (i.succAbove c)‖ := T.le_opNorm _
    _ = ‖T‖ := by rw [b.orthonormal.1 (i.succAbove c), mul_one]

/-- **Sharp operator-norm bound for the classical adjugate:**
`‖L.adjugate‖ ≤ finrank ℝ E * ‖L‖ ^ (finrank ℝ E - 1)`. -/
theorem opNorm_adjugate_le (L : E →L[ℝ] E) :
    ‖L.adjugate‖ ≤ (finrank ℝ E : ℝ) * ‖L‖ ^ (finrank ℝ E - 1) := by
  cases h : finrank ℝ E with
  | zero =>
    have : Subsingleton E := finrank_zero_iff.1 h
    simp [Subsingleton.elim L.adjugate 0]
  | succ m =>
    let b : OrthonormalBasis (Fin (m + 1)) ℝ E :=
      (stdOrthonormalBasis ℝ E).reindex (finCongr h)
    rw [Nat.add_sub_cancel m 1]
    refine opNorm_le_finrank_mul_of_entry_le b L.adjugate (pow_nonneg (norm_nonneg L) m)
      fun i j ↦ ?_
    rw [inner_adjugate_orthonormalBasis b L i j, Matrix.adjugate_fin_succ_eq_det_submatrix,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc |((Matrix.of fun r c ↦ ⟪b r, L (b c)⟫_ℝ).submatrix j.succAbove i.succAbove).det|
        ≤ ∏ c : Fin m, √(∑ r : Fin m, ⟪b (j.succAbove r), L (b (i.succAbove c))⟫_ℝ ^ 2) :=
          abs_det_matrix_le_prod_col_norm _
      _ ≤ ∏ _c : Fin m, ‖L‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _)
            fun c _ ↦ sqrt_sum_sq_submatrix_le b L i j c
      _ = ‖L‖ ^ m := by simp

omit [FiniteDimensional ℝ E] in
/-- Helper: Hadamard bound for an `(m' + 1) × (m' + 1)` minor with one replaced column. -/
private lemma abs_det_updateCol_le {m' : ℕ} (b : OrthonormalBasis (Fin (m' + 1 + 1)) ℝ E)
    (A H : E →L[ℝ] E) (i j : Fin (m' + 1 + 1)) (k : Fin (m' + 1)) :
    |(((Matrix.of fun r c ↦ ⟪b r, A (b c)⟫_ℝ).submatrix j.succAbove i.succAbove).updateCol k
      (fun r ↦ ⟪b (j.succAbove r), H (b (i.succAbove k))⟫_ℝ)).det| ≤ ‖A‖ ^ m' * ‖H‖ := by
  let MA : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ :=
    (Matrix.of fun r c ↦ ⟪b r, A (b c)⟫_ℝ).submatrix j.succAbove i.succAbove
  let colH : Fin (m' + 1) → ℝ := fun r ↦ ⟪b (j.succAbove r), H (b (i.succAbove k))⟫_ℝ
  calc |(MA.updateCol k colH).det|
      ≤ ∏ c : Fin (m' + 1), √(∑ r : Fin (m' + 1), (MA.updateCol k colH) r c ^ 2) :=
        abs_det_matrix_le_prod_col_norm _
    _ = √(∑ r : Fin (m' + 1), colH r ^ 2) *
          ∏ c ∈ Finset.univ.erase k, √(∑ r : Fin (m' + 1), MA r c ^ 2) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]; congr 1
        · simp [Matrix.updateCol_self]
        · exact Finset.prod_congr rfl fun c hc ↦ by
            simp [Matrix.updateCol_ne (Finset.mem_erase.1 hc).1]
    _ ≤ ‖H‖ * ∏ _c ∈ Finset.univ.erase k, ‖A‖ := mul_le_mul (sqrt_sum_sq_submatrix_le b H i j k)
        (Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _)
          fun c _ ↦ sqrt_sum_sq_submatrix_le b A i j c)
        (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (norm_nonneg H)
    _ = ‖A‖ ^ m' * ‖H‖ := by simp [Finset.card_erase_of_mem (Finset.mem_univ k), mul_comm]

section
open scoped Matrix Matrix.Norms.Operator

private lemma hasDerivAt_det_add_smul {m : ℕ} (M₀ M₁ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (M₀ + s • M₁).det)
      (∑ k : Fin m, ((M₀ + t • M₁).updateCol k (fun r ↦ M₁ r k)).det) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ M₀ᵀ + s • M₁ᵀ) M₁ᵀ t := by
    have h := ((hasDerivAt_id' t).smul_const M₁ᵀ).const_add M₀ᵀ
    rwa [show ((1 : ℝ) • M₁ᵀ) = M₁ᵀ from one_smul ℝ _] at h
  have hdet : HasDerivAt (fun s : ℝ ↦ (M₀ᵀ + s • M₁ᵀ).det)
      ((fderiv ℝ Matrix.det (M₀ᵀ + t • M₁ᵀ)) M₁ᵀ) t :=
    (Matrix.differentiable_det (M₀ᵀ + t • M₁ᵀ)).hasFDerivAt.comp_hasDerivAt t hline
  have heq : (fun s : ℝ ↦ (M₀ᵀ + s • M₁ᵀ).det) = fun s : ℝ ↦ (M₀ + s • M₁).det :=
    funext fun s ↦ by rw [← Matrix.transpose_smul, ← Matrix.transpose_add, Matrix.det_transpose]
  rw [heq] at hdet
  refine hdet.congr_deriv ?_
  rw [Matrix.fderiv_det_eq_sum_updateRow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.det_transpose]; congr 1; ext r c; by_cases hc : c = k <;> simp [hc]

end

/-- **Sharp local Lipschitz bound for the classical adjugate:**
`‖L₁.adjugate - L₂.adjugate‖ ≤ n (n - 1) (‖L₁‖ + ‖L₂‖)^(n - 2) ‖L₁ - L₂‖`. -/
theorem opNorm_adjugate_sub_le (L₁ L₂ : E →L[ℝ] E) :
    ‖L₁.adjugate - L₂.adjugate‖ ≤
      (finrank ℝ E : ℝ) * ((finrank ℝ E - 1 : ℕ) : ℝ) *
        (‖L₁‖ + ‖L₂‖) ^ (finrank ℝ E - 2) * ‖L₁ - L₂‖ := by
  cases h : finrank ℝ E with
  | zero =>
    have : Subsingleton E := finrank_zero_iff.1 h
    simp [Subsingleton.elim (L₁.adjugate - L₂.adjugate) 0]
  | succ m =>
    cases m with
    | zero =>
      rw [adjugate_of_finrank_eq_one h L₁, adjugate_of_finrank_eq_one h L₂, sub_self, norm_zero]
      simp
    | succ m' =>
      let b : OrthonormalBasis (Fin (m' + 1 + 1)) ℝ E :=
        (stdOrthonormalBasis ℝ E).reindex (finCongr h)
      rw [Nat.add_sub_cancel (m' + 1) 1, Nat.add_sub_cancel m' 2]
      have hbound := opNorm_le_finrank_mul_of_entry_le b (L₁.adjugate - L₂.adjugate)
        (by positivity : 0 ≤ ((m' + 1 : ℕ) : ℝ) * (‖L₁‖ + ‖L₂‖) ^ m' * ‖L₁ - L₂‖)
        fun i j ↦ ?_
      · simpa [mul_assoc] using hbound
      · let M₀ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ :=
          (Matrix.of fun r c ↦ ⟪b r, L₂ (b c)⟫_ℝ).submatrix j.succAbove i.succAbove
        let M₁ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ :=
          (Matrix.of fun r c ↦ ⟪b r, (L₁ - L₂) (b c)⟫_ℝ).submatrix j.succAbove i.succAbove
        let φ : ℝ → ℝ := fun t ↦ (M₀ + t • M₁).det
        have hφ1 : φ 1 = ((Matrix.of fun r c ↦ ⟪b r, L₁ (b c)⟫_ℝ).submatrix
            j.succAbove i.succAbove).det := by
          have hadd : M₀ + M₁ =
              (Matrix.of fun r c ↦ ⟪b r, L₁ (b c)⟫_ℝ).submatrix j.succAbove i.succAbove := by
            ext r c; simp [M₀, M₁, inner_sub_right]
          simp [φ, hadd]
        rw [show |⟪b i, (L₁.adjugate - L₂.adjugate) (b j)⟫_ℝ| = |φ 1 - φ 0| by
          rw [sub_apply, inner_sub_right, inner_adjugate_orthonormalBasis b L₁ i j,
            inner_adjugate_orthonormalBasis b L₂ i j, Matrix.adjugate_fin_succ_eq_det_submatrix,
            Matrix.adjugate_fin_succ_eq_det_submatrix, ← mul_sub, abs_mul, abs_pow,
            abs_neg, abs_one, one_pow, one_mul, hφ1]; simp [φ, M₀]]
        have hderiv_bd : ∀ t ∈ Icc (0 : ℝ) 1,
            ‖∑ k : Fin (m' + 1), ((M₀ + t • M₁).updateCol k (fun r ↦ M₁ r k)).det‖ ≤
              ((m' + 1 : ℕ) : ℝ) * (‖L₁‖ + ‖L₂‖) ^ m' * ‖L₁ - L₂‖ := fun t ht ↦ by
          let At : E →L[ℝ] E := (1 - t) • L₂ + t • L₁
          have hMA : M₀ + t • M₁ =
              (Matrix.of fun r c ↦ ⟪b r, At (b c)⟫_ℝ).submatrix j.succAbove i.succAbove := by
            ext r c
            simp [M₀, M₁, At, inner_add_right, inner_sub_right, real_inner_smul_right]; ring
          have hAt_norm : ‖At‖ ≤ ‖L₁‖ + ‖L₂‖ := by
            calc ‖At‖ ≤ ‖(1 - t) • L₂‖ + ‖t • L₁‖ := norm_add_le _ _
              _ = (1 - t) * ‖L₂‖ + t * ‖L₁‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
                    Real.norm_of_nonneg ht.1]
              _ ≤ 1 * ‖L₂‖ + 1 * ‖L₁‖ := add_le_add
                  (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
              _ = ‖L₁‖ + ‖L₂‖ := by ring
          calc ‖∑ k : Fin (m' + 1), ((M₀ + t • M₁).updateCol k (fun r ↦ M₁ r k)).det‖
              ≤ ∑ k : Fin (m' + 1), |((M₀ + t • M₁).updateCol k (fun r ↦ M₁ r k)).det| := by
                simpa [Real.norm_eq_abs] using norm_sum_le Finset.univ
                  (fun k : Fin (m' + 1) ↦ ((M₀ + t • M₁).updateCol k (fun r ↦ M₁ r k)).det)
            _ ≤ ∑ _k : Fin (m' + 1), (‖L₁‖ + ‖L₂‖) ^ m' * ‖L₁ - L₂‖ := by
                refine Finset.sum_le_sum fun k _ ↦ ?_; rw [hMA]
                have hcol : |(((Matrix.of fun r c ↦ ⟪b r, At (b c)⟫_ℝ).submatrix
                    j.succAbove i.succAbove).updateCol k (fun r ↦ M₁ r k)).det| ≤
                    ‖At‖ ^ m' * ‖L₁ - L₂‖ := by
                  simpa [M₁] using abs_det_updateCol_le b At (L₁ - L₂) i j k
                exact hcol.trans (mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (norm_nonneg At) hAt_norm m') (norm_nonneg _))
            _ = ((m' + 1 : ℕ) : ℝ) * (‖L₁‖ + ‖L₂‖) ^ m' * ‖L₁ - L₂‖ := by simp; ring
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := φ) (f' := fun t ↦ ∑ k : Fin (m' + 1),
            ((M₀ + t • M₁).updateCol k (fun r ↦ M₁ r k)).det)
          (s := Icc (0 : ℝ) 1) (C := ((m' + 1 : ℕ) : ℝ) * (‖L₁‖ + ‖L₂‖) ^ m' * ‖L₁ - L₂‖)
          (fun t _ ↦ (hasDerivAt_det_add_smul M₀ M₁ t).hasDerivWithinAt)
          hderiv_bd (convex_Icc 0 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

end AdjugateDef

end ContinuousLinearMap

namespace Sobolev

section AdjugateSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Local integrability of the adjugate of a `W^{1,p}_loc` weak derivative:**
if `f ∈ W^{1,p}_loc(Ω; E)` with `(finrank ℝ E - 1 : ℝ≥0∞) ≤ p`, then
`x ↦ (weakFDeriv Ω f x).adjugate` belongs to `L^{p / (n - 1)}_loc(Ω)` and hence to `L^1_loc(Ω)`. -/
theorem memW1pLoc_adjugate_weakFDeriv_memLpLoc {p : ℝ≥0∞} {Ω : Opens E} {f : E → E}
    (hf : TauCeti.MemW1pLoc p Ω f volume) (hp : ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) ≤ p)
    {K : Set E} (hKΩ : K ⊆ (Ω : Set E)) (hK : IsCompact K) :
    MemLp (fun x ↦ (weakFDeriv Ω f x).adjugate) (p / ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞))
        (volume.restrict K) ∧
      MemLp (fun x ↦ (weakFDeriv Ω f x).adjugate) 1 (volume.restrict K) := by
  have hD := memW1pLoc_memLp_weakFDeriv_on_compact hf hKΩ hK
  have hmeas := ContinuousLinearMap.continuous_adjugate.comp_aestronglyMeasurable
    hD.aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hmem_div : MemLp (fun x ↦ (weakFDeriv Ω f x).adjugate)
      (p / ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞)) (volume.restrict K) := by
    by_cases hn : finrank ℝ E - 1 = 0
    · exact (memLp_top_of_bound hmeas (finrank ℝ E : ℝ) (Eventually.of_forall fun x ↦ by
        simpa [hn] using ContinuousLinearMap.opNorm_adjugate_le (weakFDeriv Ω f x))).mono_exponent
        le_top
    · set m : ℕ := finrank ℝ E - 1
      have hdom : MemLp (fun x ↦ (finrank ℝ E : ℝ) * ‖weakFDeriv Ω f x‖ ^ (m : ℝ))
          (p / (m : ℝ≥0∞)) (volume.restrict K) := by
        simpa [ENNReal.toReal_natCast] using
          (hD.norm_rpow_div (q := (m : ℝ≥0∞)) (Or.inr (Nat.cast_ne_zero.2 hn))
            (ENNReal.natCast_ne_top m)).const_mul (finrank ℝ E : ℝ)
      exact hdom.mono' hmeas (Eventually.of_forall fun x ↦ by
        simpa [m, Real.rpow_natCast] using
          ContinuousLinearMap.opNorm_adjugate_le (weakFDeriv Ω f x))
  refine ⟨hmem_div, ?_⟩
  by_cases hn : finrank ℝ E - 1 = 0
  · exact (memLp_top_of_bound hmeas (finrank ℝ E : ℝ) (Eventually.of_forall fun x ↦ by
      simpa [hn] using ContinuousLinearMap.opNorm_adjugate_le (weakFDeriv Ω f x))).mono_exponent
      le_top
  · exact hmem_div.mono_exponent (by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.2 hn))
        (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
      exact hp)

end AdjugateSobolev

/-! ### 3. Piola Identity, Cofactor Pullback Divergence, and Non-Symmetric Benchmark -/

section PiolaIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Piola divergence-free identity:** for every `C²` map `f : E → E` on an open set `Ω`, every
orthonormal basis `b` of `E`, every `x ∈ Ω`, and every index `ℓ`,
`∑ j, ∂_{b_j} ⟪b_j, (fderiv ℝ f y).adjugate (b_ℓ)⟫ = 0` at `x`. -/
theorem piola_divergence_zero {Ω : Set E} (hΩ : IsOpen Ω) {f : E → E} (hf : ContDiffOn ℝ 2 f Ω)
    (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) {x : E} (hx : x ∈ Ω)
    (ℓ : Fin (finrank ℝ E)) :
    ∑ j : Fin (finrank ℝ E),
      fderiv ℝ (fun y ↦ ⟪b j, (fderiv ℝ f y).adjugate (b ℓ)⟫_ℝ) x (b j) = 0 := by
  let n := finrank ℝ E
  have hf_at := hf.contDiffAt (hΩ.mem_nhds hx)
  have hfd_at : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  let A : E → Matrix (Fin n) (Fin n) ℝ := fun y ↦ Matrix.of fun r c ↦ ⟪b c, fderiv ℝ f y (b r)⟫_ℝ
  have hA : ∀ k l : Fin n, DifferentiableAt ℝ (fun y ↦ A y k l) x := fun k l ↦
    ((innerSL ℝ (b l)).comp (ContinuousLinearMap.apply ℝ E (b k))).differentiableAt.comp x hfd_at
  have hA_fd : ∀ r c : Fin n, ∀ v : E,
      fderiv ℝ (fun y ↦ A y r c) x v = ⟪b c, fderiv ℝ (fderiv ℝ f) x v (b r)⟫_ℝ := fun r c v ↦ by
    let L : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ (b c)).comp (ContinuousLinearMap.apply ℝ E (b r))
    have h := (L.hasFDerivAt.comp x hfd_at.hasFDerivAt).fderiv
    change fderiv ℝ (L ∘ fderiv ℝ f) x v = _; rw [h]; simp [L]
  have hcomm : ∀ j k l : Fin n, fderiv ℝ (fun y ↦ A y k l) x (b j) =
      fderiv ℝ (fun y ↦ A y j l) x (b k) := fun j k l ↦ by
    rw [hA_fd, hA_fd, (hf_at.isSymmSndFDerivAt (by simp)).eq]
  have hcol : ∀ j : Fin n,
      (fun y ↦ ⟪b j, (fderiv ℝ f y).adjugate (b ℓ)⟫_ℝ) = fun y ↦ (A y).adjugate ℓ j := by
    intro j; funext y
    rw [ContinuousLinearMap.inner_adjugate_orthonormalBasis b (fderiv ℝ f y) j ℓ]
    have hT : (Matrix.of fun r c ↦ ⟪b r, fderiv ℝ f y (b c)⟫_ℝ) = (A y).transpose := rfl
    rw [hT, ← Matrix.adjugate_transpose]; rfl
  simp_rw [hcol]
  exact Matrix.sum_fderiv_adjugate_eq_zero_of_comm A (fun j ↦ b j) x hA hcomm ℓ

/-- **Pointwise cofactor pullback divergence formula:** for `f : E → E` of class `C²` on open `Ω`
and `g : E → E` of class `C¹`, at every `x ∈ Ω`,
`div(adj(Df)(g ∘ f))(x) = (div g)(f x) * det(Df x)`. -/
theorem trace_fderiv_adjugate_comp {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → E}
    (hf : ContDiffOn ℝ 2 f Ω) (hg : ContDiff ℝ 1 g) {x : E} (hx : x ∈ Ω) :
    LinearMap.trace ℝ E
        (fderiv ℝ (fun y ↦ (fderiv ℝ f y).adjugate (g (f y))) x : E →ₗ[ℝ] E) =
      LinearMap.trace ℝ E (fderiv ℝ g (f x) : E →ₗ[ℝ] E) * (fderiv ℝ f x).det := by
  let b := stdOrthonormalBasis ℝ E; let n := finrank ℝ E
  have hf_at := hf.contDiffAt (hΩ.mem_nhds hx)
  have hf1_at := hf_at.differentiableAt (by norm_num)
  have hadj_at : DifferentiableAt ℝ (fun y ↦ (fderiv ℝ f y).adjugate) x :=
    ((ContinuousLinearMap.contDiff_adjugate (k := 1)).differentiable one_ne_zero _).comp x
      ((hf_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
  have hgf_at : DifferentiableAt ℝ (fun y ↦ g (f y)) x :=
    (hg.differentiable one_ne_zero (f x)).comp x hf1_at
  have hW_fd : ∀ j : Fin n,
      ⟪b j, fderiv ℝ (fun y ↦ (fderiv ℝ f y).adjugate (g (f y))) x (b j)⟫_ℝ =
        ∑ ℓ : Fin n, fderiv ℝ (fun y ↦ ⟪b j, (fderiv ℝ f y).adjugate (b ℓ)⟫_ℝ) x (b j) *
            ⟪b ℓ, g (f x)⟫_ℝ +
          ∑ ℓ : Fin n, ⟪b j, (fderiv ℝ f x).adjugate (b ℓ)⟫_ℝ *
            ⟪b ℓ, fderiv ℝ g (f x) (fderiv ℝ f x (b j))⟫_ℝ := fun j ↦ by
    have hLHS : ⟪b j, fderiv ℝ (fun y ↦ (fderiv ℝ f y).adjugate (g (f y))) x (b j)⟫_ℝ =
        fderiv ℝ (fun y ↦ ⟪b j, (fderiv ℝ f y).adjugate (g (f y))⟫_ℝ) x (b j) := by
      have h := ((innerSL ℝ (b j)).hasFDerivAt.comp x (hadj_at.clm_apply hgf_at).hasFDerivAt).fderiv
      change _ = fderiv ℝ ((innerSL ℝ (b j)) ∘ fun y ↦ (fderiv ℝ f y).adjugate (g (f y))) x (b j)
      rw [h]; simp
    have hcomp_j : (fun y ↦ ⟪b j, (fderiv ℝ f y).adjugate (g (f y))⟫_ℝ) =
        fun y ↦ ∑ ℓ : Fin n, ⟪b j, (fderiv ℝ f y).adjugate (b ℓ)⟫_ℝ * ⟪b ℓ, g (f y)⟫_ℝ := by
      funext y; conv_lhs => rw [← b.sum_repr' (g (f y)), map_sum, inner_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [map_smul, real_inner_smul_right, mul_comm]
    have hterm : ∀ ℓ : Fin n,
        HasFDerivAt (fun y ↦ ⟪b j, (fderiv ℝ f y).adjugate (b ℓ)⟫_ℝ * ⟪b ℓ, g (f y)⟫_ℝ)
          (⟪b j, (fderiv ℝ f x).adjugate (b ℓ)⟫_ℝ •
              ((innerSL ℝ (b ℓ)).comp ((fderiv ℝ g (f x)).comp (fderiv ℝ f x))) +
            ⟪b ℓ, g (f x)⟫_ℝ •
              fderiv ℝ (fun y ↦ ⟪b j, (fderiv ℝ f y).adjugate (b ℓ)⟫_ℝ) x) x := fun ℓ ↦
      ((((innerSL ℝ (b j)).comp (ContinuousLinearMap.apply ℝ E (b ℓ))).differentiableAt.comp x
        hadj_at).hasFDerivAt).mul ((innerSL ℝ (b ℓ)).hasFDerivAt.comp x
          ((hg.differentiable one_ne_zero (f x)).hasFDerivAt.comp x hf1_at.hasFDerivAt))
    have hprod_sum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun ℓ _ ↦ hterm ℓ
    rw [hLHS, hcomp_j, hprod_sum.fderiv, sum_apply]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, Finset.sum_add_distrib]
    rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ mul_comm _ _
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe]; simp_rw [hW_fd, Finset.sum_add_distrib]
  have hpiola : ∑ j : Fin n, ∑ ℓ : Fin n,
      fderiv ℝ (fun y ↦ ⟪b j, (fderiv ℝ f y).adjugate (b ℓ)⟫_ℝ) x (b j) * ⟪b ℓ, g (f x)⟫_ℝ = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    rw [← Finset.sum_mul, piola_divergence_zero hΩ hf b hx ℓ, zero_mul]
  rw [hpiola, zero_add, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [show ∑ j : Fin n, ⟪b j, (fderiv ℝ f x).adjugate (b ℓ)⟫_ℝ *
        ⟪b ℓ, fderiv ℝ g (f x) (fderiv ℝ f x (b j))⟫_ℝ =
      ⟪b ℓ, fderiv ℝ g (f x) (fderiv ℝ f x ((fderiv ℝ f x).adjugate (b ℓ)))⟫_ℝ by
    conv_rhs => rw [← b.sum_repr' ((fderiv ℝ f x).adjugate (b ℓ)), map_sum, map_sum, inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, real_inner_smul_right]]
  change ⟪b ℓ, fderiv ℝ g (f x) (((fderiv ℝ f x).comp (fderiv ℝ f x).adjugate) (b ℓ))⟫_ℝ = _
  simp [ContinuousLinearMap.comp_adjugate_self, real_inner_smul_right, mul_comm]

end PiolaIdentity

section BallAndWeakPiola

attribute [local irreducible] ContinuousLinearMap.adjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma tendsto_setIntegral_of_tendstoUniformlyOn {μ : Measure E} {s K : Set E}
    (hsK : s ⊆ K) (hK : IsCompact K) (hs_m : MeasurableSet s) (hs_fin : μ s ≠ ∞)
    {F : ℕ → E → ℝ} {G : E → ℝ} (hF : ∀ k, ContinuousOn (F k) K) (hG : ContinuousOn G K)
    (hlim : TendstoUniformlyOn F G atTop s) :
    Tendsto (fun k ↦ ∫ x in s, F k x ∂μ) atTop (𝓝 (∫ x in s, G x ∂μ)) :=
  tendsto_integral_of_L1 G ((hG.mono hsK).aestronglyMeasurable hs_m)
    (Eventually.of_forall fun k ↦ by
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF k).norm
      have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs_fin.lt_top⟩
      exact (memLp_top_of_bound (((hF k).mono hsK).aestronglyMeasurable hs_m) M
        ((ae_restrict_mem hs_m).mono fun x hx ↦ by simpa using hM x (hsK hx))).integrable le_top)
    (hlim.tendsto_setLIntegral_enorm_sub (μ := μ) hs_fin)

private lemma tendsto_setIntegral_sphere_of_tendstoUniformlyOn (h1 : 1 ≤ finrank ℝ E)
    (c : E) {R : ℝ} (hR : 0 < R) (hK : IsCompact (closedBall c R))
    {F : ℕ → E → ℝ} {G : E → ℝ}
    (hF : ∀ k, ContinuousOn (F k) (closedBall c R)) (hG : ContinuousOn G (closedBall c R))
    (hlim : TendstoUniformlyOn F G atTop (sphere c R)) :
    Tendsto (fun k ↦ ∫ y in sphere c R, F k y ∂μHE[finrank ℝ E - 1])
      atTop (𝓝 (∫ y in sphere c R, G y ∂μHE[finrank ℝ E - 1])) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have hm_sph_lt : μHE[finrank ℝ E - 1] (sphere c R) ≠ ∞ := by
    rw [TauCeti.euclideanHausdorffMeasure_sphere c hR]
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)
      (by simp)).ne
  exact tendsto_setIntegral_of_tendstoUniformlyOn sphere_subset_closedBall hK
    isClosed_sphere.measurableSet hm_sph_lt hF hG hlim

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_trace_fderiv_mul_det {g : E → E} (hg : ContDiff ℝ 1 g) :
    Continuous (fun p : E × (E × (E →L[ℝ] E)) ↦
      LinearMap.trace ℝ E (fderiv ℝ g p.2.1 : E →ₗ[ℝ] E) * p.2.2.det) := by
  have htr : Continuous (fun y : E ↦ LinearMap.trace ℝ E (fderiv ℝ g y : E →ₗ[ℝ] E)) := by
    let b := stdOrthonormalBasis ℝ E
    simp_rw [fun y ↦ LinearMap.trace_eq_sum_inner (fderiv ℝ g y : E →ₗ[ℝ] E) b]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.inner ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  exact (htr.comp (continuous_fst.comp continuous_snd)).mul
    ((ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp
      (continuous_snd.comp continuous_snd))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_inner_adjugate_radial (c : E) (R : ℝ) {g : E → E} (hg : ContDiff ℝ 1 g) :
    Continuous (fun p : E × (E × (E →L[ℝ] E)) ↦
      ⟪p.2.2.adjugate (g p.2.1), R⁻¹ • (p.1 - c)⟫_ℝ) :=
  ((ContinuousLinearMap.continuous_adjugate.comp (continuous_snd.comp continuous_snd)).clm_apply
    (hg.continuous.comp (continuous_fst.comp continuous_snd))).inner
    (continuous_const.smul (continuous_fst.sub continuous_const))

private lemma setIntegral_sphere_adjugate_eq_ball_det_of_contDiff2 (h1 : 1 ≤ finrank ℝ E)
    (c : E) {R : ℝ} (hR : 0 < R) {φ g : E → E} (hφ : ContDiff ℝ (2 : ℕ∞) φ) (hg : ContDiff ℝ 1 g) :
    ∫ y in sphere c R, ⟪(fderiv ℝ φ y).adjugate (g (φ y)), R⁻¹ • (y - c)⟫_ℝ ∂μHE[finrank ℝ E - 1] =
      ∫ x in ball c R,
        LinearMap.trace ℝ E (fderiv ℝ g (φ x) : E →ₗ[ℝ] E) * (fderiv ℝ φ x).det := by
  have hW_cd : ContDiff ℝ 1 (fun x ↦ (fderiv ℝ φ x).adjugate (g (φ x))) :=
    ((ContinuousLinearMap.contDiff_adjugate (k := 1)).comp
      (hφ.fderiv_right (by norm_num))).clm_apply (hg.comp (hφ.of_le (by simp)))
  rw [← setIntegral_ball_trace_fderiv_eq_sphere h1 c hR hW_cd]
  exact setIntegral_congr_fun measurableSet_ball fun x _ ↦
    trace_fderiv_adjugate_comp isOpen_univ hφ.contDiffOn hg (mem_univ x)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma tendstoUniformlyOn_comp_of_isCompact {α Y : Type*} [PseudoMetricSpace Y]
    {s : Set α} {S : Set Y} (hS : IsCompact S) {u : ℕ → α → Y} {v : α → Y}
    (hv_S : ∀ x ∈ s, v x ∈ S) (hu_S : ∀ᶠ k in atTop, ∀ x ∈ s, u k x ∈ S)
    (hlim : TendstoUniformlyOn u v atTop s) {Φ : Y → ℝ} (hΦ : Continuous Φ) :
    TendstoUniformlyOn (fun k x ↦ Φ (u k x)) (fun x ↦ Φ (v x)) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨δ', hδ', hΦδ⟩ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous hΦ.continuousOn) ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim δ' hδ', hu_S] with k hk hkm x hx
  exact hΦδ _ (hv_S x hx) _ (hkm x hx) (hk x hx)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_tendstoUniformlyOn_triple (c : E) {R : ℝ} {U : Set E} (hU : IsOpen U)
    (hballU : closedBall c R ⊆ U) {f : E → E} (hf : ContDiffOn ℝ 1 f U) :
    ∃ (fk : ℕ → E → E) (S : Set (E × (E × (E →L[ℝ] E)))),
      (∀ k, ContDiff ℝ (2 : ℕ∞) (fk k)) ∧
      IsCompact S ∧
      (∀ x ∈ closedBall c R, (x, (f x, fderiv ℝ f x)) ∈ S) ∧
      (∀ᶠ k in atTop, ∀ x ∈ closedBall c R, (x, (fk k x, fderiv ℝ (fk k) x)) ∈ S) ∧
      TendstoUniformlyOn (fun k x ↦ (x, (fk k x, fderiv ℝ (fk k) x)))
        (fun x ↦ (x, (f x, fderiv ℝ f x))) atTop (closedBall c R) := by
  have hK := isCompact_closedBall c R
  obtain ⟨fk, L, -, -, hfk_cd, hlim⟩ :=
    hf.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv hU hK hballU
  have hfk_unif : TendstoUniformlyOn fk f atTop (closedBall c R) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ (Metric.tendstoUniformlyOn_iff.1 (hlim 0 (by simp))
      ε hε).mono fun k hk x hx ↦ by
      rw [dist_eq_norm,
        show f x - fk k x = (iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 (fk k) x) 0 by
          simp [iteratedFDeriv_zero_eq_comp]]
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans_lt
        (by simpa [dist_eq_norm] using hk x hx)
  have hDFk_unif : TendstoUniformlyOn (fun k ↦ fderiv ℝ (fk k)) (fderiv ℝ f) atTop
      (closedBall c R) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ (Metric.tendstoUniformlyOn_iff.1 (hlim 1 (by simp))
      ε hε).mono fun k hk x hx ↦ by
      have hnorm : ‖fderiv ℝ f x - fderiv ℝ (fk k) x‖ =
          ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 (fk k) x‖ := by
        rw [← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin1 ℝ E E).symm]
        congr 1; ext m; simp [iteratedFDeriv_one_apply]
      simpa [dist_eq_norm, hnorm] using hk x hx
  have hpair_unif : TendstoUniformlyOn (fun k x ↦ (x, (fk k x, fderiv ℝ (fk k) x)))
      (fun x ↦ (x, (f x, fderiv ℝ f x))) atTop (closedBall c R) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hfk_unif ε hε,
      Metric.tendstoUniformlyOn_iff.1 hDFk_unif ε hε] with k hk1 hk2 x hx
    rw [Prod.dist_eq, max_lt_iff]; refine ⟨by simpa using hε, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨hk1 x hx, hk2 x hx⟩
  have hDF_c : ContinuousOn (fderiv ℝ f) (closedBall c R) :=
    (hf.continuousOn_fderivWithin hU.uniqueDiffOn (by simp) |>.mono hballU).congr fun x hx ↦
      (fderivWithin_of_isOpen hU (hballU hx)).symm
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hballU).norm
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hDF_c.norm
  let S : Set (E × (E × (E →L[ℝ] E))) := closedBall c R ×ˢ
    (closedBall (0 : E) (max M₁ 0 + 1) ×ˢ closedBall (0 : E →L[ℝ] E) (max M₂ 0 + 1))
  refine ⟨fk, S, fun k ↦ (hfk_cd k).1.of_le (by simp),
    hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)),
    fun x hx ↦ ⟨hx, mem_closedBall_zero_iff.2 ((by simpa using hM₁ x hx : ‖f x‖ ≤ M₁).trans
      (by linarith [le_max_left M₁ 0])), mem_closedBall_zero_iff.2
      ((by simpa using hM₂ x hx : ‖fderiv ℝ f x‖ ≤ M₂).trans (by linarith [le_max_left M₂ 0]))⟩,
    ?_, hpair_unif⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hfk_unif 1 one_pos,
    Metric.tendstoUniformlyOn_iff.1 hDFk_unif 1 one_pos] with k hk1 hk2 x hx
  refine ⟨hx, mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
  · have hfx := (by simpa using hM₁ x hx : ‖f x‖ ≤ M₁).trans (le_max_left M₁ 0)
    linarith [norm_sub_norm_le (fk k x) (f x),
      show ‖fk k x - f x‖ < 1 by simpa [dist_eq_norm, norm_sub_rev] using hk1 x hx]
  · have hDfx := (by simpa using hM₂ x hx : ‖fderiv ℝ f x‖ ≤ M₂).trans (le_max_left M₂ 0)
    linarith [norm_sub_norm_le (fderiv ℝ (fk k) x) (fderiv ℝ f x),
      show ‖fderiv ℝ (fk k) x - fderiv ℝ f x‖ < 1 by
        simpa [dist_eq_norm, norm_sub_rev] using hk2 x hx]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuousOn_triple_of_contDiffOn (c : E) {R : ℝ} {U : Set E} (hU : IsOpen U)
    (hballU : closedBall c R ⊆ U) {f : E → E} (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (fun x ↦ (x, (f x, fderiv ℝ f x))) (closedBall c R) :=
  continuousOn_id.prodMk ((hf.continuousOn.mono hballU).prodMk
    ((hf.continuousOn_fderivWithin hU.uniqueDiffOn (by simp) |>.mono hballU).congr fun x hx ↦
      (fderivWithin_of_isOpen hU (hballU hx)).symm))

/-- **Ball boundary Gauss–Green cofactor pullback formula:** for `1 ≤ finrank ℝ E`, `c : E`,
`0 < R`, `f : E → E` of class `C¹` on an open neighborhood `U` of `closedBall c R`, and
`g : E → E` of class `C¹` on `E`,
`∫_{sphere c R} ⟪(Df y).adjugate (g (f y)), R⁻¹ • (y - c)⟫ dμHE =`
`∫_{ball c R} tr(Dg (f x)) * det(Df x)`. -/
theorem setIntegral_sphere_adjugate_eq_ball_det (h1 : 1 ≤ finrank ℝ E) (c : E) {R : ℝ} (hR : 0 < R)
    {U : Set E} (hU : IsOpen U) (hballU : closedBall c R ⊆ U) {f g : E → E}
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiff ℝ 1 g) :
    ∫ y in sphere c R, ⟪(fderiv ℝ f y).adjugate (g (f y)), R⁻¹ • (y - c)⟫_ℝ ∂μHE[finrank ℝ E - 1] =
      ∫ x in ball c R,
        LinearMap.trace ℝ E (fderiv ℝ g (f x) : E →ₗ[ℝ] E) * (fderiv ℝ f x).det := by
  obtain ⟨fk, S, hfk2, hS, hv_S, hmem_S, hpair_unif⟩ :=
    exists_tendstoUniformlyOn_triple c hU hballU hf
  have hK := isCompact_closedBall c R
  have hf_on_c := continuousOn_triple_of_contDiffOn c hU hballU hf
  have hΦb_cont := continuous_trace_fderiv_mul_det hg
  have hΦs_cont := continuous_inner_adjugate_radial c R hg
  have hfk_on_c : ∀ k, ContinuousOn (fun x ↦ (x, (fk k x, fderiv ℝ (fk k) x))) (closedBall c R) :=
    fun k ↦ continuousOn_triple_of_contDiffOn c isOpen_univ (subset_univ _)
      ((hfk2 k).of_le (by simp)).contDiffOn
  have hRHS_lim : Tendsto (fun k ↦ ∫ x in ball c R,
        LinearMap.trace ℝ E (fderiv ℝ g (fk k x) : E →ₗ[ℝ] E) * (fderiv ℝ (fk k) x).det)
      atTop (𝓝 (∫ x in ball c R,
        LinearMap.trace ℝ E (fderiv ℝ g (f x) : E →ₗ[ℝ] E) * (fderiv ℝ f x).det)) :=
    tendsto_setIntegral_of_tendstoUniformlyOn ball_subset_closedBall hK measurableSet_ball
      measure_ball_lt_top.ne (fun k ↦ hΦb_cont.comp_continuousOn (hfk_on_c k))
      (hΦb_cont.comp_continuousOn hf_on_c)
      (tendstoUniformlyOn_comp_of_isCompact hS
        (fun x hx ↦ hv_S x (ball_subset_closedBall hx))
        (hmem_S.mono fun k hk x hx ↦ hk x (ball_subset_closedBall hx))
        (hpair_unif.mono ball_subset_closedBall) hΦb_cont)
  have hLHS_lim : Tendsto (fun k ↦ ∫ y in sphere c R,
        ⟪(fderiv ℝ (fk k) y).adjugate (g (fk k y)), R⁻¹ • (y - c)⟫_ℝ ∂μHE[finrank ℝ E - 1])
      atTop (𝓝 (∫ y in sphere c R,
        ⟪(fderiv ℝ f y).adjugate (g (f y)), R⁻¹ • (y - c)⟫_ℝ ∂μHE[finrank ℝ E - 1])) :=
    tendsto_setIntegral_sphere_of_tendstoUniformlyOn h1 c hR hK
      (fun k ↦ hΦs_cont.comp_continuousOn (hfk_on_c k))
      (hΦs_cont.comp_continuousOn hf_on_c)
      (tendstoUniformlyOn_comp_of_isCompact hS
        (fun x hx ↦ hv_S x (sphere_subset_closedBall hx))
        (hmem_S.mono fun k hk x hx ↦ hk x (sphere_subset_closedBall hx))
        (hpair_unif.mono sphere_subset_closedBall) hΦs_cont)
  exact tendsto_nhds_unique hLHS_lim
    (hRHS_lim.congr fun k ↦ (setIntegral_sphere_adjugate_eq_ball_det_of_contDiff2 h1 c hR
      (hfk2 k) hg).symm)

end BallAndWeakPiola

end Sobolev
