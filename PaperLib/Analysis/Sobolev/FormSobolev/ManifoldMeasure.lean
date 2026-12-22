module

public import PaperLib.Analysis.Sobolev.FormSobolev.Pointwise
public import PaperLib.Geometry.Manifold.L2Forms
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Support
import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Borel Trivialization, `ManifoldFormLp`, and Top-Form Integrability

This module provides the Borel orthonormal trivialization of exterior powers on a Lindelöf
continuous Riemannian manifold `(M, g)`:

* `FormSobolev.roughFormCast`: degree transport for `RoughForm` across degree equalities.
* `FormSobolev.borelFrameEquiv` and `FormSobolev.RoughForm.toModelExterior`: pointwise isometric
  identification between `TangentSpace I x` and the model space `E`.
* `FormSobolev.ManifoldFormLp`: `Lp ↥(⋀[ℝ]^k E) p (riemannianVolume I M)` with isometric
  conversions `FormSobolev.ManifoldFormLp.toRoughForm` and
  `FormSobolev.ManifoldFormLp.ofRoughForm`, and the `L^2` inner product formula
  `FormSobolev.ManifoldFormLp.inner_eq_integral`.
* `FormSobolev.IsLocallyIntegrableForm`: local integrability of rough forms against
  `TauCeti.riemannianVolume`, proved for continuous forms in
  `FormSobolev.IsLocallyIntegrableForm.of_isSmoothForm`, together with top-form integrability of
  wedges against compactly supported continuous forms.

## References

* Vladimir Gol'dshtein, Yaroslav Kopylov, Roman Panenko, *Some Poincaré--Sobolev inequalities
  for differential forms*, arXiv:2507.05851 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bundle ContinuousLinearMap Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Manifold NNReal Topology

namespace FormSobolev

section ManifoldMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- Transport the degree of a `RoughForm` across an equality of degrees. -/
def roughFormCast {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {j k : ℕ} (h : j = k) (φ : RoughForm I M F j) : RoughForm I M F k :=
  fun x ↦ AlternatingMap.toContinuousAlternatingMap
    ((φ x).toAlternatingMap.domDomCongr (finCongr h))

@[simp]
theorem roughFormCast_rfl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {k : ℕ} (φ : RoughForm I M F k) :
    roughFormCast I rfl φ = φ := by
  funext x
  ext v
  simp [roughFormCast]

@[simp]
theorem roughFormCast_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {j k : ℕ} (h : j = k) (φ : RoughForm I M F j) (x : M) (v : Fin k → TangentSpace I x) :
    roughFormCast I h φ x v = φ x (v ∘ Fin.cast h) := by
  subst h
  simp

lemma orientation_reindex_trans (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (o : Manifold.Orientation I M (Fin a)) :
    (o.reindex (finCongr h1)).reindex (finCongr h2) = o.reindex (finCongr (h1.trans h2)) := by
  subst h1 h2
  induction o using Manifold.Orientation.inductionOn with | _ l =>
    rw [Manifold.Orientation.reindex_mk, Manifold.Orientation.reindex_mk]
    congr 1
    ext α x
    · have hrefl : finCongr (rfl : a = a) = Equiv.refl (Fin a) := by ext; rfl
      simp only [Manifold.OrientationLift.reindex_modelOrientation, hrefl,
        _root_.Orientation.reindex_refl]
      rfl
    · simp

lemma integralTopForm_reindex_cast (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {j k : ℕ} (h : j = k)
    (o : Manifold.Orientation I M (Fin j)) (φ : RoughForm I M ℝ j) :
    integralTopForm (o.reindex (finCongr h)) (roughFormCast I h φ) = integralTopForm o φ := by
  subst h
  induction o using Manifold.Orientation.inductionOn with | _ l =>
    have hmk : l.reindex (finCongr rfl) = l := by
      ext α x
      · have hrefl : finCongr (rfl : j = j) = Equiv.refl (Fin j) := by ext; rfl
        simp only [Manifold.OrientationLift.reindex_modelOrientation, hrefl,
          _root_.Orientation.reindex_refl]
        rfl
      · simp
    rw [Manifold.Orientation.reindex_mk, hmk, roughFormCast_rfl]

lemma integrableTopForm_cast (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {j k : ℕ} (h : j = k)
    {φ : RoughForm I M ℝ j} (hφ : IntegrableTopForm φ) :
    IntegrableTopForm (roughFormCast I h φ) := by
  subst h
  simpa using hφ

lemma tsupport_roughForm_cast {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {j k : ℕ} (h : j = k) (φ : RoughForm I M F j) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (roughFormCast I h φ) =
      _root_.tsupport (α := E [⋀^Fin j]→L[ℝ] F) φ := by
  subst h
  simp

omit [FiniteDimensional ℝ E] in
lemma tsupport_wedge_subset_right_roughForm (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {j l : ℕ}
    (α : RoughForm I M ℝ j) (β : RoughForm I M ℝ l) :
    _root_.tsupport (α := E [⋀^Fin (j + l)]→L[ℝ] ℝ) (RoughForm.wedge α β) ⊆
      _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) β := by
  refine closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ hx ?_)
    (_root_.isClosed_tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) β)
  have h0' : β x = (0 : ℝ) • β x := by rw [zero_smul]; exact h0
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', h0',
    ContinuousAlternatingMap.pairedWedge_smul_right, zero_smul]
  rfl

omit [FiniteDimensional ℝ E] in
private lemma roughForm_inChartAt_extChartAt {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {k : ℕ} (φ : RoughForm I M ℝ k) (x₀ : M)
    {x : M} (hx : x ∈ (extChartAt I x₀).source) (v : Fin k → E) :
    φ.inChartAt x₀ (extChartAt I x₀ x) v =
      φ x (fun i ↦ (trivializationAt E (TangentSpace I) x₀).symmL ℝ x (v i)) := by
  have hz : extChartAt I x₀ x ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hx
  rw [φ.inChartAt_eq_trivializationAt x₀ hz, (extChartAt I x₀).left_inv hx,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  simp [ContinuousAlternatingMap.inCoordinates]
  rfl

section BorelTrivialization

variable (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Pointwise linear isometry equivalence `E ≃ₗᵢ[ℝ] TangentSpace I x` induced by the global
Borel orthonormal frame `TauCeti.Manifold.borelOrthonormalFrame` and `stdOrthonormalBasis ℝ E`. -/
def borelFrameEquiv (x : M) : E ≃ₗᵢ[ℝ] TangentSpace I x :=
  (stdOrthonormalBasis ℝ E).repr.trans (TauCeti.Manifold.borelOrthonormalFrame I M x).repr.symm

@[simp]
theorem borelFrameEquiv_stdOrthonormalBasis (x : M) (i : Fin (Module.finrank ℝ E)) :
    borelFrameEquiv I M x (stdOrthonormalBasis ℝ E i) =
      TauCeti.Manifold.borelOrthonormalFrame I M x i := by
  simp [borelFrameEquiv]

variable {I M}

/-- Pull a rough `k`-form on `M` back to the model exterior power `⋀[ℝ]^k E` via the global
Borel orthonormal frame. -/
def RoughForm.toModelExterior {k : ℕ} (α : RoughForm I M ℝ k) (x : M) : ⋀[ℝ]^k E :=
  exteriorPower.map k (borelFrameEquiv I M x).symm.toLinearIsometry.toLinearMap
    ((alternatingFormEquiv (TangentSpace I x) k).symm (α x))

@[simp]
theorem RoughForm.toRoughForm_toModelExterior {k : ℕ} (α : RoughForm I M ℝ k) (x : M) :
    alternatingFormEquiv (TangentSpace I x) k
      (exteriorPower.map k (borelFrameEquiv I M x).toLinearIsometry.toLinearMap
        (RoughForm.toModelExterior α x)) = α x := by
  simp only [RoughForm.toModelExterior, ← LinearMap.comp_apply, ← exteriorPower.map_comp]
  have hid : (borelFrameEquiv I M x).toLinearIsometry.toLinearMap.comp
      (borelFrameEquiv I M x).symm.toLinearIsometry.toLinearMap = LinearMap.id := by
    ext v; simp
  rw [hid, exteriorPower.map_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply]

theorem RoughForm.toModelExterior_congr {k : ℕ} {φ ψ : RoughForm I M ℝ k} {x : M}
    (h : φ x = ψ x) : RoughForm.toModelExterior φ x = RoughForm.toModelExterior ψ x := by
  simp only [RoughForm.toModelExterior, h]

@[simp]
theorem RoughForm.norm_toModelExterior {k : ℕ} (α : RoughForm I M ℝ k) (x : M) :
    ‖RoughForm.toModelExterior α x‖ = alternatingFormNorm k (α x) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (alternatingFormNorm_nonneg k (α x)),
    ← real_inner_self_eq_norm_sq, alternatingFormNorm_sq_eq_alternatingFormInner,
    alternatingFormInner_apply]
  exact exteriorPower.inner_map_map (borelFrameEquiv I M x).symm.toLinearIsometry _ _

private lemma toModelExterior_eq_sum {k : ℕ} (α : RoughForm I M ℝ k) (x : M) :
    RoughForm.toModelExterior α x =
      ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) k,
        α x (TauCeti.Manifold.borelOrthonormalFrame I M x ∘
          Set.powersetCard.ofFinEmbEquiv.symm s) •
        ((stdOrthonormalBasis ℝ E).exteriorPower k s) := by
  let B := (stdOrthonormalBasis ℝ E).exteriorPower k
  conv_lhs => rw [← B.sum_repr' (RoughForm.toModelExterior α x)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have hmap : exteriorPower.map k (borelFrameEquiv I M x).toLinearIsometry.toLinearMap (B s) =
      exteriorPower.ιMulti ℝ k (TauCeti.Manifold.borelOrthonormalFrame I M x ∘
        Set.powersetCard.ofFinEmbEquiv.symm s) := by
    rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
    congr 1
    funext i
    simp [OrthonormalBasis.coe_toBasis]
  calc ⟪B s, RoughForm.toModelExterior α x⟫_ℝ
      = ⟪exteriorPower.map k (borelFrameEquiv I M x).toLinearIsometry.toLinearMap (B s),
          exteriorPower.map k (borelFrameEquiv I M x).toLinearIsometry.toLinearMap
            (RoughForm.toModelExterior α x)⟫_ℝ :=
        (exteriorPower.inner_map_map (borelFrameEquiv I M x).toLinearIsometry _ _).symm
    _ = ⟪(alternatingFormEquiv (TangentSpace I x) k).symm (α x),
          exteriorPower.ιMulti ℝ k (TauCeti.Manifold.borelOrthonormalFrame I M x ∘
            Set.powersetCard.ofFinEmbEquiv.symm s)⟫_ℝ := by
        rw [hmap, real_inner_comm, ← RoughForm.toRoughForm_toModelExterior α x,
          LinearEquiv.symm_apply_apply]
    _ = α x (TauCeti.Manifold.borelOrthonormalFrame I M x ∘
          Set.powersetCard.ofFinEmbEquiv.symm s) :=
        inner_alternatingFormEquiv_symm_ιMulti _ _

end BorelTrivialization

variable (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The Banach space `L^p(M; Λ^k T*M)` of `p`-integrable differential `k`-forms on a Lindelöf
continuous Riemannian manifold `(M, g)`, trivialized via `TauCeti.Manifold.borelOrthonormalFrame`
as `Lp ↥(⋀[ℝ]^k E) p (riemannianVolume I M)`. -/
abbrev ManifoldFormLp (k : ℕ) (p : ℝ≥0∞) : Type _ :=
  Lp ↥(⋀[ℝ]^k E) p (riemannianVolume I M)

variable {I M}

/-- Convert an element `ω : ManifoldFormLp I M k p` to a `RoughForm I M ℝ k` via the global
Borel orthonormal frame. -/
def ManifoldFormLp.toRoughForm {k : ℕ} {p : ℝ≥0∞} (ω : ManifoldFormLp I M k p) :
    RoughForm I M ℝ k :=
  fun x ↦ alternatingFormEquiv (TangentSpace I x) k
    (exteriorPower.map k (borelFrameEquiv I M x).toLinearIsometry.toLinearMap (ω x))

theorem ManifoldFormLp.toRoughForm_apply {k : ℕ} {p : ℝ≥0∞} (ω : ManifoldFormLp I M k p)
    (x : M) :
    ManifoldFormLp.toRoughForm ω x = alternatingFormEquiv (TangentSpace I x) k
      (exteriorPower.map k (borelFrameEquiv I M x).toLinearIsometry.toLinearMap (ω x)) :=
  rfl

@[simp]
theorem ManifoldFormLp.toModelExterior_toRoughForm {k : ℕ} {p : ℝ≥0∞}
    (ω : ManifoldFormLp I M k p) (x : M) :
    RoughForm.toModelExterior (ManifoldFormLp.toRoughForm ω) x = ω x := by
  simp only [RoughForm.toModelExterior, ManifoldFormLp.toRoughForm_apply,
    LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← exteriorPower.map_comp]
  have hid : (borelFrameEquiv I M x).symm.toLinearIsometry.toLinearMap.comp
      (borelFrameEquiv I M x).toLinearIsometry.toLinearMap = LinearMap.id := by
    ext v; simp
  rw [hid, exteriorPower.map_id, LinearMap.id_apply]

/-- The intrinsic Riemannian pointwise norm of `ManifoldFormLp.toRoughForm ω x` equals `‖ω x‖`
at every `x : M`. -/
@[simp]
theorem ManifoldFormLp.alternatingFormNorm_toRoughForm {k : ℕ} {p : ℝ≥0∞}
    (ω : ManifoldFormLp I M k p) (x : M) :
    alternatingFormNorm k (ManifoldFormLp.toRoughForm ω x) = ‖ω x‖ := by
  rw [← RoughForm.norm_toModelExterior (ManifoldFormLp.toRoughForm ω) x,
    ManifoldFormLp.toModelExterior_toRoughForm ω x]

/-- The intrinsic pointwise inner product of `ManifoldFormLp.toRoughForm ω₁ x` and
`ManifoldFormLp.toRoughForm ω₂ x` equals `⟪ω₁ x, ω₂ x⟫_ℝ` at every `x : M`. -/
theorem ManifoldFormLp.alternatingFormInner_toRoughForm {k : ℕ} {p : ℝ≥0∞}
    (ω₁ ω₂ : ManifoldFormLp I M k p) (x : M) :
    alternatingFormInner (TangentSpace I x) k
        (ManifoldFormLp.toRoughForm ω₁ x) (ManifoldFormLp.toRoughForm ω₂ x) =
      ⟪ω₁ x, ω₂ x⟫_ℝ := by
  simp only [ManifoldFormLp.toRoughForm_apply, alternatingFormInner_alternatingFormEquiv]
  exact exteriorPower.inner_map_map (borelFrameEquiv I M x).toLinearIsometry (ω₁ x) (ω₂ x)

/-- On `ManifoldFormLp I M k 2`, the `L^2` inner product equals the integral of the intrinsic
pointwise Riemannian inner product of `k`-forms. -/
theorem ManifoldFormLp.inner_eq_integral {k : ℕ} (ω₁ ω₂ : ManifoldFormLp I M k 2) :
    ⟪ω₁, ω₂⟫_ℝ =
      ∫ x, alternatingFormInner (TangentSpace I x) k
        (ManifoldFormLp.toRoughForm ω₁ x) (ManifoldFormLp.toRoughForm ω₂ x)
        ∂riemannianVolume I M := by
  rw [L2.inner_def]
  exact integral_congr_ae
    (ae_of_all _ fun x ↦ (ManifoldFormLp.alternatingFormInner_toRoughForm ω₁ ω₂ x).symm)

/-- Convert a rough `k`-form `α` whose Borel-frame pullback lies in `L^p(riemannianVolume I M)`
into an element of `ManifoldFormLp I M k p`. -/
def ManifoldFormLp.ofRoughForm {k : ℕ} {p : ℝ≥0∞} (α : RoughForm I M ℝ k)
    (hα : MemLp (fun x ↦ RoughForm.toModelExterior α x) p (riemannianVolume I M)) :
    ManifoldFormLp I M k p :=
  hα.toLp _

theorem ManifoldFormLp.toRoughForm_ofRoughForm_ae {k : ℕ} {p : ℝ≥0∞}
    (α : RoughForm I M ℝ k)
    (hα : MemLp (fun x ↦ RoughForm.toModelExterior α x) p (riemannianVolume I M)) :
    ∀ᵐ x ∂riemannianVolume I M,
      ManifoldFormLp.toRoughForm (ManifoldFormLp.ofRoughForm α hα) x = α x := by
  filter_upwards [hα.coeFn_toLp] with x hx
  rw [ManifoldFormLp.toRoughForm_apply, ManifoldFormLp.ofRoughForm, hx,
    RoughForm.toRoughForm_toModelExterior α x]

variable (I) in
/-- A rough `k`-form `ω` on `M` is locally integrable if its Borel-frame pullback
`x ↦ RoughForm.toModelExterior ω x` is locally integrable with respect to `riemannianVolume I M`. -/
def IsLocallyIntegrableForm {k : ℕ} (ω : RoughForm I M ℝ k) : Prop :=
  LocallyIntegrable (fun x ↦ RoughForm.toModelExterior ω x) (riemannianVolume I M)

theorem isLocallyIntegrableForm_def {k : ℕ} (ω : RoughForm I M ℝ k) :
    IsLocallyIntegrableForm I ω ↔
      LocallyIntegrable (fun x ↦ RoughForm.toModelExterior ω x) (riemannianVolume I M) :=
  Iff.rfl

theorem IsLocallyIntegrableForm.congr_ae {k : ℕ} {ω ω' : RoughForm I M ℝ k}
    (h : IsLocallyIntegrableForm I ω) (hω : ∀ᵐ x ∂riemannianVolume I M, ω x = ω' x) :
    IsLocallyIntegrableForm I ω' :=
  h.congr (hω.mono fun x hx ↦ by simp [RoughForm.toModelExterior, hx])

theorem isLocallyIntegrableForm_zero (k : ℕ) :
    IsLocallyIntegrableForm I (0 : RoughForm I M ℝ k) := by
  have h0 : (fun x : M ↦ RoughForm.toModelExterior (0 : RoughForm I M ℝ k) x) = 0 := by
    ext1 x; simp [RoughForm.toModelExterior]
  rw [IsLocallyIntegrableForm, h0]
  exact locallyIntegrable_zero

theorem IsLocallyIntegrableForm.add {k : ℕ} {ω₁ ω₂ : RoughForm I M ℝ k}
    (h₁ : IsLocallyIntegrableForm I ω₁) (h₂ : IsLocallyIntegrableForm I ω₂) :
    IsLocallyIntegrableForm I (ω₁ + ω₂) := by
  have hadd : (fun x : M ↦ RoughForm.toModelExterior (ω₁ + ω₂) x) =
      (fun x ↦ RoughForm.toModelExterior ω₁ x) + (fun x ↦ RoughForm.toModelExterior ω₂ x) := by
    ext1 x; simp [RoughForm.toModelExterior]
  rw [IsLocallyIntegrableForm, hadd]
  exact MeasureTheory.LocallyIntegrable.add h₁ h₂

theorem IsLocallyIntegrableForm.smul {k : ℕ} (c : ℝ) {ω : RoughForm I M ℝ k}
    (h : IsLocallyIntegrableForm I ω) :
    IsLocallyIntegrableForm I (c • ω) := by
  have hsmul : (fun x : M ↦ RoughForm.toModelExterior (c • ω) x) =
      c • (fun x ↦ RoughForm.toModelExterior ω x) := by
    ext1 x; simp [RoughForm.toModelExterior]
  rw [IsLocallyIntegrableForm, hsmul]
  exact MeasureTheory.LocallyIntegrable.smul h c

theorem IsLocallyIntegrableForm.neg {k : ℕ} {ω : RoughForm I M ℝ k}
    (h : IsLocallyIntegrableForm I ω) :
    IsLocallyIntegrableForm I (-ω) := by
  simpa using h.smul (-1)

theorem IsLocallyIntegrableForm.sub {k : ℕ} {ω₁ ω₂ : RoughForm I M ℝ k}
    (h₁ : IsLocallyIntegrableForm I ω₁) (h₂ : IsLocallyIntegrableForm I ω₂) :
    IsLocallyIntegrableForm I (ω₁ - ω₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem ManifoldFormLp.isLocallyIntegrableForm {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (ω : ManifoldFormLp I M k p) :
    IsLocallyIntegrableForm I (ManifoldFormLp.toRoughForm ω) := by
  have hcongr : (fun x : M ↦ RoughForm.toModelExterior (ManifoldFormLp.toRoughForm ω) x) = ω := by
    ext1 x; exact ManifoldFormLp.toModelExterior_toRoughForm ω x
  rw [IsLocallyIntegrableForm, hcongr]
  exact (Lp.memLp ω).locallyIntegrable hp

variable (I M) in
lemma measurable_inner_localFrame_borelOrthonormalFrame
    [T2Space M] [LocallyCompactSpace M]
    (x₀ : M) (r q : Fin (Module.finrank ℝ E)) :
    Measurable ((trivializationAt E (TangentSpace I) x₀).baseSet.indicator
      fun x : M ↦ ⟪(trivializationAt E (TangentSpace I) x₀).localFrame (Module.finBasis ℝ E) r x,
        TauCeti.Manifold.borelOrthonormalFrame I M x q⟫_ℝ) := by
  classical
  let _ : SigmaCompactSpace M := TauCeti.Manifold.sigmaCompactSpace_of_lindelof (M := M)
  let _ : SecondCountableTopology H := I.secondCountableTopology
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let e := trivializationAt E (TangentSpace I) x₀
  let fb := Module.finBasis ℝ E
  let f : M → ℝ := e.baseSet.indicator
    fun x ↦ ⟪e.symmL ℝ x (fb r), TauCeti.Manifold.borelOrthonormalFrame I M x q⟫_ℝ
  have hf_eq_lf : (e.baseSet.indicator
      fun x : M ↦ ⟪e.localFrame fb r x, TauCeti.Manifold.borelOrthonormalFrame I M x q⟫_ℝ) = f := by
    ext x
    by_cases hx : x ∈ e.baseSet
    · simp only [f, Set.indicator_of_mem hx, e.localFrame_apply_of_mem_baseSet fb hx,
        TauCeti.Manifold.basisAt_apply fb hx]
    · simp [f, hx]
  rw [hf_eq_lf]
  change Measurable f
  have hloc : ∀ y₀ : M, ∃ U : Set M, IsOpen U ∧ (y₀ ∈ e.baseSet → y₀ ∈ U) ∧ U ⊆ e.baseSet ∧
      Measurable (fun x ↦ if x ∈ U then f x else 0) := by
    intro y₀
    by_cases hy₀ : y₀ ∈ e.baseSet
    · obtain ⟨K, hKc, hKy₀, hKsub⟩ :=
        exists_compact_subset e.open_baseSet hy₀
      obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isCompact
        isCompact_singleton isOpen_interior.isClosed_compl
        (Set.disjoint_singleton_left.mpr fun (h : y₀ ∈ (interior K)ᶜ) ↦ h hKy₀)
      let χ : M → ℝ := fun x ↦ 1 - g x
      have hχ_cont : Continuous χ := continuous_const.sub g.continuous
      have hχ_y₀ : χ y₀ = 1 := by simp [χ, hg0 (mem_singleton y₀)]
      have hχ_K : ∀ ⦃x : M⦄, x ∉ interior K → χ x = 0 := fun x hx ↦ by
        have h1 : g x = 1 := hg1 hx
        simp [χ, h1]
      let U : Set M := {x : M | χ x ≠ 0}
      have hUopen : IsOpen U := isOpen_ne.preimage hχ_cont
      have hUK : U ⊆ interior K := fun x hx ↦ by_contra fun hxK ↦ hx (hχ_K hxK)
      have hUsub : U ⊆ e.baseSet := hUK.trans (interior_subset.trans hKsub)
      let β : (x : M) → TangentSpace I x →L[ℝ] ℂ := fun x ↦
        if hx : x ∈ e.baseSet then
          (χ x : ℂ) • Complex.ofRealCLM.comp (innerSL ℝ (e.symmL ℝ x (fb r)))
        else 0
      have hβ_cont : ∀ α : M, ∀ i : Fin (Module.finrank ℝ E),
          ContinuousOn (fun x ↦ β x ((trivializationAt E (TangentSpace I) α).localFrame fb i x))
            (trivializationAt E (TangentSpace I) α).baseSet := by
        intro α i
        let e' := trivializationAt E (TangentSpace I) α
        rw [e'.open_baseSet.continuousOn_iff]
        intro z hz
        by_cases hze : z ∈ e.baseSet
        · have hev : (fun x ↦ β x (e'.localFrame fb i x)) =ᶠ[𝓝 z]
              fun x ↦ (χ x : ℂ) * (⟪e.symmL ℝ x (fb r), e'.symmL ℝ x (fb i)⟫_ℝ : ℂ) := by
            filter_upwards [e.open_baseSet.mem_nhds hze, e'.open_baseSet.mem_nhds hz] with x hx hx'
            simp [β, hx, e'.localFrame_apply_of_mem_baseSet fb hx',
              TauCeti.Manifold.basisAt_apply fb hx']
          rw [continuousAt_congr hev]
          have hfr1 : ContinuousAt (fun x ↦ TotalSpace.mk' E x (e.symmL ℝ x (fb r))) z :=
            ((e.continuousOn_symm.comp (continuousOn_id.prodMk (continuousOn_const (c := fb r)))
              (fun x hx ↦ ⟨hx, mem_univ _⟩)).congr
              fun x hx ↦ by
                dsimp [Function.comp_def, TotalSpace.mk']
                rw [e.symmL_apply hx]).continuousAt (e.open_baseSet.mem_nhds hze)
          have hfr2 : ContinuousAt (fun x ↦ TotalSpace.mk' E x (e'.symmL ℝ x (fb i))) z :=
            ((e'.continuousOn_symm.comp (continuousOn_id.prodMk (continuousOn_const (c := fb i)))
              (fun x hx ↦ ⟨hx, mem_univ _⟩)).congr
              fun x hx ↦ by
                dsimp [Function.comp_def, TotalSpace.mk']
                rw [e'.symmL_apply hx]).continuousAt (e'.open_baseSet.mem_nhds hz)
          exact (Complex.continuous_ofReal.continuousAt.comp hχ_cont.continuousAt).mul
            (Complex.continuous_ofReal.continuousAt.comp (hfr1.inner_bundle hfr2))
        · have hzK : z ∈ Kᶜ := fun h ↦ hze (hKsub h)
          have hev0 : (fun x ↦ β x (e'.localFrame fb i x)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
            filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hzK] with x hx
            have hx' : x ∉ interior K := fun h ↦ hx (interior_subset h)
            have hχ0' : χ x = 0 := hχ_K hx'
            by_cases hxe : x ∈ e.baseSet <;> simp [β, hxe, hχ0']
          exact hev0.continuousAt
      have hmeas_re : Measurable
          (fun x : M ↦ (β x (TauCeti.Manifold.borelOrthonormalFrame I M x q)).re) :=
        Complex.continuous_re.measurable.comp
          ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) q).measurable.comp
            (TauCeti.Manifold.measurable_apply_borelOrthonormalFrame_of_continuous_section hβ_cont))
      refine ⟨U, hUopen, fun _ ↦ by simp [U, hχ_y₀], hUsub, ?_⟩
      have hpiece_eq : (fun x ↦ if x ∈ U then f x else 0) =
          fun x ↦ if x ∈ U then (χ x)⁻¹ *
            (β x (TauCeti.Manifold.borelOrthonormalFrame I M x q)).re else 0 := by
        funext x
        by_cases hxU : x ∈ U
        · have hxU' : χ x ≠ 0 := hxU
          simp only [hxU, ↓reduceIte, f, Set.indicator_of_mem (hUsub hxU), β,
            dite_eq_left (hUsub hxU)]
          simp [inv_mul_cancel_left₀ hxU']
        · simp [hxU]
      have hm_ite : Measurable (fun x ↦ if x ∈ U then (χ x)⁻¹ *
          (β x (TauCeti.Manifold.borelOrthonormalFrame I M x q)).re else 0) :=
        Measurable.ite hUopen.measurableSet (hχ_cont.measurable.inv.mul hmeas_re) measurable_const
      convert hm_ite with x hxU
      simp only [f, Set.indicator_of_mem (hUsub hxU), β, dite_eq_left (hUsub hxU)]
      simp [inv_mul_cancel_left₀ hxU]
    · exact ⟨∅, isOpen_empty, fun h ↦ (hy₀ h).elim, empty_subset _, by simp⟩
  choose U hUopen hy₀U hUsub hUmeas using hloc
  have hcov : ⋃ y : e.baseSet, U y.val = e.baseSet := by
    ext x
    simp only [mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨y, _, hx⟩ ↦ hUsub y hx, fun hx ↦ ⟨x, hx, hy₀U x hx⟩⟩
  obtain ⟨t, htc, htcov⟩ := isLindelof_iff_countable_subcover.mp
    (HereditarilyLindelofSpace.isLindelof e.baseSet)
    (fun y : e.baseSet ↦ U y.val) (fun y ↦ hUopen y.val) hcov.symm.subset
  rcases eq_empty_or_nonempty (Subtype.val '' t) with hte | htne
  · have he_empty : e.baseSet = ∅ := by
      have h1 : e.baseSet ⊆ ⋃ i ∈ t, U i.val := htcov
      have h2 : (⋃ i ∈ t, U i.val) = ∅ := by
        ext x
        simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
        intro i hit _
        have hmem : (i : M) ∈ Subtype.val '' t := ⟨i, hit, rfl⟩
        rw [hte] at hmem
        exact hmem
      exact subset_empty_iff.mp (h1.trans h2.subset)
    rw [show f = 0 from by ext1 x; simp [f, he_empty]]
    exact measurable_zero
  · let _ : Countable (Subtype.val '' t) := (htc.image Subtype.val).to_subtype
    let _ : Nonempty (Subtype.val '' t) := htne.to_subtype
    obtain ⟨φ, hφ_surj⟩ := exists_surjective_nat (Subtype.val '' t)
    let V : ℕ → Set M := fun n ↦ U (φ n).val
    have hVcov : ⋃ n, V n = e.baseSet := by
      ext x
      simp only [V, mem_iUnion]
      constructor
      · rintro ⟨n, hxn⟩; exact hUsub (φ n).val hxn
      · intro hx
        obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (htcov hx)
        obtain ⟨n, hn⟩ := hφ_surj ⟨y.val, mem_image_of_mem Subtype.val hyt⟩
        exact ⟨n, by simpa [Subtype.ext_iff.mp hn] using hxy⟩
    let D : ℕ → Set M := disjointed V
    have hDmeas : ∀ n, MeasurableSet (D n) :=
      MeasurableSet.disjointed fun n ↦ (hUopen (φ n).val).measurableSet
    have hDcov : ⋃ n, D n = e.baseSet := by rw [iUnion_disjointed, hVcov]
    have hf_eq : f = fun x ↦ ∑' n : ℕ, if x ∈ D n then
        (if x ∈ V n then f x else 0) else 0 := by
      funext x
      by_cases hx : x ∈ e.baseSet
      · obtain ⟨n, hxn⟩ := mem_iUnion.mp (hDcov ▸ hx)
        rw [tsum_eq_single n]
        · simp [hxn, disjointed_subset V n hxn]
        · intro m hmn
          by_cases hxm : x ∈ D m
          · exact (Set.disjoint_left.mp (disjoint_disjointed V hmn.symm) hxn hxm).elim
          · simp [hxm]
      · rw [show f x = 0 from by simp [f, hx]]
        symm
        rw [tsum_eq_single 0 fun n _ ↦ by simp]
        simp
    rw [hf_eq]
    exact Measurable.tsum fun n ↦ Measurable.ite (hDmeas n) (hUmeas (φ n).val) measurable_const

private lemma measurable_ite_of_continuousOn {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S U : Set X} {dS : DecidablePred (· ∈ S)} (hS : MeasurableSet S)
    (hU : IsOpen U) (hSU : S ⊆ U) {f : X → Y} (hf : ContinuousOn f U) (c : Y) :
    Measurable (fun x ↦ if x ∈ S then f x else c) := by
  classical
  have hm : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  rw [hm]
  refine measurable_generateFrom fun V hV ↦ ?_
  have hpre : (fun x ↦ if x ∈ S then f x else c) ⁻¹' V =
      (S ∩ (U ∩ f ⁻¹' V)) ∪ (if c ∈ V then Sᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ S <;> by_cases hc : c ∈ V <;> simp [hx, hc, fun h ↦ hSU h]
  rw [hpre]
  refine (hS.inter (hf.isOpen_inter_preimage hU hV).measurableSet).union ?_
  split_ifs
  · exact hS.compl
  · exact MeasurableSet.empty

variable (I M) in
private lemma measurable_coord_borelOrthonormalFrame
    [T2Space M] [LocallyCompactSpace M]
    (x₀ : M) (q r : Fin (Module.finrank ℝ E)) :
    Measurable ((trivializationAt E (TangentSpace I) x₀).baseSet.indicator
      fun x : M ↦ (Module.finBasis ℝ E).equivFun
        ((trivializationAt E (TangentSpace I) x₀ ⟨x,
          TauCeti.Manifold.borelOrthonormalFrame I M x q⟩).2) r) := by
  classical
  let e := trivializationAt E (TangentSpace I) x₀
  let fb := Module.finBasis ℝ E
  let d := Module.finrank ℝ E
  let c : M → Fin d → ℝ := fun x s ↦
    e.baseSet.indicator
      (fun y ↦ fb.equivFun ((e ⟨y, TauCeti.Manifold.borelOrthonormalFrame I M y q⟩).2) s) x
  let G : M → Matrix (Fin d) (Fin d) ℝ := fun x i j ↦
    if hx : x ∈ e.baseSet then ⟪e.symmL ℝ x (fb i), e.symmL ℝ x (fb j)⟫_ℝ else 0
  have hG_meas : ∀ i j, Measurable (fun x ↦ G x i j) := fun i j ↦ by
    have h1 : ContinuousOn (fun x ↦ TotalSpace.mk' E x (e.symmL ℝ x (fb i))) e.baseSet :=
      (e.continuousOn_symm.comp (continuousOn_id.prodMk (continuousOn_const (c := fb i)))
        fun x hx ↦ ⟨hx, mem_univ _⟩).congr
        fun x hx ↦ by dsimp [Function.comp_def, TotalSpace.mk']; rw [e.symmL_apply hx]
    have h2 : ContinuousOn (fun x ↦ TotalSpace.mk' E x (e.symmL ℝ x (fb j))) e.baseSet :=
      (e.continuousOn_symm.comp (continuousOn_id.prodMk (continuousOn_const (c := fb j)))
        fun x hx ↦ ⟨hx, mem_univ _⟩).congr
        fun x hx ↦ by dsimp [Function.comp_def, TotalSpace.mk']; rw [e.symmL_apply hx]
    exact measurable_ite_of_continuousOn e.open_baseSet.measurableSet e.open_baseSet Subset.rfl
      (h1.inner_bundle h2) 0
  have hdet_ne : ∀ x ∈ e.baseSet, (G x).det ≠ 0 := fun x hx ↦ by
    let bx : Module.Basis (Fin d) ℝ (TangentSpace I x) :=
      fb.map (e.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv
    have hbx : ∀ i : Fin d, bx i = e.symmL ℝ x (fb i) := fun i ↦ by
      rw [Module.Basis.map_apply]
      exact (congrFun (e.continuousLinearEquivAt_symm_apply ℝ x hx) (fb i)).trans
        (e.symmL_apply hx (fb i)).symm
    have hgram : G x = Matrix.gram ℝ bx := by
      ext i j; simp [G, hx, Matrix.gram_apply, hbx]
    rw [hgram]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr bx.linearIndependent
  have hmul : ∀ x ∈ e.baseSet, ∀ i, (∑ j : Fin d, G x i j * c x j) =
      ⟪e.symmL ℝ x (fb i), TauCeti.Manifold.borelOrthonormalFrame I M x q⟫_ℝ := by
    intro x hx i
    have hexp : TauCeti.Manifold.borelOrthonormalFrame I M x q =
        ∑ j : Fin d, c x j • e.symmL ℝ x (fb j) := by
      have h2 := congrArg (e.symmL ℝ x)
        (fb.sum_repr ((e ⟨x, TauCeti.Manifold.borelOrthonormalFrame I M x q⟩).2)).symm
      rw [map_sum, show e.symmL ℝ x (e ⟨x, TauCeti.Manifold.borelOrthonormalFrame I M x q⟩).2 =
        TauCeti.Manifold.borelOrthonormalFrame I M x q from
        by rw [e.symmL_apply hx]; exact e.symm_apply_apply_mk hx _] at h2
      conv_lhs => rw [h2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
      simp [c, hx]
    conv_rhs => rw [hexp, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right]
    dsimp only [G]
    rw [dite_eq_left hx, mul_comm]
  have hc_eq : (fun x ↦ c x r) = fun x ↦ if hx : x ∈ e.baseSet then
      ∑ i : Fin d, ((G x).det)⁻¹ * (G x).adjugate r i *
        (e.baseSet.indicator
          (fun y ↦ ⟪e.symmL ℝ y (fb i), TauCeti.Manifold.borelOrthonormalFrame I M y q⟫_ℝ) x)
      else 0 := by
    funext x
    by_cases hx : x ∈ e.baseSet
    · simp only [dite_eq_left hx, Set.indicator_of_mem hx]
      simp_rw [← hmul x hx]
      have hadj : (G x).adjugate * G x = (G x).det • (1 : Matrix (Fin d) (Fin d) ℝ) :=
        Matrix.adjugate_mul (G x)
      calc c x r = ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) r j * c x j := by
            simp [Matrix.one_apply]
        _ = ∑ j : Fin d, (((G x).det)⁻¹ * ((G x).adjugate * G x) r j) * c x j := by
            rw [hadj]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [inv_mul_cancel_left₀ (hdet_ne x hx)]
        _ = ∑ i : Fin d, ((G x).det)⁻¹ * (G x).adjugate r i * ∑ j : Fin d, G x i j * c x j := by
            simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · simp [c, hx]
  have hinner_eq : ∀ i, (e.baseSet.indicator
      fun y : M ↦ ⟪e.symmL ℝ y (fb i), TauCeti.Manifold.borelOrthonormalFrame I M y q⟫_ℝ) =
      e.baseSet.indicator
        fun y : M ↦ ⟪e.localFrame fb i y, TauCeti.Manifold.borelOrthonormalFrame I M y q⟫_ℝ := by
    intro i; ext x
    by_cases hx : x ∈ e.baseSet
    · simp [hx, TauCeti.Manifold.basisAt_apply fb hx]
    · simp [hx]
  have hdet_meas : ∀ {k : ℕ} (A : M → Matrix (Fin k) (Fin k) ℝ),
      (∀ a b, Measurable (fun x ↦ A x a b)) → Measurable (fun x ↦ (A x).det) := by
    intro k A hA
    simp_rw [Matrix.det_apply]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦
      (Finset.measurable_prod Finset.univ fun a _ ↦ hA (σ a) a).const_smul _
  have hterm_meas : ∀ i : Fin d, Measurable (fun x ↦ if x ∈ e.baseSet then
      ((G x).det)⁻¹ * (G x).adjugate r i *
        (e.baseSet.indicator
          (fun y ↦ ⟪e.symmL ℝ y (fb i), TauCeti.Manifold.borelOrthonormalFrame I M y q⟫_ℝ) x)
      else 0) := fun i ↦ by
    have hadj_meas : Measurable (fun x ↦ (G x).adjugate r i) := by
      simp_rw [Matrix.adjugate_apply]
      refine hdet_meas (fun x ↦ (G x).updateRow i (Pi.single r (1 : ℝ))) fun a b ↦ ?_
      by_cases ha : a = i
      · subst ha; simp [measurable_const]
      · simp [Matrix.updateRow_ne ha, hG_meas a b]
    have h_ind_meas : Measurable (e.baseSet.indicator
        fun y ↦ ⟪e.symmL ℝ y (fb i), TauCeti.Manifold.borelOrthonormalFrame I M y q⟫_ℝ) := by
      rw [hinner_eq i]
      exact measurable_inner_localFrame_borelOrthonormalFrame I M x₀ i q
    exact Measurable.ite e.open_baseSet.measurableSet
      (((hdet_meas G hG_meas).inv.mul hadj_meas).mul h_ind_meas) measurable_const
  have hsum_meas : Measurable (fun x ↦ ∑ i : Fin d, if x ∈ e.baseSet then
      ((G x).det)⁻¹ * (G x).adjugate r i *
        (e.baseSet.indicator
          (fun y ↦ ⟪e.symmL ℝ y (fb i), TauCeti.Manifold.borelOrthonormalFrame I M y q⟫_ℝ) x)
      else 0) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hterm_meas i
  have hfn_eq : (fun x ↦ c x r) = fun x ↦ ∑ i : Fin d, if x ∈ e.baseSet then
      ((G x).det)⁻¹ * (G x).adjugate r i *
        (e.baseSet.indicator
          (fun y ↦ ⟪e.symmL ℝ y (fb i), TauCeti.Manifold.borelOrthonormalFrame I M y q⟫_ℝ) x)
      else 0 := by
    rw [hc_eq]
    funext x
    by_cases hx : x ∈ e.baseSet <;> simp [hx]
  change Measurable (fun x ↦ c x r)
  rw [hfn_eq]
  exact hsum_meas

private lemma measurable_apply_borelOrthonormalFrame_of_isSmoothForm [T2Space M]
    [LocallyCompactSpace M] {k : ℕ} {α : RoughForm I M ℝ k} (hα : IsSmoothForm I 0 α)
    (f : Fin k → Fin (Module.finrank ℝ E)) :
    Measurable (fun x : M ↦ α x (TauCeti.Manifold.borelOrthonormalFrame I M x ∘ f)) := by
  classical
  by_cases hM : IsEmpty M
  · intro s _
    have hpre : (fun x : M ↦ α x (TauCeti.Manifold.borelOrthonormalFrame I M x ∘ f)) ⁻¹' s = ∅ :=
      Set.eq_empty_of_forall_notMem fun x _ ↦ hM.elim x
    rw [hpre]
    exact MeasurableSet.empty
  let _ : Nonempty M := not_isEmpty_iff.mp hM
  let _ : SigmaCompactSpace M := TauCeti.Manifold.sigmaCompactSpace_of_lindelof (M := M)
  obtain ⟨x₀, hcov⟩ := TauCeti.Manifold.exists_countable_chart_cover (I := I) (M := M)
  have hloc : ∀ n : ℕ, Measurable (fun x : M ↦
      if x ∈ (trivializationAt E (TangentSpace I) (x₀ n)).baseSet then
        α x (TauCeti.Manifold.borelOrthonormalFrame I M x ∘ f)
      else 0) := by
    intro n
    let e := trivializationAt E (TangentSpace I) (x₀ n)
    let fb := Module.finBasis ℝ E
    let d := Module.finrank ℝ E
    let c : M → Fin d → Fin d → ℝ := fun x q r ↦
      e.baseSet.indicator
        (fun y ↦ fb.equivFun ((e ⟨y, TauCeti.Manifold.borelOrthonormalFrame I M y q⟩).2) r) x
    have hsum : (fun x : M ↦ if x ∈ e.baseSet then
        α x (TauCeti.Manifold.borelOrthonormalFrame I M x ∘ f) else 0) =
        fun x : M ↦ if x ∈ e.baseSet then
          ∑ g : Fin k → Fin d, (∏ i : Fin k, c x (f i) (g i)) *
            (if x ∈ e.baseSet then α x (fun i ↦ e.symmL ℝ x (fb (g i))) else 0)
        else 0 := by
      funext x
      by_cases hx : x ∈ e.baseSet
      · simp only [hx, ↓reduceIte]
        have hcomp : (TauCeti.Manifold.borelOrthonormalFrame I M x ∘ f) =
            fun i ↦ ∑ r : Fin d, c x (f i) r • e.symmL ℝ x (fb r) := by
          ext i
          have h2 := congrArg (e.symmL ℝ x)
            (fb.sum_repr ((e ⟨x, TauCeti.Manifold.borelOrthonormalFrame I M x (f i)⟩).2)).symm
          rw [map_sum, show e.symmL ℝ x
            (e ⟨x, TauCeti.Manifold.borelOrthonormalFrame I M x (f i)⟩).2 =
            TauCeti.Manifold.borelOrthonormalFrame I M x (f i) from
            by rw [e.symmL_apply hx]; exact e.symm_apply_apply_mk hx _] at h2
          change TauCeti.Manifold.borelOrthonormalFrame I M x (f i) = _
          rw [h2]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_smul]
          simp [c, hx]
        rw [hcomp]
        change (α x).toAlternatingMap.toMultilinearMap
            (fun i ↦ ∑ r ∈ Finset.univ, c x (f i) r • e.symmL ℝ x (fb r)) = _
        rw [(α x).toAlternatingMap.toMultilinearMap.map_sum_finset]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hsm := (α x).toAlternatingMap.toMultilinearMap.map_smul_univ
          (fun i ↦ c x (f i) (g i)) (fun i ↦ e.symmL ℝ x (fb (g i)))
        exact hsm.trans (smul_eq_mul _ _)
      · simp [hx]
    rw [hsum]
    refine Measurable.ite e.open_baseSet.measurableSet
      (Finset.measurable_sum Finset.univ fun g _ ↦
        (Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_coord_borelOrthonormalFrame I M (x₀ n) (f i) (g i)).mul
        (measurable_ite_of_continuousOn
          e.open_baseSet.measurableSet e.open_baseSet Subset.rfl ?_ 0))
      measurable_const
    have hcont_in : ContinuousOn (fun y : E ↦ α.inChartAt (x₀ n) y (fun i ↦ fb (g i)))
        (extChartAt I (x₀ n)).target :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℝ (fun i ↦ fb (g i))).comp
        (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)).continuous.comp_continuousOn
        (hα.continuousOn_inChartAt (x₀ n))
    refine (hcont_in.comp ((continuousOn_extChartAt (x₀ n)).mono (by simp [e]))
      (fun x hx ↦ (extChartAt I (x₀ n)).map_source (by simpa [e] using hx))).congr
      fun x hx ↦ ?_
    have hx' : x ∈ (extChartAt I (x₀ n)).source := by simpa [e] using hx
    exact (roughForm_inChartAt_extChartAt α (x₀ n) hx' (fun i ↦ fb (g i))).symm
  let U : ℕ → Set M := fun n ↦ (trivializationAt E (TangentSpace I) (x₀ n)).baseSet
  let D : ℕ → Set M := disjointed U
  have hDmeas : ∀ n, MeasurableSet (D n) :=
    MeasurableSet.disjointed fun n ↦
      (trivializationAt E (TangentSpace I) (x₀ n)).open_baseSet.measurableSet
  have hDcov : ⋃ n, D n = Set.univ := by rw [iUnion_disjointed, hcov]
  rw [show (fun x : M ↦ α x (TauCeti.Manifold.borelOrthonormalFrame I M x ∘ f)) =
      fun x : M ↦ ∑' n : ℕ, if x ∈ D n then
        (if x ∈ U n then α x (TauCeti.Manifold.borelOrthonormalFrame I M x ∘ f) else 0)
        else 0 from by
    funext x
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hDcov ▸ mem_univ x)
    rw [tsum_eq_single n]
    · simp [hxn, disjointed_subset U n hxn]
    · intro m hmn
      by_cases hxm : x ∈ D m
      · exact (Set.disjoint_left.mp (disjoint_disjointed U hmn.symm) hxn hxm).elim
      · simp [hxm]]
  exact Measurable.tsum fun n ↦ Measurable.ite (hDmeas n) (hloc n) measurable_const

private lemma continuous_finset_sum' {X Y ι : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] (s : Finset ι) (f : ι → X → Y)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have h1 : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      ((hf i (Finset.mem_insert_self i s)).trans (hfg i (Finset.mem_insert_self i s)))

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
lemma continuous_alternatingFormNorm_of_isSmoothForm
    {k : ℕ} {α : RoughForm I M ℝ k} (hα : IsSmoothForm I 0 α) :
    Continuous (fun x : M ↦ alternatingFormNorm k (α x)) := by
  have heval_cont : Continuous (fun p : (E [⋀^Fin k]→L[ℝ] ℝ) × (Fin k → E) ↦ p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨A₀, v₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hA₀c : Continuous A₀ :=
      A₀.toContinuousMultilinearMap.coe_continuous
    obtain ⟨δ₁, hδ₁, hv⟩ :=
      Metric.continuousAt_iff.mp hA₀c.continuousAt (ε / 2) (half_pos hε)
    let B : ℝ := (∏ i : Fin k, (‖v₀ i‖ + 1)) + 1
    have hB : 0 < B := by positivity
    refine ⟨min (min δ₁ 1) (ε / (2 * B)), lt_min (lt_min hδ₁ one_pos) (by positivity), ?_⟩
    rintro ⟨A, v⟩ hdist
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hv1 : dist v v₀ < δ₁ := hdist.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hv2 : ∀ i : Fin k, ‖v i‖ ≤ ‖v₀ i‖ + 1 := fun i ↦ by
      have h1 : ‖v i - v₀ i‖ ≤ dist v v₀ :=
        (norm_le_pi_norm (v - v₀) i).trans_eq (dist_eq_norm v v₀).symm
      have h2 : dist v v₀ ≤ 1 := hdist.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have h2' : ‖v i - v₀ i‖ ≤ 1 := h1.trans h2
      rw [show v i = v₀ i + (v i - v₀ i) from (add_sub_cancel _ _).symm]
      exact (norm_add_le _ _).trans (add_le_add le_rfl h2')
    have hprod0 : (∏ i : Fin k, ‖v i‖) ≤ ∏ i : Fin k, (‖v₀ i‖ + 1) :=
      finset_prod_le_prod Finset.univ _ _ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hv2 i)
    have hprod : (∏ i : Fin k, ‖v i‖) ≤ B :=
      hprod0.trans (le_add_of_nonneg_right zero_le_one)
    have hA1 : ‖A - A₀‖ * B < ε / 2 := by
      have hda : dist A A₀ < ε / (2 * B) := hdist.1.trans_le (min_le_right _ _)
      rw [dist_eq_norm] at hda
      have hda' : ‖A - A₀‖ * (2 * B) < ε := (lt_div_iff₀ (by positivity)).mp hda
      linarith
    calc dist (A v) (A₀ v₀) = ‖(A - A₀) v + (A₀ v - A₀ v₀)‖ := by
          rw [dist_eq_norm]; congr 1; simp [sub_add_sub_cancel]
      _ ≤ ‖(A - A₀) v‖ + ‖A₀ v - A₀ v₀‖ := norm_add_le _ _
      _ ≤ ‖A - A₀‖ * (∏ i : Fin k, ‖v i‖) + ‖A₀ v - A₀ v₀‖ :=
          add_le_add ((A - A₀).le_opNorm v) le_rfl
      _ ≤ ‖A - A₀‖ * B + dist (A₀ v) (A₀ v₀) := by
          rw [dist_eq_norm]
          exact add_le_add (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add hA1 (hv hv1)
      _ = ε := add_halves ε
  rw [continuous_iff_continuousAt]
  intro x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let fb := Module.finBasis ℝ E
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hcont_on : ContinuousOn (fun x : M ↦ alternatingFormNorm k (α x)) e.baseSet := by
    intro x hx
    have hcont_in : ContinuousOn (fun y : E ↦ α.inChartAt x₀ y) (extChartAt I x₀).target :=
      hα.continuousOn_inChartAt x₀
    have h1 : Continuous (fun y : e.baseSet ↦ alternatingFormNorm k (α y.val)) := by
      have hsum : (fun y : e.baseSet ↦ alternatingFormNorm k (α y.val)) =
          fun y : e.baseSet ↦ Real.sqrt (∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) k,
            α y.val (e.orthonormalBasis fb y ∘ Set.powersetCard.ofFinEmbEquiv.symm s) ^ 2) := by
        funext y; exact alternatingFormNorm_eq_sqrt_sum (e.orthonormalBasis fb y) (α y.val)
      rw [hsum]
      refine Real.continuous_sqrt.comp (continuous_finset_sum' Finset.univ _ fun s _ ↦
        Continuous.pow ?_ 2)
      have heval : (fun y : e.baseSet ↦
          α y.val (e.orthonormalBasis fb y ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) =
          fun y : e.baseSet ↦ α.inChartAt x₀ (extChartAt I x₀ y.val)
            (fun i ↦ (e ⟨y.val, e.orthonormalBasis fb y
              (Set.powersetCard.ofFinEmbEquiv.symm s i)⟩).2) := by
        funext y
        have hy' : y.val ∈ (extChartAt I x₀).source := by simpa [e] using y.property
        rw [roughForm_inChartAt_extChartAt α x₀ hy']
        congr 1; funext i
        dsimp only [Function.comp_apply]
        rw [e.symmL_apply y.property, e.symm_apply_apply_mk y.property]
      rw [heval]
      have hchart_c : Continuous (fun y : e.baseSet ↦ α.inChartAt x₀ (extChartAt I x₀ y.val)) :=
        continuousOn_iff_continuous_domRestrict.mp (hcont_in.comp
          ((continuousOn_extChartAt x₀).mono (by simp [e]))
          (fun z hz ↦ (extChartAt I x₀).map_source (by simpa [e] using hz)))
      have hvec_c : ∀ i : Fin k, Continuous (fun y : e.baseSet ↦
          (e ⟨y.val, e.orthonormalBasis fb y (Set.powersetCard.ofFinEmbEquiv.symm s i)⟩).2) :=
              fun i ↦
        continuous_snd.comp (e.continuousOn.comp_continuous (e.continuous_orthonormalBasis fb _)
          fun y ↦ by rw [e.mem_source]; exact y.property)
      exact heval_cont.comp (hchart_c.prodMk (continuous_pi hvec_c))
    exact (continuousOn_iff_continuous_domRestrict.mpr h1) x hx
  exact hcont_on.continuousAt (e.open_baseSet.mem_nhds hx₀)

theorem IsLocallyIntegrableForm.of_isSmoothForm [T2Space M] [LocallyCompactSpace M]
    {k : ℕ} {α : RoughForm I M ℝ k} (hα : IsSmoothForm I 0 α) :
    IsLocallyIntegrableForm I α := by
  let : MeasurableSpace ↥(⋀[ℝ]^k E) := borel _
  let : BorelSpace ↥(⋀[ℝ]^k E) := ⟨rfl⟩
  rw [isLocallyIntegrableForm_def, locallyIntegrable_iff]
  intro K hK
  have hcont : Continuous (fun x : M ↦ ‖RoughForm.toModelExterior α x‖) := by
    simp_rw [RoughForm.norm_toModelExterior]
    exact continuous_alternatingFormNorm_of_isSmoothForm hα
  have hmeas : Measurable (fun x : M ↦ RoughForm.toModelExterior α x) := by
    rw [show (fun x : M ↦ RoughForm.toModelExterior α x) = fun x : M ↦
        ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) k,
          α x (TauCeti.Manifold.borelOrthonormalFrame I M x ∘
            Set.powersetCard.ofFinEmbEquiv.symm s) •
          ((stdOrthonormalBasis ℝ E).exteriorPower k s) from funext (toModelExterior_eq_sum α)]
    exact Finset.measurable_sum Finset.univ fun s _ ↦
      (measurable_apply_borelOrthonormalFrame_of_isSmoothForm hα _).smul_const _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine (integrableOn_const (C := max C 0) hK.measure_lt_top.ne).mono'
    hmeas.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hxK
  have h1 := hC x hxK
  rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
  exact h1.trans (le_max_left C 0)

lemma aestronglyMeasurable_inChartAt_on [T2Space M] [LocallyCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] (x₀ : M) {j : ℕ}
    {α : RoughForm I M ℝ j} (hα : IsLocallyIntegrableForm I α)
    {s : Set M} (hs : s ⊆ (extChartAt I x₀).source) (him : MeasurableSet ((extChartAt I x₀) '' s)) :
    AEStronglyMeasurable (α.inChartAt x₀)
      ((Module.finBasis ℝ E).addHaar.restrict ((extChartAt I x₀) '' s)) := by
  classical
  let _ : SigmaCompactSpace M := TauCeti.Manifold.sigmaCompactSpace_of_lindelof (M := M)
  let _ : SecondCountableTopology H := I.secondCountableTopology
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let e := trivializationAt E (TangentSpace I) x₀
  let fb := Module.finBasis ℝ E
  let d := Module.finrank ℝ E
  let μ := fb.addHaar
  let M_map : M → (E →L[ℝ] E) := fun x ↦
    ∑ q : Fin d, ∑ r : Fin d,
      (e.baseSet.indicator
        (fun y ↦ ⟪e.localFrame fb r y, TauCeti.Manifold.borelOrthonormalFrame I M y q⟫_ℝ) x) •
      ((fb.coord r).smulRight (stdOrthonormalBasis ℝ E q)).toContinuousLinearMap
  have hM_meas : Measurable M_map := by
    let : MeasurableSpace (E →L[ℝ] E) := borel _
    let : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
    exact Finset.measurable_sum Finset.univ fun q _ ↦ Finset.measurable_sum Finset.univ fun r _ ↦
      (measurable_inner_localFrame_borelOrthonormalFrame I M x₀ r q).smul_const _
  have hM_eq : ∀ x ∈ e.baseSet, ∀ v : E,
      (borelFrameEquiv I M x).symm (e.symmL ℝ x v) = M_map x v := by
    intro x hx v
    apply (borelFrameEquiv I M x).injective
    rw [(borelFrameEquiv I M x).apply_symm_apply]
    simp only [M_map, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.smulRight_apply, Module.Basis.coord_apply, Set.indicator_of_mem hx, map_sum,
      map_smul, borelFrameEquiv_stdOrthonormalBasis]
    have hexp : e.symmL ℝ x v = ∑ r : Fin d, fb.equivFun v r • e.localFrame fb r x := by
      have h2 := congrArg (e.symmL ℝ x) (fb.sum_repr v).symm
      rw [map_sum] at h2
      conv_lhs => rw [h2]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, e.localFrame_apply_of_mem_baseSet fb hx, TauCeti.Manifold.basisAt_apply fb hx,
        fb.equivFun_apply]
    conv_lhs => rw [hexp]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [smul_comm _ ((fb.repr v) r)]
    rw [← Finset.smul_sum]
    congr 1
    conv_lhs =>
      rw [((TauCeti.Manifold.borelOrthonormalFrame I M x).sum_repr'
        (e.localFrame fb r x)).symm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [real_inner_comm]
  let ψ_map : E → M :=
    Function.extend Subtype.val (((extChartAt I x₀) '' s).domRestrict (extChartAt I x₀).symm)
      (fun _ ↦ x₀)
  have hs_sub_t : (extChartAt I x₀) '' s ⊆ (extChartAt I x₀).target :=
    (image_mono hs).trans (extChartAt I x₀).image_source_eq_target.subset
  have hψ_meas : Measurable ψ_map :=
    (MeasurableEmbedding.subtypeVal him).measurable_extend
      (continuousOn_iff_continuous_domRestrict.mp
        ((continuousOn_extChartAt_symm x₀).mono hs_sub_t)).measurable
      measurable_const
  have hqmp : QuasiMeasurePreserving ψ_map
      (μ.restrict ((extChartAt I x₀) '' s)) (riemannianVolume I M) := by
    refine ⟨hψ_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun t ht hμt ↦ ?_⟩
    rw [Measure.map_apply hψ_meas ht, Measure.restrict_apply (ht.preimage hψ_meas)]
    have hsub_img : ψ_map ⁻¹' t ∩ (extChartAt I x₀) '' s ⊆
        (extChartAt I x₀) '' (t ∩ (extChartAt I x₀).source) := by
      rintro y ⟨hyt, x, hx, rfl⟩
      have hx' : x ∈ (extChartAt I x₀).source := hs hx
      have hψx : ψ_map (extChartAt I x₀ x) = x := by
        dsimp only [ψ_map]
        rw [Subtype.val_injective.extend_apply _ _ ⟨extChartAt I x₀ x, mem_image_of_mem _ hx⟩]
        exact (extChartAt I x₀).left_inv hx'
      change ψ_map (extChartAt I x₀ x) ∈ t at hyt
      rw [hψx] at hyt
      exact ⟨x, ⟨hyt, hx'⟩, rfl⟩
    exact measure_mono_null hsub_img
      ((riemannianVolume_eq_zero_iff_image_of_subset inter_subset_right μ).mp
        (measure_mono_null inter_subset_left hμt))
  let F_eval : ⋀[ℝ]^j E × (E →L[ℝ] E) → (E [⋀^Fin j]→L[ℝ] ℝ) := fun pair ↦
    (alternatingFormEquiv E j pair.1).compContinuousLinearMap pair.2
  have hF_cont : Continuous F_eval :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ)
      (E := E [⋀^Fin j]→L[ℝ] ℝ) (F := E [⋀^Fin j]→L[ℝ] ℝ)).continuous.comp
      (((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM
        (𝕜 := ℝ) (E := E) (F := E) (G := ℝ) (ι := Fin j)).comp continuous_snd).prodMk
        ((alternatingFormEquiv E j).toContinuousLinearMap.continuous.comp continuous_fst))
  have haesm_α : AEStronglyMeasurable (fun y ↦ RoughForm.toModelExterior α (ψ_map y))
      (μ.restrict ((extChartAt I x₀) '' s)) :=
    hα.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have haesm_M : AEStronglyMeasurable (fun y ↦ M_map (ψ_map y))
      (μ.restrict ((extChartAt I x₀) '' s)) :=
    (hM_meas.comp hψ_meas).aestronglyMeasurable
  refine (hF_cont.comp_aestronglyMeasurable (haesm_α.prodMk haesm_M)).congr
    ((ae_restrict_iff' him).2 (ae_of_all _ ?_))
  rintro y ⟨x, hx, rfl⟩
  have hx' : x ∈ (extChartAt I x₀).source := hs hx
  have hxe : x ∈ e.baseSet := by simpa [e, extChartAt_source] using hx'
  have hψx : ψ_map (extChartAt I x₀ x) = x := by
    dsimp only [ψ_map]
    rw [Subtype.val_injective.extend_apply _ _ ⟨extChartAt I x₀ x, mem_image_of_mem _ hx⟩]
    exact (extChartAt I x₀).left_inv hx'
  simp only [F_eval, hψx]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hm_eq : (fun i ↦ M_map x (v i)) =
      fun i ↦ (borelFrameEquiv I M x).symm (e.symmL ℝ x (v i)) := by
    ext1 i; exact (hM_eq x hxe _).symm
  change ((alternatingFormEquiv E j) (RoughForm.toModelExterior α x)) (fun i ↦ M_map x (v i)) = _
  rw [hm_eq]
  have hid : alternatingFormEquiv E j (RoughForm.toModelExterior α x) =
      (α x).compContinuousLinearMap (borelFrameEquiv I M x).toContinuousLinearMap := by
    have htr := RoughForm.toRoughForm_toModelExterior α x
    rw [← LinearIsometry.alternatingFormEquiv_map (borelFrameEquiv I M x).toLinearIsometry]
    ext w
    have hcomp := congrArg (fun f : TangentSpace I x [⋀^Fin j]→L[ℝ] ℝ ↦
      f (fun i ↦ borelFrameEquiv I M x (w i))) htr
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hcomp ⊢
    exact hcomp
  rw [hid, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    roughForm_inChartAt_extChartAt α x₀ hx']
  congr 1; ext1 i
  exact (borelFrameEquiv I M x).apply_symm_apply (e.symmL ℝ x (v i))

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
lemma norm_roughForm_le_opNorm_toModelExterior {j : ℕ}
    (α : RoughForm I M ℝ j) (x : M) :
    ‖α x‖ ≤ ‖(alternatingFormEquiv E j).toContinuousLinearMap‖ *
      ‖RoughForm.toModelExterior α x‖ := by
  have htr := RoughForm.toRoughForm_toModelExterior α x
  have hnorm_eq : ‖α x‖ = ‖alternatingFormEquiv E j (RoughForm.toModelExterior α x)‖ := by
    rw [← htr]
    apply le_antisymm
    · refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have hv : (alternatingFormEquiv (TangentSpace I x) j
          (exteriorPower.map j (borelFrameEquiv I M x).toLinearIsometry.toLinearMap
            (RoughForm.toModelExterior α x))) v =
          (alternatingFormEquiv E j (RoughForm.toModelExterior α x))
            (fun i ↦ (borelFrameEquiv I M x).symm (v i)) := by
        rw [← LinearIsometry.alternatingFormEquiv_map (borelFrameEquiv I M x).toLinearIsometry,
          ContinuousAlternatingMap.compContinuousLinearMap_apply]
        congr 1; ext1 i; simp
      rw [hv]
      have hprod : (∏ i : Fin j, ‖(borelFrameEquiv I M x).symm (v i)‖) =
          ∏ i : Fin j, ‖v i‖ := by simp
      exact (ContinuousAlternatingMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hprod.le (norm_nonneg _))
    · refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have hv : (alternatingFormEquiv E j (RoughForm.toModelExterior α x)) v =
          (alternatingFormEquiv (TangentSpace I x) j
            (exteriorPower.map j (borelFrameEquiv I M x).toLinearIsometry.toLinearMap
              (RoughForm.toModelExterior α x))) (fun i ↦ borelFrameEquiv I M x (v i)) := by
        rw [← LinearIsometry.alternatingFormEquiv_map (borelFrameEquiv I M x).toLinearIsometry,
          ContinuousAlternatingMap.compContinuousLinearMap_apply]
        rfl
      rw [hv]
      have hprod : (∏ i : Fin j, ‖borelFrameEquiv I M x (v i)‖) = ∏ i : Fin j, ‖v i‖ := by simp
      exact (ContinuousAlternatingMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hprod.le (norm_nonneg _))
  rw [hnorm_eq]
  exact (alternatingFormEquiv E j).toContinuousLinearMap.le_opNorm _

lemma integrableTopForm_wedge_of_locallyIntegrableForm [T2Space M] [LocallyCompactSpace M]
    {j l : ℕ} (b : Module.Basis (Fin (j + l)) ℝ E)
    {α : RoughForm I M ℝ j} (hα : IsLocallyIntegrableForm I α)
    {β : RoughForm I M ℝ l} (hβ : IsSmoothForm I 0 β)
    (hcβ : IsCompact (_root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) β)) :
    IntegrableTopForm (RoughForm.wedge α β) := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let φ : RoughForm I M ℝ (j + l) := RoughForm.wedge α β
  have hcomp : IsCompact (_root_.tsupport (α := E [⋀^Fin (j + l)]→L[ℝ] ℝ) φ) :=
    hcβ.of_isClosed_subset (_root_.isClosed_tsupport _)
      (tsupport_wedge_subset_right_roughForm I α β)
  have hu_ex : ∀ p : M, ∃ u : Set M, IsOpen u ∧ p ∈ u ∧ IsCompact (closure u) ∧
      closure u ⊆ (extChartAt I p).source := by
    intro p
    obtain ⟨K, hKc, hKp, hKsub⟩ :=
      exists_compact_subset (isOpen_extChartAt_source (I := I) p) (mem_extChartAt_source (I := I) p)
    exact ⟨interior K, isOpen_interior, hKp,
      hKc.of_isClosed_subset isClosed_closure
        (closure_minimal (interior_subset (s := K)) hKc.isClosed),
      (closure_minimal (interior_subset (s := K)) hKc.isClosed).trans hKsub⟩
  choose u hu_open hpu hu_comp hu_sub using hu_ex
  refine φ.integrableTopForm_of_open_cover hcomp b (fun p ↦ p) u hu_open
    (fun p ↦ by simpa only [extChartAt_source] using subset_closure.trans (hu_sub p))
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hpu x⟩) fun p ↦ ?_
  have hu_sub' : u p ⊆ (extChartAt I p).source := subset_closure.trans (hu_sub p)
  have him_meas : MeasurableSet ((extChartAt I p) '' u p) :=
    (hu_open p).isChartMeasurable.image_extChartAt p hu_sub'
  let fb := Module.finBasis ℝ E
  have haesm_α : AEStronglyMeasurable (α.inChartAt p)
      (b.addHaar.restrict ((extChartAt I p) '' u p)) :=
    (aestronglyMeasurable_inChartAt_on p hα hu_sub' him_meas).mono_ac
      (Measure.AbsolutelyContinuous.restrict
        (Measure.absolutelyContinuous_isAddHaarMeasure b.addHaar fb.addHaar) _)
  have haesm_β : AEStronglyMeasurable (β.inChartAt p)
      (b.addHaar.restrict ((extChartAt I p) '' u p)) :=
    ((hβ.continuousOn_inChartAt p).mono
      ((image_mono hu_sub').trans
        (extChartAt I p).image_source_eq_target.subset)).aestronglyMeasurable
      him_meas
  have hF_cont : Continuous (fun q : (E [⋀^Fin j]→L[ℝ] ℝ) × (E [⋀^Fin l]→L[ℝ] ℝ) ↦
      ContinuousAlternatingMap.wedge q.1 q.2 b) := by
    have hsum : (fun q : (E [⋀^Fin j]→L[ℝ] ℝ) × (E [⋀^Fin l]→L[ℝ] ℝ) ↦
        ContinuousAlternatingMap.wedge q.1 q.2 b) =
        fun q ↦ (((j.factorial : ℝ) * (l.factorial : ℝ))⁻¹) *
          ∑ σ : Equiv.Perm (Fin (j + l)), (Equiv.Perm.sign σ : ℝ) *
            (q.1 (fun i ↦ b (σ (Fin.castAdd l i))) *
             q.2 (fun i ↦ b (σ (Fin.natAdd j i)))) := by
      ext1 q
      rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
      simp only [ContinuousLinearMap.mul_apply', Units.smul_def, zsmul_eq_mul, smul_eq_mul]
    rw [hsum]
    refine Continuous.const_mul (continuous_finset_sum' Finset.univ _ fun σ _ ↦
      Continuous.const_mul (Continuous.mul ?_ ?_) _) _
    · exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) ℝ
        (fun i ↦ b (σ (Fin.castAdd l i)))).comp
        (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)).continuous).comp continuous_fst
    · exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin l ↦ E) ℝ
        (fun i ↦ b (σ (Fin.natAdd j i)))).comp
        (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)).continuous).comp continuous_snd
  have hmeas_g : AEStronglyMeasurable
      (φ.signedInChartAt b p (fun _ ↦ 1)) (b.addHaar.restrict ((extChartAt I p) '' u p)) := by
    refine (hF_cont.comp_aestronglyMeasurable (haesm_α.prodMk haesm_β)).congr
      ((ae_restrict_iff' him_meas).2 (ae_of_all _ fun y hy ↦ ?_))
    have hyt : y ∈ (extChartAt I p).target :=
      ((image_mono hu_sub').trans (extChartAt I p).image_source_eq_target.subset) hy
    rw [φ.signedInChartAt_apply, dite_eq_left hyt]
    simp only [Units.val_one, Int.cast_one, one_mul]
    let w : Fin (j + l) → TangentSpace I ((extChartAt I p).symm y) :=
      fun i ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) y (b i)
    have h1 : (φ.inChartAt p y) b = (φ ((extChartAt I p).symm y)) w :=
      RoughForm.inChartAt_apply φ p y b
    have h2 : ((α.inChartAt p y).wedge (β.inChartAt p y)) b =
        (φ ((extChartAt I p).symm y)) w := by
      rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
      dsimp only [φ]
      rw [RoughForm.wedge_apply]
      refine congrArg (fun x ↦ (((j.factorial : ℝ) * (l.factorial : ℝ))⁻¹) • x)
        (Finset.sum_congr rfl fun σ _ ↦ congrArg (Equiv.Perm.sign σ • ·) ?_)
      simp only [ContinuousLinearMap.mul_apply']
      rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply]
    rw [h1, h2]
  let e := trivializationAt E (TangentSpace I) p
  have hcont_frame : ∀ i : Fin (j + l),
      ContinuousOn (fun x : M ↦ ‖e.symmL ℝ x (b i)‖) (closure (u p)) := by
    intro i
    have hloc_c : ContinuousOn (fun x : M ↦ TotalSpace.mk' E x (e.symmL ℝ x (b i))) e.baseSet := by
      have h1 : ContinuousOn (fun x : M ↦ TotalSpace.mk' E x (e.symm x (b i))) e.baseSet :=
        e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
          (fun x hx ↦ ⟨hx, mem_univ _⟩)
      exact h1.congr fun x hx ↦ by rw [e.symmL_apply hx]
    have hnorm_c : ContinuousOn (fun x : M ↦ ‖e.symmL ℝ x (b i)‖) e.baseSet :=
      (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp_continuousOn hloc_c
    exact hnorm_c.mono (by simpa [e, extChartAt_source] using hu_sub p)
  obtain ⟨C_f, hCf0, hCf⟩ : ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ i : Fin (j + l), ∀ x ∈ closure (u p),
      ‖e.symmL ℝ x (b i)‖ ≤ C_f := by
    rcases isEmpty_or_nonempty (Fin (j + l)) with hem | hne
    · exact ⟨0, le_rfl, fun i ↦ isEmptyElim i⟩
    · rcases (closure (u p)).eq_empty_or_nonempty with hce | hcne
      · exact ⟨0, le_rfl, fun _ x hx ↦ (hce ▸ hx).elim⟩
      · choose Cf hCf using fun i : Fin (j + l) ↦
          (hu_comp p).exists_bound_of_continuousOn (hcont_frame i)
        refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max (Cf i) 0),
          le_trans (le_max_right _ _)
            (Finset.le_sup' (fun i ↦ max (Cf i) 0) (Finset.mem_univ hne.some)),
          fun i x hx ↦ ?_⟩
        have h1 := hCf i x hx
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans ((le_max_left _ _).trans (Finset.le_sup' (fun i ↦ max (Cf i) 0)
          (Finset.mem_univ i)))
  have hcont_β : Continuous (fun x : M ↦ alternatingFormNorm l (β x)) :=
    continuous_alternatingFormNorm_of_isSmoothForm hβ
  obtain ⟨Cβ, hCβ⟩ := (hu_comp p).exists_bound_of_continuousOn hcont_β.continuousOn
  obtain ⟨m_d, hm_d, hdens⟩ : ∃ m_d : ℝ, 0 < m_d ∧ ∀ x ∈ closure (u p),
      m_d ≤ chartVolumeDensity (I := I) p x := by
    rcases (closure (u p)).eq_empty_or_nonempty with hce | hcne
    · exact ⟨1, one_pos, fun x hx ↦ (hce ▸ hx).elim⟩
    · have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
      have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
        IsContinuousRiemannianBundle.toIsContMDiffZero
      have hcont_d : ContinuousOn (chartVolumeDensity (I := I) p) (closure (u p)) :=
        (contMDiffOn_chartVolumeDensity (I := I) (n := 0) p).continuousOn.mono
          (by simpa [e, extChartAt_source] using hu_sub p)
      obtain ⟨x_min, hx_min, hmin⟩ := (hu_comp p).exists_isMinOn hcne hcont_d
      exact ⟨chartVolumeDensity (I := I) p x_min,
        chartVolumeDensity_pos p (by simpa [e, extChartAt_source] using hu_sub p hx_min),
        fun x hx ↦ hmin hx⟩
  let C_α : ℝ := ‖(alternatingFormEquiv E j).toContinuousLinearMap‖
  let C_β : ℝ := ‖(alternatingFormEquiv E l).toContinuousLinearMap‖
  let C_w : ℝ := ((j.factorial : ℝ) * (l.factorial : ℝ))⁻¹ * ((j + l).factorial : ℝ)
  let C_tot : ℝ := C_w * (C_α * (C_β * (max Cβ 0)) * C_f ^ (j + l))
  have hCtot_nn : 0 ≤ C_tot := by positivity
  have hbound : ∀ x ∈ u p,
      ‖φ.signedInChartAt b p (fun _ ↦ 1) (extChartAt I p x)‖ ≤
        C_tot * ‖RoughForm.toModelExterior α x‖ := by
    intro x hx
    have hx' : x ∈ (extChartAt I p).source := hu_sub' hx
    have hy' : extChartAt I p x ∈ (extChartAt I p).target := (extChartAt I p).map_source hx'
    rw [φ.signedInChartAt_apply, dite_eq_left hy', roughForm_inChartAt_extChartAt φ p hx']
    simp only [Units.val_one, Int.cast_one, one_mul]
    dsimp only [φ]
    rw [RoughForm.wedge_apply]
    simp only [Units.smul_def]
    have hvec : ∀ i : Fin (j + l), ‖e.symmL ℝ x (b i)‖ ≤ C_f := fun i ↦
      hCf i x (subset_closure hx)
    have hα_pt := norm_roughForm_le_opNorm_toModelExterior α x
    have hβ_pt : ‖β x‖ ≤ C_β * max Cβ 0 := by
      have h1 := norm_roughForm_le_opNorm_toModelExterior β x
      rw [RoughForm.norm_toModelExterior] at h1
      have h2 := hCβ x (subset_closure hx)
      rw [Real.norm_of_nonneg (alternatingFormNorm_nonneg l (β x))] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (le_max_left Cβ 0)) (norm_nonneg _))
    have hterm : ∀ σ : Equiv.Perm (Fin (j + l)),
        ‖(Equiv.Perm.sign σ : ℤ) •
          (α x (fun i ↦ e.symmL ℝ x (b (σ (Fin.castAdd l i)))) *
          β x (fun i ↦ e.symmL ℝ x (b (σ (Fin.natAdd j i)))))‖ ≤
          (C_α * ‖RoughForm.toModelExterior α x‖) * (C_β * max Cβ 0) * C_f ^ (j + l) := by
      intro σ
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, norm_mul]
      have hs1 : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs1, one_mul, norm_mul]
      have ha1 := (ContinuousAlternatingMap.le_opNorm (α x) _).trans
        (mul_le_mul_of_nonneg_left
          (finset_prod_le_prod Finset.univ
            (fun i : Fin j ↦ ‖e.symmL ℝ x (b (σ (Fin.castAdd l i)))‖) (fun _ ↦ C_f)
            (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hvec _))
          (norm_nonneg _))
      have hb1 := (ContinuousAlternatingMap.le_opNorm (β x) _).trans
        (mul_le_mul_of_nonneg_left
          (finset_prod_le_prod Finset.univ
            (fun i : Fin l ↦ ‖e.symmL ℝ x (b (σ (Fin.natAdd j i)))‖) (fun _ ↦ C_f)
            (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hvec _))
          (norm_nonneg _))
      simp only [Finset.prod_const, Finset.card_fin] at ha1 hb1
      calc ‖α x _‖ * ‖β x _‖
          ≤ (‖α x‖ * C_f ^ j) * (‖β x‖ * C_f ^ l) :=
            mul_le_mul ha1 hb1 (norm_nonneg _) (by positivity)
        _ ≤ (C_α * ‖RoughForm.toModelExterior α x‖ * C_f ^ j) * (C_β * max Cβ 0 * C_f ^ l) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hα_pt (by positivity))
              (mul_le_mul_of_nonneg_right hβ_pt (by positivity)) (by positivity) (by positivity)
        _ = (C_α * ‖RoughForm.toModelExterior α x‖) * (C_β * max Cβ 0) * C_f ^ (j + l) := by
            rw [pow_add]; ring
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun σ _ ↦ hterm σ)) (by positivity)).trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, C_tot, C_w]
    ring
  have hint_α_closure : IntegrableOn (fun x ↦ RoughForm.toModelExterior α x) (closure (u p))
      (riemannianVolume I M) :=
    hα.integrableOn_isCompact (hu_comp p)
  have hhaar : b.addHaar = b.addHaar fb.parallelepiped • fb.addHaar := by
    rw [fb.addHaar_def]
    exact Measure.addHaarMeasure_unique b.addHaar fb.parallelepiped
  have hhaar_lt : b.addHaar fb.parallelepiped < ∞ :=
    fb.parallelepiped.isCompact.measure_lt_top
  have hlintegral_lt :
      ∫⁻ y in (extChartAt I p) '' u p, ‖φ.signedInChartAt b p (fun _ ↦ 1) y‖ₑ ∂b.addHaar < ∞ := by
    have hle_lint :
        ∫⁻ y in (extChartAt I p) '' u p, ‖φ.signedInChartAt b p (fun _ ↦ 1) y‖ₑ ∂b.addHaar ≤
        b.addHaar fb.parallelepiped * (ENNReal.ofReal (C_tot * m_d⁻¹) *
          ∫⁻ x in closure (u p), ‖RoughForm.toModelExterior α x‖ₑ ∂riemannianVolume I M) := by
      have hu_chart : u p ⊆ (chartAt H p).source := by
        simpa only [extChartAt_source] using hu_sub'
      have h1 :
          ∫⁻ y in (extChartAt I p) '' u p, ‖φ.signedInChartAt b p (fun _ ↦ 1) y‖ₑ ∂b.addHaar ≤
          ∫⁻ y in (extChartAt I p) '' u p,
            ENNReal.ofReal (chartVolumeDensity (I := I) p ((extChartAt I p).symm y)) *
              (ENNReal.ofReal (C_tot * m_d⁻¹) *
                ‖RoughForm.toModelExterior α ((extChartAt I p).symm y)‖ₑ) ∂b.addHaar := by
        refine setLIntegral_mono' him_meas ?_
        rintro y ⟨x, hx, rfl⟩
        have hx' : x ∈ (extChartAt I p).source := hu_sub' hx
        rw [(extChartAt I p).left_inv hx']
        have hhd : 1 ≤ ENNReal.ofReal (chartVolumeDensity (I := I) p x) * ENNReal.ofReal m_d⁻¹ := by
          rw [← ENNReal.ofReal_mul (chartVolumeDensity_nonneg p x), ENNReal.one_le_ofReal,
            ← div_eq_mul_inv, one_le_div hm_d]
          exact hdens x (subset_closure hx)
        have hb1 : ‖φ.signedInChartAt b p (fun _ ↦ 1) (extChartAt I p x)‖ₑ ≤
            ENNReal.ofReal C_tot * ‖RoughForm.toModelExterior α x‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hCtot_nn]
          exact ENNReal.ofReal_le_ofReal (hbound x hx)
        calc ‖φ.signedInChartAt b p (fun _ ↦ 1) (extChartAt I p x)‖ₑ
            ≤ ENNReal.ofReal C_tot * ‖RoughForm.toModelExterior α x‖ₑ := hb1
          _ = 1 * (ENNReal.ofReal C_tot * ‖RoughForm.toModelExterior α x‖ₑ) := (one_mul _).symm
          _ ≤ (ENNReal.ofReal (chartVolumeDensity (I := I) p x) * ENNReal.ofReal m_d⁻¹) *
              (ENNReal.ofReal C_tot * ‖RoughForm.toModelExterior α x‖ₑ) :=
              mul_le_mul_of_nonneg_right hhd bot_le
          _ = ENNReal.ofReal (chartVolumeDensity (I := I) p x) *
              (ENNReal.ofReal (C_tot * m_d⁻¹) * ‖RoughForm.toModelExterior α x‖ₑ) := by
              rw [ENNReal.ofReal_mul hCtot_nn]; ring
      refine h1.trans ?_
      conv_lhs => rw [hhaar, Measure.restrict_smul, lintegral_smul_measure]
      rw [← setLIntegral_riemannianVolume_of_subset hu_chart (hu_open p).measurableSet
        (fun x ↦ ENNReal.ofReal (C_tot * m_d⁻¹) * ‖RoughForm.toModelExterior α x‖ₑ),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (lintegral_mono_set subset_closure) bot_le) bot_le
    exact hle_lint.trans_lt (ENNReal.mul_lt_top hhaar_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      hint_α_closure.2))
  exact ⟨hmeas_g, hlintegral_lt⟩

lemma integralTopForm_congr_ae
    {n : ℕ} (o : Manifold.Orientation I M (Fin n))
    {φ₁ φ₂ : RoughForm I M ℝ n}
    (hc₁ : IsCompact (_root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) φ₁))
    (hc₂ : IsCompact (_root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) φ₂))
    (hφ : ∀ᵐ x ∂riemannianVolume I M, φ₁ x = φ₂ x) :
    integralTopForm o φ₁ = integralTopForm o φ₂ := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  have hae_chart : ∀ (b : Module.Basis (Fin n) ℝ E) (α : M),
      (φ₁.signedInChartAt b α (fun _ ↦ 1)) =ᵐ[b.addHaar]
        (φ₂.signedInChartAt b α (fun _ ↦ 1)) := by
    intro b α
    let S : Set M := {x : M | φ₁ x ≠ φ₂ x}
    have hSp : b.addHaar ((extChartAt I α) '' (S ∩ (extChartAt I α).source)) = 0 :=
      (riemannianVolume_eq_zero_iff_image_of_subset inter_subset_right b.addHaar).mp
        (measure_mono_null inter_subset_left (ae_iff.mp hφ))
    filter_upwards [compl_mem_ae_iff.mpr hSp] with y hy
    by_cases hyt : y ∈ (extChartAt I α).target
    · have hx_src : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
        (extChartAt I α).map_target hyt
      have hφ_eq : φ₁ ((extChartAt I α).symm y) = φ₂ ((extChartAt I α).symm y) := by
        by_contra hne
        exact hy ⟨(extChartAt I α).symm y, ⟨hne, hx_src⟩, (extChartAt I α).right_inv hyt⟩
      rw [RoughForm.signedInChartAt_apply, dite_eq_left hyt,
        RoughForm.signedInChartAt_apply, dite_eq_left hyt,
        RoughForm.inChartAt_apply, RoughForm.inChartAt_apply, hφ_eq]
    · rw [RoughForm.signedInChartAt_apply, dite_eq_right hyt,
        RoughForm.signedInChartAt_apply, dite_eq_right hyt]
  by_cases hi₁ : IntegrableTopForm φ₁
  · have hi₂ : IntegrableTopForm φ₂ := by
      rw [integrableTopForm_iff] at hi₁ ⊢
      obtain ⟨_, ⟨b₀⟩, hi₁'⟩ := hi₁
      exact ⟨hc₂, ⟨b₀⟩, fun b α ↦ (hi₁' b α).congr (hae_chart b α)⟩
    obtain ⟨l, rfl⟩ := o.exists_lift
    let b := Module.finBasisOfFinrankEq ℝ E (by simpa using l.card_eq.symm)
    obtain ⟨m, α, u, _, hu, hcov⟩ := exists_finite_precompact_chart_cover (I := I) (hc₁.union hc₂)
    rw [integralTopForm_eq_sum_disjointed_chart_integrals l φ₁ hi₁ b α u
      (fun i ↦ (hu i).1) (fun i ↦ (hu i).2.1) (subset_union_left.trans hcov),
      integralTopForm_eq_sum_disjointed_chart_integrals l φ₂ hi₂ b α u
      (fun i ↦ (hu i).1) (fun i ↦ (hu i).2.1) (subset_union_right.trans hcov)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpiece_meas : IsChartMeasurable I (disjointed u i) := by
      rw [disjointed_apply]
      have ho : IsOpen ((Finset.Iio i).sup u) := by
        rw [Finset.sup_set_eq_biUnion]
        exact isOpen_biUnion fun j _ ↦ (hu j).1
      exact (hu i).1.isChartMeasurable.diff ho.isChartMeasurable
    refine setIntegral_congr_ae
      (hpiece_meas.image_extChartAt (α i) (disjointed_subset u i |>.trans (hu i).2.1))
      ?_
    filter_upwards [hae_chart b (α i)] with y hy _
    by_cases hyt : y ∈ (extChartAt I (α i)).target
    · rw [RoughForm.signedInChartAt_apply, dite_eq_left hyt,
        RoughForm.signedInChartAt_apply, dite_eq_left hyt] at hy ⊢
      simp only [Units.val_one, Int.cast_one, one_mul] at hy
      rw [hy]
    · rw [RoughForm.signedInChartAt_apply, dite_eq_right hyt,
        RoughForm.signedInChartAt_apply, dite_eq_right hyt]
  · have hi₂ : ¬ IntegrableTopForm φ₂ := fun hi₂ ↦ hi₁ <| by
      rw [integrableTopForm_iff] at hi₂ ⊢
      obtain ⟨_, ⟨b₀⟩, hi₂'⟩ := hi₂
      exact ⟨hc₁, ⟨b₀⟩, fun b α ↦ (hi₂' b α).congr (hae_chart b α).symm⟩
    rw [integralTopForm_eq_zero_of_not_integrable o φ₁ hi₁,
      integralTopForm_eq_zero_of_not_integrable o φ₂ hi₂]

end ManifoldMeasure

end FormSobolev
