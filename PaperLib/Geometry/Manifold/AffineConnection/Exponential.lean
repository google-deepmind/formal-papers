module

public import TauCeti.Geometry.Manifold.IntegralCurve.Flow
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration

import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.FiberBundle.Separation

/-!
# Affine Geodesic Spray, Maximal Geodesics, and the Affine Exponential Map

This module develops the geodesic spray, maximal geodesics, smooth geodesic flow, and exponential
map of an arbitrary smooth affine connection `cov : CovariantDerivative I E (TangentSpace I : M →
Type _)` on a finite-dimensional smooth real manifold `M` (requiring neither a Riemannian or
pseudo-Riemannian metric nor torsion-freeness, and charting `TangentSpace I p` over `𝓘(ℝ, E)`
without choosing any fibre norm).

## Main declarations

- `PaperLib.Manifold.IsAffineGeodesicOn`, `PaperLib.Manifold.IsAffineGeodesic`,
  `PaperLib.Manifold.IsAffineGeodesicOnFrom`: geodesic predicates for an affine connection `cov`.
- `PaperLib.Manifold.affineSpray`, `PaperLib.Manifold.contMDiff_infty_affineSpray`,
  `PaperLib.Manifold.IsAffineGeodesicOn.contMDiffOn_infty`: smooth spray and `C^∞` bootstrap.
- `PaperLib.Manifold.affineGeodesicInterval`, `PaperLib.Manifold.maximalAffineGeodesic`,
  `PaperLib.Manifold.contMDiffOn_maximalAffineGeodesic`: maximal interval, geodesic, and
  smooth flow.
- `PaperLib.Manifold.affineExpDomain`, `PaperLib.Manifold.affineExp`,
  `PaperLib.Manifold.mfderiv_affineExp_zero`,
  `PaperLib.Manifold.isLocalDiffeomorphAt_affineExp_zero`,
  `PaperLib.Manifold.variationField_affineRadialVariation`: affine exponential map and variations.

## References

- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, 1963, Ch. III, §§6–8.
- J. M. Lee, *Introduction to Riemannian Manifolds*, GTM 176, Springer, 2018, Chapters 4–5.
* Chengjie Yu, *Canonical connection and a geometric proof of the Frobenius theorem*,
  arXiv:2504.19092 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Filter Manifold Module Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace PaperLib.Manifold

namespace TangentSpaceManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Canonical chart on `TangentSpace I p` modeled on `E` via `tangentSpaceCastModel I p`. -/
scoped instance instChartedSpaceTangentSpace (p : M) :
    ChartedSpace E (TangentSpace I p) :=
  (tangentSpaceCastModel I p).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)

/-- Each tangent space `TangentSpace I p` is a `C^n` manifold modeled on `𝓘(ℝ, E)`. -/
scoped instance instIsManifoldTangentSpace {n : ℕ∞ω} (p : M) :
    IsManifold 𝓘(ℝ, E) n (TangentSpace I p) where
  compatible {e e'} he he' := by
    obtain rfl := OpenPartialHomeomorph.singletonChartedSpace_mem_atlas_eq _ _ e he
    obtain rfl := OpenPartialHomeomorph.singletonChartedSpace_mem_atlas_eq _ _ e' he'
    have hid : (tangentSpaceCastModel I p).toHomeomorph.toOpenPartialHomeomorph.symm ≫ₕ
        (tangentSpaceCastModel I p).toHomeomorph.toOpenPartialHomeomorph =
        OpenPartialHomeomorph.refl E := by ext x <;> simp
    exact hid ▸ (contDiffGroupoid n 𝓘(ℝ, E)).id_mem

end TangentSpaceManifold

open scoped TangentSpaceManifold

section TangentSpaceCast
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem contMDiff_tangentSpaceCastModel {n : ℕ∞ω} (p : M) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (tangentSpaceCastModel I p) :=
  contMDiff_iff.2 ⟨(tangentSpaceCastModel I p).continuous,
    fun _ _ ↦ contDiffOn_id.congr fun _ _ ↦ by simp [extChartAt]⟩

private theorem contMDiff_tangentSpaceCastModel_symm {n : ℕ∞ω} (p : M) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (tangentSpaceCastModel I p).symm :=
  contMDiff_iff.2 ⟨(tangentSpaceCastModel I p).symm.continuous,
    fun _ _ ↦ contDiffOn_id.congr fun _ _ ↦ by simp [extChartAt]⟩

private theorem hasMFDerivAt_tangentSpaceCastModel_symm (p : M) (u : E) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (tangentSpaceCastModel I p).symm u
      ((tangentSpaceCastModel 𝓘(ℝ, E) u).trans
        (tangentSpaceCastModel 𝓘(ℝ, E) ((tangentSpaceCastModel I p).symm u)).symm
      ).toContinuousLinearMap := by
  refine ⟨(tangentSpaceCastModel I p).symm.continuous.continuousAt, ?_⟩
  have hid : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) u (tangentSpaceCastModel I p).symm = id := by
    ext y; simp [writtenInExtChartAt, extChartAt]
  let q := (tangentSpaceCastModel I p).symm u
  let L := ((tangentSpaceCastModel 𝓘(ℝ, E) u).trans
    (tangentSpaceCastModel 𝓘(ℝ, E) q).symm).toContinuousLinearMap
  have hf : (tangentSpaceCastModel 𝓘(ℝ, E) q).toContinuousLinearMap ∘L
      (L ∘L (tangentSpaceCastModel 𝓘(ℝ, E) u).symm.toContinuousLinearMap) =
      ContinuousLinearMap.id ℝ E := by ext; rfl
  rw [hid]
  simpa only [modelWithCornersSelf_coe, range_id, ext_chart_model_space_apply, id_eq] using
    (hasFDerivAt_id u).hasFDerivWithinAt.congr_fderiv hf.symm
end TangentSpaceCast

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### 1. Affine geodesic predicates and reparametrization -/

/-- **An affine geodesic on `s`**: a `C²` curve on a `UniqueDiffOn` set `s` whose covariant
acceleration within `s` for `cov` vanishes. -/
structure IsAffineGeodesicOn (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (s : Set ℝ) : Prop where
  /-- The parameter set has unique derivatives. -/
  uniqueDiffOn : UniqueDiffOn ℝ s
  /-- The curve is `C²` on `s`. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s
  /-- The covariant acceleration within `s` vanishes at every parameter in `s`. -/
  accelerationWithin_eq_zero : ∀ r ∈ s, accelerationWithin cov γ s r = 0

/-- **An all-time affine geodesic**: a curve that is an affine geodesic on `Set.univ`. -/
def IsAffineGeodesic (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) : Prop := IsAffineGeodesicOn cov γ univ

/-- **An affine geodesic with initial data `(p, v)`** on `s` containing `0`. -/
structure IsAffineGeodesicOnFrom (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (s : Set ℝ) (p : M) (v : TangentSpace I p) : Prop where
  /-- The curve is an affine geodesic for `cov` on `s`. -/
  isAffineGeodesicOn : IsAffineGeodesicOn cov γ s
  /-- Zero belongs to `s`. -/
  zero_mem : (0 : ℝ) ∈ s
  /-- At `0`, the bundled base point and velocity equal `(p, v)`. -/
  initial_eq : TotalSpace.mk' E (γ 0) (curveVelocityWithin I γ s 0) = TotalSpace.mk' E p v

/-- A constant curve is an affine geodesic on any set with unique derivatives. -/
theorem isAffineGeodesicOn_const (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (x : M) : IsAffineGeodesicOn cov (fun _ : ℝ ↦ x) s :=
  ⟨hs, contMDiffOn_const, fun r _ ↦ accelerationWithin_const cov x s r⟩

section Predicates
variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {γ : ℝ → M} {s u : Set ℝ} {p : M} {v : TangentSpace I p}

/-- An affine geodesic is differentiable on its parameter set. -/
theorem IsAffineGeodesicOn.mdifferentiableOn (h : IsAffineGeodesicOn cov γ s) :
    MDifferentiableOn 𝓘(ℝ, ℝ) I γ s := h.contMDiffOn.mdifferentiableOn (by norm_num)

/-- An affine geodesic with initial data `(p, v)` starts at `p`. -/
theorem IsAffineGeodesicOnFrom.base_eq (h : IsAffineGeodesicOnFrom cov γ s p v) : γ 0 = p :=
  congrArg TotalSpace.proj h.initial_eq

/-- Initial velocity of `IsAffineGeodesicOnFrom` is heterogeneously equal to `v`. -/
theorem IsAffineGeodesicOnFrom.velocity_heq (h : IsAffineGeodesicOnFrom cov γ s p v) :
    HEq (curveVelocityWithin I γ s 0) v := (TotalSpace.ext_iff.mp h.initial_eq).2

/-- Unrestricted derivative at `0` of an affine geodesic with initial data `(p, v)` on `s ∈ 𝓝 0`. -/
theorem IsAffineGeodesicOnFrom.hasMFDerivAt_zero (h : IsAffineGeodesicOnFrom cov γ s p v)
    (hs : s ∈ 𝓝 (0 : ℝ)) : HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  have hp := h.base_eq; subst p
  have hvel := hasMFDerivWithinAt_curveVelocityWithin
    (h.isAffineGeodesicOn.mdifferentiableOn 0 h.zero_mem)
  rw [eq_of_heq h.velocity_heq] at hvel
  exact hvel.hasMFDerivAt hs

/-- **The affine geodesic equation in a chart**: `u'' + Γ(u', u') = 0` at every `r ∈ s`. -/
theorem isAffineGeodesicOn_iff_chart (hs : UniqueDiffOn ℝ s) :
    IsAffineGeodesicOn cov γ s ↔ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧ ∀ r ∈ s,
      derivWithin (derivWithin (extChartAt I (γ r) ∘ γ) s) s r +
        christoffelMap (finBasis ℝ E)
          (cov.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) (γ r)).baseSet)) (γ r)
          (derivWithin (extChartAt I (γ r) ∘ γ) s r)
          (derivWithin (extChartAt I (γ r) ∘ γ) s r) = 0 :=
  ⟨fun h ↦ ⟨h.contMDiffOn, fun r hr ↦
    (accelerationWithin_eq_zero_iff cov γ h.mdifferentiableOn hr).mp
      (h.accelerationWithin_eq_zero r hr)⟩,
   fun ⟨hc, hchart⟩ ↦ ⟨hs, hc, fun r hr ↦
    (accelerationWithin_eq_zero_iff cov γ (hc.mdifferentiableOn (by norm_num)) hr).mpr
      (hchart r hr)⟩⟩

/-- Being an affine geodesic on `s` depends only on the values of the curve on `s`. -/
theorem IsAffineGeodesicOn.congr {γ' : ℝ → M} (h : IsAffineGeodesicOn cov γ s) (hγ : EqOn γ' γ s) :
    IsAffineGeodesicOn cov γ' s := by
  have hs := h.uniqueDiffOn
  rw [isAffineGeodesicOn_iff_chart hs] at h ⊢
  refine ⟨h.1.congr hγ, fun r hr ↦ ?_⟩
  have h1 : EqOn (derivWithin (extChartAt I (γ r) ∘ γ') s)
      (derivWithin (extChartAt I (γ r) ∘ γ) s) s := fun w hw ↦
    derivWithin_congr (fun q hq ↦ congrArg _ (hγ hq)) (congrArg _ (hγ hw))
  rw [hγ hr, derivWithin_congr h1 (h1 hr), h1 hr]
  exact h.2 r hr

/-- On an open set `s`, `IsAffineGeodesicOn` is `C²` regularity plus vanishing acceleration. -/
theorem isAffineGeodesicOn_iff_of_isOpen (hs : IsOpen s) :
    IsAffineGeodesicOn cov γ s ↔ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧
      ∀ r ∈ s, acceleration cov γ r = 0 := by
  refine ⟨fun h ↦ ⟨h.contMDiffOn, fun r hr ↦ ?_⟩,
    fun ⟨hc, hz⟩ ↦ ⟨hs.uniqueDiffOn, hc, fun r hr ↦ ?_⟩⟩
  · rw [← accelerationWithin_of_mem_nhds cov γ (hs.mem_nhds hr)]
    exact h.accelerationWithin_eq_zero r hr
  · rw [accelerationWithin_of_mem_nhds cov γ (hs.mem_nhds hr)]; exact hz r hr

/-- All-time affine geodesic characterization via unrestricted acceleration. -/
theorem isAffineGeodesic_iff :
    IsAffineGeodesic cov γ ↔ ContMDiff 𝓘(ℝ, ℝ) I 2 γ ∧ ∀ t : ℝ, acceleration cov γ t = 0 := by
  change IsAffineGeodesicOn cov γ univ ↔ _
  rw [isAffineGeodesicOn_iff_of_isOpen isOpen_univ, contMDiffOn_univ]; simp

/-- An affine geodesic remains an affine geodesic under affine reparametrization `t ↦ a * t + b`. -/
theorem IsAffineGeodesicOn.comp_affine (h : IsAffineGeodesicOn cov γ s) (a b : ℝ)
    (hu : UniqueDiffOn ℝ u) (hmaps : MapsTo (fun t : ℝ ↦ a * t + b) u s) :
    IsAffineGeodesicOn cov (γ ∘ fun t : ℝ ↦ a * t + b) u where
  uniqueDiffOn := hu
  contMDiffOn := h.contMDiffOn.comp
    ((by fun_prop : ContDiff ℝ 2 (fun t : ℝ ↦ a * t + b)).contMDiff.contMDiffOn) hmaps
  accelerationWithin_eq_zero t ht := by
    set φ : ℝ → ℝ := fun r ↦ a * r + b
    have hφ (r : ℝ) : HasDerivWithinAt φ a u r :=
      ((hasDerivAt_const_mul a).add_const b).hasDerivWithinAt
    have hd : EqOn (derivWithin φ u) (fun _ ↦ a) u := fun r hr ↦ (hφ r).derivWithin (hu r hr)
    have hsec := differentiableWithinAt_sectionCoord_curveVelocityWithin γ h.uniqueDiffOn
      h.contMDiffOn (hmaps ht) (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    rw [accelerationWithin_comp cov γ hu ht (fun r _ ↦ (hφ r).differentiableWithinAt)
        ((differentiableWithinAt_const a).congr hd (hd ht)) hmaps h.mdifferentiableOn hsec,
      derivWithin_congr hd (hd ht), derivWithin_fun_const,
      h.accelerationWithin_eq_zero (φ t) (hmaps ht)]
    simp

/-- An affine geodesic remains an affine geodesic on any subset with unique derivatives. -/
theorem IsAffineGeodesicOn.mono (h : IsAffineGeodesicOn cov γ s) (hu : UniqueDiffOn ℝ u)
    (hus : u ⊆ s) : IsAffineGeodesicOn cov γ u := by
  simpa [Function.comp_def] using h.comp_affine 1 0 hu (fun t ht ↦ by simpa using hus ht)

/-- Restricting `IsAffineGeodesicOnFrom` to a subset with unique derivatives containing `0`. -/
theorem IsAffineGeodesicOnFrom.mono (h : IsAffineGeodesicOnFrom cov γ s p v)
    (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s) (h0 : (0 : ℝ) ∈ u) : IsAffineGeodesicOnFrom cov γ u p v :=
  ⟨h.isAffineGeodesicOn.mono hu hus, h0, by
    rw [curveVelocityWithin_subset hus (hu 0 h0)
      (h.isAffineGeodesicOn.mdifferentiableOn 0 (hus h0))]
    exact h.initial_eq⟩

/-- Linear rescaling `t ↦ a * t` preserves `p` and scales initial velocity `v` by `a`. -/
theorem IsAffineGeodesicOnFrom.comp_mul_left (h : IsAffineGeodesicOnFrom cov γ s p v) (a : ℝ)
    (hu : UniqueDiffOn ℝ u) (hmaps : MapsTo (fun t : ℝ ↦ a * t) u s) (h0 : (0 : ℝ) ∈ u) :
    IsAffineGeodesicOnFrom cov (γ ∘ fun t : ℝ ↦ a * t) u p (a • v) :=
  ⟨by simpa using h.isAffineGeodesicOn.comp_affine a 0 hu (fun t ht ↦ by simpa using hmaps ht), h0,
   by
    rw [curveVelocityWithin_comp (hasDerivAt_const_mul a).hasDerivWithinAt hmaps
      (h.isAffineGeodesicOn.mdifferentiableOn _ (hmaps h0)) (hu 0 h0),
      Function.comp_apply, mul_zero]
    exact congrArg (fun z : TangentBundle I M ↦ TotalSpace.mk' E z.proj (a • z.snd)) h.initial_eq⟩

/-- Translating an affine geodesic on `Ioo a b` by `u ↦ u + τ` for `τ ∈ Ioo a b`. -/
theorem IsAffineGeodesicOn.isAffineGeodesicOnFrom_comp_add_const {a b τ : ℝ}
    (hγ : IsAffineGeodesicOn cov γ (Ioo a b)) (hτ : τ ∈ Ioo a b) :
    IsAffineGeodesicOnFrom cov (γ ∘ fun u : ℝ ↦ u + τ) (Ioo (a - τ) (b - τ)) (γ τ)
      (curveVelocity I γ τ) := by
  have h0 : (0 : ℝ) ∈ Ioo (a - τ) (b - τ) := ⟨sub_neg.mpr hτ.1, sub_pos.mpr hτ.2⟩
  refine ⟨?_, h0, ?_⟩
  · simpa only [one_mul] using hγ.comp_affine 1 τ (uniqueDiffOn_Ioo _ _)
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · have hd : HasDerivAt (fun u : ℝ ↦ u + τ) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const τ
    have hγτ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (0 + τ) := by
      simpa only [zero_add] using
        (hγ.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hτ)).mdifferentiableAt two_ne_zero
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0), curveVelocity_comp hd hγτ,
      one_smul, Function.comp_apply]
    exact congrArg (fun u : ℝ ↦ TotalSpace.mk' E (γ u) (curveVelocity I γ u)) (zero_add τ)
end Predicates

/-! ### 2. The affine geodesic spray and smoothness of affine geodesics -/

section ExplicitSpray
variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **The affine geodesic spray** of `cov`: `(x, v) ↦ (v, -Γ_x(v, v))` on `TangentBundle I M`. -/
def affineSpray (z : TangentBundle I M) : TangentSpace I.tangent z :=
  (z.snd, -christoffelMap (finBasis ℝ E) (cov.isCovariantDerivativeOn
    (s := (trivializationAt E (TangentSpace I) z.proj).baseSet)) z.proj z.snd z.snd)

/-- Preferred-chart formula for `affineSpray`. -/
theorem affineSpray_apply (z : TangentBundle I M) :
    affineSpray cov z = (z.snd, -christoffelMap (finBasis ℝ E) (cov.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) z.proj).baseSet)) z.proj z.snd z.snd) := by rfl

/-- The affine geodesic spray vanishes along the zero section of `TangentBundle I M`. -/
@[simp] theorem affineSpray_zero (x : M) : affineSpray cov (TotalSpace.mk' E x 0) = 0 := by
  rw [affineSpray_apply]
  change (0, -christoffelMap (finBasis ℝ E) (cov.isCovariantDerivativeOn
    (s := (trivializationAt E (TangentSpace I) x).baseSet)) x 0 0) = (0, 0)
  rw [map_zero, neg_zero]; rfl

private theorem affineSpray_coordChange {x x₀ : M}
    (hx₀ : x ∈ (extChartAt I x₀).source) (u : TangentSpace I x) :
    let A := tangentCoordChange I x x₀ x
    let Γ := christoffelMap (finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet)) x
    let Γ₀ := christoffelMap (finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x
    (A u, mvfderiv I (fun y ↦ tangentCoordChange I x x₀ y u) x u - A (Γ u u)) =
      (A u, -Γ₀ (A u) (A u)) := by
  dsimp only
  rw [christoffelMap_coordChange (finBasis ℝ E) hx₀ u u
    (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
    (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet)), neg_sub]

/-- **Chart compatibility of `affineSpray`** across overlapping tangent-bundle charts. -/
theorem tangentCoordChange_affineSpray {x x₀ : M}
    (hx₀ : x ∈ (extChartAt I x₀).source) (u : TangentSpace I x) :
    tangentCoordChange I.tangent (TotalSpace.mk' E x u) (TotalSpace.mk' E x₀ 0)
        (TotalSpace.mk' E x u) (affineSpray cov (TotalSpace.mk' E x u)) =
      let v := tangentCoordChange I x x₀ x u
      (v, -christoffelMap (finBasis ℝ E) (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x v v) := by
  rw [affineSpray_apply]
  have hT := tangentCoordChange_tangent_apply (I := I) (M := M) hx₀ u
    (-christoffelMap (finBasis ℝ E) (cov.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) x).baseSet)) x u u)
  simp only [continuousLinearMapAt_trivializationAt_self] at hT
  change tangentCoordChange I.tangent (TotalSpace.mk' E x u) (TotalSpace.mk' E x₀ 0)
      (TotalSpace.mk' E x u) (u, -christoffelMap (finBasis ℝ E) (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x u u) = _
  rw [hT]; simpa only [map_neg, ← sub_eq_add_neg] using affineSpray_coordChange cov hx₀ u

private theorem trivializationAt_affineSpray_coord (z₀ z : TangentBundle I M)
    (hz : z.proj ∈ (chartAt H z₀.proj).source) :
    let e := trivializationAt E (TangentSpace I) z₀.proj
    let eT := trivializationAt (E × E) (TangentSpace I.tangent) z₀
    (eT (TotalSpace.mk' (E × E) z (affineSpray cov z))).2 =
      ((e z).2, -christoffelMap (finBasis ℝ E)
        (cov.isCovariantDerivativeOn (s := e.baseSet)) z.proj (e z).2 (e z).2) := by
  dsimp only
  have hbase : z.proj ∈ (extChartAt I z₀.proj).source := (extChartAt_source I z₀.proj).symm ▸ hz
  have hze : z.proj ∈ (trivializationAt E (TangentSpace I) z₀.proj).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hz
  have hzT : z ∈ (trivializationAt (E × E) (TangentSpace I.tangent) z₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact (TangentBundle.mem_chart_source_iff z z₀).2 hz
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hzT,
    ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hze,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hz,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hzT]
  exact tangentCoordChange_affineSpray cov hbase z.snd

/-- **The affine geodesic spray of a smooth affine connection is smooth.** -/
theorem contMDiff_infty_affineSpray [T2Space M] [ContMDiffCovariantDerivative cov ∞] :
    CMDiff ∞ (fun z : TangentBundle I M ↦
      (⟨z, affineSpray cov z⟩ : TangentBundle I.tangent (TangentBundle I M))) := by
  let hman2 : IsManifold I (∞ + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let hvb1 : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro z₀
  let e := trivializationAt E (TangentSpace I) z₀.proj
  let eT := trivializationAt (E × E) (TangentSpace I.tangent) z₀
  rw [eT.contMDiffAt_section_iff (FiberBundle.mem_baseSet_trivializationAt _ _ _)]
  have hz₀e : z₀ ∈ e.source := by
    simpa only [e, TangentBundle.trivializationAt_source, mem_preimage] using
      mem_chart_source H z₀.proj
  have hv : ContMDiffOn I.tangent 𝓘(ℝ, E) ∞ (fun z ↦ (e z).2) e.source :=
    fun z hz ↦ (e.contMDiffOn z hz).snd
  have hproj : ContMDiffOn I.tangent I ∞ (fun z : TangentBundle I M ↦ z.proj) e.source :=
    Bundle.contMDiffOn_proj (E := fun x : M ↦ TangentSpace I x)
  have hmaps : MapsTo (fun z : TangentBundle I M ↦ z.proj) e.source e.baseSet := fun z hz ↦ by
    simpa only [e, TangentBundle.trivializationAt_source, mem_preimage,
      TangentBundle.trivializationAt_baseSet] using hz
  have hcovOn : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) e.open_baseSet
  have hΓ := (contMDiffOn_christoffelMap (finBasis ℝ E)
    (cov.isCovariantDerivativeOn (s := e.baseSet))).comp hproj hmaps
  have hneg : ContMDiffOn I.tangent 𝓘(ℝ, E) ∞
      (fun z : TangentBundle I M ↦ -christoffelMap (finBasis ℝ E)
        (cov.isCovariantDerivativeOn (s := e.baseSet)) z.proj (e z).2 (e z).2) e.source :=
    ((-ContinuousLinearMap.id ℝ E).contDiff (n := ∞)).contMDiff.comp_contMDiffOn
      ((hΓ.clm_apply hv).clm_apply hv)
  have hcoord : ContMDiffOn I.tangent 𝓘(ℝ, E × E) ∞
      (fun z : TangentBundle I M ↦ ((e z).2, -christoffelMap (finBasis ℝ E)
        (cov.isCovariantDerivativeOn (s := e.baseSet)) z.proj (e z).2 (e z).2)) e.source :=
    (contMDiffOn_prod_module_iff _).2 ⟨hv, hneg⟩
  refine (hcoord z₀ hz₀e).contMDiffAt (e.open_source.mem_nhds hz₀e) |>.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hz₀e] with z hz
  exact trivializationAt_affineSpray_coord cov z₀ z
    (by simpa only [e, TangentBundle.trivializationAt_source, mem_preimage] using hz)

private theorem contMDiff_one_affineSpray [T2Space M] [ContMDiffCovariantDerivative cov ∞] :
    CMDiff 1 (fun z : TangentBundle I M ↦
      (⟨z, affineSpray cov z⟩ : TangentBundle I.tangent (TangentBundle I M))) :=
  (contMDiff_infty_affineSpray cov).of_le (by simp)
end ExplicitSpray

section ImplicitSpray
variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- At `t ∈ s`, the velocity lift of a `C²` curve solves the spray ODE iff its covariant
acceleration within `s` vanishes at `t`. -/
theorem hasMFDerivWithinAt_curveVelocityLiftWithin_iff_affine {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (ht : t ∈ s) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I.tangent (curveVelocityLiftWithin I γ s) s t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (affineSpray cov (curveVelocityLiftWithin I γ s t))) ↔
      accelerationWithin cov γ s t = 0 := by
  have hxbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hγd : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s := hγ.mdifferentiableOn (by norm_num)
  rw [affineSpray_apply, curveVelocityLiftWithin_snd, curveVelocityLiftWithin_proj,
    accelerationWithin_eq_zero_iff cov γ hγd ht,
    derivWithin_extChartAt_comp_curve (hγd t ht).continuousWithinAt]
  have hsec : (fun r ↦ (trivializationAt E (TangentSpace I) (γ t)
      (curveVelocityLiftWithin I γ s r)).2) =ᶠ[𝓝[s] t]
      derivWithin (extChartAt I (γ t) ∘ γ) s := by
    filter_upwards [(hγd t ht).continuousWithinAt.preimage_mem_nhdsWithin
        ((trivializationAt E (TangentSpace I) (γ t)).open_baseSet.mem_nhds hxbase),
      sectionCoord_curveVelocityWithin_eventuallyEq γ hγd ht hxbase] with r hr hr'
    rw [← hr', curveVelocityLiftWithin_apply, sectionCoord_apply]
    exact (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hr _).symm
  have hcont := ContMDiffOn.continuousOn_curveVelocityLiftWithin (hγ.of_le one_le_two)
    hs.uniqueMDiffOn t ht
  refine (hasMFDerivWithinAt_totalSpace_curve_iff
    (F := E) (V := fun x : M ↦ TangentSpace I x)).trans ((and_iff_right hcont).trans ?_)
  simp only [curveVelocityLiftWithin_proj]
  refine (and_iff_right (hasDerivWithinAt_extChartAt_comp_curve
    (hasMFDerivWithinAt_curveVelocityWithin (hγd t ht)))).trans <|
    (hsec.hasDerivWithinAt_iff_of_mem ht).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h.derivWithin (hs t ht), neg_add_cancel]
  · rw [← eq_neg_of_add_eq_zero_left h]
    exact hasDerivWithinAt_derivWithin_extChartAt_comp_curve (hγ t ht) hs ht

/-- Velocity lifts of `C²` curves on `s` are integral curves of `affineSpray cov` iff the base
curves are affine geodesics on `s`. -/
theorem isMIntegralCurveOn_curveVelocityLiftWithin_iff_affine {γ : ℝ → M} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) :
    IsMIntegralCurveOn (curveVelocityLiftWithin I γ s) (affineSpray cov) s ↔
      IsAffineGeodesicOn cov γ s :=
  ⟨fun h ↦ ⟨hs, hγ, fun r hr ↦
      (hasMFDerivWithinAt_curveVelocityLiftWithin_iff_affine hs hγ hr).1 (h r hr)⟩,
   fun h r hr ↦ (hasMFDerivWithinAt_curveVelocityLiftWithin_iff_affine hs hγ hr).2
      (h.accelerationWithin_eq_zero r hr)⟩

/-- Every integral curve of `affineSpray cov` on `s` equals the velocity lift of its base
projection at points of unique differentiability. -/
theorem eq_curveVelocityLiftWithin_of_isMIntegralCurveOn_affine
    {z : ℝ → TangentBundle I M} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (h : IsMIntegralCurveOn z (affineSpray cov) s) (ht : t ∈ s) :
    z t = curveVelocityLiftWithin I (fun r ↦ (z r).proj) s t := by
  have hproj : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (fun r ↦ (z r).proj) s t :=
    (Bundle.mdifferentiableAt_proj (fun x : M ↦ TangentSpace I x)).comp_mdifferentiableWithinAt t
      (h t ht).mdifferentiableWithinAt
  have hd := (hasMFDerivWithinAt_totalSpace_curve_iff
    (F := E) (V := fun x : M ↦ TangentSpace I x) (IB := I) (z := z) (a := (z t).snd)
    (b := -christoffelMap (finBasis ℝ E)
      (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) (z t).proj).baseSet)) (z t).proj
      (z t).snd (z t).snd)).1 (h t ht)
  rw [curveVelocityLiftWithin_apply,
    (derivWithin_extChartAt_comp_curve hproj.continuousWithinAt).symm.trans (hd.2.1.derivWithin hs)]

/-- **Every integral curve of `affineSpray cov` projects to an affine geodesic.** -/
theorem isAffineGeodesicOn_proj_of_isMIntegralCurveOn [I.Boundaryless] [T2Space M]
    [ContMDiffCovariantDerivative cov ∞] {z : ℝ → TangentBundle I M} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hz : IsMIntegralCurveOn z (affineSpray cov) s) :
    IsAffineGeodesicOn cov (fun t ↦ (z t).proj) s := by
  have hz2 := contMDiffOn_two_of_isMIntegralCurveOn hz
    (fun _ _ ↦ (contMDiff_one_affineSpray cov).contMDiffAt)
  have hbase : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (fun t ↦ (z t).proj) s :=
    (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x)
      (IB := I) (n := (2 : ℕ∞ω))).comp_contMDiffOn hz2
  exact (isMIntegralCurveOn_curveVelocityLiftWithin_iff_affine hs hbase).1
    (hz.congr fun t ht ↦
      (eq_curveVelocityLiftWithin_of_isMIntegralCurveOn_affine (hs t ht) hz ht).symm)

/-- **Geodesics of a smooth affine connection are smooth** on any `UniqueDiffOn` set `s`. -/
theorem IsAffineGeodesicOn.contMDiffOn_infty [I.Boundaryless] [T2Space M]
    [ContMDiffCovariantDerivative cov ∞] {γ : ℝ → M} {s : Set ℝ}
    (h : IsAffineGeodesicOn cov γ s) : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s := by
  refine _root_.contMDiffOn_infty.2 fun n ↦ ?_
  let hman1 : IsManifold I ((n + 1 : ℕ) + 1) M :=
    IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  let hman2 : IsManifold I (n + 1 : ℕ) M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  let hvb : ContMDiffVectorBundle (n + 1 : ℕ) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hlift := (isMIntegralCurveOn_curveVelocityLiftWithin_iff_affine
    h.uniqueDiffOn h.contMDiffOn).2 h
  have hspray : CMDiff n (fun z : TangentBundle I M ↦
      (⟨z, affineSpray cov z⟩ : TangentBundle I.tangent (TangentBundle I M))) :=
    (contMDiff_infty_affineSpray cov).of_le (by exact_mod_cast le_top)
  have hreg := contMDiffOn_succ_of_isMIntegralCurveOn n hlift
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) (fun _ _ ↦ hspray.contMDiffAt)
  exact (contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin h.uniqueDiffOn
    h.mdifferentiableOn hreg).of_le (by exact_mod_cast Nat.le_add_right n 2)
end ImplicitSpray

/-! ### 3. Maximal affine geodesics and smooth geodesic flow -/

/-- **The maximal affine geodesic interval** for initial data `(p, v)`. -/
def affineGeodesicInterval (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : M) (v : TangentSpace I p) : Set ℝ :=
  {t | ∃ γ a b, IsAffineGeodesicOnFrom cov γ (Ioo a b) p v ∧ t ∈ Ioo a b}

/-- **The maximal affine geodesic** with initial data `(p, v)`, junk-valued at `p` off its maximal
interval. -/
def maximalAffineGeodesic (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : M) (v : TangentSpace I p) (t : ℝ) : M :=
  (maximalIntegralCurve (affineSpray cov) (TotalSpace.mk' E p v) t).proj

/-- Defining formula for `maximalAffineGeodesic`. -/
theorem maximalAffineGeodesic_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    maximalAffineGeodesic cov p v t =
      (maximalIntegralCurve (affineSpray cov) (TotalSpace.mk' E p v) t).proj := by rfl

/-- At time `0`, `maximalAffineGeodesic` equals its base point `p`. -/
@[simp] theorem maximalAffineGeodesic_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (p : M) (v : TangentSpace I p) :
    maximalAffineGeodesic cov p v 0 = p := by
  rw [maximalAffineGeodesic_def, maximalIntegralCurve_zero]

section BasicInterval
variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {p : M} {v : TangentSpace I p}

/-- The maximal affine geodesic interval is open in `ℝ`. -/
theorem isOpen_affineGeodesicInterval : IsOpen (affineGeodesicInterval cov p v) :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨γ, a, b, hγ, ht⟩ ↦
    ⟨Ioo a b, fun _ hs ↦ ⟨γ, a, b, hγ, hs⟩, isOpen_Ioo, ht⟩

/-- The maximal affine geodesic interval is order-connected in `ℝ`. -/
theorem ordConnected_affineGeodesicInterval : (affineGeodesicInterval cov p v).OrdConnected where
  out' _ hx _ hy t ht := by
    rcases le_or_gt 0 t with h | h
    · obtain ⟨γ, a, b, hγ, hy'⟩ := hy
      exact ⟨γ, a, b, hγ, hγ.zero_mem.1.trans_le h, ht.2.trans_lt hy'.2⟩
    · obtain ⟨γ, a, b, hγ, hx'⟩ := hx
      exact ⟨γ, a, b, hγ, hx'.1.trans_le ht.1, h.trans hγ.zero_mem.2⟩

/-- The maximal affine geodesic interval is preconnected. -/
theorem isPreconnected_affineGeodesicInterval :
    IsPreconnected (affineGeodesicInterval cov p v) :=
  ordConnected_affineGeodesicInterval.isPreconnected

/-- The maximal affine geodesic interval for zero initial velocity is `Set.univ`. -/
@[simp] theorem affineGeodesicInterval_zero :
    affineGeodesicInterval cov p (0 : TangentSpace I p) = univ :=
  eq_univ_of_forall fun t ↦ ⟨fun _ : ℝ ↦ p, -(|t| + 1), |t| + 1,
    ⟨isAffineGeodesicOn_const cov (uniqueDiffOn_Ioo (-(|t| + 1)) (|t| + 1)) p,
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩, by simp⟩,
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩⟩

private theorem IsAffineGeodesicOnFrom.comp_mul_left_Ioo {γ : ℝ → M} {b c : ℝ}
    (hγ : IsAffineGeodesicOnFrom cov γ (Ioo b c) p v) {a : ℝ} (ha : a ≠ 0) :
    (fun s : ℝ ↦ a * s) ⁻¹' Ioo b c = Ioo (min (b / a) (c / a)) (max (b / a) (c / a)) ∧
      IsAffineGeodesicOnFrom cov (γ ∘ fun s : ℝ ↦ a * s)
        (Ioo (min (b / a) (c / a)) (max (b / a) (c / a))) p (a • v) := by
  have hbc : b < c := hγ.zero_mem.1.trans hγ.zero_mem.2
  have hu : (fun s : ℝ ↦ a * s) ⁻¹' Ioo b c = Ioo (min (b / a) (c / a)) (max (b / a) (c / a)) := by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hbc' : c / a < b / a := (div_lt_iff_of_neg hneg).2
        (by rw [div_mul_cancel₀ _ (ne_of_lt hneg)]; exact hbc)
      rw [preimage_const_mul_Ioo_of_neg _ _ hneg, min_eq_right hbc'.le, max_eq_left hbc'.le]
    · have hbc' : b / a < c / a := (div_lt_div_iff₀ hpos hpos).2 (mul_lt_mul_of_pos_right hbc hpos)
      rw [preimage_const_mul_Ioo₀ _ _ hpos, min_eq_left hbc'.le, max_eq_right hbc'.le]
  exact ⟨hu, hγ.comp_mul_left a (uniqueDiffOn_Ioo _ _) (fun _ hs ↦ by rwa [← hu] at hs)
    (by rw [← hu]; simpa using hγ.zero_mem)⟩

private theorem mem_affineGeodesicInterval_of_mul_mem {a t : ℝ} (ha : a ≠ 0)
    (ht : a * t ∈ affineGeodesicInterval cov p v) : t ∈ affineGeodesicInterval cov p (a • v) := by
  obtain ⟨γ, b, c, hγ, htbc⟩ := ht
  obtain ⟨hu, hγ'⟩ := hγ.comp_mul_left_Ioo ha
  exact ⟨γ ∘ fun s : ℝ ↦ a * s, _, _, hγ', hu ▸ htbc⟩

/-- Nonzero rescaling of the initial velocity rescales `affineGeodesicInterval` by `a⁻¹`. -/
@[simp] theorem mem_affineGeodesicInterval_smul_iff {a t : ℝ} (ha : a ≠ 0) :
    t ∈ affineGeodesicInterval cov p (a • v) ↔ a * t ∈ affineGeodesicInterval cov p v :=
  ⟨fun ht ↦ by
    simpa [smul_smul, inv_mul_cancel₀ ha, ← mul_assoc] using
      mem_affineGeodesicInterval_of_mul_mem (v := a • v) (t := a * t) (inv_ne_zero ha)
        (by simpa [← mul_assoc, inv_mul_cancel₀ ha] using ht),
   mem_affineGeodesicInterval_of_mul_mem ha⟩
end BasicInterval

section ExplicitFlow
variable [I.Boundaryless] [T2Space M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- **Local existence of affine geodesics** on an open interval around `0`. -/
theorem exists_isAffineGeodesicOnFrom_Ioo (p : M) (v : TangentSpace I p) :
    ∃ a b : ℝ, a < b ∧ 0 ∈ Ioo a b ∧
      ∃ γ : ℝ → M, IsAffineGeodesicOnFrom cov γ (Ioo a b) p v := by
  obtain ⟨γ, hγ₀, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (I := I.tangent)
    (x₀ := TotalSpace.mk' E p v) (t₀ := 0) (contMDiff_one_affineSpray cov).contMDiffAt
  obtain ⟨s, hs, hγs⟩ := isMIntegralCurveAt_iff.mp hγ
  obtain ⟨u, hu, huopen, hu0⟩ := mem_nhds_iff.mp hs
  obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.mp huopen 0 hu0
  rw [Real.ball_eq_Ioo] at hεball
  have hz : IsMIntegralCurveOn γ (affineSpray cov) u := hγs.mono hu
  have hγu : IsAffineGeodesicOnFrom cov (fun t ↦ (γ t).proj) u p v :=
    ⟨isAffineGeodesicOn_proj_of_isMIntegralCurveOn huopen.uniqueDiffOn hz, hu0, by
      simpa only [curveVelocityLiftWithin_apply] using
        (eq_curveVelocityLiftWithin_of_isMIntegralCurveOn_affine (huopen.uniqueDiffOn 0 hu0) hz
          hu0).symm.trans hγ₀⟩
  exact ⟨-ε, ε, by linarith, ⟨by linarith, by linarith⟩, fun t ↦ (γ t).proj,
    hγu.mono (uniqueDiffOn_Ioo _ _) (by simpa only [zero_sub, zero_add] using hεball)
      ⟨by linarith, by linarith⟩⟩

private theorem maximalIntegralCurveInterval_affineSpray (p : M) (v : TangentSpace I p) :
    maximalIntegralCurveInterval (affineSpray cov) (TotalSpace.mk' E p v) =
      affineGeodesicInterval cov p v := by
  refine Subset.antisymm (fun t ht ↦ ?_) (fun t ⟨γ, a, b, hγ, ht⟩ ↦ ?_)
  · obtain ⟨z, a, b, hz, hz0, h0, ht, -⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    have hlift := eq_curveVelocityLiftWithin_of_isMIntegralCurveOn_affine
      ((uniqueDiffOn_Ioo a b) 0 h0) hz h0
    exact ⟨fun r ↦ (z r).proj, a, b,
      ⟨isAffineGeodesicOn_proj_of_isMIntegralCurveOn (uniqueDiffOn_Ioo a b) hz, h0,
        by simpa only [curveVelocityLiftWithin_apply] using hlift.symm.trans hz0⟩, ht⟩
  · have hlift := (isMIntegralCurveOn_curveVelocityLiftWithin_iff_affine (uniqueDiffOn_Ioo a b)
      hγ.isAffineGeodesicOn.contMDiffOn).2 hγ.isAffineGeodesicOn
    exact hlift.subset_maximalIntegralCurveInterval hγ.zero_mem
      (by simpa only [curveVelocityLiftWithin_apply] using hγ.initial_eq) ht

/-- `maximalAffineGeodesic cov p v` is an affine geodesic on `affineGeodesicInterval cov p v`. -/
theorem isAffineGeodesicOnFrom_maximalAffineGeodesic (p : M) (v : TangentSpace I p) :
    IsAffineGeodesicOnFrom cov (maximalAffineGeodesic cov p v)
      (affineGeodesicInterval cov p v) p v := by
  have hz : IsMIntegralCurveOn
      (maximalIntegralCurve (affineSpray cov) (TotalSpace.mk' E p v)) (affineSpray cov)
      (affineGeodesicInterval cov p v) :=
    maximalIntegralCurveInterval_affineSpray cov p v ▸
      isMIntegralCurveOn_maximalIntegralCurve (contMDiff_one_affineSpray cov)
  obtain ⟨a, b, -, h0ab, γ₀, hγ₀⟩ := exists_isAffineGeodesicOnFrom_Ioo cov p v
  have h0 : (0 : ℝ) ∈ affineGeodesicInterval cov p v := ⟨γ₀, a, b, hγ₀, h0ab⟩
  have hlift := eq_curveVelocityLiftWithin_of_isMIntegralCurveOn_affine
    (isOpen_affineGeodesicInterval.uniqueDiffOn 0 h0) hz h0
  refine ⟨isAffineGeodesicOn_proj_of_isMIntegralCurveOn isOpen_affineGeodesicInterval.uniqueDiffOn
    hz, h0, ?_⟩
  unfold maximalAffineGeodesic
  simpa only [curveVelocityLiftWithin_apply] using hlift.symm.trans maximalIntegralCurve_zero

/-- The maximal affine geodesic with zero initial velocity is the constant curve at `p`. -/
@[simp] theorem maximalAffineGeodesic_zero_velocity (p : M) :
    maximalAffineGeodesic cov p (0 : TangentSpace I p) = fun _ ↦ p := by
  have hconst := isMIntegralCurve_const (affineSpray_zero cov p)
  have hmax := isMIntegralCurve_maximalIntegralCurve_of_eq_univ (contMDiff_one_affineSpray cov)
    ((maximalIntegralCurveInterval_eq_univ_iff (contMDiff_one_affineSpray cov)).2 ⟨_, rfl, hconst⟩)
  exact funext fun t ↦ congrArg TotalSpace.proj (congrFun
    (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (contMDiff_one_affineSpray cov)
      hmax hconst maximalIntegralCurve_zero) t)

/-- Flow domain of `affineSpray cov` as `{q | q.2 ∈ affineGeodesicInterval cov q.1.proj q.1.2}`. -/
theorem maximalIntegralCurveFlowDomain_affineSpray :
    maximalIntegralCurveFlowDomain (affineSpray cov) =
      {q : TangentBundle I M × ℝ | q.2 ∈ affineGeodesicInterval cov q.1.proj q.1.snd} := by
  ext ⟨z, t⟩; simp [mem_maximalIntegralCurveFlowDomain, ← maximalIntegralCurveInterval_affineSpray]

/-- **Openness of the affine geodesic flow domain** in `TangentBundle I M × ℝ`. -/
theorem isOpen_setOfPred_mem_affineGeodesicInterval :
    IsOpen {q : TangentBundle I M × ℝ | q.2 ∈ affineGeodesicInterval cov q.1.proj q.1.snd} :=
  maximalIntegralCurveFlowDomain_affineSpray cov ▸
    isOpen_maximalIntegralCurveFlowDomain (contMDiff_one_affineSpray cov)

/-- **Joint smoothness of maximal affine geodesics** in initial tangent data and time. -/
theorem contMDiffOn_maximalAffineGeodesic :
    ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : TangentBundle I M × ℝ ↦ maximalAffineGeodesic cov q.1.proj q.1.snd q.2)
      {q | q.2 ∈ affineGeodesicInterval cov q.1.proj q.1.snd} :=
  ((Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x) (n := ∞)).comp_contMDiffOn
    (maximalIntegralCurveFlowDomain_affineSpray cov ▸ contMDiffOn_maximalIntegralCurve
      (I := I.tangent) (n := (⊤ : ℕ∞)) (by simp) (contMDiff_infty_affineSpray cov))).congr
    fun _ _ ↦ maximalAffineGeodesic_def cov _ _ _
end ExplicitFlow

section ImplicitFlow
variable [I.Boundaryless] [T2Space M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞] {p : M} {v : TangentSpace I p}

/-- Zero lies in `affineGeodesicInterval cov p v`. -/
@[simp] theorem zero_mem_affineGeodesicInterval : (0 : ℝ) ∈ affineGeodesicInterval cov p v :=
  (isAffineGeodesicOnFrom_maximalAffineGeodesic cov p v).zero_mem

/-- Outside `affineGeodesicInterval cov p v`, `maximalAffineGeodesic cov p v` equals `p`. -/
@[simp] theorem maximalAffineGeodesic_eq_of_not_mem {t : ℝ}
    (ht : t ∉ affineGeodesicInterval cov p v) : maximalAffineGeodesic cov p v t = p := by
  rw [← maximalIntegralCurveInterval_affineSpray] at ht
  rw [maximalAffineGeodesic_def, maximalIntegralCurve_eq_of_not_mem ht]

/-- **Uniqueness of affine geodesics on open intervals.** -/
theorem IsAffineGeodesicOnFrom.eqOn_maximalAffineGeodesic {γ : ℝ → M} {a b : ℝ}
    (hγ : IsAffineGeodesicOnFrom cov γ (Ioo a b) p v) :
    EqOn (maximalAffineGeodesic cov p v) γ (Ioo a b) := fun _ ht ↦ by
  have hlift := (isMIntegralCurveOn_curveVelocityLiftWithin_iff_affine (uniqueDiffOn_Ioo a b)
    hγ.isAffineGeodesicOn.contMDiffOn).2 hγ.isAffineGeodesicOn
  have heq := hlift.eqOn_maximalIntegralCurve (contMDiff_one_affineSpray cov) hγ.zero_mem
    (by simpa only [curveVelocityLiftWithin_apply] using hγ.initial_eq) ht
  simpa only [maximalAffineGeodesic_def, curveVelocityLiftWithin_proj] using
    congrArg TotalSpace.proj heq

/-- **Homogeneity of maximal affine geodesics** under scalar multiplication of initial velocity. -/
@[simp] theorem maximalAffineGeodesic_smul {a t : ℝ}
    (ht : t ∈ affineGeodesicInterval cov p (a • v)) :
    maximalAffineGeodesic cov p (a • v) t = maximalAffineGeodesic cov p v (a * t) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul, zero_mul, maximalAffineGeodesic_zero_velocity, maximalAffineGeodesic_zero]
  · obtain ⟨γ, b, c, hγ, hatbc⟩ := (mem_affineGeodesicInterval_smul_iff ha).1 ht
    obtain ⟨hpre, hγ'⟩ := hγ.comp_mul_left_Ioo ha
    exact (hγ'.eqOn_maximalAffineGeodesic (hpre ▸ hatbc)).trans
      (hγ.eqOn_maximalAffineGeodesic hatbc).symm

/-- Unrestricted acceleration of `maximalAffineGeodesic cov p v` vanishes on its interval. -/
theorem acceleration_maximalAffineGeodesic_eq_zero {t : ℝ}
    (ht : t ∈ affineGeodesicInterval cov p v) :
    acceleration cov (maximalAffineGeodesic cov p v) t = 0 := by
  rw [← accelerationWithin_of_mem_nhds cov (maximalAffineGeodesic cov p v)
    (isOpen_affineGeodesicInterval.mem_nhds ht)]
  exact (isAffineGeodesicOnFrom_maximalAffineGeodesic cov p v).isAffineGeodesicOn
    |>.accelerationWithin_eq_zero t ht

/-- Composing `maximalAffineGeodesic cov` with a `C^n` curve `σ` is jointly `C^n` at `(0, t)`. -/
theorem contMDiffAt_maximalAffineGeodesic_comp {σ : ℝ → TangentBundle I M} {n : ℕ∞}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n σ 0)
    {t : ℝ} (ht : t ∈ affineGeodesicInterval cov (σ 0).proj (σ 0).snd) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n
      (fun z : ℝ × ℝ ↦ maximalAffineGeodesic cov (σ z.1).proj (σ z.1).snd z.2) (0, t) :=
  (((contMDiffOn_maximalAffineGeodesic cov).contMDiffAt
    ((isOpen_setOfPred_mem_affineGeodesicInterval cov).mem_nhds ht)).of_le (by simp)).comp (0, t)
    ((hσ.comp (0, t) (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt).prodMk
      (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt)
end ImplicitFlow

/-! ### 4. The affine exponential map and radial geodesic variations -/

/-- **The natural domain of the affine exponential map** of `cov` at `p`. -/
def affineExpDomain (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (p : M) :
    Set (TangentSpace I p) := {v | (1 : ℝ) ∈ affineGeodesicInterval cov p v}

/-- **The affine exponential map** of `cov` at `p`: `maximalAffineGeodesic cov p v 1`. -/
def affineExp (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : M) (v : TangentSpace I p) : M := maximalAffineGeodesic cov p v 1

/-- Membership in `affineExpDomain cov p` means `(1 : ℝ) ∈ affineGeodesicInterval cov p v`. -/
@[simp] theorem mem_affineExpDomain_iff
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {p : M} {v : TangentSpace I p} :
    v ∈ affineExpDomain cov p ↔ (1 : ℝ) ∈ affineGeodesicInterval cov p v := Iff.rfl

/-- Defining formula for `affineExp` as `maximalAffineGeodesic` at time `1`. -/
theorem affineExp_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : M) (v : TangentSpace I p) : affineExp cov p v = maximalAffineGeodesic cov p v 1 := by rfl

/-- The zero tangent vector belongs to `affineExpDomain cov p`. -/
theorem zero_mem_affineExpDomain (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : M) : (0 : TangentSpace I p) ∈ affineExpDomain cov p := by
  simp only [mem_affineExpDomain_iff, affineGeodesicInterval_zero, mem_univ]

/-- The natural domain `affineExpDomain cov p` is star-shaped at `0`. -/
theorem starConvex_affineExpDomain (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : M) : StarConvex ℝ (0 : TangentSpace I p) (affineExpDomain cov p) := by
  intro v hv a b _ hb hab; rw [smul_zero, zero_add]
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [zero_smul]; exact zero_mem_affineExpDomain cov p
  · rw [mem_affineExpDomain_iff, mem_affineGeodesicInterval_smul_iff hb0, mul_one]
    obtain ⟨γ, c, d, hγ, hvcd⟩ := mem_affineExpDomain_iff.1 hv
    exact ordConnected_affineGeodesicInterval.out ⟨γ, c, d, hγ, hγ.zero_mem⟩
      ⟨γ, c, d, hγ, hvcd⟩ ⟨hb, by linarith⟩

/-- Central curve `F 0` of `F u t = affineExp cov p (t • (v + u • w))`. -/
theorem affineRadialVariation_zero {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {p : M} {v w : TangentSpace I p} {F : ℝ → ℝ → M}
    (hF : ∀ u t : ℝ, F u t = affineExp cov p (t • (v + u • w))) :
    F 0 = fun t : ℝ ↦ affineExp cov p (t • v) := funext fun t ↦ by rw [hF, zero_smul, add_zero]

section ExplicitExp
variable [I.Boundaryless] [T2Space M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The affine exponential map sends `0 ∈ TangentSpace I p` to `p`. -/
@[simp] theorem affineExp_zero (p : M) : affineExp cov p 0 = p := by simp [affineExp_def]

/-- **The affine exponential map along a ray**: `affineExp cov p (t • v)` equals
`maximalAffineGeodesic cov p v t` for every `t : ℝ`. -/
theorem affineExp_smul (p : M) (v : TangentSpace I p) (t : ℝ) :
    affineExp cov p (t • v) = maximalAffineGeodesic cov p v t := by
  by_cases ht : t ∈ affineGeodesicInterval cov p v
  · have h1 : (1 : ℝ) ∈ affineGeodesicInterval cov p (t • v) := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · rwa [mem_affineGeodesicInterval_smul_iff ht0, mul_one]
    rw [affineExp_def, maximalAffineGeodesic_smul h1, mul_one]
  · have hnot : t • v ∉ affineExpDomain cov p := fun hmem ↦ by
      rcases eq_or_ne t 0 with rfl | ht0
      · exact ht zero_mem_affineGeodesicInterval
      · exact ht (by simpa only [mul_one] using
          (mem_affineGeodesicInterval_smul_iff ht0).1 (mem_affineExpDomain_iff.1 hmem))
    rw [affineExp_def, maximalAffineGeodesic_eq_of_not_mem (mt mem_affineExpDomain_iff.2 hnot),
      maximalAffineGeodesic_eq_of_not_mem ht]

/-- The subset `{z : TangentBundle I M | z.2 ∈ affineExpDomain cov z.proj}` is open in `TM`. -/
theorem isOpen_setOfPred_mem_affineExpDomain :
    IsOpen {z : TangentBundle I M | z.snd ∈ affineExpDomain cov z.proj} := by
  simp only [mem_affineExpDomain_iff]
  exact (isOpen_setOfPred_mem_affineGeodesicInterval cov).preimage
    (continuous_id.prodMk continuous_const)

/-- **Smoothness of the bundled affine exponential map** on its open domain in `TM`. -/
theorem contMDiffOn_affineExp_tangentBundle :
    ContMDiffOn I.tangent I ∞ (fun z : TangentBundle I M ↦ affineExp cov z.proj z.snd)
      {z | z.snd ∈ affineExpDomain cov z.proj} :=
  ((contMDiffOn_maximalAffineGeodesic cov).comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    fun _ hz ↦ mem_affineExpDomain_iff.1 hz).congr fun z _ ↦ affineExp_def cov z.proj z.snd

/-- The natural domain `affineExpDomain cov p` is open in `TangentSpace I p`. -/
theorem isOpen_affineExpDomain (p : M) : IsOpen (affineExpDomain cov p) :=
  (isOpen_setOfPred_mem_affineExpDomain cov).preimage
    (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) p)

/-- **The affine exponential map is smooth** on `affineExpDomain cov p`. -/
theorem contMDiffOn_affineExp (p : M) :
    ContMDiffOn 𝓘(ℝ, E) I ∞ (affineExp cov p) (affineExpDomain cov p) :=
  (contMDiffOn_affineExp_tangentBundle cov).comp
    (contMDiff_tangentBundle_mk_constBase (I := I) (M := M) (n := ∞)
      (contMDiff_tangentSpaceCastModel p) p).contMDiffOn fun _ hv ↦ hv

/-- The affine exponential map is continuous on `affineExpDomain cov p`. -/
theorem continuousOn_affineExp (p : M) :
    ContinuousOn (affineExp cov p) (affineExpDomain cov p) :=
  (contMDiffOn_affineExp cov p).continuousOn
end ExplicitExp

section ImplicitExp
variable [I.Boundaryless] [T2Space M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞] {p : M} {v w : TangentSpace I p} {F : ℝ → ℝ → M}

/-- Outside `affineExpDomain cov p`, `affineExp cov p` takes the junk value `p`. -/
@[simp] theorem affineExp_of_notMem_affineExpDomain (hv : v ∉ affineExpDomain cov p) :
    affineExp cov p v = p :=
  maximalAffineGeodesic_eq_of_not_mem (mt mem_affineExpDomain_iff.2 hv)

/-- A parameter `t` lies in `affineGeodesicInterval cov p v` iff `t • v ∈ affineExpDomain cov p`. -/
theorem mem_affineGeodesicInterval_iff_smul_mem_affineExpDomain {t : ℝ} :
    t ∈ affineGeodesicInterval cov p v ↔ t • v ∈ affineExpDomain cov p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [mem_affineExpDomain_iff, mem_affineGeodesicInterval_smul_iff ht, mul_one]

/-- The affine exponential map is `C^∞` at every point `v ∈ affineExpDomain cov p`. -/
theorem contMDiffAt_affineExp (hv : v ∈ affineExpDomain cov p) :
    ContMDiffAt 𝓘(ℝ, E) I ∞ (affineExp cov p) v :=
  (contMDiffOn_affineExp cov p v hv).contMDiffAt ((isOpen_affineExpDomain cov p).mem_nhds hv)

/-- Velocity of the affine exponential image of a curve `c : ℝ → TangentSpace I p`. -/
theorem curveVelocity_affineExp_comp {c : ℝ → TangentSpace I p} {c' : TangentSpace I p} {t : ℝ}
    (hc : HasDerivAt (tangentSpaceCastModel I p ∘ c) (tangentSpaceCastModel I p c') t)
    (hct : c t ∈ affineExpDomain cov p) :
    curveVelocity I (affineExp cov p ∘ c) t = mfderiv 𝓘(ℝ, E) I (affineExp cov p) (c t) c' := by
  let g : ℝ → E := tangentSpaceCastModel I p ∘ c
  let f : E → M := affineExp cov p ∘ (tangentSpaceCastModel I p).symm
  have hfg : affineExp cov p ∘ c = f ∘ g := funext fun s ↦ by simp [f, g]
  have hexp : HasMFDerivAt 𝓘(ℝ, E) I (affineExp cov p) ((tangentSpaceCastModel I p).symm (g t))
      (mfderiv 𝓘(ℝ, E) I (affineExp cov p) (c t)) :=
    ((contMDiffAt_affineExp hct).mdifferentiableAt (by simp)).hasMFDerivAt
  have hf := hexp.comp (g t) (hasMFDerivAt_tangentSpaceCastModel_symm p (g t))
  rw [hfg, hf.mdifferentiableAt.curveVelocity_comp_mfderiv hc, hf.mfderiv]; rfl

/-- Velocity of an affine line `s ↦ affineExp cov p (v + s • w)` at `u`. -/
theorem curveVelocity_affineExp_add_smul {u : ℝ} (hu : v + u • w ∈ affineExpDomain cov p) :
    curveVelocity I (fun s : ℝ ↦ affineExp cov p (v + s • w)) u =
      mfderiv 𝓘(ℝ, E) I (affineExp cov p) (v + u • w) w := by
  have hg : HasDerivAt (tangentSpaceCastModel I p ∘ fun s : ℝ ↦ v + s • w)
      (tangentSpaceCastModel I p w) u := by
    have hfun : (tangentSpaceCastModel I p ∘ fun s : ℝ ↦ v + s • w) =
        fun s : ℝ ↦ tangentSpaceCastModel I p v + s • tangentSpaceCastModel I p w :=
      funext fun s ↦ by simp [map_add, map_smul]
    rw [hfun]
    simpa using (hasDerivAt_id u).smul_const (tangentSpaceCastModel I p w)
      |>.const_add (tangentSpaceCastModel I p v)
  exact curveVelocity_affineExp_comp hg hu

/-- Velocity of a radial ray `s ↦ affineExp cov p (s • v)` at `t`. -/
theorem curveVelocity_affineExp_smul {t : ℝ} (ht : t • v ∈ affineExpDomain cov p) :
    curveVelocity I (fun s : ℝ ↦ affineExp cov p (s • v)) t =
      mfderiv 𝓘(ℝ, E) I (affineExp cov p) (t • v) v := by
  have h := curveVelocity_affineExp_add_smul (v := 0) (w := v) (u := t)
    (by simpa only [zero_add] using ht)
  have hcurve : (fun s : ℝ ↦ affineExp cov p (0 + s • v)) = fun s : ℝ ↦ affineExp cov p (s • v) :=
    funext fun _ ↦ by rw [zero_add]
  rwa [hcurve, zero_add] at h

/-- Longitudinal curve `F u` of `F u t = affineExp cov p (t • (v + u • w))`. -/
theorem affineRadialVariation_eq_maximalAffineGeodesic
    (hF : ∀ u t : ℝ, F u t = affineExp cov p (t • (v + u • w))) (u : ℝ) :
    F u = maximalAffineGeodesic cov p (v + u • w) :=
  funext fun t ↦ (hF u t).trans (affineExp_smul cov p (v + u • w) t)

/-- Joint `C^∞` regularity of `F u t = affineExp cov p (t • (v + u • w))` at `(u, t)`. -/
theorem contMDiffAt_affineRadialVariation
    (hF : ∀ u t : ℝ, F u t = affineExp cov p (t • (v + u • w))) {u t : ℝ}
    (hut : t • (v + u • w) ∈ affineExpDomain cov p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (u, t) := by
  have hFfun : (fun z : ℝ × ℝ ↦ F z.1 z.2) =
      (affineExp cov p ∘ fun z : ℝ × ℝ ↦ (tangentSpaceCastModel I p).symm
        (z.2 • (tangentSpaceCastModel I p v + z.1 • tangentSpaceCastModel I p w))) :=
    funext fun z ↦ (hF z.1 z.2).trans (by simp [map_add, map_smul])
  have hinput := ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (u, t)
    (contMDiff_tangentSpaceCastModel_symm (I := I) (n := ∞) p).contMDiffAt
    ((contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffAt :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞
        (fun z : ℝ × ℝ ↦ z.2 • (tangentSpaceCastModel I p v + z.1 • tangentSpaceCastModel I p w))
        (u, t))
  have hut' : (tangentSpaceCastModel I p).symm
      (t • (tangentSpaceCastModel I p v + u • tangentSpaceCastModel I p w)) ∈
      affineExpDomain cov p := by simpa [map_add, map_smul] using hut
  exact hFfun ▸ ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (u, t) (contMDiffAt_affineExp hut') hinput

/-- Every `t ∈ affineGeodesicInterval cov p v` remains in `affineGeodesicInterval cov p (v + u • w)`
for all `u` near `0`. -/
theorem eventually_mem_affineGeodesicInterval_add_smul
    {t : ℝ} (ht : t ∈ affineGeodesicInterval cov p v) :
    ∀ᶠ u in 𝓝 (0 : ℝ), t ∈ affineGeodesicInterval cov p (v + u • w) := by
  have hcont : ContinuousAt (fun u : ℝ ↦ t • (v + u • w)) 0 := by fun_prop
  filter_upwards [hcont.preimage_mem_nhds ((isOpen_affineExpDomain cov p).mem_nhds
    (by simpa using mem_affineGeodesicInterval_iff_smul_mem_affineExpDomain.mp ht))] with _ hu
  exact mem_affineGeodesicInterval_iff_smul_mem_affineExpDomain.mpr hu

/-- For `t ∈ affineGeodesicInterval cov p v`, `acceleration cov (F u) t = 0` for `u` near `0`. -/
theorem eventually_acceleration_affineRadialVariation_eq_zero
    (hF : ∀ u t : ℝ, F u t = affineExp cov p (t • (v + u • w)))
    {t : ℝ} (ht : t ∈ affineGeodesicInterval cov p v) :
    ∀ᶠ u in 𝓝 (0 : ℝ), acceleration cov (F u) t = 0 :=
  (eventually_mem_affineGeodesicInterval_add_smul ht).mono fun u hu ↦ by
    rw [affineRadialVariation_eq_maximalAffineGeodesic hF u]
    exact acceleration_maximalAffineGeodesic_eq_zero hu

/-- Variation field of `F u t = affineExp cov p (t • (v + u • w))` equals `d(affineExp)_{t v}(t w)`.
-/
theorem variationField_affineRadialVariation
    (hF : ∀ u t : ℝ, F u t = affineExp cov p (t • (v + u • w)))
    {t : ℝ} (ht : t ∈ affineGeodesicInterval cov p v) :
    variationField I F t = mfderiv 𝓘(ℝ, E) I (affineExp cov p) (t • v) (t • w) := by
  have hcurve : (fun u ↦ F u t) = fun u ↦ affineExp cov p (t • v + u • t • w) :=
    funext fun u ↦ by rw [hF, smul_add, smul_comm t u w]
  have hu : t • v + (0 : ℝ) • t • w ∈ affineExpDomain cov p := by
    simpa using mem_affineGeodesicInterval_iff_smul_mem_affineExpDomain.mp ht
  rw [variationField_apply, hcurve, curveVelocity_affineExp_add_smul hu, zero_smul, add_zero]
end ImplicitExp

section OriginDeriv
variable [I.Boundaryless] [T2Space M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- **The differential of `affineExp cov p` at `0`** acts as the identity on every `v`. -/
@[simp] theorem mfderiv_affineExp_apply_zero (p : M) (v : TangentSpace I p) :
    mfderiv 𝓘(ℝ, E) I (affineExp cov p) 0 v = v := by
  have h0 : (0 : ℝ) • v ∈ affineExpDomain cov p :=
    (zero_smul ℝ v).symm ▸ zero_mem_affineExpDomain cov p
  have hvel : curveVelocity I (fun s : ℝ ↦ affineExp cov p (s • v)) 0 =
      mfderiv 𝓘(ℝ, E) I (affineExp cov p) 0 v :=
    (curveVelocity_affineExp_smul h0).trans (DFunLike.congr_fun
      (mfderiv_congr_point (I := 𝓘(ℝ, E)) (I' := I) (f := affineExp cov p) (zero_smul ℝ v)) v)
  have hray_eq : (fun s : ℝ ↦ affineExp cov p (s • v)) = maximalAffineGeodesic cov p v :=
    funext fun s ↦ affineExp_smul cov p v s
  have hnhds : affineGeodesicInterval cov p v ∈ 𝓝 (0 : ℝ) :=
    isOpen_affineGeodesicInterval.mem_nhds (zero_mem_affineGeodesicInterval (cov := cov))
  rw [← hvel, hray_eq, ← curveVelocityWithin_of_mem_nhds hnhds]
  exact eq_of_heq (isAffineGeodesicOnFrom_maximalAffineGeodesic cov p v).velocity_heq

/-- The radial curve `s ↦ affineExp cov p (s • v)` leaves `p` at time `0` with velocity `v`. -/
@[simp] theorem curveVelocity_affineExp_smul_zero (p : M) (v : TangentSpace I p) :
    curveVelocity I (fun s : ℝ ↦ affineExp cov p (s • v)) 0 = v := by
  rw [curveVelocity_affineExp_smul ((zero_smul ℝ v).symm ▸ zero_mem_affineExpDomain cov p)]
  exact (DFunLike.congr_fun (mfderiv_congr_point (I := 𝓘(ℝ, E)) (I' := I)
    (f := affineExp cov p) (zero_smul ℝ v)) v).trans (mfderiv_affineExp_apply_zero cov p v)

/-- **The differential of `affineExp cov p` at `0` is the canonical tangent-space equivalence.** -/
theorem mfderiv_affineExp_zero (p : M) :
    mfderiv 𝓘(ℝ, E) I (affineExp cov p) 0 =
      ((tangentSpaceCastModel 𝓘(ℝ, E) (0 : TangentSpace I p)).trans
        (tangentSpaceCastModel I (affineExp cov p 0)).symm).toContinuousLinearMap := by
  ext v; exact mfderiv_affineExp_apply_zero cov p v

/-- `affineExp cov p` has the canonical tangent-space identification as its derivative at `0`. -/
theorem hasMFDerivAt_affineExp_zero (p : M) :
    HasMFDerivAt 𝓘(ℝ, E) I (affineExp cov p) 0
      ((tangentSpaceCastModel 𝓘(ℝ, E) (0 : TangentSpace I p)).trans
        (tangentSpaceCastModel I (affineExp cov p 0)).symm).toContinuousLinearMap :=
  mfderiv_affineExp_zero cov p ▸
    ((contMDiffAt_affineExp (zero_mem_affineExpDomain cov p)).mdifferentiableAt
      (by simp)).hasMFDerivAt

/-- **The affine exponential map is a smooth local diffeomorphism at `0`.** -/
theorem isLocalDiffeomorphAt_affineExp_zero (p : M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (affineExp cov p) 0 :=
  isLocalDiffeomorphAt_of_mfderiv_eq (contMDiffOn_affineExp cov p)
    (isOpen_affineExpDomain cov p) (zero_mem_affineExpDomain cov p)
    BoundarylessManifold.isInteriorPoint (by simp) (mfderiv_affineExp_zero cov p).symm
end OriginDeriv

end PaperLib.Manifold

end

end
