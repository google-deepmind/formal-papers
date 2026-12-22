module

public import PaperLib.Geometry.Manifold.CarrollianStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.Orientation.Preserving

import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Pullback and Structure-Preserving Diffeomorphisms of Oriented Carrollian Manifolds

This module formalizes pullback transport and symmetry invariance for oriented
`(1 + n)`-dimensional Carrollian manifolds `(M, ξ̃, h̃, o)`:

1. **Pullback of Carrollian structures**: `DifferentialGeometry.CarrollianManifold.pullback`
   transports a Carrollian manifold `(M', ξ̃', h̃', o')` along an orientation-preserving smooth
   diffeomorphism `f : M ≃ₘ^∞⟮I, I'⟯ M'`.
2. **Naturality of canonical top tensors**: pullback compatibility for the canonical volume form
   (`DifferentialGeometry.CarrollianManifold.mpullback_volumeForm`), dual top form
   (`DifferentialGeometry.CarrollianManifold.dualTopFormAt_pullback`), and top polyvector
   (`DifferentialGeometry.CarrollianManifold.topPolyvectorAt_pullback_eq`).
3. **Structure-preserving diffeomorphisms**: `DifferentialGeometry.IsCarrollianStructurePreserving`,
   groupoid closure (`refl`, `trans`, `symm`), and pullback invariance
   `DifferentialGeometry.CarrollianManifold.pullback_eq_self`.

All results are proved under standard Lean axioms.

## References

* Marián Fecko, *Galilean and Carrollian Hodge star operators*, arXiv:2206.09788 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology exteriorPower

namespace DifferentialGeometry

section PullbackAndSymmetry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [FiniteDimensional ℝ E]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [FiniteDimensional ℝ E']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']

private lemma bil_sum_sum {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    (B : U →L[ℝ] U →L[ℝ] ℝ) {d : ℕ} (c₁ c₂ : Fin d → ℝ) (u : Fin d → U) :
    B (∑ r, c₁ r • u r) (∑ s, c₂ s • u s) = ∑ r, ∑ s, c₁ r * (c₂ s * B (u r) (u s)) := by
  have hsum_apply (s : Finset (Fin d)) (f : Fin d → U →L[ℝ] ℝ) (w : U) :
      (∑ r ∈ s, f r) w = ∑ r ∈ s, f r w := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [map_sum B, hsum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [map_smul, smul_eq_mul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
private lemma mfderiv_symm_comp_mfderiv_apply (f : M ≃ₘ^∞⟮I, I'⟯ M') (x : M)
    (v : TangentSpace I x) :
    mfderiv I' I f.symm (f x) (mfderiv I I' f x v) = v := by
  have hcomp := DFunLike.congr_fun (mfderiv_comp x
    ((f.symm.contMDiff.mdifferentiable (by simp)) (f x))
    ((f.contMDiff.mdifferentiable (by simp)) x)) v
  have hid : (f.symm : M' → M) ∘ f = id := funext f.symm_apply_apply
  change (mfderiv I' I f.symm (f x) ∘SL mfderiv I I' f x) v = v
  rw [← hcomp, show mfderiv I I ((f.symm : M' → M) ∘ f) x = mfderiv I I id x by rw [hid],
    mfderiv_id]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
private lemma mfderiv_comp_mfderiv_symm_apply (f : M ≃ₘ^∞⟮I, I'⟯ M') (x : M)
    (w : TangentSpace I' (f x)) :
    mfderiv I I' f x (mfderiv I' I f.symm (f x) w) = w := by
  have h := mfderiv_symm_comp_mfderiv_apply f.symm (f x) w
  rwa [f.symm_apply_apply x] at h

private def tangentDerivEquiv (f : M ≃ₘ^∞⟮I, I'⟯ M') (x : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace I' (f x) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (mfderiv I I' f x) (mfderiv I' I f.symm (f x))
    (ContinuousLinearMap.ext (mfderiv_comp_mfderiv_symm_apply f x))
    (ContinuousLinearMap.ext (mfderiv_symm_comp_mfderiv_apply f x))

omit [FiniteDimensional ℝ E] in
private lemma basisAt_repr_eq {n : ℕ} (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (v : TangentSpace I y) (i : Fin (n + 1)) :
    ((trivializationAt E (TangentSpace I) x₀).basisAt b hy).repr v i =
      b.repr ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ y hy v) i := by
  let e₀ := trivializationAt E (TangentSpace I) x₀
  have h1 : v = ∑ k : Fin (n + 1),
      b.repr (e₀.continuousLinearEquivAt ℝ y hy v) k • e₀.basisAt b hy k := by
    conv_lhs => rw [← (e₀.continuousLinearEquivAt ℝ y hy).symm_apply_apply v,
      ← b.sum_repr (e₀.continuousLinearEquivAt ℝ y hy v), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul]; rfl
  conv_lhs => rw [h1]
  exact congrFun (Basis.repr_sum_self (e₀.basisAt b hy)
    (fun k ↦ b.repr (e₀.continuousLinearEquivAt ℝ y hy v) k)) i

omit [FiniteDimensional ℝ E] in
private lemma contMDiffAt_pullbackTensor {n : ℕ}
    {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    {hTildeField : ∀ x : M', TangentSpace I' x →L[ℝ] TangentSpace I' x →L[ℝ] ℝ}
    (hhTilde : ∀ (x₀ : M') (b' : Basis (Fin (n + 1)) ℝ E') (i j : Fin (n + 1)),
      ContMDiffAt I' 𝓘(ℝ, ℝ) ∞
        (fun y ↦ @dite ℝ (y ∈ (trivializationAt E' (TangentSpace I') x₀).baseSet)
          (Classical.propDecidable _)
          (fun hy ↦ hTildeField y
            ((trivializationAt E' (TangentSpace I') x₀).basisAt b' hy i)
            ((trivializationAt E' (TangentSpace I') x₀).basisAt b' hy j))
          (fun _ ↦ 0)) x₀)
    (f : M ≃ₘ^∞⟮I, I'⟯ M') (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _)
        (fun hy ↦ hTildeField (f y)
          (mfderiv I I' f y ((trivializationAt E (TangentSpace I) x₀).basisAt b hy i))
          (mfderiv I I' f y ((trivializationAt E (TangentSpace I) x₀).basisAt b hy j)))
        (fun _ ↦ 0)) x₀ := by
  let e₀ := trivializationAt E (TangentSpace I) x₀
  let e₁ := trivializationAt E' (TangentSpace I') (f x₀)
  have hdim' : Module.finrank ℝ E' = n + 1 := o'.card_eq.symm.trans (Fintype.card_fin (n + 1))
  let b' := Module.finBasisOfFinrankEq ℝ E' hdim'
  let coeff (k r : Fin (n + 1)) (y : M) : ℝ :=
    b'.repr (inTangentCoordinates I I' id f (mfderiv I I' f) x₀ y (b k)) r
  have hcoeff (k r : Fin (n + 1)) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (coeff k r) x₀ :=
    (b'.coord r).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x₀
      (((f.contMDiff.contMDiffAt (x := x₀)).mfderiv_const (m := ∞) (n := ∞)
        (by simp)).clm_apply contMDiffAt_const)
  let Bcomp (r s : Fin (n + 1)) (y : M) : ℝ :=
    @dite ℝ (f y ∈ e₁.baseSet) (Classical.propDecidable _)
      (fun hfy ↦ hTildeField (f y) (e₁.basisAt b' hfy r) (e₁.basisAt b' hfy s))
      (fun _ ↦ 0)
  have hsum : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
        coeff i r y * (coeff j s y * Bcomp r s y)) x₀ :=
    ContMDiffAt.sum fun r _ ↦ ContMDiffAt.sum fun s _ ↦
      (hcoeff i r).mul ((hcoeff j s).mul ((hhTilde (f x₀) b' r s).comp x₀ f.contMDiff.contMDiffAt))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Filter.inter_mem
    (e₀.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))
    (f.continuous.continuousAt.preimage_mem_nhds
      (e₁.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (f x₀))))]
    with y ⟨hy, hfy⟩
  have hfy' : f y ∈ e₁.baseSet := hfy
  have hexpand (k : Fin (n + 1)) :
      mfderiv I I' f y (e₀.basisAt b hy k) =
        ∑ r : Fin (n + 1), coeff k r y • e₁.basisAt b' hfy' r := by
    let fy := e₀.basisAt b hy; let gy := e₁.basisAt b' hfy'
    rw [← gy.sum_repr (mfderiv I I' f y (fy k))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
    rw [basisAt_repr_eq (f x₀) b' hfy']; dsimp only [coeff, e₁, fy]
    rw [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Trivialization.coe_continuousLinearEquivAt_eq]
    exact congrArg (fun z ↦ b'.repr ((trivializationAt E' (TangentSpace I')
        (f x₀)).continuousLinearMapAt ℝ (f y) (mfderiv I I' f y z)) r)
      (Manifold.basisAt_apply (e := e₀) (b := b) (hx := hy) k)
  rw [dite_eq_left_of_eq_true (eq_true hy), hexpand i, hexpand j, bil_sum_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [Bcomp]; rw [dite_eq_left_of_eq_true (eq_true hfy')]

private lemma basis_map_orientation_iff {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o' f x) (x : M)
    (e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)) :
    (e.map (tangentDerivEquiv f x).toLinearEquiv).orientation = o'.orientationAt (f x) ↔
      e.orientation = o.orientationAt x := by
  let D := tangentDerivEquiv f x
  have hD_or : _root_.Orientation.map (Fin (n + 1)) D.toLinearEquiv (o.orientationAt x) =
      o'.orientationAt (f x) :=
    (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o' f x D rfl).mp (hf_or x)
  rw [Module.Basis.orientation_map, ← hD_or,
    (_root_.Orientation.map (Fin (n + 1)) D.toLinearEquiv).injective.eq_iff]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
private lemma basis_map_symm_map {n : ℕ} (f : M ≃ₘ^∞⟮I, I'⟯ M') (x : M)
    (e' : Basis (Fin (n + 1)) ℝ (TangentSpace I' (f x))) :
    (e'.map (tangentDerivEquiv f x).symm.toLinearEquiv).map
      (tangentDerivEquiv f x).toLinearEquiv = e' := by
  ext i; exact (tangentDerivEquiv f x).apply_symm_apply (e' i)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
private def pullbackTensorAt
    (hTilde : ∀ x' : M', TangentSpace I' x' →L[ℝ] TangentSpace I' x' →L[ℝ] ℝ)
    (f : M ≃ₘ^∞⟮I, I'⟯ M') (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ hTilde (f x) (mfderiv I I' f x u) (mfderiv I I' f x v)
          map_add' := fun _ _ ↦ by rw [map_add, map_add]
          map_smul' := fun _ _ ↦ by rw [map_smul, map_smul, RingHom.id_apply] }
      map_add' := fun _ _ ↦ by ext; simp [map_add]
      map_smul' := fun _ _ ↦ by ext; simp [map_smul] }

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
private lemma pullbackTensorAt_apply
    (hTilde : ∀ x' : M', TangentSpace I' x' →L[ℝ] TangentSpace I' x' →L[ℝ] ℝ)
    (f : M ≃ₘ^∞⟮I, I'⟯ M') (x : M) (v w : TangentSpace I x) :
    pullbackTensorAt hTilde f x v w =
      hTilde (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) :=
  rfl

private lemma isCarrollianAdaptedBasisAt_map_iff {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    {xiTilde : ∀ x : M', TangentSpace I' x}
    {hTilde : ∀ x : M', TangentSpace I' x →L[ℝ] TangentSpace I' x →L[ℝ] ℝ}
    (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o' f x) (x : M)
    (e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)) :
    IsCarrollianAdaptedBasisAt xiTilde hTilde o' (f x)
        (e.map (tangentDerivEquiv f x).toLinearEquiv) ↔
      IsCarrollianAdaptedBasisAt (fun y ↦ mfderiv I' I f.symm (f y) (xiTilde (f y)))
        (pullbackTensorAt hTilde f) o x e := by
  refine and_congr (basis_map_orientation_iff f hf_or x e)
    (and_congr ?_ (forall₂_congr fun _ _ ↦ Iff.rfl))
  rw [Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
  exact (tangentDerivEquiv f x).eq_symm_apply.symm

private lemma basis_repr_map_apply {d : ℕ} {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (e : Basis (Fin d) ℝ U₁) (L : U₁ ≃ₗ[ℝ] U₂) (u : U₁) (i : Fin d) :
    (e.map L).repr (L u) i = e.repr u i := by
  have hu : L u = ∑ k : Fin d, e.repr u k • (e.map L) k := by
    conv_lhs => rw [← e.sum_repr u, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul, Basis.map_apply]
  rw [hu]; exact congrFun (Basis.repr_sum_self (e.map L) (fun k ↦ e.repr u k)) i

namespace CarrollianManifold

/-- Pullback of an oriented Carrollian manifold `(M', ξ̃', h̃', o')` along an orientation-preserving
diffeomorphism `f : M ≃ₘ^∞⟮I, I'⟯ M'`. -/
def pullback {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
    {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (C' : CarrollianManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o' f x) :
    CarrollianManifold I M o where
  xiTilde x := mfderiv I' I f.symm (f x) (C'.xiTilde (f x))
  xiTilde_smooth x := by
    refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, ?_⟩
    let g : M → TangentBundle I M :=
      tangentMap I' I f.symm ∘ fun y ↦ TotalSpace.mk' E' (f y) (C'.xiTilde (f y))
    have htm : ContMDiffAt I I.tangent ∞ g x :=
      (f.symm.contMDiff.contMDiff_tangentMap le_rfl).contMDiffAt.comp x
        (C'.xiTilde_smooth.contMDiffAt.comp x f.contMDiff.contMDiffAt)
    have h2 := (contMDiffAt_totalSpace_iff.mp htm).2
    have hgproj : (g x).proj = x := f.symm_apply_apply x
    rw [hgproj] at h2
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have htriv : ∀ (z : M) (hz : z = y) (v : E),
        (trivializationAt E (TangentSpace I) x (TotalSpace.mk' E y v)).2 =
          (trivializationAt E (TangentSpace I) x (TotalSpace.mk' E z v)).2 := by
      rintro z rfl v; rfl
    exact htriv (f.symm (f y)) (f.symm_apply_apply y)
      (mfderiv I' I f.symm (f y) (C'.xiTilde (f y)))
  xiTilde_ne_zero x h0 := by
    apply C'.xiTilde_ne_zero (f x)
    have h1 := congrArg (mfderiv I I' f x) h0
    rw [map_zero] at h1
    exact ((tangentDerivEquiv f x).apply_symm_apply (C'.xiTilde (f x))).symm.trans h1
  hTilde := pullbackTensorAt C'.hTilde f
  hTilde_symm x _ _ := C'.hTilde_symm (f x) _ _
  hTilde_smooth := contMDiffAt_pullbackTensor (o' := o') C'.hTilde_smooth f
  hTilde_ker_xiTilde x w := by
    change C'.hTilde (f x)
      ((tangentDerivEquiv f x) ((tangentDerivEquiv f x).symm (C'.xiTilde (f x))))
      (mfderiv I I' f x w) = 0
    rw [(tangentDerivEquiv f x).apply_symm_apply]
    exact C'.hTilde_ker_xiTilde (f x) _
  exists_adaptedBasis x := by
    obtain ⟨e', he'⟩ := C'.exists_adaptedBasis (f x)
    refine ⟨e'.map (tangentDerivEquiv f x).symm.toLinearEquiv,
      (isCarrollianAdaptedBasisAt_map_iff (xiTilde := C'.xiTilde) (hTilde := C'.hTilde)
        f hf_or x _).mp ?_⟩
    rwa [basis_map_symm_map f x e']

@[simp]
theorem pullback_xiTilde {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
    {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (C' : CarrollianManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o' f x) (x : M) :
    (C'.pullback f hf_or).xiTilde x = mfderiv I' I f.symm (f x) (C'.xiTilde (f x)) := by
  simp [pullback]; rfl

@[simp]
theorem pullback_hTilde {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
    {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (C' : CarrollianManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o' f x)
    (x : M) (v w : TangentSpace I x) :
    (C'.pullback f hf_or).hTilde x v w =
      C'.hTilde (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) := by
  simp [pullback, pullbackTensorAt_apply]

private lemma isCarrollianAdaptedBasisAt_pullback_iff {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (C' : CarrollianManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o' f x) (x : M)
    (e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)) :
    IsCarrollianAdaptedBasisAt C'.xiTilde C'.hTilde o' (f x)
        (e.map (tangentDerivEquiv f x).toLinearEquiv) ↔
      IsCarrollianAdaptedBasisAt (C'.pullback f hf_or).xiTilde
        (C'.pullback f hf_or).hTilde o x e := by
  have h1 := isCarrollianAdaptedBasisAt_map_iff (xiTilde := C'.xiTilde) (hTilde := C'.hTilde)
    f hf_or x e
  have hxi : (fun y ↦ mfderiv I' I f.symm (f y) (C'.xiTilde (f y))) =
      (C'.pullback f hf_or).xiTilde :=
    funext fun y ↦ (C'.pullback_xiTilde f hf_or y).symm
  have hh : pullbackTensorAt C'.hTilde f = (C'.pullback f hf_or).hTilde := by
    simp [pullback]
  rwa [hxi, hh] at h1

/-- Pullback compatibility of the canonical Carrollian volume form. -/
theorem mpullback_volumeForm {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
    {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (C' : CarrollianManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o' f x) :
    SmoothForm.mpullback f f.contMDiff C'.volumeForm = (C'.pullback f hf_or).volumeForm := by
  ext x v; obtain ⟨e, he⟩ := (C'.pullback f hf_or).exists_adaptedBasis x
  have he' := (isCarrollianAdaptedBasisAt_pullback_iff C' f hf_or x e).mpr he
  rw [SmoothForm.mpullback_apply, C'.coe_volumeForm, C'.volumeFormAt_eq_of_adapted he',
    (C'.pullback f hf_or).coe_volumeForm, (C'.pullback f hf_or).volumeFormAt_eq_of_adapted he,
    ManifoldFrame.volumeForm_apply, ManifoldFrame.volumeForm_apply]
  congr 1; ext i j
  rw [Basis.toMatrix_apply, Basis.toMatrix_apply]
  exact basis_repr_map_apply e (tangentDerivEquiv f x).toLinearEquiv (v j) i

/-- Pullback compatibility of the canonical Carrollian dual top form. -/
theorem dualTopFormAt_pullback {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
    {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (C' : CarrollianManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o' f x)
    (x : M) (α : Fin (n + 1) → (TangentSpace I x →L[ℝ] ℝ)) :
    C'.dualTopFormAt (f x) (fun j ↦ (α j).comp (mfderiv I' I f.symm (f x))) =
      (C'.pullback f hf_or).dualTopFormAt x α := by
  obtain ⟨e, he⟩ := (C'.pullback f hf_or).exists_adaptedBasis x
  have he' := (isCarrollianAdaptedBasisAt_pullback_iff C' f hf_or x e).mpr he
  rw [C'.dualTopFormAt_eq_of_adapted he', (C'.pullback f hf_or).dualTopFormAt_eq_of_adapted he,
    ManifoldFrame.dualTopForm_apply, ManifoldFrame.dualTopForm_apply]
  congr 1; ext i j
  simp only [Matrix.of_apply, Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
  exact congrArg (α j) ((tangentDerivEquiv f x).symm_apply_apply (e i))

/-- Frame compatibility of the canonical Carrollian top polyvector under pullback. -/
theorem topPolyvectorAt_pullback_eq {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
    {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (C' : CarrollianManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o' f x) (x : M)
    {e' : Basis (Fin (n + 1)) ℝ (TangentSpace I' (f x))}
    (he' : IsCarrollianAdaptedBasisAt C'.xiTilde C'.hTilde o' (f x) e') :
    (C'.pullback f hf_or).topPolyvectorAt x =
      ManifoldFrame.topPolyvector
        (e'.map (LinearEquiv.ofLinearMap
          (mfderiv I' I f.symm (f x)).toLinearMap (mfderiv I I' f x).toLinearMap
          (LinearMap.ext fun v : TangentSpace I x ↦ by
            have h := DFunLike.congr_fun (mfderiv_comp x
              ((f.symm.contMDiff.mdifferentiable (by simp)) (f x))
              ((f.contMDiff.mdifferentiable (by simp)) x)) v
            have hid : (f.symm : M' → M) ∘ f = id := funext f.symm_apply_apply
            change (mfderiv I' I f.symm (f x) ∘SL mfderiv I I' f x) v = v
            rw [← h, show mfderiv I I ((f.symm : M' → M) ∘ f) x = mfderiv I I id x by rw [hid],
              mfderiv_id]
            rfl)
          (LinearMap.ext fun w : TangentSpace I' (f x) ↦ by
            have h : mfderiv I I' f (f.symm (f x)) (mfderiv I' I f.symm (f x) w) = w := by
              have hc := DFunLike.congr_fun (mfderiv_comp (f x)
                ((f.contMDiff.mdifferentiable (by simp)) (f.symm (f x)))
                ((f.symm.contMDiff.mdifferentiable (by simp)) (f x))) w
              have hid : (f : M → M') ∘ f.symm = id := funext f.apply_symm_apply
              change (mfderiv I I' f (f.symm (f x)) ∘SL mfderiv I' I f.symm (f x)) w = w
              rw [← hc, show mfderiv I' I' ((f : M → M') ∘ f.symm) (f x) =
                mfderiv I' I' id (f x) by rw [hid], mfderiv_id]
              rfl
            rwa [f.symm_apply_apply x] at h))) := by
  have heq : ∀ h1 h2, e'.map (LinearEquiv.ofLinearMap
      (mfderiv I' I f.symm (f x)).toLinearMap (mfderiv I I' f x).toLinearMap h1 h2) =
      e'.map (tangentDerivEquiv f x).symm.toLinearEquiv := fun _ _ ↦ by
    ext i; rfl
  rw [heq]
  exact (C'.pullback f hf_or).topPolyvectorAt_eq_of_adapted
    ((isCarrollianAdaptedBasisAt_pullback_iff C' f hf_or x _).mp
      (by rwa [basis_map_symm_map f x e']))

end CarrollianManifold

/-- A self-diffeomorphism `f : M ≃ₘ^∞⟮I, I⟯ M` preserves the Carrollian structure `(ξ̃, h̃)` if
`df_x(ξ̃_x) = ξ̃_{f x}` and `f^* h̃ = h̃`. -/
@[expose] def IsCarrollianStructurePreserving {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))}
    (C : CarrollianManifold I M o) (f : M ≃ₘ^∞⟮I, I⟯ M) : Prop :=
  (∀ x : M, mfderiv I I f x (C.xiTilde x) = C.xiTilde (f x)) ∧
    ∀ (x : M) (v w : TangentSpace I x),
      C.hTilde (f x) (mfderiv I I f x v) (mfderiv I I f x w) = C.hTilde x v w

theorem isCarrollianStructurePreserving_iff {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))}
    (C : CarrollianManifold I M o) (f : M ≃ₘ^∞⟮I, I⟯ M) :
    IsCarrollianStructurePreserving C f ↔
      (∀ x : M, mfderiv I I f x (C.xiTilde x) = C.xiTilde (f x)) ∧
        ∀ (x : M) (v w : TangentSpace I x),
          C.hTilde (f x) (mfderiv I I f x v) (mfderiv I I f x w) = C.hTilde x v w :=
  Iff.rfl

/-- The identity diffeomorphism preserves any Carrollian structure. -/
theorem isCarrollianStructurePreserving_refl {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o) :
    IsCarrollianStructurePreserving C (Diffeomorph.refl I M ∞) := by
  refine ⟨fun x ↦ ?_, fun x v w ↦ ?_⟩
  · change mfderiv I I id x (C.xiTilde x) = C.xiTilde x; rw [mfderiv_id]; rfl
  · change C.hTilde x (mfderiv I I id x v) (mfderiv I I id x w) = C.hTilde x v w
    rw [mfderiv_id]; rfl

/-- Carrollian structure-preserving diffeomorphisms are closed under composition. -/
theorem isCarrollianStructurePreserving_trans {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {C : CarrollianManifold I M o}
    {f₁ f₂ : M ≃ₘ^∞⟮I, I⟯ M}
    (hf₁ : IsCarrollianStructurePreserving C f₁)
    (hf₂ : IsCarrollianStructurePreserving C f₂) :
    IsCarrollianStructurePreserving C (f₁.trans f₂) := by
  have hd (x : M) (u : TangentSpace I x) :
      mfderiv I I (f₁.trans f₂) x u = mfderiv I I f₂ (f₁ x) (mfderiv I I f₁ x u) :=
    DFunLike.congr_fun (mfderiv_comp x
      ((f₂.contMDiff.mdifferentiable (by simp)) (f₁ x))
      ((f₁.contMDiff.mdifferentiable (by simp)) x)) u
  refine ⟨fun x ↦ ?_, fun x v w ↦ ?_⟩
  · rw [hd, hf₁.1 x, hf₂.1 (f₁ x)]; rfl
  · change C.hTilde (f₂ (f₁ x)) (mfderiv I I (f₁.trans f₂) x v)
      (mfderiv I I (f₁.trans f₂) x w) = C.hTilde x v w
    rw [hd, hd, hf₂.2 (f₁ x), hf₁.2 x]

/-- The inverse of a Carrollian structure-preserving diffeomorphism is structure-preserving. -/
theorem isCarrollianStructurePreserving_symm {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {C : CarrollianManifold I M o}
    {f : M ≃ₘ^∞⟮I, I⟯ M} (hf : IsCarrollianStructurePreserving C f) :
    IsCarrollianStructurePreserving C f.symm := by
  refine ⟨fun x ↦ ?_, fun x v w ↦ ?_⟩
  · generalize hy : f.symm x = y; have hfy : f y = x := hy ▸ f.apply_symm_apply x; subst hfy
    refine (tangentDerivEquiv f y).injective ?_
    change mfderiv I I f y (mfderiv I I f.symm (f y) (C.xiTilde (f y))) =
      mfderiv I I f y (C.xiTilde y)
    rw [hf.1 y]; exact (tangentDerivEquiv f y).apply_symm_apply (C.xiTilde (f y))
  · generalize hy : f.symm x = y; have hfy : f y = x := hy ▸ f.apply_symm_apply x; subst hfy
    have h2 := hf.2 y (mfderiv I I f.symm (f y) v) (mfderiv I I f.symm (f y) w)
    change C.hTilde (f y) ((tangentDerivEquiv f y) ((tangentDerivEquiv f y).symm v))
      ((tangentDerivEquiv f y) ((tangentDerivEquiv f y).symm w)) = _ at h2
    rw [(tangentDerivEquiv f y).apply_symm_apply v,
      (tangentDerivEquiv f y).apply_symm_apply w] at h2; exact h2.symm

private lemma carrollianManifold_ext_xiTilde_hTilde {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {C₁ C₂ : CarrollianManifold I M o}
    (hxi : C₁.xiTilde = C₂.xiTilde) (hh : C₁.hTilde = C₂.hTilde) : C₁ = C₂ := by
  cases C₁; cases C₂; dsimp only at hxi hh; subst hxi hh; rfl

/-- For an orientation-preserving Carrollian structure-preserving diffeomorphism `f`,
`C.pullback f hf_or = C`. -/
theorem CarrollianManifold.pullback_eq_self {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    {f : M ≃ₘ^∞⟮I, I⟯ M}
    (hf_or : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o f x)
    (hf_str : IsCarrollianStructurePreserving C f) :
    C.pullback f hf_or = C :=
  carrollianManifold_ext_xiTilde_hTilde
    (by ext x; rw [CarrollianManifold.pullback_xiTilde, ← hf_str.1 x]
        exact mfderiv_symm_comp_mfderiv_apply f x (C.xiTilde x))
    (by ext x v w; rw [CarrollianManifold.pullback_hTilde]; exact hf_str.2 x v w)

end PullbackAndSymmetry

end DifferentialGeometry
