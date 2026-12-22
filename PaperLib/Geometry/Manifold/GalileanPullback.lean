module

public import PaperLib.Geometry.Manifold.GalileanStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic

import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Pullback and Automorphisms of Oriented Galilean Manifolds

This module develops functoriality of oriented `(1 + n)`-dimensional Galilean structures under
orientation-preserving diffeomorphisms:

1. **Pullback of Galilean structures** (`DifferentialGeometry.GalileanManifold.pullback`): given an
   orientation-preserving smooth diffeomorphism `f : M ≃ₘ^∞⟮I, I'⟯ M'` and an oriented Galilean
   manifold `(M', ξ', h', o')`, constructs the pulled-back Galilean manifold on `(M, o)`.
2. **Compatibility of canonical volume tensors** (`GalileanManifold.mpullback_volumeForm`,
   `GalileanManifold.dualTopFormAt_pullback`, `GalileanManifold.topPolyvectorAt_pullback_eq`).
3. **Galilean structure-preserving diffeomorphisms**
   (`DifferentialGeometry.IsGalileanStructurePreserving`): groupoid/group laws (`refl`, `trans`,
   `symm`) and self-pullback invariance (`GalileanManifold.pullback_eq_self`).

All results are proved under standard Lean axioms.

## References

* Marián Fecko, *Galilean and Carrollian Hodge star operators*, arXiv:2206.09788 (2022) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace DifferentialGeometry

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology exteriorPower

section Pullback

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [FiniteDimensional ℝ E']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

private def covectorOfOneForm {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (α : V [⋀^Fin 1]→L[ℝ] ℝ) : V →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).symm α

private lemma covectorOfOneForm_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (α : V [⋀^Fin 1]→L[ℝ] ℝ) (v : V) :
    covectorOfOneForm α v = α ![v] := by
  rw [covectorOfOneForm, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply,
    Matrix.vec_single_eq_const]

private def tangentDerivEquiv (f : M ≃ₘ^∞⟮I, I'⟯ M') (x : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace I' (f x) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (mfderiv I I' f x) (mfderiv I' I f.symm (f x))
    (ContinuousLinearMap.ext (f.mfderiv_apply_mfderiv_symm_apply (by simp) x))
    (ContinuousLinearMap.ext (f.mfderiv_symm_apply_mfderiv_apply (by simp) x))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
private lemma coe_tangentDerivEquiv (f : M ≃ₘ^∞⟮I, I'⟯ M') (x : M) :
    (tangentDerivEquiv f x : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x :=
  rfl

private def pullbackCotensorAt
    (h' : ∀ x' : M', (TangentSpace I' x' →L[ℝ] ℝ) →L[ℝ] (TangentSpace I' x' →L[ℝ] ℝ) →L[ℝ] ℝ)
    (f : M ≃ₘ^∞⟮I, I'⟯ M') (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun α ↦ LinearMap.toContinuousLinearMap
        { toFun := fun β ↦ h' (f x) (α.comp (mfderiv I' I f.symm (f x)))
            (β.comp (mfderiv I' I f.symm (f x)))
          map_add' := fun β₁ β₂ ↦ by
            have hcomp : (β₁ + β₂).comp (mfderiv I' I f.symm (f x)) =
                β₁.comp (mfderiv I' I f.symm (f x)) + β₂.comp (mfderiv I' I f.symm (f x)) := by
              ext w; rfl
            rw [hcomp, map_add]
          map_smul' := fun c β ↦ by
            have hcomp : (c • β).comp (mfderiv I' I f.symm (f x)) =
                c • β.comp (mfderiv I' I f.symm (f x)) := by
              ext w; rfl
            rw [hcomp, map_smul, RingHom.id_apply] }
      map_add' := fun α₁ α₂ ↦ by
        ext β
        have hcomp : (α₁ + α₂).comp (mfderiv I' I f.symm (f x)) =
            α₁.comp (mfderiv I' I f.symm (f x)) + α₂.comp (mfderiv I' I f.symm (f x)) := by
          ext w; rfl
        change h' (f x) ((α₁ + α₂).comp (mfderiv I' I f.symm (f x))) _ =
          h' (f x) (α₁.comp (mfderiv I' I f.symm (f x))) _ +
          h' (f x) (α₂.comp (mfderiv I' I f.symm (f x))) _
        rw [hcomp, map_add, add_apply]
      map_smul' := fun c α ↦ by
        ext β
        have hcomp : (c • α).comp (mfderiv I' I f.symm (f x)) =
            c • α.comp (mfderiv I' I f.symm (f x)) := by
          ext w; rfl
        change h' (f x) ((c • α).comp (mfderiv I' I f.symm (f x))) _ =
          c • h' (f x) (α.comp (mfderiv I' I f.symm (f x))) _
        rw [hcomp, map_smul, smul_apply] }

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
private lemma pullbackCotensorAt_apply
    (h' : ∀ x' : M', (TangentSpace I' x' →L[ℝ] ℝ) →L[ℝ] (TangentSpace I' x' →L[ℝ] ℝ) →L[ℝ] ℝ)
    (f : M ≃ₘ^∞⟮I, I'⟯ M') (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    pullbackCotensorAt h' f x α β =
      h' (f x) (α.comp (mfderiv I' I f.symm (f x))) (β.comp (mfderiv I' I f.symm (f x))) :=
  rfl

private lemma basis_repr_map_apply {d : ℕ} {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    (e : Basis (Fin d) ℝ U₁) (L : U₁ ≃ₗ[ℝ] U₂) (u : U₁) (i : Fin d) :
    (e.map L).repr (L u) i = e.repr u i := by
  have hu : L u = ∑ k : Fin d, e.repr u k • (e.map L) k := by
    conv_lhs => rw [← e.sum_repr u, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul, Basis.map_apply]
  rw [hu]; exact congrFun (Basis.repr_sum_self (e.map L) (fun k ↦ e.repr u k)) i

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

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
private lemma continuousDualBasis_map {d : ℕ} {x : M} (e : Basis (Fin d) ℝ (TangentSpace I x))
    (f : M ≃ₘ^∞⟮I, I'⟯ M') (a : Fin d) :
    ManifoldFrame.continuousDualBasis (e.map (tangentDerivEquiv f x).toLinearEquiv) a =
      (ManifoldFrame.continuousDualBasis e a).comp (mfderiv I' I f.symm (f x)) := by
  let D := tangentDerivEquiv f x
  let e' : Basis (Fin d) ℝ (TangentSpace I' (f x)) := e.map D.toLinearEquiv
  ext w
  conv_lhs => rw [← e'.sum_repr w, map_sum]
  conv_rhs => rw [← e'.sum_repr w, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [map_smul, smul_eq_mul]; congr 1
  change ManifoldFrame.continuousDualBasis e' a (e' b) =
    ManifoldFrame.continuousDualBasis e a (D.symm (D (e b)))
  rw [D.symm_apply_apply, ManifoldFrame.continuousDualBasis_apply,
    ManifoldFrame.continuousDualBasis_apply, Basis.repr_self, Basis.repr_self]

private lemma bil_sum_sum {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    (B : U →L[ℝ] U →L[ℝ] ℝ) {d : ℕ} (c₁ c₂ : Fin d → ℝ) (u : Fin d → U) :
    B (∑ r, c₁ r • u r) (∑ s, c₂ s • u s) = ∑ r, ∑ s, c₁ r * (c₂ s * B (u r) (u s)) := by
  have hsum_apply (s : Finset (Fin d)) (g : Fin d → U →L[ℝ] ℝ) (w : U) :
      (∑ r ∈ s, g r) w = ∑ r ∈ s, g r w := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [map_sum B, hsum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma contMDiffAt_pullbackCotensor {n : ℕ}
    {Hfield : ∀ x' : M', (TangentSpace I' x' →L[ℝ] ℝ) →L[ℝ] (TangentSpace I' x' →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hH : ∀ (x₀' : M') (b' : Basis (Fin (n + 1)) ℝ E') (i j : Fin (n + 1)),
      ContMDiffAt I' 𝓘(ℝ, ℝ) ∞
        (fun y' ↦ @dite ℝ (y' ∈ (trivializationAt E' (TangentSpace I') x₀').baseSet)
          (Classical.propDecidable _)
          (fun hy' ↦ Hfield y'
            (ManifoldFrame.continuousDualBasis
              ((trivializationAt E' (TangentSpace I') x₀').basisAt b' hy') i)
            (ManifoldFrame.continuousDualBasis
              ((trivializationAt E' (TangentSpace I') x₀').basisAt b' hy') j))
          (fun _ ↦ 0)) x₀')
    (f : M ≃ₘ^∞⟮I, I'⟯ M') (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _)
        (fun hy ↦ Hfield (f y)
          ((ManifoldFrame.continuousDualBasis
            ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) i).comp
            (mfderiv I' I f.symm (f y)))
          ((ManifoldFrame.continuousDualBasis
            ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) j).comp
            (mfderiv I' I f.symm (f y))))
        (fun _ ↦ 0)) x₀ := by
  let e₀ := trivializationAt E (TangentSpace I) x₀
  let e₁ := trivializationAt E' (TangentSpace I') (f x₀)
  have hdim' : Module.finrank ℝ E' = n + 1 := by
    have he1 : Module.finrank ℝ (TangentSpace I' (f x₀)) = Module.finrank ℝ E' :=
      ((trivializationAt E' (TangentSpace I') (f x₀)).continuousLinearEquivAt ℝ (f x₀)
        (FiberBundle.mem_baseSet_trivializationAt' (f x₀))).toLinearEquiv.finrank_eq
    have he0 : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E :=
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x₀
        (FiberBundle.mem_baseSet_trivializationAt' x₀)).toLinearEquiv.finrank_eq
    rw [← he1, (tangentDerivEquiv f x₀).toLinearEquiv.finrank_eq.symm, he0,
      Module.finrank_eq_card_basis b, Fintype.card_fin]
  let b' := Module.finBasisOfFinrankEq ℝ E' hdim'
  let coeff (k r : Fin (n + 1)) (y : M) : ℝ :=
    b.repr (inTangentCoordinates I' I id f.symm (mfderiv I' I f.symm) (f x₀) (f y) (b' r)) k
  let Bcomp (r s : Fin (n + 1)) (y : M) : ℝ :=
    @dite ℝ (f y ∈ e₁.baseSet) (Classical.propDecidable _)
      (fun hfy ↦ Hfield (f y) (ManifoldFrame.continuousDualBasis (e₁.basisAt b' hfy) r)
        (ManifoldFrame.continuousDualBasis (e₁.basisAt b' hfy) s)) (fun _ ↦ 0)
  have hcoeff (k r : Fin (n + 1)) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (coeff k r) x₀ :=
    ((b.coord k).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp (f x₀)
      (((f.symm.contMDiff.contMDiffAt (x := f x₀)).mfderiv_const (m := ∞) (n := ∞)
        (by simp)).clm_apply contMDiffAt_const)).comp x₀ f.contMDiff.contMDiffAt
  have hsum : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
        coeff i r y * (coeff j s y * Bcomp r s y)) x₀ :=
    ContMDiffAt.sum fun r _ ↦ ContMDiffAt.sum fun s _ ↦
      (hcoeff i r).mul ((hcoeff j s).mul ((hH (f x₀) b' r s).comp x₀ f.contMDiff.contMDiffAt))
  refine hsum.congr_of_eventuallyEq ?_
  have hs₀ := e₀.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
  have hs₁ := e₁.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (f x₀))
  filter_upwards [Filter.inter_mem hs₀ (f.continuous.continuousAt.preimage_mem_nhds hs₁)]
    with y ⟨hy, hfy⟩
  have hfy' : f y ∈ e₁.baseSet := hfy
  have hexpand (k : Fin (n + 1)) :
      (ManifoldFrame.continuousDualBasis (e₀.basisAt b hy) k).comp (mfderiv I' I f.symm (f y)) =
        ∑ r : Fin (n +
          1), coeff k r y • ManifoldFrame.continuousDualBasis (e₁.basisAt b' hfy') r := by
    let fy := e₀.basisAt b hy; let gy := e₁.basisAt b' hfy'
    let D := tangentDerivEquiv f y
    have hDsymm : (D.symm : TangentSpace I' (f y) →L[ℝ] TangentSpace I y) =
        mfderiv I' I f.symm (f y) := rfl
    ext w; conv_lhs => rw [← gy.sum_repr w]
    change (ManifoldFrame.continuousDualBasis fy k)
      ((D.symm : TangentSpace I' (f y) →L[ℝ] TangentSpace I y) (∑ m, (gy.repr w) m • gy m)) = _
    rw [map_sum (D.symm : TangentSpace I' (f y) →L[ℝ] TangentSpace I y),
      map_sum (ManifoldFrame.continuousDualBasis fy k)]
    conv_rhs =>
      rw [← gy.sum_repr w,
        map_sum (∑ r : Fin (n + 1), coeff k r y • ManifoldFrame.continuousDualBasis gy r)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul (D.symm : TangentSpace I' (f y) →L[ℝ] TangentSpace I y),
      map_smul (∑ r : Fin (n + 1), coeff k r y • ManifoldFrame.continuousDualBasis gy r),
      map_smul (ManifoldFrame.continuousDualBasis fy k), smul_eq_mul, smul_eq_mul]
    congr 1
    have hsum_m :
        (∑ r : Fin (n + 1), coeff k r y • ManifoldFrame.continuousDualBasis gy r) (gy m) =
          coeff k m y := by
      rw [sum_apply, Finset.sum_eq_single m]
      · simp [ManifoldFrame.continuousDualBasis_apply, Basis.repr_self]
      · intro r _ hrm; simp [ManifoldFrame.continuousDualBasis_apply, Basis.repr_self, Ne.symm hrm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [hsum_m, ManifoldFrame.continuousDualBasis_apply, basisAt_repr_eq x₀ b hy]
    dsimp only [coeff, gy]; congr 1
    rw [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Trivialization.coe_continuousLinearEquivAt_eq, f.symm_apply_apply x₀, f.symm_apply_apply y]
    exact congrArg b.repr
      (congrArg ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y)
        (congrArg (mfderiv I' I f.symm (f y))
          (TauCeti.Manifold.basisAt_apply (e := e₁) (b := b') (hx := hfy') m)))
  rw [dite_eq_left_of_eq_true (eq_true hy), hexpand i, hexpand j, bil_sum_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [Bcomp]
  rw [dite_eq_left_of_eq_true (eq_true hfy')]

private lemma isGalileanAdaptedBasisAt_map_iff {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    {xi' : SmoothForm I' M' ℝ 1}
    {h' : ∀ x' : M', (TangentSpace I' x' →L[ℝ] ℝ) →L[ℝ] (TangentSpace I' x' →L[ℝ] ℝ) →L[ℝ] ℝ}
    (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x : M, Manifold.Orientation.IsOrientationPreservingAt o o' f x) (x : M)
    (e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)) :
    IsGalileanAdaptedBasisAt xi' h' o' (f x) (e.map (tangentDerivEquiv f x).toLinearEquiv) ↔
      IsGalileanAdaptedBasisAt (SmoothForm.mpullback f f.contMDiff xi')
        (pullbackCotensorAt h' f) o x e := by
  let D := tangentDerivEquiv f x
  have hor_iff :
      (e.map D.toLinearEquiv).orientation = o'.orientationAt (f x) ↔
        e.orientation = o.orientationAt x := by
    have hD_or : _root_.Orientation.map (Fin (n + 1)) D.toLinearEquiv (o.orientationAt x) =
        o'.orientationAt (f x) :=
      (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o' f x D
        (coe_tangentDerivEquiv f x)).mp (hf_or x)
    rw [Module.Basis.orientation_map, ← hD_or,
      (_root_.Orientation.map (Fin (n + 1)) D.toLinearEquiv).injective.eq_iff]
  have hxi_iff :
      (∀ a : Fin (n + 1), xi'.val (f x) ![(e.map D.toLinearEquiv) a] = if a = 0 then 1 else 0) ↔
        (∀ a : Fin (n + 1),
          (SmoothForm.mpullback f f.contMDiff xi').val x ![e a] = if a = 0 then 1 else 0) := by
    refine forall_congr' fun a ↦ ?_
    rw [SmoothForm.mpullback_apply,
      show (fun i : Fin 1 ↦ mfderiv I I' f x ((![e a] : Fin 1 → _) i)) =
        ![(e.map D.toLinearEquiv) a] by ext i; fin_cases i; rfl]
  have hh_iff :
      (∀ a b : Fin (n + 1),
        h' (f x) (ManifoldFrame.continuousDualBasis (e.map D.toLinearEquiv) a)
          (ManifoldFrame.continuousDualBasis (e.map D.toLinearEquiv) b) =
            if a = b ∧ a ≠ 0 then 1 else 0) ↔
      (∀ a b : Fin (n + 1),
        pullbackCotensorAt h' f x (ManifoldFrame.continuousDualBasis e a)
          (ManifoldFrame.continuousDualBasis e b) = if a = b ∧ a ≠ 0 then 1 else 0) := by
    refine forall₂_congr fun a b ↦ ?_
    rw [continuousDualBasis_map e f a, continuousDualBasis_map e f b, pullbackCotensorAt_apply]
  exact and_congr hor_iff (and_congr hxi_iff hh_iff)

/-- Pullback of an oriented Galilean manifold `(M', ξ', h', o')` along an orientation-preserving
diffeomorphism `f : M ≃ₘ^∞⟮I, I'⟯ M'`. -/
def GalileanManifold.pullback {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (G' : GalileanManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x : M, Manifold.Orientation.IsOrientationPreservingAt o o' f x) :
    GalileanManifold I M o where
  xi := SmoothForm.mpullback f f.contMDiff G'.xi
  xi_ne_zero x h0 := by
    apply G'.xi_ne_zero (f x); ext w
    have h1 : (SmoothForm.mpullback f f.contMDiff G'.xi).val x
        (fun i ↦ (tangentDerivEquiv f x).symm (w i)) = 0 := by
      rw [h0]; rfl
    rw [SmoothForm.mpullback_apply] at h1
    have hw : (fun i ↦ mfderiv I I' f x ((tangentDerivEquiv f x).symm (w i))) = w := by
      ext i; exact (tangentDerivEquiv f x).apply_symm_apply (w i)
    rwa [hw] at h1
  h := pullbackCotensorAt G'.h f
  h_symm x _ _ := G'.h_symm (f x) _ _
  h_smooth := contMDiffAt_pullbackCotensor G'.h_smooth f
  h_ker_xi x α := by
    have hxi_eq : (covectorOfOneForm ((SmoothForm.mpullback f f.contMDiff G'.xi).val x)).comp
        (mfderiv I' I f.symm (f x)) = covectorOfOneForm (G'.xi.val (f x)) := by
      ext w
      change covectorOfOneForm ((SmoothForm.mpullback f f.contMDiff G'.xi).val x)
        ((tangentDerivEquiv f x).symm w) = covectorOfOneForm (G'.xi.val (f x)) w
      rw [covectorOfOneForm_apply, covectorOfOneForm_apply, SmoothForm.mpullback_apply]
      congr 1; ext i; fin_cases i; exact (tangentDerivEquiv f x).apply_symm_apply w
    rw [pullbackCotensorAt_apply]
    change G'.h (f x) ((covectorOfOneForm ((SmoothForm.mpullback f f.contMDiff G'.xi).val x)).comp
      (mfderiv I' I f.symm (f x))) _ = 0
    rw [hxi_eq]; exact G'.h_ker_xi (f x) _
  exists_adaptedBasis x := by
    obtain ⟨e', he'⟩ := G'.exists_adaptedBasis (f x)
    refine ⟨e'.map (tangentDerivEquiv f x).symm.toLinearEquiv,
      (isGalileanAdaptedBasisAt_map_iff f hf_or x _).mp ?_⟩
    have hmap : (e'.map (tangentDerivEquiv f x).symm.toLinearEquiv).map
        (tangentDerivEquiv f x).toLinearEquiv = e' := by
      ext i; exact (tangentDerivEquiv f x).apply_symm_apply (e' i)
    rwa [hmap]

@[simp]
theorem GalileanManifold.pullback_xi {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (G' : GalileanManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x : M, Manifold.Orientation.IsOrientationPreservingAt o o' f x) :
    (G'.pullback f hf_or).xi = SmoothForm.mpullback f f.contMDiff G'.xi := by
  simp [GalileanManifold.pullback]

@[simp]
theorem GalileanManifold.pullback_h {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (G' : GalileanManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x : M, Manifold.Orientation.IsOrientationPreservingAt o o' f x)
    (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    (G'.pullback f hf_or).h x α β =
      G'.h (f x) (α.comp (mfderiv I' I f.symm (f x))) (β.comp (mfderiv I' I f.symm (f x))) := by
  simp [GalileanManifold.pullback, pullbackCotensorAt_apply]

private lemma isGalileanAdaptedBasisAt_pullback_iff {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (G' : GalileanManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x : M, Manifold.Orientation.IsOrientationPreservingAt o o' f x) (x : M)
    (e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)) :
    IsGalileanAdaptedBasisAt G'.xi G'.h o' (f x)
        (e.map (tangentDerivEquiv f x).toLinearEquiv) ↔
      IsGalileanAdaptedBasisAt (G'.pullback f hf_or).xi (G'.pullback f hf_or).h o x e := by
  have h1 := isGalileanAdaptedBasisAt_map_iff (xi' := G'.xi) (h' := G'.h) f hf_or x e
  have hxi : SmoothForm.mpullback f f.contMDiff G'.xi = (G'.pullback f hf_or).xi :=
    (G'.pullback_xi f hf_or).symm
  have hh : pullbackCotensorAt G'.h f = (G'.pullback f hf_or).h := by
    simp [GalileanManifold.pullback]
  rwa [hxi, hh] at h1

/-- Pullback compatibility of the canonical Galilean volume form. -/
theorem GalileanManifold.mpullback_volumeForm {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (G' : GalileanManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x : M, Manifold.Orientation.IsOrientationPreservingAt o o' f x) :
    SmoothForm.mpullback f f.contMDiff G'.volumeForm = (G'.pullback f hf_or).volumeForm := by
  ext x v
  obtain ⟨e, he⟩ := (G'.pullback f hf_or).exists_adaptedBasis x
  have he' := (isGalileanAdaptedBasisAt_pullback_iff G' f hf_or x e).mpr he
  rw [SmoothForm.mpullback_apply, G'.coe_volumeForm, G'.volumeFormAt_eq_of_adapted he',
    (G'.pullback f hf_or).coe_volumeForm, (G'.pullback f hf_or).volumeFormAt_eq_of_adapted he,
    ManifoldFrame.volumeForm_apply, ManifoldFrame.volumeForm_apply]
  congr 1; ext i j
  rw [Basis.toMatrix_apply, Basis.toMatrix_apply]
  exact basis_repr_map_apply e (tangentDerivEquiv f x).toLinearEquiv (v j) i

/-- Pullback compatibility of the canonical Galilean dual top form. -/
theorem GalileanManifold.dualTopFormAt_pullback {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (G' : GalileanManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x : M, Manifold.Orientation.IsOrientationPreservingAt o o' f x)
    (x : M) (α : Fin (n + 1) → (TangentSpace I x →L[ℝ] ℝ)) :
    G'.dualTopFormAt (f x) (fun j ↦ (α j).comp (mfderiv I' I f.symm (f x))) =
      (G'.pullback f hf_or).dualTopFormAt x α := by
  obtain ⟨e, he⟩ := (G'.pullback f hf_or).exists_adaptedBasis x
  have he' := (isGalileanAdaptedBasisAt_pullback_iff G' f hf_or x e).mpr he
  rw [G'.dualTopFormAt_eq_of_adapted he', (G'.pullback f hf_or).dualTopFormAt_eq_of_adapted he,
    ManifoldFrame.dualTopForm_apply, ManifoldFrame.dualTopForm_apply]
  congr 1; ext i j
  simp only [Matrix.of_apply, Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
  exact congrArg (α j) ((tangentDerivEquiv f x).symm_apply_apply (e i))

/-- Frame compatibility of the canonical Galilean top polyvector under pullback. -/
theorem GalileanManifold.topPolyvectorAt_pullback_eq {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation I' M' (Fin (n + 1))}
    (G' : GalileanManifold I' M' o') (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf_or : ∀ x : M, Manifold.Orientation.IsOrientationPreservingAt o o' f x)
    (x : M) {e' : Basis (Fin (n + 1)) ℝ (TangentSpace I' (f x))}
    (he' : IsGalileanAdaptedBasisAt G'.xi G'.h o' (f x) e') :
    (G'.pullback f hf_or).topPolyvectorAt x =
      ManifoldFrame.topPolyvector
        (e'.map
          { toLinearMap := (mfderiv I' I f.symm (f x)).toLinearMap
            invFun := mfderiv I I' f x
            left_inv := fun w ↦ f.mfderiv_apply_mfderiv_symm_apply (by simp) x w
            right_inv := fun v ↦ f.mfderiv_symm_apply_mfderiv_apply (by simp) x v }) := by
  have hbas : e'.map
      { toLinearMap := (mfderiv I' I f.symm (f x)).toLinearMap
        invFun := mfderiv I I' f x
        left_inv := fun w ↦ f.mfderiv_apply_mfderiv_symm_apply (by simp) x w
        right_inv := fun v ↦ f.mfderiv_symm_apply_mfderiv_apply (by simp) x v } =
      e'.map (tangentDerivEquiv f x).symm.toLinearEquiv := by
    ext i; rfl
  rw [hbas]
  refine (G'.pullback f hf_or).topPolyvectorAt_eq_of_adapted
    ((isGalileanAdaptedBasisAt_pullback_iff G' f hf_or x _).mp ?_)
  have hmap : (e'.map (tangentDerivEquiv f x).symm.toLinearEquiv).map
      (tangentDerivEquiv f x).toLinearEquiv = e' := by
    ext i; exact (tangentDerivEquiv f x).apply_symm_apply (e' i)
  rwa [hmap]

/-- A smooth self-diffeomorphism `f : M ≃ₘ^∞⟮I, I⟯ M` preserves the oriented Galilean structure
`(M, ξ, h, o)` if it is orientation-preserving and leaves `ξ` and `h` invariant under pullback. -/
@[expose] def IsGalileanStructurePreserving {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))}
    (G : GalileanManifold I M o) (f : M ≃ₘ^∞⟮I, I⟯ M) : Prop :=
  (∀ x : M, Manifold.Orientation.IsOrientationPreservingAt o o f x) ∧
    SmoothForm.mpullback f f.contMDiff G.xi = G.xi ∧
    ∀ (x : M) (α β : TangentSpace I x →L[ℝ] ℝ),
      G.h (f x) (α.comp (mfderiv I I f.symm (f x))) (β.comp (mfderiv I I f.symm (f x))) =
        G.h x α β

/-- Characterization of `IsGalileanStructurePreserving`. -/
theorem isGalileanStructurePreserving_iff {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))}
    (G : GalileanManifold I M o) (f : M ≃ₘ^∞⟮I, I⟯ M) :
    IsGalileanStructurePreserving G f ↔
      (∀ x : M, Manifold.Orientation.IsOrientationPreservingAt o o f x) ∧
        SmoothForm.mpullback f f.contMDiff G.xi = G.xi ∧
        ∀ (x : M) (α β : TangentSpace I x →L[ℝ] ℝ),
          G.h (f x) (α.comp (mfderiv I I f.symm (f x))) (β.comp (mfderiv I I f.symm (f x))) =
            G.h x α β :=
  Iff.rfl

/-- The identity diffeomorphism preserves any oriented Galilean structure. -/
theorem isGalileanStructurePreserving_refl {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o) :
    IsGalileanStructurePreserving G (Diffeomorph.refl I M ∞) := by
  refine ⟨fun x ↦ Manifold.Orientation.isOrientationPreservingAt_id o x, ?_, ?_⟩
  · simp only [Diffeomorph.coe_refl]
    exact congrArg (fun L : SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 1 ↦ L G.xi)
      SmoothForm.mpullback_id
  · intro x α β
    rw [Diffeomorph.symm_refl, Diffeomorph.coe_refl, id_eq, mfderiv_id,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_id]

/-- Composition of Galilean structure-preserving diffeomorphisms is structure-preserving. -/
theorem isGalileanStructurePreserving_trans {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    {f₁ f₂ : M ≃ₘ^∞⟮I, I⟯ M}
    (hf₁ : IsGalileanStructurePreserving G f₁)
    (hf₂ : IsGalileanStructurePreserving G f₂) :
    IsGalileanStructurePreserving G (f₁.trans f₂) := by
  refine ⟨fun x ↦ (hf₂.1 (f₁ x)).comp (hf₁.1 x), ?_, ?_⟩
  · rw [SmoothForm.mpullback_trans f₁ f₂ G.xi, hf₂.2.1, hf₁.2.1]
  · intro x α β
    have hcomp (γ : TangentSpace I x →L[ℝ] ℝ) :
        γ.comp (mfderiv I I (f₁.trans f₂).symm (f₂ (f₁ x))) =
          (γ.comp (mfderiv I I f₁.symm (f₁ x))).comp (mfderiv I I f₂.symm (f₂ (f₁ x))) := by
      ext w
      have hderiv : mfderiv I I (f₁.trans f₂).symm (f₂ (f₁ x)) w =
          mfderiv I I f₁.symm (f₁ x) (mfderiv I I f₂.symm (f₂ (f₁ x)) w) := by
        have hm := DFunLike.congr_fun
          (Diffeomorph.mfderiv_diffeomorph_comp f₁.symm (by simp) f₂.symm (f₂ (f₁ x))) w
        rw [ContinuousLinearMap.comp_apply] at hm
        have hpt (y : M) (hy : y = f₁ x) (u : TangentSpace I y) :
            mfderiv I I f₁.symm y u = mfderiv I I f₁.symm (f₁ x) u := by
          subst hy; rfl
        rw [Diffeomorph.symm_trans', Diffeomorph.coe_trans, hm]
        exact hpt (f₂.symm (f₂ (f₁ x))) (f₂.symm_apply_apply (f₁ x)) _
      exact congrArg γ hderiv
    change G.h (f₂ (f₁ x)) (α.comp (mfderiv I I (f₁.trans f₂).symm (f₂ (f₁ x))))
      (β.comp (mfderiv I I (f₁.trans f₂).symm (f₂ (f₁ x)))) = G.h x α β
    rw [hcomp α, hcomp β]
    exact (hf₂.2.2 (f₁ x) (α.comp (mfderiv I I f₁.symm (f₁ x)))
      (β.comp (mfderiv I I f₁.symm (f₁ x)))).trans (hf₁.2.2 x α β)

/-- The inverse of a Galilean structure-preserving diffeomorphism is structure-preserving. -/
theorem isGalileanStructurePreserving_symm {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    {f : M ≃ₘ^∞⟮I, I⟯ M} (hf : IsGalileanStructurePreserving G f) :
    IsGalileanStructurePreserving G f.symm := by
  refine ⟨fun y ↦ (hf.1 (f.symm y)).diffeomorph_symm (by simp), ?_, ?_⟩
  · exact SmoothForm.mpullback_symm_eq_of_mpullback_eq hf.2.1
  · intro y α β
    have h := hf.2.2 (f.symm y)
      (α.comp (mfderiv I I f (f.symm y))) (β.comp (mfderiv I I f (f.symm y)))
    have hα : (α.comp (mfderiv I I f (f.symm y))).comp
        (mfderiv I I f.symm (f (f.symm y))) = α := by
      ext w
      change α (mfderiv I I f (f.symm y) (mfderiv I I f.symm (f (f.symm y)) w)) = α w
      rw [f.mfderiv_apply_mfderiv_symm_apply (by simp) (f.symm y) w]
    have hβ : (β.comp (mfderiv I I f (f.symm y))).comp
        (mfderiv I I f.symm (f (f.symm y))) = β := by
      ext w
      change β (mfderiv I I f (f.symm y) (mfderiv I I f.symm (f (f.symm y)) w)) = β w
      rw [f.mfderiv_apply_mfderiv_symm_apply (by simp) (f.symm y) w]
    rw [hα, hβ, f.apply_symm_apply] at h
    exact h.symm

/-- Pulling back a Galilean manifold structure along a structure-preserving self-diffeomorphism
recovers the original Galilean structure. -/
theorem GalileanManifold.pullback_eq_self {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    {f : M ≃ₘ^∞⟮I, I⟯ M} (hf : IsGalileanStructurePreserving G f) :
    G.pullback f hf.1 = G := by
  cases G with
  | mk xi xi_ne_zero h h_symm h_smooth h_ker_xi exists_adaptedBasis =>
    dsimp only [GalileanManifold.pullback]
    congr 1
    · exact hf.2.1
    · ext x α β
      exact hf.2.2 x α β

end Pullback

end DifferentialGeometry
